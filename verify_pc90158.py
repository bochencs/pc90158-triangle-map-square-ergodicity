#!/usr/bin/env python3
"""Offline exact arithmetic and Lean 4.35.0 verification companion to PROOF.md.

Runs exact rational checks of the frequency-crossing form, rational fixed spaces,
and cleared orbit segments, and compiles the eight Lean 4.35.0 companion modules
in topological order while auditing all eleven named theorems' axiom dependencies.
"""
from fractions import Fraction as Q
from math import ceil, gcd
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN_DEFAULT = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
# Module order is a topological sort of the companion files' imports.
MODULES = {
    "Cuts": ("commute",),
    "Good": ("good_segments",),
    "Scales": ("good_segments",),
    "Energy": ("Data.quantitative",),
    "Mixed": ("no_position_modes",),
    "Fourier": ("no_position_modes", "family_rigidity"),
    "Rotation": ("momentum", "split_square"),
    "Criterion": ("rigidity", "square_rigidity"),
}


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def verify_modes():
    count = 0
    for k in range(-20, 21):
        for n in range(-20, 21):
            total = 0
            for m in range(min(n, n+k)-1, max(n, n+k)+2):
                c = k * (int(n+k >= m) - int(n >= m))
                crossed = min(n, n+k) < m <= max(n, n+k)
                require(c == (abs(k) if crossed else 0), "threshold sign")
                total += c
                count += 1
            require(total == k*k, "missing crossing")
    # No frequency wraparound. For ε=1/(4h), k=h*l, sin(2πεk)
    # is exactly 0 or ±1. Cancel the common factor 1/π in (5).
    for h in (3, 5, 8, 17):
        eps = Q(1, 4*h)
        for ell in range(-23, 24):
            k = h * ell
            sine = (0, 1, 0, -1)[ell % 4]
            pi_R = Q(sine, 2)
            if k:
                pi_A = Q(2 * sine, ell)
                require(pi_R == eps * k * pi_A, "central difference factor")
            else:
                require(pi_R == 0, "constant mode")
    print(f"Exact threshold and multiplier checks passed ({count} crossings and controls).")


def verify_rational_modes():
    cnt = 0
    for b in range(2, 49):
        d = b // gcd(b, 2)
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for n in range(-2*b, 2*b+1):
                r = Q(n*a, b) % 1
                require((r == 0) == (n % b == 0), "one-step character")
                require((r == -r % 1) == (n % d == 0), "two-step character")
                require((r == Q(1, 2)) == (b % 2 == 0 and n % b == d),
                        "negative eigenvalue")
                cnt += 1
    print(f"Exact rational character checks passed ({cnt} cases).")


def verify_orbits(size, a, b, lam, t):
    # Exact operations on a grid preserved by the rational map. This tests
    # only the orbit and support algebra, never ergodicity of a finite grid.
    require(size % 2 == 0 and size % b == 0 and gcd(a, b) == 1, "bad grid")
    stride = size // b
    jump = a * stride
    eps = Q(1, size)
    N = ceil(t*t / eps)
    require(t*t <= N*eps <= 2*t*t and eps <= t*t, "scale rounding")

    def theta(q):
        return 1 if 2*q < size else -1

    def T(z):
        q, p = z
        p = (p + jump*theta(q)) % size
        return ((q+p) % size, p)

    def inv(z):
        x, y = z
        q = (x-y) % size
        return (q, (y-jump*theta(q)) % size)

    def f(z):
        p = z[1]
        if lam == -1:
            return (-1)**(p//stride)
        return 1 if 2*(p % stride) < stride else -1

    # q denotes the cell center (q+1/2)/size. The shear adds an integer
    # number of cells, and neither closed strip endpoint is sampled.
    grid = [(q, p) for q in range(size) for p in range(size)]
    B = {z for z in grid if min(abs(2*z[0]+1-x) for x in (0, size, 2*size)) <= 4}
    require(Q(len(B), len(grid)) <= 8*eps, "strip measure")
    bad = set()
    layer = B
    for _ in range(N):
        bad.update(layer)
        layer = {inv(z) for z in layer}
    require(len(bad) <= N*len(B), "orbit union bound")
    d = {z: -f(z) if z in bad else 0 for z in grid}
    g = {}
    endpoint = {}
    for z in grid:
        require(inv(T(z)) == z == T(inv(z)), "inverse")
        require(f(T(z)) == lam*f(z), "test eigenfunction")
        y, acc = z, 0
        for j in range(N):
            acc += lam**j * (f(y) if y not in bad else 0)
            if j+1 < N:
                y = inv(y)
        g[z] = Q(acc, N)
        require(z not in B or g[z] == 0, "average at the cut")
        endpoint[z] = Q(d[T(z)] - lam**N * d[y], N)
    sq_error, sq_residual = Q(0), Q(0)
    for z in grid:
        q, p = z
        res = g[T(z)] - lam*g[z]
        require(res == endpoint[z], "endpoint cancellation")
        sq_error += (g[z]-f(z))**2
        sq_residual += res**2
        for shift in (-1, 0, 1):
            x = (q+shift) % size
            require(g[x, (p-jump*theta(q)) % size] == g[x, (p-jump*theta(x)) % size],
                    "restricted commutation")
    require(sq_error <= len(bad) <= 16*t*t*len(grid), "truncation error")
    require(N*N*sq_residual <= 4*len(bad), "residual norm")
    require(t*t*sq_residual <= 64*eps*eps*len(grid), "scaled residual")
    require(0 < len(bad) < len(grid) and sq_residual > 0, "degenerate control")
    return len(grid)


def verify_segments():
    cases = [(60, 1, 3, 1), (60, 2, 5, 1), (64, 1, 2, -1),
             (64, 3, 8, -1), (72, 5, 12, -1), (84, 4, 7, 1)]
    n = sum(verify_orbits(*case, t) for case in cases for t in (Q(1, 5), Q(1, 4)))
    print(f"Exact inverse, clearance, telescoping and mean-square checks passed ({n} grid states).")


def verify_lean():
    if "--python-only" in sys.argv:
        return
    lean_env = os.environ.get("PC90158_LEAN") or os.environ.get("LEAN_BIN")
    lean = Path(lean_env).expanduser().resolve() if lean_env else (
        LEAN_DEFAULT.resolve() if LEAN_DEFAULT.is_file() else Path(shutil.which("lean") or "")
    )
    require(lean.is_file(), "Set PC90158_LEAN or LEAN_BIN to the Lean 4 executable, or pass --python-only.")
    pkg_env = os.environ.get("PC90158_PACKAGES") or os.environ.get("MATHLIB_PACKAGES")
    cache_env = os.environ.get("MATHLIB_CACHE")
    if pkg_env:
        packages = Path(pkg_env).expanduser().resolve()
    elif cache_env:
        packages = (Path(cache_env).expanduser() / "packages").resolve()
    else:
        packages = (HERE / ".lake/packages").resolve()
    libs = sorted(p.resolve() for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir()) if packages.is_dir() else []
    require(any((p / "Mathlib").is_dir() for p in libs),
            "Set MATHLIB_PACKAGES or MATHLIB_CACHE (or run `lake exe cache get && lake build`), or pass --python-only.")
    version = subprocess.check_output([str(lean), "--version"], cwd=HERE, text=True)
    require(re.search(r"\bversion 4\.", version), version.strip())
    print(version.strip(), flush=True)
    with TemporaryDirectory(prefix=".pc90158-", dir=HERE) as work:
        env = os.environ.copy()
        env["TMPDIR"] = work
        env["LEAN_PATH"] = os.pathsep.join(map(str, (work, *libs)))
        for name, theorems in MODULES.items():
            path = HERE / (name + ".lean")
            output = Path(work) / (name + ".olean")
            cmd = [str(lean), "-j1", "-DwarningAsError=true", "-o", str(output), path.name]
            proc = subprocess.run(cmd, cwd=HERE, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(proc.returncode == 0 and output.is_file(), path.name + "\n" + proc.stdout)
            for theorem in theorems:
                ident = name + "." + theorem
                match = re.search("'" + re.escape(ident) + r"' depends on axioms:\s*\[([^]]*)\]",
                                  proc.stdout)
                require(match, f"Missing axiom audit for {ident}\n{proc.stdout}")
                deps = {s.strip() for s in match[1].split(",")}
                require(deps <= {"propext", "Classical.choice", "Quot.sound"},
                        f"Unexpected axiom in {ident}: {sorted(deps)}")
                print(f"Lean checked {ident}", flush=True)


def main():
    verify_modes()
    verify_rational_modes()
    verify_segments()
    verify_lean()
    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
