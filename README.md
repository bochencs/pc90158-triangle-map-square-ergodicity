# Ergodicity of the Square of the Unbiased Casati–Prosen Triangle Map for Every Irrational Kick

**PC-90158 · Dynamical systems & mathematical physics**

On the two-torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ equipped with Lebesgue probability measure $\mu$, let $\theta(q) = +1$ on $[0, 1/2)$ and $-1$ on $[1/2, 1)$, and consider the unbiased Casati–Prosen triangle map

$$T_\alpha(q, p) = \bigl(q + p + \alpha\theta(q) \bmod 1,\ p + \alpha\theta(q) \bmod 1\bigr).$$

**Theorem ([PROOF.md](PROOF.md)).** For every irrational $\alpha \in (0, 1)$, the squared map $T_\alpha^2$ is ergodic with respect to $\mu$ (and the only nonzero $L^2(\mu)$ eigenfunctions of the single-step Koopman operator $U f = f \circ T_\alpha$ are constants, with eigenvalue $1$), resolving the ergodicity assertion of Degli Esposti ([arXiv:2610.34179v2](https://arxiv.org/abs/2610.34179v2), Conjecture 2) across all irrational kicks including all Liouville numbers.

## Proof Architecture

1. **Bounded position regularizers and cut-cleared commutation (§2):** Factoring $U = M^{-1} S$ into the parabolic shear $S x(q, p) = x(q + p, p)$ and inverse kick $M x(q, p) = x(q, p - \alpha\theta(q))$, the position average $A$ and bounded central difference $R x(q, p) = [x(q + \varepsilon, p) - x(q - \varepsilon, p)] / (4\pi i)$ are self-adjoint contractions satisfying $r_\varepsilon(k) = \varepsilon k a_\varepsilon(k)$ and commuting with $W = \lambda M$ on functions vanishing on the $2\varepsilon$-neighborhood $B_\varepsilon$ of the discontinuity set $\{0, 1/2\}$ (Lemma 1, [Cuts.lean](Cuts.lean)).
2. **Nonnegative momentum-threshold crossing form and cut-avoiding orbit averages (§§3–4):** Counting shear crossings $(k, n) \mapsto (k, n + k)$ across an integer momentum threshold $m$ yields the nonnegative quadratic form $E_m(x) = \sum_{k, n} k(b(n+k) - b(n)) |x_{k, n}|^2 \ge 0$ (Lemma 2, [Energy.lean](Energy.lean)). For any bounded measurable eigenfunction $U f = \lambda f$ ($\|f\|_\infty \le 1$), twisted backward averaging over length-$N = \lceil t^2/\varepsilon \rceil$ good segments avoiding $B_\varepsilon$ and subtracting $f$ before endpoint telescoping yields $g$ vanishing on $B_\varepsilon$ with $\|g - f\|_2 \le 4t$ and $t\|(S - W)g\|_2 \le 8\varepsilon$ (Lemma 3, [Good.lean](Good.lean), [Scales.lean](Scales.lean)), cancelling $\varepsilon$ in $E_m(Ag) \le 80$ and $|Q_m(f, Ag)| \le 8t \to 0$ (Lemma 4).
3. **Elimination of all nonzero position and momentum modes without regularity (§§5–7):** Passing through finite subsums (Lemma 5, [Mixed.lean](Mixed.lean), [Fourier.lean](Fourier.lean)) and invariant level-set truncations $f \mathbf{1}_{\{|f| \le r\}}$ forces every $L^2(\mu)$ eigenfunction to depend on $p$ alone for every $\alpha$. Opposite kick signs on $[0, 1/2)$ and $[1/2, 1)$ then force $e^{2\pi i n \alpha} = \lambda = e^{-2\pi i n \alpha}$, i.e., $2n\alpha \in \mathbb{Z}$, leaving only $n = 0$ and $\lambda = 1$ (eliminating $\lambda = -1$ and proving ergodicity of $T_\alpha^2$; [Rotation.lean](Rotation.lean), [Criterion.lean](Criterion.lean)), while classifying the exact $U^2$-fixed subspace $\{H((b/\gcd(b,2))p \bmod 1)\}$ for rational $\alpha = a/b$.

## Offline Verification

Exact rational checks (22,263 threshold crossings, 92,559 rational character tests, 55,264 grid orbit states), all eleven formal theorems across eight Lean 4.35.0 modules (Mathlib `v4.35.0`, standard axioms only), and numerical/continuum stress diagnostics:

```sh
python3 -B verify_pc90158.py
python3 -B liouville_stress_test.py
shasum -a 256 -c SHA256SUMS.txt
```

If Mathlib `.olean` artifacts are not pre-populated in `MATHLIB_PACKAGES` or `MATHLIB_CACHE`, run `lake exe cache get && lake build` first (or pass `--python-only` to `verify_pc90158.py`).
