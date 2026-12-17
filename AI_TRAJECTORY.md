# AI Trajectory — PC-90158 (Ergodicity of the Square of the Unbiased Casati–Prosen Triangle Map for Every Irrational Kick)

Date: 2026-12-17 UTC
Model: GPT-6 series (xhigh)
Full redacted session record: [`trace/session_trace.jsonl`](trace/session_trace.jsonl) (407 chronological events, `2026-12-17T06:44:25.335Z` to `2026-12-17T07:03:21.750Z`)

**Timestamp provenance:** [`trace/session_trace.jsonl`](trace/session_trace.jsonl) carries the original per-event UTC wall-clock timestamps from the local session log (`2026-12-17T06:44:25.335Z` to `2026-12-17T07:03:21.750Z`; system clock outputs labeled `CST` reflect the local `UTC+8` timezone). In commit `70b95c0`, a headless JSON stdout export without per-line timestamps fell back to synthetic `2.1 s` sequential offsets anchored to the log file's completion `ctime`; all 407 event records and all proof, code, and verification files are unchanged.

## Chronological Summary of Working Sessions

1. **Koopman factorization, position regularizers, and cut-cleared commutation (`2026-12-17T06:44:25.335Z` – Stage 1)**:
   - Reviewed Degli Esposti (`arXiv:2610.34179v2`, Proposition 1 and Conjecture 2) and Horvat et al. (`arXiv:0802.4211v2`).
   - Factored `U = M^(-1) S` into the parabolic shear `S` and inverse kick `M`, defined the self-adjoint position average `A` and central difference `R` with real multiplier `r_eps(k) = eps * k * a_eps(k)`, and proved restricted commutation on functions vanishing on the `2*eps`-strip `B_eps` around `{0, 1/2}` (Lemma 1, formalized in `Cuts.lean`).
2. **Nonnegative momentum-threshold crossing form and cut-avoiding orbit averages (Stage 2)**:
   - Constructed the nonnegative momentum-threshold crossing form `E_m(x)` with `c_m(k, n) = k (b(n+k) - b(n)) >= 0` and derived the exact transfer identity `(9)` (Lemma 2, formalized in `Energy.lean`).
   - Constructed twisted backward averages `g = C_N(f 1_G)` over good segments avoiding `B_eps` for `N = ceil(t^2 / eps)`, subtracting the exact eigenfunction `f` before telescoping to obtain `||g - f||_2 <= 4t` and `t ||(S - W)g||_2 <= 8*eps` (Lemma 3, formalized in `Good.lean` and `Scales.lean`), cancelling `eps` in `E_m(Ag) <= 80` and `|Q_m(f, Ag)| <= 8t -> 0` (Lemma 4).
3. **Elimination of position and momentum modes without regularity and rational classification (Stage 3)**:
   - Passed through finite subsums (Lemma 5, formalized in `Mixed.lean` and `Fourier.lean`) and invariant level-set truncations `f 1_{|f| <= r}` to eliminate all `k != 0` position modes for arbitrary `L^2` eigenfunctions, then eliminated all `n != 0` momentum modes and eigenvalue `-1` via `2 n alpha in Z` for irrational `alpha` (formalized in `Rotation.lean` and `Criterion.lean`), while classifying the exact `U^2`-fixed space for rational `alpha = a/b`.
4. **Formal Lean 4.35.0 compilation and Liouville / continuum stress diagnostics (`2026-12-17T07:03:21.750Z` – Stage 4)**:
   - Verified 11 formal theorems across 8 Lean 4.35.0 modules (standard axioms only) and 170,086 exact rational/grid checks in `verify_pc90158.py`, plus Liouville irrational and discontinuous continuum tests in `liouville_stress_test.py`.
