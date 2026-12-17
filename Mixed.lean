import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

noncomputable section
namespace Mixed

/-! The convergence step for a positive diagonal quadratic form.
The hypotheses concern complex Fourier coefficients, so we need no
finite-support assumption on the regularized vectors. -/

variable {ι : Type*}

def cost (w : ι → ℝ) (f : ι → ℂ) (i : ι) : ℝ := w i * ‖f i‖ ^ 2

def pairing (w : ι → ℝ) (f g : ι → ℂ) (i : ι) : ℝ :=
  w i * ((star (f i)) * g i).re

private theorem cost_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → ℂ) (i : ι) : 0 ≤ cost w f i := mul_nonneg (hw i) (sq_nonneg _)

private theorem cost_expansion (w : ι → ℝ) (f g : ι → ℂ) (t : ℝ) :
    cost w (fun i => f i + (t : ℂ) * g i) =
    fun i => cost w f i + 2 * t * pairing w f g i + t^2 * cost w g i := by
  funext i
  simp only [cost, pairing, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Fatou's estimate for a countable sum, proved by finite truncation. -/
private theorem lower_bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → ℂ) (u : ℕ → ι → ℂ)
    (hlim : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (f i)))
    (hs : ∀ j, Summable (cost w (u j)))
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hu : ∀ j, ∑' i, cost w (u j) i ≤ b j) :
    Summable (cost w f) ∧ ∑' i, cost w f i ≤ B := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, cost w f i ≤ B := by
    intro s
    have ht : Tendsto (fun j => ∑ i ∈ s, cost w (u j) i) atTop
        (𝓝 (∑ i ∈ s, cost w f i)) :=
      tendsto_finsetSum s fun i _ => tendsto_const_nhds.mul ((hlim i).norm.pow 2)
    exact le_of_tendsto_of_tendsto' ht hb fun j =>
      ((hs j).sum_le_tsum s fun i _ => cost_nonneg hw (u j) i).trans (hu j)
  exact ⟨summable_of_sum_le (cost_nonneg hw f) h, Real.tsum_le_of_sum_le (cost_nonneg hw f) h⟩

/-- If the approximants have bounded energy and the mixed form tends to
zero, the pointwise limit vanishes wherever the weight is positive. -/
theorem vanishing {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : ι → ℂ) (u : ℕ → ι → ℂ)
    (hlim : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (f i)))
    (hs : ∀ j, Summable (cost w (u j)))
    (C : ℝ) (hu : ∀ j, ∑' i, cost w (u j) i ≤ C)
    (hm : ∀ j, Summable (pairing w f (u j)))
    (hmix : Tendsto (fun j => ∑' i, pairing w f (u j) i) atTop (𝓝 0)) :
    ∀ i, 0 < w i → f i = 0 := by
  have hf := (lower_bound hw f u hlim hs (b := fun _ => C) tendsto_const_nhds hu).1
  let A := ∑' i, cost w f i
  have hA : 0 ≤ A := tsum_nonneg (cost_nonneg hw f)
  have hquad (t : ℝ) : (1 + t)^2 * A ≤ A + t^2 * C := by
    let v (j : ℕ) (i : ι) := f i + (t : ℂ) * u j i
    let z (i : ι) := f i + (t : ℂ) * f i
    have hv (i : ι) : Tendsto (fun j => v j i) atTop (𝓝 (z i)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim i))
    have hvs (j : ℕ) : Summable (cost w (v j)) := by
      unfold v
      rw [cost_expansion]
      exact (hf.add ((hm j).mul_left (2 * t))).add ((hs j).mul_left (t ^ 2))
    let b (j : ℕ) := A + 2 * t * (∑' i, pairing w f (u j) i) + t^2 * C
    have hb : Tendsto b atTop (𝓝 (A + t^2 * C)) := by
      have hh := (tendsto_const_nhds (x := A) |>.add
        ((tendsto_const_nhds (x := 2 * t)).mul hmix)).add
          (tendsto_const_nhds (x := t^2 * C))
      simpa only [b, mul_zero, add_zero] using hh
    have hvb (j : ℕ) : ∑' i, cost w (v j) i ≤ b j := by
      unfold v b A
      rw [cost_expansion,
        (hf.add ((hm j).mul_left (2 * t))).tsum_add ((hs j).mul_left (t ^ 2)),
        hf.tsum_add ((hm j).mul_left (2 * t)), (hm j).tsum_mul_left, (hs j).tsum_mul_left]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu j) (sq_nonneg _))
    have hz : cost w z = fun i => (1 + t)^2 * cost w f i := by
      funext i
      simp only [cost, z, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have h := (lower_bound hw z v hv hvs hb hvb).2
    rw [hz, hf.tsum_mul_left] at h
    exact h
  have hsmall (t : ℝ) (ht : 0 < t) : 2 * A ≤ t * C := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [hquad t, mul_nonneg (sq_nonneg t) hA]
  have hzero : 2 * A ≤ 0 * C := by
    have ht : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 (0 * C)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => hsmall t ht)
  intro i hi
  have hle : cost w f i ≤ A := hf.le_tsum i fun j _ => cost_nonneg hw f j
  by_contra hne
  have hp : 0 < cost w f i := mul_pos hi (pow_pos (norm_pos_iff.mpr hne) 2)
  linarith

/-- Fourier weight of the projection commutator at momentum threshold m. -/
def weight (m : ℤ) (i : ℤ × ℤ) : ℝ :=
  (i.1 : ℝ) * ((if m ≤ i.2 + i.1 then 1 else 0) - (if m ≤ i.2 then 1 else 0))

theorem weight_nonneg (m : ℤ) (i : ℤ × ℤ) : 0 ≤ weight m i := by
  rcases i with ⟨k, n⟩
  simp only [weight]
  split <;> split
  · simp
  · simp only [sub_zero, mul_one]
    exact_mod_cast (show 0 ≤ k by omega)
  · simp only [zero_sub, mul_neg, mul_one, neg_nonneg]
    exact_mod_cast (show k ≤ 0 by omega)
  · simp

theorem exists_cut (k n : ℤ) (hne : k ≠ 0) : ∃ m : ℤ, 0 < weight m (k, n) := by
  rcases lt_or_gt_of_ne hne with hk | hk
  · refine ⟨n, ?_⟩
    have ha : ¬ n ≤ n + k := by omega
    simp [weight, ha, hk]
  · refine ⟨n + k, ?_⟩
    have ha : ¬ n + k ≤ n := by omega
    simp [weight, ha, hk]

/-- Separate approximating sequences and bounds may be used at each threshold. -/
theorem no_position_modes (f : ℤ × ℤ → ℂ)
    (h : ∀ m : ℤ, ∃ (u : ℕ → ℤ × ℤ → ℂ) (C : ℝ),
      (∀ i, Tendsto (fun j => u j i) atTop (𝓝 (f i))) ∧
      (∀ j, Summable (cost (weight m) (u j))) ∧
      (∀ j, ∑' i, cost (weight m) (u j) i ≤ C) ∧
      (∀ j, Summable (pairing (weight m) f (u j))) ∧
      Tendsto (fun j => ∑' i, pairing (weight m) f (u j) i) atTop (𝓝 0)) :
    ∀ (k n : ℤ), k ≠ 0 → f (k, n) = 0 := by
  intro k n hne
  obtain ⟨m, hm⟩ := exists_cut k n hne
  obtain ⟨u, C, hlim, hs, hu, hsum, hmix⟩ := h m
  exact vanishing (weight_nonneg m) f u hlim hs C hu hsum hmix (k, n) hm

#print axioms no_position_modes

end Mixed

