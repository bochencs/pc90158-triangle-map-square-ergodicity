import Good
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Scales

/-- Number of observations at scale ε and tolerance t. -/
def steps (t ε : ℝ) : ℕ := ⌈t ^ 2 / ε⌉₊

theorem steps_bounds {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hsmall : ε ≤ t ^ 2) :
    0 < steps t ε ∧ t ^ 2 ≤ (steps t ε : ℝ) * ε ∧
    (steps t ε : ℝ) * ε ≤ 2 * t ^ 2 := by
  have hpos : 0 < t ^ 2 / ε := div_pos (pow_pos ht _) hε
  unfold steps
  refine ⟨Nat.ceil_pos.mpr hpos, (div_le_iff₀ hε).mp (Nat.le_ceil _), ?_⟩
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hpos.le) hε
  rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hu
  linarith

theorem mass_bound {t ε : ℝ} (ht : 0 < t) (N : ℕ) (hu : (N : ℝ) * ε ≤ 2 * t ^ 2)
    {b : ℝ≥0∞} (h : b ≤ ENNReal.ofReal (8 * ε)) :
    ((N : ℝ≥0∞) * b) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (4 * t) := by
  have hm : (N : ℝ) * (8 * ε) ≤ (4 * t) ^ 2 := by linarith
  have h' := ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (mul_nonneg (by norm_num) ht.le)] at h'
  have h'' := ENNReal.rpow_le_rpow ((mul_le_mul_right h (N : ℝ≥0∞)).trans h')
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← ENNReal.rpow_natCast_mul, show ((↑(2 : ℕ) : ℝ) * (1 / 2)) = 1 by norm_num,
      ENNReal.rpow_one] at h''
  exact h''

theorem scaled_residual_bound {t ε : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (hl : t ^ 2 ≤ (N : ℝ) * ε) {δ : ℝ≥0∞} (hδ : δ ≤ ENNReal.ofReal (4 * t)) :
    ENNReal.ofReal t * ((N : ℝ≥0∞)⁻¹ * (2 * δ)) ≤ ENNReal.ofReal (8 * ε) := by
  rw [mul_left_comm, ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr hN.ne')
      (ENNReal.natCast_ne_top N)]
  refine (mul_le_mul_right (mul_le_mul_right hδ _) _).trans ?_
  have hm : t * (2 * (4 * t)) ≤ (N : ℝ) * (8 * ε) := by linarith
  have h := ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast] at h
  exact h

/-- For an eigenfunction bounded by one, the good-segment average at this choice of
N is bounded by one, vanishes on B and satisfies both scaled L² estimates. -/
theorem good_segments {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (c : ℂ)
    (f : X → ℂ) (B : Set X) {μ : Measure X} {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hsmall : ε ≤ t ^ 2) (hT : MeasurePreserving T μ μ) (hc : ‖c‖ = 1)
    (hB : MeasurableSet B) (hsize : μ B ≤ ENNReal.ofReal (8 * ε))
    (hf : AEStronglyMeasurable f μ) (he : (f ∘ T) =ᵐ[μ] c • f)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) :
    let N := steps t ε
    let g := Good.average T c N ((Good.bad T N B)ᶜ.indicator f)
    AEStronglyMeasurable g μ ∧ (∀ x ∈ B, g x = 0) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ 1) ∧
    eLpNorm (g - f) 2 μ ≤ ENNReal.ofReal (4 * t) ∧
    ENNReal.ofReal t * eLpNorm ((g ∘ T) - c • g) 2 μ ≤ ENNReal.ofReal (8 * ε) := by
  obtain ⟨hn, hl, hu⟩ := steps_bounds ht hε hsmall
  obtain ⟨hg, hv, hg₁, hd, hr⟩ := Good.good_segments T c (steps t ε) f B hT hn hc
    hB hf he zero_le_one hb
  have hΔ := mass_bound ht (steps t ε) hu hsize
  rw [ENNReal.ofReal_one, one_mul] at hd hr
  exact ⟨hg, hv, hg₁, hd.trans hΔ,
    (mul_le_mul_right hr _).trans (scaled_residual_bound ht hn hl hΔ)⟩

end Scales
#print axioms Scales.good_segments
