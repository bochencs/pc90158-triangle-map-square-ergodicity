import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Ring

/-! The arithmetic and spectral end of PC-90158, after the position modes vanish. -/
noncomputable section
namespace Rotation
open Complex

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * (Real.pi : ℂ) * I))

theorem phase_one (x : ℝ) : phase x = 1 ↔ ∃ n : ℤ, x = n := by
  have hp : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have he := mul_right_cancel₀ hp h
    exact_mod_cast he
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩

theorem phase_gap {α : ℝ} (ha : Irrational α) (n : ℤ) (hn : n ≠ 0) :
    phase (n * α) ≠ phase (-(n * α)) := by
  intro hh
  have h : phase (((2*n : ℤ) : ℝ) * α) = 1 := by
    rw [phase, show (((((2*n : ℤ) : ℝ) * α) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) =
        (((n : ℝ) * α : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) -
        ((-((n : ℝ) * α) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
    exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hh
  obtain ⟨k, hk⟩ := (phase_one _).mp h
  exact (ha.intCast_mul (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hn)).ne_int k hk

theorem momentum {α : ℝ} (ha : Irrational α) (b : ℤ → ℂ) (c : ℂ)
    (hpos : ∀ n : ℤ, phase (n * α) * b n = c * b n)
    (hneg : ∀ n : ℤ, phase (-(n * α)) * b n = c * b n) :
    (∀ n : ℤ, n ≠ 0 → b n = 0) ∧ (c ≠ 1 → b 0 = 0) := by
  constructor
  · intro n hn
    by_contra hb
    exact phase_gap ha n hn (mul_right_cancel₀ hb ((hpos n).trans (hneg n).symm))
  · intro hc
    by_contra hb
    have h : c = phase ((0 : ℤ) * α) := mul_right_cancel₀ hb (hpos 0).symm
    exact hc (h.trans (by simp [phase]))

/-- Split U²-fixed vectors without assuming that U is ergodic. -/
theorem split_square {H : Type*} [AddCommGroup H] [Module ℂ H]
    (U : H →ₗ[ℂ] H) (v : H) (hv : U (U v) = v) :
    ∃ a b : H, U a = a ∧ U b = -b ∧ v = (2 : ℂ)⁻¹ • (a + b) := by
  refine ⟨v + U v, v - U v, by rw [map_add, hv, add_comm], by rw [map_sub, hv, neg_sub], ?_⟩
  rw [show v + U v + (v - U v) = (2 : ℂ) • v by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

#print axioms momentum
#print axioms split_square
end Rotation
