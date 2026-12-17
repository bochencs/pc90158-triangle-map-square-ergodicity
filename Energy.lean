import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
PC-90158. The bounded operator calculation in PROOF.md.
H is the realification of complex L². A denotes horizontal averaging, R the
scaled central difference, W the inverse kick pullback times the eigenvalue.
Only on g is commutation with W required. There is no derivative domain.
-/
namespace Energy
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Data (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  S : H →ₗ[ℝ] H
  W : H →ₗ[ℝ] H
  A : H →ₗ[ℝ] H
  R : H →ₗ[ℝ] H
  P : H →ₗ[ℝ] H
  normS : ∀ x, ‖S x‖ = ‖x‖
  normW : ∀ x, ‖W x‖ = ‖x‖
  normA : ∀ x, ‖A x‖ ≤ ‖x‖
  normR : ∀ x, ‖R x‖ ≤ ‖x‖
  normP : ∀ x, ‖P x‖ ≤ ‖x‖
  adjA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  adjR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫
  SA : ∀ x, S (A x) = A (S x)
  SR : ∀ x, S (R x) = R (S x)
  RA : ∀ x, R (A x) = A (R x)
  PA : ∀ x, P (A x) = A (P x)
  PR : ∀ x, P (R x) = R (P x)
  PW : ∀ x, P (W x) = W (P x)
  isoW : ∀ x y, ⟪W x, W y⟫ = ⟪x,y⟫

namespace Data
variable (d : Data H)

def residual (g : H) := d.S g - d.W g

/-- This is ε times the polarized Fourier form evaluated at (h,A g). -/
def form (h g : H) : ℝ :=
  ⟪d.P (d.S h), d.S (d.R g)⟫ - ⟪d.P h, d.R g⟫

theorem rewrite_form (h g : H) :
    d.form h g = ⟪d.P (d.S h), d.S (d.R g)⟫ -
      ⟪d.P (d.W h), d.W (d.R g)⟫ := by
  rw [d.PW, d.isoW]
  rfl

theorem mixed_identity (f g : H) (hf : d.S f = d.W f)
    (hr : d.W (d.R g) = d.R (d.W g)) :
    d.form f g = ⟪d.R (d.P (d.S f)), d.residual g⟫ := by
  rw [d.rewrite_form, hf, ← inner_sub_right, d.SR, hr, ← map_sub, ← d.adjR]
  rfl

theorem energy_identity (g : H) (ha : d.W (d.A g) = d.A (d.W g))
    (hr : d.W (d.R g) = d.R (d.W g)) :
    d.form (d.A g) g =
      ⟪d.P (d.A (d.residual g)), d.S (d.R g)⟫ +
      ⟪d.P (d.W (d.R g)), d.A (d.residual g)⟫ := by
  have transfer :
      ⟪d.P (d.A (d.W g)), d.R (d.residual g)⟫ =
      ⟪d.P (d.W (d.R g)), d.A (d.residual g)⟫ := by
    rw [← d.adjR, ← d.PR, d.RA, d.PA, d.adjA, hr]
  rw [d.rewrite_form, d.SA, ha, ← transfer]
  unfold residual
  rw [map_sub, map_sub, inner_sub_left, map_sub, inner_sub_right, d.SR, hr]
  ring

theorem energy_bound (g : H) (ha : d.W (d.A g) = d.A (d.W g))
    (hr : d.W (d.R g) = d.R (d.W g)) :
    |d.form (d.A g) g| ≤ 2 * ‖d.R g‖ * ‖d.residual g‖ := by
  rw [d.energy_identity g ha hr]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)).trans ?_
  rw [d.normS]
  have hp₁ := (d.normP (d.A (d.residual g))).trans (d.normA _)
  have hp₂ := (d.normP (d.W (d.R g))).trans_eq (d.normW _)
  have h₁ := mul_le_mul_of_nonneg_right hp₁ (norm_nonneg (d.R g))
  have h₂ := mul_le_mul hp₂ (d.normA (d.residual g)) (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem quantitative (f g : H) {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε)
    (hf : d.S f = d.W f)
    (ha : d.W (d.A g) = d.A (d.W g))
    (hr : d.W (d.R g) = d.R (d.W g))
    (hs : ‖d.R f‖ ≤ t^2) (hp : ‖d.R (d.P (d.S f))‖ ≤ t^2)
    (hc : ‖g - f‖ ≤ 4 * t) (hl : t * ‖d.residual g‖ ≤ 8 * ε) :
    |d.form (d.A g) g / ε| ≤ 80 ∧ |d.form f g / ε| ≤ 8 * t := by
  have hg : ‖d.R g‖ ≤ 5 * t := by
    have h := d.normR (g - f)
    rw [map_sub] at h
    nlinarith [norm_le_norm_sub_add (d.R g) (d.R f)]
  constructor
  · rw [abs_div, abs_of_pos he, div_le_iff₀ he]
    refine (d.energy_bound g ha hr).trans ?_
    nlinarith only [hl, mul_le_mul_of_nonneg_right hg (norm_nonneg (d.residual g))]
  · rw [abs_div, abs_of_pos he, div_le_iff₀ he, d.mixed_identity f g hf hr]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg (d.residual g)),
      mul_le_mul_of_nonneg_left hl ht.le]

end Data
end Energy
#print axioms Energy.Data.quantitative
