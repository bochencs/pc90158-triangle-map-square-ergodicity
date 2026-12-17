import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! A direct pointwise check of Lemma 1 in representatives 0 ≤ q < 1.
All shifts used in A and R have size at most ε < 1/8. -/
noncomputable section
namespace Cuts

def wrap (y : ℝ) : ℝ := if y < 0 then y+1 else if 1 ≤ y then y-1 else y

def strip (ε x : ℝ) : Prop :=
  x ≤ 2 * ε ∨ 1 - 2 * ε ≤ x ∨ (1/2 - 2*ε ≤ x ∧ x ≤ 1/2 + 2*ε)

theorem shifted {q u ε : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (he : ε < 1/8)
    (hu : |u| ≤ ε) :
    0 ≤ wrap (q+u) ∧ wrap (q+u) < 1 ∧
    (strip ε (wrap (q+u)) ∨ (q < 1/2 ↔ wrap (q+u) < 1/2)) := by
  obtain ⟨hm, hp⟩ := abs_le.mp hu
  have h0 := (abs_nonneg u).trans hu
  unfold wrap
  split
  · exact ⟨by linarith, by linarith, Or.inl (Or.inr (Or.inl (by linarith)))⟩
  split
  · exact ⟨by linarith, by linarith, Or.inl (Or.inl (by linarith))⟩
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases h : q < 1/2
  · by_cases h' : q+u < 1/2
    · exact Or.inr (iff_of_true h h')
    · exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · by_cases h' : q+u < 1/2
    · exact Or.inl (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · exact Or.inr (iff_of_false h h')

/-- Wτᵤg = τᵤWg for arbitrary actions on the two momentum fibers.
The torus instance uses p ↦ p−α and p ↦ p+α. -/
theorem commute {Y : Type*} (plus minus : Y → Y) (c : ℂ) (g : ℝ → Y → ℂ)
    {q u ε : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (he : ε < 1/8)
    (hu : |u| ≤ ε) (p : Y)
    (zero : ∀ x : ℝ, 0 ≤ x → x < 1 → strip ε x → ∀ y, g x y = 0) :
    c * g (wrap (q+u)) (if q < 1/2 then plus p else minus p) =
    c * g (wrap (q+u)) (if wrap (q+u) < 1/2 then plus p else minus p) := by
  obtain ⟨hx, hy, h | h⟩ := shifted hq hq' he hu
  · rw [zero _ hx hy h, zero _ hx hy h]
  · simp only [h]

#print axioms commute
end Cuts
