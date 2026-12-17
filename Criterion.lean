import Fourier
import Scales
import Rotation
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! A sufficient criterion on complex L². We take the elementary geometric
and Fourier identities of the concrete map as inputs. The approximants
and all their bounds are derived here, starting from the measured map. -/
open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section
namespace Criterion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

abbrev Space (μ : Measure X) : Type _ := Lp ℂ 2 μ
variable [InnerProductSpace ℝ (Space μ)]

/-- Identities of the shear, kick and position averaging on L². The observations
`plus n` and `minus n` are normalized momentum coefficients on each position
half. Their formulas below are for arbitrary functions of momentum alone. -/
structure Model (μ : Measure X) [InnerProductSpace ℝ (Space μ)] (α : ℝ) (c : ℂ) where
  T : X ≃ᵐ X
  preserves : MeasurePreserving T μ μ
  F : Space μ → Fourier.Index → ℂ
  parseval : Fourier.Parseval F
  continuous : ∀ i, Continuous (fun x => F x i)
  S : Space μ →ₗ[ℝ] Space μ
  W : Space μ →ₗ[ℝ] Space μ
  P : ℤ → Space μ →ₗ[ℝ] Space μ
  d : ℤ → ℝ → Energy.Data (Space μ)
  fixed : ∀ m ε, 0 < ε → ε < 1/8 →
    (d m ε).S = S ∧ (d m ε).W = W ∧ (d m ε).P = P m
  symbols : ∀ m ε, 0 < ε → ε < 1/8 → Fourier.Symbols F (d m ε) m ε
  avg : ∀ m x, Tendsto (fun ε => (d m ε).A x) (𝓝[>] 0) (𝓝 x)
  diff : ∀ m x, Tendsto (fun ε => (d m ε).R x) (𝓝[>] 0) (𝓝 0)
  residual : ∀ x : Space μ,
    ‖S x - W x‖ = ‖Lp.compMeasurePreserving T preserves x - c • x‖
  B : ℝ → Set X
  measurable : ∀ ε, 0 < ε → ε < 1/8 → MeasurableSet (B ε)
  size : ∀ ε, 0 < ε → ε < 1/8 → μ (B ε) ≤ ENNReal.ofReal (8 * ε)
  commute : ∀ m ε, 0 < ε → ε < 1/8 → ∀ g : Space μ,
    (∀ᵐ x ∂μ, x ∈ B ε → g x = 0) →
    W ((d m ε).A g) = (d m ε).A (W g) ∧ W ((d m ε).R g) = (d m ε).R (W g)
  plus : ℤ → Space μ →ₗ[ℂ] ℂ
  minus : ℤ → Space μ →ₗ[ℂ] ℂ
  momentum : ∀ x : Space μ, (∀ k n : ℤ, k ≠ 0 → F x (k,n) = 0) →
    ∀ n : ℤ, plus n x = F x (0,n) ∧ minus n x = F x (0,n) ∧
      plus n (Lp.compMeasurePreserving T preserves x) = Rotation.phase (n * α) * F x (0,n) ∧
      minus n (Lp.compMeasurePreserving T preserves x) =
        Rotation.phase (-(n * α)) * F x (0,n)

variable {α : ℝ} {c : ℂ} (M : Model μ α c)

def U (f : Space μ) : Space μ := Lp.compMeasurePreserving M.T M.preserves f

theorem norm_residual {g : X → ℂ} (hg : MemLp g 2 μ) :
    ‖M.S (hg.toLp g) - M.W (hg.toLp g)‖ =
    (eLpNorm ((g ∘ M.T) - c • g) 2 μ).toReal := by
  have hu : U M (hg.toLp g) = (hg.comp_measurePreserving M.preserves).toLp (g ∘ M.T) := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ M.preserves).trans
      ((hg.coeFn_toLp.comp_tendsto M.preserves.quasiMeasurePreserving.tendsto_ae).trans
        (hg.comp_measurePreserving M.preserves).coeFn_toLp.symm)
  rw [M.residual, ← U, hu, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub, Lp.norm_toLp]

variable [IsFiniteMeasure μ]

/-- The `good` property of the operator family follows from the explicit
orbit averages. No approximation or spectral estimate enters as an input. -/
def family (hc : ‖c‖ = 1) (f : Space μ) (hf : U M f = c • f)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (m : ℤ) : Fourier.Family M.F f m where
  S := M.S
  W := M.W
  P := M.P m
  d := M.d m
  fixed := M.fixed m
  symbols := M.symbols m
  avg := M.avg m
  diff := M.diff m
  eigen := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact (M.residual f).trans (by rw [← U, hf, sub_self, norm_zero])
  good := by
    intro t ε ht _ hε hsmall hcut
    have he : (f ∘ M.T) =ᵐ[μ] c • (f : X → ℂ) := by
      have he' : (U M f : X → ℂ) =ᵐ[μ] f ∘ M.T := Lp.coeFn_compMeasurePreserving f M.preserves
      rw [hf] at he'
      exact he'.symm.trans (Lp.coeFn_smul c f)
    let N := Scales.steps t ε
    let g := Good.average M.T c N ((Good.bad M.T N (M.B ε))ᶜ.indicator (f : X → ℂ))
    obtain ⟨hg, hz, hg₁, hd, hr⟩ := Scales.good_segments M.T c f (M.B ε) ht hε hsmall
      M.preserves hc (M.measurable ε hε hcut) (M.size ε hε hcut) (Lp.aestronglyMeasurable f) he hb
    have hg' : MemLp g 2 μ := MemLp.of_bound hg 1 hg₁
    have hzero : ∀ᵐ x ∂μ, x ∈ M.B ε → (hg'.toLp g) x = 0 := by
      filter_upwards [hg'.coeFn_toLp] with x hx
      exact fun hm => hx.trans (hz x hm)
    obtain ⟨ha, hR⟩ := M.commute m ε hε hcut (hg'.toLp g) hzero
    refine ⟨hg'.toLp g, ha, hR, ?_, ?_⟩
    · have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
      rw [ENNReal.toReal_ofReal (by positivity)] at hdist
      have h := Lp.norm_toLp (g - (f : X → ℂ)) (hg'.sub (Lp.memLp f))
      rw [MemLp.toLp_sub hg' (Lp.memLp f), Lp.toLp_coeFn f (Lp.memLp f)] at h
      exact h.trans_le hdist
    · have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
        ENNReal.toReal_ofReal (by positivity)] at hres
      exact (congrArg (t * ·) (norm_residual M hg')).trans_le hres

/-- For a bounded eigenvector the shear argument eliminates all position
frequencies, and the two half-circle observations eliminate the other
nonconstant frequencies for irrational α. -/
theorem rigidity (hi : Irrational α) (hc : ‖c‖ = 1) (f : Space μ)
    (hf : U M f = c • f) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) :
    (∀ i : Fourier.Index, i ≠ (0,0) → M.F f i = 0) ∧ (c ≠ 1 → M.F f (0,0) = 0) := by
  have hpos := Fourier.family_rigidity f M.parseval M.continuous (family M hc f hf hb)
  have hrot := M.momentum f hpos
  have h₁ (n : ℤ) : Rotation.phase (n * α) * M.F f (0,n) = c * M.F f (0,n) := by
    obtain ⟨hp, _, h, _⟩ := hrot n
    rw [← h, ← U, hf, map_smul, hp, smul_eq_mul]
  have h₂ (n : ℤ) : Rotation.phase (-(n * α)) * M.F f (0,n) = c * M.F f (0,n) := by
    obtain ⟨_, hm, _, h⟩ := hrot n
    rw [← h, ← U, hf, map_smul, hm, smul_eq_mul]
  obtain ⟨hmom, hzero⟩ := Rotation.momentum hi (fun n => M.F f (0,n)) c h₁ h₂
  refine ⟨?_, hzero⟩
  rintro ⟨k,n⟩ hne
  by_cases hk : k = 0
  · subst k
    exact hmom n fun hn => hne (by rw [hn])
  · exact hpos k n hk

#print axioms rigidity

open scoped RealInnerProductSpace

def constant (μ : Measure X) [IsFiniteMeasure μ] (z : ℂ) : Space μ :=
  (memLp_const z).toLp (fun _ : X => z)

omit [IsFiniteMeasure μ] in
private theorem same_coefficients (a b : Space μ)
    (h : ∀ i, M.F a i = M.F b i) : a = b := by
  have he (x : Space μ) : ⟪x, a⟫ = ⟪x, b⟫ := by
    have hh := M.parseval x a
    simp only [h] at hh
    exact hh.unique (M.parseval x b)
  have hn : ‖a - b‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, he (a - b), sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

omit [IsFiniteMeasure μ] in
private theorem all_zero (a : Space μ) (h : ∀ i, M.F a i = 0) : a = 0 := by
  have hp := M.parseval a a
  simp only [h, mul_zero, Complex.zero_re] at hp
  have hn := hp.unique hasSum_zero
  rw [real_inner_self_eq_norm_sq] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- The same measured map at both eigenvalues suffices. The constant-mode
formula is needed only for the positive branch. -/
theorem square_rigidity (P : Model μ α 1) (N : Model μ α (-1))
    (hT : P.T = N.T) (hi : Irrational α)
    (hconst : ∀ (z : ℂ) (i : Fourier.Index),
      P.F (constant μ z) i = if i = (0,0) then z else 0)
    (f : Space μ) (hf : U P (U P f) = f) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) :
    ∃ z : ℂ, ∀ᵐ x ∂μ, f x = z := by
  let V : Space μ →ₗ[ℂ] Space μ :=
    (Lp.compMeasurePreservingₗᵢ ℂ P.T P.preserves).toLinearMap
  have hV : ∀ x : Space μ, U P x = V x := fun _ => rfl
  have hN (x : Space μ) : U N x = V x := by
    rw [← hV]
    apply Lp.ext
    have hp := Lp.coeFn_compMeasurePreserving x P.preserves
    have hn := Lp.coeFn_compMeasurePreserving x N.preserves
    exact hn.trans ((show (x ∘ N.T) =ᵐ[μ] (x ∘ P.T) by rw [hT]).trans hp.symm)
  have hv : V (V f) = f := hf
  have hu : ∀ᵐ x ∂μ, ‖(V f) x‖ ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f P.preserves,
      P.preserves.quasiMeasurePreserving.ae hb] with x hx he
    change ‖(Lp.compMeasurePreserving P.T P.preserves f) x‖ ≤ 1
    rw [hx]
    exact he
  let a := (2 : ℂ)⁻¹ • (f + V f)
  let b := (2 : ℂ)⁻¹ • (f - V f)
  have ha : U P a = (1 : ℂ) • a := by
    rw [hV, one_smul]
    unfold a
    rw [map_smul, map_add, hv, add_comm]
  have hneg : U N b = (-1 : ℂ) • b := by
    rw [hN, neg_one_smul]
    unfold b
    rw [map_smul, map_sub, hv, ← neg_sub, smul_neg]
  have hba : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := by
    filter_upwards [hb, hu, Lp.coeFn_smul ((2 : ℂ)⁻¹) (f + V f),
      Lp.coeFn_add f (V f)] with x hx hy hs ha'
    simp only [a, hs, Pi.smul_apply, ha', Pi.add_apply, norm_smul, norm_inv, Complex.norm_two]
    linarith [norm_add_le (f x) (V f x)]
  have hbb : ∀ᵐ x ∂μ, ‖b x‖ ≤ 1 := by
    filter_upwards [hb, hu, Lp.coeFn_smul ((2 : ℂ)⁻¹) (f - V f),
      Lp.coeFn_sub f (V f)] with x hx hy hs hb'
    simp only [b, hs, Pi.smul_apply, hb', Pi.sub_apply, norm_smul, norm_inv, Complex.norm_two]
    linarith [norm_sub_le (f x) (V f x)]
  have h₁ := (rigidity P hi norm_one a ha hba).1
  obtain ⟨h₂,h₀⟩ := rigidity N hi (by simp) b hneg hbb
  have bzero : b = 0 := by
    apply all_zero N
    intro i
    by_cases he : i = (0,0)
    · rw [he]
      exact h₀ (by norm_num)
    · exact h₂ i he
  let z := P.F a (0,0)
  have hact : a = constant μ z := by
    apply same_coefficients P
    intro i
    rw [hconst]
    split
    · next he => rw [he]
    · next he => exact h₁ i he
  have hs : a + b = f := by
    unfold a b
    rw [← smul_add, show f + V f + (f - V f) = (2 : ℂ) • f by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [bzero, add_zero, hact] at hs
  refine ⟨z, ?_⟩
  rw [← hs]
  exact (memLp_const (μ := μ) (p := 2) z).coeFn_toLp

#print axioms square_rigidity

end Criterion
