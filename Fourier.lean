import Energy
import Mixed

/-! Fourier identification of the bounded operator form and application of
the positive-form convergence argument.  Coordinates are indexed by
(position frequency, momentum frequency). -/

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section
namespace Fourier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Index := ℤ × ℤ

def reindex : Index ≃ Index where
  toFun i := (i.1, i.2 + i.1)
  invFun i := (i.1, i.2 - i.1)
  left_inv i := by simp
  right_inv i := by simp

/-- Real Parseval identity, including convergence. -/
def Parseval (F : H → Index → ℂ) : Prop :=
  ∀ x y : H, HasSum (fun i => (star (F x i) * F y i).re) ⟪x, y⟫

/-- The three coefficient formulas required of the operators. -/
structure Symbols (F : H → Index → ℂ) (d : Energy.Data H) (m : ℤ) (ε : ℝ) : Prop where
  shear : ∀ (x : H) (i : Index), F (d.S x) (reindex i) = F x i
  threshold : ∀ (x : H) (i : Index), F (d.P x) i = if m ≤ i.2 then F x i else 0
  diff : ∀ (x : H) (i : Index), F (d.R x) i = ((ε * (i.1 : ℝ) : ℝ) : ℂ) * F (d.A x) i

variable {F : H → Index → ℂ} {d : Energy.Data H} {m : ℤ} {ε : ℝ}

/-- Reindex the sheared term and use the multiplier formula.
No summability of the limiting vector's weighted energy is assumed. -/
theorem hasSum_pairing (hF : Parseval F) (h : Symbols F d m ε) (he : 0 < ε)
    (x y : H) :
    HasSum (Mixed.pairing (Mixed.weight m) (F x) (F (d.A y))) (d.form x y / ε) := by
  have h₁ := reindex.hasSum_iff.mpr (hF (d.P (d.S x)) (d.S (d.R y)))
  have h₂ := hF (d.P x) (d.R y)
  refine HasSum.congr_fun ((h₁.sub h₂).div_const ε) ?_
  intro i
  simp only [Function.comp_apply, h.threshold, h.shear, h.diff,
    Mixed.pairing, Mixed.weight]
  rw [eq_div_iff he.ne']
  rw [show (reindex i).2 = i.2 + i.1 from rfl]
  split_ifs <;>
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] <;>
    ring

theorem hasSum_cost (hF : Parseval F) (h : Symbols F d m ε) (he : 0 < ε)
    (y : H) :
    HasSum (Mixed.cost (Mixed.weight m) (F (d.A y))) (d.form (d.A y) y / ε) := by
  refine HasSum.congr_fun (hasSum_pairing hF h he (d.A y) y) ?_
  intro i
  simp only [Mixed.pairing, Mixed.cost, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- One scale of the approximation construction, with the analytic bounds
from the good-orbit lemma. -/
structure Scale (F : H → Index → ℂ) (f : H) (m : ℤ) where
  t : ℝ
  ε : ℝ
  d : Energy.Data H
  g : H
  ht : 0 < t
  ht' : t ≤ 1
  he : 0 < ε
  symbols : Symbols F d m ε
  hf : d.S f = d.W f
  ha : d.W (d.A g) = d.A (d.W g)
  hr : d.W (d.R g) = d.R (d.W g)
  hs : ‖d.R f‖ ≤ t^2
  hp : ‖d.R (d.P (d.S f))‖ ≤ t^2
  hc : ‖g - f‖ ≤ 4 * t
  hl : t * ‖d.residual g‖ ≤ 8 * ε

theorem approx_limit {f : H} (s : ℕ → Scale F f m)
    (ht : Tendsto (fun j => (s j).t) atTop (𝓝 0))
    (ha : Tendsto (fun j => (s j).d.A f) atTop (𝓝 f)) :
    Tendsto (fun j => (s j).d.A (s j).g) atTop (𝓝 f) := by
  have h : Tendsto (fun j => (s j).d.A (s j).g - (s j).d.A f) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => 4 * (s j).t) ?_ ?_
    · intro j
      rw [← map_sub]
      exact ((s j).d.normA _).trans (s j).hc
    · simpa using ht.const_mul 4
  simpa using h.add ha

/-- With the Fourier rules and a family of good approximations at each
threshold, the positive form forces all nonzero position modes to vanish. -/
theorem no_position_modes (f : H) (hF : Parseval F)
    (hcont : ∀ i, Continuous (fun x => F x i))
    (h : ∀ m : ℤ, ∃ s : ℕ → Scale F f m,
      Tendsto (fun j => (s j).t) atTop (𝓝 0) ∧
      Tendsto (fun j => (s j).d.A f) atTop (𝓝 f)) :
    ∀ (k n : ℤ), k ≠ 0 → F f (k, n) = 0 := by
  apply Mixed.no_position_modes
  intro m
  obtain ⟨s, ht, ha⟩ := h m
  have bounds (j : ℕ) :=
    (s j).d.quantitative f (s j).g (s j).ht (s j).ht' (s j).he
      (s j).hf (s j).ha (s j).hr (s j).hs (s j).hp (s j).hc (s j).hl
  have cost (j : ℕ) := hasSum_cost hF (s j).symbols (s j).he (s j).g
  have pair (j : ℕ) := hasSum_pairing hF (s j).symbols (s j).he f (s j).g
  refine ⟨fun j => F ((s j).d.A (s j).g), 80, ?_, fun j => (cost j).summable,
    ?_, fun j => (pair j).summable, ?_⟩
  · intro i
    exact ((hcont i).tendsto f).comp (approx_limit s ht ha)
  · intro j
    rw [(cost j).tsum_eq]
    exact (le_abs_self _).trans (bounds j).1
  · refine squeeze_zero_norm (a := fun j => 8 * (s j).t) ?_ ?_
    · intro j
      rw [(pair j).tsum_eq, Real.norm_eq_abs]
      exact (bounds j).2
    · simpa using ht.const_mul 8

#print axioms no_position_modes

/-- For a fixed threshold, the shear, twisted inverse kick and projection
are fixed. Only the two averaging and difference operators vary with ε.
Values of the family outside (0,1/8) play no role. -/
structure Family (F : H → Index → ℂ) (f : H) (m : ℤ) where
  S : H →ₗ[ℝ] H
  W : H →ₗ[ℝ] H
  P : H →ₗ[ℝ] H
  d : ℝ → Energy.Data H
  fixed : ∀ ε : ℝ, 0 < ε → ε < 1/8 → (d ε).S = S ∧ (d ε).W = W ∧ (d ε).P = P
  symbols : ∀ ε : ℝ, 0 < ε → ε < 1/8 → Symbols F (d ε) m ε
  avg : ∀ x, Tendsto (fun ε => (d ε).A x) (𝓝[>] 0) (𝓝 x)
  diff : ∀ x, Tendsto (fun ε => (d ε).R x) (𝓝[>] 0) (𝓝 0)
  eigen : S f = W f
  good : ∀ t ε : ℝ, 0 < t → t ≤ 1 → 0 < ε → ε ≤ t^2 → ε < 1/8 →
    ∃ g : H, W ((d ε).A g) = (d ε).A (W g) ∧ W ((d ε).R g) = (d ε).R (W g) ∧
      ‖g - f‖ ≤ 4 * t ∧ t * ‖S g - W g‖ ≤ 8 * ε

variable {f : H}

/-- First choose the averaging scale from the strong limits on the
two fixed test vectors. The changing good vector is chosen afterwards. -/
theorem Family.select (a : Family F f m) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ s : Scale F f m, s.t = t ∧ ‖s.d.A f - f‖ ≤ t := by
  have ht₂ := pow_pos ht 2
  have hr (x : H) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(a.d ε).R x‖ ≤ t ^ 2 :=
    (a.diff x).norm.eventually_le_const (by simpa only [norm_zero] using ht₂)
  have ha := (tendsto_iff_norm_sub_tendsto_zero.mp (a.avg f)).eventually_le_const ht
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hex : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ t^2 ∧ ε < 1/8 ∧
      ‖(a.d ε).A f - f‖ ≤ t ∧ ‖(a.d ε).R f‖ ≤ t^2 ∧
      ‖(a.d ε).R (a.P (a.S f))‖ ≤ t^2 := by
    filter_upwards [eventually_mem_nhdsWithin, hid.eventually_le_const ht₂,
      hid.eventually_lt_const (show (0 : ℝ) < 1/8 by norm_num), ha, hr f, hr (a.P (a.S f))]
      with ε hε he he' hav h₁ h₂
    exact ⟨hε, he, he', hav, h₁, h₂⟩
  obtain ⟨ε, hε, he, he', hav, h₁, h₂⟩ := hex.exists
  obtain ⟨hS, hW, hP⟩ := a.fixed ε hε he'
  obtain ⟨g, hg, hg', hc, hl⟩ := a.good t ε ht ht' hε he he'
  refine ⟨⟨t, ε, a.d ε, g, ht, ht', hε, a.symbols ε hε he', ?_, ?_, ?_, h₁,
    ?_, hc, ?_⟩, rfl, hav⟩
  · rw [hS, hW, a.eigen]
  · rw [hW, hg]
  · rw [hW, hg']
  · rwa [hP, hS]
  · rwa [Energy.Data.residual, hS, hW]

theorem family_rigidity (f : H) (hF : Parseval F)
    (hcont : ∀ i, Continuous (fun x => F x i))
    (families : ∀ m, Family F f m) :
    ∀ (k n : ℤ), k ≠ 0 → F f (k, n) = 0 := by
  apply no_position_modes f hF hcont
  intro m
  obtain ⟨v, _, hv, hv₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let t (j : ℕ) := min 1 (v j)
  have ht (j : ℕ) : 0 < t j := lt_min zero_lt_one (hv j)
  have ht' (j : ℕ) : t j ≤ 1 := min_le_left _ _
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    simpa only [t, min_eq_right zero_le_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).min hv₀
  choose s he ha using fun j => (families m).select (t j) (ht j) (ht' j)
  refine ⟨s, ?_, ?_⟩
  · simpa only [he] using ht₀
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) ha ht₀)

#print axioms family_rigidity

end Fourier
