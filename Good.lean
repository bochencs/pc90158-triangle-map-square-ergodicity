import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Ring

open MeasureTheory Finset Function
open scoped ENNReal
noncomputable section
namespace Good

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (c : ℂ) (N : ℕ)
  (a f : X → ℂ) (B : Set X) {μ : Measure X}

/-- A start is discarded if at least one of the N forward observations lies in B. -/
def bad : Set X := ⋃ j ∈ range N, ((⇑T)^[j]) ⁻¹' B

theorem bad_measure (hT : MeasurePreserving T μ μ) :
    μ (bad T N B) ≤ N * μ B := by
  refine (measure_biUnion_finset_le (range N) (fun j => ((⇑T)^[j]) ⁻¹' B)).trans ?_
  calc
    _ ≤ ∑ _j ∈ range N, μ B := sum_le_sum fun j _ => (hT.iterate j).measure_preimage_le B
    _ = _ := by simp [nsmul_eq_mul]

theorem measurable_bad (hB : MeasurableSet B) : MeasurableSet (bad T N B) := by
  apply MeasurableSet.biUnion (range N).countable_toSet
  exact fun j _ => hB.preimage (T.measurable.iterate j)

/-- Backwards Cesàro average with a unitary scalar twist. -/
def average : X → ℂ :=
  (N : ℂ)⁻¹ • ∑ j ∈ range N, c ^ j • (a ∘ (⇑T.symm)^[j])

theorem average_apply (x : X) :
    average T c N a x =
    (N : ℂ)⁻¹ * ∑ j ∈ range N, c ^ j * a ((⇑T.symm)^[j] x) := by
  simp [average, Finset.sum_apply]

theorem vanishes {x : X} (hx : x ∈ B) :
    average T c N ((bad T N B)ᶜ.indicator f) x = 0 := by
  rw [average_apply, sum_eq_zero, mul_zero]
  intro j hj
  have inv : LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  have hit : (⇑T.symm)^[j] x ∈ bad T N B := by
    refine Set.mem_iUnion₂.mpr ⟨j, hj, ?_⟩
    exact Set.mem_preimage.mpr (by rw [inv.iterate j x]; exact hx)
  rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hit), mul_zero]

/-- The exact endpoint identity holds for all input functions, even before discarding
any starts or assuming that the map preserves measure. -/
theorem endpoints :
    (average T c N a ∘ T) - c • average T c N a =
      (N : ℂ)⁻¹ • ((a ∘ T) - c ^ N • (a ∘ ((⇑T.symm)^[N] ∘ T))) := by
  funext x
  simp only [Pi.sub_apply, comp_apply, Pi.smul_apply, smul_eq_mul, average_apply]
  let u := fun j : ℕ => c ^ j * a ((⇑T.symm)^[j] (T x))
  have hstep (j : ℕ) : u (j + 1) = c * (c ^ j * a ((⇑T.symm)^[j] x)) := by
    simp only [u, iterate_succ_apply, T.symm_apply_apply, pow_succ]
    ring
  have h := sum_range_sub' u N
  simp only [hstep, sum_sub_distrib, ← mul_sum] at h
  rw [mul_left_comm c, ← mul_sub]
  simpa only [u, pow_zero, one_mul, iterate_zero_apply] using
    congrArg ((N : ℂ)⁻¹ * ·) h

theorem average_sub :
    average T c N (a - f) = average T c N a - average T c N f := by
  funext x
  simp only [Pi.sub_apply, average_apply, mul_sub, sum_sub_distrib]

theorem average_fixed (hT : MeasurePreserving T μ μ) (hN : 0 < N)
    (hf : (f ∘ T) =ᵐ[μ] c • f) :
    average T c N f =ᵐ[μ] f := by
  have he (j : ℕ) : ∀ᵐ x ∂μ, c ^ j * f ((⇑T.symm)^[j] x) = f x := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih, (((MeasurePreserving.symm T hT).iterate (j+1)).quasiMeasurePreserving.ae
          (p := fun y => f (T y) = c * f y) hf)] with x hx he
      rw [pow_succ, mul_assoc, ← he, iterate_succ_apply', T.apply_symm_apply]
      exact hx
  have ha : ∀ᵐ x ∂μ, ∀ j ∈ range N, c ^ j * f ((⇑T.symm)^[j] x) = f x :=
    (Filter.eventually_all_finset _).mpr fun j _ => he j
  filter_upwards [ha] with x hx
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [average_apply, sum_congr rfl hx, sum_const, card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn]

private theorem inv_enorm (hN : 0 < N) : ‖(N : ℂ)⁻¹‖ₑ = (N : ℝ≥0∞)⁻¹ := by
  rw [← ofReal_norm, norm_inv, Complex.norm_natCast,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast]

theorem average_bound (hN : 0 < N) (hc : ‖c‖ = 1) {H : ℝ} (x : X)
    (ha : ∀ j ∈ range N, ‖a ((⇑T.symm)^[j] x)‖ ≤ H) : ‖average T c N a x‖ ≤ H := by
  rw [average_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hn).le).trans ?_
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ _j ∈ range N, H := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hn).le
      apply sum_le_sum
      intro j hj
      simpa only [norm_mul, norm_pow, hc, one_pow, one_mul] using ha j hj
    _ = H := by rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']

theorem average_contracts (hT : MeasurePreserving T μ μ) (hN : 0 < N) (hc : ‖c‖ = 1)
    (ha : AEStronglyMeasurable a μ) :
    eLpNorm (average T c N a) 2 μ ≤ eLpNorm a 2 μ := by
  rw [average, eLpNorm_const_smul, inv_enorm N hN]
  have hp : 1 ≤ (2 : ℝ≥0∞) := by norm_num
  refine (mul_le_mul_right (eLpNorm_sum_le hp) _).trans ?_
  simp only [eLpNorm_const_smul, eLpNorm_comp_measurePreserving ha
    ((MeasurePreserving.symm T hT).iterate _), ← ofReal_norm, norm_pow, hc, one_pow,
    ENNReal.ofReal_one, one_mul, sum_const, card_range, nsmul_eq_mul]
  exact (ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hN.ne')
      (ENNReal.natCast_ne_top N)).le

theorem residual_bound (hT : MeasurePreserving T μ μ) (hN : 0 < N) (hc : ‖c‖ = 1)
    (ha : AEStronglyMeasurable a μ) :
    eLpNorm ((average T c N a ∘ T) - c • average T c N a) 2 μ ≤
      (N : ℝ≥0∞)⁻¹ * (2 * eLpNorm a 2 μ) := by
  rw [endpoints, eLpNorm_const_smul, inv_enorm N hN]
  have hp : 1 ≤ (2 : ℝ≥0∞) := by norm_num
  apply mul_le_mul_right
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving ha hT,
    eLpNorm_comp_measurePreserving ha (((MeasurePreserving.symm T hT).iterate N).comp hT),
    ← ofReal_norm, norm_pow, hc, one_pow, ENNReal.ofReal_one, one_mul, two_mul]

/-- Subtracting the exact eigenfunction before telescoping makes both bounds depend
only on the discarded part. The eigenrelation need only hold almost everywhere. -/
theorem improved_bounds (hT : MeasurePreserving T μ μ) (hN : 0 < N) (hc : ‖c‖ = 1)
    (hf : (f ∘ T) =ᵐ[μ] c • f) (ha : AEStronglyMeasurable (a - f) μ) :
    eLpNorm (average T c N a - f) 2 μ ≤ eLpNorm (a - f) 2 μ ∧
    eLpNorm ((average T c N a ∘ T) - c • average T c N a) 2 μ ≤
      (N : ℝ≥0∞)⁻¹ * (2 * eLpNorm (a - f) 2 μ) := by
  have h : average T c N (a - f) =ᵐ[μ] average T c N a - f := by
    rw [average_sub]
    exact Filter.EventuallyEq.rfl.sub (average_fixed T c N f hT hN hf)
  constructor
  · rw [← eLpNorm_congr_ae h]
    exact average_contracts T c N (a - f) hT hN hc ha
  · have hres : (average T c N (a - f) ∘ T) - c • average T c N (a - f) =ᵐ[μ]
        (average T c N a ∘ T) - c • average T c N a := by
      filter_upwards [h, h.comp_tendsto hT.quasiMeasurePreserving.tendsto_ae, hf] with x hx hy hz
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, comp_apply] at *
      rw [hx, hy, hz]
      ring
    rw [← eLpNorm_congr_ae hres]
    exact residual_bound T c N (a - f) hT hN hc ha

theorem discarded_bound (hT : MeasurePreserving T μ μ) (hB : MeasurableSet B)
    (hf : AEStronglyMeasurable f μ) {H : ℝ} (hH : 0 ≤ H) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ H) :
    eLpNorm ((bad T N B)ᶜ.indicator f - f) 2 μ ≤
      ENNReal.ofReal H * ((N : ℝ≥0∞) * μ B) ^ (1 / 2 : ℝ) := by
  have hbad := measurable_bad T N B hB
  rw [Set.indicator_compl, sub_right_comm, sub_self, zero_sub, eLpNorm_neg]
  calc
    _ ≤ eLpNorm ((bad T N B).indicator (fun _ => H)) 2 μ := by
      apply eLpNorm_mono_ae (hf.indicator hbad)
      filter_upwards [hb] with x hx
      by_cases hs : x ∈ bad T N B
      · simpa only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg hH] using hx
      · simp only [Set.indicator_of_notMem hs, norm_zero, le_refl]
    _ ≤ _ := by
      rw [eLpNorm_indicator_const hbad.nullMeasurableSet (by norm_num) (by norm_num),
          ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hH, ENNReal.toReal_ofNat]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (bad_measure T N B hT) (by norm_num)) _

theorem average_measurable (hT : MeasurePreserving T μ μ) (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (average T c N a) μ := by
  apply AEStronglyMeasurable.const_smul
  apply Finset.aestronglyMeasurable_sum
  exact fun j _ => (ha.comp_measurePreserving ((MeasurePreserving.symm T hT).iterate j)).const_smul _

/-- Good segments for a bounded measurable eigenfunction on any invertible
measure-preserving system. Here Δ = H √(N μ(B)). -/
theorem good_segments (hT : MeasurePreserving T μ μ) (hN : 0 < N) (hc : ‖c‖ = 1)
    (hB : MeasurableSet B) (hf : AEStronglyMeasurable f μ) (he : (f ∘ T) =ᵐ[μ] c • f)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ H) :
    let g := average T c N ((bad T N B)ᶜ.indicator f)
    let Δ := ENNReal.ofReal H * ((N : ℝ≥0∞) * μ B) ^ (1 / 2 : ℝ)
    AEStronglyMeasurable g μ ∧ (∀ x ∈ B, g x = 0) ∧ (∀ᵐ x ∂μ, ‖g x‖ ≤ H) ∧
    eLpNorm (g - f) 2 μ ≤ Δ ∧
    eLpNorm ((g ∘ T) - c • g) 2 μ ≤ (N : ℝ≥0∞)⁻¹ * (2 * Δ) := by
  let a := (bad T N B)ᶜ.indicator f
  have ha : AEStronglyMeasurable a μ := hf.indicator (measurable_bad T N B hB).compl
  have hΔ := discarded_bound T N f B hT hB hf hH hb
  obtain ⟨h₁, h₂⟩ := improved_bounds T c N a f hT hN hc he (ha.sub hf)
  refine ⟨average_measurable T c N a hT ha, fun _ hx => vanishes T c N f B hx, ?_,
          h₁.trans hΔ, h₂.trans (mul_le_mul_right (mul_le_mul_right hΔ _) _)⟩
  have hab : ∀ᵐ x ∂μ, ‖a x‖ ≤ H := by
    filter_upwards [hb] with x hx
    by_cases h : x ∈ (bad T N B)ᶜ
    · simpa only [a, Set.indicator_of_mem h] using hx
    · simpa only [a, Set.indicator_of_notMem h, norm_zero] using hH
  have hq : ∀ᵐ x ∂μ, ∀ j ∈ range N, ‖a ((⇑T.symm)^[j] x)‖ ≤ H :=
    (Filter.eventually_all_finset _).mpr fun j _ =>
      ((MeasurePreserving.symm T hT).iterate j).quasiMeasurePreserving.ae hab
  filter_upwards [hq] with x hx
  exact average_bound T c N a hN hc x hx

end Good
#print axioms Good.good_segments
