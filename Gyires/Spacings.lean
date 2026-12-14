import Gyires.Analytic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration

/-! The exponential spacings identity in Appendix B. We compute the CDF by
convolution. No order statistic theorem or distribution bound is assumed. -/
noncomputable section
namespace Gyires.Analytic
open MeasureTheory ProbabilityTheory Set Real Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma exp_scaled {X : Ω → ℝ} (hm : Measurable X)
    (h : μ.map X = expMeasure 1) {r : ℝ} (hr : 0 < r) :
    μ.map (fun a => X a / r) = expMeasure r := by
  haveI := isProbabilityMeasure_expMeasure hr
  haveI := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (hm.div_const _) measurableSet_Iic,
    show (fun a => X a / r) ⁻¹' Iic t = X ⁻¹' Iic (t*r) from
      Set.ext fun a => div_le_iff₀ hr, ← Measure.map_apply hm measurableSet_Iic,h]
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (expMeasure 1).real (Iic (t*r)) = (expMeasure r).real (Iic t)
  rw [← cdf_eq_real,← cdf_eq_real,cdf_expMeasure_eq (by norm_num),cdf_expMeasure_eq hr,
    one_mul]
  simp only [mul_nonneg_iff_of_pos_right hr]
  rw [mul_comm t r]

lemma convolution {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (h : IndepFun X Y μ) (t : ℝ) :
    μ.real {a | X a + Y a ≤ t} = ∫ x, μ.real {a | Y a ≤ t-x} ∂μ.map X := by
  let E : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ t}
  have he : MeasurableSet E := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hh := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp h
  have heq : μ.real {a | X a + Y a ≤ t} = ((μ.map X).prod (μ.map Y)).real E := by
    rw [← hh,Measure.real,Measure.real, Measure.map_apply (hx.prodMk hy) he]
    rfl
  rw [heq, ← integral_indicator_one he, integral_prod (E.indicator 1) (by exact (integrable_const (1:ℝ)).indicator he)]
  apply integral_congr_ae
  filter_upwards with x
  have hset : (fun y => E.indicator (1 : ℝ × ℝ → ℝ) (x,y)) =
      (Iic (t-x)).indicator 1 := by
    ext y
    simp only [indicator,E,mem_setOf_eq,mem_Iic,Pi.one_apply,le_sub_iff_add_le,add_comm y x]
  rw [hset,integral_indicator_one measurableSet_Iic,Measure.real,Measure.map_apply hy measurableSet_Iic]
  rfl

lemma spacing_integral (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Icc 0 t, ((n:ℝ)+1)*exp (-(((n:ℝ)+1)*x)) * (1-exp (-(t-x)))^n) =
      (1-exp (-t))^(n+1) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
  have hd (x : ℝ) : HasDerivAt (fun u => -((exp (-u)-exp (-t))^(n+1)))
      (((n:ℝ)+1)*exp (-(((n:ℝ)+1)*x)) * (1-exp (-(t-x)))^n) x := by
    have hd := (((((hasDerivAt_id' x).neg.exp).sub_const (exp (-t))).pow (n+1)).neg)
    convert hd using 1
    simp only [Nat.cast_succ,Nat.add_sub_cancel,Pi.neg_apply]
    rw [show -(((n:ℝ)+1)*x) = (n:ℝ)*(-x) + (-x) by ring,exp_add,exp_nat_mul]
    have hh : exp (-x)-exp (-t) = exp (-x)*(1-exp (-(t-x))) := by
      rw [mul_sub,mul_one,← exp_add,show -x + -(t-x) = -t by ring]
    rw [hh,mul_pow]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma step_spacing (n : ℕ) (t : ℝ) :
    (∫ x, (if 0 ≤ t-x then (1-exp (-(t-x)))^n else 0)
      ∂expMeasure ((n:ℝ)+1)) =
    if 0 ≤ t then (1-exp (-t))^(n+1) else 0 := by
  let r := (n:ℝ)+1
  change (∫ x, (if 0 ≤ t-x then (1-exp (-(t-x)))^n else 0)
    ∂volume.withDensity (exponentialPDF r)) = _
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun x =>
    by rw [exponentialPDF_eq]; exact ENNReal.ofReal_lt_top)]
  let f := fun x => r * exp (-(r*x)) * (1-exp (-(t-x)))^n
  have h : (fun x => (exponentialPDF r x).toReal •
      (if 0 ≤ t-x then (1-exp (-(t-x)))^n else 0)) = (Icc 0 t).indicator f := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [indicator,mem_Icc,hx,true_and,exponentialPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by dsimp [r]; positivity : 0 ≤ r * exp (-(r*x))),
        smul_eq_mul,sub_nonneg,f]
      split <;> simp
    simp [indicator,mem_Icc,hx,exponentialPDF_of_neg (lt_of_not_ge hx)]
  rw [h,integral_indicator measurableSet_Icc]
  split
  · exact spacing_integral n t (by assumption)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge (by assumption)),setIntegral_empty]

theorem spacing_cdf {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (n : ℕ)
    (hl : ∀ i < n, μ.map (X i) = expMeasure 1) (t : ℝ) :
    μ.real {a | (∑ i ∈ Finset.range n, X i a / ((i:ℝ)+1)) ≤ t} =
      if 0 ≤ t then (1-exp (-t))^n else 0 := by
  let Y := fun (i : ℕ) a => X i a / ((i:ℝ)+1)
  have hY (i : ℕ) : Measurable (Y i) := (hm i).div_const _
  have hI : iIndepFun Y μ := hi.comp (fun (i : ℕ) (x : ℝ) => x / ((i:ℝ)+1))
    (fun i => measurable_id.div_const _)
  induction n generalizing t with
  | zero =>
    by_cases ht : 0 ≤ t <;> simp [ht]
  | succ n ih =>
    have hh := (hI.indepFun_finset_sum_of_notMem hY (Finset.notMem_range_self (n := n))).symm
    have hs : Measurable (∑ i ∈ Finset.range n, Y i) := by
      rw [show (∑ i ∈ Finset.range n, Y i) = fun a => ∑ i ∈ Finset.range n, Y i a
        from funext fun a => Finset.sum_apply _ _ _]
      exact Finset.measurable_sum _ (fun i _ => hY i)
    have hx := exp_scaled (hm n) (hl n (by omega)) (show (0:ℝ) < n+1 by positivity)
    change μ.map (Y n) = _ at hx
    have h := convolution (hY n) hs hh t
    simp only [hx, Finset.sum_apply] at h
    change μ.real {a | (∑ i ∈ Finset.range (n+1), Y i a) ≤ t} = _
    simp only [Finset.sum_range_succ,add_comm _ (Y n _)]
    rw [h]
    refine Eq.trans ?_ (step_spacing n t)
    apply integral_congr_ae
    filter_upwards with x
    exact ih (fun i h => hl i (by omega)) (t-x)


theorem law_of_spacings {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) {n : ℕ}
    (hl : ∀ i < n, μ.map (X i) = expMeasure 1) {S : Ω → ℝ}
    (hS : ∀ᵐ a ∂μ, (∑ i ∈ Finset.range n, X i a / ((i:ℝ)+1)) ≤ S a) :
    DominatesMax μ S n := by
  intro t ht
  have hh := spacing_cdf hm hi n hl t
  rw [if_pos ht.le] at hh
  refine le_trans ?_ hh.le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hS] with a ha
  exact fun (hb : S a < t) => ha.trans hb.le

end Gyires.Analytic
