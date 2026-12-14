import Gyires.Padding
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Appendix B. The probability estimates after the distributional reduction.
The identity for the expected log ratio and the law of the marked
quotient are separate inputs. No such inputs occur in Cert.appendix_B. -/
noncomputable section
namespace Gyires.Analytic
open Real MeasureTheory Set Filter

lemma eight : exp 8 < 3000 := by
  have hh := pow_lt_pow_left₀ Real.exp_one_lt_d9 (exp_pos 1).le (by decide : (8:ℕ) ≠ 0)
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith

lemma third : (200:ℝ) < exp (16/3) := by
  have hh := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (5:ℕ) ≠ 0)
  rw [← exp_nat_mul] at hh
  norm_num at hh
  have ht : (25:ℝ)/18 ≤ exp (1/3) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  rw [show (16:ℝ)/3 = 5+1/3 by norm_num,exp_add]
  nlinarith

lemma log8 : 41/20 < log 8 := by
  have hh := log_pow 2 3
  norm_num at hh
  linarith [Real.log_two_gt_d9]

lemma rare (n : ℕ) (hn : n = 16384) : (1 - exp (-8))^n < 1/200 := by
  have h0 : 0 ≤ 1 - exp (-8) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have hh := pow_le_pow_left₀ h0 (show 1-exp (-8) ≤ exp (-exp (-8)) by
    linarith [Real.add_one_le_exp (-exp (-8))]) n
  rw [← exp_nat_mul] at hh
  refine hh.trans_lt (lt_of_le_of_lt (Real.exp_monotone (show ((n:ℝ):ℝ)* -exp (-8) ≤
    -(16/3) by
      rw [exp_neg,hn]; push_cast
      have h := one_div_le_one_div_of_le (exp_pos 8) eight.le
      rw [one_div,one_div] at h
      linarith only [h])) ?_)
  rw [exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) third

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {S : Ω → ℝ}

def DominatesMax (μ : Measure Ω) (S : Ω → ℝ) (n : ℕ) :=
  ∀ t : ℝ, 0 < t → μ.real {a | S a < t} ≤ (1 - exp (-t))^n

omit [IsProbabilityMeasure μ] in
theorem negative_part {n : ℕ} (hn : 0 < n) (hp : ∀ a, 0 < S a)
    (hi : Integrable (fun a => log (S a)) μ) (hc : DominatesMax μ S n) :
    (∫ a, max (-log (S a)) 0 ∂μ) ≤ 1/(n:ℝ) := by
  have h0 : -(n:ℝ) < 0 := by exact neg_neg_of_pos (by exact_mod_cast hn)
  rw [hi.neg_part.integral_eq_integral_meas_lt (Eventually.of_forall (fun _ => le_max_right _ _))]
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun _ => measureReal_nonneg))
    (integrableOn_exp_mul_Ioi h0 0) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change μ.real {a | t < max (-log (S a)) 0} ≤ exp (-(n:ℝ)*t)
    have he : {a | t < max (-log (S a)) 0} = {a | S a < exp (-t)} := by
      ext a; simp only [mem_setOf_eq,lt_max_iff,ht'.not_gt,or_false,← log_lt_iff_lt_exp (hp a)]
      constructor <;> intro h <;> linarith
    rw [he,neg_mul,neg_mul_eq_mul_neg,exp_nat_mul]
    apply (hc _ (exp_pos _)).trans
    exact pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      have := exp_pos (-t); linarith))) (by linarith [Real.add_one_le_exp (-exp (-t))]) _
  rw [integral_exp_mul_Ioi h0]
  simp

theorem expected_log_S (hp : ∀ a, 0 < S a) (hm : Measurable S)
    (hi : Integrable (fun a => log (S a)) μ) (hc : DominatesMax μ S 16384) :
    8159/4000 - 1/16384 < ∫ a, log (S a) ∂μ := by
  let E := {a | S a < 8}
  have he : MeasurableSet E := measurableSet_lt hm measurable_const
  have hn := negative_part (by decide) hp hi hc
  have ht : μ.real E < 1/200 := (hc 8 (by norm_num)).trans_lt (rare _ rfl)
  have hu : 199/200 < μ.real Eᶜ := by
    rw [measureReal_compl he,show μ.real univ = 1 by simp]; linarith
  have hl : (∫ a, Eᶜ.indicator (fun _ => log 8) a ∂μ) ≤
      ∫ a, log (S a) + max (-log (S a)) 0 ∂μ := by
    refine integral_mono ((integrable_const _).indicator he.compl) (hi.add hi.neg_part) ?_
    intro a
    by_cases ha : a ∈ Eᶜ
    · rw [indicator_of_mem ha]
      exact (log_le_log (by norm_num) (le_of_not_gt ha)).trans
        (le_add_of_nonneg_right (le_max_right _ _))
    rw [indicator_of_notMem ha]
    linarith [le_max_left (-log (S a)) 0]
  rw [integral_indicator_const _ he.compl,smul_eq_mul,integral_add hi hi.neg_part] at hl
  push_cast at hn
  linarith [mul_lt_mul_of_pos_left log8 (show 0 < μ.real Eᶜ by linarith)]

lemma log_step (x : ℝ) (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 := by
  have hy : 0 < x+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x ((x+1)/x),mul_div_cancel₀ _ hx.ne',mul_one] at hh
  linarith

lemma log_factorial (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n + 1 ≤ log (n.factorial:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),Nat.cast_add_one]
    linarith [log_step _ hp]

lemma mean_log {T : Ω → ℝ} {m : ℝ} (hm : 0 < m) (ht : ∀ a, 0 < T a)
    (hi : Integrable T μ) (hl : Integrable (fun a => log (T a)) μ)
    (he : ∫ a, T a ∂μ = m) : (∫ a, log (T a) ∂μ) ≤ log m := by
  have h : (∫ a, log (T a) - log m ∂μ) ≤ ∫ a, T a / m - 1 ∂μ := by
    apply integral_mono (hl.sub (integrable_const _)) ((hi.div_const _).sub (integrable_const _))
    intro a
    simpa only [log_div (ht a).ne' hm.ne'] using log_le_sub_one_of_pos (div_pos (ht a) hm)
  rw [integral_sub hl (integrable_const _),integral_sub (hi.div_const _) (integrable_const _),
    integral_const,integral_const,integral_div,he,measureReal_univ_eq_one,one_smul,one_smul,
    div_self hm.ne',sub_self] at h
  exact sub_nonpos.mp h

lemma deterministic {n : ℕ} (hn : 1 ≤ n) {γ ψ : ℝ} (hg : 0 ≤ γ)
    (hψ : ψ ≤ log ((n:ℝ)+1)) :
    -2 * (n:ℝ) < log (n.factorial:ℝ) - n + γ - ((n:ℝ)-1)*ψ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < log ((n:ℝ)+1) := log_pos (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hψ (sub_nonneg.mpr ht),he,
    log_factorial n hn,log_step _ hp,hg]

theorem expected_log_R {n : ℕ} (hn : n = 16384) {γ ψ : ℝ} (hg : 0 ≤ γ)
    (hψ : ψ ≤ log ((n:ℝ)+1)) (hp : ∀ a, 0 < S a) (hm : Measurable S)
    (hi : Integrable (fun a => log (S a)) μ) (hc : DominatesMax μ S n) :
    650 < log (n.factorial:ℝ) - n + γ - ((n:ℝ)-1)*ψ + n * (∫ a, log (S a) ∂μ) := by
  have hd := deterministic (n := n) (by omega) hg hψ
  have hs := expected_log_S hp hm hi (hn ▸ hc)
  have h0 : (n:ℝ) = 16384 := by exact_mod_cast hn
  refine lt_trans ?_ (add_lt_add_right hd _)
  rw [h0]
  linarith only [hs]

open scoped ComplexOrder
open Matrix
theorem regularize {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1)
    (hr : 650 < log (ratio (realPer M) Finset.univ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ (∀ i, A i i = 1) ∧
      1 < ratio (realPer A) Finset.univ := by
  let m := n*(n-1)
  let t := (m:ℝ)⁻¹
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  have ht : 0 < t := inv_pos.mpr (by exact_mod_cast hm)
  have hq : 0 < 1+t := by positivity
  have hB : (M + (t:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ)).PosDef :=
    PosDef.posSemidef_add hp (PosDef.one.smul (Complex.zero_lt_real.mpr ht))
  refine ⟨_,hB.smul (inv_pos.mpr hq),?_,?_⟩
  · intro i
    simp [Matrix.smul_apply,hd,Complex.real_smul,← Complex.ofReal_add,← Complex.ofReal_one,
      ← Complex.ofReal_mul,hq.ne']
  have hR : 0 < ratio (realPer M) Finset.univ := by
    obtain ⟨u,h,hu⟩ := correlation_repr hp hd
    rw [h,ratio,deletion]
    exact div_pos (Finset.prod_pos fun _ _ => Words.gram_unit_pos u hu _) (pow_pos (Words.gram_unit_pos u hu _) _)
  have hb := correlation_perturbation (U := Finset.univ) hp hd ht.le (by simpa)
  rw [Finset.card_univ,Fintype.card_fin] at hb
  rw [scalar_invariance _ (inv_pos.mpr hq)]
  refine lt_of_lt_of_le ?_ hb
  rw [lt_div_iff₀ (pow_pos hq _),one_mul]
  apply (one_add_inv hm).trans
  exact (show (3:ℝ) < ratio (realPer M) Finset.univ from
    by linarith [log_le_sub_one_of_pos hR])

/-- Final implication in the analytic argument. The two probability spaces
can differ. The marked-root computation is isolated in hIdentity and hLaw. -/
theorem of_marked_identity {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {n : ℕ} (hn : n = 16384) {γ : ℝ} (hg : 0 ≤ γ)
    (M : Ξ → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ a, (M a).PosSemidef) (hd : ∀ a i, M a i i = 1)
    (hi : Integrable (fun a => log (ratio (realPer (M a)) Finset.univ)) ν)
    (hs : ∀ a, 0 < S a) (hm : Measurable S)
    (hl : Integrable (fun a => log (S a)) μ) (hLaw : DominatesMax μ S n)
    {T : Ω → ℝ} (ht : ∀ a, 0 < T a) (hti : Integrable T μ)
    (htl : Integrable (fun a => log (T a)) μ) (htm : ∫ a, T a ∂μ = (n:ℝ) + 1)
    (hIdentity : ∫ a, log (ratio (realPer (M a)) Finset.univ) ∂ν =
      log (n.factorial:ℝ) - n + γ - ((n:ℝ)-1)*(∫ a, log (T a) ∂μ) +
        n * (∫ a, log (S a) ∂μ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ (∀ i, A i i = 1) ∧
      1 < ratio (realPer A) Finset.univ := by
  have hψ := mean_log (by positivity) ht hti htl htm
  have hb := expected_log_R hn hg hψ hs hm hl hLaw
  have hex : ∃ a, 650 < log (ratio (realPer (M a)) Finset.univ) := by
    by_contra! h
    have h' := integral_mono hi (integrable_const (650:ℝ)) h
    rw [integral_const,measureReal_univ_eq_one,one_smul,hIdentity] at h'
    exact hb.not_ge h'
  obtain ⟨a,ha⟩ := hex
  exact regularize (by omega) _ (hp a) (hd a) ha

end Gyires.Analytic
