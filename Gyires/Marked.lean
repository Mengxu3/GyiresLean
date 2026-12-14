import Gyires.Spacings

/-! Probabilistic reduction for Appendix B. The isotropic logarithm
averages, factorization and marked-root formula are explicit hypotheses.
The numerical bounds and the spacing distribution are proved internally. -/
noncomputable section
namespace Gyires.Analytic
open MeasureTheory ProbabilityTheory Real Finset
open scoped ComplexOrder

variable {Ω Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Ξ} {σ : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {n : ℕ}

def marks (M : Matrix (Fin n) (Fin n) ℂ) :=
  ∑ i : Fin n, log (realPer M (univ.erase i) / realPer M univ)

lemma log_decompose (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hp : M.PosSemidef) (hd : ∀ i, M i i = 1) :
    log (ratio (realPer M) univ) = log (realPer M univ) + marks M := by
  have hq : ∀ S, 0 < realPer M S := by
    obtain ⟨u,rfl,hu⟩ := correlation_repr hp hd
    exact Words.gram_unit_pos u hu
  rw [ratio,deletion,log_div (prod_pos (fun i _ => hq (univ.erase i))).ne'
    (pow_pos (hq univ) _).ne',log_pow,log_prod _ _ (fun i _ => (hq _).ne'),marks]
  simp only [log_div (hq _).ne' (hq _).ne',sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
  ring

/-- Logarithmic average of the squared leading factor. The two averages
refer respectively to the projective point and the random form. -/
lemma expected_scale {C : Ξ → ℝ} {γ : ℝ} (F : Ξ → Z → ℝ)
    (hi : Integrable (Function.uncurry F) (ν.prod σ))
    (hc : ∀ᵐ a ∂ν, log (C a) = (n:ℝ) + ∫ z, F a z ∂σ)
    (hf : ∀ᵐ z ∂σ, (∫ a, F a z ∂ν) = -γ) :
    Integrable (fun a => log (C a)) ν ∧ (∫ a, log (C a) ∂ν) = (n:ℝ) - γ := by
  change (fun a => log (C a)) =ᵐ[ν] (fun a => (n:ℝ) + ∫ z, F a z ∂σ) at hc
  change (fun z => ∫ a, F a z ∂ν) =ᵐ[σ] fun _ => -γ at hf
  have ha : Integrable (fun a => ∫ z, F a z ∂σ) ν := hi.integral_prod_left
  refine ⟨((integrable_const (n:ℝ)).add ha).congr hc.symm,?_⟩
  rw [integral_congr_ae hc,integral_add (integrable_const _) ha,
    integral_integral_swap hi,integral_congr_ae hf]
  simp [sub_eq_add_neg]

lemma expected_P {P C T₀ : Ξ → ℝ} {γ ψ : ℝ} (ht : ∀ a, 0 < T₀ a)
    (hc : ∀ a, 0 < C a)
    (hp : ∀ᵐ a ∂ν, P a = (n.factorial:ℝ) * T₀ a / C a)
    (hti : Integrable (fun a => log (T₀ a)) ν) (htm : (∫ a, log (T₀ a) ∂ν) = ψ)
    (hci : Integrable (fun a => log (C a)) ν) (hcm : (∫ a, log (C a) ∂ν) = (n:ℝ)-γ) :
    Integrable (fun a => log (P a)) ν ∧
    (∫ a, log (P a) ∂ν) = log (n.factorial:ℝ) + ψ - n + γ := by
  have h0 : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h : (fun a => log (P a)) =ᵐ[ν]
      (fun a => log (n.factorial:ℝ) + log (T₀ a) - log (C a)) := by
    filter_upwards [hp] with a ha
    rw [ha,log_div (mul_pos h0 (ht a)).ne' (hc a).ne',log_mul h0.ne' (ht a).ne']
  have h₁ : Integrable (fun a => log (n.factorial:ℝ) + log (T₀ a)) ν := (integrable_const (μ := ν) (log (n.factorial:ℝ))).add hti
  refine ⟨(h₁.sub hci).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_sub h₁ hci,integral_add (integrable_const _) hti,htm,hcm]
  simp
  ring


/-- Combining the two averages with the exponential spacings calculation.
C is the squared modulus of the scale, F the pointwise logarithm of the
squared norm. hKR is the marked-root input after the change of law. -/
theorem of_marked_model (hn : n = 16384) {γ : ℝ} (hg : 0 ≤ γ)
    (M : Ξ → Matrix (Fin n) (Fin n) ℂ)
    (hp : ∀ a, (M a).PosSemidef) (hd : ∀ a i, M a i i = 1)
    (F : Ξ → Z → ℝ) (hF : Integrable (Function.uncurry F) (ν.prod σ))
    {C T₀ : Ξ → ℝ} (hc : ∀ a, 0 < C a) (ht₀ : ∀ a, 0 < T₀ a)
    (hC : ∀ᵐ a ∂ν, log (C a) = (n:ℝ) + ∫ z, F a z ∂σ)
    (hf : ∀ᵐ z ∂σ, (∫ a, F a z ∂ν) = -γ)
    (hP : ∀ᵐ a ∂ν, realPer (M a) univ = (n.factorial:ℝ) * T₀ a / C a)
    {S T : Ω → ℝ} (hs : ∀ a, 0 < S a) (hm : Measurable S)
    (hl : Integrable (fun a => log (S a)) μ)
    (ht : ∀ a, 0 < T a) (hti : Integrable T μ)
    (htl : Integrable (fun a => log (T a)) μ) (htm : ∫ a, T a ∂μ = (n:ℝ) + 1)
    (h₀ : Integrable (fun a => log (T₀ a)) ν)
    (he : (∫ a, log (T₀ a) ∂ν) = (∫ a, log (T a) ∂μ))
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hL : ∀ i < n, μ.map (X i) = expMeasure 1)
    (hS : ∀ᵐ a ∂μ, (∑ i ∈ range n, X i a / ((i:ℝ)+1)) ≤ S a)
    (hmi : Integrable (fun a => marks (M a)) ν)
    (hKR : (∫ a, marks (M a) ∂ν) = (n:ℝ) * (∫ a, log (S a / T a) ∂μ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧ (∀ i, A i i = 1) ∧
      1 < ratio (realPer A) univ := by
  obtain ⟨hci,hcm⟩ := expected_scale F hF hC hf
  obtain ⟨hpi,hpm⟩ := expected_P (P := fun a => realPer (M a) univ) ht₀ hc hP h₀ he hci hcm
  have hR : (fun a => log (ratio (realPer (M a)) univ)) =
      (fun a => log (realPer (M a) univ) + marks (M a)) :=
    funext fun a => log_decompose (by omega) (hp a) (hd a)
  have hr : Integrable (fun a => log (ratio (realPer (M a)) univ)) ν := by
    rw [hR]
    exact hpi.add hmi
  refine of_marked_identity hn hg M hp hd hr hs hm hl (law_of_spacings hX hi hL hS)
    ht hti htl htm ?_
  rw [hR,integral_add hpi hmi,hpm,hKR]
  simp_rw [log_div (hs _).ne' (ht _).ne']
  rw [integral_sub hl htl]
  ring

end Gyires.Analytic
