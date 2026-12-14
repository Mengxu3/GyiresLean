import Gyires.Minors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Bargmann--Fock pairing on arbitrary multivariate polynomials.
The adjoint of multiplication by a coordinate is its partial derivative. -/
open Finset MvPolynomial
noncomputable section
namespace Gyires.Fock
open MvPolynomial
variable {β : Type*} [Fintype β] [DecidableEq β]
local notation "Poly" => MvPolynomial β ℂ

def fac (m : β →₀ ℕ) : ℕ := ∏ i, (m i).factorial
def inner (p q : Poly) : ℂ :=
  ∑ m ∈ p.support, (fac m:ℂ) * MvPolynomial.coeff m p * star (MvPolynomial.coeff m q)
def norm2 (p : Poly) := (inner p p).re

omit [DecidableEq β] in
lemma energy_sum (p : Poly) :
    norm2 p = ∑ m ∈ p.support, (fac m:ℝ) * Complex.normSq (MvPolynomial.coeff m p) := by
  simp [norm2,inner,mul_assoc,Complex.mul_conj,← Complex.ofReal_natCast,Complex.mul_re]

omit [DecidableEq β] in
lemma nonneg (p : Poly) : 0 ≤ norm2 p := by
  rw [energy_sum]; exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

omit [DecidableEq β] in
lemma enlarge (p q : Poly) {S : Finset (β →₀ ℕ)} (h : p.support ⊆ S) :
    inner p q = ∑ m ∈ S, (fac m:ℂ) * MvPolynomial.coeff m p * star (MvPolynomial.coeff m q) := by
  apply sum_subset h
  intro m _ hm
  rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_not] at hm
  rw [hm,mul_zero,zero_mul]

lemma swap (p q : Poly) : star (inner p q) = inner q p := by
  rw [enlarge p q (subset_union_left (s₂ := q.support)),
    enlarge q p (subset_union_right (s₁ := p.support)),star_sum]
  exact sum_congr rfl fun m _ => by simp [star_mul]; ring

omit [DecidableEq β] in
lemma addR (p q r : Poly) : inner p (q+r) = inner p q + inner p r := by
  simp [inner,MvPolynomial.coeff_add,star_add,mul_add,sum_add_distrib]

lemma addL (p q r : Poly) : inner (p+q) r = inner p r + inner q r := by
  rw [← swap r,addR,star_add,swap,swap]

omit [DecidableEq β] in
lemma subR (p q r : Poly) : inner p (q-r) = inner p q - inner p r := by
  simp [inner,MvPolynomial.coeff_sub,star_sub,mul_sub,sum_sub_distrib]

lemma subL (p q r : Poly) : inner (p-q) r = inner p r - inner q r := by
  rw [← swap r,subR,star_sub,swap,swap]

omit [DecidableEq β] in
lemma cR (p q : Poly) (c : ℂ) : inner p (C c*q) = star c * inner p q := by
  simp only [inner,coeff_C_mul,star_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma cL (p q : Poly) (c : ℂ) : inner (C c*p) q = c * inner p q := by
  rw [← swap q,cR,star_mul,swap,star_star,mul_comm]

omit [DecidableEq β] in
lemma sumR {α : Type*} (s : Finset α) (p : Poly) (f : α → Poly) :
    inner p (∑ i ∈ s, f i) = ∑ i ∈ s, inner p (f i) := by
  simp only [inner,coeff_sum,star_sum,mul_sum]
  rw [sum_comm]

lemma sumL {α : Type*} (s : Finset α) (p : Poly) (f : α → Poly) :
    inner (∑ i ∈ s, f i) p = ∑ i ∈ s, inner (f i) p := by
  rw [← swap p,sumR,star_sum]; simp_rw [swap]

lemma mono (m : β →₀ ℕ) (a : ℂ) (p : Poly) :
    inner (monomial m a) p = (fac m:ℂ) * a * star (MvPolynomial.coeff m p) := by
  rw [enlarge _ _ support_monomial_subset,sum_singleton,coeff_monomial,if_pos rfl]

lemma fac_succ (i : β) (m : β →₀ ℕ) :
    fac (Finsupp.single i 1 + m) = (m i + 1) * fac m := by
  unfold fac
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (m j).factorial)
    (mem_univ i),Finsupp.add_apply,Finsupp.single_eq_same,add_comm 1,Nat.factorial_succ,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by simp [Ne.symm (mem_erase.mp hj).1]

omit [Fintype β] in
lemma derivative_coeff (i : β) (m : β →₀ ℕ) (q : Poly) :
    MvPolynomial.coeff m (pderiv i q) =
      (m i + 1:ℂ) * MvPolynomial.coeff (Finsupp.single i 1 + m) q := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,MvPolynomial.coeff_add,hp,hq,MvPolynomial.coeff_add,mul_add]
  | monomial n a =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases h : n = Finsupp.single i 1 + m
    · subst n; simp; ring
    rw [if_neg h,mul_zero]
    by_cases hu : n i = 0
    · simp [hu]
    rw [if_neg]
    intro he
    apply h
    rw [← he,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]

lemma adjoint (i : β) (p q : Poly) : inner (MvPolynomial.X i * p) q = inner p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [mul_add,addL,hp,hr,addL]
  | monomial m a =>
    rw [MvPolynomial.X,monomial_mul,one_mul,mono,mono,derivative_coeff,fac_succ]
    simp [star_mul]; ring

def form (v : β → ℂ) : Poly := ∑ i, C (v i) * MvPolynomial.X i
def lower (v : β → ℂ) (p : Poly) := ∑ i, C (star (v i)) * pderiv i p

lemma adjoint_form (v : β → ℂ) (p q : Poly) : inner (form v * p) q = inner p (lower v q) := by
  rw [form,lower,sum_mul,sumL,sumR]
  exact sum_congr rfl fun i _ => by rw [mul_assoc,cL,adjoint,cR,star_star]

lemma deriv_form (v : β → ℂ) (i : β) : pderiv i (form v) = C (v i) := by
  rw [form,map_sum,sum_eq_single i]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ hn; rw [pderiv_C_mul,pderiv_X_of_ne hn,mul_zero]
  simp

lemma commutator (v : β → ℂ) (p : Poly) (hv : Words.dot v v = 1) :
    lower v (form v * p) = p + form v * lower v p := by
  simp only [lower,pderiv_mul,deriv_form,mul_add,sum_add_distrib]
  have he : ∑ i, C (star (v i)) * (C (v i)*p) = p := by
    simp_rw [← mul_assoc,← map_mul,mul_comm (star (v _))]
    rw [← sum_mul,← map_sum,show ∑ i, v i * star (v i) = 1 from hv,C_1,one_mul]
  rw [he,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem creation_identity (v : β → ℂ) (hv : Words.dot v v = 1) (p : Poly) :
    norm2 (form v * p) = norm2 p + norm2 (lower v p) := by
  unfold norm2
  rw [adjoint_form,commutator v p hv,addR,Complex.add_re]
  have he := adjoint_form v (lower v p) p
  rw [← swap (form v * lower v p) p,he,Complex.star_def,Complex.conj_re]

lemma bessel (v : β → ℂ) (hv : Words.dot v v = 1) (p : Poly) :
    norm2 (lower v p) ≤ ∑ i, norm2 (pderiv i p) := by
  let d := fun i => pderiv i p
  let r := lower v p
  have h1 : (∑ i, inner (d i) (C (v i)*r)) = inner r r := by
    calc
      _ = ∑ i, inner (C (star (v i))*d i) r := sum_congr rfl fun _ _ => by rw [cL,cR]
      _ = _ := (sumL _ _ _).symm
  have h2 : (∑ i, inner (C (v i)*r) (d i)) = inner r r := by
    simpa only [star_sum,swap] using congrArg star h1
  have h3 : (∑ i, inner (C (v i)*r) (C (v i)*r)) = inner r r := by
    simp_rw [cL,cR,← mul_assoc]
    rw [← sum_mul,show ∑ i, v i * star (v i) = 1 from hv,one_mul]
  have ht := sum_nonneg (s := univ) (fun i _ => nonneg (d i - C (v i)*r))
  unfold norm2 at *
  rw [← Complex.re_sum] at ht ⊢
  simp only [subL,subR,sum_sub_distrib,h1,h2,h3,sub_self,sub_zero,Complex.sub_re] at ht
  exact sub_nonneg.mp ht

lemma total_deriv {m : ℕ} {p : Poly} (h : IsHomogeneous p m) :
    ∑ i, norm2 (pderiv i p) = (m:ℝ)*norm2 p := by
  unfold norm2
  rw [← Complex.re_sum]
  simp_rw [← adjoint]
  rw [← sumL,h.sum_X_mul_pderiv,show m • p = C (m:ℂ) * p by simp [nsmul_eq_mul],cL]
  simp [Complex.mul_re]

/-- Lemma 7.1 with the polynomial and vector both arbitrary. -/
theorem fock_energy (v : β → ℂ) (hv : Words.dot v v = 1) (q : Poly) :
    norm2 q ≤ norm2 (form v*q) ∧
    ∀ m : ℕ, IsHomogeneous q m → norm2 (form v*q) ≤ (m+1:ℝ)*norm2 q := by
  rw [creation_identity v hv]
  refine ⟨le_add_of_nonneg_right (nonneg _),fun m h => ?_⟩
  linarith [bessel v hv q,total_deriv h]

variable {α : Type*} [DecidableEq α]

omit [Fintype β] [DecidableEq β] in
lemma deriv_prod (f : α → Poly) (i : β) (S : Finset α) :
    pderiv i (∏ a ∈ S, f a) = ∑ a ∈ S, pderiv i (f a) * ∏ b ∈ S.erase a, f b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,pderiv_mul,ih,sum_insert ha,erase_insert ha,mul_sum]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [erase_insert_of_ne (show a ≠ b from fun h => ha (h ▸ hb)),
      prod_insert (fun h => ha (mem_erase.mp h).2)]
    ring

lemma lower_product (v : β → ℂ) (u : α → β → ℂ) (S : Finset α) :
    lower v (∏ a ∈ S, form (u a)) =
      ∑ a ∈ S, C (star (Words.dot v (u a))) * ∏ b ∈ S.erase a, form (u b) := by
  unfold lower
  simp_rw [deriv_prod,deriv_form,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [← mul_assoc,← map_mul]
  rw [← sum_mul,← map_sum,Words.dot,star_sum]
  congr 2
  exact sum_congr rfl fun i _ => by rw [star_mul,star_star,mul_comm]

theorem mixed (u : α → β → ℂ) (R T : Finset α) (hs : R.card = T.card) :
    inner (∏ a ∈ R, form (u a)) (∏ b ∈ T, form (u b)) =
      Minors.per (Words.gram u) R T := by
  induction R using Finset.induction_on generalizing T with
  | empty =>
    have he : T = ∅ := card_eq_zero.mp (hs.symm.trans card_empty)
    subst T
    rw [prod_empty,Minors.empty]
    have hm : (1 : Poly) = monomial 0 1 := by rw [monomial_zero',C_1]
    rw [hm,mono]; simp [fac]
  | @insert a R ha ih =>
    rw [prod_insert ha,adjoint_form,lower_product,sumR,Minors.row _ (mem_insert_self _ _),erase_insert ha]
    refine sum_congr rfl fun b hb => ?_
    rw [cR,star_star,ih (T.erase b) (by
      rw [card_erase_of_mem hb,← hs,card_insert_of_notMem ha,Nat.add_sub_cancel])]
    rfl

theorem gram_fock (u : α → β → ℂ) (S : Finset α) :
    principal (Words.gram u) S = (norm2 (∏ i ∈ S, form (u i)):ℂ) := by
  rw [norm2,mixed _ _ _ rfl,← Minors.principal_eq]
  exact Words.principal_gram_real u S

end Gyires.Fock
