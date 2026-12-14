import Gyires.Permanent
import Gyires.RankOne

/-! # A finite expansion for general complex Gram matrices

A word c chooses one coordinate in each column. Summing over row
permutations lets us write each permutation-invariant weighted sum as
a sum of squares, up to a positive factorial.
-/
open Finset Equiv
noncomputable section
namespace Gyires.Words
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

def dot (a b : β → ℂ) := ∑ s, a s * star (b s)
def gram (u : α → β → ℂ) : Matrix α α ℂ := fun i j => dot (u i) (u j)
def term (u : α → β → ℂ) (c : α → β) (π : Perm α) := ∏ j, u (π j) (c j)
def symm (u : α → β → ℂ) (c : α → β) := ∑ π : Perm α, term u c π
def piece (u : α → β → ℂ) (c : α → β) := symm u c * star (term u c 1)
def wtSum (u : α → β → ℂ) (w : (α → β) → ℝ) :=
  ∑ c : α → β, w c * (piece u c).re

variable (u : α → β → ℂ)

lemma gram_perm : (gram u).permanent = ∑ c, piece u c := by
  unfold Matrix.permanent gram dot
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  unfold piece symm
  rw [sum_mul]
  exact sum_congr rfl fun π _ => by rw [term,term,prod_mul_distrib,star_prod]; rfl

omit [DecidableEq α] [Fintype β] in
lemma term_comp (c : α → β) (τ π : Perm α) :
    term u (c ∘ τ) π = term u c (π * τ.symm) := by
  unfold term
  apply Fintype.prod_equiv τ
  intro j
  simp [Perm.mul_apply]

omit [Fintype β] in
lemma symm_comp (c : α → β) (τ : Perm α) : symm u (c ∘ τ) = symm u c := by
  exact Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ (term_comp u c τ)

theorem weighted_identity (w : (α → β) → ℝ) (hw : ∀ c (π : Perm α), w (c ∘ π) = w c) :
    (Fintype.card α).factorial * (∑ c : α → β, (w c:ℂ) * piece u c) =
      ∑ c : α → β, (w c:ℂ) * (Complex.normSq (symm u c):ℂ) := by
  have hh (π : Perm α) :
      (∑ c : α → β, (w c:ℂ) * piece u c) =
      ∑ c : α → β, (w c:ℂ) * (symm u c * star (term u c π)) := by
    symm
    refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl β)) _ _ ?_
    intro c
    change _ = (w (c ∘ π.symm):ℂ) * piece u (c ∘ π.symm)
    rw [hw,piece,symm_comp,term_comp]
    simp
  rw [← Fintype.card_perm, ← card_univ, ← nsmul_eq_mul,← sum_const]
  rw [sum_congr rfl (fun π _ => hh π),sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum,← mul_sum,← star_sum,← show symm u c = ∑ π, term u c π from rfl,
    Complex.star_def,Complex.mul_conj]

lemma weighted_real (w : (α → β) → ℝ) (hw : ∀ c (π : Perm α), w (c ∘ π) = w c) :
    ((Fintype.card α).factorial:ℝ) * wtSum u w =
      ∑ c : α → β, w c * Complex.normSq (symm u c) := by
  have he := weighted_identity u w hw
  rw [← Complex.ofReal_natCast] at he
  have hh := congrArg Complex.re he
  simpa only [wtSum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum] using hh

lemma weighted_nonneg (w : (α → β) → ℝ) (hp : ∀ c, 0 ≤ w c)
    (hw : ∀ c (π : Perm α), w (c ∘ π) = w c) : 0 ≤ wtSum u w := by
  have hh : 0 < ((Fintype.card α).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply nonneg_of_mul_nonneg_right _ hh
  rw [weighted_real u w hw]
  exact sum_nonneg fun c _ => mul_nonneg (hp c) (Complex.normSq_nonneg _)

theorem gram_identity :
    ((Fintype.card α).factorial:ℂ) * (gram u).permanent =
      ((∑ c, Complex.normSq (symm u c):ℝ):ℂ) := by
  rw [gram_perm]
  simpa using weighted_identity u (fun _ => 1) (fun _ _ => rfl)

theorem gram_real :
    (gram u).permanent = ((gram u).permanent.re:ℂ) := by
  have h : 0 < ((Fintype.card α).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply Complex.ext
  · simp
  · have he := gram_identity u
    rw [← Complex.ofReal_natCast] at he
    have hh := congrArg Complex.im he
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hh
    rw [Complex.ofReal_im]
    exact (mul_eq_zero.mp hh).resolve_left h.ne'

end Gyires.Words
