import Gyires.Words

/-! # Adding one unit coordinate vector to a Gram family -/
open Finset Equiv
noncomputable section
namespace Gyires.Words
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
variable (v : α → Option β → ℂ)

def border : Matrix (Option α) (Option α) ℂ
  | none, none => 1
  | some i, none => v i none
  | none, some j => star (v j none)
  | some i, some j => gram v i j

def marked (j : α) (π : Perm α) : ℂ :=
  ∏ i, if i = j then v (π i) none * star (v i none) else gram v (π i) i

lemma move (j : α) (π : Perm α) :
    (∏ i, border v (Perm.decomposeOption.symm (some (π j),π) i) i) = marked v j π := by
  rw [Fintype.prod_option,Perm.decomposeOption_symm_apply,Perm.mul_apply]
  simp only [Equiv.optionCongr_apply,Option.map_none,Equiv.swap_apply_left,border]
  unfold marked
  rw [← mul_prod_erase univ _ (mem_univ j),← mul_prod_erase univ
    (fun i => if i = j then v (π i) none * star (v i none) else gram v (π i) i) (mem_univ j)]
  simp only [Perm.mul_apply,Equiv.optionCongr_apply,Option.map_some,Equiv.swap_apply_right,
    if_true,mul_assoc]
  congr 2
  refine prod_congr rfl fun k hk => ?_
  have hn := (mem_erase.mp hk).1
  rw [if_neg hn,swap_apply_of_ne_of_ne (by simp) (by simpa using π.injective.ne hn)]

theorem border_expansion :
    (border v).permanent = (gram v).permanent + ∑ j, ∑ π, marked v j π := by
  rw [Matrix.permanent,← Equiv.sum_comp Perm.decomposeOption.symm,Fintype.sum_prod_type,
    Fintype.sum_option]
  congr 1
  · simp [Perm.decomposeOption_symm_apply,Matrix.permanent,Fintype.prod_option,border]
  · rw [sum_comm,sum_comm (f := fun j π => marked v j π)]
    refine sum_congr rfl fun π _ => ?_
    symm
    refine Fintype.sum_equiv π _ _ fun j => (move v j π).symm

variable [DecidableEq β]
def count0 (c : α → Option β) : ℝ := ∑ j, if c j = none then (1:ℝ) else 0

lemma marked_expand (j : α) (π : Perm α) :
    marked v j π = ∑ c : α → Option β,
      (if c j = none then (1:ℂ) else 0) * (term v c π * star (term v c 1)) := by
  let t : α → Option β → ℂ := fun i b =>
    (if i = j then (if b = none then 1 else 0) else 1) * (v (π i) b * star (v i b))
  calc
    _ = ∏ i, ∑ b, t i b := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · simp [t,hi,ite_mul]
      · simp [t,hi,gram,dot]
    _ = _ := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun c _ => ?_
      have he : (∏ i, (if i = j then (if c i = none then (1:ℂ) else 0) else 1)) =
          if c j = none then (1:ℂ) else 0 := by
        rw [Fintype.prod_eq_single j (fun i hi => if_neg hi),if_pos rfl]
      unfold t
      rw [prod_mul_distrib,he,prod_mul_distrib,term,term,star_prod]
      rfl

lemma border_diff : (border v).permanent.re = (gram v).permanent.re + wtSum v count0 := by
  rw [border_expansion,Complex.add_re]
  congr 1
  have he (j : α) : ∑ π, marked v j π =
      ∑ c : α → Option β, (if c j = none then (1:ℂ) else 0) * piece v c := by
    simp_rw [marked_expand]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum,← sum_mul]
    rfl
  simp_rw [he]
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul,show (∑ j, if c j = none then (1:ℂ) else 0) = (count0 c:ℂ) by
    simp [count0],Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem border_bounds :
    (gram v).permanent.re ≤ (border v).permanent.re ∧
    (border v).permanent.re ≤ ((Fintype.card α:ℝ) + 1) * (gram v).permanent.re := by
  have h0 (c : α → Option β) : 0 ≤ count0 c := sum_nonneg fun _ _ => by split <;> simp
  have h1 (c : α → Option β) : 0 ≤ (Fintype.card α:ℝ) - count0 c := by
    apply sub_nonneg.mpr
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (f := fun j => if c j = none then (1:ℝ) else 0)
        (g := fun _ => 1) (fun j _ => by dsimp only; split <;> simp))
  have hi (c : α → Option β) (π : Perm α) : count0 (c ∘ π) = count0 c :=
    Equiv.sum_comp π (fun i => if c i = none then (1:ℝ) else 0)
  have hl := weighted_nonneg v count0 h0 hi
  have hu := weighted_nonneg v _ h1 (fun c π => by rw [hi])
  unfold wtSum at hu
  simp_rw [sub_mul] at hu
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← gram_perm] at hu
  rw [border_diff]
  unfold wtSum at *
  constructor <;> linarith

end Gyires.Words
