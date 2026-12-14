import Gyires.Minors

/-! A pointwise half-plane proof of the Ferrers step of the monotone
column permanent theorem of Brändén, Haglund, Visontai and Wagner.
The logarithmic derivative test below uses only affine substitutions. -/
open Finset Complex
noncomputable section
namespace Gyires.Minors
variable {α : Type*} [DecidableEq α] {R C : Finset α} {i j : α}

lemma upper_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl; simp at hz

lemma affine {p a z : ℂ} (_hp : p ≠ 0) (hz : 0 < z.im)
    (h : ∀ w : ℂ, 0 < w.im → p + (w-z)*a ≠ 0) : (a/p).im ≤ 0 := by
  by_contra! ht
  have hn := upper_ne ht
  have ha : a ≠ 0 := by intro he; simp [he] at hn
  apply h (z - (a/p)⁻¹)
  · rw [sub_im,inv_im]
    exact sub_pos.mpr (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht.le) (normSq_nonneg _)) hz)
  field_simp
  ring

def board (P : α → α → Prop) [∀ a b, Decidable (P a b)] (x y : α → ℂ) (a b : α) :=
  if P a b then y b else x a

def nested (P : α → α → Prop) (R C : Finset α) :=
  ∀ a ∈ R, ∀ b ∈ C, ∀ u ∈ R, ∀ v ∈ C, P a b → P u v → P a v ∨ P u b

def Good (P : α → α → Prop) [∀ a b, Decidable (P a b)] (R C : Finset α) :=
  ∀ x y : α → ℂ, (∀ a ∈ R, 0 < (x a).im) → (∀ b ∈ C, 0 < (y b).im) →
    per (board P x y) R C ≠ 0

variable {P : α → α → Prop} [∀ a b, Decidable (P a b)] {x y : α → ℂ}

omit [DecidableEq α] in
lemma xmax (hP : nested P R C) (hc : C.Nonempty) :
    ∃ j ∈ C, ∀ a ∈ R, ∀ b ∈ C, P a b → P a j := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image C (fun j => (R.filter (P · j)).card) hc
  refine ⟨j,hj,?_⟩
  intro a ha b hb hab
  by_contra hn
  have hs : R.filter (P · j) ⊂ R.filter (P · b) := by
    refine ⟨?_,fun hh => hn (mem_filter.mp (hh (mem_filter.mpr ⟨ha,hab⟩))).2⟩
    intro u hu
    obtain ⟨hu,huj⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu,(hP a ha b hb u hu j hj hab huj).resolve_left hn⟩
  exact (card_lt_card hs).not_ge (hmax b hb)

omit [DecidableEq α] in
lemma dual_nested (hP : nested P R C) : nested (fun b a => ¬P a b) C R := by
  intro b hb a ha v hv u hu hab huv
  by_cases h : P u b
  · exact Or.inr fun he => (hP u hu b hb a ha v hv h he).elim huv hab
  exact Or.inl h

def cof (A : α → α → ℂ) (R C : Finset α) (a b : α) :=
  per A (R.erase a) (C.erase b)

lemma row_sign (hg : Good P R C) (hx : ∀ a ∈ R, 0 < (x a).im)
    (hy : ∀ b ∈ C, 0 < (y b).im) (hi : i ∈ R) :
    ((∑ b ∈ C, if P i b then (0:ℂ) else cof (board P x y) R C i b) /
      per (board P x y) R C).im ≤ 0 := by
  apply affine (hg _ _ hx hy) (hx _ hi)
  intro w hw
  let u := Function.update x i w
  have hu : ∀ a ∈ R, 0 < (u a).im := by
    intro a ha
    by_cases h : a = i <;> simp [u,h,hw,hx a ha]
  convert hg u y hu hy using 1
  rw [row _ hi,row (board P u y) hi,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have he : per (board P u y) (R.erase i) (C.erase b) =
      per (board P x y) (R.erase i) (C.erase b) :=
    ext fun a ha j _ => by simp [board,u,(mem_erase.mp ha).1]
  rw [he]
  by_cases h : P i b <;> simp [board,h,u,cof]; ring

lemma col_sign (hg : Good P R C) (hx : ∀ a ∈ R, 0 < (x a).im)
    (hy : ∀ b ∈ C, 0 < (y b).im) (hj : j ∈ C) :
    ((∑ a ∈ R, if P a j then cof (board P x y) R C a j else (0:ℂ)) /
      per (board P x y) R C).im ≤ 0 := by
  apply affine (hg _ _ hx hy) (hy _ hj)
  intro w hw
  let v := Function.update y j w
  have hv : ∀ b ∈ C, 0 < (v b).im := by
    intro b hb
    by_cases h : b = j <;> simp [v,h,hw,hy b hb]
  convert hg x v hx hv using 1
  rw [col _ _ hj,col (board P x v) _ hj,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he : per (board P x v) (R.erase a) (C.erase j) =
      per (board P x y) (R.erase a) (C.erase j) :=
    ext fun i _ b hb => by simp [board,v,(mem_erase.mp hb).1]
  rw [he]
  by_cases h : P a j <;> simp [board,h,v,cof]; ring

lemma part_sign (hg : Good P R C) (hx : ∀ a ∈ R, 0 < (x a).im)
    (hy : ∀ b ∈ C, 0 < (y b).im) (hm : ∀ a ∈ R, ∀ b ∈ C, P a b → P a j) :
    ((∑ a ∈ R, if P a j then ∑ b ∈ C, cof (board P x y) R C a b else 0) /
      per (board P x y) R C).im ≤ 0 := by
  let f := cof (board P x y) R C
  have he : (∑ a ∈ R, if P a j then ∑ b ∈ C, f a b else 0) =
      (∑ a ∈ R, if P a j then ∑ b ∈ C, if P a b then 0 else f a b else 0) +
      ∑ b ∈ C, ∑ a ∈ R, if P a b then f a b else 0 := by
    rw [sum_comm (s := C),← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    by_cases h : P a j
    · rw [if_pos h,if_pos h,← sum_add_distrib]
      exact sum_congr rfl fun b _ => by split <;> simp
    simp [h,sum_eq_zero (s := C) (f := fun b => if P a b then f a b else 0)
      (fun b hb => if_neg fun hh => h (hm a ha b hb hh))]
  rw [he,add_div,add_im,Finset.sum_div,Finset.sum_div,im_sum,im_sum]
  apply add_nonpos
  · refine sum_nonpos fun a ha => ?_
    split
    · exact row_sign hg hx hy ha
    simp
  exact sum_nonpos fun _ hb => col_sign hg hx hy hb

lemma reduce_board (hi : i ∈ R) (hj : j ∈ C)
    (ht : ∀ b ∈ C, ¬P i b) (hm : ∀ a ∈ R, ∀ b ∈ C, P a b → P a j)
    (hg : Good P (R.erase i) (C.erase j)) : Good P R C := by
  intro x y hx hy
  let D := R.erase i
  let E := C.erase j
  let A := board P x y
  let p := per A D E
  let d := ∑ a ∈ D, if P a j then ∑ b ∈ E, cof A D E a b else 0
  let k := (D.filter (fun a => ¬P a j)).card
  have hx' : ∀ a ∈ D, 0 < (x a).im := fun _ h => hx _ (mem_erase.mp h).2
  have hy' : ∀ b ∈ E, 0 < (y b).im := fun _ h => hy _ (mem_erase.mp h).2
  have hp : p ≠ 0 := hg x y hx' hy'
  have hd : (d/p).im ≤ 0 := part_sign hg hx' hy'
    (fun _ ha _ hb => hm _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2)
  have he : per A R C = x i * (((k:ℂ)+1)*p + y j*d) := by
    rw [col A R hj,← add_sum_erase _ _ hi,show A i j = x i from if_neg (ht _ hj)]
    have hf : ∀ a ∈ D, A a j * per A (R.erase a) E =
        x i * ((if ¬P a j then p else 0) +
          y j * (if P a j then ∑ b ∈ E, cof A D E a b else 0)) := by
      intro a ha
      obtain ⟨hn,ha'⟩ := mem_erase.mp ha
      rw [row _ (mem_erase.mpr ⟨Ne.symm hn,hi⟩ : i ∈ R.erase a),erase_right_comm,
        sum_congr rfl (fun b (hb : b ∈ E) => by rw [show A i b = x i from
          if_neg (ht b (mem_erase.mp hb).2)]),← mul_sum]
      by_cases h : P a j
      · rw [if_pos h,if_neg (not_not.mpr h),zero_add,show A a j = y j from if_pos h]
        unfold cof D; ring
      rw [if_neg h,if_pos h,mul_zero,add_zero,show A a j = x a from if_neg h]
      have eq : p = x a * ∑ b ∈ E, per A (D.erase a) (E.erase b) := by
        unfold p
        rw [row A ha, mul_sum]
        exact sum_congr rfl fun b hb => by
          rw [show A a b = x a from if_neg (fun h' => h (hm a ha' b (mem_erase.mp hb).2 h'))]
      rw [eq]
      unfold D; ring
    change x i * p + (∑ a ∈ D, A a j * per A (R.erase a) E) = _
    rw [sum_congr rfl hf,← mul_sum,sum_add_distrib,← mul_sum,← sum_filter,
      sum_const,nsmul_eq_mul]
    change x i * p + x i * ((k:ℂ)*p + y j * d) = _
    ring
  rw [he]
  refine mul_ne_zero (upper_ne (hx _ hi)) ?_
  intro hz
  have hyj := upper_ne (hy j hj)
  have heq : d/p = -((k:ℂ)+1) * (y j)⁻¹ := by
    field_simp
    linear_combination hz
  rw [heq,neg_mul,neg_im,mul_im,add_re,add_im,natCast_re,natCast_im,one_re,one_im,
    zero_add,zero_mul,add_zero,inv_im] at hd
  have : 0 < (k:ℝ)+1 := by positivity
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg this
    (div_neg_of_neg_of_pos (neg_neg_of_pos (hy j hj)) (normSq_pos.mpr hyj)))).not_ge hd

theorem ferrers (hs : R.card = C.card) (hn : nested P R C) : Good P R C := by
  classical
  induction n_1 : R.card using Nat.strong_induction_on generalizing R C P with
  | h n ih =>
    rcases R.eq_empty_or_nonempty with rfl|hr
    · have hc := card_eq_zero.mp (hs.symm.trans card_empty)
      subst C; intro x y _ _; simp
    have hc : C.Nonempty := card_pos.mp (hs ▸ card_pos.mpr hr)
    have step {S T : Finset α} {Q : α → α → Prop} [∀ a b, Decidable (Q a b)]
        (he : S.card = T.card) (hn' : S.card = n) (hq : nested Q S T)
        (a : α) (ha : a ∈ S) (b : α) (hb : b ∈ T)
        (ht : ∀ v ∈ T, ¬Q a v) (hm : ∀ u ∈ S, ∀ v ∈ T, Q u v → Q u b) :
        Good Q S T := by
      apply reduce_board ha hb ht hm
      refine ih _ (hn' ▸ card_erase_lt_of_mem ha) ?_ ?_ rfl
      · rw [card_erase_of_mem ha,card_erase_of_mem hb,he]
      exact fun _ hu _ hv _ hu' _ hv' => hq _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2
        _ (mem_erase.mp hu').2 _ (mem_erase.mp hv').2
    obtain ⟨b,hb,hm⟩ := xmax hn hc
    by_cases ht : ∃ a ∈ R, ¬P a b
    · obtain ⟨a,ha,hab⟩ := ht
      exact step hs n_1 hn a ha b hb (fun v hv h => hab (hm a ha v hv h)) hm
    push Not at ht
    obtain ⟨a,ha,hm'⟩ := xmax (dual_nested hn) hr
    have hg := step hs.symm (hs.symm.trans n_1) (dual_nested hn) b hb a ha
      (fun u hu => not_not.mpr (ht u hu)) hm'
    intro x y hx hy
    have eq : board (fun b a => ¬P a b) y x = flip (board P x y) := by
      funext u v; simp [board,flip]
    rw [← transpose,← eq]
    exact hg y x hy hx
end Gyires.Minors
