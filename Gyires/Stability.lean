import Gyires.Ferrers

/-! The monotone column permanent theorem. A separating functional on
one column reduces the general statement to upper level sets. -/
open Finset Complex Filter Topology
noncomputable section
namespace Gyires.Minors
variable {α : Type*} [LinearOrder α] {R C : Finset α} {A : α → α → ℝ}

def shiftC (A : α → α → ℝ) (z : α → ℂ) (i j : α) := (A i j : ℂ) + z j

def desc (A : α → α → ℝ) (R C : Finset α) :=
  ∀ i ∈ R, ∀ k ∈ R, i ≤ k → ∀ j ∈ C, A k j ≤ A i j

def stable (A : α → α → ℝ) (R C : Finset α) :=
  ∀ z : α → ℂ, (∀ j ∈ C, 0 < (z j).im) → per (shiftC A z) R C ≠ 0

lemma binary_stable (hs : R.card = C.card) (hm : desc A R C)
    (hb : ∀ j ∈ C, ∀ i ∈ R, A i j = 0 ∨ A i j = 1) : stable A R C := by
  intro z hz
  let P := fun i j => A i j = 1
  have hn : nested P R C := by
    intro a ha b hb' u hu v hv hab huv
    unfold P at *
    rcases le_total a u with h|h
    · left; rcases hb v hv a ha with h'|h'
      · linarith [hm a ha u hu h v hv]
      exact h'
    right; rcases hb b hb' u hu with h'|h'
    · linarith [hm u hu a ha h b hb']
    exact h'
  let y := fun j => 1 + (z j)⁻¹
  have hy : ∀ j ∈ C, (y j).im < 0 := by
    intro j hj
    simp only [y,add_im,one_im,zero_add,inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hz j hj)) (normSq_pos.mpr (upper_ne (hz j hj)))
  let w := fun t : ℝ => (-1:ℂ) + t * Complex.I
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ C, 0 < (w t * y j).im := by
    apply (eventually_all_finset C).mpr
    intro j hj
    have ht : Continuous (fun t => (w t * y j).im) := by unfold w; fun_prop
    exact (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp [w,hy j hj]))
  obtain ⟨t,ht,ht'⟩ := (hw.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0)).exists
  let B := board P (fun _ => w t) (fun j => w t * y j)
  have hw' : 0 < (w t).im := by simpa [w] using (show 0 < t from ht')
  have hp : per B R C ≠ 0 := ferrers hs hn _ _ (fun _ _ => hw') ht
  let f := fun j => z j / w t
  have he : ∀ i ∈ R, ∀ j ∈ C, shiftC A z i j = B i j * f j := by
    intro i hi j hj
    have h1 := upper_ne (hz _ hj)
    have h2 := upper_ne hw'
    rcases hb j hj i hi with h|h <;> simp [shiftC,B,board,P,h,f,y] <;> field_simp; ring
  have eq : per (shiftC A z) R C = per B R C * ∏ j ∈ C, f j := by
    unfold per
    rw [sum_mul,prod_subtype C (p := fun j => j ∈ C) (fun _ => Iff.rfl)]
    refine sum_congr rfl fun e _ => ?_
    rw [← Equiv.prod_comp e (fun j : ↥C => f j.val),← prod_mul_distrib]
    exact prod_congr rfl fun i _ => he _ i.property _ (e i).property
  rw [eq]
  exact mul_ne_zero hp (prod_ne_zero_iff.mpr fun j hj =>
    div_ne_zero (upper_ne (hz j hj)) (upper_ne hw'))

omit [LinearOrder α] in
lemma layers (f g : α → ℝ) (R : Finset α) (hz : ∑ i ∈ R, g i = 0)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ R, if t < f i then g i else 0) :
    0 ≤ ∑ i ∈ R, f i * g i := by
  have aux (S : Finset α) (lo : ℝ) (hs : S = R.filter (fun i => lo < f i)) :
      0 ≤ ∑ i ∈ S, (f i - lo) * g i := by
    induction S using Finset.strongInductionOn generalizing lo with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|hn
      · simp
      obtain ⟨a,ha,hmin⟩ := exists_min_image S f hn
      have hl := (mem_filter.mp (hs ▸ ha : a ∈ R.filter (fun i => lo < f i))).2
      let T := R.filter (fun i => f a < f i)
      have hsub : T ⊆ S := by
        rw [hs]; intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hl.trans (mem_filter.mp hi).2⟩
      have ht := ih T ((ssubset_iff_of_subset hsub).mpr ⟨a,ha,by simp [T]⟩) (f a) rfl
      have he : (∑ i ∈ T, (f i - f a)*g i) = ∑ i ∈ S, (f i - f a)*g i := by
        refine sum_subset hsub fun i hi hn' => ?_
        have h' : f i ≤ f a := le_of_not_gt fun h' =>
          hn' (mem_filter.mpr ⟨(mem_filter.mp (hs ▸ hi : i ∈ R.filter _)).1,h'⟩)
        rw [le_antisymm h' (hmin i hi),sub_self,zero_mul]
      have hg : 0 ≤ ∑ i ∈ S, g i := by rw [hs,sum_filter]; exact h lo
      rw [he] at ht
      have hu := add_nonneg ht (mul_nonneg (sub_nonneg.mpr hl.le) hg)
      rw [mul_sum,← sum_add_distrib] at hu
      exact hu.trans_eq (sum_congr rfl fun i _ => by ring)
  rcases R.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨a,_,ha⟩ := exists_min_image R f hn
  have he := aux R (f a - 1) (filter_true_of_mem (fun i hi => by linarith [ha i hi])).symm
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero] at he
  exact he

lemma pencil {j : α} (hj : j ∈ C) (z : α → ℂ) (f : α → ℝ) (w : ℂ) :
    per (shiftC (flip (Function.update (flip A) j f)) (Function.update z j w)) R C =
      (∑ i ∈ R, (f i:ℂ) * cof (shiftC A z) R C i j) +
      w * ∑ i ∈ R, cof (shiftC A z) R C i j := by
  rw [col _ R hj,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  congr 1
  · simp [shiftC,flip]
  exact ext fun a _ b hb => by simp [shiftC,flip,(mem_erase.mp hb).1]

lemma test_im {p q : ℂ} (hq : q ≠ 0) (h : ∀ w : ℂ, 0 < w.im → p + w*q ≠ 0) :
    0 ≤ (p/q).im := by
  by_contra! ht
  apply h (-(p/q)) (by simpa using ht)
  rw [neg_mul,div_mul_cancel₀ _ hq,add_neg_cancel]

theorem monotone_stable (hs : R.card = C.card) (hm : desc A R C) : stable A R C := by
  classical
  suffices ∀ S : Finset α, ∀ B : α → α → ℝ, desc B R C →
      (∀ j ∈ C, j ∉ S → ∀ i ∈ R, B i j = 0 ∨ B i j = 1) → stable B R C from
    this C A hm (fun _ hj hn => (hn hj).elim)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun B hd hb => binary_stable hs hd (fun j hj => hb j hj (notMem_empty _))
  | @insert j S hj ih =>
    intro B hd hb
    by_cases hj' : j ∈ C
    case neg =>
      apply ih B hd
      exact fun b hc hn => hb b hc (by simp [hn,show b ≠ j from fun h => hj' (h ▸ hc)])
    intro z hz
    let d := fun i => cof (shiftC B z) R C i j
    let q := ∑ i ∈ R, d i
    have ht (f : α → ℝ) (hf : ∀ i ∈ R, ∀ k ∈ R, i ≤ k → f k ≤ f i)
        (hb' : ∀ i ∈ R, f i = 0 ∨ f i = 1) (w : ℂ) (hw : 0 < w.im) :
        (∑ i ∈ R, (f i:ℂ)*d i) + w*q ≠ 0 := by
      rw [show (∑ i ∈ R, (f i:ℂ)*d i) + w*q = _ from (pencil (R := R) (A := B) hj' z f w).symm]
      apply ih
      · intro a ha b hb'' h c hc
        by_cases he : c = j
        · simpa [flip,he] using hf a ha b hb'' h
        simpa [flip,he] using hd a ha b hb'' h c hc
      · intro c hc hn a ha
        by_cases he : c = j
        · simpa [flip,he] using hb' a ha
        simpa [flip,he] using hb c hc (by simp [he,hn]) a ha
      · intro c hc
        by_cases he : c = j
        · subst c; rw [Function.update_self]; exact hw
        simpa [he] using hz c hc
    have hq : q ≠ 0 := by
      have h := ht (fun _ => 0) (by intros;exact le_rfl) (by simp) Complex.I (by simp)
      intro he; simp [he] at h
    have hs' : ∑ i ∈ R, (d i/q).im = 0 := by
      rw [← im_sum,← Finset.sum_div,show ∑ i ∈ R, d i = q from rfl,div_self hq,one_im]
    have hlev (t : ℝ) : 0 ≤ ∑ i ∈ R, if t < B i j then (d i/q).im else 0 := by
      let f := fun i => if t < B i j then (1:ℝ) else 0
      have hf : ∀ i ∈ R, ∀ k ∈ R, i ≤ k → f k ≤ f i := by
        intro i hi k hk h
        unfold f
        split_ifs <;> norm_num; linarith [hd i hi k hk h j hj']
      have h := test_im hq (ht f hf (by intro i _; unfold f; split <;> simp))
      rw [Finset.sum_div,im_sum] at h
      exact h.trans_eq (sum_congr rfl fun i _ => by unfold f; split <;> simp)
    have hu := layers (fun i => B i j) (fun i => (d i/q).im) R hs' hlev
    intro he
    have eq : (per (shiftC B z) R C / q).im =
        (∑ i ∈ R, B i j * (d i/q).im) + (z j).im := by
      rw [col _ _ hj']
      simp only [shiftC,add_mul,sum_add_distrib,← mul_sum]
      change (((∑ i ∈ R, (B i j:ℂ)*d i) + z j * q)/q).im = _
      rw [add_div,mul_div_cancel_right₀ _ hq,add_im,Finset.sum_div,im_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [mul_div_assoc,im_ofReal_mul]
    rw [he,zero_div,zero_im] at eq
    exact (add_pos_of_nonneg_of_pos hu (hz _ hj')).ne eq
end Gyires.Minors
