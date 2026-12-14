import Gyires.Cofactors
/-! An upper half-plane quotient has nonnegative normal derivative at
a real boundary value. This avoids extracting and ordering the roots. -/
open Finset Complex Filter Topology
noncomputable section
namespace Gyires.Minors

lemma boundary {f g : ℝ → ℂ} {a b c d : ℝ}
    (hf : HasDerivAt f ((c:ℂ)*I) 0) (hg : HasDerivAt g ((d:ℂ)*I) 0)
    (ha : f 0 = a) (hb : g 0 = b) (hp : 0 < a) (hq : 0 < b)
    (h : ∀ t : ℝ, 0 < t → ∀ w : ℂ, 0 < w.im → f t + w*g t ≠ 0) :
    d/b ≤ c/a := by
  have hn : g 0 ≠ 0 := by rw [hb]; exact_mod_cast hq.ne'
  have ht := (hf.fun_div hg hn).tendsto_slope_zero_right
  have hd := (continuous_im.tendsto _).comp ht
  have hh : 0 ≤ (((c:ℂ) * I * g 0 - f 0 * ((d:ℂ) * I)) / (g 0)^2).im := by
    apply ge_of_tendsto hd
    have hn' : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 :=
      (hg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hn'] with t ht' hg'
    have ht0 : 0 < t := ht'
    simp only [Function.comp_apply,zero_add,smul_im,sub_im,ha,hb,← ofReal_div,ofReal_im,
      sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (test_im hg' (h t ht0))
  rw [ha,hb,show ((c:ℂ)*I*b-a*(d*I))/(b:ℂ)^2 =
    (((c*b-a*d)/b^2:ℝ):ℂ)*I by push_cast; ring,im_ofReal_mul,I_im,mul_one] at hh
  rw [div_le_div_iff₀ hq hp]
  rw [le_div_iff₀ (pow_pos hq 2)] at hh; linarith

variable {α : Type*} [LinearOrder α] {A : α → α → ℝ} {R C : Finset α}
def average (A : α → α → ℝ) (R C : Finset α) :=
  (∑ i ∈ R, mass A (R.erase i) C) / (∑ i ∈ R, per A (R.erase i) C)

lemma lower_col (hs : R.card = C.card) (hm : desc A R C)
    (hp : ∀ i ∈ R, ∀ j ∈ C, 0 < A i j) {j : α} (hj : j ∈ C) :
    average A R (C.erase j) ≤ score A R C := by
  let g := fun t : ℝ => ∑ i ∈ R, per (along A t) (R.erase i) (C.erase j)
  have hg : HasDerivAt g (((∑ i ∈ R, mass A (R.erase i) (C.erase j):ℝ):ℂ)*I) 0 := by
    rw [ofReal_sum,sum_mul]
    exact HasDerivAt.fun_sum fun _ _ => diffI _ _ _
  have hq : 0 < ∑ i ∈ R, per A (R.erase i) (C.erase j) := by
    refine sum_pos (fun i hi => per_pos ?_ ?_) (card_pos.mp (hs.symm ▸ card_pos.mpr ⟨j,hj⟩))
    · rw [card_erase_of_mem hi,card_erase_of_mem hj,hs]
    exact fun a ha b hb => hp _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2
  apply boundary (diffI A R C) hg (along_zero A R C) (by simp [g]) (per_pos hs hp) hq
  intro t ht w hw
  let z : α → ℂ := fun b => (t:ℂ)*I + if b = j then w else 0
  have hz : ∀ b ∈ C, 0 < (z b).im := by
    intro b _
    by_cases he : b = j
    · simpa [z,he] using add_pos ht hw
    simpa [z,he] using ht
  convert monotone_stable hs hm z hz using 1
  rw [col _ _ hj,col (shiftC A z) R hj]
  unfold g
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : per (shiftC A z) (R.erase i) (C.erase j) =
      per (along A t) (R.erase i) (C.erase j) :=
    ext fun _ _ _ h => by simp [shiftC,along,z,(mem_erase.mp h).1]
  rw [he,← add_mul]
  simp [shiftC,z,along,add_assoc]

end Gyires.Minors
