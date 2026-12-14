import Gyires.Permanent

/-! # Expansion of a permanent in the diagonal entries (Sections 6 and 8) -/
open Finset Equiv
noncomputable section
namespace Gyires
variable {α R : Type*} [DecidableEq α] [CommSemiring R] {S T : Finset α}

lemma lift_range (h : S ⊆ T) (π : Perm ↥T) (hf : ∀ j : ↥T, j.val ∉ S → π j = j) :
    π ∈ univ.image (liftPerm h) := by
  let p := fun j : ↥T => j.val ∈ S
  have he : ∀ j : ↥T, p (π j) ↔ p j := by
    intro j
    by_cases hj : p j
    · refine iff_of_true ?_ hj
      by_contra hn
      have eq := π.injective (hf _ hn)
      exact hn (eq.symm ▸ hj)
    · rw [hf _ hj]
  let e := inEquiv h
  let σ := e.symm.permCongr (π.subtypePerm he)
  refine mem_image.mpr ⟨σ,mem_univ _,?_⟩
  apply Equiv.ext
  intro j
  by_cases hj : j.val ∈ S
  · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    change σ.extendDomain e j = π j
    rw [← show (e i).val = j from congrArg Subtype.val hi,Perm.extendDomain_apply_image]
    simp only [σ,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply]
  · exact (Perm.extendDomain_apply_not_subtype σ (inEquiv h) (b := j) hj).trans (hf j hj).symm

def act (π : Perm ↥T) (i : α) := if h : i ∈ T then (π ⟨i,h⟩).val else i

lemma act_lift_in (h : S ⊆ T) (π : Perm ↥S) (i : ↥S) :
    act (liftPerm h π) i.val = (π i).val := by
  rw [act,dif_pos (h i.property)]
  exact congrArg Subtype.val (Perm.extendDomain_apply_image π (inEquiv h) i)

lemma act_lift_out (h : S ⊆ T) (π : Perm ↥S) {i : α} (hi : i ∈ T \ S) :
    act (liftPerm h π) i = i := by
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hi
  rw [act,dif_pos ht]
  exact congrArg Subtype.val
    (Perm.extendDomain_apply_not_subtype π (inEquiv h) (b := ⟨i,ht⟩) hs)

def part (A : Matrix α α R) (d : α → R) (S : Finset α) (π : Perm ↥T) :=
  (∏ i ∈ S, A (act π i) i) * ∏ i ∈ T \ S, Matrix.diagonal d (act π i) i

lemma part_lift (A : Matrix α α R) (d : α → R) (h : S ⊆ T) (π : Perm ↥S) :
    part A d S (liftPerm h π) = weight A π * ∏ j ∈ T \ S, d j := by
  unfold part weight
  congr 1
  · rw [prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
    exact prod_congr rfl fun i _ => by rw [act_lift_in]
  · exact prod_congr rfl fun i hi => by rw [act_lift_out h π hi,Matrix.diagonal_apply_eq]

lemma sum_part (A : Matrix α α R) (d : α → R) (h : S ⊆ T) :
    (∑ π : Perm ↥T, part A d S π) = principal A S * ∏ j ∈ T \ S, d j := by
  rw [← sum_subset (subset_univ (univ.image (liftPerm h))) (f := part A d S) ?_,
    sum_image (lift_inj h).injOn, sum_congr rfl (fun π _ => part_lift A d h π), ← sum_mul]
  · rfl
  intro π _ hn
  have hn' : ¬ ∀ j : ↥T, j.val ∉ S → π j = j := fun hf => hn (lift_range h π hf)
  push Not at hn'
  obtain ⟨j,hj,hm⟩ := hn'
  have hne : act π j.val ≠ j.val := by
    rw [act,dif_pos j.property]
    exact fun he => hm (Subtype.ext he)
  unfold part
  rw [prod_eq_zero (f := fun i => Matrix.diagonal d (act π i) i) (mem_sdiff.mpr ⟨j.property,hj⟩) (Matrix.diagonal_apply_ne _ hne),mul_zero]

theorem diagonal_expansion (A : Matrix α α R) (d : α → R) (T : Finset α) :
    principal (A + Matrix.diagonal d) T =
      ∑ S ∈ T.powerset, principal A S * ∏ j ∈ T \ S, d j := by
  calc
    _ = ∑ π : Perm ↥T, ∑ S ∈ T.powerset, part A d S π := by
      unfold principal Matrix.permanent
      apply sum_congr rfl
      intro π _
      unfold part
      rw [← prod_add,prod_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)]
      exact prod_congr rfl fun i _ => by simp [act,i.property]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hs => sum_part A d (mem_powerset.mp hs)

theorem rank_one_permanent (u v : α → R) (S : Finset α) :
    principal (fun i j => u i * v j) S =
      (S.card.factorial : R) * ∏ i ∈ S, u i * v i := by
  have he (π : Perm ↥S) :
      weight (fun i j => u i * v j) π = ∏ i ∈ S, u i * v i := by
    unfold weight
    rw [prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl),prod_mul_distrib,
      prod_mul_distrib,Equiv.prod_comp π (fun i : ↥S => u i.val)]
  change (∑ π : Perm ↥S, weight (fun i j => u i * v j) π) = _
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_coe,nsmul_eq_mul]

end Gyires
