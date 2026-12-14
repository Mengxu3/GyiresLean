import Gyires.Monotone
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Principal permanents and Gyires' reciprocal product -/
open Finset Equiv
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {S T U : Finset α} {R : Type*} [CommSemiring R]

def principal (A : Matrix α α R) (S : Finset α) :=
  (A.submatrix (fun i : ↥S => i.val) (fun i : ↥S => i.val)).permanent

@[simp] theorem principal_empty (A : Matrix α α R) : principal A ∅ = 1 :=
  Matrix.permanent_isEmpty

@[simp] theorem principal_singleton (A : Matrix α α R) (i : α) : principal A {i} = A i i := by
  exact Matrix.permanent_eq_elem_of_subsingleton _ (⟨i,by simp⟩ : ↥({i}:Finset α))

def inEquiv (h : S ⊆ T) : ↥S ≃ {j : ↥T // j.val ∈ S} where
  toFun i := ⟨⟨i.val,h i.property⟩,i.property⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def outEquiv (S T : Finset α) : ↥(T \ S) ≃ {j : ↥T // j.val ∉ S} where
  toFun i := ⟨⟨i.val,(mem_sdiff.mp i.property).1⟩,(mem_sdiff.mp i.property).2⟩
  invFun i := ⟨i.val.val,mem_sdiff.mpr ⟨i.val.property,i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def liftPerm (h : S ⊆ T) (π : Perm ↥S) : Perm ↥T :=
  π.extendDomain (inEquiv h)

lemma lift_inj (h : S ⊆ T) : Function.Injective (liftPerm h) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  have hh := congrArg (fun π : Perm ↥T => π (inEquiv h i).val) he
  simp only [liftPerm,Perm.extendDomain_apply_image] at hh
  exact (inEquiv h).injective (Subtype.ext hh)

def weight (A : Matrix α α R) {S : Finset α} (π : Perm ↥S) := ∏ i : ↥S, A (π i).val i.val

lemma weight_lift (A : Matrix α α R) (h : S ⊆ T) (π : Perm ↥S) :
    weight A (liftPerm h π) = weight A π * ∏ j ∈ T \ S, A j j := by
  let w := fun j : ↥T => A (liftPerm h π j).val j.val
  change ∏ j, w j = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : ↥T => j.val ∈ S) w]
  congr 1
  · symm
    apply Fintype.prod_equiv (inEquiv h)
    intro j
    dsimp only [w,liftPerm]
    rw [Perm.extendDomain_apply_image]
    rfl
  · symm
    rw [prod_subtype (T \ S) (p := fun i => i ∈ T \ S) (fun _ => Iff.rfl)]
    apply Fintype.prod_equiv (outEquiv S T)
    intro j
    dsimp only [w,liftPerm]
    rw [Perm.extendDomain_apply_not_subtype π (inEquiv h) (b := (outEquiv S T j).val) (outEquiv S T j).property]
    rfl

lemma principal_part (A : Matrix α α R) (h : S ⊆ T) :
    principal A S * (∏ j ∈ T \ S, A j j) =
      ∑ π ∈ univ.image (liftPerm h), weight A π := by
  rw [sum_image (lift_inj h).injOn, sum_congr rfl (fun π _ => weight_lift A h π),← sum_mul]
  rfl

variable {A : Matrix α α ℝ}

omit [DecidableEq α] in
lemma weight_pos (ha : ∀ i j, 0 < A i j) (π : Perm ↥S) : 0 < weight A π :=
  prod_pos fun _ _ => ha _ _

lemma principal_pos (ha : ∀ i j, 0 < A i j) (S : Finset α) : 0 < principal A S :=
  sum_pos (fun σ _ => weight_pos ha σ) univ_nonempty

theorem principal_bound (ha : ∀ i j, 0 < A i j) (h : S ⊆ T) :
    principal A S * (∏ j ∈ T \ S, A j j) ≤ principal A T := by
  rw [principal_part A h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun π _ _ => (weight_pos ha π).le

/-- The permutations moving i contribute a strictly positive term. -/
theorem strict_add (ha : ∀ i j, 0 < A i j) (he : S.Nonempty) {i : α} (hi : i ∉ S) :
    principal A S * A i i < principal A (insert i S) := by
  let T := insert i S
  have h : S ⊆ T := subset_insert i S
  have hd : T \ S = {i} := by ext; simp [T]; grind
  rw [← show (∏ j ∈ T \ S, A j j) = A i i by rw [hd,prod_singleton],principal_part A h]
  obtain ⟨j,hj⟩ := he
  let x : ↥T := ⟨i,mem_insert_self _ _⟩
  let y : ↥T := ⟨j,h hj⟩
  let π := Equiv.swap x y
  have hn : π ∉ univ.image (liftPerm h) := by
    intro hm
    obtain ⟨σ,_,heq⟩ := mem_image.mp hm
    have hx : liftPerm h σ x = x := Perm.extendDomain_apply_not_subtype _ _ hi
    rw [heq,show π x = y from Equiv.swap_apply_left _ _] at hx
    exact hi ((show j = i from congrArg Subtype.val hx) ▸ hj)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert π (univ.image (liftPerm h)))) (f := weight A)
    fun σ _ _ => (weight_pos ha σ).le)
  rw [sum_insert hn]
  exact lt_add_of_pos_left _ (weight_pos ha π)

def twin (A : Matrix α α ℝ) (S : Finset α) :=
  principal A S * principal (fun i j => (A i j)⁻¹) S

theorem twin_data (ha : ∀ i j, 0 < A i j) :
    Positive U (twin A) ∧ Rises U (twin A) := by
  let B : Matrix α α ℝ := fun i j => (A i j)⁻¹
  have hb : ∀ i j, 0 < B i j := fun i j => inv_pos.mpr (ha i j)
  refine ⟨fun S _ _ => mul_pos (principal_pos ha S) (principal_pos hb S),?_⟩
  intro S T _ h _
  have he : (∏ j ∈ T \ S, A j j) * (∏ j ∈ T \ S, B j j) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one (fun i _ => mul_inv_cancel₀ (ha i i).ne')
  have hm := mul_le_mul (principal_bound ha h) (principal_bound hb h)
    (mul_pos (principal_pos hb S) (prod_pos fun j _ => hb j j)).le (principal_pos ha T).le
  rw [mul_mul_mul_comm,he,mul_one] at hm
  exact hm

theorem twin_result (ha : ∀ i j, 0 < A i j) {k : ℕ} (hk : 1 ≤ k) (hl : k < U.card) :
    QuasiConvex U (twin A) ∧
    Weak (flags U k) (X (Real.log ∘ twin A)) (Y (Real.log ∘ twin A)) ∧
    normalized false U (twin A) k ≤ normalized false U (twin A) (k+1) := by
  obtain ⟨hp,hr⟩ := twin_data (U := U) ha
  exact ⟨hr.quasi hp,hr.logs hp hk,hr.chain hp hk hl⟩

end Gyires
