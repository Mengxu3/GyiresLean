import Gyires.Deletion
import Gyires.TP2

/-! Permanents of submatrices with independent row and column sets.
We sum over bijections. A nonsquare submatrix contributes zero. -/
open Finset Equiv
noncomputable section
namespace Gyires.Minors
variable {α K : Type*} [DecidableEq α] [CommSemiring K]
variable {R C : Finset α} {i j : α}

def per (A : α → α → K) (R C : Finset α) : K :=
  ∑ e : ↥R ≃ ↥C, ∏ a : ↥R, A a.val (e a).val

lemma transpose (A : α → α → K) (R C : Finset α) :
    per (flip A) C R = per A R C := by
  let t : (↥C ≃ ↥R) ≃ (↥R ≃ ↥C) := ⟨Equiv.symm,Equiv.symm,fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv t
  intro e
  apply Fintype.prod_equiv e
  intro x
  simp [flip,t]

lemma principal_eq (A : Matrix α α K) (R : Finset α) : principal A R = per A R R :=
  (transpose A R R)

lemma ext {A B : α → α → K} (h : ∀ i ∈ R, ∀ j ∈ C, A i j = B i j) :
    per A R C = per B R C :=
  sum_congr rfl fun e _ => prod_congr rfl fun x _ => h _ x.property _ (e x).property

@[simp] lemma empty (A : α → α → K) : per A ∅ ∅ = 1 :=
  (principal_eq (Matrix.of A) ∅).symm.trans (principal_empty _)

lemma rect (A : α → α → K) (h : R.card ≠ C.card) : per A R C = 0 := by
  apply sum_eq_zero
  intro e _
  exact (h (by simpa using Fintype.card_congr e)).elim

def expand (hi : i ∈ R) (hj : j ∈ C) (e : ↥(R.erase i) ≃ ↥(C.erase j)) : ↥R ≃ ↥C :=
  (Words.opEquiv hi).symm.trans ((optionCongr e).trans (Words.opEquiv hj))

@[simp] lemma expand_self (hi : i ∈ R) (hj : j ∈ C) (e : ↥(R.erase i) ≃ ↥(C.erase j)) :
    expand hi hj e ⟨i,hi⟩ = ⟨j,hj⟩ := by simp [expand,Words.opEquiv]

lemma expand_other (hi : i ∈ R) (hj : j ∈ C) (e : ↥(R.erase i) ≃ ↥(C.erase j))
    (a : ↥(R.erase i)) :
    (expand hi hj e ⟨a.val,(mem_erase.mp a.property).2⟩).val = (e a).val := by
  simp [expand,Words.opEquiv,(mem_erase.mp a.property).1]

def restrict (hi : i ∈ R) (e : ↥R ≃ ↥C) : ↥(R.erase i) ≃ ↥(C.erase (e ⟨i,hi⟩).val) where
    toFun a := ⟨(e ⟨a.val,(mem_erase.mp a.property).2⟩).val,mem_erase.mpr
      ⟨fun h => (mem_erase.mp a.property).1 (congrArg Subtype.val (e.injective (Subtype.ext h))),
        (e _).property⟩⟩
    invFun b := ⟨(e.symm ⟨b.val,(mem_erase.mp b.property).2⟩).val,mem_erase.mpr
      ⟨fun h => (mem_erase.mp b.property).1 (congrArg Subtype.val ((e.symm_apply_eq (x := (⟨b.val,(mem_erase.mp b.property).2⟩ : ↥C)) (y := ⟨i,hi⟩)).mp (Subtype.ext h))),
        (e.symm _).property⟩⟩
    left_inv a := by simp
    right_inv b := by simp

def cuts (hi : i ∈ R) (C : Finset α) :
    (Σ j : ↥C, ↥(R.erase i) ≃ ↥(C.erase j.val)) ≃ (↥R ≃ ↥C) :=
  Equiv.ofBijective (fun u => expand hi u.1.property u.2) (by
    constructor
    · rintro ⟨j,e⟩ ⟨k,f⟩ he
      change expand hi j.property e = expand hi k.property f at he
      have hj := congrArg (fun g : ↥R ≃ ↥C => g ⟨i,hi⟩) he
      simp only [expand_self] at hj
      change j = k at hj
      subst k
      congr 1
      apply Equiv.ext
      intro a
      apply Subtype.ext
      rw [← expand_other hi j.property e a,he,expand_other]
    · intro e
      refine ⟨⟨e ⟨i,hi⟩,restrict hi e⟩,?_⟩
      apply Equiv.ext
      intro a
      by_cases ha : a.val = i
      · rw [show a = ⟨i,hi⟩ from Subtype.ext ha]
        exact expand_self hi (e ⟨i,hi⟩).property (restrict hi e)
      exact Subtype.ext (expand_other hi (e ⟨i,hi⟩).property (restrict hi e)
        ⟨a.val,mem_erase.mpr ⟨ha,a.property⟩⟩))

lemma row (A : α → α → K) (hi : i ∈ R) (C : Finset α) :
    per A R C = ∑ j ∈ C, A i j * per A (R.erase i) (C.erase j) := by
  unfold per
  rw [← Equiv.sum_comp (cuts hi C), Fintype.sum_sigma, sum_subtype C (p := fun j => j ∈ C)
    (fun _ => Iff.rfl) (fun j => A i j * _)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.prod_comp (Words.opEquiv hi),Fintype.prod_option]
  change A i (expand hi j.property e ⟨i,hi⟩).val * _ = _
  rw [expand_self]
  congr 1
  exact prod_congr rfl fun a _ => congrArg (A a.val) (expand_other hi j.property e a)

lemma col (A : α → α → K) (R : Finset α) (hj : j ∈ C) :
    per A R C = ∑ i ∈ R, A i j * per A (R.erase i) (C.erase j) := by
  rw [← transpose A, row _ hj]
  simp only [transpose,flip]

end Gyires.Minors
