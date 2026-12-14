import Gyires.Integers

/-! # Verification of the integer algorithm for arbitrary input data

All lemmas in this file are ordinary proofs. Evaluation of the one concrete
Boolean belongs to the separate native certificate, not to this module.
-/
open Finset
namespace Gyires.Cert
variable {α : Type*}

lemma read_head (d : ℤ) (a p : G) (l : List G) :
    read (layer d a p l) 0 = step d a (read l 0) p := by
  cases l <;> rfl

lemma read_next (d : ℤ) (a p : G) (l : List G) (k : ℕ) :
    read (layer d a p l) (k+1) = step d a (read l (k+1)) (read l k) := by
  induction k generalizing l p with
  | zero => cases l <;> simp [layer,read,step,read_head]
  | succ k ih =>
    cases l with
    | nil => simp [layer,read,step]
    | cons b bs => exact ih b bs

noncomputable def asC (b : G) : ℂ := ⟨b.1,b.2⟩

lemma asC_step (d : ℤ) (a b p : G) :
    asC (step d a b p) = asC a * asC b + (d : ℂ) * asC p := by
  apply Complex.ext <;> simp [step,asC]

lemma sqAbs_cast (b : G) :
    (sqAbs b : ℝ) = Complex.normSq (asC b) := by simp [sqAbs,asC,Complex.normSq_apply]

variable [DecidableEq α] {S : Finset α} {i : α}

lemma coeff_zero (x y : α → ℂ) (S : Finset α) :
    coeff x y S 0 = ∏ j ∈ S, x j := by simp [coeff,formTerm]

lemma coeff_next (x y : α → ℂ) (hi : i ∉ S) (k : ℕ) :
    coeff x y (insert i S) (k+1) = x i * coeff x y S (k+1) + y i * coeff x y S k := by
  have hn {m : ℕ} {W} (hw : W ∈ S.powersetCard m) : i ∉ W :=
    fun h => hi ((mem_powersetCard.mp hw).1 h)
  have hd : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert i)) := by
    apply disjoint_left.mpr
    intro W hw hw'
    obtain ⟨T,_,rfl⟩ := mem_image.mp hw'
    exact hn hw (mem_insert_self _ _)
  have hj : Set.InjOn (insert i) (↑(S.powersetCard k) : Set (Finset α)) := by
    intro V hv W hw he
    simpa only [erase_insert (hn hv),erase_insert (hn hw)] using
      congrArg (fun T : Finset α => T.erase i) he
  unfold coeff
  rw [powersetCard_succ_insert hi, sum_union hd,sum_image hj,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun W hw => ?_
    rw [formTerm,formTerm,insert_sdiff_of_notMem S (hn hw),prod_insert (by simp [hi])]
    ring
  · refine sum_congr rfl fun W hw => ?_
    rw [formTerm,formTerm,insert_sdiff_insert,sdiff_insert_of_notMem hi,prod_insert (hn hw)]
    ring

theorem poly_correct (d : ℤ) (a : α → G) (l : List α) (hl : l.Nodup) (k : ℕ) :
    asC (read (poly d a l) k) = coeff (asC ∘ a) (fun _ => (d:ℂ)) l.toFinset k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [poly,read,coeff_zero,asC,Complex.ext_iff]
    | succ k =>
      have he : (∅ : Finset α).powersetCard (k+1) = ∅ := by
        exact not_nonempty_iff_eq_empty.mp (by simp [powersetCard_nonempty])
      simp [poly, read, coeff, he, asC, Complex.ext_iff]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa
    rw [List.toFinset_cons,poly]
    cases k with
    | zero =>
      rw [read_head,asC_step,ih ht,coeff_zero,coeff_zero,prod_insert hi']
      simp [asC,Complex.ext_iff]
    | succ k =>
      rw [read_next,asC_step,ih ht,ih ht,coeff_next _ _ hi']
      rfl

end Gyires.Cert

namespace Gyires.Cert
open Finset
variable {α : Type*} [LinearOrder α]

theorem intEnergy_correct (d : ℤ) (a : α → G) (S : Finset α) :
    (intEnergy d a S : ℝ) = energy (asC ∘ a) (fun _ => (d:ℂ)) S := by
  unfold intEnergy energy
  dsimp only
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,sqAbs_cast,
    poly_correct _ _ _ (sort_nodup _ _),sort_toFinset]

theorem check_correct (d : ℤ) (a : α → G) (S : Finset α) (h : check d a S = true) :
    let b := energy (asC ∘ a) (fun _ => (d:ℂ))
    106 * b S ^ (S.card-1) < deletion b S ∧ deletion b S < 107 * b S ^ (S.card-1) := by
  have he : 106 * left d a S < right d a S ∧ right d a S < 107 * left d a S :=
    of_decide_eq_true h
  have h' : 106 * (left d a S : ℝ) < (right d a S : ℝ) ∧
      (right d a S : ℝ) < 107 * (left d a S : ℝ) := by exact_mod_cast he
  simpa only [left,right,Int.cast_prod,Int.cast_pow,intEnergy_correct,deletion] using h'

theorem conclusion {d : ℤ} (hd : 0 < d) (a : α → G) (S : Finset α)
    (hn : 2 ≤ S.card) (h : check d a S = true) :
    let m := S.card * (S.card-1)
    let f := realPer (target (asC ∘ a) d m)
    106/3 < ratio f S ∧ ¬ Convex S f ∧ normalized true S f S.card < normalized true S f (S.card-1) := by
  apply counter_of_energy (hD := (show (0:ℝ) < d by exact_mod_cast hd)) (asC ∘ a) hn
  simpa only [Complex.ofReal_intCast] using (check_correct d a S h).1

end Gyires.Cert
