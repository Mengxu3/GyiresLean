import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Hermite--Biehler in the degree pattern of Lemma 5.2.
After common real factors have been removed, f + i g has all roots
strictly below the axis. Reflection gives real-rootedness and its
logarithmic derivative gives the strict Wronskian sign. -/
open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace Gyires.HB

def up (f : ℝ[X]) := f.map Complex.ofRealHom
def pencil (f g : ℝ[X]) := up f + C I * up g

def Stable (f g : ℝ[X]) :=
  ∀ z : ℂ, 0 < z.im → ∀ y : ℂ, 0 < y.im → (up f).eval z + y * (up g).eval z ≠ 0

structure Pair (f g : ℝ[X]) : Prop where
  nf : f ≠ 0
  ng : g ≠ 0
  degree : f.natDegree = g.natDegree + 1
  stable : Stable f g

def Apart (f g : ℝ[X]) := ∀ x : ℝ, f.eval x = 0 → g.eval x ≠ 0

variable {f g : ℝ[X]}

@[simp] lemma up_eval (f : ℝ[X]) (x : ℝ) : (up f).eval (x:ℂ) = f.eval x :=
  (eval_map Complex.ofRealHom _).trans (eval₂_at_apply Complex.ofRealHom x)

lemma up_conj (f : ℝ[X]) (z : ℂ) : (up f).eval (conj z) = conj ((up f).eval z) := by
  have he : (up f).map (starRingEnd ℂ) = up f := by
    unfold up; rw [map_map]
    congr 1; ext; simp
  rw [← eval₂_at_apply,eval₂_eq_eval_map,he]

lemma Pair.deg (h : Pair f g) : (pencil f g).degree = f.degree := by
  have hu : g.degree < f.degree := by
    rw [degree_eq_natDegree h.ng,degree_eq_natDegree h.nf,h.degree]
    exact_mod_cast Nat.lt_succ_self _
  rw [pencil,add_comm,degree_add_eq_right_of_degree_lt (by
    rw [degree_C_mul I_ne_zero,up,up,degree_map,degree_map]; exact hu),up,degree_map]

lemma Pair.nz (h : Pair f g) : pencil f g ≠ 0 :=
  degree_ne_bot.mp (h.deg ▸ degree_ne_bot.mpr h.nf)

lemma Pair.root (h : Pair f g) : ∃ z, z ∈ (pencil f g).roots := by
  have hd : 0 < (pencil f g).degree := by
    rw [h.deg,degree_eq_natDegree h.nf,h.degree]
    exact_mod_cast Nat.succ_pos _
  obtain ⟨z,hz⟩ := Complex.exists_root hd
  exact ⟨z,(mem_roots h.nz).mpr hz⟩

lemma Pair.below (h : Pair f g) (ha : Apart f g) (z : ℂ) (hz : z ∈ (pencil f g).roots) :
    z.im < 0 := by
  have he := (mem_roots h.nz).mp hz
  rw [IsRoot.def,pencil,eval_add,eval_mul,eval_C] at he
  by_contra! hn
  rcases hn.eq_or_lt with e|e
  · have hr : z = z.re := Complex.ext rfl (by simp [e.symm])
    rw [hr,up_eval,up_eval] at he
    exact ha z.re (by simpa using congrArg Complex.re he) (by simpa using congrArg Complex.im he)
  exact h.stable z e I (by simp) he

lemma product_strict {s : Multiset ℂ} (hs : ∃ z, z ∈ s) {u v : ℂ → ℝ}
    (hu : ∀ z, 0 ≤ u z) (h : ∀ z ∈ s, u z < v z) :
    (s.map u).prod < (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    have hx := h a (Multiset.mem_cons_self _ _)
    by_cases hn : ∃ z, z ∈ s
    · have ht := ih hn (fun z hz => h z (Multiset.mem_cons_of_mem hz))
      have hp : 0 ≤ (s.map u).prod := by
        clear hx h ih ht hn hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons b t iht => simpa only [Multiset.map_cons,Multiset.prod_cons] using mul_nonneg (hu b) iht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx.le hp)
        (mul_lt_mul_of_pos_left ht ((hu a).trans_lt hx))
    have : s = 0 := by
      by_contra hn'; exact hn (Multiset.exists_mem_of_ne_zero hn')
    simpa [this] using hx

lemma Pair.reflect_lt (h : Pair f g) (ha : Apart f g) {z : ℂ} (hz : 0 < z.im) :
    normSq ((pencil f g).eval (conj z)) < normSq ((pencil f g).eval z) := by
  rw [eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits _),
    eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits _),map_mul,map_mul,
    map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply mul_lt_mul_of_pos_left _ (normSq_pos.mpr (leadingCoeff_ne_zero.mpr h.nz))
  apply product_strict h.root (fun _ => normSq_nonneg _)
  intro a ha'
  simp only [Function.comp_apply,normSq_apply,sub_re,sub_im,conj_re,conj_im]
  nlinarith [mul_neg_of_pos_of_neg hz (h.below ha a ha')]

lemma Pair.splits (h : Pair f g) (ha : Apart f g) : f.Splits (RingHom.id ℝ) := by
  apply splits_id_of_splits Complex.ofRealHom (IsAlgClosed.splits_codomain _)
  intro z hz
  have he : (up f).eval z = 0 := (mem_roots (Polynomial.map_ne_zero h.nf)).mp hz
  have hu (w : ℂ) (hw : (up f).eval w = 0) : w.im ≤ 0 := by
    by_contra! ht
    have hh := h.reflect_lt ha ht
    simp [pencil,up_conj,hw] at hh
  have h1 := hu z he
  have h2 := hu (conj z) (by rw [up_conj,he,map_zero])
  rw [conj_im] at h2
  exact ⟨z.re,Complex.ext rfl (show 0 = z.im by linarith)⟩

lemma Pair.wronskian (h : Pair f g) (ha : Apart f g) (x : ℝ) :
    0 < f.derivative.eval x * g.eval x - f.eval x * g.derivative.eval x := by
  let p := pencil f g
  have hx : p.eval (x:ℂ) ≠ 0 := by
    intro he
    exact (h.below ha _ ((mem_roots h.nz).mpr he)).false
  have ht : (p.derivative.eval (x:ℂ) / p.eval (x:ℂ)).im < 0 := by
    rw [eval_derivative_div_eval_of_ne_zero_of_splits (IsAlgClosed.splits _) hx]
    change imAddGroupHom _ < 0
    rw [map_multiset_sum,Multiset.map_map]
    have hh (z : ℂ) (hz : z ∈ p.roots) :
        imAddGroupHom (1/((x:ℂ)-z)) < 0 := by
      change (1/((x:ℂ)-z)).im < 0
      have hi : 0 < ((x:ℂ)-z).im := by simpa using h.below ha z hz
      rw [one_div,inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hi) (normSq_pos.mpr (by intro e; simp [e] at hi))
    obtain ⟨z,hz⟩ := h.root
    exact (Multiset.sum_lt_sum (s := p.roots) (g := fun _ => (0:ℝ))
      (fun a hb => (hh a hb).le) ⟨z,hz,hh z hz⟩).trans_eq Multiset.sum_map_zero
  rw [div_im,← sub_div] at ht
  have hn := (div_neg_iff.mp ht).resolve_left (fun he => (normSq_nonneg _).not_gt he.2)
  have hneg := hn.1
  simp only [p,pencil,derivative_add,derivative_C_mul,up,derivative_map,eval_add,
    eval_mul,eval_C] at hneg
  change (((up f.derivative).eval (x:ℂ) + I*(up g.derivative).eval (x:ℂ)).im *
    ((up f).eval (x:ℂ)+I*(up g).eval (x:ℂ)).re - _ < 0) at hneg
  simp only [← show ∀ r : ℝ[X], up r = r.map Complex.ofRealHom from fun _ => rfl,up_eval,
    add_im,add_re,ofReal_re,ofReal_im,I_mul_re,I_mul_im] at hneg
  linarith

end Gyires.HB
