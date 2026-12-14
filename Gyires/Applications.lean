import Gyires.Means
import Gyires.Entries

/-! # Direct instantiations for Corollary 3.3 and Theorem 4.1 -/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} {U : Finset α} {A : Matrix α α ℝ} {k : ℕ}

section
variable [DecidableEq α]

def sumsConclusion (U : Finset α) (q : System α) (k : ℕ) :=
  QuasiConvex U q ∧ Weak (flags U k) (X (Real.log ∘ q)) (Y (Real.log ∘ q)) ∧
    normalized false U q k ≤ normalized false U q (k+1)

def harmonicConclusion (U : Finset α) (q : System α) (k : ℕ) :=
  QuasiConcave U q ∧ Weak (flags U k) (Y (Real.log ∘ q)) (X (Real.log ∘ q)) ∧
    normalized false U q (k+1) ≤ normalized false U q k

theorem sums_result {q : System α} (h : Positive U q ∧ Rises U q) (hk : 1 ≤ k) (hn : k < U.card) :
    sumsConclusion U q k :=
  ⟨h.2.quasi h.1,h.2.logs h.1 hk,h.2.chain h.1 hk hn⟩

theorem sums_and_trace (hd : ∀ i, 0 < A i i) (hk : 1 ≤ k) (hn : k < U.card) :
    sumsConclusion U (diagSum (fun i => A i i)) k ∧
      ((∀ i j, i ≠ j → 0 ≤ A i j) → sumsConclusion U (entrySum A) k) := by
  refine ⟨sums_result (diagSum_data hd) hk hn,fun h => ?_⟩
  apply sums_result _ hk hn
  exact entrySum_data (fun i j => if he : i = j then he ▸ (hd i).le else h i j he) hd

theorem harmonic_result {q : System α} (h : Positive U q ∧ QuasiConcave U q)
    (hk : 1 ≤ k) (hn : k < U.card) : harmonicConclusion U q k := by
  refine ⟨h.2,?_,h.2.propagate h.1 hk hn⟩
  simpa only [show g false q = Real.log ∘ q by funext S; simp [g,scale]] using h.2.level h.1 hk

theorem harmonic_cases (hd : ∀ i, 0 < A i i) (hk : 1 ≤ k) (hn : k < U.card) :
    harmonicConclusion U (harmonic (diagSum (fun i => (A i i)⁻¹))) k ∧
    ((∀ i j, 0 < A i j) →
      harmonicConclusion U (harmonic (entrySum (fun i j => (A i j)⁻¹))) k) :=
  ⟨harmonic_result (H₂ hd) hk hn, fun ha => harmonic_result (H₁ ha) hk hn⟩
end

variable [LinearOrder α]

theorem entries_majorization (ha : ∀ i j, 0 < A i j) (hk : 1 ≤ k) :
    let f := g true (entries A)
    ((∀ i ∈ U, ∀ j ∈ U, i < j → 1 ≤ A i j * A j i) → Super (flags U k) (Y f) (X f)) ∧
    ((∀ i ∈ U, ∀ j ∈ U, i < j → A i j * A j i ≤ 1) → Weak (flags U k) (Y f) (X f)) :=
  ⟨fun h => ((entries_convex_iff ha).mpr h).level (entries_pos ha _) hk,
   fun h => ((entries_concave_iff ha).mpr h).level (entries_pos ha _) hk⟩

end Gyires
