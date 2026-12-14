import Gyires

/-! Standalone checks of the mathematical contracts. These examples ask
for the inequalities directly, including the binomial normalizations. -/
open Finset Gyires
open scoped ComplexOrder
noncomputable section
namespace Contract

def pm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :=
  (A.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)).permanent

def level {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (∏ S ∈ (univ : Finset (Fin n)).powersetCard k, pm A S) ^
    (1 / ((n-1).choose (k-1) : ℝ))

example (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 < A i j)
    (h2 : ∀ i j k l, i < j → k < l → A i l * A j k ≤ A i k * A j l) :
    (∀ S : Finset (Fin n), 2 ≤ S.card →
      (∏ i ∈ S, pm A (S.erase i)) < (pm A S) ^ (S.card - 1)) ∧
    (∀ k, 1 ≤ k → k < n → level A k < level A (k+1)) := by
  obtain ⟨hl,hg⟩ := tp2_strict (U := univ) ha h2
  rw [card_univ,Fintype.card_fin] at hg
  refine ⟨fun S hs => hl S (subset_univ _) hs,?_⟩
  intro k hk hn
  have h := hg k hk hn
  unfold normalized at h
  rw [card_univ,Fintype.card_fin] at h
  exact h

example (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ k : ℕ, ∀ r c : Fin k → Fin n, StrictMono r → StrictMono c →
      0 < (A.submatrix r c).det) :
    Gyires.Convex univ (principal A) ∧
    (∀ k, 1 ≤ k → k < n → level A k < level A (k+1)) := by
  obtain ⟨hl,hg⟩ := conjectures_22_32 (U := univ) (A := A) h
  rw [card_univ,Fintype.card_fin] at hg
  refine ⟨fun S hs hn => (hl S hs hn).le,?_⟩
  intro k hk hn
  have he := hg k hk hn
  unfold normalized at he
  rw [card_univ,Fintype.card_fin] at he
  exact he

example : ∃ A : Matrix (Fin 350) (Fin 350) ℂ, A.IsHermitian ∧ A.PosDef ∧
    (∀ S, 0 < realPer A S ∧ principal A S = (realPer A S : ℂ)) ∧
    (realPer A univ)^349 < (∏ i : Fin 350, realPer A (univ.erase i)) ∧
    normalized true univ (realPer A) 350 < normalized true univ (realPer A) 349 :=
  Cert.fails_21_31

example : ∃ A : Matrix (Fin 16384) (Fin 16384) ℂ, A.IsHermitian ∧ A.PosDef ∧
    (∀ i, A i i = 1) ∧ 1 < ratio (realPer A) univ := Cert.appendix_B

end Contract
