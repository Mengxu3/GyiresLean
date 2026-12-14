import Gyires.GramBound

/-! # Exact integer evaluation of the coefficient norm (Appendix A)
The executable algorithm recomputes the product for each deleted set.
It does not depend on the Python implementation or any division.
-/
open Finset
namespace Gyires.Cert

abbrev G := ℤ × ℤ

def step (D : ℤ) (a b p : G) : G :=
  (a.1*b.1 - a.2*b.2 + D*p.1, a.1*b.2 + a.2*b.1 + D*p.2)

/-- Multiply a homogeneous form by a x + D y. The carry p is the preceding coefficient. -/
def layer (D : ℤ) (a p : G) : List G → List G
  | [] => [step D a (0,0) p]
  | b::bs => step D a b p :: layer D a b bs

def read : List G → ℕ → G
  | [], _ => (0,0)
  | b::_, 0 => b
  | _::bs, k+1 => read bs k

variable {α : Type*}

def poly (D : ℤ) (a : α → G) : List α → List G
  | [] => [(1,0)]
  | i::xs => layer D (a i) (0,0) (poly D a xs)

def sqAbs (a : G) := a.1 * a.1 + a.2 * a.2

def intEnergy [LinearOrder α] (D : ℤ) (a : α → G) (S : Finset α) : ℤ :=
  let b := poly D a (S.sort (· ≤ ·))
  ∑ k ∈ range (S.card+1), ((k.factorial:ℤ) * (S.card-k).factorial) * sqAbs (read b k)

def left [LinearOrder α] (D : ℤ) (a : α → G) (S : Finset α) : ℤ :=
  intEnergy D a S ^ (S.card-1)

def right [LinearOrder α] (D : ℤ) (a : α → G) (S : Finset α) : ℤ :=
  ∏ i ∈ S, intEnergy D a (S.erase i)

def check [LinearOrder α] (D : ℤ) (a : α → G) (S : Finset α) : Bool :=
  let p := left D a S
  let q := right D a S
  decide (106*p < q ∧ q < 107*p)

end Gyires.Cert
