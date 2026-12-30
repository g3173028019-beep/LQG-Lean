import LQG.Canonical.CubicDustBrownJetSamples

namespace LQG.Canonical.CubicDustBrownJetProof
open LQG.Canonical.CubicDustBrownJetSamples

local infixl:65 " ⊞ " => plus
local infixl:70 " ⊠ " => times

/-- Colexicographic rank of a three-element multiset, with 0 padding. -/
def slot (i j k : Nat) : Nat :=
  let low := min i (min j k)
  let high := max i (max j k)
  let mid := i+j+k-low-high
  low + mid*(mid+1)/2 + high*(high+1)*(high+2)/6

def coeff (tab : Array Nat) (field order i j k : Nat) : Nat :=
  let n := (tab[slot i j k]?).getD 0
  cf (if field=0 then n%68719476736 else n/68719476736) order

def d₁ (tab : Array Nat) (f i : Nat) :=
  coeff tab f 1 0 0 (i+1)
def d₂ (tab : Array Nat) (f i j : Nat) :=
  let e := coeff tab f 2
  resDiff (e 0 (i+1) (j+1)) (e 0 0 (i+1) + e 0 0 (j+1))
def d₃ (tab : Array Nat) (f i j k : Nat) :=
  let e := coeff tab f 3
  let a := i+1
  let b := j+1
  let c := k+1
  resDiff (e a b c+e 0 0 a+e 0 0 b+e 0 0 c)
    (e 0 a b+e 0 a c+e 0 b c)

/-- ∂_s and ∂_s∂_t of E_i V_j in the total Euclidean/volume Poisson
bracket, before specializing the two independent Gauss momenta to zero.
The padding t=10 requests the first, rather than the second, derivative. -/
def kProductTerm (tab : Array Nat) (s t i j : Nat) : Nat :=
  if t=10 then
    (d₂ tab 0 i s*d₁ tab 1 j + d₁ tab 0 i*d₂ tab 1 j s)%11
  else
    (d₃ tab 0 i s t*d₁ tab 1 j + d₂ tab 0 i s*d₂ tab 1 j t +
     d₂ tab 0 i t*d₂ tab 1 j s + d₁ tab 0 i*d₃ tab 1 j s t)%11

def kDerivative (tab : Array Nat) (s t : Nat) :=
  let f := kProductTerm tab s t
  resDiff (f 2 0 + f 3 1 + f 6 4 + f 7 5)
         (f 0 2 + f 1 3 + f 4 6 + f 5 7)

def kWord (tab : Array Nat) : Nat :=
  ((List.range 10).flatMap fun s => (List.range 11).map fun t =>
    kDerivative tab s t * 16^(11*s+t)).sum

/-- 110 independent actual K-derivatives, exact 4-bit digits modulo 11. -/
def expectedK : Nat :=
  0x8092a07046909a22395355a22000400001a200403800203043a389447940a8299450503327865a4308898a823650099684079500445203

theorem totalVolumeBracket : kWord words = expectedK := by
  rw [allDirectionalWords]
  decide +kernel

def nibble (word s t : Nat) := (word / 16^(11*s+t))%16

def signedR (wk t i : Nat) : J :=
  let v := fun q => if t < 10 ∧ t=q then 1 else 0
  let f := layer v i
  let g := fun s => pack (nibble wk s 10) (if t<10 then nibble wk s t else 0) 0 0
  let A := 6 ⊠ (g 2 ⊞ g 3)
  let B := g (6+i)
  let P := f.sinB ⊠ g (8+i)
  let L := (f.rInvW ⊠ ((B ⊠ B) ⊞ (P ⊠ P))) ⊞
    (2 ⊠ A ⊠ ((f.wYInvR ⊠ B) ⊞ (f.wZInvR ⊠ P)))
  let C := diff f.eu (4 ⊠ L)
  diff (C ⊠ C) (f.vec ⊠ f.vec)

def canonicalPB (wk : Nat) : Nat :=
  let read := fun i j => cf (signedR wk i 1) 1 * cf (signedR wk j 0) 1
  resDiff (read 0 2+read 1 3+read 4 6+read 5 7)
         (read 2 0+read 3 1+read 6 4+read 7 5)

theorem trueFinitePoisson : canonicalPB (kWord words) = 6 := by
  rw [totalVolumeBracket]
  decide +kernel

theorem noRationalRootCertificate :
    (List.range 13).all (fun x => decide ((8*x*x+8*x+1)%13 ≠ 0)) = true := by
  decide +kernel

theorem specialization :
    (6*3*3+7*3+2)%11=0 ∧ (199667028127:Nat)%13=8 ∧
    (142060131712:Nat)%13=5 ∧ (1327104:Nat)%13=12 := by decide +kernel

end LQG.Canonical.CubicDustBrownJetProof
