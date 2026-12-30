import Std

/-! Six outgoing spin-1/2 edges at one cubic vertex, cyclic axes in the order
+x,-x,+y,-y,+z,-z. A magnetic word is a six-bit mask. The singlet has
magnetic weight three. On this sector R is the infinitesimal total lowering
operator with unit matrix elements from a 0 to a 1. An explicit integer
certificate, not a floating point spectral decomposition, gives the whole
kernel. Factors 48 clear all denominators. -/
namespace LQG.Geometry.CubicHalfGauss
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def bit (p i : Nat) : Nat := (p >>> i) &&& 1
def wt (p : Nat) : Nat := ((List.range 6).map (bit p)).sum
def masks (k : Nat) : List Nat := (List.range 64).filter (fun p => wt p == k)
def sumI (S : List Nat) (f : Nat → Int) : Int := (S.map f).sum
/-- Antisymmetric two-spin contraction. -/
def eps (p i j : Nat) : Int := (bit p j:Int) - (bit p i:Int)
def pairN (p i : Nat) : Int := (bit p (2*i):Int)+(bit p (2*i+1):Int)
def singlets (p : Nat) : Int := eps p 0 1 * eps p 2 3 * eps p 4 5
def mixed (a b c p : Nat) : Int :=
  eps p (2*c) (2*c+1) *
    (eps p (2*a) (2*b)*eps p (2*a+1) (2*b+1)+
     eps p (2*a) (2*b+1)*eps p (2*a+1) (2*b))
/-- In the three symmetric pair triplets this determinant is the oriented
singlet. It is orthogonal to the three mixed and the three-pair singlet. -/
def oriented (p : Nat) : Int :=
  (pairN p 1-pairN p 0)*(pairN p 2-pairN p 0)*(pairN p 2-pairN p 1)
def channel : Nat → Nat → Int
  | 0 => singlets
  | 1 => mixed 1 2 0
  | 2 => mixed 0 2 1
  | 3 => mixed 0 1 2
  | 4 => oriented
  | _ => fun _ => 0

def norm2 : Nat → Int
  | 0 => 8
  | 1 | 2 | 3 => 24
  | 4 => 48
  | _ => 0
def invWeight : Nat → Int
  | 0 => 6
  | 1 | 2 | 3 => 2
  | 4 => 1
  | _ => 0

def changeOne (q p : Nat) : Int := if p &&& q == p && wt (p ^^^ q) == 1 then 1 else 0
def completion (p q : Nat) : Int :=
  match wt (p &&& q) with
  | 3 => 12
  | 2 => -4
  | 1 => 4
  | _ => 0
def physical48 (p q : Nat) : Int :=
  sumI (List.range 5) (fun a=> invWeight a * channel a p * channel a q)
def rest48 (p q : Nat) : Int := sumI (masks 4) (fun r=>completion p r * changeOne r q)
def gram (a b : Nat) : Int := sumI (masks 3) (fun p=>channel a p*channel b p)

theorem magnetic_dimensions : (masks 3).length=20 ∧ (masks 4).length=15 ∧ (masks 2).length=15 := by decide

theorem gram_entries : (List.range 5).all (fun a=>(List.range 5).all
   (fun b=>gram a b == (if a=b then norm2 a else 0)))=true := by decide

/-- The five columns are killed separately by both total ladder operators,
not just by the z generator. Their diagonal Gram entries are positive. -/
theorem gauss_ladders :
  (List.range 5).all (fun a=>
    (masks 4).all (fun r=> sumI (masks 3) (fun p=>changeOne r p * channel a p) == 0) &&
    (masks 2).all (fun q=> sumI (masks 3) (fun p=>changeOne p q * channel a p) == 0))=true := by decide

/-- Entrywise 48I = B diag(48/||b||²) Bᵀ + X R on the ENTIRE
magnetic zero sector. Any vector killed by the lowering operator is therefore
reconstructed by the five channel columns; no other singlet is discarded. -/
theorem completeness_certificate :
  (masks 3).all (fun p=>(masks 3).all (fun q=>
      physical48 p q+rest48 p q == (if p=q then 48 else 0)))=true := by decide

theorem completeness_entry (p q:Nat) (hp:p∈masks 3) (hq:q∈masks 3) :
    physical48 p q+rest48 p q=(if p=q then 48 else 0) := by
  have h:=List.all_eq_true.mp completeness_certificate p hp
  exact beq_iff_eq.mp (List.all_eq_true.mp h q hq)

#print axioms gauss_ladders
#print axioms gram_entries
#print axioms completeness_entry
end LQG.Geometry.CubicHalfGauss
