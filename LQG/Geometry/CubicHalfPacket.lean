import LQG.Geometry.CubicHalfVolume

/-! The elementary cubic coherent packet has opposite pure spinors along all
three axes. The unnormalized rational-complex tensor below differs from the
unit tensor only by a common factor 1/4. We project before evaluating signed
grasping. Therefore these are genuine finite-spin, post-Gauss readings, not
classical volume formulas with a quantum area substituted. -/
namespace LQG.Geometry.CubicHalfPacket
open LQG.Geometry.CubicHalfGauss LQG.Geometry.CubicHalfVolume
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
@[ext] structure ZI where
  re:Int
  im:Int
deriving DecidableEq, BEq, Repr
def plus (a b:ZI) : ZI := ⟨a.re+b.re,a.im+b.im⟩
def times (a b:ZI) : ZI := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def scl (s:Int) (a:ZI) : ZI := ⟨s*a.re,s*a.im⟩
def bar (a:ZI) : ZI := ⟨a.re,-a.im⟩
def Iunit : ZI := ⟨0,1⟩
def one : ZI := ⟨1,0⟩
def zero : ZI := ⟨0,0⟩
def sumZ (ps:List Nat) (f:Nat→ZI) : ZI := ⟨sumI ps (fun p=>(f p).re),sumI ps (fun p=>(f p).im)⟩
def inner (S:List Nat) (f g:Nat→ZI) := sumZ S (fun p=>times (bar (f p)) (g p))

/-- Columns (1,±1), (1,±i), (1,0), (0,1). -/
def ray (i b:Nat) : ZI :=
  match i with
  | 0 => one
  | 1 => if b=0 then one else ⟨-1,0⟩
  | 2 => if b=0 then one else Iunit
  | 3 => if b=0 then one else ⟨0,-1⟩
  | 4 => if b=0 then one else zero
  | 5 => if b=0 then zero else one
  | _ => zero
def raw (p:Nat) : ZI := (List.range 6).foldl (fun a i=>times a (ray i (bit p i))) one
def coefficient (a:Nat) := sumZ (masks 3) (fun p=>scl (channel a p) (raw p))

theorem coeffs : (List.range 5).map coefficient =
    [⟨0,4⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨-4,0⟩] := by decide
theorem raw_norm : inner (List.range 64) raw raw=⟨16,0⟩ := by decide

def projected48 (p:Nat) := sumZ (List.range 5) (fun a=>scl (invWeight a*channel a p) (coefficient a))
def psi48 (p:Nat) : ZI := ⟨-4*oriented p,24*singlets p⟩
theorem projection (p:Nat) : projected48 p=psi48 p := by
  have c:=coeffs
  change [coefficient 0,coefficient 1,coefficient 2,coefficient 3,coefficient 4]=_ at c
  simp only [List.cons.injEq,and_true] at c
  rcases c with ⟨c0,c1,c2,c3,c4⟩
  change (⟨_,_⟩:ZI)=psi48 p
  ext <;> simp [projected48,psi48,sumZ,sumI,List.range_succ,scl,c0,c1,c2,c3,c4,channel,invWeight]
  <;> omega

/-- In this block K sends S to 8O and O to -48S, so this is
8Q ψ₄₈ = i K ψ₄₈ entrywise. -/
def q8psi (p:Nat) : ZI := ⟨-192*oriented p,192*singlets p⟩
theorem action_on_packet :
    (List.range 64).all (fun p=>
     q8psi p == times Iunit ⟨K (fun q=>(psi48 q).re) p, K (fun q=>(psi48 q).im) p⟩)=true := by decide

theorem norm_and_raw_moment :
    inner (masks 3) psi48 psi48=⟨5376,0⟩ ∧
    inner (masks 3) psi48 q8psi=⟨73728,0⟩ ∧
    inner (masks 3) q8psi q8psi=⟨2064384,0⟩ := by decide

/-- Exact finite spin data in the Q convention specified above. The positive
AL volume, obtained by taking a square root of |Q| and applying the chosen
overall scale, is sharp on this packet, unlike the signed Q. -/
theorem measured_readings :
    (5376:Int)*48=7*(48^2*16) ∧
    (73728:Int)*7=12*(8*5376) ∧
    (2064384:Int)=6*(8^2*5376) ∧
    (6:Int)*49-12^2=150 := by decide
#print axioms coeffs
#print axioms action_on_packet
#print axioms measured_readings
end LQG.Geometry.CubicHalfPacket
