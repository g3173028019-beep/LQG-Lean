import LQG.Geometry.SpinOneShapeAlgebra
/-! The physical full Cartesian-wave inner product reduces exactly to the
metric diag(9,12,180). Third-angle closure and all measurement forms in
the qutrit chart thus refer to actual Gauss-invariant spin-one states. -/
namespace LQG.Geometry.SpinOneShapeReadout
open Lean.Grind LQG.Geometry.SpinOneCartesianGauss LQG.Geometry.SpinOneShapeOperators
open LQG.Geometry.SpinOneShapeAlgebra
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local instance] Ring.intCast Semiring.natCast
variable {R:Type} [CommRing R]

def dot (v w:Amp R) := 9*v.s*w.s+12*v.t*w.t+180*v.u*w.u
def cartInner (v w:Amp R) : R := ((List.range 81).map (fun p=>ket v p*ket w p)).sum

def abasis : Axis→Nat→Int | .s=>S | .t=>T | .u=>U
def weighted (i:Axis) : Form := (List.range 81).map (fun p=>(p,abasis i p))
theorem metric_grid : (val (R:=Int) S (weighted .s),val T (weighted .s),val U (weighted .s),
    val S (weighted .t),val T (weighted .t),val U (weighted .t),
    val S (weighted .u),val T (weighted .u),val U (weighted .u)) =
    (9,0,0,0,12,0,0,0,180) := by
 simp only [Prod.mk.injEq];repeat (first | apply And.intro | decide)

theorem true_inner (v w:Amp R) : cartInner v w=dot v w := by
 have hS (xs:List Nat) : (xs.map (fun p=>ket v p*ket w p)).sum=
    v.s*val (ket w) (xs.map fun p=>(p,S p))+v.t*val (ket w) (xs.map fun p=>(p,T p))+
    v.u*val (ket w) (xs.map fun p=>(p,U p)) := by
   induction xs with
   | nil=>simp [val];grind
   | cons p xs ih=>simp only [List.map_cons,List.sum_cons,val];rw [ih];simp only [ket];grind
 have q:=hS (List.range 81)
 change cartInner v w=v.s*val (ket w) (weighted .s)+v.t*val (ket w) (weighted .t)+
    v.u*val (ket w) (weighted .u) at q
 have m:=metric_grid
 simp only [Prod.mk.injEq] at m
 rcases m with ⟨a,b,c,d,e,f,g,h,i⟩
 simp only [q,read_ket,a,b,c,d,e,f,g,h,i,dot];grind

def Z (v:Amp R) : Amp R := ⟨-8*v.t,-6*v.s-3*v.t-15*v.u,-v.t-9*v.u⟩
theorem third_table : (List.range 81).all (fun p=>
    (6*pairValue 0 2 S p,6*pairValue 0 2 T p,6*pairValue 0 2 U p)==
    (-6*T p,-8*S p-3*T p-U p,-15*T p-9*U p))=true := by decide

theorem third_action (v:Amp R) (p:Nat) (hp:p<81) :
    6*val (ket v) (pairRow 0 2 p)=ket (Z v) p := by
 have h:=eq_of_beq (List.all_eq_true.mp third_table p (List.mem_range.mpr hp))
 simp only [Prod.mk.injEq] at h
 rcases h with ⟨h0,h1,h2⟩
 have a:=congrArg (fun z:Int=>(z:R)) h0
 have b:=congrArg (fun z:Int=>(z:R)) h1
 have c:=congrArg (fun z:Int=>(z:R)) h2
 simp only [pairValue,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at a b c
 simp only [read_ket,ket,Z];grind

theorem closure (v:Amp R) : add (mul 6 (X v)) (add (Y v) (Z v))=mul (-12) v := by
 simp [add,mul,X,Y,Z];grind

/-- Every histogram of one face-pair is determined by I,D,D²: the three
pair-Casimir eigenvalues of D are −2,−1,+1. The polynomials below are
the spectral numerators for 6D (common denominator 216), including at
D02; no eigenstate assumption on the measured wave. -/
def xa (v:Amp R) := mul 6 (X v)
def projS (D:Amp R→Amp R) (v:Amp R) := mul 2 (sub (D (D v)) (mul 36 v))
def projT (D:Amp R→Amp R) (v:Amp R) := mul 3 (sub (add (mul 72 v) (mul (-6) (D v))) (D (D v)))
def projU (D:Amp R→Amp R) (v:Amp R) := add (add (D (D v)) (mul 18 (D v))) (mul 72 v)
theorem spectra (D:Amp R→Amp R) (which:D=xa ∨ D=Y ∨ D=Z) (v:Amp R) :
    add (add (projS D v) (projT D v)) (projU D v)=mul 216 v ∧
    D (projS D v)=mul (-12) (projS D v) ∧
    D (projT D v)=mul (-6) (projT D v) ∧ D (projU D v)=mul 6 (projU D v) := by
 rcases which with rfl|rfl|rfl <;>
  simp only [projS,projT,projU,xa,X,Y,Z,add,sub,mul,Amp.mk.injEq] <;> grind
#print axioms true_inner
#print axioms spectra
end LQG.Geometry.SpinOneShapeReadout
