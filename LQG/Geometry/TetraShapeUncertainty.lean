import LQG.Geometry.TetraOrderedProducts
/-! Exact Schrödinger–Robertson tradeoff for two intersecting quantum
dihedral measurements. Its slack measures true mixedness of the physical
Gauss qubit, not a defect artificially caused by an omitted covariance. -/
namespace LQG.Geometry.TetraShapeUncertainty
open Lean.Grind Std
open LQG.Geometry.TetraShapePolarization LQG.Geometry.TetraShapeTomography
open LQG.Geometry.TetraOrderedProducts
variable {R:Type} [CommRing R]

def V1 (s:List (State R)) := H s*sumF s (realWord [a,a])-(B1 s)^2
def V2 (s:List (State R)) := H s*sumF s (realWord [b,b])-(B2 s)^2
def covR (s:List (State R)) := H s*sumF s (realWord [a,b])-B1 s*B2 s
def covI (s:List (State R)) := H s*sumF s (imagWord [a,b])
def slack (s:List (State R)) := V1 s*V2 s-(covR s)^2-(covI s)^2

theorem agg (s:List (State R)) :
    sumF s (realWord [a,a])=2*B1 s ∧ sumF s (realWord [b,b])=2*B2 s ∧
    sumF s (realWord [a,b])=4*sumF s X-12*sumF s C ∧ sumF s (imagWord [a,b])= -12*sumF s D := by
  induction s with
  | nil=>simp [sumF,B1,B2,realSum];grind
  | cons z s ih=>
    have hw:=physical_words z
    simp only [B1,B2,realSum,a,b,sumF,List.map_cons,List.sum_cons] at ih hw ⊢;grind

/-- All magnetic inputs are the actual doubled pair projectors. Divide
by H^4 for normalized states and by 16 for ordinary (not doubled)
pair projectors. Their exact covariance commutator reads signed Q. -/
theorem uncertainty_identity (s:List (State R)) :
    slack s=144*(H s)^2*spread s ∧ 2*covI s= -H s*Q4 s := by
  have h:=mixture_readings s;have g:=agg s;have z:=lagrange s
  unfold slack V1 V2 covR covI
  rw [g.1,g.2.1,g.2.2.1,g.2.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2.2,←z];grind

theorem saturation (v:State R) : slack [v]=0 := by
  rw [(uncertainty_identity [v]).1];simp [spread,sumF];grind

theorem pure_isotropic (v:State R) (h1:B1 [v]=H [v]) (h2:B2 [v]=H [v]) (h3:B3 [v]=H [v]) :
    (Q4 [v])^2=3*(H [v])^2 := by
  have h:=exact_ellipsoid [v];simp only [h1,h2,h3,spread,sumF,List.map_nil,List.sum_nil] at h;grind

/-- Strict orientation ambiguity with rational coordinates: the positive
state has (p1,p2,p3)=(1/4,5/8,5/8), Q=3/8; its conjugate changes Q's
sign with no change to any of the three complete binary spin readings. -/
theorem opposite_witness :
    let v:State R:=⟨1,0,0,1⟩;let w:=conj v
    H [v]=16 ∧ B1 [v]=8 ∧ B2 [v]=20 ∧ B3 [v]=20 ∧ Q4 [v]=24 ∧
    H [w]=16 ∧ B1 [w]=8 ∧ B2 [w]=20 ∧ B3 [w]=20 ∧ Q4 [w]= -24 := by
  let v:State R:=⟨1,0,0,1⟩
  have h:=mixture_readings [v];have h':=conjugates [v]
  simp only [sumF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,X,Y,C,D,v] at h
  simp only [List.map_cons,List.map_nil] at h';dsimp only;grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem nn (s:List (State R)) : (covR s)^2+(covI s)^2≤V1 s*V2 s := by
  have E:0≤(H s)^2:=by
    by_cases h:0≤H s
    · have e:=OrderedRing.mul_nonneg h h;grind
    · have e:=OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show H s≤0 by grind) (show H s≤0 by grind);grind
  have p:=OrderedRing.mul_nonneg E (nonnegative s);have h:=uncertainty_identity s
  unfold slack at h;grind

#print axioms uncertainty_identity
#print axioms saturation
#print axioms opposite_witness
end LQG.Geometry.TetraShapeUncertainty
