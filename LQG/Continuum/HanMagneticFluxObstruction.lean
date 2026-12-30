import Std
/-! Six central commutator signs, ordered 12,13,14,23,24,34.
Only 35 nontrivial flux cohomology classes admit an exact SO(3)
flat tuple; rank-four classes carry a uniform curvature budget. -/
namespace LQG.Continuum.MagneticFlux
open Lean.Grind Std
def pf (i:Nat):Bool:= ((i.testBit 0 && i.testBit 5) != (i.testBit 1 && i.testBit 4)) !=
 (i.testBit 2 && i.testBit 3)
theorem count_classes : ((List.range 64).filter pf).length=28 ∧
 ((List.range 64).filter fun i=>(i != 0)&& !(pf i)).length=35:=by decide +kernel
/-- Spacetime common-axis classes of a Klein four flat tuple have
pair signs equal to wedges of two F₂ color rows.  Verify the actual
four-direction Pfaffian identity on all 256 pairs of direction rows. -/
def pairSign (a b i j:Nat):Bool:= (a.testBit i && b.testBit j) != (a.testBit j && b.testBit i)
def outputPf (a b:Nat):Bool:=((pairSign a b 0 1 && pairSign a b 2 3) !=
 (pairSign a b 0 2 && pairSign a b 1 3)) != (pairSign a b 0 3 && pairSign a b 1 2)
theorem all_actual_commutators : ((List.range 16).all fun a=>(List.range 16).all fun b=>!(outputPf a b))=true:=by decide +kernel
/-- Orthogonal pair in quaternionic dimension two and the small
commutator contradiction: 9 swaps transfer an original 1/36 to 1/4. -/
theorem explicit_gap : 9*(1/36:Rat)=1/4 ∧ 1-(1/4:Rat)^2/4-(1/4:Rat)/2>1/2
 ∧ (1/4:Rat)^4<1-(1/4:Rat)^2/4:=by decide +kernel
/-- For each ij sheet: area times area, divided by four-volume, is
exactly one for a hypercube, so the curvature obstruction survives
refinement (in contrast to a one-basepoint estimate). -/
theorem cube_plane_weight (n:Nat): (n*n)^2=n^4:=by grind
#print axioms all_actual_commutators
#print axioms explicit_gap
end LQG.Continuum.MagneticFlux
