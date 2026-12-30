import LQG.Kinematics.KSLocalThetaVolume

/-! Transverse dual-face compatibility for the two-node four-path AL
graph. The original extra loop obstructs simultaneous closed normals;
a genuine different polygon removes that obstruction. -/
namespace LQG.Kinematics.KS.LocalThetaDualFlux
open Lean.Grind
open LQG.Kinematics.KS.LocalThetaVolume

/-- Exact obstruction from the leading transported Gauss system for
the original extra-loop curvature vector (0,1/2,-1). -/
theorem old_transverse_defect {R : Type} [CommRing R]
    (y0 y1 y2 y3 z3 x3 : R)
    (hclose : y0+y1+y2+y3=0)
    (hfirst : 2*y1=2*y3+z3)
    (hthird : x3= -8*y2) :
    x3+y3+z3=y0+3*y1-7*y2 := by grind only

/-- All polygon vertices scaled by 1450. The replacement extra
holonomy curvature axis is (-6,-16,17)/25. -/
def r : V Int := ⟨-1450,-1450,-1450⟩
def u : V Int := ⟨-436,-1858,-1582⟩
def s : V Int := ⟨0,1450,725⟩
def t : V Int := ⟨0,1450,0⟩
theorem new_polygon_area :
    add (cross r u) (add (cross u s) (cross s t)) =
      (⟨-504600,-1345600,1429700⟩:V Int) := by decide +kernel

def p0 : V Int := ⟨0,1,0⟩
def p1 : V Int := ⟨1,2,0⟩
def p2 : V Int := ⟨6,-1,1⟩
def p3 : V Int := ⟨-7,-2,-1⟩

theorem gauss_pair :
    add (add p0 p1) (add p2 p3)=(⟨0,0,0⟩:V Int) ∧
    add (cross ⟨0,0,25⟩ p1)
      (add (cross ⟨-100,0,0⟩ p2) (cross ⟨-6,-16,17⟩ p3))=
        (⟨0,0,0⟩:V Int) := by decide +kernel

/-- All eight oriented puncture transversality inequalities hold on
the actual outgoing tangent patterns at the two distinct vertices. -/
theorem transverse_both_vertices :
    dot p0 ⟨0,1,0⟩>0 ∧ dot p1 ⟨1,0,0⟩>0 ∧
    dot p2 ⟨0,0,1⟩>0 ∧ dot p3 ⟨-1,-1,-1⟩>0 ∧
    dot (neg p0) ⟨0,-1,0⟩>0 ∧ dot (neg p1) ⟨1,-1,0⟩>0 ∧
    dot (neg p2) ⟨0,1,0⟩>0 ∧ dot (neg p3) ⟨0,0,1⟩>0 := by
  decide +kernel

theorem genuine_dual_volumes :
    q ⟨0,1,0⟩ ⟨1,0,0⟩ ⟨0,0,1⟩ ⟨-1,-1,-1⟩
      p0 p1 p2 p3=4 ∧
    q ⟨0,-1,0⟩ ⟨1,-1,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩
      (neg p0) (neg p1) (neg p2) (neg p3)= -2 := by
  decide +kernel

end LQG.Kinematics.KS.LocalThetaDualFlux
