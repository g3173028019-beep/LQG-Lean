import Std

/-! Exact algebra of the actual K-quantized Bianchi-II effective
Hamiltonian near a coincident curvature wall and volume bounce.
The smooth full-ODE construction and bifurcation are in the paired note. -/
namespace LQG.Phenomenology.BianchiIICoincidentWallBounce
open Std Lean.Grind

def a (w : Rat) : Rat := -3-2*w
def b (w : Rat) : Rat := -3+2*w
def s2 (w : Rat) : Rat := -2*(a w*a w+2*b w*b w)
def w2 (w : Rat) : Rat := w*(-6-20*w)
def b13 (w : Rat) : Rat := -s2 w-4*b w*(b w-a w)-2*w2 w
def b23 (w : Rat) : Rat := -s2 w-2*a w*(a w-b w)+2*w2 w

theorem axial_second (w : Rat) : a w-2*b w=3-6*w := by
  unfold a b
  grind

theorem transverse_second (w : Rat) : -a w=3+2*w := by
  unfold a
  grind

theorem volume_second (w : Rat) : a w-2*b w+2*(-a w)=9-2*w := by
  unfold a b
  grind

theorem curvature_second (w : Rat) :
    w*(2*(a w-2*b w)-4*(-a w))=w2 w := by
  unfold a b w2
  grind

theorem first_phase_third (w : Rat) :
    b13 w=32*w*w+36*w+54 := by
  unfold b13 s2 w2 a b
  grind

theorem second_phase_third (w : Rat) :
    b23 w= -32*w*w-60*w+54 := by
  unfold b23 s2 w2 a b
  grind

def cubic (w : Rat) : Rat :=
    (b13 w-2*b23 w-(a w-b w)^3)/6+2*b w^3/3

theorem axial_rate_cubic (w : Rat) :
    cubic w=16*w^3-8*w*w+62*w-27 := by
  unfold cubic
  rw [first_phase_third,second_phase_third]
  unfold a b
  grind

theorem critical_jet :
    (a (1/2), b (1/2), b13 (1/2), b23 (1/2), cubic (1/2))=
      (-4,-2,80,16,4) := by decide +kernel

theorem central_volume_positive (w : Rat) (hw:w<3) :
    0<9-2*w := by grind

theorem curvature_wall_local_max_sign (w : Rat) (hw:0<w) :
    w2 w<0 := by
  have h : 0<6+20*w := by grind
  have hp:=OrderedRing.mul_pos hw h
  unfold w2
  grind

theorem mixed_axial_compression (w : Rat) (hw:(1:Rat)/2<w) :
    3-6*w<0 := by grind

theorem bifurcation_leading_root (d : Rat) :
    -6*d+4*((3:Rat)/2*d)=0 := by grind

theorem bifurcation_relative_depth (d : Rat) :
    (-3*d)*((3:Rat)/2*d)+((3:Rat)/2*d)^2= -(9:Rat)/4*d*d := by grind

end LQG.Phenomenology.BianchiIICoincidentWallBounce
#print axioms LQG.Phenomenology.BianchiIICoincidentWallBounce.first_phase_third
#print axioms LQG.Phenomenology.BianchiIICoincidentWallBounce.axial_rate_cubic
#print axioms LQG.Phenomenology.BianchiIICoincidentWallBounce.curvature_wall_local_max_sign
