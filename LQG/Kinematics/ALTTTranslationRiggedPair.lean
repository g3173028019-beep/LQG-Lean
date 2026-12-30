import LQG.Kinematics.ALTTWilsonPhysicalEnergy

/-! Total spatial momentum zero for a true spin-half winding Wilson loop.
The presentation below computes the full *transverse displacement* two-spin
symbol rather than replacing it by its coincident, isotropic trace. Both XY
cross terms enter the two-graviton weight. -/
namespace LQG.Kinematics.TTTranslationRigged
open Lean.Grind
open LQG.Kinematics.TTWilsonPhysicalEnergy
variable {R : Type} [CommRing R]

/-- Cxx=a, Cyy=b, Czz=c, Cxy=Cyx=h. Cxz=Cyz=0 for the transverse
momentum plane of a straight full winding. This is -4 times the two-slot
cross generator, before multiplication by length or the number counter. -/
def pauli (i a b c h : R) (p : V4 R) : V4 R :=
  add (add (scale a (x₁ (x₂ p))) (scale b (y₁ i (y₂ i p))))
      (add (scale c (z₁ (z₂ p)))
           (scale h (add (x₁ (y₂ i p)) (y₁ i (x₂ p)))))

theorem action (i a b c h : R) (im : i^2 = -1) (p : V4 R) :
    pauli i a b c h p =
    ⟨c*p.uu+(a-b-2*i*h)*p.dd, -c*p.ud+(a+b)*p.du,
     (a+b)*p.ud-c*p.du, (a-b+2*i*h)*p.uu+c*p.dd⟩ := by
  apply V4.ext <;> dsimp [pauli,add,scale,x₁,x₂,y₁,y₂,z₁,z₂] <;> grind

def ud : V4 R := ⟨0,1,0,0⟩
def du : V4 R := ⟨0,0,1,0⟩
def trace4 (M : V4 R → V4 R) : R :=
  (M hi).uu + (M ud).ud + (M du).du + (M lo).dd

theorem no_linear_trace (i a b c h : R) (im : i^2 = -1) :
    trace4 (pauli i a b c h) = 0 := by
  simp only [trace4,action i a b c h im]
  dsimp [hi,ud,du,lo]; grind

/-- There is no complex conjugation: these two Fourier symbols are paired
through q'=-q; the common Wightman phase thus adds the two energies. -/
theorem paired_trace (i a b c h A B C H : R) (im : i^2 = -1) :
    trace4 (fun v => pauli i a b c h (pauli i A B C H v)) =
    4*(a*A+b*B+c*C+2*h*H) := by
  simp only [trace4,action i a b c h im,action i A B C H im]
  dsimp [hi,ud,du,lo]; grind

def ttInner (x y u v : R) : R :=
  (1-x^2)*(1-u^2)+(1-y^2)*(1-v^2)+1+2*(x*y)*(u*v)

theorem transverse_color_weight (x y u v : R) (n : x^2+y^2=1)
    (m : u^2+v^2=1) :
    ttInner x y u v = 1+(x*u+y*v)^2 := by dsimp [ttInner]; grind

theorem return_weight (x y : R) (n : x^2+y^2=1) :
    ttInner x y (-x) (-y) = 2 := by
  have m : (-x)^2+(-y)^2=1 := by grind
  rw [transverse_color_weight x y (-x) (-y) n m]
  grind

#print axioms action
#print axioms no_linear_trace
#print axioms paired_trace
#print axioms transverse_color_weight
#print axioms return_weight
end LQG.Kinematics.TTTranslationRigged
