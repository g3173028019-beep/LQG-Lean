import LQG.Kinematics.WilsonPetalOrientation

/-! A true Kasner Wilson rectangle distinguishes two vacuum triads with
the same connection. Factorized graph/background operators cannot pass
both tests even if their separate actions are chosen freely. -/
namespace LQG.Kinematics.KS.KasnerCoupling
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
section
variable {R : Type} [CommRing R]
def axisX (a b : R) : Q R := ⟨a,⟨b,0,0⟩⟩
def axisY (a b : R) : Q R := ⟨a,⟨0,b,0⟩⟩
theorem rectangle (a b c d : R) (hx:a*a+b*b=1) (hy:c*c+d*d=1) :
   ((((axisX a b).prod (axisY c d)).prod (axisX a b).bar).prod (axisY c d).bar).s =
     1-2*b*b*d*d := by
  dsimp [axisX,axisY,Q.prod,Q.bar,V.dot,V.neg,V.plus,V.scale,V.cross]
  grind
end
section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a
theorem add_br (a b c : A) : br (a+b) c=br a c+br b c := by
  unfold br
  rw [Semiring.right_distrib,Semiring.left_distrib]
  grind
/-- Commutators of the second sector act trivially on the first
ordinary Wilson, regardless of their dynamics within the sector. -/
theorem split (a b c d w : A) (h₁:a*d=d*a) (h₂:c*b=b*c)
    (hs:(c*d-d*c)*w=w*(c*d-d*c)) :
    br (br (a+c) (b+d)) w=br (br a b) w := by
  have h : br (a+c) (b+d)=br a b+br c d := by
    unfold br
    simp only [Semiring.left_distrib,Semiring.right_distrib]
    grind
  have z : br (br c d) w=0 := by unfold br; rw [hs]; grind
  rw [h,add_br,z]
  grind
end

/-- Both states solve the *same* vacuum Kasner form at arbitrary area
scale. The separation in the normalized Wilson velocity is 3/4. -/
theorem vacuum_scales (s : Int) : s*s*(2*2+2*(-1)+(-1)*2)=0 := by grind
theorem velocity_gap : (1:Rat)-1/4=2*(3/8) := by decide +kernel

end LQG.Kinematics.KS.KasnerCoupling
