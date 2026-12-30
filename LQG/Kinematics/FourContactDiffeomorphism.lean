import LQG.Kinematics.WholeSpaceRationalSymmetry
import LQG.Kinematics.TrefoilFourContactNetwork
/-! A genuine all-space invertible analytic-rational transformation of the
trefoil plus (1,2) network cycles its four true common vertices. The two
oriented loop parameters rotate by +π/2 and −π/2 respectively. This
distinguishes a spatial restriction from an arbitrary permutation of
four abstract graph vertices. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws Rotation
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def next:Mark→Mark | .E=>.N | .N=>.W | .W=>.S | .S=>.E
theorem quarter (m:Mark):phase (.N:Mark)*phase m=phase (R:=R) (next m):=by
  apply Subtype.ext;change (axes .N).mul (axes m)=axes (next m)
  cases m <;> apply Z.ext <;> dsimp [axes,Z.mul,next] <;> grind
private theorem minus_chart:winding A (phase (R:=R) .N)=winding B (phase .S):=by
  apply Prod.ext <;> apply Subtype.ext
  · change (axes (R:=R) .N).mul ((axes .N).mul ((axes .N).mul Z.one))=(axes .S).mul Z.one
    apply Z.ext <;> dsimp [axes,Z.one,Z.mul] <;> grind
  · change (axes (R:=R) .N).mul ((axes .N).mul Z.one)=(axes .S).mul ((axes .S).mul Z.one)
    apply Z.ext <;> dsimp [axes,Z.one,Z.mul] <;> grind
theorem geometric_quarter {l r:R} (h:Radii l r):
    ∃F G:Space R→Space R,Actual F ∧ Actual G ∧ (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧
      (∀p,F (spacePoint A l r p)=spacePoint A l r (phase .N*p)) ∧
      (∀p,F (spacePoint B l r p)=spacePoint B l r (phase .S*p)) ∧
      ∀j,F (location l r j)=location l r (next j):=by
  obtain ⟨u,p⟩:=reach (winding A (phase (R:=R) .N)).1
  obtain ⟨v,q⟩:=reach (winding A (phase (R:=R) .N)).2
  have rot:(u.turn 1,v.turn 1)=winding A (phase .N):=Prod.ext p q
  have f:=action_on_slope h A u v (phase .N) rot
  have g:=action_on_slope h B u v (phase .S) (rot.trans minus_chart)
  refine ⟨move l u v,move l u.reverse v.reverse,both_regular l u v,both_regular l u.reverse v.reverse,
    inverse_move l u v,forward_move l u v,f,g,fun j=>?_⟩
  rw [←four_sites h j,←four_sites h (next j)]
  change move l u v (spacePoint A l r (phase j))=spacePoint A l r (phase (next j))
  rw [f,quarter]
#print axioms geometric_quarter
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
