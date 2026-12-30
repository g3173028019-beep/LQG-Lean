import LQG.Kinematics.KSRankTwoNormalPhase
import LQG.Kinematics.KSRankThreeActualAutomorphism
/-! Construct the unit-normal line from genuine rows of the electric
triad, independently of which minor is nonzero. The current-density
pairing also acquires the correct spatial determinant under every
chart change; no spatial auxiliary metric enters the phase. -/
namespace LQG.Kinematics.KS.TwoRank.Chart
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V Q)
open Cartan Cartan.Chart
variable {R:Type}[CommRing R]
theorem rowMinor (E:Frame R)(a b:Axis):
 (E a).dot (biv E b)=if a=b then jac E else 0:=by
 cases a <;> cases b <;> simp [biv,jac,next,V.vol,V.dot,V.cross] <;> grind
theorem minor_normal (E:Frame R)(rank:jac E=0)(a b:Axis):(E a).dot (biv E b)=0:=by
 rw [rowMinor,rank];simp
theorem minor_parallel (E:Frame R)(rank:jac E=0)(a b:Axis):
 (biv E a).cross (biv E b)=V.zero:=by
 have hx:=double_cof E .x;have hy:=double_cof E .y;have hz:=double_cof E .z
 simp only [rank] at hx hy hz
 have sc:(∀v:V R,V.scale 0 v=V.zero):=by intro v;apply V.ext <;> dsimp [V.scale,V.zero] <;> grind
 simp only [sc] at hx hy hz
 have swap:(∀v w:V R,v.cross w=V.zero→w.cross v=V.zero):=by
  intro v w a;have x:=congrArg V.x a;have y:=congrArg V.y a;have z:=congrArg V.z a
  apply V.ext <;> dsimp [V.cross,V.zero] at * <;> grind
 have self:(∀v:V R,v.cross v=V.zero):=by intro v;apply V.ext <;> dsimp [V.cross,V.zero] <;> grind
 cases a <;> cases b
 · apply self
 · exact hz
 · exact swap _ _ hy
 · exact swap _ _ hz
 · apply self
 · exact hx
 · exact hy
 · exact swap _ _ hx
 · apply self
/-- Nonzero minors therefore determine the SAME line, not merely
different pointwise projections inferred from the input. -/
theorem same_line (w v:V R)(parallel:w.cross v=V.zero)(l:R)(inv:l*(w.dot w)=1):
 v=V.scale (l*(w.dot v)) w:=by
 have x:=congrArg V.x parallel;have y:=congrArg V.y parallel;have z:=congrArg V.z parallel
 have a:=congrArg (fun t:R=>t*v.x) inv
 have b:=congrArg (fun t:R=>t*v.y) inv
 have c:=congrArg (fun t:R=>t*v.z) inv
 dsimp [V.cross,V.zero,V.dot] at x y z a b c
 apply V.ext <;> dsimp [V.scale,V.dot] <;> grind
theorem directional_conn (J:Frame R)(n:V R)(dn:Frame R)(a:Axis):
 conn n (directional dn (J a))=directional (fun b=>conn n (dn b)) (J a):=by
 apply V.ext <;> dsimp [directional,conn,V.plus,V.scale,V.cross] <;> grind
theorem contract (J E u:Frame R):
 pair3 (densityPush J E) (fun a=>directional u (J a))=jac J*pair3 E u:=by
 dsimp only [pair3,densityPush];simp only [one_row]
 dsimp [biv,next,jac,directional,V.plus,V.scale,V.vol,V.dot,V.cross];grind
theorem spatial (J E:Frame R)(n:V R)(dn:Frame R):
 dens (densityPush J E) n (fun a=>directional dn (J a))=jac J*dens E n dn:=by
 dsimp only [dens];simp only [directional_conn];apply contract
#print axioms minor_parallel
#print axioms same_line
#print axioms spatial
end LQG.Kinematics.KS.TwoRank.Chart
