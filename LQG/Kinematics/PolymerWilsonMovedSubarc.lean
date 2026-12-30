import LQG.Kinematics.PolymerWilsonCopyReadout
import LQG.Kinematics.PolymerBipyramidBoundaryCage
/-! Distinct placements of just one reference return have genuine
independent Haar coordinates in the common embedded graph. The
straight limb and the other eight occupied loops are unchanged. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem same_curve (e:Bond5)(δ η t u:R)(lo:0<t)(hi:t<1)(eq:arc e δ t=arc e η u):
 t=u ∧ δ=η:=by
 have r:=indep e _ _ _ _ eq
 have v:t=u:=by dsimp [α,β] at r;grind
 subst u
 have p:=OrderedRing.mul_pos lo (show 0<1-t by grind)
 have i:=Field.mul_inv_cancel (show t*(1-t)≠0 by grind)
 dsimp [α,β] at r;exact ⟨rfl,by grind⟩
theorem alternate (e:Bond5)(a b t u:R)(lo:0<t)(hi:t<1)(ne:a≠b):arc e a t≠arc e b u:=by
 intro eq;exact ne (same_curve e a b t u lo hi eq).2
theorem two_interior (e:Bond5)(δ η t u:R)(d0:0<δ)(d1:δ≤1)(e0:0<η)(e1:η≤1)
 (t0:0<t)(t1:t<1)(u0:0<u)(u1:u<1)(different:δ≠η):
 arc e δ t≠arc e η u ∧
 (∀k n,linearFacet k n (arc e δ t)<1 ∧ linearFacet k n (arc e η u)<1):=
 ⟨alternate e δ η t u t0 t1 different,fun k n=>⟨interior e k n δ t d0 d1 t0 t1,interior e k n η u e0 e1 u0 u1⟩⟩
#print axioms same_curve
#print axioms two_interior
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy
open Lean.Grind Tetra
open Fund (Haar Test)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def basis (j:Choice)(u:Spin R):Bool→Spin R→R
 | false=>fun _=>1 | true=>fun x=>mode j (u*x)
def power (j:Choice)(u:Spin R)(b c:Bool)(s:R)(x:Spin R):R:=s*basis j u b x*basis j u c x
theorem same_mode (M:Haar R)(j:Choice)(u:Spin R)(b c:Bool)(s:R):
 M.I (power j u b c s)=(if b=c then s else 0):=by
 let h:=fun x:Spin R=>mode j (u*x)
 have single:(M.I (fun x=>s*h x))=0:=by rw [M.scaleTest _ (.translated u (test_mode _)),mean];grind
 have double:(M.I (fun x=>s*(h x*h x)))=s:=by rw [M.scale _ (Poly.left u (test_square _)),normal];grind
 cases b <;> cases c
 · rw [show power j u false false s=(fun _=>s) by funext;dsimp [power,basis];grind,M.norm];rfl
 · rw [show power j u false true s=(fun x=>s*h x) by funext;dsimp [h,power,basis];grind,single];rfl
 · rw [show power j u true false s=(fun x=>s*h x) by funext;dsimp [h,power,basis];grind,single];rfl
 · rw [show power j u true true s=(fun x=>s*(h x*h x)) by funext;dsimp [h,power,basis];grind,double];rfl
def weighted (j:Choice)(u:Spin R)(b:Bool)(s:R)(x:Spin R):R:=s*basis j u b x
theorem one_mode (M:Haar R)(j:Choice)(u:Spin R)(b:Bool)(s:R):
 M.I (weighted j u b s)=(if b then 0 else s):=by
 cases b
 · have e:weighted j u false s=(fun _=>s):=by funext;dsimp [weighted,basis];grind
   rw [e,M.norm];rfl
 · unfold weighted;dsimp [basis];rw [M.scaleTest _ (.translated u (test_mode _)),mean];grind
theorem disjoint_mode (M:Haar R)(j:Choice)(u v:Spin R)(b c:Bool)(s:R):
 M.I (fun x=>M.I (weighted j v c (weighted j u b s x)))=(if b=false ∧ c=false then s else 0):=by
 simp only [one_mode];cases c
 · cases b <;> simp [one_mode]
 · simp [M.norm]
#print axioms same_mode
#print axioms disjoint_mode
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy
