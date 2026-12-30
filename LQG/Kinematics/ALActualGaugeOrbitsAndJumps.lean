import LQG.Kinematics.ALActualWilsonGaugeQuotient
/-! Arbitrary, possibly discontinuous vertex gauges act on the
actual compact carrier, all geometric subdivisions and all real
typed paths at once; pure gauges with invisible endpoint jumps. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {P R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
 {S:Space P} {A:Edge S R→Spin R}
def movedArc (g:P→Spin R)(a:Edge S R→Spin R)(e:Edge S R):Spin R:=g (e.path 0)*a e*(g (e.path 1))⁻¹
def movedSegments (g:P→Spin R)(a:Oriented P R):Oriented P R where
 read key p q:=g p*a.read key p q*(g q)⁻¹
 opposite key p q h:=by rw [a.opposite key p q h];simp only [inv_mul,inv_inv,assoc]
theorem movedTree (g:P→Spin R)(a:Oriented P R){f:R→P}{m:List P}{u v:R}(T:Tree f m u v):
 (movedSegments g a).transport T=g (f u)*a.transport T*(g (f v))⁻¹:=by
 induction T with
 | leaf e=>rw [Oriented.leaf,Oriented.leaf];rfl
 | join t u i j=>simp only [Oriented.join,i,j,assoc,inv_left]
theorem actualAction (a:Realizable A)(g:P→Spin R):Realizable (movedArc g A):=by
 intro es
 obtain ⟨D,W,h⟩:=a es
 exact ⟨D,movedSegments g W,fun e present=>by rw [movedTree,←h e present];rfl⟩
theorem pureSegment {g:P→Spin R}(s:Leg S R):
 evalLeg (movedArc g A) s=g (src s)*evalLeg A s*(g (dst s))⁻¹:=by
 obtain ⟨e,b⟩:=s;cases b <;> simp only [src,dst,evalLeg,movedArc,inv_mul,inv_inv,assoc] <;> rfl
theorem moveRun (g:P→Spin R){p q:P}{w:Word S R}(s:Runs p w q):
 eval (movedArc g A) w=g p*eval A w*(g q)⁻¹:=by
 induction s with
 | empty p=>simp only [eval,unitR,inverseR]
 | step s _ ih=>simp only [eval,pureSegment,ih,assoc,inv_left]
theorem samePhysicalOrbit (a:Realizable A)(g:P→Spin R):pathGauge a (actualAction a g) g:=by
 intro p q e
 obtain ⟨x⟩:=e
 exact moveRun g x.2
def unitSegments:Oriented P R where
 read _ _ _:=1
 opposite _ _ _ _:=inv_unit.symm
theorem unitTree {f:R→P}{m:List P}{u v:R}(T:Tree f m u v):
 (unitSegments:Oriented P R).transport T=1:=by
 induction T with
 | leaf e=>rw [Oriented.leaf];rfl
 | join t u i j=>rw [Oriented.join,i,j,unitL]
theorem actualFlat (a:Realizable A):Realizable (S:=S) (fun _=> (1:Spin R)):=by
 intro es;obtain ⟨D,_,_⟩:=a es
 exact ⟨D,unitSegments,fun e h=>(unitTree (D.trees e h)).symm⟩
theorem flatRun {p q:P}{w:Word S R}(s:Runs p w q):eval (fun _=> (1:Spin R)) w=1:=by
 induction s with
 | empty=>rfl
 | step u _ ih=>rw [eval,ih,unitR];obtain ⟨_,b⟩:=u;cases b <;> simp [evalLeg,inv_unit]
theorem flatHol (a:Realizable A){p q:P}(e:Paths S R p q):hol (actualFlat a) e=1:=by
 obtain ⟨x⟩:=e;exact flatRun x.2
/-- If two pure gauges have identical real endpoint transports,
their vertex values differ by one *constant* right multiplier. -/
theorem flat_ambiguity (a:Realizable A)(g h:P→Spin R)(o:P)(reachable:∀p,Nonempty (Paths S R o p))
 (same:pathGauge (actualFlat a) (actualAction (actualFlat a) g) h):
 ∃k:Spin R,∀p,g p=h p*k:=by
 refine ⟨(h o)⁻¹*g o,?_⟩
 intro p
 let e:=Classical.choice (reachable p)
 have d:=(same o p e).symm.trans ((samePhysicalOrbit (actualFlat a) g) o p e)
 rw [flatHol a e,unitR,unitR] at d
 have t:=congrArg (fun x:Spin R=>h p*(h o)⁻¹*x*g p) d
 simpa only [assoc,inv_right,inv_left,inverseL,unitR,unitL] using t
#print axioms actualAction
#print axioms samePhysicalOrbit
#print axioms flat_ambiguity
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
