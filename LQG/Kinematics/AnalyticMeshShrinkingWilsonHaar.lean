import LQG.Kinematics.AnalyticMeshShrinkingWilsonTriangles
import LQG.Kinematics.PolymerFundamentalWilsonReference
/-! A finite bank of closed shrinking triangles is one genuine Haar
projection away from its independent open sides. The algebra also proves
that the measured trace is invariant under unrelated vertex gauges. -/
namespace LQG.Kinematics.AnalyticMesh.ShrinkingLoops
open Lean.Grind HaarCircuit ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.PetalOrientation.WilsonReference.Fund (tr)
variable {R K:Type}[Field R]
def sideBank (K:Type) (xs:List K):List (K×Side):=xs.flatMap fun i=>[(i,.first),(i,.diagonal),(i,.last)]
def cycle (A:K×Side→Spin R)(i:K):Spin R:=(A (i,.first)*A (i,.diagonal))*A (i,.last)
def combine (xs:List K):Gate (sideBank K xs).length xs.length:=
 match xs with
 | []=>.id 0
 | _::xs=>.chain (.merge ((sideBank K xs).length+1)) (.chain (.merge (sideBank K xs).length) (.under (combine xs)))
theorem all_cycles (xs:List K)(A:K×Side→Spin R):run (combine xs) (pack A (sideBank K xs))=pack (cycle A) xs:=by
 induction xs with
 | nil=>rfl
 | cons p ps ih=>exact Prod.ext rfl ih
theorem names_distinct (xs:List K)(h:xs.Nodup):(sideBank K xs).Nodup:=by
 induction xs with
 | nil=>simp [sideBank]
 | cons x xs ih=>
   have fresh:=List.nodup_cons.mp h
   have no (s:Side):(x,s)∉sideBank K xs:=by
     rintro mem;obtain ⟨i,ind,col⟩:=List.mem_flatMap.mp mem
     have id:i=x:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at col;rcases col with e|e|e <;> exact congrArg Prod.fst e.symm
     exact fresh.1 (id ▸ ind)
   have t:=ih fresh.2
   change ((x,Side.first)::(x,Side.diagonal)::(x,Side.last)::sideBank K xs).Nodup
   exact List.nodup_cons.mpr ⟨by simp [no],List.nodup_cons.mpr ⟨by simp [no],List.nodup_cons.mpr ⟨no _,t⟩⟩⟩
def transformed (g A:K×Side→Spin R)(e:K×Side):Spin R:=(g e*A e)*(g (e.1,next e.2))⁻¹
theorem loop_gauge (g A:K×Side→Spin R)(k:K):
 cycle (transformed g A) k=(g (k,.first)*cycle A k)*(g (k,.first))⁻¹:=by
 dsimp [cycle,transformed,next];simp only [Laws.assoc,inv_left]
theorem wilson_gauge [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R](g A:K×Side→Spin R)(k:K):
 tr (cycle (transformed g A) k)=tr (cycle A k):=by
 rw [loop_gauge];exact LQG.Kinematics.PetalOrientation.Q.tr_conjugate _ _ (g (k,.first)).property
#print axioms all_cycles
#print axioms names_distinct
#print axioms wilson_gauge
end LQG.Kinematics.AnalyticMesh.ShrinkingLoops
