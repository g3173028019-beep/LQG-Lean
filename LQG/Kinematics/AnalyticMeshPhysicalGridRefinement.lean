import LQG.Kinematics.AnalyticMeshOpenFaceGrid
import LQG.Kinematics.AnalyticMeshAcrossScales
/-! A coarse physical grid-edge refined to m little straight links.
All four coarse side holonomies (including the negative sides) combine
to exactly the rectangle word on the common fine lattice. This step
holds pointwise for all noncommuting SU(2) assignments, not just AL-a.e.
or after taking traces. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def pieces {n:Nat}(m:Nat):Grid.Edges n→SignedWord Edge
 | .inl (i,j)=>flag true (hor (i.val*m) (j.val*m) m)
 | .inr (i,j)=>flag true (ver (i.val*m) (j.val*m) m)
def cell {n:Nat}(m:Nat)(mp:0<m)(f:Grid.Faces n):Box:=⟨f.1.val*m,f.2.val*m,m,mp⟩
theorem reversed (es:List Edge):flipWord (flag true es)=flag false es.reverse:=by
 simp only [flipWord,flag,List.map_map,List.map_reverse,Function.comp_def,Bool.not_true]
theorem append_eval (a:Edge→Spin R)(u v:SignedWord Edge):evalWord a (u++v)=evalWord a u*evalWord a v:=fold_join .. 
theorem refined {n:Nat}(m:Nat)(positive:0<m)(f:Grid.Faces n)(a:Edge→Spin R):
 (Grid.face f).val (fun e=>evalWord a (pieces m e))=evalWord a (word (cell m positive f)):=by
 rcases f with ⟨i,j⟩
 change (((1*evalWord a (flag true (hor (i.val*m) (j.val*m) m)))*
  evalWord a (flag true (ver ((i.val+1)*m) (j.val*m) m)))*
  (evalWord a (flag true (hor (i.val*m) ((j.val+1)*m) m)))⁻¹)*
  (evalWord a (flag true (ver (i.val*m) (j.val*m) m)))⁻¹=_
 unfold word cell;dsimp only
 simp only [append_eval,unitL,Nat.add_mul,Nat.one_mul,←reversed,word_inverse]
#print axioms refined
end LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid
