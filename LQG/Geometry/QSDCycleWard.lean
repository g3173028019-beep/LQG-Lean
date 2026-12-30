namespace LQG.Geometry.QSDCycleWard
structure Edges where
  ab : Int
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  cd : Int
  deriving DecidableEq
def grad (a b c d : Int) : Edges := ⟨a-b,a-c,a-d,b-c,b-d,c-d⟩
def bdry (x : Edges) : Int × Int × Int × Int :=
 (x.ab+x.ac+x.ad,-x.ab+x.bc+x.bd,-x.ac-x.bc+x.cd,-x.ad-x.bd-x.cd)
def cut4 (x : Edges) : Edges :=
 let (a,b,c,d) := bdry x
 grad a b c d
def scale (m : Int) (x : Edges) : Edges :=
 ⟨m*x.ab,m*x.ac,m*x.ad,m*x.bc,m*x.bd,m*x.cd⟩
theorem ward (a b c d : Int) : let x := grad a b c d
 x.ab+x.bc-x.ac=0 ∧ x.ab+x.bd-x.ad=0 ∧ x.ac+x.cd-x.ad=0 := by
 dsimp [grad]; omega
theorem cut_projection (x : Edges) : cut4 (cut4 x)=scale 4 (cut4 x) := by
 cases x; simp [cut4,bdry,grad,scale,Edges.mk.injEq]; omega
theorem source_is_cut (a b c d : Int) : cut4 (grad a b c d)=scale 4 (grad a b c d) := by
 simp [cut4,bdry,grad,scale,Edges.mk.injEq]; omega
#print axioms ward
#print axioms cut_projection
end LQG.Geometry.QSDCycleWard
