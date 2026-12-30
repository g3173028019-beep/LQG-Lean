import LQG.Kinematics.MatterOpenWilsonSinglet
/-! Two actual fundamental matter slots referred to a common
physical point. One independent loop generically leaves a torus,
two leave the center. The numbers 1,2,4 count the full magnetic
fibres, not just test vectors: the middle fibre is exactly both
off-diagonal tensor coefficients in an eigenframe of the loop. -/
namespace LQG.Kinematics.Matter.ActualLoopFibers
open Lean.Grind
open LQG.Kinematics.TwoPetal (M)
variable {K:Type}[CommRing K](s:Scalars K)
def axial (g:U s):Prop:=g.val.b=0 ∧ g.val.c=0
def torusInvariant (C:M K):Prop:=∀g:U s,axial s g→act s g g C=C
def pair (r t:K):M K:=⟨0,r,t,0⟩
theorem torus_fixed (C:M K):torusInvariant s C ↔ C=pair C.b C.c:=by
 constructor
 · intro all
   have test:=all (phaseFrame s) ⟨rfl,rfl⟩
   have a:=congrArg M.a test;have d:=congrArg M.d test;have ii:=s.isq
   dsimp [act,phaseFrame,M.prod,trans] at a d
   have z:=s.twice C.a (by grind);have t:=s.twice C.d (by grind)
   apply M.ext <;> dsimp [pair] <;> grind
 · intro eq g diag
   have z:=diag.1;have t:=diag.2
   have det:=g.property.1;dsimp only [M.det] at det
   have a:=congrArg M.a eq;have d:=congrArg M.d eq
   apply M.ext <;> dsimp [act,M.prod,trans,pair] at * <;> grind
theorem axis_parameters (r t:K):torusInvariant s (pair r t):=(torus_fixed s _).2 rfl
theorem pair_faithful {r t p q:K}(e:pair r t=pair p q):r=p ∧ t=q:=
 ⟨congrArg M.b e,congrArg M.c e⟩
theorem tree_parameters (C:M K):(∀g:U s,act s g g C=C) ↔
 ∃r:K,C=pair r (-r):=by
 rw [diagonal_fixed]
 constructor
 · intro eq;refine ⟨C.b,eq.trans ?_⟩;apply M.ext <;> dsimp [eps,M.scale,pair] <;> grind
 · rintro ⟨r,rfl⟩;apply M.ext <;> dsimp [eps,M.scale,pair] <;> grind
theorem center_fixes_all (C:M K):act s (negative s) (negative s) C=C:=by
 apply M.ext <;> dsimp [act,negative,M.eye,M.scale,M.prod,trans] <;> grind
def intertwiner (J:M K):M K:=J.prod eps
theorem matrix_to_doublet (g:U s)(J:M K):
 act s g g (intertwiner J)=intertwiner ((g.val.prod J).prod g.val.adj):=by
 have e:=preserves_eps s g
 change (g.val.prod eps).prod (trans g.val)=eps at e
 have key:=congrArg (fun p:M K=>g.val.adj.prod p) e
 have id:=M.adj_left g.val g.property.1
 simp only [←M.assoc,id,M.eyeL] at key
 change (g.val.prod (J.prod eps)).prod (trans g.val)=((g.val.prod J).prod g.val.adj).prod eps
 simp only [M.assoc];rw [key]
#print axioms torus_fixed
#print axioms tree_parameters
#print axioms center_fixes_all
#print axioms matrix_to_doublet
end LQG.Kinematics.Matter.ActualLoopFibers
