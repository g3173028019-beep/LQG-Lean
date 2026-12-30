import LQG.Kinematics.PolymerNeighborHaarGluing
/-! Four-dimensional (two independent two-dimensional Gauss tensors)
shape space of two tetrahedra sharing a normalized fundamental edge.
Extract the Gram and true flux actions from magnetic amplitudes. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter
variable {C:Type} [CommRing C]
structure Q (C:Type) where
 aa:C
 ab:C
 ba:C
 bb:C
theorem Q.ext {p q:Q C}(aa:p.aa=q.aa)(ab:p.ab=q.ab)(ba:p.ba=q.ba)(bb:p.bb=q.bb):p=q:=by
 cases p;cases q;congr
def plusQ (p q:Q C):Q C:=⟨p.aa+q.aa,p.ab+q.ab,p.ba+q.ba,p.bb+q.bb⟩
def timesQ (z:C)(p:Q C):Q C:=⟨z*p.aa,z*p.ab,z*p.ba,z*p.bb⟩
def transQ (p:Q C):Q C:=⟨p.aa,p.ba,p.ab,p.bb⟩
def pairKet (p:Q C)(i j k l a b c d:Bool):C:=
 ket (ket p.aa p.ab a b c d) (ket p.ba p.bb a b c d) i j k l
def lAct (e:Edge)(q:Q C):Q C:=
 ⟨(channels q.aa q.ba e).1,(channels q.ab q.bb e).1,(channels q.aa q.ba e).2,(channels q.ab q.bb e).2⟩
def rAct (e:Edge)(q:Q C):Q C:=transQ (lAct e (transQ q))
theorem lTrue (e:Edge)(q:Q C)(i j k l a b c d:Bool):
 mixed e (fun x y z w=>pairKet q x y z w a b c d) i j k l=pairKet (lAct e q) i j k l a b c d:=by
 change mixed e (ket _ _) i j k l=_;rw [recouple]
 cases e <;> dsimp [channels,pairKet,lAct,ket] <;> grind
theorem transpose_pair (q:Q C)(i j k l a b c d:Bool):
 pairKet q i j k l a b c d=pairKet (transQ q) a b c d i j k l:=by dsimp [pairKet,ket,transQ];grind
theorem rTrue (e:Edge)(q:Q C)(i j k l a b c d:Bool):
 mixed e (pairKet q i j k l) a b c d=pairKet (rAct e q) i j k l a b c d:=by
 have p:pairKet q i j k l=fun x y z w=>pairKet (transQ q) x y z w i j k l:=by
   funext x y z w;exact transpose_pair q i j k l x y z w
 rw [p,lTrue,transpose_pair (lAct e (transQ q))];rfl
def trace4 (f:Ket C):C:=sumb fun a=>sumb fun b=>sumb fun c=>sumb fun d=>f a b c d
def inner1 (s:Scalars C)(u v x y:C):C:=4*s.bar u*x+2*s.bar u*y+2*s.bar v*x+4*s.bar v*y
def pairInner (s:Scalars C)(p q:Q C):C:=
 4*inner1 s p.aa p.ab q.aa q.ab+2*inner1 s p.aa p.ab q.ba q.bb+
 2*inner1 s p.ba p.bb q.aa q.ab+4*inner1 s p.ba p.bb q.ba q.bb
theorem collect_outer (s:Scalars C)(f g h j:Ket C):
 trace4 (fun a b c d=>inner1 s (f a b c d) (g a b c d) (h a b c d) (j a b c d))=
 4*magInner s f h+2*magInner s f j+2*magInner s g h+4*magInner s g j:=by
 dsimp [trace4,sumb,inner1,magInner];grind
/-- Measured magnetic Gram after multiplying the true link contraction
by its standard √2, proved independently in the Haar gluing leaf. -/
theorem measured_gram (s:Scalars C)(p q:Q C):
 trace4 (fun a b c d=>magInner s (fun i j k l=>pairKet p i j k l a b c d)
   (fun i j k l=>pairKet q i j k l a b c d))=pairInner s p q:=by
 dsimp only [pairKet];simp only [gram]
 change trace4 (fun a b c d=>inner1 s (ket p.aa p.ab a b c d) (ket p.ba p.bb a b c d)
   (ket q.aa q.ab a b c d) (ket q.ba q.bb a b c d))=_
 rw [collect_outer,gram,gram,gram,gram];rfl
/-- The common triangle contains ab, ac and bc. These three
operators are dictated by the shared primal edges, not postulated. -/
def corr (q:Q C):Q C:=plusQ (lAct .ab (rAct .ab q))
 (plusQ (lAct .ac (rAct .ac q)) (lAct .bc (rAct .bc q)))
theorem actual_matrix (q:Q C):corr q=
 ⟨11*q.aa+4*q.ab+4*q.ba+8*q.bb,-4*q.aa-5*q.ab+4*q.ba-4*q.bb,
 -4*q.aa+4*q.ab-5*q.ba-4*q.bb,8*q.aa+4*q.ab+4*q.ba+11*q.bb⟩:=by
 apply Q.ext <;> dsimp [corr,lAct,rAct,transQ,plusQ,channels] <;> grind
#print axioms lTrue
#print axioms rTrue
#print axioms measured_gram
#print axioms actual_matrix
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
