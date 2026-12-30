import LQG.Kinematics.MatterHolonomySpinForms
/-! Exact link selection for one transported fundamental fermion meeting an
arbitrary pre-existing spin n/2: Sym^n ⊗ 2 splits into the symmetric raise
and determinant contraction. This is an identity for the actual holonomy
matrix U, not for an isolated Cartan flux or a Clebsch–Gordan table. -/
namespace LQG.Kinematics.Matter.Binary
open Lean.Grind TwoPetal
variable {K:Type} [CommRing K]
abbrev Pair (K:Type):=Poly K×Poly K
def rho (g:M K) (v:Pair K):Pair K:=
 (.add (scale g.a (sub g v.1)) (scale g.b (sub g v.2)),
  .add (scale g.c (sub g v.1)) (scale g.d (sub g v.2)))
def raised (v:Pair K):Poly K:=.add (.mul .x v.1) (.mul .y v.2)
def lowered (v:Pair K):Poly K:=.add (deriv true v.1) (scale (-1) (deriv false v.2))
def highIn (p:Poly K):Pair K:=(deriv false p,deriv true p)
def lowIn (p:Poly K):Pair K:=(.mul .y p,scale (-1) (.mul .x p))
def atPair (x y:K) (v:Pair K):K×K:=(eval x y v.1,eval x y v.2)

theorem raising_equiv (g:M K) (v:Pair K) (x y:K):
 eval x y (raised (rho g v))=eval x y (sub g (raised v)):=by
 simp only [pull];dsimp [raised,rho,scale,eval,xg,yg];rw [pull,pull];dsimp [xg,yg];grind
theorem lowering_equiv (g:M K) (v:Pair K) (x y:K):
 eval x y (lowered (rho g v))=g.det*eval x y (sub g (lowered v)):=by
 have a:=chain g v.1 x y;have b:=chain g v.2 x y
 rw [pull];dsimp [lowered,rho,scale,eval,deriv,D,M.det] at a b ⊢;grind
theorem high_equiv (g:M K) (p:Poly K) (x y:K):
 atPair x y (highIn (sub g p))=atPair x y (rho g (highIn p)):=by
 apply Prod.ext <;> dsimp [atPair,highIn,rho,scale,eval] <;> simp only [pull]
 · exact (chain g p x y).1
 · exact (chain g p x y).2
theorem low_equiv (g:M K) (hg:g.det=1) (p:Poly K) (x y:K):
 atPair x y (lowIn (sub g p))=atPair x y (rho g (lowIn p)):=by
 dsimp [M.det] at hg
 apply Prod.ext <;> dsimp [atPair,lowIn,rho,scale,eval] <;> simp only [pull] <;>
  dsimp [eval,xg,yg] <;> grind
theorem upper_hom {n:Nat} (v:Pair K) (a:Hom n v.1) (b:Hom n v.2):Hom (n+1) (raised v):=by
 unfold raised;rw [Nat.add_comm];exact Hom.add (Hom.mul Hom.x a) (Hom.mul Hom.y b)
theorem cross_high (p:Poly K) (x y:K):eval x y (lowered (highIn p))=0:=by
 have h:=mixed p x y;dsimp [D,lowered,highIn,scale,eval] at h ⊢;grind
theorem cross_low (p:Poly K) (x y:K):eval x y (raised (lowIn p))=0:=by
 dsimp [raised,lowIn,scale,eval];grind
theorem high_norm {n:Nat} {p:Poly K} (h:Hom (n+1) p) (x y:K):
 eval x y (raised (highIn p))=countK K (n+1)*eval x y p:=euler h x y
theorem low_norm {n:Nat} {p:Poly K} (h:Hom n p) (x y:K):
 eval x y (lowered (lowIn p))=(countK K n+2)*eval x y p:=by
 have u:=euler h x y;dsimp [lowered,lowIn,scale,deriv,D,eval] at u ⊢;grind

/-- The two channel injections *exhaust* the tensor space with the same
known multiplier n+1. Thus on characteristic-zero coefficients there is no
unseen intermediate spin. Each endpoint of a link must use the same channel,
since the whole holonomy preserves each of these images. -/
theorem reconstruct {n:Nat} (v:Pair K) (a:Hom n v.1) (b:Hom n v.2) (x y:K):
 let up:=atPair x y (highIn (raised v));let dn:=atPair x y (lowIn (lowered v))
 (up.1+dn.1,up.2+dn.2)=((countK K n+1)*eval x y v.1,(countK K n+1)*eval x y v.2):=by
 have u:=euler a x y;have w:=euler b x y
 apply Prod.ext <;> dsimp [atPair,highIn,lowIn,raised,lowered,scale,deriv,D,eval] at u w ⊢ <;> grind
#print axioms lowering_equiv
#print axioms reconstruct
end LQG.Kinematics.Matter.Binary
