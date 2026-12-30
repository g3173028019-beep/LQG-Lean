import LQG.Kinematics.MatterOneChannelSinglet
/-! Full exceptional magnetic fiber, not a hand-picked zero vector.
With positive spatial spins (1/2,1/2,3/2), finite support on the
two fundamental legs plus the actual Gauss equations force every singlet
to be a scalar multiple of [13][23][43]. This also works on a noncoplanar
embedding; it has nothing to do with vanishing tangent determinants. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [Field K] [DecidableEq K]
structure TwoHalfSupport (f:V K):Prop where
 x:∀x y z b,x≠0→x≠1→f x y z b=0
 y:∀x y z b,y≠0→y≠1→f x y z b=0
def bwt (b:Bool):K:=if b then 1 else 0
def atCube (f:V K) (a c d:Bool):K:=f (bwt a) (bwt c) (3-bwt a-bwt c-bwt d) d
theorem weight_shell (f:V K) (g:Gauss 1 1 3 f) (two:(2:K)≠0)
 (x y z:K) (b:Bool) (nz:x+y+z+bwt b-3≠0):f x y z b=0:=by
 have t:=congrFun (congrFun (congrFun (congrFun g.h x) y) z) b
 have v:=Field.mul_inv_cancel nz
 have w:=Field.mul_inv_cancel two
 cases b <;> dsimp [H,H3,sm,bwt] at t v ⊢ <;> grind

theorem cube_coeff (f:V K) (g:Gauss 1 1 3 f) (h:TwoHalfSupport f)
 (one:(1:K)≠0) (two:(2:K)≠0) (three:(3:K)≠0) (a c d:Bool):
 atCube f a c d=f 0 0 3 false*(if (a.xor c).xor d then -1 else 1):=by
 have ne:(2:K)≠1:=by grind
 have hx (y z:K) (b:Bool):f 2 y z b=0:=h.x _ _ _ _ two ne
 have hy (x z:K) (b:Bool):f x 2 z b=0:=h.y _ _ _ _ two ne
 have ward (x y z:K) (b:Bool): E f x y z b=sm (-1) (E3 f) x y z b:=
   congrFun (congrFun (congrFun (congrFun g.e x) y) z) b
 have t1:=ward 1 1 0 false;have t2:=ward 1 0 0 true;have t3:=ward 0 1 0 true
 have t4:=ward 1 0 1 false;have t5:=ward 0 1 1 false;have t6:=ward 0 0 1 true
 have t7:=ward 0 0 2 false
 dsimp [E,E3,sm] at t1 t2 t3 t4 t5 t6 t7
 have n0:(0:K)+1=1:=by grind
 have n1:(1:K)+1=2:=by grind
 have n2:(2:K)+1=3:=by grind
 simp only [n0,n1,n2,hx,hy] at t1 t2 t3 t4 t5 t6 t7
 have cancel (r u v:K) (ne:r≠0) (eq:r*u=r*v):u=v:=by
   have w:=congrArg (fun k=>r⁻¹*k) eq;have inv:=Field.mul_inv_cancel ne;grind
 have d1:f 1 1 1 false= -f 1 1 0 true:=by grind
 have d2:f 1 0 1 true= -f 1 1 0 true:=by grind
 have d3:f 0 1 1 true= -f 1 1 0 true:=by grind
 have u1:f 1 0 2 false=f 1 1 0 true:=cancel 2 _ _ two (by grind)
 have u2:f 0 1 2 false=f 1 1 0 true:=cancel 2 _ _ two (by grind)
 have u3:f 0 0 2 true=f 1 1 0 true:=cancel 2 _ _ two (by grind)
 have v:f 1 1 0 true= -f 0 0 3 false:=cancel 3 _ _ three (by grind)
 cases a <;> cases c <;> cases d <;> dsimp [atCube,bwt] <;> grind

theorem rank_one (f:V K) (g:Gauss 1 1 3 f) (h:TwoHalfSupport f)
 (one:(1:K)≠0) (two:(2:K)≠0) (three:(3:K)≠0):
 f=sm (f 0 0 3 false) sat:=by
 funext x y z b
 by_cases xx:x=0∨x=1
 · by_cases yy:y=0∨y=1
   · obtain ⟨a,xa⟩:∃a:Bool,x=bwt a:=by rcases xx with hx|hx;exact ⟨false,hx⟩;exact ⟨true,hx⟩
     obtain ⟨c,yc⟩:∃c:Bool,y=bwt c:=by rcases yy with hy|hy;exact ⟨false,hy⟩;exact ⟨true,hy⟩
     subst x;subst y
     by_cases zz:bwt a+bwt c+z+bwt b-3=0
     · have eqz:z=3-bwt a-bwt c-bwt b:=by grind
       subst z
       have t:=cube_coeff f g h one two three a c b
       cases a <;> cases c <;> cases b <;> dsimp [sm,sat,weight,δ,bwt,atCube] at t ⊢ <;> grind
     · rw [weight_shell f g two _ _ _ b zz]
       dsimp only [sm,sat,δ];change 0=_*(_*_*_*if bwt a+bwt c+z+bwt b-3=0 then 1 else 0)
       simp [zz] <;> grind
   · have ny0:y≠0:=by grind
     have ny1:y≠1:=by grind
     rw [h.y x y z b ny0 ny1];dsimp [sm,sat,weight];simp [ny0,ny1] <;> grind
 · have nx0:x≠0:=by grind
   have nx1:x≠1:=by grind
   rw [h.x x y z b nx0 nx1];dsimp [sm,sat,weight];simp [nx0,nx1] <;> grind
#print axioms rank_one
end LQG.Kinematics.Matter.Trivalent
