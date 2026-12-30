import LQG.Kinematics.PolymerFourSpinGauss
/-! Genuine source fluxes at four gravitational spin-half edges. Prove
the two crossing surface area-squared weights are noncommuting by using
the actual complex Pauli matrices, not assigned recoupling matrices. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four
open Lean.Grind Matter
variable {C:Type} [CommRing C]
def sx (f:Bool→C)(a:Bool):C:=f (!a)
def sy (s:Scalars C)(f:Bool→C)(a:Bool):C:= -s.i*signB a*f (!a)
def sz (f:Bool→C)(a:Bool):C:=signB a*f a
theorem single_square (s:Scalars C)(f:Bool→C)(a:Bool):
 sx (sx f) a+sy s (sy s f) a+sz (sz f) a=3*f a:=by
 have hi:=s.isq;cases a <;> dsimp [sx,sy,sz,signB] <;> grind
def dotPauli (s:Scalars C)(g:Bool→Bool→C)(a b:Bool):C:=
 sx (fun p=>sx (g p) b) a+sy s (fun p=>sy s (g p) b) a+sz (fun p=>sz (g p) b) a
theorem fierz (s:Scalars C)(g:Bool→Bool→C)(a b:Bool):
 dotPauli s g a b=2*g b a-g a b:=by
 have hi:=s.isq;cases a <;> cases b <;> dsimp [dotPauli,sx,sy,sz,signB] <;> grind
/-- Four times the actual pair Casimir from all six squared generators and
the three cross-products, without dividing in the coefficient ring. -/
def scaledArea (s:Scalars C)(g:Bool→Bool→C)(a b:Bool):C:=
 let f:=fun x=>g x b
 let h:=g a
 sx (sx f) a+sy s (sy s f) a+sz (sz f) a+
 (sx (sx h) b+sy s (sy s h) b+sz (sz h) b)+2*dotPauli s g a b
theorem area_swap (s:Scalars C)(g:Bool→Bool→C)(a b:Bool):
 scaledArea s g a b=4*(g a b+g b a):=by
 dsimp only [scaledArea];rw [single_square,single_square,fierz];grind
def w12 (f:Ket C)(a b c d:Bool):C:=f a b c d+f b a c d
def w13 (f:Ket C)(a b c d:Bool):C:=f a b c d+f c b a d
theorem area_12 (s:Scalars C)(f:Ket C)(a b c d:Bool):
 scaledArea s (fun x y=>f x y c d) a b=4*w12 f a b c d:=area_swap s _ _ _
theorem area_13 (s:Scalars C)(f:Ket C)(a b c d:Bool):
 scaledArea s (fun x y=>f x b y d) a c=4*w13 f a b c d:=area_swap s _ _ _
theorem mat12 (u v:C):w12 (ket u v)=ket (-v) (v+v):=by
 funext a b c d;cases a <;> cases b <;> cases c <;> cases d <;> dsimp [w12,ket,A,B,epsB] <;> grind
theorem mat13 (u v:C):w13 (ket u v)=ket (u+u) (-u):=by
 funext a b c d;cases a <;> cases b <;> cases c <;> cases d <;> dsimp [w13,ket,A,B,epsB] <;> grind
theorem noncommuting (one:(1:C)≠0):
 w12 (w13 (ket (1:C) 0))≠w13 (w12 (ket (1:C) 0)):=by
 intro h
 have z:=congrFun (congrFun (congrFun (congrFun h true) false) true) false
 apply one
 calc (1:C) = w12 (w13 (ket (1:C) 0)) true false true false:=by dsimp [w12,w13,ket,A,B,epsB];grind
      _ = w13 (w12 (ket (1:C) 0)) true false true false:=z
      _ = 0:=by dsimp [w12,w13,ket,A,B,epsB];grind
/-- Their zero-eigenspaces intersect only at the zero vector in the
entire Gauss sector, not just on the two channel vectors individually. -/
theorem no_common_zero (s:Scalars C)(f:Ket C)(h:Gauss f)
 (a:w12 f=ket 0 0)(b:w13 f=ket 0 0):f=ket 0 0:=by
 rw [recover s f h,mat12] at a
 rw [recover s f h,mat13] at b
 have ha:=(independent _ _ _ _ a).1;have hb:=(independent _ _ _ _ b).2
 rw [recover s f h];congr 1 <;> grind
#print axioms area_swap
#print axioms noncommuting
#print axioms no_common_zero
end LQG.Kinematics.Polymer.Bond.Dressed.Four
