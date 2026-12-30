import LQG.Kinematics.WilsonTwoPetalMatrix
/-! The ordered internal volume of three loop holonomies is a Wilson
observable. Pair traces encode a Gram matrix; they cannot distinguish
the two possible orientations. These are actual quaternion products
over a commutative coefficient ring, not independent Gram inputs. -/
namespace LQG.Kinematics.PetalOrientation
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
structure V (R:Type u) where
  x:R
  y:R
  z:R
namespace V
def zero:V R:=⟨0,0,0⟩
def plus (p q:V R):V R:=⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def scale (a:R) (p:V R):V R:=⟨a*p.x,a*p.y,a*p.z⟩
def neg (p:V R):V R:=⟨-p.x,-p.y,-p.z⟩
def dot (p q:V R):R:=p.x*q.x+p.y*q.y+p.z*q.z
def cross (p q:V R):V R:=⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def vol (a b c:V R):R:=a.dot (b.cross c)
theorem dot_comm (a b:V R):a.dot b=b.dot a:=by dsimp [dot];grind
theorem dot_add (a b c:V R):(a.plus b).dot c=a.dot c+b.dot c:=by dsimp [dot,plus];grind
theorem dot_scale (r:R) (a b:V R):(scale r a).dot b=r*a.dot b:=by dsimp [dot,scale];grind
theorem triple (a b c:V R):(a.cross b).dot c=vol a b c:=by dsimp [dot,cross,vol];grind
theorem cross_gram (a b c d:V R):
    (a.cross b).dot (c.cross d)=a.dot c*b.dot d-a.dot d*b.dot c:=by dsimp [dot,cross];grind
def gramDet (s t u p q r:R):R:=s*t*u+2*p*q*r-s*r*r-t*q*q-u*p*p
theorem square_volume (a b c:V R):
    vol a b c*vol a b c=gramDet (a.dot a) (b.dot b) (c.dot c) (a.dot b) (a.dot c) (b.dot c):=by
  dsimp [vol,dot,cross,gramDet];grind
end V
structure Q (R:Type u) where
  s:R
  v:V R
namespace Q
def eye:Q R:=⟨1,V.zero⟩
def prod (p q:Q R):Q R:=⟨p.s*q.s-p.v.dot q.v,((V.scale p.s q.v).plus (V.scale q.s p.v)).plus (p.v.cross q.v)⟩
def bar (p:Q R):Q R:=⟨p.s,p.v.neg⟩
def norm (p:Q R):R:=p.s*p.s+p.v.dot p.v
def tr (p:Q R):R:=2*p.s
theorem ext {p q:Q R} (h:p.s=q.s) (i:p.v.x=q.v.x) (j:p.v.y=q.v.y) (k:p.v.z=q.v.z):p=q:=by
  rcases p with ⟨a,⟨b,c,d⟩⟩
  rcases q with ⟨e,⟨f,g,l⟩⟩
  dsimp at *;grind
theorem prod_assoc (p q r:Q R):(p.prod q).prod r=p.prod (q.prod r):=by
  apply ext <;> dsimp [prod,V.plus,V.scale,V.dot,V.cross] <;> grind
theorem norm_prod (p q:Q R):(p.prod q).norm=p.norm*q.norm:=by
  dsimp [prod,norm,V.plus,V.scale,V.dot,V.cross];grind
theorem mul_bar (p:Q R) (h:p.norm=1):p.prod p.bar=eye:=by
  dsimp [norm,V.dot] at h
  apply ext <;> dsimp [prod,bar,eye,V.plus,V.scale,V.dot,V.cross,V.zero,V.neg] <;> grind
theorem bar_mul (p:Q R) (h:p.norm=1):p.bar.prod p=eye:=by
  dsimp [norm,V.dot] at h
  apply ext <;> dsimp [prod,bar,eye,V.plus,V.scale,V.dot,V.cross,V.zero,V.neg] <;> grind
theorem eyeL (p:Q R): eye.prod p=p:=by apply ext <;> dsimp [eye,prod,V.zero,V.dot,V.cross,V.scale,V.plus] <;> grind
theorem tr_cyclic (p q:Q R):(p.prod q).tr=(q.prod p).tr:=by dsimp [prod,tr,V.dot];grind
theorem tr_conjugate (k p:Q R) (h:k.norm=1):((k.prod p).prod k.bar).tr=p.tr:=by
  rw [tr_cyclic,←prod_assoc,bar_mul _ h,eyeL]
theorem pair (p q:Q R):(p.prod q).tr=2*(p.s*q.s-p.v.dot q.v):=rfl
theorem three (p q r:Q R):((p.prod q).prod r).tr=
    2*(p.s*q.s*r.s-r.s*p.v.dot q.v-p.s*q.v.dot r.v-q.s*p.v.dot r.v-V.vol p.v q.v r.v):=by
  change 2*((p.s*q.s-p.v.dot q.v)*r.s-(((V.scale p.s q.v).plus (V.scale q.s p.v)).plus (p.v.cross q.v)).dot r.v)=_
  rw [V.dot_add,V.dot_add,V.dot_scale,V.dot_scale,V.triple];grind
end Q
#print axioms V.square_volume
#print axioms Q.tr_conjugate
#print axioms Q.three
end LQG.Kinematics.PetalOrientation
