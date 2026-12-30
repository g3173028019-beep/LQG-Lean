import LQG.Geometry.HaarTangentGeometry
/-! The post-Gauss Schur covariance actually evaluated on the two
adjacent dihedral observables of a regular coherent tetrahedron. This
is the algebraic coefficient calculation, distinct from the analytic
central-limit argument. The ordering-sensitive imaginary term exactly
saturates the uncertainty inequality at leading order. -/
namespace LQG.Geometry.RegularShapeCovariance
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
structure Four (α:Type) where
  a:α
  b:α
  c:α
  d:α

def normals (r:R):Four (V R):=⟨⟨r,r,r⟩,⟨r,-r,-r⟩,⟨-r,r,-r⟩,⟨-r,-r,r⟩⟩
def zero : V R:=⟨0,0,0⟩
def uniform (x:V R):Four (V R):=⟨x,x,x,x⟩
def sum4 (p q v w:V R):=plus (plus p q) (plus v w)
def b4 (N T:Four (V R)) :=sum4 (perp N.a T.a) (perp N.b T.b) (perp N.c T.c) (perp N.d T.d)
def tr4 (N T U:Four (V R)) :=
 transverse N.a T.a U.a+transverse N.b T.b U.b+
 transverse N.c T.c U.c+transverse N.d T.d U.d
def im4 (N T U:Four (V R)) :=
 skew N.a T.a U.a+skew N.b T.b U.b+skew N.c T.c U.c+skew N.d T.d U.d
/- T below denotes twice the pair-symbol gradient, i.e. the partner
normal rather than the partner flux n/2. Thus 16 Im C = im4 and
128 Re C = 8 tr4 − 3 b4·b4 once G=(2/3)I is established. -/
def P01 (N:Four (V R)):Four (V R):=⟨N.b,N.a,zero,zero⟩
def P02 (N:Four (V R)):Four (V R):=⟨N.c,zero,N.a,zero⟩
def re128 (N T U:Four (V R)):=8*tr4 N T U-3*dot (b4 N T) (b4 N U)

theorem frame (r:R) (h:3*r^2=1) :
  let N:=normals r
  norm N.a=1 ∧ norm N.b=1 ∧ norm N.c=1 ∧ norm N.d=1 ∧
  sum4 N.a N.b N.c N.d=zero ∧
  3*dot N.a N.b= -1 ∧ 3*dot N.a N.c= -1 ∧ 3*dot N.b N.c= -1 := by
 simp only [normals,norm,dot,sum4,plus,zero];grind

/-- 4G maps a vector to the sum of its four tangent projections, and
equals 8I/3. Therefore G^{-1} really is 3I/2. -/
theorem compression (r:R) (h:3*r^2=1) (x:V R) :
  times 3 (b4 (normals r) (uniform x))=times 8 x := by
 cases x with | mk x y z=>
   simp only [times,b4,normals,uniform,sum4,plus,perp,minus,dot,V.mk.injEq]
   have hx:=congrArg (fun q=>q*x) h
   have hy:=congrArg (fun q=>q*y) h
   have hz:=congrArg (fun q=>q*z) h
   grind

/-- The diagonal and cross Hessian contractions for the two actual
pair gradients, with no assumption that N is an orthogonal face basis. -/
theorem tr_pairs (r:R) (h:3*r^2=1):
 let N:=normals r;let T:=P01 N;let U:=P02 N
 9*tr4 N T T=16 ∧ 9*tr4 N U U=16 ∧ 9*tr4 N T U= -4 := by
 have h4:=congrArg (fun q=>q*q) h
 simp only [normals,tr4,P01,P02,zero,transverse,dot];grind

theorem projection_pairs (r:R) (h:3*r^2=1):
 let N:=normals r;let T:=P01 N;let U:=P02 N
 times 3 (b4 N T)=times 4 (plus N.a N.b) ∧ times 3 (b4 N U)=times 4 (plus N.a N.c) := by
 have e:=congrArg (fun x=>x*r) h
 simp only [normals,b4,P01,P02,zero,times,sum4,plus,perp,minus,dot,V.mk.injEq];grind

theorem dot_scale (x y:V R) (a b:R): dot (times a x) (times b y)=a*b*dot x y := by
 simp only [times,dot];grind

theorem b_pairs (r:R) (h:3*r^2=1):
 let N:=normals r;let T:=P01 N;let U:=P02 N
 27*norm (b4 N T)=64 ∧ 27*norm (b4 N U)=64 ∧ 9*dot (b4 N T) (b4 N U)=0 := by
 let N:=normals r;let T:=P01 N;let U:=P02 N
 obtain ⟨a,b⟩:=projection_pairs r h
 change times 3 (b4 N T)=times 4 (plus N.a N.b) at a
 change times 3 (b4 N U)=times 4 (plus N.a N.c) at b
 have congrDot {e f v w:V R} (h:e=f) (k:v=w) : dot e v=dot f w := by rw [h,k]
 have x:=congrDot a a;have y:=congrDot b b;have z:=congrDot a b
 simp only [dot_scale] at x y z
 have k:3*norm (plus N.a N.b)=4 ∧ 3*norm (plus N.a N.c)=4 ∧ dot (plus N.a N.b) (plus N.a N.c)=0 := by
  simp only [N,normals,plus,norm,dot];grind
 change 27*norm (b4 N T)=64 ∧ 27*norm (b4 N U)=64 ∧ 9*dot (b4 N T) (b4 N U)=0
 simp only [norm] at *;grind

theorem moments (r:R) (h:3*r^2=1):
 let N:=normals r;let T:=P01 N;let U:=P02 N
 9*re128 N T T=64 ∧ 9*re128 N U U=64 ∧ 9*re128 N T U= -32 ∧
 im4 N T U=4*r^3 ∧ im4 N U T= -(4*r^3) := by
 obtain ⟨p,q,s⟩:=tr_pairs r h;obtain ⟨i,j,k⟩:=b_pairs r h
 dsimp only at *;unfold re128 norm at *
 have im:im4 (normals r) (P01 (normals r)) (P02 (normals r))=4*r^3 ∧
    im4 (normals r) (P02 (normals r)) (P01 (normals r))= -(4*r^3) := by
  simp only [im4,P01,P02,normals,zero,skew,cross,dot];grind
 grind

/-- Scaled real covariance determinant equals scaled imaginary covariance
squared. Constants: 1/18, 1/18, −1/36, ±1/(12√3). The result is not
the assertion of exact uncertainty saturation at finite spin. -/
theorem minimum_noise (r:R) (h:3*r^2=1):
 let N:=normals r;let T:=P01 N;let U:=P02 N
 (9*re128 N T T)*(9*re128 N U U)-(9*re128 N T U)^2=(72*im4 N T U)^2 := by
 obtain ⟨a,b,c,d,_⟩:=moments r h
 dsimp only at *;rw [a,b,c,d]
 have h6:=congrArg (fun q=>q^3) h;grind

#print axioms compression
#print axioms moments
#print axioms minimum_noise
end LQG.Geometry.RegularShapeCovariance
