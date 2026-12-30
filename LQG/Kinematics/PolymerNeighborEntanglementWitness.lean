import LQG.Kinematics.PolymerNeighborSpectrum
/-! Shape entanglement test from the scalar gradient fluctuations.
A product or separable gravitational state cannot reach the actual
bipyramid's extremal scalar responses, even allowing complex local phases. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter
variable {C:Type} [CommRing C]
structure Triple (C:Type) where
 x:C
 y:C
 z:C
def dot3 (a b:Triple C):C:=a.x*b.x+a.y*b.y+a.z*b.z
def cross3 (a b:Triple C):Triple C:=
 ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def tensor (u v x y:C):Q C:=⟨u*x,u*y,v*x,v*y⟩
def N (s:Scalars C)(u v:C):C:=inner1 s u v u v
def read (s:Scalars C)(e:Edge)(u v:C):C:=
 inner1 s u v (channels u v e).1 (channels u v e).2 + N s u v
def shape (s:Scalars C)(u v:C):Triple C:=⟨read s .ab u v,read s .ac u v,read s .bc u v⟩
def phase (s:Scalars C)(u v:C):C:=s.bar u*v+ -(s.bar v*u)
theorem bar2 (s:Scalars C):s.bar (2:C)=2 :=by
 have h:(2:C)=1+1:=by grind
 rw [h,s.add,s.one]
theorem bar4 (s:Scalars C):s.bar (4:C)=4 :=by
 have h:(4:C)=2+2:=by grind
 rw [h,s.add,bar2]
theorem real_shape (s:Scalars C)(u v:C)(e:Edge):s.bar (read s e u v)=read s e u v:=by
 cases e <;> dsimp [read,channels,N,inner1] <;> simp only [s.add,s.mul,s.neg,s.involutive,bar2,bar4] <;> grind
theorem local_radius (s:Scalars C)(u v:C):
 6*N s u v*N s u v-dot3 (shape s u v) (shape s u v)=72*normSq s (phase s u v):=by
 dsimp [N,inner1,shape,read,channels,dot3,normSq,phase]
 simp only [s.add,s.mul,s.neg,s.involutive];grind
theorem product_gram (s:Scalars C)(u v x y:C):
 pairInner s (tensor u v x y) (tensor u v x y)=N s u v*N s x y:=by
 dsimp [pairInner,tensor,N,inner1];simp only [s.mul];grind
theorem product_response (s:Scalars C)(u v x y:C):
 variance s (tensor u v x y)=132*N s u v*N s x y+4*dot3 (shape s u v) (shape s x y):=by
 rw [moment_response];unfold responseOp;rw [actual_matrix]
 dsimp [tensor,pairInner,inner1,plusQ,timesQ,N,dot3,shape,read,channels];simp only [s.mul];grind
theorem lagrange (a b:Triple C)(n m:C):
 36*n*n*m*m-dot3 a b*dot3 a b=
 (6*n*n-dot3 a a)*(6*m*m)+dot3 a a*(6*m*m-dot3 b b)+dot3 (cross3 a b) (cross3 a b):=by
 dsimp [dot3,cross3];grind
/-- Sum of nonnegative terms over the physical complex coefficients:
all entries of both shape vectors are actually real. -/
theorem separable_bound (s:Scalars C)(u v x y:C):
 let a:=shape s u v;let b:=shape s x y;let n:=N s u v;let m:=N s x y
 36*n*n*m*m-dot3 a b*dot3 a b=
 72*normSq s (phase s u v)*(6*m*m)+dot3 a a*(72*normSq s (phase s x y))+
 dot3 (cross3 a b) (cross3 a b):=by
 dsimp only;rw [lagrange,local_radius,local_radius]
/-- Both endpoints are attained without entanglement. Gram subtraction
uses the magnetic norm, not the naive coefficient squared sum. -/
theorem attained (s:Scalars C)(u x:C):
 let hi:=tensor u 0 x 0;let lo:=tensor u 0 (-x) (x+x)
 variance s hi=156*pairInner s hi hi ∧ variance s lo=108*pairInner s lo lo:=by
 dsimp only;rw [product_response,product_response,product_gram,product_gram]
 dsimp [N,shape,read,dot3,channels,inner1];simp only [s.zero,s.add,s.neg];grind
#print axioms real_shape
#print axioms local_radius
#print axioms product_response
#print axioms separable_bound
#print axioms attained
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
