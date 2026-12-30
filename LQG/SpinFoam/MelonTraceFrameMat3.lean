import LQG.SpinFoam.MelonTraceCoordinateInversion

/-! Three-dimensional traceless Pauli coefficient frame algebra for
the actual normalized relative SL₂ node triple. This provides the
missing orthogonal-frame coordinates in addition to the six trace
invariants. The 3×3 identities are generic and kernel-checked; they
will be used to obtain an explicit smooth local coordinate inverse
when the three Gram pivots are nonzero. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind

structure TraceMat3 (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K
  i : K

variable {K : Type} [Field K]

theorem mat3_ext {A B : TraceMat3 K}
    (a:A.a=B.a) (b:A.b=B.b) (c:A.c=B.c)
    (d:A.d=B.d) (e:A.e=B.e) (f:A.f=B.f)
    (g:A.g=B.g) (h:A.h=B.h) (i:A.i=B.i) : A=B := by
  cases A;cases B
  dsimp only at *
  simp only [a,b,c,d,e,f,g,h,i]

def mat3One : TraceMat3 K := ⟨1,0,0,0,1,0,0,0,1⟩
def mat3Zero : TraceMat3 K := ⟨0,0,0,0,0,0,0,0,0⟩
def mat3Scale (k : K) (A : TraceMat3 K) : TraceMat3 K :=
  ⟨k*A.a,k*A.b,k*A.c,k*A.d,k*A.e,k*A.f,k*A.g,k*A.h,k*A.i⟩
def mat3Add (A B : TraceMat3 K) : TraceMat3 K :=
  ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d,A.e+B.e,A.f+B.f,A.g+B.g,A.h+B.h,A.i+B.i⟩
def mat3Neg (A : TraceMat3 K) : TraceMat3 K :=
  ⟨-A.a,-A.b,-A.c,-A.d,-A.e,-A.f,-A.g,-A.h,-A.i⟩
def mat3Sub (A B : TraceMat3 K) : TraceMat3 K := mat3Add A (mat3Neg B)

def mat3Mul (A B : TraceMat3 K) : TraceMat3 K :=
  ⟨A.a*B.a+A.b*B.d+A.c*B.g,
    A.a*B.b+A.b*B.e+A.c*B.h,
    A.a*B.c+A.b*B.f+A.c*B.i,
    A.d*B.a+A.e*B.d+A.f*B.g,
    A.d*B.b+A.e*B.e+A.f*B.h,
    A.d*B.c+A.e*B.f+A.f*B.i,
    A.g*B.a+A.h*B.d+A.i*B.g,
    A.g*B.b+A.h*B.e+A.i*B.h,
    A.g*B.c+A.h*B.f+A.i*B.i⟩

def mat3Transpose (A : TraceMat3 K) : TraceMat3 K :=
  ⟨A.a,A.d,A.g,A.b,A.e,A.h,A.c,A.f,A.i⟩

def mat3Gram (A : TraceMat3 K) : TraceMat3 K :=
  mat3Mul (mat3Transpose A) A

def mat3Det (A : TraceMat3 K) : K :=
  A.a*(A.e*A.i-A.f*A.h)-A.b*(A.d*A.i-A.f*A.g)+A.c*(A.d*A.h-A.e*A.g)

def mat3Adj (A : TraceMat3 K) : TraceMat3 K :=
  ⟨A.e*A.i-A.f*A.h,A.c*A.h-A.b*A.i,A.b*A.f-A.c*A.e,
    A.f*A.g-A.d*A.i,A.a*A.i-A.c*A.g,A.c*A.d-A.a*A.f,
    A.d*A.h-A.e*A.g,A.b*A.g-A.a*A.h,A.a*A.e-A.b*A.d⟩

def mat3Inv (A : TraceMat3 K) : TraceMat3 K := mat3Scale (mat3Det A)⁻¹ (mat3Adj A)

theorem mat3_mul_assoc (A B C : TraceMat3 K) :
    mat3Mul (mat3Mul A B) C=mat3Mul A (mat3Mul B C) := by
  apply mat3_ext <;> simp only [mat3Mul] <;> grind

theorem mat3_one_left (A : TraceMat3 K) : mat3Mul mat3One A=A := by
  apply mat3_ext <;> simp only [mat3One,mat3Mul] <;> grind

theorem mat3_one_right (A : TraceMat3 K) : mat3Mul A mat3One=A := by
  apply mat3_ext <;> simp only [mat3One,mat3Mul] <;> grind

theorem mat3_add_comm (A B : TraceMat3 K) : mat3Add A B=mat3Add B A := by
  apply mat3_ext <;> simp only [mat3Add] <;> grind

theorem mat3_add_assoc (A B C : TraceMat3 K) :
    mat3Add (mat3Add A B) C=mat3Add A (mat3Add B C) := by
  apply mat3_ext <;> simp only [mat3Add] <;> grind

theorem mat3_add_zero (A : TraceMat3 K) : mat3Add A mat3Zero=A := by
  apply mat3_ext <;> simp only [mat3Add,mat3Zero] <;> grind

theorem mat3_add_neg (A : TraceMat3 K) : mat3Add A (mat3Neg A)=mat3Zero := by
  apply mat3_ext <;> simp only [mat3Add,mat3Neg,mat3Zero] <;> grind

theorem mat3_mul_add (A B C : TraceMat3 K) :
    mat3Mul A (mat3Add B C)=mat3Add (mat3Mul A B) (mat3Mul A C) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Add] <;> grind

theorem mat3_add_mul (A B C : TraceMat3 K) :
    mat3Mul (mat3Add A B) C=mat3Add (mat3Mul A C) (mat3Mul B C) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Add] <;> grind

theorem mat3_neg_mul (A B : TraceMat3 K) :
    mat3Mul (mat3Neg A) B=mat3Neg (mat3Mul A B) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Neg] <;> grind

theorem mat3_mul_neg (A B : TraceMat3 K) :
    mat3Mul A (mat3Neg B)=mat3Neg (mat3Mul A B) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Neg] <;> grind

theorem mat3_mul_sub (A B C : TraceMat3 K) :
    mat3Mul A (mat3Sub B C)=mat3Sub (mat3Mul A B) (mat3Mul A C) := by
  unfold mat3Sub
  rw [mat3_mul_add,mat3_mul_neg]

theorem mat3_sub_mul (A B C : TraceMat3 K) :
    mat3Mul (mat3Sub A B) C=mat3Sub (mat3Mul A C) (mat3Mul B C) := by
  unfold mat3Sub
  rw [mat3_add_mul,mat3_neg_mul]

theorem mat3_scale_mul (p : K) (A B : TraceMat3 K) :
    mat3Mul (mat3Scale p A) B=mat3Scale p (mat3Mul A B) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Scale] <;> grind

theorem mat3_mul_scale (p : K) (A B : TraceMat3 K) :
    mat3Mul A (mat3Scale p B)=mat3Scale p (mat3Mul A B) := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Scale] <;> grind

theorem mat3_transpose_involutive (A : TraceMat3 K) :
    mat3Transpose (mat3Transpose A)=A := by cases A;rfl

theorem mat3_transpose_product (A B : TraceMat3 K) :
    mat3Transpose (mat3Mul A B)=mat3Mul (mat3Transpose B) (mat3Transpose A) := by
  apply mat3_ext <;> simp only [mat3Transpose,mat3Mul] <;> grind

theorem mat3_transpose_add (A B : TraceMat3 K) :
    mat3Transpose (mat3Add A B)=mat3Add (mat3Transpose A) (mat3Transpose B) := by rfl

theorem mat3_transpose_neg (A : TraceMat3 K) :
    mat3Transpose (mat3Neg A)=mat3Neg (mat3Transpose A) := by rfl

theorem mat3_transpose_sub (A B : TraceMat3 K) :
    mat3Transpose (mat3Sub A B)=mat3Sub (mat3Transpose A) (mat3Transpose B) := by rfl

theorem mat3_transpose_one : mat3Transpose (mat3One:TraceMat3 K)=mat3One := rfl

theorem mat3_adj_left (A : TraceMat3 K) :
    mat3Mul (mat3Adj A) A=mat3Scale (mat3Det A) mat3One := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Adj,mat3Scale,mat3Det,mat3One] <;> grind

theorem mat3_adj_right (A : TraceMat3 K) :
    mat3Mul A (mat3Adj A)=mat3Scale (mat3Det A) mat3One := by
  apply mat3_ext <;> simp only [mat3Mul,mat3Adj,mat3Scale,mat3Det,mat3One] <;> grind

theorem mat3_inv_left (A : TraceMat3 K) (h : mat3Det A≠0) :
    mat3Mul (mat3Inv A) A=mat3One := by
  rw [mat3Inv,mat3_scale_mul,mat3_adj_left]
  apply mat3_ext <;> simp only [mat3Scale,mat3One] <;> grind

theorem mat3_inv_right (A : TraceMat3 K) (h : mat3Det A≠0) :
    mat3Mul A (mat3Inv A)=mat3One := by
  rw [mat3Inv,mat3_mul_scale,mat3_adj_right]
  apply mat3_ext <;> simp only [mat3Scale,mat3One] <;> grind

theorem mat3_inv_unique (A B C : TraceMat3 K) (hb : mat3Mul B A=mat3One)
    (hc : mat3Mul A C=mat3One) : B=C := by
  calc
    B=mat3Mul B mat3One := (mat3_one_right B).symm
    _=mat3Mul B (mat3Mul A C) := by rw [hc]
    _=mat3Mul (mat3Mul B A) C := (mat3_mul_assoc ..).symm
    _=C := by rw [hb,mat3_one_left]

theorem mat3_det_transpose (A : TraceMat3 K) : mat3Det (mat3Transpose A)=mat3Det A := by
  simp only [mat3Det,mat3Transpose];grind

theorem mat3_inverse_transpose (A : TraceMat3 K) (h:mat3Det A≠0) :
    mat3Inv (mat3Transpose A)=mat3Transpose (mat3Inv A) := by
  apply mat3_inv_unique (mat3Transpose A)
  · exact mat3_inv_left _ (by rwa [mat3_det_transpose])
  · rw [←mat3_transpose_product,mat3_inv_left A h,mat3_transpose_one]

def upperFrame (s x t y z u : K) : TraceMat3 K := ⟨s,x,y,0,t,z,0,0,u⟩

theorem upper_frame_det (s x t y z u : K) : mat3Det (upperFrame s x t y z u)=s*t*u := by
  simp only [mat3Det,upperFrame];grind

def orthogonal3 (O : TraceMat3 K) : Prop := mat3Gram O=mat3One

/-- Given the pivot frame T and actual vector frame X sharing the
same Gram, factor X=O T with orthogonal O and explicit inverse. -/
theorem orthogonal_factor (X T : TraceMat3 K) (hT:mat3Det T≠0) (gram : mat3Gram X=mat3Gram T) :
    let O:=mat3Mul X (mat3Inv T)
    orthogonal3 O ∧ X=mat3Mul O T := by
  dsimp only
  constructor
  · unfold orthogonal3 mat3Gram at *
    rw [mat3_transpose_product]
    rw [mat3_mul_assoc,←mat3_mul_assoc (mat3Transpose X) X (mat3Inv T),gram,
      mat3_mul_assoc (mat3Transpose T) T (mat3Inv T),mat3_inv_right T hT,mat3_one_right]
    rw [←mat3_transpose_product,mat3_inv_right T hT,mat3_transpose_one]
  · rw [mat3_mul_assoc,mat3_inv_left T hT,mat3_one_right]

theorem orthogonal_factor_gram (O T : TraceMat3 K) (hO:orthogonal3 O) :
    mat3Gram (mat3Mul O T)=mat3Gram T := by
  unfold orthogonal3 mat3Gram at *
  rw [mat3_transpose_product,mat3_mul_assoc,←mat3_mul_assoc (mat3Transpose O) O T,
    hO,mat3_one_left]

theorem orthogonal_factor_unique (X O T : TraceMat3 K) (hT:mat3Det T≠0)
    (H:X=mat3Mul O T) : mat3Mul X (mat3Inv T)=O := by
  rw [H,mat3_mul_assoc,mat3_inv_right T hT,mat3_one_right]

#print axioms mat3_mul_assoc
#print axioms mat3_adj_left
#print axioms mat3_inv_right
#print axioms orthogonal_factor
#print axioms orthogonal_factor_gram
#print axioms orthogonal_factor_unique
end LQG.SpinFoam.ClosedTransport
