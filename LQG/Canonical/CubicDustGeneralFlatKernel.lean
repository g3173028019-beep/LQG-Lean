import Std

/-! Exact full Gram-matrix calculation for the original homogeneous flat
lapse mode k=(κ,κ,0), after rotating only the matrix-index calculation
to align its sine vector. This is NOT a rotation of the material lattice.
The whole nonorthogonal SPD coframe is retained. -/
namespace LQG.Canonical.CubicDustGeneralFlatKernel

structure M3 where
  a11 : Rat
  a12 : Rat
  a13 : Rat
  a21 : Rat
  a22 : Rat
  a23 : Rat
  a31 : Rat
  a32 : Rat
  a33 : Rat

def id : M3 := ⟨1,0,0,0,1,0,0,0,1⟩
def diag (p q r : Rat) : M3 := ⟨p,0,0,0,q,0,0,0,r⟩
def gram (a b c d e f : Rat) : M3 := ⟨a,d,e,d,b,f,e,f,c⟩
def tr (A : M3) := A.a11+A.a22+A.a33
def tp (A : M3) : M3 :=
  ⟨A.a11,A.a21,A.a31,A.a12,A.a22,A.a32,A.a13,A.a23,A.a33⟩
def add (A B : M3) : M3 :=
  ⟨A.a11+B.a11,A.a12+B.a12,A.a13+B.a13,A.a21+B.a21,A.a22+B.a22,A.a23+B.a23,A.a31+B.a31,A.a32+B.a32,A.a33+B.a33⟩
def neg (A : M3) : M3 :=
  ⟨-A.a11,-A.a12,-A.a13,-A.a21,-A.a22,-A.a23,-A.a31,-A.a32,-A.a33⟩
def sc (k : Rat) (A : M3) : M3 :=
  ⟨k*A.a11,k*A.a12,k*A.a13,k*A.a21,k*A.a22,k*A.a23,k*A.a31,k*A.a32,k*A.a33⟩
def mul (A B : M3) : M3 :=
  ⟨A.a11*B.a11+A.a12*B.a21+A.a13*B.a31,
   A.a11*B.a12+A.a12*B.a22+A.a13*B.a32,
   A.a11*B.a13+A.a12*B.a23+A.a13*B.a33,
   A.a21*B.a11+A.a22*B.a21+A.a23*B.a31,
   A.a21*B.a12+A.a22*B.a22+A.a23*B.a32,
   A.a21*B.a13+A.a22*B.a23+A.a23*B.a33,
   A.a31*B.a11+A.a32*B.a21+A.a33*B.a31,
   A.a31*B.a12+A.a32*B.a22+A.a33*B.a32,
   A.a31*B.a13+A.a32*B.a23+A.a33*B.a33⟩

def e2 (A : M3) := A.a11*A.a22+A.a22*A.a33+A.a33*A.a11
    -(A.a12*A.a21+A.a23*A.a32+A.a31*A.a13)

def Dnum (G X : M3) := add (sc (tr (mul G X)/2) id) (neg (mul G (tp X)))

/-- The exact lattice multiplier, retaining both orders of the
adjacent-face K' Hessian. The actual physical M is N E/(8V²). -/
def actualN (a b c d e f p r : Rat) : M3 :=
  let G := gram a b c d e f
  let T := diag p p 1
  let J : M3 := ⟨0,0,0,0,0,-r,0,r,0⟩
  let S := add (mul J T) (mul T J)
  let H := Dnum G (mul T J)
  mul T (Dnum G (mul S H))

def triangular (b c d e f p : Rat) : M3 :=
  ⟨-p*(p+1)*(b*c-f^2), p*(2*c*d*p-e*f*p-e*f), p*(2*b*e-d*f*p-d*f),
    0,b*c*p*(p-1),-b*f*p*(p-1),
    0,c*f*(p-1),-b*c*(p-1)⟩

set_option maxHeartbeats 8000000 in
theorem exactEntries (a b c d e f p r : Rat) :
    actualN a b c d e f p r = sc (r^2*(p+1)/2) (triangular b c d e f p) := by
  unfold actualN Dnum gram diag add sc neg mul tp tr id triangular
  congr 1 <;> grind

theorem exactLowerMinor (b c d e f p : Rat) :
    e2 (triangular b c d e f p) =
    -b*c*p*(p-1)^2*(p+2)*(b*c-f^2) := by
  unfold e2 triangular; grind

theorem e2Scale (k : Rat) (A : M3) : e2 (sc k A)=k^2*e2 A := by
  unfold sc e2; grind

theorem exactQuartic (a b c d e f p r : Rat) :
    e2 (actualN a b c d e f p r) =
    (r^2*(p+1)/2)^2*(-b*c*p*(p-1)^2*(p+2)*(b*c-f^2)) := by
  rw [exactEntries, e2Scale, exactLowerMinor]

theorem strictlyNegative (a b c d e f p r : Rat) (hb : 0<b) (hc : 0<c)
    (hp : 0<p) (hp1 : p<1) (hr : 0<r) (hminor : 0<b*c-f^2) :
    e2 (actualN a b c d e f p r)<0 := by
  rw [exactQuartic]
  have hgap : 0<1-p := by grind
  have hpp : 0<(p-1)^2 := by
    have hx := Rat.mul_pos hgap hgap
    grind
  have h1 : 0<p+1 := by grind
  have h2 : 0<p+2 := by grind
  have h3 : 0<r^2*(p+1)/2 := by
    have hh := Rat.mul_pos (Rat.mul_pos hr hr) h1
    grind
  have hs : 0<(r^2*(p+1)/2)^2 := by
    have hh := Rat.mul_pos h3 h3
    grind
  have hprod := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hb hc) hp) hpp) h2) hminor
  have h := Rat.mul_pos hs hprod
  grind

#print axioms exactEntries
#print axioms exactLowerMinor
#print axioms strictlyNegative
end LQG.Canonical.CubicDustGeneralFlatKernel
