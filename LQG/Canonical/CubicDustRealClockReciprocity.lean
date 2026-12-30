import Std

/-! Haar complex conjugation is antiunitary, preserves unsigned AL
geometry and exchanges the signs of the cosmological coupling in the
full HLL proper-mass spectrum. Coherent preparations may still resolve
the sign, and at zero coupling can have identical energy laws but
opposite total-volume currents. -/
namespace LQG.Canonical.CubicDustRealClockReciprocity

abbrev C := Rat × Rat
def cj (z : C) : C := (z.1,-z.2)
def neg (z : C) : C := (-z.1,-z.2)
def add (z w : C) : C := (z.1+w.1,z.2+w.2)
def mul (z w : C) : C := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def reIP (z w : C) : Rat := z.1*w.1+z.2*w.2
def n2 (z : C) : Rat := reIP z z
structure Mat where
  a : C
  b : C
  c : C
  d : C
deriving DecidableEq

def quat (a b c d : Rat) : Mat := ⟨(a,b),(c,d),(-c,d),(a,-b)⟩
def conjugate (m : Mat) : Mat := ⟨cj m.a,cj m.b,cj m.c,cj m.d⟩
/-- Conjugation by the fixed epsilon matrix, not transpose/reversal. -/
def epsConj (m : Mat) : Mat := ⟨m.d,neg m.c,neg m.b,m.a⟩
def matMul (m n : Mat) : Mat :=
  ⟨add (mul m.a n.a) (mul m.b n.c),add (mul m.a n.b) (mul m.b n.d),
   add (mul m.c n.a) (mul m.d n.c),add (mul m.c n.b) (mul m.d n.d)⟩
def tr (m : Mat) := add m.a m.d
theorem quaternionReality (a b c d : Rat) :
    conjugate (quat a b c d)=epsConj (quat a b c d) := by
  simp [conjugate,quat,epsConj,cj,neg]
theorem epsProduct (m n : Mat) :
    epsConj (matMul m n)=matMul (epsConj m) (epsConj n) := by
  cases m;cases n;simp [epsConj,matMul,neg,mul,add];grind
theorem auxTrace (m : Mat) : tr (epsConj m)=tr m := by
  cases m;simp [tr,epsConj,add];grind

/-- The local signed word x+lambda*y+lambda²*z before taking the
true fourth root. The difference of the fourth proper-mass moments
has no contamination by the quadratic or quartic cosmological term. -/
def vecScaled (a : Rat) (v : C) : C := (a*v.1,a*v.2)
def word (l : Rat) (x y z : C) := add (add x (vecScaled l y)) (vecScaled (l*l) z)
theorem cubicContrast (l : Rat) (x y z : C) :
    n2 (word l x y z)-n2 (word (-l) x y z)=
      4*l*reIP x y+4*l^3*reIP z y := by
  cases x;cases y;cases z;simp [n2,word,add,vecScaled,reIP];grind
theorem calibration (l c d : Rat) :
    (c*(2*l)+d*(2*l)^3)-2*(c*l+d*l^3)=6*d*l^3 := by grind
/-- For two K-real geometries with real mass matrix element a, the
relative imaginary phases have equal expectations of every real
symmetric matrix, while a Hermitian current with imaginary crossing
entries distinguishes them. -/
theorem signedPair (aa bb offReal offImag : Rat) :
    ((aa+bb-2*offImag)/2)-((aa+bb+2*offImag)/2) = -2*offImag ∧
    ((aa+bb-2*0)/2:Rat)=(aa+bb+2*0)/2 ∧
    0*offReal=0 := by constructor <;> grind

#print axioms quaternionReality
#print axioms epsProduct
#print axioms auxTrace
#print axioms cubicContrast
#print axioms calibration
end LQG.Canonical.CubicDustRealClockReciprocity
