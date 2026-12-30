import Std
/-! Cubic phase, three Bessel factors: an exact Euler-operator elimination
for the regular-tetrahedron mirror overlap. Works in any commutative
differential ring, in particular coefficientwise formal power series.
Uses only the Bessel equations for the three factors. -/
namespace LQG.Geometry.TetraBesselClosure
open Lean.Grind
set_option linter.unusedSimpArgs false
attribute [local instance] Ring.intCast
variable {R:Type} [CommRing R]
structure Euler (R:Type) [CommRing R] where
 d:R→R
 add:∀a b,d (a+b)=d a+d b
 mul:∀a b,d (a*b)=d a*b+a*d b
 int:∀a:Int,d (a:R)=0
structure Oct (R:Type) where
 s0:R
 s1:R
 s2:R
 s3:R
 s4:R
 s5:R
 s6:R
 s7:R
structure Bessel (D:Euler R) (z w:R) (t:Oct R) where
 dz:D.d z=z
 dw:D.d w=0
 cyclo:w*w+w+1=0
 d0:D.d t.s0=t.s1+t.s2+t.s4
 d1:D.d t.s1=z*t.s0+t.s3+t.s5
 d2:D.d t.s2=t.s3+w*z*t.s0+t.s6
 d3:D.d t.s3=z*t.s2+w*z*t.s1+t.s7
 d4:D.d t.s4=t.s5+t.s6+w*w*z*t.s0
 d5:D.d t.s5=z*t.s4+t.s7+w*w*z*t.s1
 d6:D.d t.s6=t.s7+w*z*t.s4+w*w*z*t.s2
 d7:D.d t.s7=z*t.s6+w*z*t.s5+w*w*z*t.s3
variable (D:Euler R) (z w:R) (t:Oct R)
def r0 (_ _:R) (t:Oct R):R:=t.s0
def r1 (z w:R) (t:Oct R):R:=((1:Int):R)*t.s1+((1:Int):R)*t.s2+((1:Int):R)*t.s4
def r2 (z w:R) (t:Oct R):R:=((2:Int):R)*t.s3+((2:Int):R)*t.s5+((2:Int):R)*t.s6
def r3 (z w:R) (t:Oct R):R:=((-2:Int):R)*z*t.s1+((-2:Int):R)*w*z*t.s2+(((2:Int):R)+((2:Int):R)*w)*z*t.s4+((6:Int):R)*t.s7
def r4 (z w:R) (t:Oct R):R:=((-2:Int):R)*z*t.s1+((-2:Int):R)*w*z*t.s2+(((-8:Int):R)+((-8:Int):R)*w)*z*t.s3+(((2:Int):R)+((2:Int):R)*w)*z*t.s4+((8:Int):R)*w*z*t.s5+((8:Int):R)*z*t.s6
def r5 (z w:R) (t:Oct R):R:=((16:Int):R)*z*z*t.s1+(((-16:Int):R)+((-16:Int):R)*w)*z*z*t.s2+(((-2:Int):R)+((-2:Int):R)*w)*z*t.s3+((16:Int):R)*w*z*z*t.s4+((2:Int):R)*w*z*t.s5+((2:Int):R)*z*t.s6
def r6 (z w:R) (t:Oct R):R:=((48:Int):R)*z*z*z*t.s0+((20:Int):R)*z*z*t.s1+(((-20:Int):R)+((-20:Int):R)*w)*z*z*t.s2+((-16:Int):R)*w*z*z*t.s3+((20:Int):R)*w*z*z*t.s4+(((16:Int):R)+((16:Int):R)*w)*z*z*t.s5+((-16:Int):R)*z*z*t.s6
def r7 (z w:R) (t:Oct R):R:=((108:Int):R)*z*z*z*t.s0+((64:Int):R)*z*z*z*t.s1+((64:Int):R)*z*z*z*t.s2+((-20:Int):R)*w*z*z*t.s3+((64:Int):R)*z*z*z*t.s4+(((20:Int):R)+((20:Int):R)*w)*z*z*t.s5+((-20:Int):R)*z*z*t.s6
def r8 (z w:R) (t:Oct R):R:=((108:Int):R)*z*z*z*t.s0+((192:Int):R)*z*z*z*t.s1+((192:Int):R)*z*z*z*t.s2+((128:Int):R)*z*z*z*t.s3+((192:Int):R)*z*z*z*t.s4+((128:Int):R)*z*z*z*t.s5+((128:Int):R)*z*z*z*t.s6
 theorem step0 (b:Bessel D z w t):D.d (r0 z w t) + ((0:Int):R)*r0 z w t = r1 z w t := by
  simp only [r0,r1,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step1 (b:Bessel D z w t):D.d (r1 z w t) + ((0:Int):R)*r1 z w t = r2 z w t := by
  simp only [r1,r2,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step2 (b:Bessel D z w t):D.d (r2 z w t) + ((0:Int):R)*r2 z w t = r3 z w t := by
  simp only [r2,r3,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step3 (b:Bessel D z w t):D.d (r3 z w t) + ((0:Int):R)*r3 z w t = r4 z w t := by
  simp only [r3,r4,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step4 (b:Bessel D z w t):D.d (r4 z w t) + ((-1:Int):R)*r4 z w t = r5 z w t := by
  simp only [r4,r5,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step5 (b:Bessel D z w t):D.d (r5 z w t) + ((-1:Int):R)*r5 z w t = r6 z w t := by
  simp only [r5,r6,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step6 (b:Bessel D z w t):D.d (r6 z w t) + ((-2:Int):R)*r6 z w t = r7 z w t := by
  simp only [r6,r7,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
 theorem step7 (b:Bessel D z w t):D.d (r7 z w t) + ((-2:Int):R)*r7 z w t = r8 z w t := by
  simp only [r7,r8,D.add,D.mul,D.int,b.dz,b.dw,b.d0,b.d1,b.d2,b.d3,b.d4,b.d5,b.d6,b.d7]
  have fr:=b.cyclo;grind
/-- The eliminated eighth-order equation. D=z*d/dz. The octet consists of
products of three factors, each optionally replaced by its D derivative. -/
theorem eliminate (b:Bessel D z w t) :
 let D0:=fun x:R=>D.d x
 let D1:=fun x:R=>D.d x-x
 let D2:=fun x:R=>D.d x-2*x
 D2 (D2 (D1 (D1 (D0 (D0 (D0 (D0 t.s0))))))) =
 4*z*z*z*(4*D.d (4*D.d t.s0+3*t.s0)+9*(4*D.d t.s0+3*t.s0)) := by
 let a:=fun x:R=>D.d x
 let b1:=fun x:R=>D.d x-x
 let b2:=fun x:R=>D.d x-2*x
 have h0:a (r0 z w t)=r1 z w t:=by have e:=step0 D z w t b;dsimp [a];grind
 have h1:a (r1 z w t)=r2 z w t:=by have e:=step1 D z w t b;dsimp [a];grind
 have h2:a (r2 z w t)=r3 z w t:=by have e:=step2 D z w t b;dsimp [a];grind
 have h3:a (r3 z w t)=r4 z w t:=by have e:=step3 D z w t b;dsimp [a];grind
 have h4:b1 (r4 z w t)=r5 z w t:=by have e:=step4 D z w t b;dsimp [b1];grind
 have h5:b1 (r5 z w t)=r6 z w t:=by have e:=step5 D z w t b;dsimp [b1];grind
 have h6:b2 (r6 z w t)=r7 z w t:=by have e:=step6 D z w t b;dsimp [b2];grind
 have h7:b2 (r7 z w t)=r8 z w t:=by have e:=step7 D z w t b;dsimp [b2];grind
 change b2 (b2 (b1 (b1 (a (a (a (a (r0 z w t))))))))=_
 rw [h0,h1,h2,h3,h4,h5,h6,h7]
 have d3:D.d (3:R)=0:=by
  have ez:=D.int 3
  have e:((3:Int):R)=3:=by grind
  simpa only [e] using ez
 have d4:D.d (4:R)=0:=by
  have ez:=D.int 4
  have e:((4:Int):R)=4:=by grind
  simpa only [e] using ez
 simp only [r8,b.d0,D.add,D.mul,d3,d4,b.d1,b.d2,b.d4]
 have fr:=b.cyclo;grind
/-- No unrelated eight-component solutions are being substituted: build the
actual tensor-product octet from the three second-order Bessel factors. -/
def productJet (D:Euler R) (p q r:R):Oct R := ⟨p*q*r,(D.d p)*q*r,p*(D.d q)*r,(D.d p)*(D.d q)*r,p*q*(D.d r),(D.d p)*q*(D.d r),p*(D.d q)*(D.d r),(D.d p)*(D.d q)*(D.d r)⟩
theorem physical_factors (p q r:R) (dz:D.d z=z) (dw:D.d w=0) (wc:w*w+w+1=0)
 (ep:D.d (D.d p)=z*p) (eq:D.d (D.d q)=w*z*q) (er:D.d (D.d r)=w*w*z*r) :
 Bessel D z w (productJet D p q r) := by
 refine ⟨dz,dw,wc,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [productJet,D.mul,ep,eq,er] <;> grind
#print axioms physical_factors
#print axioms eliminate
end LQG.Geometry.TetraBesselClosure
