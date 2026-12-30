import LQG.Continuum.PachnerThreeThreeCoarseGram
/-! Actual oriented coarse normal-wedge rotations. For a wedge whose
two normal lengths have squared values A and B and whose scalar product
is p, the unit complex opening is (p+i sqrt(AB-p²))/sqrt(AB).
The three denominators around a hinge multiply to ABC. We bound their
product *without floating point*; the deficit is the inverse rotation.
The real input is merely the existence and sign of the ordinary three
Euclidean square roots; the interval certificate works over every
linearly ordered commutative ring admitting those roots. -/
namespace LQG.Continuum.ReggeCube.ThreeThree.Coarse
open Std Lean.Grind
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
private theorem sqrt_band (x l u:R)(xp:0 ≤ x)(lp:0<l)(up:0<u)
 (low:l*l ≤ x*x)(high:x*x ≤ u*u):l ≤ x ∧ x ≤ u:=by
 constructor
 · by_cases a:l ≤ x
   · exact a
   · have e:=LinearOrder.lt_of_not_le a
     have Q:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt e) xp
     have V:=OrderedRing.mul_lt_mul_of_pos_left e lp
     grind
 · by_cases a:x ≤ u
   · exact a
   · have e:=LinearOrder.lt_of_not_le a
     have pos:0<x:=Std.lt_trans up e
     have Q:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt e) (Std.le_of_lt up)
     have V:=OrderedRing.mul_lt_mul_of_pos_left e pos
     grind
private theorem mul_band {x y a b c d:R}(X:a ≤ x ∧ x ≤ b)(Y:c ≤ y ∧ y ≤ d)
 (pa:0 ≤ a)(pc:0 ≤ c):a*c ≤ x*y ∧ x*y ≤ b*d:=by
 have xp:0 ≤ x:=by grind
 have yp:0 ≤ y:=by grind
 have bp:0 ≤ b:=by grind
 have l1:=OrderedRing.mul_le_mul_of_nonneg_right X.1 pc
 have l2:=OrderedRing.mul_le_mul_of_nonneg_left Y.1 xp
 have u1:=OrderedRing.mul_le_mul_of_nonneg_right X.2 yp
 have u2:=OrderedRing.mul_le_mul_of_nonneg_left Y.2 bp
 grind

def cm (z w:R×R):R×R:=(z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def norm2 (z:R×R):R:=z.1*z.1+z.2*z.2
theorem mul_norm (z w:R×R):norm2 (cm z w)=norm2 z*norm2 w:=by simp only [cm,norm2];grind
def wedgeProduct (a b c:R):R×R:=cm (cm (-35155,a) (-100870,b)) (-66386,c)
def denom (R:Type) [CommRing R]:R:=1897306250495040

theorem oriented_spin_norm (a b c:R)(sa:a*a=10430954060)(sb:b*b=10960671260)
 (sc:c*c=10191492860):norm2 (wedgeProduct a b c)=(denom R)*(denom R):=by
 unfold wedgeProduct
 rw [mul_norm,mul_norm]
 change ((-35155:R)*(-35155)+a*a)*((-100870:R)*(-100870)+b*b)*((-66386:R)*(-66386)+c*c)=_
 rw [sa,sb,sc];unfold denom;grind

/-- Strict multiplicative bounds on both entries of normalized deficit
holonomy, as inequalities of integers times ABC. Thus the conclusion
is independent of any use of trigonometric inverse branches. -/
theorem certified_deficit (a b c:R)(ap:0 ≤ a)(bp:0 ≤ b)(cp:0 ≤ c)
 (sa:a*a=10430954060)(sb:b*b=10960671260)(sc:c*c=10191492860):
 let z:=wedgeProduct a b c
 99403*denom R < 100000*z.1 ∧ 100000*z.1 < 99406*denom R ∧
 -10901*denom R < 100000*(-z.2) ∧ 100000*(-z.2) < -10897*denom R:=by
 have A:=sqrt_band a 102132 102133 ap (by grind) (by grind) (by grind) (by grind)
 have B:=sqrt_band b 104693 104694 bp (by grind) (by grind) (by grind) (by grind)
 have C:=sqrt_band c 100952 100953 cp (by grind) (by grind) (by grind) (by grind)
 have AB:=mul_band A B (by grind) (by grind)
 have BC:=mul_band B C (by grind) (by grind)
 have AC:=mul_band A C (by grind) (by grind)
 have ABC:=mul_band AB C (by grind) (by grind)
 dsimp only [wedgeProduct,cm,denom]
 grind
/-- Cosines of the fine and coarse genuine parallel transports cannot
agree, even if the comparison reverses the normal-plane convention. -/
theorem coarse_differs_from_fine (a b c:R)(ap:0 ≤ a)(bp:0 ≤ b)(cp:0 ≤ c)
 (sa:a*a=10430954060)(sb:b*b=10960671260)(sc:c*c=10191492860):
 (wedgeProduct a b c).1 ≠ denom R ∧
 101*(wedgeProduct a b c).1 ≠ 99*denom R:=by
 have H:=certified_deficit a b c ap bp cp sa sb sc
 change _ ∧ _ ∧ _ at H;dsimp only [denom] at H ⊢;grind
#print axioms oriented_spin_norm
#print axioms certified_deficit
#print axioms coarse_differs_from_fine
end LQG.Continuum.ReggeCube.ThreeThree.Coarse
