import LQG.Continuum.ShapeLocalEntropyCountermodel
import LQG.Continuum.ClockAdjacentScalePressure
/-! A sharpness test on a local model with completely enumerated
bond constraints, not on a hypothetical sequence of moments. Units
below are bits, so taking the real natural logarithm multiplies by
log 2. Every size has a bona fide positive trace in all four cuts. -/
namespace LQG.Continuum.ShapeLineModel
def areaBits (n:Nat):Nat:=surface n n n n
def observedBits (n z:Nat):Nat:=z^4*areaBits n-areaBits (z*n)
theorem local_volume (n z:Nat):areaBits (z*n)=z^3*areaBits n:=by
 unfold areaBits surface;grind
theorem measured_bits (n z:Nat):
 (count n n n n)^(z^4)=count (z*n) (z*n) (z*n) (z*n)*2^(observedBits n z):=by
 cases z with
 | zero=>simp [count,surface,areaBits,observedBits]
 | succ z=>
   have E:=exact_shape_suppression z n
   have A:((z+1)^4)*areaBits n=areaBits ((z+1)*n)+4*n^3*(z+1)^3*z:=by unfold areaBits surface;grind
   have h:observedBits n (z+1)=4*n^3*(z+1)^3*z:=by unfold observedBits;omega
   rw [h];exact E
/-- The missing absolute correction after using a z-fold reference
equals exactly G(C)/z in bit units (the denominator-cleared equation
is valid as an integer identity even at z=0). No o(1/z) general bound
can follow just from four positive transfers and the common density. -/
theorem exact_surface_error (n z:Nat):
 (z+1)*(observedBits n (z+1)+ (z+1)^3*areaBits n)=(z+1)^5*areaBits n ∧
 observedBits n (z+1)+(z+1)^3*areaBits n=(z+1)^4*areaBits n:=by
 have D:(z+1)^3*areaBits n≤(z+1)^4*areaBits n:=by
   apply Nat.mul_le_mul_right
   calc (z+1)^3≤(z+1)^3*(z+1):=Nat.le_mul_of_pos_right _ (by omega)
        _=_:=(Nat.pow_succ (z+1) 3).symm
 have eq:observedBits n (z+1)+(z+1)^3*areaBits n=(z+1)^4*areaBits n:=by
   rw [observedBits,local_volume];omega
 rw [eq];constructor <;> grind
theorem doubling_increment (n:Nat):observedBits n 2=8*areaBits n:=by
 have e:2^4*areaBits n=areaBits (2*n)+8*areaBits n:=by rw [local_volume];grind
 unfold observedBits;omega
/-- Distinct exact rates in genuine four-dimensional and slab limits:
the surviving term abc in a d-fixed slab cannot be dropped as an
overall finite normalization. -/
theorem fixed_slab_terms (a b c d q:Nat):
 surface (q*a) (q*b) (q*c) d=q^3*(a*b*c)+q^2*d*(a*b+a*c+b*c):=by
 unfold surface;grind
#print axioms measured_bits
#print axioms exact_surface_error
#print axioms fixed_slab_terms
end LQG.Continuum.ShapeLineModel
