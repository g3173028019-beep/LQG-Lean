import Std
/-! Finite consecutive original-volume samples recover the actual GR
or one nonzero wall carrier at a sharp moment endpoint. No equidistribution
of wall phases is necessary. At the extremizing extension both kinds
of carrier occur with the same n exponent; a single-site cancellation
does not imply a summable geometric-volume tail. -/
namespace LQG.Phenomenology.TRVolumeCarrierExtraction
open Std Lean.Grind
variable {C:Type} [Field C]

/-- b,c here are the true wall coefficients *including* their phases
at the first of three consecutive sites; z,w are the unit-circle
multipliers from the two distinct walls, hence z*w=1. -/
theorem gr_carrier (a b c z w:C)(unit:z*w=1):
    (a+b*z*z+c*w*w)-(z+w)*(a+b*z+c*w)+(a+b+c)=(2-z-w)*a :=by grind

theorem wall_carrier (b c z w:C):
    (b*z+c*w)-w*(b+c)=(z-w)*b:=by grind

theorem gr_nonzero (a z w:C)(unit:z*w=1)(distinct:z≠1)(carrier:a≠0):
    (2-z-w)*a≠0:=by
  intro bad
  have sq:(z-1)*(z-1)=0:=by grind
  grind

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The measured amplitudes x,y,z are nonnegative absolute values, and
an error ε is allowed in *each* of the underlying complex samples. The
three-site extraction has coefficients 1,−(ζ+conj ζ),1 of moduli
≤1,2,1, yielding a uniform lower bound for every complete block. -/
theorem robust_block (x y z L ε:R)(x0:0≤x)(y0:0≤y)(z0:0≤z)
    (cut:0≤L-4*ε)(readout:L≤x+2*y+z+4*ε):
    (L-4*ε)*(L-4*ε)≤6*(x*x+y*y+z*z):=by
  have q₁:=OrderedRing.sq_nonneg (a:=2*x-y)
  have q₂:=OrderedRing.sq_nonneg (a:=x-z)
  have q₃:=OrderedRing.sq_nonneg (a:=y-2*z)
  have p:0≤x+2*y+z:=by grind
  have l:L-4*ε≤x+2*y+z:=by grind
  have h:=OrderedRing.mul_le_mul_of_nonneg_right l cut
  have j:=OrderedRing.mul_le_mul_of_nonneg_left l p
  grind
end LQG.Phenomenology.TRVolumeCarrierExtraction
#print axioms LQG.Phenomenology.TRVolumeCarrierExtraction.gr_carrier
#print axioms LQG.Phenomenology.TRVolumeCarrierExtraction.robust_block
