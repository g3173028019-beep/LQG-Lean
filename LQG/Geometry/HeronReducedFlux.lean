import LQG.Geometry.PairedGapFactors
/-! At unequal spins the norm of a downward vector transition on a
single coupled pair is determined by the Casimir and its diagonal
projection. Clear denominators explicitly; k=0 is a separate boundary.
The product for the two pairs fixes the phase-insensitive tetrahedral
Heron bond, with x=4Q rather than Q. -/
namespace LQG.Geometry.HeronReducedFlux
open Lean.Grind Std
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.PairedGapFactors (phi gamma)
open LQG.Geometry.VolumeClassicalEnvelope (nn_sq sqmon)

def C (j:Rat):Rat:=j*(j+1)
def triangle (j l k:Rat):Rat:=((j+l+1)^2-k^2)*(k^2-(j-l)^2)
def down (j l k:Rat):Rat:=triangle j l k/(4*k)
def residual (j l k:Rat):Rat:=4*C k*C l-(C k+C l-C j)^2

/-- The rotationally reduced trace identity after multiplying by
4k(k+1): unique forward recurrence once the lower transition vanishes. -/
theorem adjacent_traces (j l k:Rat) :
 (k+1)*triangle j l k+k*triangle j l (k+1)=(2*k+1)*residual j l k := by
 unfold triangle residual C;grind

theorem lower_upper (j l:Rat) :
 triangle j l (j-l)=0 ∧ triangle j l (l-j)=0 ∧ triangle j l (j+l+1)=0 := by
 unfold triangle;constructor <;> first | grind | constructor <;> grind

theorem first_equal (j:Rat):down j j 1=C j := by
 have h:=divide (triangle j j 1) (4*1) (by grind)
 change 4*1*down j j 1=triangle j j 1 at h
 unfold triangle C at *;grind

theorem two_traces (j l k:Rat) (hk:0<k):
 4*C k*(down j l k+down j l (k+1))=(2*k+1)*residual j l k := by
 have a:=divide (triangle j l k) (4*k) (by grind)
 have b:=divide (triangle j l (k+1)) (4*(k+1)) (by grind)
 change (4*k)*down j l k=triangle j l k at a
 change (4*(k+1))*down j l (k+1)=triangle j l (k+1) at b
 calc _=(k+1)*((4*k)*down j l k)+k*((4*(k+1))*down j l (k+1)):=by unfold C;grind
      _=_:=by rw [a,b,adjacent_traces]

/-- Squaring the singlet contraction of the two rank-one transition
blocks and then the commutator factor 4k cancels their k denominators. -/
theorem doubled_bond (j l r s k:Rat) (hk:0<k) :
 16*k^2*down j l k*down r s k=triangle j l k*triangle r s k := by
 have a:=divide (triangle j l k) (4*k) (by grind)
 have b:=divide (triangle r s k) (4*k) (by grind)
 change (4*k)*down j l k=triangle j l k at a
 change (4*k)*down r s k=triangle r s k at b
 calc _=((4*k)*down j l k)*((4*k)*down r s k):=by grind
      _=_:=by rw [a,b]

/-- Start at the first positive cut (an equal-spin pair needs first_equal
at 1). Real Casimir trace data determine every subsequent transition. -/
theorem continue_from_lower (j l k₀:Rat) (hk:0<k₀) (D:Nat→Rat)
 (start:D 0=down j l k₀)
 (d:∀i:Nat,let k:=k₀+(i:Rat);4*C k*(D i+D (i+1))=(2*k+1)*residual j l k) :
 ∀i,D i=down j l (k₀+(i:Rat)) := by
 intro i;induction i with
 | zero=>simpa only [Semiring.natCast_zero,Semiring.add_zero] using start
 | succ i ih=>
   let k:=k₀+(i:Rat)
   have inn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=i)
   have kp:0<k:=by dsimp [k];grind
   have cp:=OrderedRing.mul_pos kp (show 0<k+1 by grind)
   have z:=d i;change 4*C k*(D i+D (i+1))=_ at z
   change D i=down j l k at ih
   have w:=two_traces j l k kp
   have q:4*C k≠0:=by unfold C;grind
   rw [Semiring.natCast_succ,show k₀+((i:Rat)+1)=k+1 by dsimp [k];grind]
   apply LQG.Geometry.LegendreSchwingerChart.cancel _ _ (4*C k) q
   grind

#print axioms two_traces
#print axioms doubled_bond
end LQG.Geometry.HeronReducedFlux
