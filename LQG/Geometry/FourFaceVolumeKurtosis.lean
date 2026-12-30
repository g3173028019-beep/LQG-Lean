import LQG.Geometry.FourthReturnPrimitive
/-! Fourth moment on the complete maximally mixed four-equal-spin
Gauss sector, with finite-spin normalization. Peaks of the spectrum
localize, but the complete orientation histogram does not concentrate
even in the large-spin limit. -/
namespace LQG.Geometry.FourFaceVolumeKurtosis
open Lean.Grind LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.FourFaceFourthReturns LQG.Geometry.FourthReturnPrimitive
open LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 3500000

def result4 (b:Rat) := (b-1)*(4*b-1)*(12*b^4-11*b^3+305*b^2-1761*b+2799)
theorem value_at_right (x:Rat) :
 15015*numerator ((x+1)^2) x=denom x*(x+1)*result4 ((x+1)^2) := by
 unfold numerator denom lo hi coeff0 coeff1 coeff2 coeff3 coeff4 result4;grind
theorem summed (n m:Nat) : sums m (fun k=>2*(link n (k+1))^2+4*link n (k+1)*link n k)=
 integral (((n:Rat)+1)^2) m := by
 induction m with
 | zero=>simp [sums,integral,numerator,Field.div_eq_mul_inv] <;> grind
 | succ m ih=>rw [sums,ih];have d:=difference n m;simp only [Semiring.natCast_succ];grind

def mixed4 (n:Nat) := trace n/(256*((n:Rat)+1))
theorem fourth_moment (n:Nat) : 3843840*mixed4 n=result4 (((n:Rat)+1)^2) := by
 let a:Rat:=(n:Rat)+1
 have id:trace n=integral (a^2) n:=by rw [trace_returns,summed]
 have r:=value_at_right (n:Rat)
 change 15015*numerator (a^2) n=denom n*a*result4 (a^2) at r
 have h:denom n*integral (a^2) n=numerator (a^2) n:=divide _ _ (den_nz n)
 have e:15015*trace n=a*result4 (a^2) := by
   apply cancel _ _ (denom n) (den_nz n);rw [id]
   calc _ = 15015*(denom n*integral (a^2) n) := by grind
        _ = _ := by rw [h];grind
 have nz:0<a := by dsimp [a];have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);grind
 have m:256*a*mixed4 n=trace n:=divide _ _ (productNz _ _ (by decide) nz)
 change 3843840*mixed4 n=result4 (a^2)
 apply cancel _ _ a (by grind);grind

/-- Leading mixed moments are respectively 1/420 and 1/80080 in
units (n+1)^6 and (n+1)^12. Hence mixed-state spectral kurtosis
tends to 315/143, strictly above one. -/
theorem leading (x:Rat) :
 result4 (x^2)=48*x^12-104*x^10+1287*x^8-8580*x^6+20306*x^4-15756*x^2+2799 := by
 unfold result4;grind
#print axioms fourth_moment
#print axioms leading
end LQG.Geometry.FourFaceVolumeKurtosis
