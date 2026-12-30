import Std
namespace LQG.Phenomenology.ThiemannBoundDensityVolume
open Lean.Grind Std
def movingPair (u:Nat→Rat):Nat→Rat
| 0=>u 0+u 1
| k+1=>movingPair u k+(2*((k:Rat)+1)+1)*(u (k+1)+u (k+2))
def weighted (u:Nat→Rat):Nat→Rat
| 0=>0
| k+1=>weighted u k+((k:Rat)+1)*u (k+1)
theorem glancing_derivative (u:Nat→Rat)(k:Nat):
 movingPair u k=u 0+4*weighted u k+(2*(k:Rat)+1)*u (k+1):=by
 induction k with
 | zero=>simp only [movingPair,weighted,Rat.natCast_ofNat];grind
 | succ k ih=>simp only [movingPair,weighted,ih,Semiring.natCast_succ];grind
theorem scale_source (t c:Rat):
 (1-t^2)^2+2*(1+c)*t^2=1+2*c*t^2+t^4 ∧ (1-t^2)^2+(2*t)^2=(1+t^2)^2:=by grind
theorem bessel_probability (q a b da db:Rat)(ha:q*da= -(q*b))(hb:q*db=q*a-b):
 -2*q*(a*da+b*db)=2*b^2:=by grind
theorem mirror_volume_coeff (b q:Rat):
 (b^2*q/2+b*(1-b^2)*q^2/3)-(b^2*q/2-b*(1-b^2)*q^2/3)=2*b*(1-b^2)*q^2/3:=by grind
theorem thresholds (b sig:Rat)(h: -1<b)(u:b<1):
 (sig<1 ∧ sig<2+2*b ↔ (sig+1)/2<1 ∧ (sig+1)/2<1+b+1/2) ∧
 (2+2*b<1 ↔ b< -1/2):=by grind
end LQG.Phenomenology.ThiemannBoundDensityVolume
#print axioms LQG.Phenomenology.ThiemannBoundDensityVolume.glancing_derivative
#print axioms LQG.Phenomenology.ThiemannBoundDensityVolume.bessel_probability
#print axioms LQG.Phenomenology.ThiemannBoundDensityVolume.thresholds
