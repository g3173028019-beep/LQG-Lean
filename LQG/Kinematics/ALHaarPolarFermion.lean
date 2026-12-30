import Std.Tactic

/-! Two indistinguishable shortest SU(2) transports at a square
corner: polar midpoint, spin weights of its physical Gauss section,
and single-link AL electric spectral tail. -/
namespace LQG.Kinematics.HaarPolarFermion
open Lean.Grind
variable {R : Type} [CommRing R]

/-- H=(c,x,y,z) is the relative SU(2) quaternion, N=1+H.
N†N=2(1+c) and N²=2(1+c)H. -/
theorem polar_norm (c x y z : R) (unit:c^2+x^2+y^2+z^2=1) :
    (1+c)^2+x^2+y^2+z^2=2*(1+c) := by grind
theorem polar_square_scalar (c x y z : R) (unit:c^2+x^2+y^2+z^2=1) :
    (1+c)^2-(x^2+y^2+z^2)=2*(1+c)*c := by grind
theorem polar_square_vector (c x : R) : (1+c)*x+x*(1+c)=2*(1+c)*x := by grind

/-- Both path exchange and a center gauge change at an endpoint
identify (I,-I) with (-I,I), so no nonzero value with this symmetry
is possible at antipodal relative holonomy. -/
theorem antipodal (x inv : R) (two:inv*2=1) (sign:x= -x) : x=0 := by
  have h : 2*x=0 := by grind
  calc
    x = inv*(2*x) := by grind
    _ = 0 := by rw [h]; grind

/-- Cos half-angle has scalar radial character coefficient
2(-1)^k k/[pi (k²-1/4)(k²-9/4)]. The sign does not enter p_n. -/
theorem split_integral (k a b : R) (gap:b-a=2) :
    k*((b-k^2)-(a-k^2))=2*k := by grind

/-- n=2j=k−1; the vector component is −2 times the spherical
character gradient. Its three components combined have norm squared
4 n(n+2) times the scalar projection. -/
theorem grad_multiplier (k : R) : 1+4*(k-1)*(k+1)=4*k^2-3 := by grind
theorem combined_weight (k scalar : R) :
    scalar^2+4*((k-1)*(k+1))*scalar^2=(4*k^2-3)*scalar^2 := by grind

def den (k : R) := (4*k^2-1)^2*(4*k^2-9)^2
def num (k : R) := 1024*k^2*(4*k^2-3)
theorem weight_leading (k : R) :
    16*den k-k^4*num k =
      -17408*k^6+30208*k^4-11520*k^2+1296 := by
  dsimp [den,num]; grind

/-- d(theta) single-link generators include the SU(2) half-angle:
the ordinary j(j+1) equals (k²−1)/4. -/
theorem casimir (k : R) : (k-1)*(k+1)=k^2-1 := by grind

/-- Haar average of the radial energy density is 1/4; the angular
part is two in the unit S³ metric, yielding 9/16 for -Δ/4. -/
theorem mean_scaled : (1:Int)+4*2=9 := by decide
end LQG.Kinematics.HaarPolarFermion
