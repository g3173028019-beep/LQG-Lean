import Std
/-! Finite coefficient identities for the actual non-small Bianchi-I
axis-symmetric-offset Hamiltonian family and its axial infrared
Maxwell index. Global dynamics and Bessel limit are analytical. -/
namespace LQG.Phenomenology.BianchiStrongAxialInfrared
open Std Lean.Grind

theorem mean_pair_factors (r k y:Rat) :
    r-(r*r-3)/2+2*k*y*y=(3-r)*(r+1)/2+2*k*y*y ∧
    r+(r*r-3)/2-2*k*y*y=(r+3)*(r-1)/2-2*k*y*y := by grind

theorem exact_bounce_k (c:Rat) :
    ((1+2*c+3)*(1+2*c-1))/4 = c*(2+c) := by grind

theorem infrared_index_sum (m:Rat) : (m+1/2)+(m-1/2)=2*m := by grind

theorem sharp_axis_threshold (q K:Rat) :
    12*q*q-9*(q*q+K)=3*(q*q-3*K) := by grind

theorem box_growth_exponent (m:Rat) (h:3/4<m) : 0<4*m-3 := by grind

end LQG.Phenomenology.BianchiStrongAxialInfrared
#print axioms LQG.Phenomenology.BianchiStrongAxialInfrared.sharp_axis_threshold
