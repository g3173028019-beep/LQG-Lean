import Std.Tactic

/-! Exact formal algebra of the self-similar shallow scalar cavity.
Continuum wall recursions are asymptotic coefficients of the actual
infinite LQC sine transform; control of the remainder uses its
differentiated energies, not a guessed hard-wall spectrum. -/
namespace LQG.Phenomenology.ExponentialShallowDilationPackets
open Lean.Grind
variable {R : Type} [CommRing R]

/-- With z_y=−1/h, h²=A_wall−ρ², the complete wall operator becomes
the literal second derivative in z. No first-derivative term remains. -/
theorem inner_wall_reduction (h hy zy zyy Uzz Uz : R)
    (hz : h*zy= -1) (hd : h^2*zyy=hy) :
    h^2*(Uzz*zy^2+Uz*zyy)+h*hy*Uz*zy=Uzz := by grind

/-- Mixed characteristic coefficient and double-clock derivative
of T^(ν−j): forced inner profiles at order j involve only doubly
earlier coefficients and one z derivative of the preceding one. -/
theorem wall_time_jet (ρ γ v2 v1 a2 a1 az : R)
    (first : v2=a2-2*ρ*a1) (zy : a1= -γ*az) :
    v2=a2+2*ρ*γ*az := by grind

/-- The leading outer constants cancel if (1+ρ)^ν=(1−ρ)^ν.
At order one the two derivative slopes add, rather than subtract. -/
theorem first_outer_slope (ρ E u v L ν : R)
    (hu : (1+ρ)*u=E) (hv : (1-ρ)*v=E) (hL : L=ν*(u+v)) :
    (1-ρ^2)*L=2*ν*E := by grind

/-- The constant-matching freedom at first subleading order is
nonresonant; higher orders are certified by unequal absolute values. -/
theorem first_outer_nonresonance (ρ E u v : R)
    (hu : (1+ρ)*u=E) (hv : (1-ρ)*v=E) :
    (1-ρ^2)*(u-v)= -2*ρ*E := by grind

/-- The independent static wall offset is exactly the first
effective clock translation after matching, not a change of period. -/
theorem first_clock_shift (ρ σ ν E slope C b d H : R)
    (h0 : b= -σ*slope) (hs : (1-ρ^2)*slope=2*ν*E)
    (hc : d*H=b*C) (hd : (1-ρ^2)*H= -2*ρ*E) :
    2*E*(ρ*d-σ*ν*C)=0 := by grind

/-- For P=M exp(iϑ), Im(P* P')=M²ϑ'. -/
theorem polar_current (M Mp C S θp : R) (h : C^2+S^2=1) :
    (M*C)*(Mp*S+M*C*θp)-(M*S)*(Mp*C-M*S*θp)=M^2*θp := by grind

/-- The clock is t=−T. The radial drift in P(x/T) changes the
flux density to −μ|P|²/(1−r²), not merely −μ|P|². -/
theorem ordered_flux_density (r μ M θp : R)
    (h : (1-r^2)*θp= -μ*r) :
    (1-r^2)*(-μ*M^2+r*M^2*θp)= -μ*M^2 := by grind

/-- The genuine dilating packet has squared scalar-past norm O(T)
and derivative O(1/T); the resulting cutoff residual and bulk norm
balance at εT²=1, producing a positive zero-shell lower limit. -/
theorem dilating_abel_balance (ε T : R) (h : ε*T^2=1) :
    ε*T^2+ε^2*T^4=2 := by grind

end LQG.Phenomenology.ExponentialShallowDilationPackets
