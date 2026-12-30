import Init.Grind
/-! All-original-edge Kasner mixed-circle readout. The two-time
cross-product identity contains no finite differencing of a field equation. -/
namespace LQG.Continuum.ReggeKasnerTwistPeriod
theorem mixed_holonomy_secant (x y u v : Rat) :
    u^2*(x^2+y^2)-x^2*(u^2+v^2)=(u*y-x*v)*(u*y+x*v) := by grind
theorem mean_velocity (x y u v : Rat) :
    (y+v)*(u-x)-(x+u)*(v-y)=2*(u*y-x*v) := by grind
theorem winding_lower (a b : Rat) : (a-b)^2=a^2-2*a*b+b^2 := by grind
theorem curved_full_box :
    (33/16:Rat)^2/((33/16:Rat)^2+(15/16:Rat)^2)=121/146 ∧
    (31/16:Rat)^2/((31/16:Rat)^2+(17/16:Rat)^2)=961/1250 ∧
    (961/1250:Rat)-121/146 = -2736/45625 ∧
    2*((31/16:Rat)*(15/16)-(33/16)*(17/16))/(1/4) = -3 := by decide +kernel
theorem twist_hamiltonian_at_one :
    (1:Rat)*(-2:Rat)^2/(2*2^2)=1/2 := by decide +kernel
#print axioms mixed_holonomy_secant
#print axioms curved_full_box
end LQG.Continuum.ReggeKasnerTwistPeriod
