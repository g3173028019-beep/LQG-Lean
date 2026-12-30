import Std
/-! Exact algebraic ingredients of the original radiation-LQC
large-frequency Sturm count and holonomy-effective turning scale.
The large-frequency asymptotic and effective clock integral are analytical. -/
namespace LQG.Phenomenology.RadiationLQCHighFrequencyPhase
open Std Lean.Grind
variable {R : Type} [Field R]

theorem constant_mesh_recurrence (u v a y : R) :
    u+a*(v-y*y*a*u)=(1-y*y*a*a)*u+a*v := by grind

theorem constant_mesh_trace (a y : R) :
    (1-y*y*a*a)+1=2-(a*y)*(a*y) := by grind

theorem phase_dispersion (q s : R) (h : q=1-2*s*s) :
    2-2*q=4*s*s := by rw [h]; grind

theorem spring_angle_orientation (u p h : R) :
    u*p-p*(u+h*p)= -h*p*p := by grind

theorem mass_angle_orientation (u p h : R) :
    u*(p-h*u)-p*u= -h*u*u := by grind

theorem true_clock_frequency_ratio :
    (2:Rat)/(9/8)=16/9 := by decide +kernel

theorem turning_scale_square :
    (4/3:Rat)/2=2/3 := by decide +kernel

theorem effective_delay_coefficient_squared :
    (3/2:Rat)^2*(2/3)^3=2/3 := by decide +kernel

end LQG.Phenomenology.RadiationLQCHighFrequencyPhase
#print axioms LQG.Phenomenology.RadiationLQCHighFrequencyPhase.spring_angle_orientation
