import Init.Grind
/-! Exact variational midpoint Ward identity and the measured Kasner
twist leakage's leading coefficients. -/
namespace LQG.Continuum.ReggeKasnerTwistWard
theorem midpoint_work (x h v p l : Rat) :
    (x+h*v/2)*(p+h*l/2)-(x-h*v/2)*(p-h*l/2)=h*(v*p+x*l) := by grind
theorem continuum_flux (x y z a b c : Rat) :
    x*(-y*c-z*b)-y*(-x*c-z*a)=z*(y*a-x*b) := by grind
theorem source_coefficient (f g : Rat) :
    -(1/3:Rat)*((-16/81:Rat)*f+(-2/81:Rat)*g+
                 (8/81:Rat)*f+(-2/81:Rat)*g) =
        (8/243:Rat)*f+(4/243:Rat)*g := by grind
theorem local_primitive : (4/81:Rat)*(2/3)=8/243 ∧
    (1/162:Rat)*(8/3)=4/243 := by decide +kernel
#print axioms midpoint_work
#print axioms source_coefficient
end LQG.Continuum.ReggeKasnerTwistWard
