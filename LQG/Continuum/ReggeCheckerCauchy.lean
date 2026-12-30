import Init.Grind
/-! The even physical Regge source fixes rather than removes the
Nyquist mode. Signed microscopic two-colour rapidity detector. -/
namespace LQG.Continuum.ReggeCheckerCauchy
theorem alternating_area_constraint (ap am bp bm : Rat) (e:ap-am=bp-bm) :
 ap-bp=am-bm := by grind
theorem true_two_colour_variance (v d : Rat) : ((v+d)^2+(v-d)^2)/2-v^2=d^2 := by grind
theorem nonzero_envelope_term (a b v w d e : Rat) :
 ((a+b)*((w+e)^2-(v+d)^2)-(a-b)*((w-e)^2-(v-d)^2))/2 =
 2*a*(w*e-v*d)+b*(w^2+e^2-v^2-d^2) := by grind
theorem true_step_flips : -(1/5:Rat)<(-152331934337766992382826495878205665347159976670816929/766247770432944429179173513575154591809369561091801088:Rat) ∧ (-38082983584441748095706623901050171342023087150950665/191561942608236107294793378393788647952342390272950272:Rat)<0 := by decide +kernel
#print axioms true_step_flips
end LQG.Continuum.ReggeCheckerCauchy
