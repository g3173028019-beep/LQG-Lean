import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonConditionalPhysicalGraphDomain

/-! Exact finite derivative/product and conditional squeeze
coefficient arithmetic. The true vector-valued compact spectral
graph extension is analytical in the accompanying note. -/

section Field
variable {R : Type} [Field R]

theorem old_new_squeeze_difference
    (rExact rLin delta : R) (h:delta=rExact-rLin) :
    rLin+delta=rExact := by grind

theorem relative_pair_coeff (a w wi r delta : R)
    (hw:w*wi=1) (hr:r=a*wi) :
    w*(r+delta)=a+w*delta := by grind

theorem source_action_split
    (Daug residual Dtotal : R)
    (h:Dtotal=Daug+residual) :
    Dtotal-Daug=residual := by grind

theorem two_operator_product_difference
    (a b ap bp : R) :
    a*b-ap*bp=(a-ap)*b+ap*(b-bp) := by grind

theorem finite_state_moment_sum
    (m1 m2 w1 w2 : R) :
    (w1*m1+w2*m2)^2=w1^2*m1^2+2*w1*w2*m1*m2+w2^2*m2^2 := by grind

theorem commuting_spectral_coefficient (a c x : R) :
    a*(c*x)=c*(a*x) := by grind

end Field

#print axioms old_new_squeeze_difference
#print axioms two_operator_product_difference
end LQG.Phenomenology.HybridInflatonConditionalPhysicalGraphDomain
