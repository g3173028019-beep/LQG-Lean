import Std
namespace LQG.Canonical.CubicDustAbelianWard
def scalarScalar (C b : Rat) := C^2*b
def scalarVector (alpha C b : Rat) := -alpha*C^2*b
def vectorVector (alpha d b : Rat) := alpha^2*d*b
def metricVector (alpha d b : Rat) := -alpha^2*d*b
theorem true_bracket (alpha C d b : Rat) :
    scalarScalar C b+scalarVector alpha C b+vectorVector alpha d b+metricVector alpha d b =
      (1-alpha)*C^2*b := by unfold scalarScalar scalarVector vectorVector metricVector; grind
theorem frozen_metric_residual (C d b : Rat) :
    scalarScalar C b+scalarVector 1 C b+vectorVector 1 d b = d*b := by unfold scalarScalar scalarVector vectorVector; grind
theorem tilted_density (k kp : Rat) : ((-6)*k^2)^2-(4*kp)^2=36*k^4-16*kp^2 := by grind
theorem bare_recovered (C d b h2 : Rat) (hr : h2=C^2-d) :
    scalarScalar C b-vectorVector 1 d b=h2*b := by unfold scalarScalar vectorVector; rw [hr]; grind
theorem positive_smear (m n : Rat) : (2+m)-(2+n)=m-n := by grind
end LQG.Canonical.CubicDustAbelianWard
