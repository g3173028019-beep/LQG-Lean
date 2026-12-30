import Init.Grind
/-! A gauge-neutral, two-real-spin polarization of the original
compressed Han word, not a measured colored F. Verify all symmetric
stress indices including the timelike-reflection signs. -/
namespace LQG.Continuum.HanOriginalShearTensor
def q : Array (Array Int) := #[#[1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,-1,0,0,-1,0,-1],
#[0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0],
#[0,0,0,-2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0],
#[0,0,0,0,-2,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0],
#[1,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,1,0,0,1,0,-1],
#[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0],
#[0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0],
#[-1,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,1,0,0,-1,0,1],
#[0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,0],
#[-1,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,-1,0,0,1,0,1]]
def weights : Array Int := #[2,1,-1,1,-1,-1,2,-1,1,-1,-1,2,-1,1,1,2,-1,-1,2,1,2]
def target : Array (Array Int) := #[#[12,0,0,0,-4,0,0,-4,0,-4],
#[0,8,0,0,0,0,0,0,0,0],
#[0,0,8,0,0,0,0,0,0,0],
#[0,0,0,-8,0,0,0,0,0,0],
#[-4,0,0,0,12,0,0,-4,0,-4],
#[0,0,0,0,0,8,0,0,0,0],
#[0,0,0,0,0,0,-8,0,0,0],
#[-4,0,0,0,-4,0,0,12,0,-4],
#[0,0,0,0,0,0,0,0,-8,0],
#[-4,0,0,0,-4,0,0,-4,0,12]]
def wick (i j : Nat) := (List.range 21).foldl
 (fun t k => t + q[i]![k]!*weights[k]!*q[j]![k]!) (0:Int)
theorem all_ten_by_ten_shear_indices :
 (List.range 10).all (fun i => (List.range 10).all (fun j =>
 wick i j == target[i]![j]!))=true := by decide +kernel
theorem loop_polarization_cancels_boost (x b : Rat) :
 6*(2/6*(x+b))-8*((3/2)/6*((1/2)*x+b))=x := by grind
theorem tensor_trace_projector (a b c d : Rat) :
 a+b+c+d-4*((a+b+c+d)/4)=0 := by grind
theorem spectral_coefficient : (9/20:Rat)/24=3/160 := by decide +kernel
#print axioms all_ten_by_ten_shear_indices
#print axioms loop_polarization_cancels_boost
end LQG.Continuum.HanOriginalShearTensor
