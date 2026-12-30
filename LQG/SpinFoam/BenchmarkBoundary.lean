import LQG.SpinFoam.BenchmarkFrames
import LQG.SpinFoam.GeometricFace

/-! One fixed ten-face boundary constructed from genuine positive Lorentzian
Gram eigenvectors, including the projective variables and their critical
equations. All ten two-spins are positive. -/
namespace LQG.SpinFoam.Benchmark
open Complex Finset
open scoped BigOperators
noncomputable section

structure WedgeChoice (e : Face) where
  z : Spinor
  xi : Spinor
  eta : Spinor
  nz : z≠(0,0)
  ux : sizeSq xi=1
  uy : sizeSq eta=1
  saturates : lorentzRatio (frames e.val.1) (frames e.val.2) z xi eta=1
  ratio : sizeSq (transport (frames e.val.2) z)/sizeSq (transport (frames e.val.1) z)=eigenRatio e
  critical : ∀ w,tangentGap (frames e.val.1) (frames e.val.2) z w=0
  source : xi=unitRay (transport (frames e.val.1) z)
  target : eta=reverseRay (unitRay (transport (frames e.val.2) z))

theorem wedgeExists (e : Face) : Nonempty (WedgeChoice e) := by
  obtain ⟨z,x,y,hz,hx,hy,hm,hr,hcrit,hf,hb⟩ :=
    geometric_face_exists (frames e.val.1) (frames e.val.2) _ (eigen_pos e) (eigen_trace e)
  exact ⟨⟨z,x,y,hz,hx,hy,hm,hr,hcrit,hf,hb⟩⟩

def wedge (e : Face) : WedgeChoice e := Classical.choice (wedgeExists e)
def spins (e : Face) : ℕ := if baseClass e then 10 else 4
def data : VertexDatum := ⟨frames,(fun e => (wedge e).z),(fun e => (wedge e).nz),
  (fun e => (wedge e).xi),(fun e => (wedge e).eta),(fun e => (wedge e).ux),(fun e => (wedge e).uy),spins⟩

theorem data_maximal : rate data=1 := by
  have h (e : Face) : faceRatio data e=1 := (wedge e).saturates
  simp [rate,h]

theorem data_j (e : Face) : ((data.twoSpin e:ℝ)/2)=spinUnits e := by
  change ((spins e:ℕ):ℝ)/2=_
  unfold spins spinUnits
  split <;> norm_num

theorem data_log (e : Face) : logRatio data e=Real.log (eigenRatio e) := by
  exact congrArg Real.log (wedge e).ratio

/-- The 5:2 lengths in j are the true triangle-area ratio of the model. -/
theorem area_quantum_ratio (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    triangleSq (base j-base i) (base k-base i)*2^2 = triangleSq (base i-apex) (base j-apex)*5^2 := by
  rw [base_area_squared i j k hij hik hjk,side_area_squared i j hij];norm_num

#print axioms wedgeExists
#print axioms data_maximal
#print axioms data_log
end
end LQG.SpinFoam.Benchmark
