import LQG.SpinFoam.RepairCompactBoostDerivativeRaw
import LQG.SpinFoam.RepairCompactCarrierChart
import LQG.SpinFoam.RepairPhysicalCrossSchur
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.CompactCarrierChart
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 220000

lemma compactMass_pos(g:SU2)(t:ℝ):0<compactMass g t:=by
  have h:=ray_unit g
  change normSq (g.val 0 0)+normSq (g.val 1 0)=1 at h
  unfold compactMass
  have ha:0≤normSq (g.val 0 0):=normSq_nonneg _
  have hb:0≤normSq (g.val 1 0):=normSq_nonneg _
  by_cases hn:0<normSq (g.val 0 0)
  · positivity
  · have hn':0<normSq (g.val 1 0):=by linarith
    positivity

def boostUnit(g:SU2)(t:ℝ):Spinor:=
  (((Real.exp (t/2):ℝ):ℂ)*g.val 0 0/(Real.sqrt (compactMass g t):ℂ),
   ((Real.exp (-(t/2)):ℝ):ℂ)*g.val 1 0/(Real.sqrt (compactMass g t):ℂ))

lemma boostUnit_unit(g:SU2)(t:ℝ):sizeSq (boostUnit g t)=1:=by
  have H:=compactMass_pos g t
  unfold boostUnit sizeSq
  simp only [normSq_div,normSq_mul,normSq_ofReal,Real.sq_sqrt H.le]
  have e:Real.exp (t/2)^2=Real.exp t:=by rw [←Real.exp_nat_mul];congr 1;ring
  have e':Real.exp (-(t/2))^2=Real.exp (-t):=by rw [←Real.exp_nat_mul];congr 1;ring
  simp only [←pow_two,Real.sq_sqrt H.le]
  rw [e,e',←add_div,←compactMass,div_self H.ne']

/-- The actual raw compact boost is exactly the normalized Hopf
spinor lift times its real norm. This validates the compact flow
whose derivative has degree l+2. -/
theorem rawBoost_true_compact(g:SU2)(t:ℝ):
    rawBoost g t=((Real.sqrt (compactMass g t):ℝ):ℂ) • (Edge.lift (boostUnit g t) (boostUnit_unit g t)).val:=by
  have hpos:=Real.sqrt_pos.mpr (compactMass_pos g t)
  have hn:(Real.sqrt (compactMass g t):ℂ)≠0:=by exact_mod_cast hpos.ne'
  have hshape:=Magnetic.carrier_fundamental_columns g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_exp, rawBoost, signFactor, Edge.lift, boostUnit, Matrix.smul_apply, smul_eq_mul, hshape.1, hshape.2,
      show t*(1/2:ℝ)=t/2 by ring,show t*(-(1/2):ℝ)=-(t/2) by ring] <;>
    field_simp [hn] <;> ring

#print axioms rawBoost_true_compact
end
end LQG.SpinFoam.CompactBoostDerivative
