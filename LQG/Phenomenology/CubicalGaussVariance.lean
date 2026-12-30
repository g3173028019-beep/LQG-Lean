import LQG.Phenomenology.CubicalChargeCharacteristic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Quadratic Gauss charge measured by a physical norm response
The infinitesimal Hilbert-space displacement of the actual SU₂
vertex orbit yields its axis-resolved mean-square charge. The sum
over all three axes is twice the sum of the loop spins, independently
of frames; this is not the relative one-end transverse Casimir. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.SpinFoam
open LQG.SpinFoam.Edge (ray)
open Finset Filter Real
open scoped Topology BigOperators
noncomputable section
variable {E:Type*} [Fintype E]

def attenuation (n:E→ℕ) (c:E→ℝ) (x:ℝ):ℝ:=∏e,(1-c e*x)^(n e)

theorem attenuation_tangent (n:E→ℕ) (c:E→ℝ):
    HasDerivAt (attenuation n c) (-(∑e,(n e:ℝ)*c e)) 0:=by
  have d (e:E):HasDerivAt (fun x:ℝ=>(1-c e*x)^(n e)) (-((n e:ℝ)*c e)) 0:=by
    convert ((((hasDerivAt_id (0:ℝ)).const_mul (c e)).const_sub 1).fun_pow (n e)) using 1 <;> simp
  classical
  unfold attenuation
  simpa using (HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun e x=>(1-c e*x)^(n e)) (fun e _=>d e))

def transverse (F:E→SU2) (k:Fin 3) (e:E):ℝ:=1-(boundaryAxis k (ray (F e)))^2
def meanSquare (n:E→ℕ) (F:E→SU2) (k:Fin 3):ℝ:=(∑e,(n e:ℝ)*transverse F k e)/2

def displacement (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):ℝ:=
  ‖(embed (magneticProduct n F)) -
    (bouquet E).gaugeL2 (fun _=>about k t) (embed (magneticProduct n F))‖^2 / haarMass n

theorem actual_displacement (n:E→ℕ) (F:E→SU2) (k:Fin 3) (t:ℝ):
    displacement n F k t = 2*(1-attenuation n (transverse F k) (sin (t/2)^2)):=by
  rw [displacement,norm_sub_sq (𝕜:=ℂ),magnetic_characteristic,LinearIsometry.norm_map,raw_mass]
  change (_-2*((haarMass n:ℂ)*((attenuation n (transverse F k) (sin (t/2)^2):ℝ):ℂ)).re+_)/_ =_
  rw [←Complex.ofReal_mul,Complex.ofReal_re];field_simp [(haarMass_pos n).ne'];ring

theorem displacement_curvature (n:E→ℕ) (F:E→SU2) (k:Fin 3):
    Tendsto (fun t:ℝ=>displacement n F k t / t^2) (𝓝[≠] 0) (𝓝 (meanSquare n F k)):=by
  let P:=attenuation n (transverse F k)
  have hP:P 0=1:=by simp [P,attenuation]
  let x:ℝ→ℝ:=fun t=>sin (t/2)^2
  have hx:ContinuousAt x 0:=by dsimp [x];fun_prop
  have hx0:x 0=0:=by simp [x]
  have hd:ContinuousAt (dslope P 0) (x 0):=by
    rw [hx0];exact continuousAt_dslope_same.mpr (attenuation_tangent ..).differentiableAt
  let Q:ℝ→ℝ:=fun t=> -(1/2:ℝ)*dslope P 0 (x t)*sinc (t/2)^2
  have hQ:ContinuousAt Q 0:=((continuousAt_const.mul (hd.comp hx)).mul
    ((continuous_sinc.continuousAt.comp (continuousAt_id.div_const 2)).pow 2))
  have hQ0:Q 0=meanSquare n F k:=by
    simp [Q,hx0,dslope_same,(attenuation_tangent n (transverse F k)).deriv,P,meanSquare];ring
  rw [←hQ0];apply (tendsto_congr' ?_).mpr (hQ.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t≠0 at ht
  have he:=sub_smul_dslope P 0 (x t)
  rw [sub_zero,smul_eq_mul,hP] at he
  rw [actual_displacement];change 2*(1-P (x t))/t^2 =_
  rw [show 1-P (x t) = -(x t*dslope P 0 (x t)) by linarith]
  dsimp only [Q,x];rw [sinc_of_ne_zero (by exact div_ne_zero ht (by norm_num))]
  field_simp <;> ring

theorem total_vertex_charge (n:E→ℕ) (F:E→SU2):
    (∑k:Fin 3,meanSquare n F k) = ∑e,(n e:ℝ):=by
  simp only [meanSquare,←Finset.sum_div,Finset.sum_comm (s:=Finset.univ (α:=Fin 3)) (t:=Finset.univ (α:=E))]
  simp_rw [←Finset.mul_sum,show ∀e, (∑k:Fin 3,transverse F k e)=2 from fun e=>summed_axes (F e)]
  rw [←Finset.sum_mul];ring

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.displacement_curvature
#print axioms LQG.Phenomenology.CubicalReduction.total_vertex_charge
