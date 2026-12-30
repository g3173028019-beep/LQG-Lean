import LQG.Kinematics.AnalyticMeshRealPlateCharacteristic
/-! The AL trace on a single actual square has law different from a
Gaussian. Nevertheless every finite weighted combination on a whole
plate admits a non-asymptotic characteristic-function approximation,
and the continuum white-noise normalization has a unit-Gaussian limit.
There is no cross-scale independence assumption here. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
open Set MeasureTheory Filter
open scoped Topology
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
variable {K:Type}[Fintype K]
def linear (w:K→ℝ)(p:K→SU2):ℝ:=∑i,w i*raw (p i)
theorem linear_cont (w:K→ℝ):Continuous (linear w):=continuous_finset_sum _ (fun i _=>continuous_const.mul (raw_cont.comp (continuous_apply i)))
theorem factor (w:K→ℝ)(t:ℝ):(∫p,Complex.exp ((t*linear w p:ℝ)*Complex.I) ∂graphHaar K)=((∏i,C (t*w i):ℝ):ℂ):=by
 have eq (p:K→SU2):Complex.exp ((t*linear w p:ℝ)*Complex.I)=∏i,Complex.exp (((t*w i)*raw (p i):ℝ)*Complex.I):=by
   rw [←Complex.exp_sum];apply congrArg Complex.exp;unfold linear;push_cast;rw [Finset.mul_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
 simp_rw [eq];rw [integral_fintype_prod_eq_prod (fun i p=>Complex.exp (((t*w i)*raw p:ℝ)*Complex.I))];simp_rw [char];norm_cast
theorem telescope (s:Finset K)(a b:K→ℝ)(ha:∀i,|a i|≤1)(hb:∀i,|b i|≤1):
 |(∏i∈s,a i)-(∏i∈s,b i)|≤∑i∈s,|a i-b i|:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert j s fresh ih=>
   simp only [Finset.prod_insert fresh,Finset.sum_insert fresh]
   let A:=∏i∈s,a i;let B:=∏i∈s,b i
   have rb:|B|≤1:=by rw [show |B|=∏i∈s,|b i| from Finset.abs_prod _ _];exact Finset.prod_le_one (fun i _=>abs_nonneg _) (fun i _=>hb i)
   calc |a j*A-b j*B|=|(a j-b j)*B+a j*(A-B)|:=by congr 1;ring
        _≤|(a j-b j)*B|+|a j*(A-B)|:=abs_add_le ..
        _≤|a j-b j|+∑i∈s,|a i-b i|:=by
          rw [abs_mul,abs_mul];exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) rb) ((mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans ih)
theorem finite_error (w:K→ℝ)(t:ℝ):
 |(∏i,C (t*w i))-Real.exp (-(t^2)*(∑i,(w i)^2)/2)|≤(t^4/4)*∑i,(w i)^4:=by
 let b:=fun i=>Real.exp (-(t*w i)^2/2)
 have hb i:|b i|≤1:=by rw [abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr (by positivity)
 have product:(∏i,b i)=Real.exp (-(t^2)*(∑i,(w i)^2)/2):=by
   dsimp [b];rw [←Real.exp_sum];congr 1;rw [Finset.mul_sum,Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring
 rw [←product];refine (telescope Finset.univ (fun i=>C (t*w i)) b (fun i=>bounded _) hb).trans ?_
 calc ∑i,|C (t*w i)-b i|≤∑i,(t*w i)^4/4:=Finset.sum_le_sum (fun i _=>gaussian_error _)
      _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
def macroscopic (k:ℕ)(w:Grid.Faces (k+1)→ℝ)(A:Arc Three→SU2):ℝ:=linear w (unit_mesh k A)
theorem characteristic (k:ℕ)(w:Grid.Faces (k+1)→ℝ)(t:ℝ):
 (∫A,Complex.exp ((t*macroscopic k w A:ℝ)*Complex.I) ∂law)=((∏i,C (t*w i):ℝ):ℂ):=by
 rw [←factor];apply (unit_joint k).integral_comp
 exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (linear_cont w))).mul continuous_const)).aestronglyMeasurable
theorem triangular (w:∀k:ℕ,Grid.Faces (k+1)→ℝ)(v:ℝ)(variance:Tendsto (fun k=>∑i,(w k i)^2) atTop (𝓝 v))
 (remainder:Tendsto (fun k=>∑i,(w k i)^4) atTop (𝓝 0))(t:ℝ):
 Tendsto (fun k=>∫A,Complex.exp ((t*macroscopic k (w k) A:ℝ)*Complex.I) ∂law) atTop (𝓝 ((Real.exp (-(t^2)*v/2):ℝ):ℂ)):=by
 simp_rw [characteristic]
 have main:Tendsto (fun k=>Real.exp (-(t^2)*(∑i,(w k i)^2)/2)) atTop (𝓝 (Real.exp (-(t^2)*v/2))):=Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul variance).div_const 2)
 have diff:Tendsto (fun k=>(∏i,C (t*w k i))-Real.exp (-(t^2)*(∑i,(w k i)^2)/2)) atTop (𝓝 0):=by
   apply tendsto_zero_iff_norm_tendsto_zero.mpr
   apply squeeze_zero (fun _=>norm_nonneg _) (fun k=>finite_error (w k) t)
   simpa using (tendsto_const_nhds (x:=t^4/4)).mul remainder
 exact Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using diff.add main)
theorem constant_field (t:ℝ):Tendsto (fun k=>∫A,Complex.exp ((t*macroscopic k (fun _=>pitch k) A:ℝ)*Complex.I) ∂law)
 atTop (𝓝 ((Real.exp (-(t^2)/2):ℝ):ℂ)):=by
 have g:Tendsto pitch atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 have two (k:ℕ):(∑_i:Grid.Faces (k+1),(pitch k)^2)=1:=by simp [Grid.Faces,pitch];push_cast;field_simp <;> ring
 have four (k:ℕ):(∑_i:Grid.Faces (k+1),(pitch k)^4)=(pitch k)^2:=by simp [Grid.Faces,pitch];push_cast;field_simp <;> ring
 simpa using triangular (fun k _=>pitch k) 1 (by simpa only [two] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ)))) (by simpa only [four] using (show Tendsto (fun k=>(pitch k)^2) atTop (𝓝 0) from by simpa using g.pow 2)) t
#print axioms characteristic
#print axioms triangular
#print axioms constant_field
end LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
