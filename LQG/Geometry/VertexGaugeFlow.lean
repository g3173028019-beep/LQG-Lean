import LQG.Geometry.AxisSurjective
import LQG.Geometry.PhysicalGraspCasimir
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

namespace LQG.Geometry.VertexGaugeFlow
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
open LQG.Geometry.FiniteLegGauss LQG.Geometry.PhysicalGraspCasimir LQG.Geometry.SpinParity
open LQG.Kinematics.Graph.SpinAxis
open LQG.Kinematics.Graph.SpinDiff
open Lightlike.SU2 (spinMat spinMat_mul spinMat_one)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def net (n : ι→ℕ) (g : Lightlike.SU2) : Mat (SpinBasis n) :=
  fun a b => ∏ i,spinMat (n i) g.val (a i) (b i)

theorem net_mul (n : ι→ℕ) (g h : Lightlike.SU2) :
    net n (g*h)=net n g*net n h := by
  ext s t
  change (∏ i,spinMat (n i) (g.val*h.val) (s i) (t i))=_
  simp only [net,spinMat_mul,Matrix.mul_apply]
  rw [prod_univ_sum,Fintype.piFinset_univ]
  simp [prod_mul_distrib]

theorem net_one (n : ι→ℕ) : net n 1=1 := by
  ext s t
  change (∏ i,spinMat (n i) 1 (s i) (t i))=_
  simp only [spinMat_one,Matrix.one_apply]
  by_cases h:s=t
  · subst t; simp
  · rw [if_neg h]
    have h' : ∃ i,s i≠t i := by
      by_contra hh; push_neg at hh
      exact h (funext hh)
    obtain ⟨i,hi⟩:=h'
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem entry_place (n : ι→ℕ) (i : ι) (A : Matrix (dim n i) (dim n i) ℂ)
    (s t : SpinBasis n) :
    (∏ j∈univ.erase i,(1:Matrix (dim n j) (dim n j) ℂ) (s j) (t j))*A (s i) (t i)=
      place (dim n) i A s t := by
  simp only [place]
  split_ifs with h
  · have hp : (∏ j∈univ.erase i,(1:Matrix (dim n j) (dim n j) ℂ) (s j) (t j))=1 :=
      prod_eq_one fun j hj=>by simp [Matrix.one_apply,h j (mem_erase.mp hj).1]
    rw [hp,one_mul]
  · push_neg at h
    obtain ⟨j,hj,hj'⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by simp [Matrix.one_apply,hj']),zero_mul]

def axisFlux (n : ι→ℕ) (d : Direction) : Mat (SpinBasis n) :=
  ∑ i,place (dim n) i (small (n i) (generator d))

theorem net_tangent (n : ι→ℕ) (d : Direction) (s t : SpinBasis n) :
    HasDerivAt (fun u=>net n (curve d u) s t) (axisFlux n d s t) 0 := by
  simpa only [net,axisFlux,Matrix.sum_apply,curve_zero,OneMemClass.coe_one,spinMat_one,smul_eq_mul,entry_place] using
    (HasDerivAt.fun_finsetProd (u := univ) (f := fun i u=>spinMat (n i) (curve d u).val (s i) (t i))
      (f' := fun i => small (n i) (generator d) (s i) (t i))
      (fun i _=>axis_spin_tangent (n i) d (s i) (t i)))

theorem vector_tangent (n : ι→ℕ) (d : Direction) (v : SpinBasis n→ℂ) (s : SpinBasis n) :
    HasDerivAt (fun t=>(net n (curve d t)*ᵥv) s) ((axisFlux n d*ᵥv) s) 0 :=
  HasDerivAt.fun_sum fun j _=>(net_tangent n d s j).mul_const (v j)

theorem small_add (n : ℕ) (A B : Two) : small n (A+B)=small n A+small n B := by
  simp [small,full,slot_add,Finset.sum_add_distrib,Matrix.mul_add,Matrix.add_mul]

theorem generator_axes (d : Direction) :
    generator d = ((d.y:ℂ)*Complex.I) • half .x +
       ((d.x:ℂ)*Complex.I) • half .y + ((d.z:ℂ)*Complex.I) • half .z := by
  ext i j
  fin_cases i <;>fin_cases j <;> apply Complex.ext <;>
    norm_num [generator,pairMat,half,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
     Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring

theorem local_axes (n : ℕ) (d : Direction) :
    small n (generator d)=((d.y:ℂ)*Complex.I) • localSpin n .x +
       ((d.x:ℂ)*Complex.I) • localSpin n .y + ((d.z:ℂ)*Complex.I) • localSpin n .z := by
  simp only [generator_axes,small_add,small_smul,localSpin,index,LQG.Kinematics.Graph.SpinDiff.J]

def total (n : ι→ℕ) (a : Axis) := ∑ i,geomLegs n i a

theorem axis_decompose (n : ι→ℕ) (d : Direction) :
    axisFlux n d = ((d.y:ℂ)*Complex.I) • total n .x +
      ((d.x:ℂ)*Complex.I) • total n .y + ((d.z:ℂ)*Complex.I) • total n .z := by
  simp only [axisFlux,local_axes,place_add,place_smul,Finset.sum_add_distrib,←Finset.smul_sum,total,geomLegs,lifted]

theorem axis_closed (n : ι→ℕ) (d : Direction) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) : axisFlux n d*ᵥv=0 := by
  rw [axis_decompose]
  simp [add_mulVec,smul_mulVec,total,hv .x,hv .y,hv .z]

theorem flow_fixed (n : ι→ℕ) (d : Direction) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) (t : ℝ) :
    net n (curve d t)*ᵥv=v := by
  have h0 (s : SpinBasis n) : HasDerivAt (fun u=>(net n (curve d u)*ᵥv) s) 0 0 := by
    simpa [axis_closed n d v hv] using vector_tangent n d v s
  funext s
  let F : ℝ → ℂ := fun u=>(net n (curve d u)*ᵥv) s
  have hder (q : ℝ) : HasDerivAt F 0 q := by
    have ht : HasDerivAt (fun u=>F (q+u)) 0 0 := by
      simp only [F,curve_add,net_mul,←mulVec_mulVec]
      change HasDerivAt (fun u=>∑ j,net n (curve d q) s j * (net n (curve d u)*ᵥv) j) 0 0
      simpa using (HasDerivAt.fun_sum fun j (_ : j∈(Finset.univ:Finset (SpinBasis n))) =>
        (h0 j).const_mul (net n (curve d q) s j))
    have ht' : HasDerivAt (fun u=>F (q+u)) 0 ((-q)+q) := by simpa using ht
    have hh := HasDerivAt.comp_const_add (-q) q ht'
    simpa [←add_assoc] using hh
  have he := is_const_of_deriv_eq_zero (fun q=>(hder q).differentiableAt) (fun q=>(hder q).deriv) t 0
  simpa [F,curve_zero,net_one] using he

theorem group_fixed (n : ι→ℕ) (v : SpinBasis n→ℂ) (hv : gauss (geomLegs n) v) :
    ∀ g : Lightlike.SU2,net n g*ᵥv=v := by
  intro g
  obtain ⟨d,t,rfl⟩ := LQG.Geometry.AxisSurjective.exists_axis_curve g
  exact flow_fixed n d v hv t

theorem direction_flux (n : ι→ℕ) (a : Axis) :
    axisFlux n (direction (index a))=Complex.I • total n a := by
  cases a <;>simp [axis_decompose,index,direction]

theorem fixed_group_gauss (n : ι→ℕ) (v : SpinBasis n→ℂ)
    (hv : ∀ g : Lightlike.SU2,net n g*ᵥv=v) : gauss (geomLegs n) v := by
  intro a
  funext s
  let d := direction (index a)
  have ht := vector_tangent n d v s
  have hc : HasDerivAt (fun t=>(net n (curve d t)*ᵥv) s) 0 0 := by
    simp_rw [hv]
    exact hasDerivAt_const _ _
  have hz := ht.unique hc
  have hs : Complex.I * ((total n a*ᵥv) s)=0 := by
    simpa only [d,direction_flux,smul_mulVec,Pi.smul_apply,smul_eq_mul] using hz
  exact (mul_eq_zero.mp hs).resolve_left Complex.I_ne_zero

theorem group_gauss_iff (n : ι→ℕ) (v : SpinBasis n→ℂ) :
    (∀ g : Lightlike.SU2,net n g*ᵥv=v) ↔ gauss (geomLegs n) v :=
      ⟨fixed_group_gauss n v,group_fixed n v⟩

#print axioms net_mul
#print axioms net_tangent
#print axioms axis_decompose
#print axioms flow_fixed
#print axioms group_gauss_iff
end
end LQG.Geometry.VertexGaugeFlow
