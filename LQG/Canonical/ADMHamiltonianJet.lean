import LQG.Canonical.ADMDeWittDirection

/-! An actual ADM Hamiltonian derivative, metric and momentum directions kept
separate, not an ansatz for the scalar constraint. Units 16πG=1. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev H : Tensor → Tensor → V3 → ℝ := Vendor.Lightlike.Canonical.hamiltonianDensity

def weight (N:V3→ℝ) (B:Tensor) (x:V3) : M3 := N x • B x
def velocity (P:Tensor) (x:V3) := superVelocity (P x)
def slope (p b:M3) := deriv (fun s:ℝ=>kinetic (1+s • b) p) 0

theorem slope_smul (p b:M3) (m:ℝ) : slope p (m • b) = m*slope p b := by
  have h:HasDerivAt (fun s:ℝ=>s*m) m 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const m
  have h' : HasDerivAt (fun s:ℝ=>kinetic (1+s • b) p) (slope p b) (0*m) := by
    simp only [zero_mul];exact (metric_kinetic_diff p b).hasDerivAt
  simpa [slope,smul_smul,Function.comp_def,mul_comm] using (h'.comp 0 h).deriv

theorem volume_slope_exists (b:M3) : DifferentiableAt ℝ
    (fun s:ℝ=>Real.sqrt ((1+s • b).det)) 0 := by
  let Q := fun s:ℝ=>(1:M3)+s • b
  have e (i j:Coord) : Differentiable ℝ (fun s:ℝ=>Q s i j) := by
    change Differentiable ℝ (fun s:ℝ=>(1:M3) i j+s*b i j);fun_prop
  have t : Differentiable ℝ (fun s=>(Q s).det) := by simp only [Matrix.det_fin_three];fun_prop
  exact (t 0).sqrt (by simp [Q])

theorem density_jet (P B:Tensor) (hb:regular B) (x:V3) :
    HasDerivAt (fun s=>H (curve B s) P x) (slope (P x) (B x)-linearScalar B x) 0 := by
  have hR:=geometric_linearization B hb x
  have z:Vendor.Lightlike.scalarCurvature (curve B 0) x=0 := by
    have e:curve B 0=(fun _:V3=>(1:M3)) := funext (curve_zero B)
    rw [e]; exact scalarCurvature_eq_zero_of_riemann_eq_zero (fun _ _ _ _=>riemann_const _ _ _ _ _ _)
  have vol: DifferentiableAt ℝ (fun s:ℝ=>Real.sqrt (curve B s x).det) 0 := volume_slope_exists (B x)
  have hK:HasDerivAt (fun s=>kinetic (curve B s x) (P x)) (slope (P x) (B x)) 0 := (metric_kinetic_diff _ _).hasDerivAt
  simpa [H,Vendor.Lightlike.Canonical.hamiltonianDensity,kinetic_physical,z,curve_zero] using hK.fun_sub (vol.hasDerivAt.fun_mul hR)

theorem momentum_lapse (N:V3→ℝ) (P Z:Tensor) (x:V3) (hs:(P x)ᵀ=P x) :
    HasDerivAt (fun s:ℝ=>N x * H (fun _=>(1:M3)) (fun y=>P y+s • Z y) x)
      (innerTensor (weight N (velocity P) x) (Z x)) 0 := by
  have r:Vendor.Lightlike.scalarCurvature (fun _:V3=>(1:M3)) x=0 :=
    scalarCurvature_eq_zero_of_riemann_eq_zero (fun _ _ _ _=>riemann_const _ _ _ _ _ _)
  have a : innerTensor (weight N (velocity P) x) (Z x)=N x*innerTensor (superVelocity (P x)) (Z x) := by
    simp [innerTensor,weight,velocity,Finset.mul_sum,mul_assoc]
  rw [a];simpa [H,Vendor.Lightlike.Canonical.hamiltonianDensity,r,kinetic_physical] using (momentum_direction (P x) (Z x) hs).const_mul (N x)

theorem regular_weight {N:V3→ℝ} {B:Tensor} (hN:ContDiff ℝ 2 N) (hb:regular B) : regular (weight N B) :=
  fun i j=>hN.mul (hb i j)

theorem regular_velocity {P:Tensor} (hp:regular P) : regular (velocity P) := by
  intro i j
  change ContDiff ℝ 2 (fun x=>2*P x i j-(P x).trace*(1:M3) i j)
  have ht : ContDiff ℝ 2 (fun x=>(P x).trace) := ContDiff.sum (fun k _=>hp k k)
  exact (contDiff_const.mul (hp i j)).sub (ht.mul contDiff_const)

#print axioms density_jet
#print axioms momentum_lapse
end
end LQG.Canonical.ADMVariation
