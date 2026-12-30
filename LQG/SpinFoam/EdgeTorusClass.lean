import LQG.SpinFoam.VertexNodeGauge
import LQG.SpinFoam.GeometricFace
import LQG.Kinematics.SpinLoopCharacters
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Genuine SU₂ class reduction, including repeated eigenvalues ±1. One
eigen-ray of the actual matrix determines a determinant-one spin frame;
unitarity fixes its orthogonal complement. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex Matrix Finset
open scoped ComplexConjugate Matrix
noncomputable section

theorem compact_eigen (g : SU2) : ∃ z : Spinor, ∃ mu:ℂ,sizeSq z=1 ∧ act g.val z=scale mu z := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.val.trace^2-4*g.val.det) (by decide : 0<2)
  let mu := (g.val.trace+b)/2
  have hc : mu^2-g.val.trace*mu+g.val.det=0 := by unfold mu;linear_combination (1/4:ℂ)*hb
  obtain ⟨a,ha,he⟩ := eigen_of_characteristic _ _ hc
  refine ⟨unitRay a,mu,unitRay_norm ha,?_⟩
  unfold unitRay
  rw [act_scale,he];apply Prod.ext <;>simp [scale] <;>ring

theorem torus_of_first (q : SU2) {mu:ℂ} (hq : ray q=(mu,0)) :
    ∃ hmu : mu*star mu=1,q=Lightlike.SU2.torus mu hmu := by
  have h0 : q.val 0 0=mu := congrArg Prod.fst hq
  have h1 : q.val 1 0=0 := congrArg Prod.snd hq
  have hu : q.valᴴ*q.val=1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup q.property)
  have ha:=congrArg (fun A:Mat2 => A 0 0) hu
  have hz:=congrArg (fun A:Mat2 => A 0 1) hu
  simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1,Matrix.conjTranspose_apply] at ha hz
  change conj mu * mu=1 at ha
  have hn : mu≠0 := by intro hn;rw [hn,mul_zero] at ha;exact zero_ne_one ha
  have h01 : q.val 0 1=0 := hz.resolve_left hn
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp q.property).2
  simp only [det_fin_two,h0,h1,mul_zero,sub_zero] at hd
  have hl : mu*star mu=1 := by simpa only [Complex.star_def,mul_comm] using ha
  have h11 : q.val 1 1=star mu := by rw [Complex.star_def];linear_combination (conj mu)*hd-(q.val 1 1)*ha
  refine ⟨hl,Subtype.ext ?_⟩
  ext i j;fin_cases i <;>fin_cases j <;> simp [Lightlike.SU2.torus,h0,h01,h1,h11,diagonal_apply]

theorem conjugate_torus (g : SU2) : ∃ h : SU2, ∃ z : ℂ, ∃ hz:z*star z=1,g=h*(Lightlike.SU2.torus z hz)*h⁻¹ := by
  obtain ⟨z,mu,z1,he⟩ := compact_eigen g
  let h:=lift z z1
  have hhz : ray h=z := ray_lift _ _
  have hr : ray (h⁻¹*g*h)=(mu,0) := by
    rw [mul_assoc,ray_mul,ray_mul,hhz,he,act_scale,←hhz,←ray_mul,inv_mul_cancel]
    simp [ray,scale]
  obtain ⟨hmu,hh⟩ := torus_of_first _ hr
  exact ⟨h,mu,hmu,by rw [←hh];group⟩

#print axioms conjugate_torus
end
end LQG.SpinFoam.Edge
