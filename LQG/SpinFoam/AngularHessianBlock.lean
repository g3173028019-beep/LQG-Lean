import LQG.SpinFoam.HessianBasisMatrix

/-! The actual 20-real-direction CP¹ Hessian block has strictly negative
real diagonal on every nonzero real probe. It is invertible even after
complexification. The estimate is verified for the same full saddle and
the same complex action as its mixed group/projective rows. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Finset Matrix Module Benchmark
open scoped Topology BigOperators
noncomputable section
abbrev GroupDom:=Fin 4 → Triple
abbrev SpinDom:=Face → ℂ
def spinIn:SpinDom→L[ℝ] LieDomain:=ContinuousLinearMap.inr ℝ GroupDom SpinDom
def spinH(γ:ℝ):SpinDom→L[ℝ] SpinDom→L[ℝ] ℂ:=(hessian (vertexLog γ)).bilinearComp spinIn spinIn

theorem block_dimensions:finrank ℝ GroupDom=24 ∧ finrank ℝ SpinDom=20 ∧ finrank ℝ LieDomain=44:=by
  have G:finrank ℝ GroupDom=24:=by norm_num [GroupDom,Triple,finrank_pi_fintype,Complex.finrank_real_complex]
  have P:finrank ℝ SpinDom=20:=by norm_num [SpinDom,finrank_pi_fintype,Complex.finrank_real_complex,face_count]
  exact ⟨G,P,by change finrank ℝ (GroupDom × SpinDom)=44;rw [finrank_prod,G,P]⟩

theorem zero_group_spin(w:SpinDom):velocity (spinIn w)=0:=by
  funext i
  refine Fin.cases (velocity_fixed _) (fun j=>?_) i
  ext a b;fin_cases a <;>fin_cases b <;>simp [velocity,lie,readTriple,node,spinIn]
theorem pure_spin_nonpositive(γ:ℝ)(w:SpinDom):(spinH γ w w).re≤0:=vertex_hessian_nonpositive γ (spinIn w)
theorem pure_spin_detect(γ:ℝ)(w:SpinDom)(h:(spinH γ w w).re=0):w=0:=by
  change (hessian (vertexLog γ) (spinIn w) (spinIn w)).re=0 at h
  rw [vertex_attenuation,zero_group_spin] at h
  change (∑e,physicalAtten 0 w e)=0 at h
  have tr:∀i:Tet,((0:Tet→Mat2) i).trace=0:=by simp
  simp only [fun e=>attenuation_row 0 w e tr] at h
  have per:∀e,atten 0 w e=0:=fun e=>(sum_eq_zero_iff_of_nonpos (fun e _=>atten_nonpos 0 w e)).mp h e (mem_univ e)
  funext e
  have z:=((real_null (n:=lead e+1) (Nat.zero_lt_succ _) one_ne_zero (localS_not_zero e) (frontJet 0 e) (backJet 0 e) (w e)).mp (per e)).1
  simpa [frontJet,localVelocity,readJet,conjugate] using z

theorem spin_block_unit{ι:Type*}[Fintype ι][DecidableEq ι](γ:ℝ)(b:Basis ι ℝ SpinDom):IsUnit (hessMatrix (spinH γ) b):=by
  apply hessMatrix_isUnit
  apply complexified_radical (spinH γ) (fun x y=>(vertex_log_smooth γ).isSymmSndFDerivAt (by simp) (spinIn x) (spinIn y)) (pure_spin_nonpositive γ)
  exact fun x hx _=>pure_spin_detect γ x hx

#print axioms block_dimensions
#print axioms pure_spin_detect
#print axioms spin_block_unit
end
end LQG.SpinFoam.GroupHessian
