import LQG.SpinFoam.PhysicalHessianPath

/-! A gauge-fixed 44-real-direction second-variation certificate at the
actual positive-Regge 5:2 simplex. The four group velocities use one
common traceless matrix per node, and all ten CP¹ probes are independent.
The real logarithmic curvature is *summed*, not required termwise;
two mixed angular/rapidity tests per face then detect every null jet. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset Benchmark Laplace
open scoped Matrix BigOperators ComplexConjugate
noncomputable section

def sourceC(e:Face):Frame:=commonChart (frames e.1.1) (wedge e).xi (wedge e).ux
def edgeS(e:Face):ℂ:=Classical.choose (singular_pair (wedge e).nz (wedge e).ux (wedge e).uy (wedge e).saturates (wedge e).critical)
theorem edgeS_not_zero(e:Face):edgeS e≠0:=(Classical.choose_spec (singular_pair (wedge e).nz (wedge e).ux (wedge e).uy (wedge e).saturates (wedge e).critical)).1
def localS(e:Face):ℂ:=conj (edgeS e)
theorem localS_not_zero(e:Face):localS e≠0:=by simp [localS,edgeS_not_zero]
def lead (e:Face):ℕ:=spins e-1
theorem lead_succ(e:Face):lead e+1=spins e:=by unfold lead spins;split <;> decide
def frontJet(V:Tet→Mat2)(e:Face):Jet:=localVelocity (sourceC e) (V e.1.1)
def backJet(V:Tet→Mat2)(e:Face):Jet:=localVelocity (sourceC e) (V e.1.2)

def atten (V:Tet→Mat2)(w:Face→ℂ)(e:Face):ℝ:=deriv (deriv (coupledAction (lead e+1) 1 (localS e) one_ne_zero (localS_not_zero e) (frontJet V e) (backJet V e) (w e))) 0
def mixed (γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(e:Face)(η:ℂ):ℝ:=
  deriv (probePhase (lead e+1) (γ*((spins e:ℝ)/2)) 1 (localS e) (frontJet V e) (backJet V e) (w e) η) 0

theorem atten_nonpos(V:Tet→Mat2)(w:Face→ℂ)(e:Face):atten V w e≤0:=by
  unfold atten;rw [(coupled_second ..).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (add_nonneg (drop_nonneg ..) (drop_nonneg ..))

theorem vertex_null_certificate(γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(fix:V 0=0)(sl:∀i,(V i).trace=0)
   (q:(∑e,atten V w e)=0)(k:∀e,mixed γ V w e 1=0 ∧ mixed γ V w e I=0):V=0 ∧ w=0:=by
  have per(e:Face):atten V w e=0:=(Finset.sum_eq_zero_iff_of_nonpos (fun e _=>atten_nonpos V w e)).mp q _ (mem_univ _)
  have A(e:Face):(frontJet V e).c+w e=0 ∧ (backJet V e).c+w e=0 ∧ (frontJet V e).b=(backJet V e).b:=
    (wedge_hessian_null (lead e) (γ*((spins e:ℝ)/2)) one_ne_zero (localS_not_zero e) _ _ _).mp ⟨per e,k e⟩
  have glue(i j:Tet)(h:i<j):(V i-V j)*normalPair (frames i) (frames j)=normalPair (frames i) (frames j)*(V i-V j):=by
    let e:Face:=⟨(i,j),h⟩
    have L:(frontJet V e).c=(backJet V e).c:=add_right_cancel ((A e).1.trans (A e).2.1.symm)
    exact actual_null_centralizes (wedge e).nz (wedge e).ux (wedge e).uy (wedge e).saturates (wedge e).critical _ _ (A e).2.2 L
  have zero:V=0:=funext (gauge_fixed_axes V fix sl glue)
  refine ⟨zero,?_⟩;funext e
  have z:=(A e).1;rw [zero] at z;simpa [frontJet,localVelocity,readJet,conjugate] using z

#print axioms vertex_null_certificate
end
end LQG.SpinFoam.GroupHessian
