import LQG.SpinFoam.VertexHessianRows

/-! Non-degeneracy of the *full complexified Hessian* of the actual
gauge-fixed Lorentzian coherent 5:2 simplex at its positive Regge saddle.
A putative complex null vector is a pair of real chart velocities; the
semidefinite real part and Hessian symmetry force both velocities into
the physical tangent null test. This is local, not a stationary-phase
remainder bound on the noncompact group domain. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter Finset Benchmark
open scoped Topology BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem semidefinite_row (H:E→L[ℝ] E→L[ℝ] ℂ)(sym:∀x y,H x y=H y x)(nonpos:∀x,(H x x).re≤0){x:E}
    (z:(H x x).re=0)(y:E):(H x y).re=0:=by
  by_contra bad
  let t:ℝ:=(1-(H y y).re)/(2*(H x y).re)
  have cancel:2*t*(H x y).re=1-(H y y).re:=by dsimp [t];field_simp
  have h:=nonpos (t • x+y)
  have ev(u:E):((t • H x+H y) u)=t • (H x u)+H y u:=rfl
  simp only [map_add,map_smul,ev,Complex.add_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sym y x,z,mul_zero,zero_add] at h
  nlinarith

theorem complexified_radical (H:E→L[ℝ] E→L[ℝ] ℂ)(sym:∀x y,H x y=H y x)(nonpos:∀x,(H x x).re≤0)
  (detect:∀x,(H x x).re=0→(∀u,(H x u).im=0)→x=0)(x y:E)
  (radical:∀u,H x u+I*H y u=0):x=0 ∧ y=0:=by
  have re(u:E):(H x u).re=(H y u).im:=by
    have a:=congrArg Complex.re (radical u);simp only [add_re,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,zero_re] at a;linarith
  have im(u:E):(H x u).im=-(H y u).re:=by
    have a:=congrArg Complex.im (radical u);simp only [add_im,mul_im,I_re,I_im,zero_mul,one_mul,zero_add,zero_im] at a;linarith
  have u:=(re x);rw [sym y x] at u
  have zz:(H x x).re=0 ∧ (H y y).re=0:=by constructor <;>linarith [nonpos x,nonpos y,im y]
  have rx:=semidefinite_row H sym nonpos zz.1
  have ry:=semidefinite_row H sym nonpos zz.2
  exact ⟨detect x zz.1 (fun u=>by rw [im,ry,neg_zero]),detect y zz.2 (fun u=>by rw [←re,rx])⟩

theorem vertex_hessian_nonpositive(γ:ℝ)(x:LieDomain):(hessian (vertexLog γ) x x).re≤0:=by
  rw [vertex_attenuation];exact sum_nonpos (fun e _=>by rw [attenuation_row _ _ _ (velocity_trace x)];exact atten_nonpos ..)

theorem positive_regge_hessian_nondegenerate(γ:ℝ)(x y:LieDomain)
    (null:∀u:LieDomain,hessian (vertexLog γ) x u+I*hessian (vertexLog γ) y u=0):x=0 ∧ y=0:=by
  apply complexified_radical (hessian (vertexLog γ)) (fun a b=>(vertex_log_smooth γ).isSymmSndFDerivAt (by simp) a b) (vertex_hessian_nonpositive γ) _ x y null
  intro v attenuation angular
  rw [vertex_attenuation] at attenuation
  have probe(e:Face)(z:ℂ):physicalMixed γ (velocity v) v.2 e z=0:=by rw [←vertex_phase_row];exact angular _
  obtain ⟨v0,w0⟩:=global_tangent_kernel γ (velocity v) v.2 (velocity_fixed v) (velocity_trace v) attenuation (fun e=>⟨probe e 1,probe e I⟩)
  exact velocity_detects v v0 w0

#print axioms semidefinite_row
#print axioms positive_regge_hessian_nondegenerate
end
end LQG.SpinFoam.GroupHessian
