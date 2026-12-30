import LQG.SpinFoam.BivalentVertex
import LQG.SpinFoam.CompactPolarMoment

/-! The normalized invariant two-leg state contributes a *dimension*, not
a dimension squared, to the contraction of two antiparallel-reference
vertices. This is one exact shared tetrahedron, not three independent face
weights or a conclusion about the complete radiative correction. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Complex MeasureTheory Edge
open scoped ComplexConjugate Matrix
noncomputable section

def axes:Directions:=![1,lift (0,1) (by norm_num [sizeSq]),1,1]
theorem bracket_axes:bracket axes=1:=by simp [bracket,axes,ray,areaDet,Edge.lift]

theorem physical_pair_axes (γ:ℝ)(D:Boundary)(c n:ℕ)(eq:localSpins D=bivalentSpins n)(u:Directions):
   jointValue γ D c u=jointValue γ D c axes*bracket u^n:=by
  obtain ⟨C,F⟩:=physical_bivalent_vertex γ D c n eq
  rw [F u,F axes,bracket_axes,one_pow,mul_one]

theorem bracket_moment (n:ℕ):
  (∫u:Directions,‖bracket u‖^(2*n) ∂Ω)=1/((n:ℝ)+1):=by
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>SU2) (1:Fin 4)
  let f (y:SU2×(Fin 3→SU2)):=‖areaDet (ray (y.2 0)) (ray y.1)‖^(2*n)
  have P:=measurePreserving_piFinSuccAbove (fun _:Fin 4=>H) (1:Fin 4)
  have iF:Continuous f:=by
    have v:Continuous (fun y:SU2×(Fin 3→SU2)=>ray (y.2 0)):=ray_cont.comp ((continuous_apply 0).comp continuous_snd)
    have w:Continuous (fun y:SU2×(Fin 3→SU2)=>ray y.1):=ray_cont.comp continuous_fst
    exact (((v.fst.mul w.snd).sub (v.snd.mul w.fst)).norm).pow _
  have aveP(h:Fin 3→SU2):(∫g:SU2,f (g,h) ∂H)=1/((n:ℝ)+1):=by
    simpa only [f,polarMoment,antipode_bracket] using polar_even_moment n ((sizeSq_antipode _).trans (ray_unit (h 0)))
  calc
    _ = ∫u:Directions,f (E u) ∂Ω:=by rfl
    _ = ∫y:SU2×(Fin 3→SU2),f y ∂H.prod (Measure.pi (fun _:Fin 3=>H)):=P.integral_comp E.measurableEmbedding _
    _ = _ :=by rw [integral_prod_symm _ (iF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))];simp_rw [aveP];simp

theorem bivalent_sew (γ:ℝ)(A B:Boundary)(ca cb n:ℕ)(a:localSpins A=bivalentSpins n)(b:localSpins B=bivalentSpins n):
    sew γ A B ca cb (a.trans b.symm)=((n:ℂ)+1)*conj (jointValue γ A ca axes)*jointValue γ B cb axes:=by
  let F:=jointValue γ A ca axes;let G:=jointValue γ B cb axes
  have W:weights (bivalentSpins n)=((n:ℂ)+1)^2:=by
    rw [weights,Fin.prod_univ_four];change ((n:ℂ)+1)*(n+1)*(0+1)*(0+1)=_;ring
  have pt(u:Directions):conj (jointValue γ A ca u)*jointValue γ B cb u=(conj F*G)*((‖bracket u‖^(2*n):ℝ):ℂ):=by
    rw [physical_pair_axes _ _ _ _ a u,physical_pair_axes _ _ _ _ b u,map_mul]
    have sq:conj (bracket u^n)*(bracket u^n)=↑(‖bracket u‖^(2*n)):=by
      rw [conj_mul',norm_pow,←ofReal_pow,←pow_mul,mul_comm n 2]
    change conj F * conj (bracket u ^ n) * (G*bracket u ^ n)=_
    rw [←sq];ring
  simp_rw [sew,pt,integral_const_mul,integral_complex_ofReal,bracket_moment]
  rw [a,W];push_cast
  change ((n:ℂ)+1)^2*(conj F*G*(1/((n:ℂ)+1)))=((n:ℂ)+1)*conj F*G
  field_simp

#print axioms bracket_moment
#print axioms bivalent_sew
end
end LQG.SpinFoam.Magnetic
