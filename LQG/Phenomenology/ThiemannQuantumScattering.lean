import LQG.Phenomenology.ThiemannQuantumInterface

/-! # Extension-dependent scattering phase of the TR quantization
The reflection at the interface is a disk automorphism evaluated on its
boundary. This is the ratio of the propagating wave coefficients in x,
not the volume reflection observable of the separate sLQC quantization. -/
namespace LQG.Phenomenology.ThiemannQuantum
open Complex
open scoped ComplexConjugate
noncomputable section

def reflectPhase(b k:ℝ):ℂ:=modeAmp (Real.cos b) (Real.sin b) k / conj (modeAmp (Real.cos b) (Real.sin b) k)
def highPhase(b:ℝ):ℂ:=unitParam b^2
def mob(q:ℝ)(r:ℂ):ℂ:=(r+q)/(1+(q:ℂ)*r)

theorem q_bounds {k:ℝ}(hk:0<k):0<qMode k ∧ qMode k<1:=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hk])⟩

theorem mob_den {q:ℝ}{r:ℂ}(hq:0≤q)(h1:q<1)(hr:‖r‖=1):1+(q:ℂ)*r≠0:=by
  intro e
  have f:(q:ℂ)*r= -1:=by linear_combination e
  have d:=congrArg norm f
  rw [norm_mul,norm_neg,norm_one,hr,mul_one,Complex.norm_real,Real.norm_of_nonneg hq] at d
  linarith

theorem hp_unit (b:ℝ):‖highPhase b‖=1:=by simp [highPhase,norm_pow,unitParam_norm]

theorem barrier_eq (k:ℝ):barrier k=(1-qMode k)/(1+qMode k):=by
  unfold barrier wall qMode;rw [tanh_at,show -2*(k*(Real.pi/2))= -Real.pi*k by ring]

theorem amp_split (b k:ℝ):
    modeAmp (Real.cos b) (Real.sin b) k*(1+(qMode k:ℂ))=unitParam b+(qMode k:ℂ)*conj (unitParam b):=by
  have nz:1+qMode k≠0:=by unfold qMode;positivity
  apply Complex.ext <;> simp [modeAmp,unitParam,Complex.mul_re,Complex.mul_im,barrier_eq] <;> field_simp [nz] <;> ring

theorem reflection_formula {k:ℝ}(hk:0<k)(b:ℝ):reflectPhase b k=mob (qMode k) (highPhase b):=by
  let z:=modeAmp (Real.cos b) (Real.sin b) k;let c:=unitParam b;let q:=qMode k
  have s:z*(1+(q:ℂ))=c+(q:ℂ)*conj c:=amp_split b k
  have sc:conj z*(1+(q:ℂ))=conj c+(q:ℂ)*c:=by
    simpa only [map_mul,map_add,map_one,conj_ofReal,starRingEnd_self_apply] using congrArg (conj:ℂ→ℂ) s
  have hu:c*conj c=1:=by rw [Complex.mul_conj',unitParam_norm];norm_num
  have z0:z≠0:=amp_ne_zero hk b
  have dz:conj z≠0:=by simpa using z0
  have c0:c≠0:=by intro h;rw [h] at hu;norm_num at hu
  have nq:1+(q:ℂ)≠0:=by exact_mod_cast (show 1+q≠0 by dsimp [q,qMode];positivity)
  have den:=mob_den (q_bounds hk).1.le (q_bounds hk).2 (hp_unit b)
  change 1+(q:ℂ)*c^2≠0 at den
  change z/conj z=(c^2+(q:ℂ))/(1+(q:ℂ)*c^2)
  apply (div_eq_div_iff dz den).mpr
  apply mul_left_cancel₀ (mul_ne_zero c0 nq)
  linear_combination (c*(1+q*c^2))*s - (c*(c^2+q))*sc + ((q:ℂ)^2*c^2-c^2)*hu

theorem reflection_unit {k:ℝ}(hk:0<k)(b:ℝ):‖reflectPhase b k‖=1:=by
  rw [reflectPhase,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr (amp_ne_zero hk b))]

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.reflection_formula
#print axioms LQG.Phenomenology.ThiemannQuantum.reflection_unit
