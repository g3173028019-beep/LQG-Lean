import LQG.Phenomenology.ThiemannQuantumNormalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Actual positive-energy interface modes of the TR quantization of flat LQC
Assanioussi et al., arXiv:1906.05315v1 (37), (43)–(45). Parameterize
the derivative condition *projectively*, so a vertical derivative ratio
is not accidentally discarded. The interior is evanescent and the
exterior propagating. These are generalized modes, not Hilbert vectors. -/
namespace LQG.Phenomenology.ThiemannQuantum
open Real Complex
open scoped ComplexConjugate
noncomputable section

def wall:ℝ:=Real.pi/2
def barrier(k:ℝ):ℝ:=Real.tanh (k*wall)
def outer(u v k x:ℝ):ℝ:=u*Real.cos (k*(x-wall))-v*barrier k*Real.sin (k*(x-wall))
def outerSlope(u v k x:ℝ):ℝ:= -u*k*Real.sin (k*(x-wall))-v*barrier k*k*Real.cos (k*(x-wall))
def inner(u k x:ℝ):ℝ:=u/Real.cosh (k*wall)*Real.cosh (k*x)
def innerSlope(u k x:ℝ):ℝ:=u/Real.cosh (k*wall)*k*Real.sinh (k*x)
def modeAmp(u v k:ℝ):ℂ:=⟨u,v*barrier k⟩
def unitParam(b:ℝ):ℂ:=⟨Real.cos b,Real.sin b⟩

theorem douter (u v k x:ℝ):HasDerivAt (outer u v k) (outerSlope u v k x) x:=by
  have d:HasDerivAt (fun y:ℝ=>k*(y-wall)) k x:=by simpa using (((hasDerivAt_id x).sub_const wall).const_mul k)
  convert ((d.cos.const_mul u).sub (d.sin.const_mul (v*barrier k))) using 1 <;> first | rfl | (funext y; dsimp [outer,outerSlope]; ring) | (dsimp [outer,outerSlope]; ring)

theorem ddouter (u v k x:ℝ):HasDerivAt (outerSlope u v k) (-(k^2)*outer u v k x) x:=by
  have d:HasDerivAt (fun y:ℝ=>k*(y-wall)) k x:=by simpa using (((hasDerivAt_id x).sub_const wall).const_mul k)
  convert ((d.sin.const_mul (-u*k)).sub (d.cos.const_mul (v*barrier k*k))) using 1 <;> first | rfl | (funext y; dsimp [outer,outerSlope]; ring) | (dsimp [outer,outerSlope]; ring)

theorem dinner (u k x:ℝ):HasDerivAt (inner u k) (innerSlope u k x) x:=by
  have d:HasDerivAt (fun y:ℝ=>k*y) k x:=by simpa using ((hasDerivAt_id x).const_mul k)
  convert d.cosh.const_mul (u/Real.cosh (k*wall)) using 1 <;> first | rfl | (funext y; dsimp [inner,innerSlope]; ring) | (dsimp [inner,innerSlope]; ring)

theorem ddinner (u k x:ℝ):HasDerivAt (innerSlope u k) (k^2*inner u k x) x:=by
  have d:HasDerivAt (fun y:ℝ=>k*y) k x:=by simpa using ((hasDerivAt_id x).const_mul k)
  convert d.sinh.const_mul (u/Real.cosh (k*wall)*k) using 1 <;> first | rfl | (funext y; dsimp [inner,innerSlope]; ring) | (dsimp [inner,innerSlope]; ring)

/-- Continuity and the homogeneous derivative relation, even at u=0. -/
theorem matching (u v k:ℝ):outer u v k wall=inner u k wall ∧
    u*deriv (outer u v k) wall + v*deriv (inner u k) wall=0:=by
  constructor
  · simp [outer,inner,(Real.cosh_pos (k*wall)).ne']
  · rw [(douter ..).deriv,(dinner ..).deriv]
    simp [outerSlope,innerSlope,barrier,Real.tanh_eq_sinh_div_cosh];ring

theorem amp_ne_zero {k:ℝ}(hk:0<k)(b:ℝ):modeAmp (Real.cos b) (Real.sin b) k≠0:=by
  have h:0<barrier k:=by rw [barrier,Real.tanh_eq_sinh_div_cosh];exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk (by unfold wall;positivity))) (Real.cosh_pos _)
  intro bad
  have r:=congrArg Complex.re bad;have i:=congrArg Complex.im bad
  change Real.cos b=0 at r;change Real.sin b*barrier k=0 at i
  have s:Real.sin b=0:=(mul_eq_zero.mp i).resolve_right h.ne'
  have z:=Real.sin_sq_add_cos_sq b;rw [s,r] at z;norm_num at z

theorem unitParam_norm (b:ℝ):‖unitParam b‖=1:=by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply];change Real.cos b*Real.cos b+Real.sin b*Real.sin b=1^2
  nlinarith [Real.sin_sq_add_cos_sq b]

/-- Exterior standing wave decomposed into the actual opposite plane waves;
the complex coefficient, including its phase, is preserved. -/
theorem exterior_planes (u v k x:ℝ): let z:=modeAmp u v k
    (outer u v k x:ℂ)=(z*Complex.exp ((k*(x-wall):ℝ)*I)+
      conj z*Complex.exp (-((k*(x-wall):ℝ):ℂ)*I))/2:=by
  dsimp only
  rw [show -((k*(x-wall):ℝ):ℂ)=((-(k*(x-wall)):ℝ):ℂ) by push_cast;rfl,
      Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [outer,modeAmp,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.matching
#print axioms LQG.Phenomenology.ThiemannQuantum.exterior_planes
