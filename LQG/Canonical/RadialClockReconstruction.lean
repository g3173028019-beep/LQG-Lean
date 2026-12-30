import LQG.Canonical.RadialClockFields
import LQG.Canonical.ClockMatterElimination
import LQG.Canonical.SphereScalar
/-! Lift *every* smooth regular-branch radial gravitational datum to
a genuine joint gravity–massless-scalar constraint datum. Π>0 and its
time-dominated branch fix Π and φ′ uniquely; a line integral constructs
the physical smooth φ, leaving its additive integration constant.
This uses radial one-dimensionality; no 3D curl-free extension is assumed. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open Filter MeasureTheory
open scoped ContDiff
@[local fun_prop] theorem smoothF (g:Fld):ContDiff ℝ ∞ g.val:=g.sm
def vol (d:Radial)(x:ℝ):ℝ:=d.A x*d.B x
def raised (d:Radial)(x:ℝ):ℝ:=(d.A x/d.B x)^2
def shiftN (d:Radial)(x:ℝ):ℝ:=D (point d x)/vol d x
theorem normalizedF (d:Radial)(x:ℝ):raised d x*(shiftN d x)^2=F (point d x):=by
  change (d.A x/d.B x)^2*(D (point d x)/(d.A x*d.B x))^2=D (point d x)^2/d.B x^4
  field_simp [(d.aPos x).ne',(d.bPos x).ne'] <;>ring
def momentum (d:Radial)(h:Patch d):Fld:=
  ⟨fun x=>vol d x*(roots d h).w x,by unfold vol;fun_prop⟩
def fieldSlope (d:Radial)(h:Patch d):Fld:=by
  have nz(x:ℝ):(roots d h).w x≠0:=by rw [(roots d h).wEq];exact (ScalarClock.value_pos (h x)).ne'
  refine ⟨fun x=> -(shiftN d x)/(roots d h).w x,?_⟩
  unfold shiftN D point vol;dsimp only
  fun_prop (disch:=intro x;first | exact nz x | exact mul_ne_zero (d.aPos x).ne' (d.bPos x).ne')
def primitive (s:Fld)(q x:ℝ):ℝ:=q+∫t in 0..x,s t
theorem primitive_deriv (s:Fld)(q x:ℝ):HasDerivAt (primitive s q) (s x) x:=
  (intervalIntegral.integral_hasDerivAt_right (s.cont.intervalIntegrable ..)
    s.cont.aestronglyMeasurable.stronglyMeasurableAtFilter s.cont.continuousAt).const_add q
def field (d:Radial)(h:Patch d)(q:ℝ):Fld:=by
  let s:=fieldSlope d h
  refine ⟨primitive s q,contDiff_infty_iff_deriv.mpr ⟨fun x=>(primitive_deriv s q x).differentiableAt,?_⟩⟩
  rw [show deriv (primitive s q)=s.val from funext (fun x=>(primitive_deriv s q x).deriv)];exact s.sm
theorem field_dx (d:Radial)(h:Patch d)(q x:ℝ):(field d h q).dx x=fieldSlope d h x:=(primitive_deriv _ _ _).deriv
theorem norm_data (d:Radial)(h:Patch d)(x:ℝ):
    let r:=(roots d h).w x;let u:=fieldSlope d h x
    ScalarClock.equations (H (point d x)) (shiftN d x) (raised d x) r u ∧ 0<r ∧ raised d x*u^2<r^2:=by
  have eq:=normalizedF d x
  have reg:ScalarClock.regular (H (point d x)) (raised d x*(shiftN d x)^2):=by rw [eq];exact h x
  have w:=ScalarClock.reconstruct _ _ _ reg; rw [eq] at w;exact w
theorem shell (d:Radial)(h:Patch d)(q x:ℝ):
    let p:=momentum d h x;let u:=(field d h q).dx x
    C (point d x)+Matter.H 1 (d.A x) (d.B x) p u 0=0 ∧D (point d x)+p*u=0 ∧
      0<p ∧ (vol d x)^2*raised d x*u^2<p^2:=by
  obtain ⟨⟨ec,ed⟩,pos,tim⟩:=norm_data d h x
  let r:=(roots d h).w x;let u:=fieldSlope d h x
  have G:C (point d x)+Matter.H 1 (d.A x) (d.B x) (vol d x*r) u 0=
    vol d x*(H (point d x)+(r^2+raised d x*u^2)/2):=by
    unfold Matter.H H vol raised;change _=d.A x*d.B x*(C (point d x)/(d.A x*d.B x)+_)
    field_simp [(d.aPos x).ne',(d.bPos x).ne'];ring
  have K:D (point d x)+vol d x*r*u=vol d x*(shiftN d x+r*u):=by
    unfold shiftN;field_simp [show vol d x≠0 from (mul_pos (d.aPos x) (d.bPos x)).ne'] <;>ring
  have vp:0<vol d x:=mul_pos (d.aPos x) (d.bPos x)
  dsimp only;rw [field_dx]
  change C (point d x)+Matter.H 1 (d.A x) (d.B x) (vol d x*r) u 0=0 ∧D (point d x)+vol d x*r*u=0 ∧
    0<vol d x*r ∧vol d x^2*raised d x*u^2<(vol d x*r)^2
  rw [G,ec,K,ed,mul_zero];refine ⟨rfl,rfl,mul_pos vp pos,?_⟩
  simpa only [mul_pow,mul_assoc] using mul_lt_mul_of_pos_left tim (sq_pos_of_pos vp)
#print axioms norm_data
#print axioms field_dx
#print axioms shell
end
end LQG.Canonical.Sphere.Clock
