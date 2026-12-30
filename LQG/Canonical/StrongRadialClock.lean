import LQG.Canonical.RadialClockAction
/-! The radial scalar-clock Hamiltonian is strongly Abelian: a true
directional derivative of its compact smearing along the *other
Hamiltonian's canonical vector field* vanishes. No Einstein, original
momentum, matter, or clock constraint is imposed. Surface terms are
explicit when tests are not compact. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open MeasureTheory
open scoped ContDiff
@[local fun_prop] theorem smooth_field' (f:Fld):ContDiff ℝ ∞ f.val:=f.sm
def flow (j:J)(M:Fld):Var:=
  ⟨⟨fun x=> -gp j M x,by unfold gp;fun_prop⟩,⟨fun x=> -gk j M x,by unfold gk;fun_prop⟩,
    ⟨ga j M,by unfold ga;fun_prop⟩,⟨gb j M,by unfold gb;fun_prop⟩⟩
theorem pairing (j:J)(N M:Fld)(x:ℝ):weak j N (flow j M) x=pb j N M x:=by
  simp only [weak,flow,pb];ring
theorem directional (d:Radial)(h:Patch d)(N M:Fld)(lo hi:ℝ):
    let j:=clockJet d h;let V:=flow j M
    HasDerivAt (action d V N lo hi)
      (current j N M hi-current j N M lo+surface j N V hi-surface j N V lo) 0:=by
  dsimp only
  have e:=actual_variation d h (flow (clockJet d h) M) N lo hi
  simp_rw [pairing,boundary_only] at e;exact e
theorem strong (d:Radial)(h:Patch d)(N M:Fld)(lo hi:ℝ)
    (nl:N lo=0)(nd:N.dx lo=0)(nh:N hi=0)(nhd:N.dx hi=0):
    HasDerivAt (action d (flow (clockJet d h) M) N lo hi) 0 0:=by
  have e:=directional d h N M lo hi
  simpa [current,W,surface,nl,nd,nh,nhd] using e
#print axioms directional
#print axioms strong
end
end LQG.Canonical.Sphere.Clock
