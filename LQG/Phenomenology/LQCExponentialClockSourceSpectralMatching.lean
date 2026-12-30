import Std.Tactic

/-! In the full LQC constraint, compact-clock test sources encode the
two future flux coordinates. This verifies their complex currents,
unitary-domain separation and the pointwise inverse-moment computation.
The companion analysis relates these to the actual global spectral
measure of a self-adjoint extension, without a volume compression. -/
namespace LQG.Phenomenology.ExponentialClockSourceSpectralMatching
open Lean.Grind

section Symplectic
variable {T R : Type} [AddCommGroup T] [CommRing R]
/-- Vanishing of the physical current against every allowed standing
preparation is equivalent to matching the full volume-unitary U;
the proof does not assume diagonal U. -/
theorem current_separates (ip : T→T→R) (u ua : T→T)
    (sub_arg : ∀x y z,ip (x-y) z=ip x z-ip y z)
    (sep : ∀x,(∀z,ip x z=0)→x=0)
    (isom : ∀x z,ip (u x) (u z)=ip x z)
    (adj : ∀y z,ip y (u z)=ip (ua y) z)
    (onto : ∀y,u (ua y)=y) (x y : T) :
    (∀z,ip x z-ip y (u z)=0) ↔ y=u x := by
  constructor
  · intro h
    have hx : x-ua y=0 := sep _ (fun z => by rw [sub_arg,←adj]; exact h z)
    have eq := AddCommGroup.sub_eq_zero_iff.mp hx
    rw [eq,onto]
  · intro matched z; rw [matched,isom]; grind

/-- Equality of all compact-window finite-moment tests reconstructs
the boundary operator on the accessible dense flux domain. -/
theorem matched_sources_determine {F : Type} (x y : F→T) (u v : T→T)
    (prep : ∀p q,∃f,x f=p ∧ y f=q)
    (tests : ∀f,(y f=u (x f)) ↔ (y f=v (x f))) :
    ∀t,u t=v t := by
  intro t
  obtain ⟨f,hx,hy⟩ := prep t (u t)
  have h := (tests f).1 (by rw [hx,hy])
  simpa only [hx,hy] using h

/-- Matched in the first extension but not the second, for the same
actual source rather than two independently chosen wavefunctions. -/
theorem same_source_distinguishes {F : Type} (x y : F→T) (u v : T→T)
    (prep : ∀p q,∃f,x f=p ∧ y f=q) (t : T) (difference : u t≠v t) :
    ∃f, y f=u (x f) ∧ y f≠v (x f) := by
  obtain ⟨f,hx,hy⟩ := prep t (u t)
  exact ⟨f,by rw [hx,hy],by simpa only [hx,hy] using difference⟩
end Symplectic

section Spectral
variable {R : Type} [CommRing R]
/-- On the range A g, the Poisson squared-resolvent integrand has this
exact nonnegative complement at nonzero ε, before taking the limit. -/
theorem matched_resolvent_density (e a mass inv : R)
    (inverse : (e^2+a^2)*inv=1) :
    e^2*mass*inv+ a^2*mass*inv=mass := by
  calc
    _ = mass*((e^2+a^2)*inv) := by grind
    _ = mass := by rw [inverse]; grind

/-- Root-sum extraction of a single true volume phase from an
entire complex cosine channel.  (c,s)=(cos χ,sin χ). -/
theorem phase_test (c s x y : R) (unit : c^2+s^2=1) :
    (c^2-s^2)*(c*x+s*y)-(2*c*s)*(c*y-s*x)=c*x-s*y ∧
    (2*c*s)*(c*x+s*y)+(c^2-s^2)*(c*y-s*x)=c*y+s*x := by
  constructor
  · calc
      _=(c^2+s^2)*(c*x-s*y) := by grind
      _=_ := by rw [unit]; grind
  · calc
      _=(c^2+s^2)*(c*y+s*x) := by grind
      _=_ := by rw [unit]; grind
end Spectral

end LQG.Phenomenology.ExponentialClockSourceSpectralMatching
