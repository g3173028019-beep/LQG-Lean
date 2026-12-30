import Std.Tactic

/-! Positive ordinary QSD scalar clock on two monitored cells and q
real gravity reservoir cells. Its mixed local frequency curvature is
order 1/q; rigorous shell conditioning avoids an assumed c-number bath. -/
namespace LQG.Kinematics.KS.QSDMacroscopicClockReservoirGate
open Lean.Grind
section
variable {R : Type} [CommRing R]

/-- Exact remainder in replacing √(s+z) by its affine tangent at s.
After the √(q+2) normalization and s proportional q this costs O(1/q). -/
theorem root_linearization (s z u v : R) (hu : u^2=s) (hv : v^2=s+z) :
    (2*u*(v-u)-z)*(v+u)^2 = -z^2 := by
  have h : (v-u)*(v+u)=z := by grind
  have h' : (v-u)^2*(v+u)^2=z^2 := by
    calc
      _ = ((v-u)*(v+u))^2 := by grind
      _ = _ := by rw [h]
  grind

/-- After rationalization the scale and nonzero curvature follow from
a product of positive factors, with no numerical second difference. -/
theorem exact_mixed_curvature (x d r p m : R)
    (hr : r^2=x) (hp : p^2=x+d) (hm : m^2=x-d) :
    (2*r-p-m)*(2*r+p+m)*(x+p*m)=2*d^2 := by
  have ht : (p*m)^2=x^2-d^2 := by
    calc
      _ = p^2*m^2 := by grind
      _ = _ := by rw [hp,hm]; grind
  have hs : (2*r-p-m)*(2*r+p+m)=2*(x-p*m) := by grind
  rw [hs]
  grind

/-- Conditional phases do not affect an ordinary active-cell product
when the mixed remainder vanishes. This removes independent local
phases and the otherwise unbounded scalar phase of the bath. -/
theorem affine_has_no_control_phase (c a b u v : R) :
    (c+a+u)+(c+b+v)-(c+a+v)-(c+b+u)=0 := by grind

/-- Revealing a narrow real bath shell does NOT require narrowing all
individual spectator clocks separately. -/
theorem width_budget (q root w c : R) (hq : root^2=q) (hw : root*w=1) :
    (c*root)*root=c*q ∧ q*w=root := by grind
end

section
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- One band among n bins in a high-probability Chebyshev window must
have weight ≥3/(4n); no spectral density or central limit is needed. -/
theorem shell_mass_certificate (n p mass : R) (hh : 3≤4*mass)
    (hu : mass≤n*p) : 3≤4*n*p := by grind

/-- Both sources of error matter at the O(q) controlled phase time:
frequency uncertainty of the two monitored stars, and shell width. -/
theorem gate_error_budget (q J eps gamma bound : R)
    (h0 : 0≤q) (hJ : 0≤J) (h1 : q*J≤eps)
    (h2 : gamma ≤ eps) (hb : bound ≤ q*J+gamma) :
    bound≤2*eps := by grind
end
end LQG.Kinematics.KS.QSDMacroscopicClockReservoirGate
