import Std.Tactic

/-! Finite endpoint-flux algebra of genuine zero solutions of the
volume-coupled exponential FLRW constraint. The half-line wave
operators and self-adjoint extension argument are in the companion. -/
namespace LQG.Phenomenology.ExponentialRelationalFlux
open Lean.Grind
variable {R I : Type} [CommRing R]

/-- A finite set of observed, flux-normalized volume channels. -/
def dot (s : List I) (x y : I → R) : R :=
  match s with
  | [] => 0
  | i::s => x i*y i+dot s x y

def moved (x v : I → R) (coeff : R) : I → R :=
  fun i => x i-coeff*v i

theorem dot_symm (ids : List I) (x y : I → R) :
    dot ids x y=dot ids y x := by
  induction ids with
  | nil => rfl
  | cons i s ih => simp only [dot,ih]; grind

/-- Both endpoint polarizations are tested against the same volume
projections; the finite rank-one reflection is not a truncation
of the Hamiltonian, only a specified asymptotic boundary condition. -/
theorem dot_moved (ids : List I) (x y v : I → R) (a b : R) :
    dot ids (moved x v a) (moved y v b) =
      dot ids x y-a*dot ids v y-b*dot ids x v+a*b*dot ids v v := by
  induction ids with
  | nil => simp [dot] <;> grind
  | cons i s ih => simp only [dot,ih,moved] <;> grind

/-- Real Householder preserves the actual normalized-channel flux for
*every* input pair, not only the prescribed incident one. -/
theorem reflection_isometry (ids : List I) (x y v : I → R) (t : R)
    (hn : t*dot ids v v=2) :
    dot ids (moved x v (t*dot ids v x)) (moved y v (t*dot ids v y)) =
      dot ids x y := by
  rw [dot_moved]
  have hs := dot_symm ids x v
  grind

/-- Repeating the real rank-one reflection recovers the unreflected
component, so it is onto as well as flux preserving. The new
v-polarization is l−t l ||v||² for initial polarization l. -/
theorem reflection_involutive (v2 t l x v : R) (hn : t*v2=2) :
    (x-t*l*v)-t*(l-t*l*v2)*v=x := by grind

/-- Construct the boundary reflection sending a real unit incoming
volume column e to the desired outgoing flux profile y. v=e−y,
and the scale t is the inverse of 1−<e,y>. -/
theorem prescribed_column (ids : List I) (e y : I → R) (t : R)
    (hn : t*dot ids (fun i => e i-y i) e=1) :
    moved e (fun i => e i-y i) (t*dot ids (fun i => e i-y i) e)=y := by
  funext i
  simp only [moved,hn]
  grind

/-- Cleared positive volume normalization: flux p costs frequency
times p in the Cauchy energy, not frequency squared times p. -/
theorem incident_energy_cost (w amp p : R) (hp : w*amp^2=p) :
    w^2*amp^2=w*p := by grind

/-- In a frequency component, the two half-wave projections use
both the intrinsic volume reading and its scalar Cauchy derivative.
The derivative here is divided by i times its own frequency. -/
theorem two_amplitude_readings (u v p m : R) (hu : u=p+m)
    (hv : v=p-m) : u+v=2*p ∧ u-v=2*m := by grind

end LQG.Phenomenology.ExponentialRelationalFlux
