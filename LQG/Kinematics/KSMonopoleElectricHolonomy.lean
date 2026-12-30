import Std.Tactic

/-! Finite projected Maxwell-translation algebra and the actual
lowest nontrivial magnetic angular doublet on a spherical shell. -/
namespace LQG.Kinematics.KS.MonopoleElectricHolonomy
open Lean.Grind

structure M (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

variable {R : Type} [CommRing R]

def times (p q : M R) : M R :=
  ⟨p.a*q.a+p.b*q.c, p.a*q.b+p.b*q.d,
   p.c*q.a+p.d*q.c, p.c*q.b+p.d*q.d⟩
def diff (p q : M R) : M R := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def bracket (p q : M R) : M R := diff (times p q) (times q p)
def tr (p : M R) := p.a+p.d

/-- The filled doublet sees zero trace curvature, even though its
individual members see a non-scalar operator. -/
theorem trace_bracket (p q : M R) : tr (bracket p q)=0 := by
  simp only [tr,bracket,diff,times]
  grind only

/-- Entry of P(h(1-P)g-g(1-P)h)P when the *uncompressed*
multiplication operators commute. There is a minus sign. -/
theorem intermediate_hole (hg gh hpg gph : R) (hcomm : hg=gh) :
    (hg-hpg)-(gh-gph)=gph-hpg := by rw [hcomm]; grind

/-- Homogeneous charge two: T(n_x)=sigma_x/3 and T(n_z)=sigma_z/3.
These are the actual sphere integrals of lowest-level projectors. -/
def tx : M Rat := ⟨0,1/3,1/3,0⟩
def tz : M Rat := ⟨1/3,0,0,-1/3⟩
def zxcurl : M Rat := bracket tx tz

/-- Curvature in the physical Coulomb-scalar (z,x) directions.
The sign of a transported loop reverses with its orientation. -/
theorem magnetic_doublet_curvature :
    zxcurl=⟨0,-2/9,2/9,0⟩ := by decide +kernel

theorem magnetic_doublet_square :
    times zxcurl zxcurl=⟨-4/81,0,0,-4/81⟩ := by decide +kernel

/-- Linear response magnitude of the physical sigma_x readout on
spin-up acted on by this oriented infinitesimal rectangle. -/
theorem angular_dipole_readout :
    zxcurl.c+zxcurl.c=(4/9:Rat) := by decide +kernel

end LQG.Kinematics.KS.MonopoleElectricHolonomy
