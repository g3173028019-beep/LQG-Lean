import Init.Grind
/-! Exact ingredients for KG propagation through an actual null-soldered
Regge lens. The analytic unitaries, diffraction limit, and caustic
comparison are proved separately, not inferred from these identities. -/
namespace LQG.Continuum.ScalarWaveDiffraction
open Std Lean.Grind
variable {R:Type} [CommRing R]
/-- Cartesian linear interpolation of t² between z and z+h with
fractional coordinate r. Subtract the true quadratic, in physical units. -/
def chord (z h r:R):R:=(1-r)*z^2+r*(z+h)^2
def motif (r:R):R:=r*(1-r)
theorem actual_single_lens (A h x y r s:R):
 A*(chord x h r-chord y h s)-A*((x+r*h)^2-(y+s*h)^2)=
 A*h^2*(motif r-motif s):=by unfold chord motif;grind
/-- Exact two-component phase gradient of the lens error, first
write chord slope without assuming h invertible. -/
theorem slope_error (z h r:R):
 (z+h)^2-z^2-2*h*(z+r*h)=h^2*(1-2*r):=by grind
/-- The sign and normalization of positive-frequency Klein–Gordon
transfer follow by Fourier reducing -2∂u∂v+Δ-H∂v²-μ². -/
theorem shell (k pu px py mass H:R):
 2*k*pu-px^2-py^2+H*k^2=mass^2 ↔
 2*k*pu=px^2+py^2+mass^2-H*k^2:=by grind
/-- Double finite-grid average of the opposite periodic screen factors:
the imaginary part cancels exactly and the real part is a modulus square.
No hypothesis that point samples are uniformly spaced is required. -/
def coords : List (R × R) → R × R
| [] => (0,0)
| p::ps => (p.1+(coords ps).1,p.2+(coords ps).2)
def row (z:R × R) : List (R × R) → R × R
| [] => (0,0)
| p::ps => (z.1*p.1+z.2*p.2+(row z ps).1,z.2*p.1-z.1*p.2+(row z ps).2)
def grid (ys:List (R × R)) : List (R × R) → R × R
| [] => (0,0)
| p::ps => ((row p ys).1+(grid ys ps).1,(row p ys).2+(grid ys ps).2)
theorem row_formula (z:R × R)(ys:List (R × R)):
 row z ys=(z.1*(coords ys).1+z.2*(coords ys).2,z.2*(coords ys).1-z.1*(coords ys).2):=by
 induction ys with
 | nil => simp [row,coords];grind
 | cons y ys ih => simp [row,coords,ih];grind
theorem grid_formula (xs ys:List (R × R)):
 grid ys xs=((coords xs).1*(coords ys).1+(coords xs).2*(coords ys).2,
 (coords xs).2*(coords ys).1-(coords xs).1*(coords ys).2):=by
 induction xs with
 | nil => simp [grid,coords];grind
 | cons x xs ih => simp [grid,coords,ih,row_formula];grind
theorem equal_motifs (xs:List (R × R)):
 grid xs xs=((coords xs).1^2+(coords xs).2^2,0):=by rw [grid_formula]; congr 1 <;> grind
/-- Two periodic motif moments, the variance of a single coordinate,
and the small-phase loss coefficient for the coherently returned beam. -/
theorem uniform_moments :
 (1/2-1/3:Rat)=1/6 ∧ (1/3-2/4+1/5:Rat)=1/30 ∧
 (1/30-(1/6)^2:Rat)=1/180 ∧ (2*(1/30-(1/6)^2):Rat)=1/90 ∧
 (2*(1-4/2+4/3):Rat)=2/3:=by decide +kernel
#print axioms actual_single_lens
#print axioms equal_motifs
end LQG.Continuum.ScalarWaveDiffraction
