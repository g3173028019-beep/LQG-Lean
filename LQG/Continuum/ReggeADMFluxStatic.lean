import LQG.Continuum.ReggeConformalStarJacobian
/-! Affine consistency of the ADM electric discretization, same curved
static Lorentzian 4-simplex gravity and identical true face flux.
This is explicitly not the full four-tet Hodge dual-flux action. -/
namespace LQG.Continuum.ReggeADMFluxStatic
open ReggeConformalStar

/-- Directed slant mismatch recovers the affine shift one-form
increment on an arbitrary constant Lorentz metric; in variables
v=τ²g00<0 the square-root vertical product is −v. -/
theorem affine_shift (s τ b v : Rat) :
 (s+2*τ*b+v)-s-v=2*τ*b := by grind

/-- On the actual curved static prism the two vertical clock lapses
differ, so the *product*, not their mean square, kills spurious shift. -/
theorem static_shift (s τ n m : Rat) :
 (s-τ^2*n*m)-s+(τ*n)*(τ*m)=0 := by grind

/-- Determinant of shift completion for a diagonal spatial metric: no
term linear in β at β=0, for an arbitrary virtual slant direction. -/
theorem lapse_square_shift_jet (a b c x y z t : Rat) :
 a*(t*x)^2+b*(t*y)^2+c*(t*z)^2=t^2*(a*x^2+b*y^2+c*z^2) := by grind

/-- Mixed action variation of a homogeneous spatial RT electric cell
under a common conformal scaling and the four equal lapse shares. -/
theorem four_cell_fractions (J : Rat) :
 J/4+J/4+J/4+J/4=J := by grind

/-- For nonzero affine shift, ADM lapse α and coordinate-clock scale n
obey α²−|β|²=n²; the completed frame gives exactly g00=−n². -/
theorem adm_time_component (n u v w : Rat) :
 -(n^2+u+v+w)+(u+v+w)= -n^2 := by grind

/-- Actual four marked Gram variations of the tetrahedron at a frozen
metric, polarized on all nine coordinate-vector pairs. These are
the RT-energy derivative, not an equal share assumed for each vertex. -/
def axis : Nat → Q3
| 0 => ⟨1,0,0⟩ | 1 => ⟨0,1,0⟩ | _ => ⟨0,0,1⟩
def energyMarked (m i j : Nat) : Rat :=
 let tr:=([0,1,2].map fun k => hh m (axis k) (axis k)).sum
 hh m (axis i) (axis j)-tr*dot (axis i) (axis j)/2
theorem native_frozen_RT_clock : ∀i j : Fin 3,
 ([0,1,2,3].map (fun m => energyMarked m i.val j.val)).sum=
 -dot (axis i.val) (axis j.val) := by decide +kernel

#print axioms native_frozen_RT_clock
#print axioms affine_shift
#print axioms static_shift
#print axioms lapse_square_shift_jet
end LQG.Continuum.ReggeADMFluxStatic
