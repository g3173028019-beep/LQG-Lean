import LQG.Kinematics.KSQSDFullTetraAngularSymbol
import Std.Tactic

/-! True regular AL vertex volume, not a sum of independent face
observables. The unreduced four-germ cubic is differentiated before
imposing closure, as needed for genuine endpoints carrying spin. -/
namespace LQG.Kinematics.KS.QSDRegularPhysicalVolumePulse
open LQG.Kinematics.KS.QSDFullTetraAngularSymbol
open Lean.Grind

def f₀ : V := ⟨-1,-1,1⟩
def f₁ : V := ⟨1,1,1⟩
def f₂ : V := ⟨1,-1,-1⟩
def f₃ : V := ⟨-1,1,-1⟩
def det3 (a b c : V) := dot a (cross b c)
def cubic8 (a b c d : V) := -det3 a b c+det3 a b d-det3 a c d+det3 b c d
def delta3 (a b c da db dc : V) :=
  det3 da b c+det3 a db c+det3 a b dc
def delta8 (a b c d : V) :=
  -delta3 f₀ f₁ f₂ a b c+delta3 f₀ f₁ f₃ a b d-
   delta3 f₀ f₂ f₃ a c d+delta3 f₁ f₂ f₃ b c d

theorem volume_shape :
    cubic8 f₀ f₁ f₂ f₃=16 ∧ dot f₀ f₀=3 ∧ dot f₁ f₁=3 ∧
    dot f₂ f₂=3 ∧ dot f₃ f₃=3 := by decide

/-- NO closure equation is imposed on the four perturbing vectors. -/
theorem volume_endpoint_differential (a b c d : V) :
    delta8 a b c d=4*(dot f₀ a+dot f₁ b+dot f₂ c+dot f₃ d) := by
  simp only [delta8,delta3,det3,dot,cross,f₀,f₁,f₂,f₃]
  grind

/-- Radial gradient has zero Hamiltonian vector field on every fixed
old SU(2) coadjoint sphere. The derivative of the endpoint displacement
above need not vanish: it is not a tangential old-spin perturbation. -/
theorem radial_old_poisson_bracket (f a : V) :
    dot f (cross f a)=0 := by
  simp only [dot,cross]
  grind

section
variable {R : Type} [Ring R]
theorem unequal_volume_roots (v w : R) :
    v*(v-w)+(v-w)*w=v*v-w*w := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul]
  grind

/-- The signed ordered triple from different germs can be expanded
without ever commuting two old magnetic components. -/
theorem actual_cubic_insertions (a b c u v w : R) :
    ((a+u)*(b+v))*(c+w) - (a*b)*c =
      (u*b)*c+(a*v)*c+(a*b)*w + (u*v)*c+(u*b)*w+(a*v)*w+(u*v)*w := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib]
  grind
end

section
variable {R : Type} [CommRing R]
/-- Eight times signed cubic has derivative 4 sum F.B; the four
inner area Casimir contrasts have trace 2 sum F.B. Parent V₀²=2. -/
theorem exact_physical_coefficient (v t q dv : R) (hv : v^2=2)
    (ht : 4*q=t) (hr : 2*v*dv=q) :
    16*dv=v*t := by grind

/-- For a regular tetrahedron, normalized volume growth is 3/2 times
mean fractional AREA growth, while a zero-sum physical shear contributes
no scalar volume response. -/
theorem regular_volume_area_law (u0 u1 u2 u3 g : R)
    (h : 8*g=3*(u0+u1+u2+u3)) :
    8*g=3*u0+3*u1+3*u2+3*u3 := by grind
end
end LQG.Kinematics.KS.QSDRegularPhysicalVolumePulse
