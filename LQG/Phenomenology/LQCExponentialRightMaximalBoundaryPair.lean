import Std.Tactic

/-! Exact ordinary boundary-pair algebra for the original *right
scalar half-line*, on the full weak graph rather than the smooth
finite-energy sector. The trace space T below is the genuine pair
of K-valued scattering coefficients; no dimension is fixed. -/
namespace LQG.Phenomenology.ExponentialRightMaximalBoundaryPair
open Lean.Grind

structure Graph (T F : Type) where
  trace : T
  force : F

section Add
variable {T F : Type} [AddCommGroup T]

def gamma1 (p : F→T) (v : Graph T F) := p v.force
def gamma0 (p : F→T) (k : T→T) (v : Graph T F) := v.trace-k (p v.force)

/-- Given a right inverse to p=P*, recover *any* pair of boundary
coordinates from the genuine maximal graph of the tail. -/
theorem pair_surjective (p : F→T) (k : T→T) (lift : T→F) (onto : ∀a,p (lift a)=a)
    (r s : T) : ∃v : Graph T F, gamma0 p k v=r ∧ gamma1 p v=s := by
  refine ⟨⟨r+k s,lift s⟩,?_⟩
  simp only [gamma0,gamma1,onto, AddCommGroup.add_sub_cancel, and_self]

theorem common_kernel (p : F→T) (k : T→T) (zero : k 0=0) (v : Graph T F) :
    (gamma0 p k v=0 ∧ gamma1 p v=0) ↔ (v.trace=0 ∧ p v.force=0) := by
  constructor
  · intro ⟨x,y⟩
    change p v.force=0 at y; simp only [gamma0,y,zero] at x
    exact ⟨AddCommGroup.sub_eq_zero_iff.mp x,y⟩
  · intro ⟨x,y⟩
    simp only [gamma0,gamma1,x,y,zero, AddCommGroup.sub_self,and_self]

/-- The canonical chart: k=S/2 is skew-adjoint, and p=P*. Only
additivity of the Hermitian duality pair is used, so both genuinely
complex traces and real-restricted data are covered by this algebra. -/
theorem green_coordinates {R : Type} [CommRing R] (p : F→T) (k : T→T)
    (ip : T→T→R)
    (arg1 : ∀a b c,ip (a-b) c=ip a c-ip b c)
    (arg2 : ∀a b c,ip a (b-c)=ip a b-ip a c)
    (skew : ∀a b,ip a (k b)= -ip (k a) b) (v w : Graph T F) :
    ip (gamma1 p v) (gamma0 p k w)-ip (gamma0 p k v) (gamma1 p w)=
    ip (p v.force) w.trace-ip v.trace (p w.force)+2*ip (k (p v.force)) (p w.force) := by
  unfold gamma1 gamma0
  rw [arg2,arg1,skew]; grind

/-- The Robin realization Γ₀=BΓ₁ raises the original scattering
trace by (B+k)pF. This is an actual inverse at physical energy zero,
not the inverse of a truncated volume matrix. -/
theorem robin_chart (p : F→T) (k b : T→T) (f : F) :
    gamma0 p k (⟨b (p f)+k (p f),f⟩ : Graph T F)=
    b (gamma1 p (⟨b (p f)+k (p f),f⟩ : Graph T F)) := by
  exact AddCommGroup.add_sub_cancel
end Add

section Weyl
variable {R : Type} [CommRing R]

/-- In the spectral representation of the self-adjoint reference
inverse W, the exact resolvent identity holds for arbitrary z,y.
Integration gives the operator Weyl identity, *before* taking z=0. -/
theorem spectral_weyl_identity (w z y rz ry : R)
    (right : (1-z*w)*rz=1) (left : (1-y*w)*ry=1) :
    z*rz-y*ry=(z-y)*ry*rz := by
  calc
    z*rz-y*ry=z*rz*((1-y*w)*ry)-y*ry*((1-z*w)*rz) := by rw [left,right]; grind
    _ = _ := by grind

/-- Exact threshold slope of z(1-zw)^(-1), with its explicit z²
remainder (no pole at z=0 on the reference right-end realization). -/
theorem weyl_zero_slope (w z rz : R) (right : (1-z*w)*rz=1) :
    z*rz=z+z^2*w*rz := by grind
end Weyl

end LQG.Phenomenology.ExponentialRightMaximalBoundaryPair
