import Std

/-! # Signed physical WDW phase and the de Sitter tail in the actual 4n tape
The incoming/outgoing WDW coefficients of the all-volume Laguerre row
contain the unit Γ phase AND the inverse of the standing exterior ratio.
This exact real-pair algebra retains reciprocal directions. The second part
controls the sum of all wall-branch errors past any detector, rather than
bounds on one selected volume. The analytic uniform Darboux estimate itself
is separate; see tr-physical-volume-scattering.md. -/
namespace LQG.Phenomenology.TRVolumePhase
open Std Lean.Grind
section
variable {R:Type} [Field R]
def mul (x y:R×R):R×R:=(x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def conj (x:R×R):R×R:=(x.1,-x.2)
def negp (x:R×R):R×R:=(-x.1,-x.2)
def normsq (x:R×R):R:=x.1*x.1+x.2*x.2
def scale (a:R)(x:R×R):R×R:=(a*x.1,a*x.2)
/-- T has a positive real normalization times −i conj(c+i sinβ t).
This equality fixes the sign of the intermediate x-channel ratio. -/
def turning (c v:R):R×R:=(-v,-c)

theorem phase_reversal (c v:R):
    mul (turning c v) (c,v)=(0,-(c*c+v*v)):=by
  unfold mul turning;apply Prod.ext <;> dsimp <;> grind

/-- A/conj(A)=−conj(u)/u·Γ/conj(Γ), with A a real rescaling of TΓ.
Use the cross-multiplied version, so no log branches or artificial small
denominator regularization are introduced. -/
theorem true_phase (c v a:R)(G:R×R):
    let u:=(c,v)
    let A:=scale a (mul (turning c v) G)
    mul (mul A u) (conj G)=negp (mul (mul (conj A) (conj u)) G):=by
  dsimp [mul,conj,negp,scale,turning];apply Prod.ext <;> dsimp <;> grind

theorem unit_flux (c v a:R)(G:R×R)
    (cal:a*a*(c*c+v*v)*normsq G=1):
    normsq (scale a (mul (turning c v) G))=1:=by
  unfold normsq at *;unfold scale mul turning;dsimp;grind

/-- Angular derivative of A/conj A is twice that of A. The contribution
−arg(u)' arises from conjugation, independently of normalizing amplitude. -/
def cross (z dz:R×R):R:=z.1*dz.2-z.2*dz.1
theorem product_current (p q dp dq:R×R):
    cross (mul p q) ((mul dp q).1+(mul p dq).1,(mul dp q).2+(mul p dq).2)=
        normsq q*cross p dp + normsq p*cross q dq:=by
  unfold cross normsq mul;dsimp;grind

theorem conjugate_current (u du:R×R):
    cross (conj u) (conj du) = -(cross u du):=by
  unfold cross conj;dsimp;grind
end

section
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The square tail of an O(1/n) wall-mode amplitude telescopes on the
original geometric labels. -/
theorem wall_square_cut {n c e:R}(pos:0<n)(E:0≤e)(bound:e*(n+1)*(n+1)≤c*c):
    e≤c*c/n-c*c/(n+1):=by
  have one:(0:R)<1:=OrderedRing.zero_lt_one
  have np:0<n+1:=by grind
  have d:=Field.div_mul_cancel (x:=c*c) (Preorder.ne_of_gt pos)
  have k:=Field.div_mul_cancel (x:=c*c) (Preorder.ne_of_gt np)
  have eq:(c*c/n-c*c/(n+1))*n*(n+1)=c*c:=by
    calc _=(c*c/n*n)*(n+1)-(c*c/(n+1)*(n+1))*n:=by grind
         _=_:=by rw [d,k];grind
  have h:n≤n+1:=by grind
  have l:=OrderedRing.mul_le_mul_of_nonneg_left h E
  have j:=OrderedRing.mul_le_mul_of_nonneg_right l (le_of_lt np)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right np).mp
  rw [eq];exact Std.le_trans j bound

end
end LQG.Phenomenology.TRVolumePhase
#print axioms LQG.Phenomenology.TRVolumePhase.true_phase
#print axioms LQG.Phenomenology.TRVolumePhase.product_current
#print axioms LQG.Phenomenology.TRVolumePhase.wall_square_cut
