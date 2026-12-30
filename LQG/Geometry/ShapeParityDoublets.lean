import LQG.Geometry.SpinParityProbabilities
/-! Handedness and recoupling parity on a fixed nonzero squared-volume
doublet. Acting by parity on the *actual* path anticommutes with
volume and exactly exchanges the two orientations. Even/odd superpositions
give the other basis of the doublet, without assigning time dynamics to Q. -/
namespace LQG.Geometry.ShapeParityDoublets
open Lean.Grind LQG.Geometry.VolumeEigenChannel LQG.Geometry.PairedSpectralParity
set_option maxHeartbeats 1450000
variable {R:Type} [Field R]
def flip (f:Nat→R) (k:Nat):R:=(-1:R)^k*f k
def plus (f:Nat→R) (k:Nat):R:=f k+flip f k
def minus (f:Nat→R) (k:Nat):R:=f k-flip f k
theorem sign2 (k:Nat):((-1:R)^k)^2=1 := by
 induction k with
 | zero=>grind
 | succ k ih=>rw [Semiring.pow_succ];grind
theorem involution (f:Nat→R):flip (flip f)=f := by
 funext k;have s:=sign2 (R:=R) k;unfold flip;grind
theorem anti (u v f:Nat→R) (k:Nat):large u v (flip f) k= -flip (large u v f) k := by
 cases k with
 | zero=>simp [large,flip] <;> grind
 | succ k=>simp only [large,flip,Semiring.pow_succ];grind
theorem exchanged (u v f:Nat→R) (x:R) (m:Nat) (h:eigen m u v x f) :
 eigen m u v (-x) (flip f) := by
 obtain ⟨hz,h⟩:=h;constructor
 · unfold flip;rw [hz];grind
 · intro k hk;rw [anti];unfold flip;rw [h k hk];grind
theorem assignments (f:Nat→R) (k:Nat) :
 plus f k=(if k%2=0 then 2*f k else 0) ∧ minus f k=(if k%2=0 then 0 else 2*f k) := by
 unfold plus minus flip;rw [LQG.Geometry.SpinParityProbabilities.sign_of_label]
 by_cases even:k%2=0
 · rw [ite_eq_left even,ite_eq_left even,ite_eq_left even];grind
 · rw [ite_eq_right even,ite_eq_right even,ite_eq_right even];grind

/-- Raw even/odd vectors have equal norms on every nonzero eigenstate;
in their equally normalized basis the physical 4Q matrix is off-diagonal
with the original eigenvalue x as its transition amplitude. -/
theorem parity_basis (u v f:Nat→R) (x:R) (m:Nat) (h:eigen m u v x f) (k:Nat) (hk:k≤m) :
 large u v (plus f) k=x*minus f k ∧ large u v (minus f) k=x*plus f k := by
 have a:=h.2 k hk;have b:=(exchanged u v f x m h).2 k hk
 have p:large u v (plus f) k=large u v f k+large u v (flip f) k := by
   cases k <;> simp only [large,plus] <;> grind
 have q:large u v (minus f) k=large u v f k-large u v (flip f) k := by
   cases k <;> simp only [large,minus] <;> grind
 rw [p,q,a,b];unfold minus plus;grind
#print axioms exchanged
#print axioms parity_basis
end LQG.Geometry.ShapeParityDoublets
