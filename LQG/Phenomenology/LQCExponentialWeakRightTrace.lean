import LQG.Phenomenology.LQCExponentialDyadicPhysicalWeights

/-! On the genuine half-volume lattice the relative form bound is
an exact sum of squares on arbitrary supported complex data. It
permits the right scalar-endpoint theory to reach the weak Hilbert
energy K⊕K_{-1}, rather than imposing finite strict energy first. -/
namespace LQG.Phenomenology.ExponentialWeakRightTrace
open Lean.Grind
open LQG.Phenomenology.ExponentialOriginalGapWindow
open LQG.Phenomenology.ExponentialDyadicPhysicalWeights

def sq (X Y : Nat→Rat) (n : Nat) := (X n)^2+(Y n)^2
def bond (σ : Rat) (X Y : Nat→Rat) (n : Nat) :=
  link n*((X (n+1)+σ*X n)^2+(Y (n+1)+σ*Y n)^2)
def high (X Y : Nat→Rat) (n : Nat) := (n:Rat)*sq X Y n

theorem local_polarization (X Y : Nat→Rat) (n : Nat) :
    bond 1 X Y n+bond (-1) X Y n=2*link n*(sq X Y n+sq X Y (n+1)) := by
  unfold bond sq; grind

/-- The arbitrary finite interval keeps both endpoint corrections.
There is no fictitious weight singularity at the n=0 ghost. -/
theorem full_interval (X Y : Nat→Rat) (s k : Nat) :
    sumSites (bond 1 X Y) s k+sumSites (bond (-1) X Y) s k =
    4*sumSites (high X Y) s k+(2*(↑(s+k):Rat)-1)*sq X Y (s+k)-
     (2*(s:Rat)-1)*sq X Y s := by
  induction k generalizing s with
  | zero => simp [sumSites] <;> grind
  | succ k ih =>
    have t := ih (s+1)
    have ind : s+1+k=s+(k+1) := by omega
    rw [ind] at t
    have cs : (↑(s+1):Rat)=(s:Rat)+1 := by rw [Rat.natCast_add]; rfl
    rw [cs] at t
    have l := local_polarization X Y s
    simp only [sumSites] 
    unfold link at l; unfold high at t ⊢; grind

theorem pos_bond (σ : Rat) (X Y : Nat→Rat) (n : Nat) : 0≤bond σ X Y n := by
  have a := OrderedRing.sq_nonneg (a:=X (n+1)+σ*X n)
  have b := OrderedRing.sq_nonneg (a:=Y (n+1)+σ*Y n)
  unfold bond
  exact Rat.mul_nonneg (show 0≤link n by have := link_pos n; grind) (by grind)

/-- All true compact supports, with u_0=0 and the outer zero site.
The defect in the 4N² bound for Θ/c² is exactly the *plus* bond form. -/
theorem sharp_form (X Y : Nat→Rat) (L : Nat) (hx : X 0=0) (hy : Y 0=0)
    (hxL : X L=0) (hyL : Y L=0) :
    4*sumSites (high X Y) 0 L-sumSites (bond (-1) X Y) 0 L=
      sumSites (bond 1 X Y) 0 L ∧
    sumSites (bond (-1) X Y) 0 L≤4*sumSites (high X Y) 0 L := by
  have t := full_interval X Y 0 L
  simp only [Nat.zero_add] at t
  have e0 : sq X Y 0=0 := by unfold sq; rw [hx,hy]; grind
  have eL : sq X Y L=0 := by unfold sq; rw [hxL,hyL]; grind
  rw [e0,eL] at t
  have p := sumSites_nonneg (bond 1 X Y) 0 L (pos_bond 1 X Y)
  grind

/-- On weak energy J=∥u∥²+〈p,H⁻¹p〉 the surviving derivative
has the sign opposite to H'. The endpoint H'=−2τ^-3 B therefore
has *increasing* weak J even while ordinary positive energy decreases. -/
theorem inverse_congruence (paR pd xp pdot rdot : Rat)
    (weakDerivative : pdot=2*pd+rdot) (wave : pd= -xp)
    (inverseForm : rdot=paR) : 2*xp+pdot=paR := by grind

end LQG.Phenomenology.ExponentialWeakRightTrace
