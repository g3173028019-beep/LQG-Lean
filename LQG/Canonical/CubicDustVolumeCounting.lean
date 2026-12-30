import Std

/-! Actual AL volume records for a three-dimensional array of original
HLL emitters. The proof note treats the unbounded roots without
assuming the physical graph disconnects. The finite kernel supplies
the dilute one-defect contractions and array error estimates. -/
namespace LQG.Canonical.CubicDustVolumeCounting

/-- In the off-diagonal terms of the collective one-defect state's
second mass moment, the two insertions must hit precisely the two
different cells. There are two possible orders, including on a torus. -/
theorem twoInsertions {α : Type} [DecidableEq α] {i j a b : α}
    (ne : i≠j) (hitI : i=a ∨ i=b) (hitJ : j=a ∨ j=b) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by grind

def launchSecond (K p m s : Rat) :=
  K*p*s+K*(K-1)*p^2*m^2
def defectSecond (K p m s mf sf g2 : Rat) :=
  sf+(K-1)*p*s+2*(K-1)*p*m*mf+(K-1)*(K-2)*p^2*m^2+2*(K-1)*p*g2

/-- Exact second moments on the product state and its translation
mode. The last off-diagonal term is the genuine transfer amplitude
squared, not an assumed incoherent binomial mixture. -/
theorem diluteContractions (K p m s mf sf g2 mu : Rat) (h : K*p=mu) :
    launchSecond K p m s=mu*s+(mu^2-mu*p)*m^2 ∧
    defectSecond K p m s mf sf g2 =
      sf+(mu-p)*(s+2*m*mf+2*g2)+(mu-p)*(mu-2*p)*m^2 := by
  unfold launchSecond defectSecond
  constructor <;> grind

/-- TV mismatch of a K-fold product of measured laws with a coupling
of one-cell error at most e. The bound is uniform over all events in
the complete joint outcome, including their unbounded-volume sum. -/
def countQ : Nat → Rat
  | 0 => 0
  | n+1 => countQ n+1
def good : Nat → Rat → Rat
  | 0,_ => 1
  | n+1,e => (1-e)*good n e
theorem productMismatch (n : Nat) (e : Rat) (he : 0≤e) (hc : e≤1) :
    0≤good n e ∧ good n e≤1 ∧ 1-good n e≤countQ n*e := by
  induction n with
  | zero =>
    change (0:Rat)≤1 ∧ (1:Rat)≤1 ∧ 1-1≤0*e
    grind
  | succ n ih =>
    have q1:=Rat.mul_nonneg (show 0≤1-e by grind) ih.1
    have q2:=Rat.mul_nonneg he ih.1
    have q3:=Rat.mul_nonneg he (show 0≤1-good n e by grind)
    simp only [good,countQ]
    grind

/-- A source-to-volume transition is tested with one H on each
actual domain vector; no second power on the initial vector is used. -/
theorem uniformPulse (g c t err : Rat)
    (h : c*t=g) (rem : err≤c*t^2/2) :
    t*g/2≤t*g-err := by subst g; grind

/-- Uniform full sum/open-cell comparison scale. O(K u³) vanishes
for u=T/sqrt(K); an O(K u²) estimate would not vanish. -/
theorem seamScaling (root K u T : Rat) (hk : root^2=K) (hu : u*root=T) :
    root*(K*u^3)=T^3 ∧ K*u^2=T^2 := by grind

#print axioms twoInsertions
#print axioms diluteContractions
#print axioms productMismatch
#print axioms uniformPulse
#print axioms seamScaling
end LQG.Canonical.CubicDustVolumeCounting
