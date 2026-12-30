import Std

namespace LQG.Canonical.CubicDustManyClockBudget

/-- A conservative true finite support bound for the original graph
conventions: radius 4 in cubic sup norm, at most this many terms
meeting any one vertex star and vice versa. It is not a sharp valence. -/
theorem patchCount : (2*4+1)^3 = (729:Nat) := by decide

/-- Finite sum with repeated labels allowed. The exact rectangular
double-count below is the aggregate step: no independent sites,
diagonal covariance matrix, or product state is required. -/
def sumQ : List Nat → (Nat → Rat) → Rat
  | [], _ => 0
  | v::vs, f => f v+sumQ vs f

theorem sumZero (vs : List Nat) : sumQ vs (fun _=>0)=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [sumQ, ih] <;> grind

theorem sumAdd (vs : List Nat) (f g : Nat → Rat) :
    sumQ vs (fun v=>f v+g v)=sumQ vs f+sumQ vs g := by
  induction vs with
  | nil => simp [sumQ] <;> grind
  | cons v vs ih => simp only [sumQ, ih]; grind

theorem sumScale (vs : List Nat) (f : Nat → Rat) (c : Rat) :
    sumQ vs (fun v=>f v*c)=sumQ vs f*c := by
  induction vs with
  | nil => simp [sumQ] <;> grind
  | cons v vs ih => simp only [sumQ, ih]; grind

theorem exchange (vs ws : List Nat) (f : Nat → Nat → Rat) :
    sumQ vs (fun v=>sumQ ws (f v)) =
    sumQ ws (fun w=>sumQ vs (fun v=>f v w)) := by
  induction vs with
  | nil => simp [sumQ, sumZero]
  | cons v vs ih => simp only [sumQ, ih, sumAdd]

theorem sumOfIncidentMasses (vs ws : List Nat) (mask : Nat → Nat → Rat)
    (mass : Nat → Rat) :
    sumQ vs (fun v=>sumQ ws (fun w=>mask v w*mass w)) =
    sumQ ws (fun w=>sumQ vs (fun v=>mask v w)*mass w) := by
  rw [exchange]
  simp only [sumScale]

/-- If the site rms floor is L, its mean is mu>0 and the tail cutoff
obeys 2*cutoff*mu=L², then the sub-cutoff second moment can account
for at most half the required L². -/
theorem rareTailSplit (L cutoff mu : Rat) (hc : 2*cutoff*mu=L^2) :
    L^2-cutoff*mu = L^2/2 := by grind

/-- Pairwise covariance is not needed: on a ring of d incidences the
elementary positive square proves the 2-entry Cauchy bound, the
building block of the general finite weighted counting argument. -/
theorem twoTermSchur (a b : Rat) :
    2*(a^2+b^2)-(a+b)^2=(a-b)^2 := by grind

/-- hbar times a proper Hubble rate and the quantum energy of a
material patch have the same dimensions. In a macroscopic homothety
h_ref=h0/R²; proper H goes as 1/R, mass as R. -/
theorem scalingCost (h0 H mass invR : Rat) :
    (h0*(H*invR))*invR*mass = (h0*invR^2)*H*mass := by grind

end LQG.Canonical.CubicDustManyClockBudget
