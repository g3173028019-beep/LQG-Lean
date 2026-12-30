import LQG.Geometry.DipolePhysicalSpectralLaw
/-! Uniform, nonasymptotic two-sided quantile bounds for the exact
spin measured in a subsystem of a projected two-bundle state. They
capture a square-root spin scale for cuts with zero classical flux. -/
namespace LQG.Geometry.DipoleFluxTailBounds
open Lean.Grind Std
open LQG.Geometry.DipoleSpinSurvival

def up (a b d t:Nat) : Rat := ((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)
def down (a b t:Nat) : Rat := ((a-t:Nat):Rat)*((b-t:Nat):Rat)
def hazard (a b d t:Nat) : Rat := ((d+t+t+1:Nat):Rat)*((a+b+d+1:Nat):Rat)
def budget (a b d t:Nat) : Rat := ((a+b+d+1:Nat):Rat)*(t:Rat)*((d:Rat)+(t:Rat))

theorem total_budget (a b d t:Nat) :
    budget a b d (t+1)=budget a b d t+hazard a b d t := by
  simp only [budget,hazard,Semiring.natCast_succ,Semiring.natCast_add];grind
theorem nonnegative (a b d t:Nat) : 0≤surv a b d t := by
  by_cases h:t≤min a b
  · exact Preorder.le_of_lt (positive_tail a b d t h)
  · rw [zero_after _ _ _ _ (by omega)];exact le_refl _
theorem decreasing (a b d t:Nat) : surv a b d (t+1)≤surv a b d t := by
  by_cases h:t≤min a b
  · have hp:=positive_mass a b d t h;unfold mass at hp;grind
  · rw [zero_after a b d t (by omega),zero_after a b d (t+1) (by omega)]
    exact le_refl _
theorem subunit (a b d t:Nat) : surv a b d t≤1 := by
  induction t with
  | zero=>exact le_refl _
  | succ t ih=>have h:=decreasing a b d t;grind

theorem hazards (a b d t:Nat) (ht:t≤min a b) :
    up a b d t*mass a b d t=hazard a b d t*surv a b d t ∧
    down a b t*mass a b d t=hazard a b d t*surv a b d (t+1) := by
  have e1:up a b d t*surv a b d (t+1)=down a b t*surv a b d t := step a b d t
  have e2:up a b d t-down a b t=hazard a b d t :=rate_identity a b d t ht
  rw [←e2];unfold mass;constructor <;> grind

theorem budget_nonneg (a b d t:Nat) : 0≤budget a b d t := by
  have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=t)
  have e:=OrderedRing.natCast_nonneg (R:=Rat) (a:=d+t)
  simp only [Semiring.natCast_add] at e
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt (posCast _)) h) e

theorem interval (a b d t:Nat) :
    up a b d 0≤up a b d t ∧ down a b t≤down a b 0 := by
  simp only [up,down,Nat.add_zero,Nat.sub_zero,←Semiring.natCast_mul,Rat.natCast_le_natCast]
  constructor <;> apply Nat.mul_le_mul <;> omega

theorem hazard_bounds (a b d t:Nat) (ht:t≤min a b) :
    up a b d 0*mass a b d t≤hazard a b d t ∧
    hazard a b d t*surv a b d (t+1)≤down a b 0*mass a b d t := by
  have hh:=hazards a b d t ht
  have hm:=Preorder.le_of_lt (positive_mass a b d t ht)
  have hden:=interval a b d t
  have H:0≤hazard a b d t:=Preorder.le_of_lt (OrderedRing.mul_pos (posCast _) (posCast _))
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hden.1 hm
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hden.2 hm
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left (subunit a b d t) H
  rw [hh.1] at h1;rw [hh.2] at h2;constructor <;> grind

/-- T_t=Pr(spin≥d/2+t). With A=ab, B=(a+d+1)(b+d+1) and
C=(N+1)t(d+t), get T_t≥1−C/B and T_t≤A/(A+C) whenever the latter
denominator is nonzero. The cleared statement also covers empty cuts. -/
theorem two_sided (a b d t:Nat) (ht:t≤min a b+1) :
    up a b d 0*(1-surv a b d t)≤budget a b d t ∧
    (down a b 0+budget a b d t)*surv a b d t≤down a b 0 := by
  induction t with
  | zero=>simp only [surv,budget,Semiring.natCast_zero];constructor <;> grind
  | succ t ih=>
    have H:=ih (by omega)
    have hz:=hazard_bounds a b d t (by omega)
    have hmono:=OrderedRing.mul_le_mul_of_nonneg_left (decreasing a b d t) (budget_nonneg a b d t)
    rw [total_budget];unfold mass at hz
    constructor <;> grind

/-- For two equal populations in the cut and its complement, both n,
the survival probability is ≥3/4 if 8t²≤n and ≤1/3 if t²≥n>0.
Thus a median subsystem spin is on the sqrt(n) scale, even though its
classical oriented flux cancels. Neither conclusion uses a continuum
approximation. -/
theorem balanced_quantiles (n t:Nat) (hn:0<n) (ht:t≤n+1) :
    (8*t*t≤n→3≤4*surv n n 0 t) ∧ (n≤t*t→3*surv n n 0 t≤1) := by
  have hh:=two_sided n n 0 t (by simpa using ht)
  have eA:down n n 0=(n:Rat)*(n:Rat):=by simp [down]
  have eB:up n n 0 0=((n:Rat)+1)*((n:Rat)+1):=by simp [up,Semiring.natCast_succ]
  have eC:budget n n 0 t=((n:Rat)+(n:Rat)+1)*(t:Rat)*(t:Rat):=by
    simp only [budget,Nat.add_zero,Semiring.natCast_add,Semiring.natCast_zero,Semiring.natCast_one];grind
  rw [eA,eB,eC] at hh
  have pn:0<(n:Rat):=by have e:=Rat.natCast_lt_natCast (a:=0) (b:=n);grind
  have ps:=nonnegative n n 0 t
  constructor
  · intro h
    have eh:=Rat.natCast_le_natCast.mpr h
    simp only [Semiring.natCast_mul] at eh
    have p:0≤(n:Rat)+(n:Rat)+1 := by grind
    have hi:=OrderedRing.mul_le_mul_of_nonneg_left eh p
    have hn2:=OrderedRing.mul_pos (show 0<(n:Rat)+1 by grind) (show 0<(n:Rat)+1 by grind)
    apply Classical.byContradiction;intro hnq
    have he:4*surv n n 0 t<3:=by grind
    have he':=OrderedRing.mul_lt_mul_of_pos_left he hn2;grind
  · intro h
    have eh:=Rat.natCast_le_natCast.mpr h
    simp only [Semiring.natCast_mul] at eh
    have p:0≤(n:Rat)+(n:Rat)+1 := by grind
    have hi:=OrderedRing.mul_le_mul_of_nonneg_left eh p
    have hi':=OrderedRing.mul_le_mul_of_nonneg_right hi ps
    have pn2:=OrderedRing.mul_pos pn pn
    apply Classical.byContradiction;intro hnq
    have he:1<3*surv n n 0 t:=by grind
    have he':=OrderedRing.mul_lt_mul_of_pos_left he pn2
    have hnz:=OrderedRing.mul_nonneg (Preorder.le_of_lt pn) ps;grind

#print axioms two_sided
#print axioms balanced_quantiles
end LQG.Geometry.DipoleFluxTailBounds
