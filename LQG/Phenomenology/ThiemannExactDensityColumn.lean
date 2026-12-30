import LQG.Phenomenology.ThiemannDensityTailSum

/-! # From the real mLQC-I projector's radical to a certified −ρc/48
For γ=1, β=π/2 the independent spectral calculation gives
G=(1+z²)^(-1/2) and the negative first column
(-1+z²+(1-z³)G)/(2z²). Here every even/odd tape coefficient and
the complete physical norm are consequences, not assumptions. The
finite-cut density certificate has an explicit vanishing positive
error; no Mathlib analytic-series library or precomputed norm is used. -/
namespace LQG.Phenomenology.TRExactDensity
open Lean.Grind
open LQG.Phenomenology.DensityTailSum

def x : Nat → Rat
  | 0 => 1/4
  | j+1 => -(2*(j:Rat)+1)*x j/(2*(j:Rat)+4)

def central (j : Nat) : Rat := 4*((j:Rat)+1)*x j
def atom (j : Nat) : Rat := x j*x j
def frontier (j : Nat) : Rat := 4*((j:Rat)+1)*((j:Rat)+1)*atom j

private theorem rat_cancel {c a b : Rat} (hc : c≠0) (hab : c*a=c*b) : a=b := by
  have hi:=Rat.mul_inv_cancel _ hc
  have h:=congrArg (fun v:Rat => c⁻¹*v) hab
  grind

theorem x_step (j : Nat) :
    (2*(j:Rat)+4)*x (j+1)= -(2*(j:Rat)+1)*x j := by
  have hj : 0 ≤ (j:Rat) := Rat.natCast_nonneg
  have hq : 2*(j:Rat)+4 ≠ 0 := by grind
  rw [x]
  grind

theorem central_step (j : Nat) :
    (2*(j:Rat)+2)*central (j+1)= -(2*(j:Rat)+1)*central j := by
  have h:=x_step j
  unfold central
  push_cast
  grind

/-- The coefficient recurrence here is exactly that of
(1+z²)G'(z)+zG(z)=0, including its zero first derivative, with G(0)=1.
No explicit binomial formula is assumed for the result. -/
theorem unique_radical (g : Nat → Rat) (c0 : g 0=1) (c1 : g 1=0)
    (ode : ∀ n : Nat, ((n:Rat)+2)*g (n+2) = -((n:Rat)+1)*g n) (j : Nat) :
    g (2*j)=central j ∧ g (2*j+1)=0 := by
  induction j with
  | zero =>
    simp [central,x]
    grind
  | succ j ih =>
    have hj:0≤(j:Rat) := Rat.natCast_nonneg
    have he:=ode (2*j)
    have ho:=ode (2*j+1)
    have hc:=central_step j
    have e : 2*(j+1)=2*j+2 := by omega
    have o : 2*(j+1)+1=(2*j+1)+2 := by omega
    rw [o,e]
    push_cast at he ho
    constructor
    · apply rat_cancel (c:=2*(j:Rat)+2) (by grind)
      grind
    · apply rat_cancel (c:=2*(j:Rat)+3) (by grind)
      grind

/-- The extracted columns of the actual rationalized generator,
followed by division by the *original volume label* rather than
the pair number. rawOdd/rawEven are coefficients of the NEGATIVE
projector, posOdd/posEven the projected normalized-by-√n tape. -/
theorem full_column (g : Nat → Rat) (c0 : g 0=1) (c1 : g 1=0)
    (ode : ∀ n : Nat, ((n:Rat)+2)*g (n+2) = -((n:Rat)+1)*g n) (j : Nat)
    (rawOdd rawEven posOdd posEven : Rat)
    (a : 2*rawOdd = (if j=0 then 1 else 0) + g (2*(j+1)))
    (b : 2*rawEven = -g (2*j))
    (c : (2*(j:Rat)+1)*posOdd = (if j=0 then 1 else 0)-rawOdd)
    (d : (2*(j:Rat)+2)*posEven = -rawEven) :
    posOdd=x j+(if j=0 then 1/2 else 0) ∧ posEven=x j := by
  have u:=(unique_radical g c0 c1 ode j).1
  have v:=(unique_radical g c0 c1 ode (j+1)).1
  have r:=central_step j
  have hj:0≤(j:Rat) := Rat.natCast_nonneg
  unfold central at u r v
  push_cast at r v
  have xr:=x_step j
  by_cases hj0:j=0
  · subst j; simp [central,x] at *; grind
  · simp [hj0] at a c ⊢
    constructor
    · apply rat_cancel (c:=2*(j:Rat)+1) (by grind); grind
    · apply rat_cancel (c:=2*(j:Rat)+2) (by grind); grind

private theorem sq_nn (a : Rat) : 0≤a*a := by
  by_cases h:0≤a
  · exact Rat.mul_nonneg h h
  · have h':0≤-a := by grind
    have z:=Rat.mul_nonneg h' h'
    grind

theorem frontier_nonneg (j : Nat) : 0≤frontier j := by
  have h0:=sq_nn ((j:Rat)+1)
  have h1:=sq_nn (x j)
  have z:=Rat.mul_nonneg h0 h1
  unfold frontier atom
  grind

theorem true_norm_telescope (j : Nat) :
    frontier j-frontier (j+1)=(4*(j:Rat)+3)*atom j := by
  have h:=x_step j
  have q:=congrArg (fun v:Rat => v*v) h
  unfold frontier atom
  push_cast
  grind

/-- Complete norm of the paired part by a finite identity at every
cutoff (the exceptional first site adds exactly 1/2 to the norm²). -/
theorem exact_partial_norm (m : Nat) :
    band atom m + frontier m = 1/4 := by
  induction m with
  | zero => simp [band,frontier,atom,x]; grind
  | succ m ih =>
    have h:=true_norm_telescope m
    rw [band]
    grind

theorem frontier_scaled_step (j : Nat) :
    (2*(j:Rat)+2)*(2*(j:Rat)+2) *
      (4*(3*(j:Rat)+1)*frontier j - 4*(3*((j:Rat)+1)+1)*frontier (j+1))
    = 4*(j:Rat)*frontier j := by
  have h:=x_step j
  have q:=congrArg (fun v:Rat => v*v) h
  unfold frontier atom
  push_cast
  grind

/-- Explicit decay, uniform down to the first site:
frontier m ≤ 1/[4(3m+1)]. This proves the true infinite paired norm
without substituting an independently asserted projection norm. -/
theorem frontier_rate (m : Nat) :
    4*(3*(m:Rat)+1)*frontier m ≤ 1 := by
  induction m with
  | zero => simp [frontier,atom,x]; grind
  | succ j ih =>
    have hj:0≤(j:Rat) := Rat.natCast_nonneg
    have z:=Rat.mul_nonneg hj (frontier_nonneg j)
    have hs:=frontier_scaled_step j
    let t : Rat := 2*(j:Rat)+2
    have ht:0<t := by dsimp [t]; grind
    have ht2:0<t*t := Rat.mul_pos ht ht
    have hdiff : (t*t)*(4*(3*((j:Rat)+1)+1)*frontier (j+1))
          ≤ (t*t)*(4*(3*(j:Rat)+1)*frontier j) := by dsimp [t]; grind
    have dec:=Rat.le_of_mul_le_mul_left hdiff ht2
    push_cast
    grind

/-- Truncating *only* nonnegative losses, after 2 exceptional rows,
gives an upper bound. m+2 further complete pairs suffice for the
safe reindexing of incoming and outgoing tails. -/
def rhoUpper (m : Nat) : Rat :=
  (3/8-2*(1/16+2*(7/32)^2+pairedLoss atom (m+2)/4))/3

theorem exact_cut_error (m : Nat) :
    6*(rhoUpper m+1/48) = frontier (m+4) +
      (2*(m:Rat)+7)*atom (m+2) + (2*(m:Rat)+9)*atom (m+3) := by
  have q:=all_cutoffs atom m
  have p:=exact_partial_norm (m+4)
  have e : atom 1 = 1/256 := by simp [atom,x]; grind
  unfold rhoUpper
  grind

theorem frontier_drop (j : Nat) : frontier (j+1)≤frontier j := by
  have hj:0≤(j:Rat) := Rat.natCast_nonneg
  have hpos:0≤4*(j:Rat)+3 := by grind
  have h:=Rat.mul_nonneg hpos (sq_nn (x j))
  have t:=true_norm_telescope j
  unfold atom at t
  grind

theorem frontier_after (j d : Nat) : frontier (j+d)≤frontier j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h:=frontier_drop (j+d)
    change frontier ((j+d)+1)≤frontier j
    grind

theorem edge_bound (j : Nat) : 0≤(2*(j:Rat)+3)*atom j ∧
    (2*(j:Rat)+3)*atom j ≤ frontier j := by
  have hj:0≤(j:Rat) := Rat.natCast_nonneg
  have a:=sq_nn (x j)
  have js:=sq_nn (j:Rat)
  have b : 0≤2*(j:Rat)+3 := by grind
  have c : 0≤4*((j:Rat)+1)*((j:Rat)+1)-(2*(j:Rat)+3) := by grind
  have h0:=Rat.mul_nonneg b a
  have h1:=Rat.mul_nonneg c a
  unfold frontier atom
  constructor <;> grind

/-- Uniform rational convergence certificate. No norm, density or
infinite sum is a hypothesis: starting from the true coefficients,
the discarded positive losses have an explicit O(1/m) envelope.
The limit is exactly negative and is not a finite-box approximation. -/
theorem real_tape_density_rate (m : Nat) :
    0 ≤ rhoUpper m+1/48 ∧
      8*(3*(m:Rat)+7)*(rhoUpper m+1/48)≤1 := by
  have h:=exact_cut_error m
  have e2:=edge_bound (m+2)
  have e3:=edge_bound (m+3)
  have z:=frontier_nonneg (m+4)
  have m4 : frontier (m+4)≤frontier (m+2) := frontier_after (m+2) 2
  have m3 : frontier (m+3)≤frontier (m+2) := frontier_drop (m+2)
  have f:=frontier_rate (m+2)
  push_cast at e2 e3 f
  have hm:0≤(m:Rat) := Rat.natCast_nonneg
  have hp:0≤3*(m:Rat)+7 := by grind
  have hsum : 6*(rhoUpper m+1/48)≤3*frontier (m+2) := by grind
  have hmul:=Rat.mul_le_mul_of_nonneg_left hsum hp
  constructor <;> grind

end LQG.Phenomenology.TRExactDensity
#print axioms LQG.Phenomenology.TRExactDensity.full_column
#print axioms LQG.Phenomenology.TRExactDensity.exact_partial_norm
#print axioms LQG.Phenomenology.TRExactDensity.frontier_rate
#print axioms LQG.Phenomenology.TRExactDensity.exact_cut_error

#print axioms LQG.Phenomenology.TRExactDensity.real_tape_density_rate
