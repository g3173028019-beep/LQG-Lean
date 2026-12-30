import Std.Tactic

/-! Finite graph character folding for the flat Weyl propagator of
Zhang–Liu–Han. The observing vertices belong to the coarsest cubic
torus. Frequencies separated by a reciprocal coarse period restrict
to the same character there. -/
namespace LQG.Kinematics.CommonVertexWeyl
open Lean.Grind

/-- An index on an even periodic grid has two lifts of its index on
the half grid. These are the two zeros of the centered sine, not two
independently introduced particle types. -/
def liftCell (n : Nat) (s : Bool) (r : Nat) : Nat :=
  if s then r+n else r

theorem half_grid_surj {n j : Nat} (hj : j < 2*n) :
    ∃ (r : Nat) (s : Bool), r<n ∧ liftCell n s r=j := by
  by_cases h : j<n
  · exact ⟨j,false,h,rfl⟩
  · exact ⟨j-n,true,by omega,by simp [liftCell]; omega⟩

theorem half_grid_inj {n r u : Nat} (hr : r<n) (hu : u<n)
    (s t : Bool) (h : liftCell n s r=liftCell n t u) :
    s=t ∧ r=u := by
  cases s <;> cases t <;> simp_all [liftCell] <;> omega

/-- N_1=2n sites per edge, N_m=mN_1. Adding the fine half-period
m*n to a momentum index changes its restriction to the old vertices
by precisely the coarse Nyquist character if m is odd. -/
def folds (n d : Int) : Prop := ∃ k : Int, d=(2*n)*k

theorem half_period_folds_iff (n m : Int) (hn : 0<n) :
    folds n (n*m) ↔ ∃ k : Int, m=2*k := by
  constructor
  · rintro ⟨k,h⟩
    have hz : n*(m-2*k)=0 := by grind
    rcases Int.mul_eq_zero.mp hz with z|z
    · omega
    · exact ⟨k, by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by grind⟩

theorem no_odd_alias (n s : Int) (hn : 0<n) :
    ¬ folds n (n*(2*s+1)) := by
  intro h
  obtain ⟨k,hk⟩ := (half_period_folds_iff n (2*s+1) hn).mp h
  omega

variable {R : Type} [CommRing R]
def branch (b : Bool) (x : R) := if b then -x else x

/-- Sine changes sign at a half-period while its dispersion is
unchanged. This verifies the algebraic invariance for all eight
simultaneous coordinate shifts. -/
theorem branch_dispersion (sx sy sz : Bool) (x y z : R) :
    (branch sx x)^2+(branch sy y)^2+(branch sz z)^2=x^2+y^2+z^2 := by
  cases sx <;> cases sy <;> cases sz <;> simp [branch] <;> grind

def star (f : Bool → Bool → Bool → Nat) : Nat :=
  f false false false + f true false false +
  f false true false + f false false true +
  f true true false + f true false true +
  f false true true + f true true true

/-- Coarse momentum q strictly inside its acoustic cell. The three
half-period shifts reach q precisely when each nontrivial coordinate
shift is a coarse reciprocal-period multiple. -/
def visible (evenGrid sx sy sz : Bool) : Bool :=
  evenGrid || !(sx || sy || sz)

/-- At positive p on the first axis, the positive-time numerator
is the ordinary Weyl helicity projector when sx=false and the
opposite projector when sx=true. The names refer to helicity bases,
not to a choice of sign for the Pauli matrices. -/
def counts (evenGrid : Bool) : Nat × Nat :=
  (star (fun sx sy sz => if visible evenGrid sx sy sz && !sx then 1 else 0),
   star (fun sx sy sz => if visible evenGrid sx sy sz && sx then 1 else 0))

theorem even_residues : counts true=(4,4) := by decide
theorem odd_residues : counts false=(1,0) := by decide

/-- The eight-node vector numerator cancels without choosing an
angle; the scalar identity survives. We also give the signed-axis
helicity and trace masses for arbitrary graph weights. -/
theorem opposite_sign_sum (x : R) : (x+x+x+x)+(-x-x-x-x)=0 := by grind
theorem graph_mixture (o e : R) :
    (o + 4*e) + 4*e=o+8*e ∧ (o + 4*e)-4*e=o := by grind
theorem normalized_mass (o e : R) (h:o+e=1) :
    (o + 4*e)+4*e=1+7*e := by grind

/-- Before dividing by the number of uniformly weighted graphs, the
trace is L+7 floor(L/2) and the helicity difference is ceil(L/2). -/
theorem uniform_counts (L : Nat) :
    (L-L/2+4*(L/2))+4*(L/2)=L+7*(L/2) ∧
    (L-L/2+4*(L/2))-4*(L/2)=L-L/2 := by omega

theorem paired_weights : ((1+4:Nat)+4=9) ∧ ((1+4:Nat)-4=1) := by decide
end LQG.Kinematics.CommonVertexWeyl
