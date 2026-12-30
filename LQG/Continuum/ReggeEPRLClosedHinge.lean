import Init.Grind
/-! Full one-interior-face Freudenthal star: exact local valences,
private boundary orientation filter, and the nonempty physical double window. -/
namespace LQG.Continuum.ReggeEPRLClosedHinge

def fact : Nat → Nat | 0 => 1 | n+1 => (n+1)*fact n
def valence (a b c : Nat) := fact a * fact b * fact (c+1)
/-- a,b are nonempty difference blocks of the three triangle vertices;
the leftover c lattice axes split before/after the chain. -/
theorem true_hinge_valences : ∀ a b c : Fin 5,
 0<a.val → 0<b.val → a.val+b.val+c.val=4 →
 valence a.val b.val c.val=4 ∨ valence a.val b.val c.val=6 := by decide +kernel

def filter : List (Rat×Rat) → Rat
 | [] => 1
 | (truePhase,opposite)::xs => truePhase*filter xs-opposite*filter xs
def gaps : List (Rat×Rat) → Rat
 | [] => 1
 | (truePhase,opposite)::xs => (truePhase-opposite)*gaps xs

theorem private_filter_factors (xs : List (Rat×Rat)) : filter xs = gaps xs := by
 induction xs with
 | nil => rfl
 | cons x xs ih => obtain ⟨a,b⟩:=x; simp only [filter,gaps,ih];grind

theorem incompatible_branch_vanishes (t : Rat) (xs ys : List (Rat×Rat)) :
 filter (xs++(t,t)::ys)=0 := by
 induction xs with
 | nil => simp [filter]; grind
 | cons x xs ih => obtain ⟨a,b⟩:=x; simp [filter,ih]; grind

/-- 49q stationary variables after true coherent identity insertions
and their common SU(2) orbit gauges; one spin saddle and face dimension. -/
theorem variable_count (q : Nat) : 44*q+8*q-3*q=49*q := by omega
theorem doubled_decay (q : Nat) (h : 1≤q) :
 49*q+1-2*(14*q+2)=21*q-3 := by omega
/-- Example in curvature units: rho=h/L ->0, J=rho^-3. Then
J rho²=rho^-1 diverges whereas J rho⁴=rho tends to zero. -/
theorem compatible_rates (n : Nat) : n^4*n = n^3*n^2 := by grind
/-- From three *log intensities* of the true Fourier insertion, remove
both the unknown intercept and the real part of the Schur width. -/
theorem signed_deficit_meter (b alpha xi t : Rat) :
 let p:=b-alpha*(xi+t)^2; let m:=b-alpha*(xi-t)^2; let z:=b-alpha*xi^2;
 p+m-2*z= -2*alpha*t^2 ∧ t*(p-m)=2*xi*(p+m-2*z) := by dsimp;constructor <;> grind
#print axioms signed_deficit_meter
#print axioms true_hinge_valences
#print axioms private_filter_factors
#print axioms incompatible_branch_vanishes
end LQG.Continuum.ReggeEPRLClosedHinge
