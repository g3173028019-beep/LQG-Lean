import Std

/-! # Positivity of every actual dephased static contour residue
The source integrand for the static spin is (t/sin t)^(n−2) times
sinh(s(π+t))^n. Positivity of the reciprocal-sinc coefficients is not
assumed: the tangent/secant ODE recurrences and the true doubled-angle
identity determine it. This supplies the noncancellation step for the
signed ensemble in arbitrarily high puncture sectors. -/
namespace LQG.Phenomenology.SelfDualPositivePhase
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
abbrev Seq (R:Type) := Nat → R

def tail (a b : Seq R) (n : Nat) : Nat → R
  | 0 => 0
  | i+1 => a (i+1)*b (n-(i+1))+tail a b n i

def conv (a b:Seq R) (n:Nat) := a 0*b n+tail a b n n

def count : Nat → R
  | 0 => 0
  | i+1 => count i+1

def unit : Seq R
  | 0 => 1
  | _+1 => 0

def powSeq (a:Seq R) : Nat → Seq R
  | 0 => unit
  | i+1 => conv a (powSeq a i)

theorem count_nonneg (n:Nat) : (0:R)≤count n := by
  induction n with
  | zero => unfold count; grind
  | succ n ih => simp only [count]; grind

theorem pow2_nonzero (n:Nat) : (1:R)≤2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem tail_nonneg (a b:Seq R) (n k:Nat) (hk:k≤n)
    (aa:∀i, 0<i → i≤k → 0≤a i) (bb:∀i, i<n → 0≤b i) : 0≤tail a b n k := by
  induction k with
  | zero => unfold tail; grind
  | succ k ih =>
    have t:=ih (by omega) (fun i hi hl=>aa i hi (by omega))
    have p:=OrderedRing.mul_nonneg (aa (k+1) (by omega) (by omega))
                (bb (n-(k+1)) (by omega))
    simp only [tail]; grind

theorem conv_nonneg (a b:Seq R)(n:Nat) (aa:∀i,i≤n→0≤a i) (bb:∀i,i≤n→0≤b i) :
   0≤conv a b n := by
  have b0:=OrderedRing.mul_nonneg (aa 0 (by omega)) (bb n (by omega))
  have t:=tail_nonneg a b n n (by omega) (fun i _ h=>aa i h) (fun i h=>bb i (by omega))
  unfold conv; grind

theorem conv_pos (a b:Seq R) (n:Nat) (aa:∀i,0≤a i) (az:0<a 0) (bb:∀i,0<b i) :
   0<conv a b n := by
  have h:=OrderedRing.mul_pos az (bb n)
  have t:=tail_nonneg a b n n (by omega) (fun i _ _=>aa i) (fun i _=>by have:=bb i; grind)
  unfold conv; grind

/-- These are formal Taylor identities for tan'=1+tan², sec'=sec·tan,
and (2t)/sin(2t)=(t/sin t)sec t. The last recurrence removes its
own highest coefficient; no assumption that inverse-sinc has positive
Taylor coefficients is used. -/
theorem actual_sinc_inv (T E X:Seq R) (t0:T 0=0) (e0:E 0=1) (x0:X 0=1)
    (tanODE: ∀n, count (n+1)*T (n+1)=unit n+conv T T n)
    (secODE: ∀n, count (n+1)*E (n+1)=conv E T n)
    (dbl: ∀n, (2^(n+1)-1)*X (n+1)=tail E X (n+1) (n+1)) :
    ∀n,0≤T n ∧ 0≤E n ∧ 0≤X n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [t0,e0,x0]; grind
    | succ n =>
      have tp:=conv_nonneg T T n (fun i h=>(ih i (by omega)).1) (fun i h=>(ih i (by omega)).1)
      have ep:=conv_nonneg E T n (fun i h=>(ih i (by omega)).2.1) (fun i h=>(ih i (by omega)).1)
      have u:(0:R)≤unit n := by cases n <;> simp [unit] <;> grind
      have t:=tanODE n; have e:=secODE n
      have pos:(0:R)<count (n+1) := by have:=count_nonneg (R:=R) n; simp only [count]; grind
      have lift (x:R) (hx:0≤count (n+1)*x) : 0≤x := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp; grind
      have ht:=lift _ (show 0≤count (n+1)*T (n+1) by grind)
      have he:=lift _ (show 0≤count (n+1)*E (n+1) by grind)
      have eu:∀ i, 0<i→i≤n+1→0≤E i := by
        intro i _ hi; by_cases eq:i=n+1
        · simpa [eq] using he
        · exact (ih i (by omega)).2.1
      have tx:=tail_nonneg E X (n+1) (n+1) (by omega) eu (fun i hi=>(ih i hi).2.2)
      have xp:(0:R)<2^(n+1)-1 := by have:=pow2_nonzero (R:=R) n; rw [Semiring.pow_succ]; grind
      refine ⟨ht,he,?_⟩
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left xp).mp
      have hh:=dbl n; grind

theorem power_nonneg (a:Seq R)(ha:∀i,0≤a i) : ∀m n,0≤powSeq a m n := by
  intro m; induction m with
  | zero => intro n; cases n <;> simp [powSeq,unit] <;> grind
  | succ m ih => intro n; exact conv_nonneg a _ n (fun i _=>ha i) (fun i _=>ih i)

theorem power_constant (a:Seq R)(h:0<a 0) : ∀m,0<powSeq a m 0 := by
  intro m; induction m with
  | zero => simp [powSeq,unit]; grind
  | succ m ih => have p:=OrderedRing.mul_pos h ih; simp [powSeq,conv,tail]; grind

theorem power_strict (a:Seq R)(h:∀i,0<a i) : ∀m n,0<powSeq a (m+1) n := by
  intro m; induction m with
  | zero =>
    intro n
    cases n with
    | zero => simp [powSeq,conv,tail,unit]; have:=h 0; grind
    | succ n =>
      have aa:∀i,0≤a i := fun i=>by have:=h i; grind
      have u:∀i,i<n+1→(0:R)≤unit i := by intro i _; cases i <;> simp [unit] <;> grind
      have rem:=tail_nonneg a unit (n+1) n (by omega) (fun i _ _=>aa i) u
      simp only [powSeq,conv,unit,tail,Nat.sub_self]; have:=h (n+1); grind
  | succ m ih =>
    intro n; apply conv_pos <;> first | exact h 0 | exact ih | (intro i; have:=h i; grind)

/-- For n=m+3, every true residue divided by 2 and by its known phase
has strictly positive sign. The only nonalgebraic input is identification
of the stated trigonometric jets with their real analytic functions. -/
theorem all_static_residues (T E X B:Seq R) (t0:T 0=0) (e0:E 0=1) (x0:X 0=1)
    (tanODE:∀n,count (n+1)*T (n+1)=unit n+conv T T n)
    (secODE:∀n,count (n+1)*E (n+1)=conv E T n)
    (dbl:∀n,(2^(n+1)-1)*X (n+1)=tail E X (n+1) (n+1))
    (puncture:∀i,0<B i) (m:Nat) :
    0<conv (powSeq X (m+1)) (powSeq B (m+3)) m := by
  have hx:=actual_sinc_inv T E X t0 e0 x0 tanODE secODE dbl
  apply conv_pos
  · exact power_nonneg X (fun i=>(hx i).2.2) (m+1)
  · apply power_constant; rw [x0]; grind
  · exact power_strict B puncture (m+2)
end LQG.Phenomenology.SelfDualPositivePhase
#print axioms LQG.Phenomenology.SelfDualPositivePhase.actual_sinc_inv
#print axioms LQG.Phenomenology.SelfDualPositivePhase.all_static_residues
