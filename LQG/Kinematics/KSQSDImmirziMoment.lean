import Std
import Lean.Elab.Tactic.Grind
/-! Full noncommuting Hamiltonian moments at a genuine one-parameter
coupling.  The polynomial argument concerns exact entries, not truncation
of the Lorentzian operator. We use ordinary lists in ascending degree. -/
namespace LQG.Kinematics.KSQSDImmirziMoment
open Lean.Grind
section Polynomial
variable {F : Type} [Field F]

def ev : List F → F → F
  | [], _ => 0
  | a :: p, x => a + x * ev p x

def quotient (a : F) : List F → List F
  | [] => []
  | [_] => []
  | _ :: b :: p => ev (b :: p) a :: quotient a (b :: p)

theorem divdiff (p : List F) (a x : F) :
    ev p x - ev p a = (x-a) * ev (quotient a p) x := by
  induction p with
  | nil => simp [ev, quotient]; grind
  | cons c p ih =>
    cases p with
    | nil => simp [ev, quotient]; grind
    | cons b q =>
      change c + x * ev (b :: q) x - (c + a * ev (b :: q) a) =
        (x-a) * (ev (b :: q) a + x * ev (quotient a (b :: q)) x)
      grind

theorem quotient_len (p : List F) (a : F) :
    (quotient a p).length + 1 = max 1 p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [quotient, List.length_cons] at *
      omega

/-- A nonvanishing sample, even at a nonphysical interpolation value,
bounds the number of distinct physical cancellations. -/
theorem roots_lt (xs : List F) (p : List F) (z : F) (hz : ev p z ≠ 0)
    (hd : xs.Nodup) (hr : ∀ x ∈ xs, ev p x = 0) : xs.length < p.length := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => exact False.elim (hz rfl)
    | cons a q => simp
  | cons a xs ih =>
    have h0 : ev p a = 0 := hr a (by simp)
    have hq : ev (quotient a p) z ≠ 0 := by
      intro h
      have := divdiff p a z
      grind
    obtain ⟨hn, hd'⟩ := List.nodup_cons.mp hd
    have hs : ∀ x ∈ xs, ev (quotient a p) x = 0 := by
      intro x hx
      have h1 : ev p x = 0 := hr x (List.mem_cons_of_mem _ hx)
      have h2 : x ≠ a := by intro h; exact hn (h ▸ hx)
      have := divdiff p a x
      grind
    have hg := ih (quotient a p) hq hd' hs
    have hl := quotient_len p a
    have hp : p.length ≠ 0 := by
      intro he
      have hp' := List.length_eq_zero_iff.mp he
      subst p
      exact hz rfl
    simp only [List.length_cons]
    omega
end Polynomial

section WordPolynomials
variable {F X : Type} [Field F]

def addP : List F → List F → List F
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c+d) :: addP p q

theorem addP_ev (p q : List F) (x : F) :
    ev (addP p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addP, ev]; grind
  | cons c p ih =>
    cases q with
    | nil => simp [addP, ev]; grind
    | cons d q =>
      change (c+d) + x * ev (addP p q) x = (c+x*ev p x) + (d+x*ev q x)
      have := ih q
      grind

theorem addP_len (p q : List F) :
    (addP p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addP]
  | cons c p ih =>
    cases q with
    | nil => simp [addP]
    | cons d q =>
      change (addP p q).length+1 = max (p.length+1) (q.length+1)
      have := ih q
      omega

/-- Think of x as a test bra; E and T pull that bra back along the
actual linear operators. No finite basis or commutation is assumed. -/
def wordCoeffs (source : X → F) (E T : X → X) : Nat → X → List F
  | 0, x => [source x]
  | n+1, x => addP (wordCoeffs source E T n (E x))
                    (0 :: wordCoeffs source E T n (T x))

def wordEval (source : X → F) (E T : X → X) (t : F) : Nat → X → F
  | 0, x => source x
  | n+1, x => wordEval source E T t n (E x) + t * wordEval source E T t n (T x)

theorem wordCoeffs_len (source : X → F) (E T : X → X) (n : Nat) (x : X) :
    (wordCoeffs source E T n x).length = n+1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [wordCoeffs, addP_len, ih]

theorem word_correct (source : X → F) (E T : X → X) (t : F) (n : Nat) (x : X) :
    ev (wordCoeffs source E T n x) t = wordEval source E T t n x := by
  induction n generalizing x with
  | zero => simp [wordCoeffs, ev, wordEval]; grind
  | succ n ih => simp [wordCoeffs, addP_ev, ev, ih, wordEval]; grind

theorem true_word_root_bound (source : X → F) (E T : X → X) (n : Nat)
    (x : X) (h0 : wordEval source E T 0 n x ≠ 0)
    (ts : List F) (hn : ts.Nodup) (hr : ∀ t ∈ ts, wordEval source E T t n x = 0) :
    ts.length ≤ n := by
  have h := roots_lt ts (wordCoeffs source E T n x) 0 (by simpa [word_correct] using h0)
    hn (by simpa [word_correct] using hr)
  rw [wordCoeffs_len] at h
  omega

/-- In a no-erasure original E±1, T±2 chart, a moment of order r
landing at grade r from the bare root has an even number of Lorentzian
factors: exactly two per reversed E plus four per reversed T. -/
theorem grade_count (ep em tp tm r : Nat)
    (hlen : ep+em+tp+tm=r)
    (hgrade : ep+2*tp=r+em+2*tm) : tp+tm=2*(em+2*tm) := by omega

end WordPolynomials

section Words
variable {F V : Type} [Field F]
/-- Interpreted on a true graph-graded finite collar; no commutation
between E and T, or between them and the volume wings, is required. -/
def moments (plus : V → V → V) (scale : F → V → V)
    (E T : V → V) (x : F) (v : V) : Nat → V
  | 0 => v
  | n+1 => let w := moments plus scale E T x v n
           plus (E w) (scale x (T w))

theorem at_zero (plus : V → V → V) (scale : F → V → V)
    (E T : V → V) (v : V) (zero : V) (hz : ∀ w, scale 0 w = zero)
    (ha : ∀ w, plus w zero = w) (n : Nat) :
    moments plus scale E T 0 v n = Nat.repeat E n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [moments, hz, ha, Nat.repeat, ih]
end Words

/-- Physical coupling map x=1+β⁻² is injective on the positive
real branch (encoded without ordered-field division here). -/
theorem coupling_injective {u v a : Rat}
    (hu : 0<u) (hv : 0<v)
    (h : a*u*u = u*u + 1) (h' : a*v*v = v*v + 1) : u=v := by
  have hh : u*u = v*v := by grind
  have hp : u + v ≠ 0 := by grind
  have he : (u-v)*(u+v)=0 := by grind
  have hc : u-v=0 ∨ u+v=0 := (Rat.mul_eq_zero).mp he
  grind

#print axioms roots_lt
#print axioms true_word_root_bound
#print axioms grade_count
#print axioms at_zero
#print axioms coupling_injective
end LQG.Kinematics.KSQSDImmirziMoment
