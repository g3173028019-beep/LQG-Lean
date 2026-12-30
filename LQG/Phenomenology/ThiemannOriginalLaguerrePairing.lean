import Std

/-! # Original-volume Laguerre rows: exact all-degree physical Gram
The normalized radial image of tape site |ν|=4(n+1) is
  -X exp(-X/2) L_n^1(X)/√(n+1),   dX/X.
We construct n! L_n^1 from its Rodrigues differential operator, not
an assumed orthonormal-family interface.  The resulting integral inner
product of unnormalized rows is a bilinear pairing of actual finite
polynomials with exponential moments ∫X^j exp(-X)dX=j!.  Every
coefficient, orthogonality zero, and diagonal (n+1)! n! is proved here.
Only the elementary physical integral-to-factorial and change of
variables remain outside this core leaf; the factorials are not free
moment data in any theorem below. -/
namespace LQG.Phenomenology.OriginalLaguerrePairing

abbrev Poly := List (Nat × Int)

def ev (p : Poly) (f : Nat → Int) : Int :=
  match p with
  | [] => 0
  | (d,c)::t => c*f d+ev t f

def fac : Nat → Int
  | 0 => 1
  | n+1 => (↑(n+1):Int)*fac n

def sgn : Nat → Int
  | 0 => 1
  | n+1 => - sgn n

/-- Passing one e^X d/dX e^-X derivative through X^(h+1)
gives (h+1+X d/dX-X) on the remaining polynomial. -/
def rodStep (h : Nat) : Poly → Poly
  | [] => []
  | (d,c)::t => (d,(↑(h+1+d):Int)*c)::(d+1,-c)::rodStep h t

/-- X^(-h) e^X (d/dX)^r [exp(-X) X^(h+r)]. -/
def rod : (h r : Nat) → Poly
  | _,0 => [(0,1)]
  | h,r+1 => rodStep h (rod (h+1) r)

theorem ev_add (p : Poly) (f g : Nat → Int) :
    ev p (fun d => f d+g d)=ev p f+ev p g := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rcases a with ⟨d,c⟩
    simp only [ev,ih]
    grind

theorem ev_smul (p : Poly) (c : Int) (f : Nat → Int) :
    ev p (fun d => c*f d)=c*ev p f := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rcases a with ⟨d,b⟩
    simp only [ev,ih]
    grind

theorem ev_congr (p : Poly) (f g : Nat → Int) (h : ∀ d,f d=g d) :
    ev p f=ev p g := congrArg (ev p) (funext h)

theorem ev_step (p : Poly) (h : Nat) (f : Nat → Int) :
    ev (rodStep h p) f = ev p (fun d => (↑(h+1+d):Int)*f d-f (d+1)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨d,c⟩
    simp only [rodStep,ev,ih]
    grind

/-- Signed falling derivative of a monomial test, including annihilation
when the number of integrations by parts exceeds its degree. -/
def signedFall : Nat → Nat → Int
  | 0,_ => 1
  | _+1,0 => 0
  | r+1,j+1 => -(↑(j+1):Int)*signedFall r j

theorem signedFall_small (r j : Nat) (small : j<r) : signedFall r j=0 := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp [signedFall,ih j (by omega)]

theorem signedFall_self (n : Nat) : signedFall n n = sgn n*fac n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [signedFall,sgn,fac,ih]; grind

theorem sgn_square (n : Nat) : sgn n*sgn n=1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [sgn]; grind

/-- The signed factorial moments of the true Rodrigues row, by direct
recursion.  In particular the first r ordinary polynomial moments
vanish; no orthogonality is stipulated. -/
theorem row_moment (h r j : Nat) :
    ev (rod h r) (fun d => fac (j+h+d))=signedFall r j*fac (j+h) := by
  induction r generalizing j h with
  | zero => simp [rod,ev,signedFall]
  | succ r ih =>
    rw [rod,ev_step]
    have one (d:Nat) :
        (↑(h+1+d):Int)*fac (j+h+d)-fac (j+h+(d+1))
          = -(↑j:Int)*fac (j+h+d) := by
      rw [show j+h+(d+1)=(j+h+d)+1 by omega, fac]
      push_cast
      grind
    rw [ev_congr _ _ _ one, ev_smul]
    cases j with
    | zero => simp [signedFall]
    | succ j =>
      have ee : (fun d => fac ((j+1)+h+d))=(fun d => fac (j+(h+1)+d)) := by
        funext d; congr 1; omega
      rw [ee,ih]
      simp only [signedFall]
      rw [show j+(h+1)=j+1+h by omega]
      grind

/-- If all lower monomial probes vanish, evaluation of the Rodrigues
row sees exactly its actual leading coefficient (-1)^r. -/
theorem leading (h r : Nat) (f : Nat → Int) (zero : ∀ j,j<r → f j=0) :
    ev (rod h r) f=sgn r*f r := by
  induction r generalizing h f with
  | zero => simp [rod,ev,sgn]
  | succ r ih =>
    rw [rod,ev_step,ih]
    · simp [sgn,zero r (by omega)]; grind
    · intro j hj
      simp [zero j (by omega),zero (j+1) (by omega)]

/-- The unnormalized Gram of the radial polynomial factors under the
weight X exp(-X)dX.  Both rows may be arbitrary finite polynomials. -/
def gram (p q : Poly) : Int :=
  ev p (fun i => ev q (fun d => fac (i+1+d)))

theorem gram_swap (p q : Poly) : gram p q=gram q p := by
  induction p with
  | nil =>
    unfold gram
    have z:=ev_smul q 0 (fun _ => (0:Int))
    simpa [ev] using z.symm
  | cons a p ih =>
    rcases a with ⟨i,c⟩
    unfold gram at ih ⊢
    change c*ev q (fun d => fac (i+1+d)) + _ =
      ev q (fun k => c*fac (k+1+i)+ev p (fun j => fac (k+1+j)))
    rw [ev_add,ev_smul,ih]
    have eq:(fun d => fac (i+1+d))=(fun d => fac (d+1+i)) := by
      funext d; congr 1; omega
    rw [eq]

/-- Full exact physical Gram before the n! and √(n+1) normalization.
This includes general nonconsecutive and off-diagonal volume labels. -/
theorem original_row_gram (m n : Nat) :
    gram (rod 1 m) (rod 1 n) =
       if m=n then fac m*fac (m+1) else 0 := by
  have half (i j : Nat) (le : i≤j) :
      gram (rod 1 i) (rod 1 j)=if i=j then fac i*fac (i+1) else 0 := by
    unfold gram
    have lower : ∀ k,k<i → ev (rod 1 j) (fun d => fac (k+1+d))=0 := by
      intro k hk
      rw [row_moment,signedFall_small j k (by omega)]; simp
    rw [leading _ _ _ lower,row_moment]
    by_cases eq:i=j
    · subst j
      rw [signedFall_self]
      have step:=sgn_square i
      simp only
      grind
    · rw [signedFall_small j i (by omega),ite_eq_right eq]
      simp
  by_cases le:m≤n
  · exact half m n le
  · rw [gram_swap,half n m (by omega),ite_eq_right (by omega : n≠m),ite_eq_right (by omega : m≠n)]

end LQG.Phenomenology.OriginalLaguerrePairing
#print axioms LQG.Phenomenology.OriginalLaguerrePairing.row_moment
#print axioms LQG.Phenomenology.OriginalLaguerrePairing.original_row_gram
