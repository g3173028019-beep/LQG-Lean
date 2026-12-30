import Std

/-! Extract the fully recorded history as a mixed finite difference of
genuine coherent phase settings. The proof has arbitrary depth and
does not assume the intervening physical propagators commute. -/
namespace LQG.Canonical.CubicDustCoherentRelay

structure C where
  re : Rat
  im : Rat
deriving DecidableEq
def add (a b : C) : C := ⟨a.re+b.re,a.im+b.im⟩
def sub (a b : C) : C := ⟨a.re-b.re,a.im-b.im⟩
def mul (a b : C) : C := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def one : C := ⟨1,0⟩
def pow (z : C) : Nat → C
  | 0 => one
  | n+1 => mul z (pow z n)
private theorem subtractAffine (a b u v z : C) :
    sub (add a (mul z u)) (add b (mul z v)) =
    add (sub a b) (mul z (sub u v)) := by
  cases a;cases b;cases u;cases v;cases z
  congr 1 <;> simp [sub,add,mul] <;> grind
private theorem extractRow (a p u v c : C) :
    sub (add a (mul v (mul p c))) (add a (mul u (mul p c))) =
      mul (mul (sub v u) p) c := by
  cases a;cases p;cases u;cases v;cases c
  congr 1 <;> simp [sub,add,mul] <;> grind

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n
inductive History : Nat → Type
  | last (a : C) : History 0
  | gate {n : Nat} (no yes : History n) : History (n+1)
def selected : {n : Nat} → History n → C
  | _, .last a => a
  | _, .gate _ yes => selected yes
def run (u v : C) : {n : Nat} → History n → Bits n → C
  | _, .last a, _ => a
  | _, .gate no yes, (s,tail) =>
      add (run u v no tail) (mul (if s then v else u) (run u v yes tail))
def diff : {n : Nat} → (Bits n → C) → C
  | 0, f => f ()
  | n+1, f => sub (diff (n:=n) (fun ss => f (true,ss)))
                     (diff (n:=n) (fun ss => f (false,ss)))

private theorem affine (n : Nat) (f g : Bits n→C) (z : C) :
    diff (n:=n) (fun ss=>add (f ss) (mul z (g ss))) =
      add (diff (n:=n) f) (mul z (diff (n:=n) g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diff]
    rw [ih (fun s=>f (true,s)) (fun s=>g (true,s)),
        ih (fun s=>f (false,s)) (fun s=>g (false,s))]
    exact subtractAffine _ _ _ _ _

/-- For endpoints u=1,v=e^(iδ), this isolates coefficient
P_L U_L ... P₁ U₁ at every finite L via 2^L *real* protocols.
There is no assumption that controls at different clock times commute. -/
theorem phaseSelection {n : Nat} (p : History n) (u v : C) :
    diff (n:=n) (run u v p)=mul (pow (sub v u) n) (selected p) := by
  induction p with
  | last a =>
    cases a
    simp [diff,run,selected,pow,one,mul]
    congr 1 <;> grind
  | @gate n no yes ix iy =>
    simp only [diff,run,selected,pow,Bool.false_eq_true,if_false,if_true]
    rw [affine n (run u v no) (run u v yes) v,
        affine n (run u v no) (run u v yes) u, iy]
    exact extractRow _ _ _ _ _
end LQG.Canonical.CubicDustCoherentRelay
