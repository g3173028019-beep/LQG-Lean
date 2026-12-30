import Std

/-! # Complete affine-image identity at a finite rotating horizon
Magnetic characters are finite Laurent polynomials. Periodize their
coefficients modulo 2(k+2), then project to the true SU(2)_k highest
channel by one centered difference. The proof works for every list of
integrable colours; it does not appeal to approximate cancellation of
large magnetic counts or assume all punctures have spin 1/2. -/
namespace LQG.Phenomenology.RotatingAllImages

def sum2 (f : Int → Int) (s : Int) : Nat → Int
  | 0 => 0
  | n+1 => f s+sum2 f (s+2) n

theorem sum2_last (f : Int → Int) (s : Int) (n : Nat) :
    sum2 f s (n+1)=sum2 f s n+f (s+2*(n:Int)) := by
  induction n generalizing s with
  | zero => simp [sum2]
  | succ n ih =>
    change f s + sum2 f (s+2) (n+1) =
      (f s + sum2 f (s+2) n) + f (s+2*((n+1:Nat):Int))
    rw [ih (s+2)]
    have e : s+2+2*(n:Int) = s+2*((n+1:Nat):Int) := by omega
    rw [e]; omega

theorem telescope (f : Int → Int) (s : Int) (n : Nat) :
    sum2 (fun j=>f j-f (j+2)) s n=f s-f (s+2*(n:Int)) := by
  induction n generalizing s with
  | zero => simp [sum2]
  | succ n ih =>
    rw [sum2,ih]
    push_cast; grind

theorem shift_difference (f : Int → Int) (s : Int) (n : Nat) :
    sum2 f s n-sum2 f (s+2) n=f s-f (s+2*(n:Int)) := by
  induction n generalizing s with
  | zero => simp [sum2]
  | succ n ih =>
    have right:=sum2_last f (s+2) n
    rw [right]
    simp only [sum2]
    push_cast; grind

def period (k : Nat) : Int := 2*((k:Int)+2)
def Even (f : Int → Int) : Prop := ∀ j, f (-j)=f j
def Periodic (k : Nat) (f : Int→Int) : Prop := ∀ j, f (j+period k)=f j

theorem reflected_sum (f : Int → Int) (ev : Even f) (s : Int) (n : Nat) :
    sum2 f (-s-2*(n:Int)) (n+1)=sum2 f s (n+1) := by
  induction n generalizing s with
  | zero => simpa [sum2] using ev s
  | succ n ih =>
    rw [sum2_last f s (n+1)]
    conv => lhs; rw [sum2]
    have h1 : -s-2*((n+1:Nat):Int) = -(s+2*((n+1:Nat):Int)) := by omega
    have h2 : -s-2*((n+1:Nat):Int)+2 = -s-2*(n:Int) := by omega
    rw [h2,h1,ev,ih]; omega

theorem periodic_sum (f : Int→Int) (k : Nat) (per : Periodic k f)
    (s : Int) (n : Nat) : sum2 f (s+period k) n=sum2 f s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [sum2,sum2,per]
    have e : s+period k+2=(s+2)+period k := by omega
    rw [e,ih]

def magStep (a : Nat) (f : Int→Int) (c : Int) :=
  sum2 f (c-(a:Int)) (a+1)

def polar (f : Int→Int) (c : Int) := f c-f (c+2)

theorem char_sym (a : Nat) (f : Int→Int) (h : Even f) :
    Even (magStep a f) := by
  intro j
  unfold magStep
  have q := reflected_sum f h (j-(a:Int)) a
  have e : -(j-(a:Int))-2*(a:Int)= -j-(a:Int) := by omega
  rw [e] at q; exact q

theorem char_per (k a : Nat) (f : Int→Int) (h : Periodic k f) :
    Periodic k (magStep a f) := by
  intro j
  unfold magStep
  have e : j+period k-(a:Int)=(j-(a:Int))+period k := by omega
  rw [e,periodic_sum f k h]

def low (a c : Nat) : Int := if a≤c then (c:Int)-(a:Int) else (a:Int)-(c:Int)
def width (k a c : Nat) : Nat := min (min a c) (min (k-a) (k-c))
def fuse (k a c : Nat) (F : Int→Int) : Int :=
  sum2 F (low a c) (width k a c+1)

theorem last_height (k a c : Nat) (ha : a≤k) (hc : c≤k) :
    low a c + 2*(width k a c:Int) =
       if a+c≤k then (c:Int)+(a:Int) else 2*(k:Int)-(c:Int)-(a:Int) := by
  unfold low width; split <;> split <;> omega

/-- One *full arbitrary-colour* finite-level fusion row equals the
periodic magnetic difference. Upper reflection sends U+2 to
−(c+a+2) modulo exactly 2(k+2), including c=k. -/
theorem actual_color_row (k a c : Nat) (ha : a≤k) (hc : c≤k)
    (M : Int→Int) (ev : Even M) (per : Periodic k M) :
    fuse k a c (polar M) = polar (magStep a M) (c:Int) := by
  unfold fuse polar
  rw [telescope]
  unfold magStep
  have hs : (c:Int)+2-(a:Int)=((c:Int)-(a:Int))+2 := by omega
  rw [hs,shift_difference]
  have hl : M (low a c)=M ((c:Int)-(a:Int)) := by
    unfold low; split
    · rfl
    · rw [show (a:Int)-(c:Int)= -((c:Int)-(a:Int)) by omega,ev]
  have he:=last_height k a c ha hc
  have e1 : low a c+2*((width k a c+1:Nat):Int)=low a c+2*(width k a c:Int)+2 := by omega
  have e2 : (c:Int)-(a:Int)+2*((a+1:Nat):Int)=(c:Int)+(a:Int)+2 := by omega
  rw [hl,e1,e2,he]
  split
  next => rfl
  next =>
    have eq : 2*(k:Int)-(c:Int)-(a:Int)+2 =
        -((c:Int)+(a:Int)+2)+period k := by unfold period; omega
    rw [eq,per,ev]

/-- Concrete periodic vacuum, not an arbitrary magnetic source. -/
def vacuum (k : Nat) (j : Int) : Int := if period k ∣ j then 1 else 0

theorem vacuum_even (k : Nat) : Even (vacuum k) := by
  intro j; unfold vacuum; simp

theorem vacuum_per (k : Nat) : Periodic k (vacuum k) := by
  intro j
  have h : (period k ∣ j+period k) ↔ (period k ∣ j) := by
    constructor
    · intro p
      have q:=Int.dvd_sub p (Int.dvd_refl (period k))
      simpa using q
    · intro p; exact Int.dvd_add p (Int.dvd_refl _)
  simp [vacuum,h]

def magnetic (k : Nat) : List Nat → Int→Int
  | [] => vacuum k
  | a::rest => magStep a (magnetic k rest)

theorem magnetic_sym_per (k : Nat) (w : List Nat) :
    Even (magnetic k w) ∧ Periodic k (magnetic k w) := by
  induction w with
  | nil => exact ⟨vacuum_even k,vacuum_per k⟩
  | cons a w ih => exact ⟨char_sym a _ ih.1,char_per k a _ ih.2⟩

theorem vacuum_channel (k c : Nat) (hc : c≤k) :
    polar (vacuum k) (c:Int) = (if c=0 then 1 else 0) := by
  have hk : 0<period k := by unfold period; omega
  have lo : 0<(c:Int)+2 := by omega
  have hi : (c:Int)+2<period k := by unfold period; omega
  have n2 : ¬period k ∣ (c:Int)+2 := by
    intro h; have h':=Int.le_of_dvd lo h; omega
  unfold polar vacuum
  by_cases h:c=0
  · subst c; simp at *; simp [n2]
  · have pos : 0<(c:Int) := by omega
    have hn:¬period k ∣ (c:Int) := by
      intro t; have h':=Int.le_of_dvd pos t; omega
    simp [hn,n2,h]

/-- The computed expression has correct vacuum initial data and every
true finite fusion row, at every length, for the actual periodic
magnetic coefficient table of that puncture list. -/
theorem image_recursion (k a c : Nat) (w : List Nat) (ha : a≤k) (hc : c≤k) :
    polar (magnetic k (a::w)) (c:Int)=
      fuse k a c (polar (magnetic k w)) := by
  have h:=magnetic_sym_per k w
  exact (actual_color_row k a c ha hc _ h.1 h.2).symm

end LQG.Phenomenology.RotatingAllImages
#print axioms LQG.Phenomenology.RotatingAllImages.actual_color_row
#print axioms LQG.Phenomenology.RotatingAllImages.vacuum_channel
#print axioms LQG.Phenomenology.RotatingAllImages.image_recursion
