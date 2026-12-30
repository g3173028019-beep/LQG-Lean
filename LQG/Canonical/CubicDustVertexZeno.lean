import Std

namespace LQG.Canonical.CubicDustVertexZeno

def total {A : Type} : List A → (A → Rat) → Rat
  | [], _ => 0
  | x::xs, f => f x + total xs f

theorem totalZero {A : Type} (xs : List A) : total xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih] <;> grind

theorem totalAdd {A : Type} (xs : List A) (f g : A → Rat) :
    total xs (fun a => f a+g a)=total xs f+total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total,ih]; grind

theorem mulTotal {A : Type} (xs : List A) (s : Rat) (f : A → Rat) :
    s*total xs f=total xs (fun a => s*f a) := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    change s*(f x+total xs f)=s*f x+total xs (fun a => s*f a)
    rw [← ih]
    grind

theorem twoCuts {A B : Type} (xs : List A) (ys : List B) (w : A → B → Rat) :
    total xs (fun a => total ys (w a))=total ys (fun b => total xs (fun a => w a b)) := by
  induction xs with
  | nil => simp only [total,totalZero]
  | cons x xs ih =>
    change total ys (w x)+total xs (fun a => total ys (w a)) =
      total ys (fun b => w x b+total xs (fun a => w a b))
    rw [ih,totalAdd]

def left {A B : Type} (xs : List A) (a : A → A → Rat) (w : A → B → Rat)
    (x : A) (y : B) := total xs (fun i => a x i*w i y)

def right {A B : Type} (ys : List B) (b : B → B → Rat) (w : A → B → Rat)
    (x : A) (y : B) := total ys (fun j => b y j*w x j)

/-- Genuine finite tensor-factor matrices commute even on arbitrary
entangled intertwiner amplitudes w, not only on product vectors. -/
theorem vertexCommutes {A B : Type} (xs : List A) (ys : List B)
    (a : A → A → Rat) (b : B → B → Rat) (w : A → B → Rat) (x : A) (y : B) :
    left xs a (right ys b w) x y=right ys b (left xs a w) x y := by
  unfold left right
  simp only [mulTotal]
  rw [twoCuts xs ys]
  congr 1
  funext j
  congr 1
  funext i
  grind

/-- A normalized cut cup inserts the identity on a boundary spin of
dimension d: the old-intertwiner readout is a normalized partial trace,
not the value at one arbitrarily selected magnetic index. -/
theorem cutNormalization {A : Type} (xs : List A) (d : Rat) (hd : d≠0)
    (w : A → Rat) : d*total xs (fun a => d⁻¹*w a)=total xs w := by
  rw [mulTotal]
  congr 1
  funext a
  grind

/-- Bilinear cancellation of disconnected coefficients in the
return-loss cumulant. Single vertex leakage terms need not be equal. -/
theorem connectedLoss (aa bb ab ba la lb : Rat) :
    ((aa+la)+(bb+lb)+ab+ba)-(aa+bb+ab+ba)=la+lb := by grind

end LQG.Canonical.CubicDustVertexZeno
