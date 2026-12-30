import Lean

/-! Weighted Wick comparison for the genuine contact-ordered graph
alphabet after maximum-spin parallel-link refinement. The physical
trace-monoid identification and spectral limit are in the companion
analytic note. -/
namespace LQG.Geometry.ALMParallelBundleGaussianFluctuation
open Lean.Grind

def mass {A : Type} (xs : List A) (w : A → Rat) : Rat :=
  (xs.map w).sum

theorem massNonneg {A : Type} (xs : List A) (w : A → Rat)
    (h : ∀ a, 0≤w a) : 0≤mass xs w := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := h a
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem massAdd {A : Type} (xs : List A) (f g : A → Rat) :
    mass xs (fun a => f a+g a)=mass xs f+mass xs g := by
  induction xs with
  | nil => simp [mass] <;> grind
  | cons a xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem massScale {A : Type} (xs : List A) (f : A → Rat) (c : Rat) :
    mass xs (fun a => c*f a)=c*mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem massMono {A : Type} (xs : List A) (f g : A → Rat)
    (h : ∀ a, f a≤g a) : mass xs f≤mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := h a
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

def eventMass {A : Type} (xs : List A) (w : A → Rat) (p : A → Bool) : Rat :=
  mass xs (fun a => if p a then w a else 0)

theorem eventComplement {A : Type} (xs : List A) (w : A → Rat) (p : A → Bool) :
    eventMass xs w p + eventMass xs w (fun a => !(p a))=mass xs w := by
  unfold eventMass
  rw [← massAdd]
  congr 1
  funext a
  cases hpa : p a <;> simp [hpa] <;> grind

/-- Weighted union bound without introducing independence between
graph amplitudes. Independence is used only for the combinatorial
sampling of Wick-pair labels. -/
theorem eventUnion {A : Type} (xs : List A) (w : A → Rat)
    (p q : A → Bool) (hw : ∀ a,0≤w a) :
    eventMass xs w (fun a => p a || q a) ≤
      eventMass xs w p + eventMass xs w q := by
  unfold eventMass
  rw [← massAdd]
  apply massMono
  intro a
  have ha := hw a
  cases hpa : p a <;> cases hqa : q a <;> simp [hpa,hqa] <;> grind

def anyEvent {A : Type} (ps : List (A → Bool)) (a : A) : Bool :=
  ps.any (fun p=>p a)

theorem eventUnionList {A : Type} (xs : List A) (w : A → Rat)
    (ps : List (A → Bool)) (hw : ∀ a,0≤w a) :
    eventMass xs w (anyEvent ps)≤mass ps (eventMass xs w) := by
  induction ps with
  | nil =>
    have hz : eventMass xs w (anyEvent [])=0 := by
      unfold eventMass anyEvent mass
      induction xs with
      | nil => simp
      | cons a xs ih => simp_all <;> grind
    simp [hz,mass]
  | cons p ps ih =>
    have hu := eventUnion xs w p (anyEvent ps) hw
    have he : anyEvent (p::ps)=(fun a => p a || anyEvent ps a) := by rfl
    rw [he]
    change eventMass xs w (fun a => p a || anyEvent ps a)≤eventMass xs w p+mass ps (eventMass xs w)
    grind

/-- Two independently chosen eligible pair labels intersect at most
through the two physical anchored germs of the first. -/
theorem physicalAnchorCollision {A : Type} (xs : List A) (w : A → Rat)
    (p q : A → Bool) (r : Rat) (hw : ∀ a,0≤w a)
    (hp : eventMass xs w p≤1/r) (hq : eventMass xs w q≤1/r) :
    eventMass xs w (fun a=>p a || q a)≤2/r := by
  have h := eventUnion xs w p q hw
  grind

def collisionCount : Nat → Nat
  | 0 => 0
  | n+1 => collisionCount n+n

theorem collisionCountDouble (n : Nat) :
    2*collisionCount n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change 2*(collisionCount (m+1)+(m+1))=(m+2)*(m+1)
      have ha : 2*collisionCount (m+1)=(m+1)*m := by simpa using ih
      rw [Nat.mul_add,ha]
      simp only [Nat.mul_succ,Nat.succ_mul]
      omega

theorem massConst {A : Type} (xs : List A) (c : Rat) :
    mass xs (fun _=>c)=(xs.length:Rat)*c := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,
      Semiring.natCast_succ] at *
    grind

theorem massBound {A : Type} (xs : List A) (f : A → Rat) (c : Rat)
    (h : ∀ a, a ∈ xs → f a≤c) : mass xs f≤(xs.length:Rat)*c := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ht : ∀ b, b ∈ xs → f b≤c := fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    have hi := ih ht
    change f a+mass xs f≤((a::xs).length:Rat)*c
    simp only [List.length_cons,Semiring.natCast_succ]
    grind

/-- Total complement mass of disjoint pair labels. The probability
list contains one event for each unordered pair of Wick-pair labels. -/
theorem goodPairAssignment {A : Type} (xs : List A) (w : A → Rat)
    (ps : List (A → Bool)) (c : Rat)
    (hw : ∀ a,0≤w a)
    (h1 : mass xs w=1)
    (hp : ∀ p : A → Bool, p ∈ ps → eventMass xs w p≤c) :
    1-(ps.length:Rat)*c ≤ eventMass xs w (fun a=>!(anyEvent ps a)) := by
  have h := eventUnionList xs w ps hw
  have hc := eventComplement xs w (anyEvent ps)
  have hm := massBound ps (eventMass xs w) c hp
  grind

/-- All pairings are legal on disjoint labels. Dropping the assignment
collision events thus bounds every graph moment between Wick moment
and the disjoint portion of that moment. -/
theorem gaussianSandwich (M W good bad : Rat)
    (hW : 0≤W) (hM : W*good≤M ∧ M≤W)
    (hgood : 1-bad≤good) :
    0≤W-M ∧ W-M≤W*bad := by
  have h := OrderedRing.mul_nonneg hW (show 0≤good-(1-bad) by grind)
  constructor <;> grind

/-- Restore the physical scalar-clock charge from the original
pre-root source by the exact root difference identity. -/
theorem chargeFluctuation (p p0 s x b : Rat)
    (h : p^2=2*s*x) (h0 : p0^2=2*s*b) :
    (p-p0)*(p+p0)=2*s*(x-b) := by grind

/-- The regular lapse V/P is inverse to the positive conserved
charge, with the opposite-sign leading fluctuation. -/
theorem lapseFluctuation (v p p0 t t0 : Rat)
    (h : t*p=v) (h0 : t0*p0=v) :
    (t-t0)*p*p0=-v*(p-p0) := by grind

/-- Common actual density from dust inverse-volume order and
scalar charge square. -/
theorem densityFluctuation (e e0 p p0 v : Rat)
    (h : p^2=2*v*e) (h0 : p0^2=2*v*e0) :
    p^2-p0^2=2*v*(e-e0) := by grind

end LQG.Geometry.ALMParallelBundleGaussianFluctuation
