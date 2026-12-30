import Init.Grind

namespace LQG.Continuum.EPRLRefinedMarkedSusceptibility

/-! A real boundary-source incompatibility forces strict damping after the
663 Gaussian normal directions are eliminated; four flat Monte Carlo /
vertex-position directions must still be integrated. -/

def rows (a b c r s t u p : Rat) : Fin 4 → Rat := fun i => match i with
 | 0 => (-1658*a +2714*b-2448*r-4200*s-2448*t-4200*u+1680*p)/35
 | 1 => (-6654*a-3216*c-5460*r-4620*s-5460*t-4620*u+1680*p)/35
 | 2 => (-5736*a-2448*b-5460*c-5040*s-5040*u)/35
 | _ => (2270*b+1336*c-2172*r-1260*s-2172*t-1260*u+1680*p)/35

def weight (f : Fin 4 → Rat) := -1357719*f 0-408819*f 1+866698*f 2+2557941*f 3
def minimum : Rat := 4748418/5191177

theorem trueFourDetector (a b c r s t u p : Rat) :
    weight (rows a b c r s t u p) = 37987344*p := by
  unfold weight rows; grind

theorem worstHingeLowerBound (a b c r s t u q : Rat)
    (bound : ∀i, -q≤rows a b c r s t u (-1/8) i ∧
                 rows a b c r s t u (-1/8) i≤q) : minimum≤q := by
  have iden:=trueFourDetector a b c r s t u (-1/8)
  have h0:=bound 0
  have h1:=bound 1
  have h2:=bound 2
  have h3:=bound 3
  unfold weight at iden
  unfold minimum
  grind

def witness := rows (-82885040/1500250153) (83146420/1500250153)
       (117185495/3000500306) 0 0 0 0 (-1/8)

theorem sharpHingeMinimum : witness 0=minimum ∧ witness 1=minimum ∧
    witness 2= -minimum ∧ witness 3= -minimum := by decide +kernel

structure Source (V : Type) where
  p : V → Rat
  A : V → V → Rat
  B : V → V → Rat
  semineg : ∀w,A w w≤0
  seq : ∀w,A w w=0 → ∀y,A y w=0
  symB : ∀x y,B x y=B y x
  badSource : ∀w,p w=1 → A w w=0 →
    (∀y,p y=0 → B y w=0) → False

/-- The lifted complex source vector has boundary component 1+i0.
Scalar c is the real part of the stationary Schur response, not the inverse
spin entry of the different, nonsingular four-cell foam. -/
theorem strictTransverseResponse {V : Type} (S : Source V) (u v : V) (c d : Rat)
    (hu : S.p u=1) (hv : S.p v=0)
    (re : ∀t,S.A t u-S.B t v=c*S.p t)
    (im : ∀t,S.B t u+S.A t v=d*S.p t) : c<0 := by
  have ru:=re u
  have iv:=im v
  have sy:=S.symB u v
  have sum : S.A u u+S.A v v=c := by grind
  have q:=S.semineg u
  have r:=S.semineg v
  apply Classical.byContradiction
  intro h
  have zu : S.A u u=0 := by grind
  have zv : S.A v v=0 := by grind
  exact S.badSource u hu zu (by
    intro t ht
    have a:=S.seq v zv t
    have b:=im t
    grind)

end LQG.Continuum.EPRLRefinedMarkedSusceptibility
