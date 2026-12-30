import Init.Grind

/-! True unprojected Levi-Civita Wilson data in the common flat past and
two opposite incoming smooth vacuum waves. The other wave supplies the
Lorentz-invariant reference; neither a marked clock nor a K-projector occurs. -/
namespace LQG.Continuum.RadiativeVacuumPairWilson

structure V where
  k : Rat
  l : Rat
  x : Rat
  y : Rat
  deriving DecidableEq

def alongK (a b : Rat) (v : V) : V :=
 ⟨v.k+(a^2+b^2)*v.l/2+a*v.x+b*v.y, v.l, v.x+a*v.l, v.y+b*v.l⟩
def alongL (p q : Rat) (v : V) : V :=
 ⟨v.k,v.l+(p^2+q^2)*v.k/2+p*v.x+q*v.y,v.x+p*v.k,v.y+q*v.k⟩
def trV (f : V → V) : Rat :=
 (f ⟨1,0,0,0⟩).k+(f ⟨0,1,0,0⟩).l+(f ⟨0,0,1,0⟩).x+(f ⟨0,0,0,1⟩).y
def mixed (a b p q : Rat) := trV (fun v => alongK a b (alongL p q v))
theorem both_separately_flat (a b : Rat) :
 trV (alongK a b)=4 ∧ trV (alongL a b)=4 := by
 unfold trV alongK alongL
 grind
theorem true_vector_word (a b p q : Rat) :
 mixed a b p q=4+2*(a*p+b*q)+(a^2+b^2)*(p^2+q^2)/4 := by
 unfold mixed trV alongK alongL
 grind
theorem both_orientations (a b p q : Rat) :
 mixed a b p q-mixed a b (-p) (-q)=4*(a*p+b*q) ∧
 mixed a b p q+mixed a b (-p) (-q)-8=(a^2+b^2)*(p^2+q^2)/2 := by
 simp only [true_vector_word]
 grind

/-- Four times the real and imaginary parts of the spin-lift-independent
self-dual bivector trace (2+(d+i e)/2)^2 - 1. -/
def re4 (d e : Rat) := (4+d)^2-e^2-4
def im4 (d e : Rat) := 2*(4+d)*e
theorem actual_oriented_relative_polarization (d e : Rat) :
 re4 d e-re4 (-d) (-e)=16*d ∧ im4 d e-im4 (-d) (-e)=16*e := by
 unfold re4 im4
 grind
theorem smooth_double_pulse_example :
 mixed 1 0 1 1=13/2 ∧ mixed 1 0 (-1) (-1)=5/2 ∧
 re4 1 1-re4 (-1) (-1)=16 ∧ im4 1 1-im4 (-1) (-1)=16 := by decide +kernel

theorem opposite_screen_handedness_cannot_be_read_from_vector_trace :
 mixed 1 0 1 1=mixed 1 0 1 (-1) ∧ im4 1 1 ≠ im4 1 (-1) := by decide +kernel

#print axioms true_vector_word
#print axioms actual_oriented_relative_polarization
#print axioms smooth_double_pulse_example
end LQG.Continuum.RadiativeVacuumPairWilson
