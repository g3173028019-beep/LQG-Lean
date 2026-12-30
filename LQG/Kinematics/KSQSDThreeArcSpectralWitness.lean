import LQG.Kinematics.KSQSDUnmeasuredParityClock

/-! Two actual intermediate AL filters for the equal spin-3/2 final chart.
R is the squared four-spin cubic in the Heron normalization. The operators
are algebraic reachability witnesses, not physical intermediate projections. -/
namespace LQG.Kinematics.KSQSDThreeArcSpectralWitness
open Lean.Grind

def heronSq (a b c d r : Rat) :=
  (((a+b+1)^2-r^2)*(r^2-(a-b)^2)*((c+d+1)^2-r^2)*(r^2-(c-d)^2)) /
    (4*r^2-1)

def one (x : Rat) : Rat := x*(x-216)/(84*(84-216))
def two (x : Rat) : Rat := 1-one x

theorem first_bond : heronSq (3/2) 1 1 (5/2) (5/2)=84 := by grind [heronSq, one, two]
theorem second_bonds :
    heronSq (3/2) (3/2) 1 2 2=576/5 ∧
    heronSq (3/2) (3/2) 1 2 3=504/5 := by grind [heronSq, one, two]
theorem signed_middle_char (z : Rat) :
    z*(z*z-576/5)-(504/5)*z = z*(z*z-216) := by grind

theorem three_arc_filters :
    one 84=1 ∧ one 0=0 ∧ one 216=0 ∧
    two 84=0 ∧ two 0=1 ∧ two 216=1 := by grind [heronSq, one, two]

/-- The graph permits both directions of E and T. At this particular
grade and word length the only competitors have one reversed E, two
forward T and no other moves. -/
theorem three_word_types (ep em tp tm : Nat)
    (hn : ep+em+tp+tm=3) (hg : ep+2*tp=3+em+2*tm) :
    (ep=3 ∧ em=0 ∧ tp=0 ∧ tm=0) ∨
    (ep=0 ∧ em=1 ∧ tp=2 ∧ tm=0) := by
    have ht : tm=0 := by omega
    subst tm
    by_cases e : em=0 <;> omega

/-- A fourth removable arc incident on two distinct target rays can
occur among the oldest two arcs only if at most one of the required
predecessors has occurred there, impossible when it needs two. -/
theorem removable_index (pre before : Nat) (needs : 2≤pre)
    (occurred : pre≤before) : 2≤before := by omega

theorem final_bonds :
    heronSq (3/2) (3/2) (3/2) (3/2) 1=75 ∧
    heronSq (3/2) (3/2) (3/2) (3/2) 2=768/5 ∧
    heronSq (3/2) (3/2) (3/2) (3/2) 3=567/5 := by grind [heronSq, one, two]

theorem equal_target_spectrum (z : Rat) :
    z*(z*(z*z-75)-(768/5)*z)-(567/5)*(z*z-75)
      =(z*z-315)*(z*z-27) := by grind

#print axioms first_bond
#print axioms second_bonds
#print axioms three_word_types
#print axioms equal_target_spectrum
end LQG.Kinematics.KSQSDThreeArcSpectralWitness
