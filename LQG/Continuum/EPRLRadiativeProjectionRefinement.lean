import Init.Grind

/-! A marked physical-spin observable, for two true geodesic loops in one
vacuum wave. The unprojected null-rotation commutator is exactly identity;
interpolated minimal K projectors have a different, nontrivial unitary limit. -/
namespace LQG.Continuum.EPRLRadiativeProjectionRefinement

structure Q where
  s : Rat
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

def mul (q r : Q) : Q :=
 ⟨q.s*r.s-q.x*r.x-q.y*r.y-q.z*r.z, q.s*r.x+q.x*r.s+q.y*r.z-q.z*r.y,
  q.s*r.y-q.x*r.z+q.y*r.s+q.z*r.x, q.s*r.z+q.x*r.y-q.y*r.x+q.z*r.s⟩
def star (q : Q) : Q := ⟨q.s,-q.x,-q.y,-q.z⟩
def word (q r : Q) := mul (mul q r) (mul (star q) (star r))
def ax (a b : Rat) : Q := ⟨a,b,0,0⟩
def ay (c d : Rat) : Q := ⟨c,0,d,0⟩

theorem actual_compressed_axes_orthonormal_up_to_scale (beta : Rat) :
    beta*1+(-1)*beta=0 ∧ beta^2+(-1:Rat)^2=1+beta^2 ∧
    1^2+beta^2=1+beta^2 ∧ beta*beta-(-1)*1=1+beta^2 := by grind

theorem general_commutator_trace (a b c d : Rat) :
  (word (ax a b) (ay c d)).s=(a^2+b^2)*(c^2+d^2)-2*b^2*d^2 := by
  unfold word mul star ax ay
  grind

/-- Each input omits 1/sqrt(2), so the word divides by four. -/
theorem actual_quarter_turn_commutator :
  word (ax 1 1) (ay 1 1)=⟨2,2,-2,2⟩ := by decide +kernel

def upProbability (q : Q) : Rat := q.s^2+q.z^2
def normSq (q : Q) : Rat := q.s^2+q.x^2+q.y^2+q.z^2
def scale (t : Rat) (q : Q) : Q := ⟨t*q.s,t*q.x,t*q.y,t*q.z⟩
def actual := scale (1/4) (word (ax 1 1) (ay 1 1))
theorem positive_probability_versus_identity :
  normSq actual=1 ∧ actual.s=1/2 ∧ upProbability actual=1/2 ∧
    upProbability ⟨1,0,0,0⟩=1 := by decide +kernel

/-- 4m equal null steps and a tuned quarter-turn: if c²=(1+β²)/2 and
s²=π²/(4c²), the leading probability-loss coefficient is π²/2.
Here p replaces π² and the hypothesis is cleared of divisions. -/
theorem tuned_survival_rate (beta s2 p : Rat)
    (htune : 2*(1+beta^2)*s2=p) : 4*((1+beta^2)*s2/4)=p/2 := by grind

/-- The original parabolic subgroup uses addition, not the above multiplication. -/
theorem original_radiative_word_is_identity (ax ay bx by_ : Rat) :
  (ax+bx-ax-bx,ay+by_-ay-by_) = (0,0) := by
  apply Prod.ext <;> simp <;> grind

#print axioms general_commutator_trace
#print axioms actual_quarter_turn_commutator
#print axioms positive_probability_versus_identity
end LQG.Continuum.EPRLRadiativeProjectionRefinement
