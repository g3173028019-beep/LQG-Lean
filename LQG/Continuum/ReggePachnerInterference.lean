import Init.Grind
/-! Exact cancellations and powers for the common-boundary interferometer.
Source insertions and the clean three-vertex Lorentz integral itself are
analytical, not postulated identities inside this finite certificate. -/
namespace LQG.Continuum.ReggePachnerInterference

theorem reciprocal_source_cancels (x b : Rat) :
 (x+b)^2+(x-b)^2-2*x^2=2*b^2 := by grind

theorem odd_source (x b : Rat) :
 (x+b)^2-(x-b)^2=4*x*b := by grind

theorem two_phase_readings (a b c d : Rat) :
 (a+c)^2+(b+d)^2-a^2-b^2-c^2-d^2=2*(a*c+b*d) ∧
 (a-d)^2+(b+c)^2-a^2-b^2-c^2-d^2=2*(b*c-a*d) := by grind

theorem genuine_quarter_turn :
 (2:Rat)*(32733/409600)*(847875/1024)^2/4 =
 941259693898125/34359738368 := by decide +kernel

theorem narrowed_window_and_common_width :
 (1/2:Rat)-1/8=3/8 ∧ (1/8:Rat)<1/4 ∧ (2:Rat)-8*(1/8)>0 := by decide +kernel

def coefficient (k v : Rat) := k*v^2/2
theorem critical_quarter_calibration (k v g s : Rat)
 (hg : s*(g*(k*v^2))=1) : (2*s)*(g*coefficient k v)=1 := by
 unfold coefficient
 calc (2*s)*(g*(k*v^2/2))=s*(g*(k*v^2)) := by grind
      _=1 := hg

#print axioms reciprocal_source_cancels
#print axioms two_phase_readings
end LQG.Continuum.ReggePachnerInterference
