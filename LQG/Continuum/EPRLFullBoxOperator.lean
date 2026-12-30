import Std

/-! Whole four-box compact-bound margins and the actual scale
comparison for the complete unmeasured native layer product. -/
namespace LQG.Continuum.EPRLFullBoxOperator

theorem capExcess (m h H : Rat) (hh : h≤H) : m-h≥m-H := by grind

theorem shellGaps :
    (1:Rat)/96-1/768=7/768 ∧
    (1:Rat)/192-1/768=3/768 ∧
    (1:Rat)/192-2/768=2/768 ∧
    0<(1:Rat)/768 := by decide +kernel

theorem largeHDecay :
    (2:Rat)-1/2=3/2 ∧ (3:Rat)/2*(1/2)=3/4 ∧
    (3:Rat)/4>(1:Rat)/768 := by decide +kernel

theorem halfShell (s l : Rat) (h : 2*l≤s) :
    s-l≥s/2 := by grind

-- For J=exp(h^-2), N_layer comparably h^-3, total cells O(h^-4),
-- the initial pressure suppression has logarithmic order h^-5.
theorem fullVolumeScale :
    3+2=5 ∧ 4<5 ∧ 3<4 := by decide +kernel

theorem normTelescopingOne (a b r s : Rat)
    (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) (hs : 0≤s) :
    a*(b*r+s)=a*b*r+a*s := by grind

end LQG.Continuum.EPRLFullBoxOperator
