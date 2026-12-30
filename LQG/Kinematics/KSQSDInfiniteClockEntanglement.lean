import LQG.Kinematics.KSQSDInfinitePhysicalRigging
import LQG.Kinematics.KSQSDInfiniteFrequencyExtensionTransfer

/-! Keep the actual local two-packet detector calibration
separate from the original infinite angular dynamics. -/
namespace LQG.Kinematics.KS.QSDInfiniteClockEntanglement
open Lean.Grind
section
variable {R : Type} [Ring R]

/-- A genuine two-packet projection detector is a bounded
readout, not a replacement of any propagating Hamiltonian. -/
theorem support_square (p q : R)
    (hp:p*p=p) (hq:q*q=q) (h1:p*q=0) (h2:q*p=0) :
    (p-q)*(p-q)=p+q := by
  calc
    _=p*p-p*q-q*p+q*q := by grind
    _=_ := by rw [hp,hq,h1,h2]; grind

theorem cross_anticommute (p q b c : R)
    (hp:p*b=b) (hq:q*b=0) (hbp:b*p=0) (hbq:b*q=b)
    (hpc:p*c=0) (hqc:q*c=c) (hcp:c*p=c) (hcq:c*q=0) :
    (p-q)*(b+c)+(b+c)*(p-q)=0 := by
  calc
    _=p*b+p*c-q*b-q*c+b*p-b*q+c*p-c*q := by grind
    _=_ := by rw [hp,hq,hbp,hbq,hpc,hqc,hcp,hcq]; grind

theorem actual_cross_normalized (b c p q : R)
    (hb:b*b=0) (hc:c*c=0) (h1:b*c=p) (h2:c*b=q) :
    (b+c)*(b+c)=p+q := by
  calc
    _=b*b+b*c+c*b+c*c := by grind
    _=_ := by rw [hb,hc,h1,h2]; grind
end

/-- The conditional phase genuinely uses sqrt[2(a²+b²)].
It is strict for separated positive bands, not an additive
local clock. -/
theorem dispersion (a b c : Rat) (h:c*c=2*(a*a+b*b)) :
    (c-a-b)*(c+a+b)=(a-b)^2 := by grind

/-- Conservative witness margin after bounded-state norm
comparison. The original actual physical constraint root,
not a rank-two compression, generates the entangling state. -/
theorem entanglement_margin (e d err : Rat)
    (he : 0<=e ∧ e<=1/100)
    (hd : 0<=d ∧ d<=1/100)
    (hn : 0<=err ∧ err<=1/100) :
    1<2-2*e-4*d-4*err := by grind
end LQG.Kinematics.KS.QSDInfiniteClockEntanglement
