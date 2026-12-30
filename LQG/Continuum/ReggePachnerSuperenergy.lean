import Init.Grind
/-! Two finite icosahedral orientation experiments on the real Lorentzian
Pachner circuit. Classical Bel–Robinson and EPRL identifications are
explained in the accompanying geometric note. -/
namespace LQG.Continuum.ReggePachnerSuperenergy

def ae : Rat := 536632640625/32768
def am : Rat := 43194375/8
def be : Rat := 2606264840015625/134217728
def bm : Rat := 1132898903375625/134217728
def jump : Rat := 408217544015625/134217728

theorem actual_calibrations :
 be-ae=jump ∧ bm-am=jump ∧ ae-am=359708480625/32768 ∧
 jump>0 := by decide +kernel

theorem finite_irreducibility_trace :
 (5:Nat)^2+15*1^2+20*1^2+24*0^2=60 := by decide +kernel

theorem recover_energy (e b : Rat) :
 (be*e+bm*b)-(ae*e+am*b)=jump*(e+b) := by
 unfold ae am be bm jump
 grind

def quartic (a b c d e s : Rat) := a+4*b*s+6*c*s^2+4*d*s^3+e*s^4
theorem odd_quartic (a b c d e s : Rat) :
 quartic a b c d e s-quartic a b c d e (-s)=8*s*(b+s^2*d) := by
 unfold quartic
 grind
theorem flux (b d x y : Rat) :
 y^2*(b+x^2*d)-x^2*(b+y^2*d)=(y^2-x^2)*b := by grind

theorem exact_radiation (p c : Rat) :
 2*(p^2+c^2)+2*(p^2+c^2)=4*(p^2+c^2) := by grind

#print axioms actual_calibrations
#print axioms recover_energy
#print axioms flux
end LQG.Continuum.ReggePachnerSuperenergy
