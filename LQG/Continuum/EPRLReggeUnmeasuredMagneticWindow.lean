import Init.Grind
namespace LQG.Continuum.EPRLReggeUnmeasuredMagneticWindow

theorem twoEndNormalization (a b x : Rat) :
  -(a+b)*x+(a/2)*x+(b/2)*x=-(a+b)*x/2 := by grind

theorem closedMagneticCost (a b c d x : Rat) :
  -((a+b)+(b+c)+(c+d)+(d+a))*x/2=-(a+b+c+d)*x := by grind

theorem weightPower : (142-3 : Nat)=139 := by decide

end LQG.Continuum.EPRLReggeUnmeasuredMagneticWindow
