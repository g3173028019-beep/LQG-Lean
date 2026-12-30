import Std

/-! Exact alternate-cell spacelike Gram margins and the joint-scale
exponents used in the original unmeasured free-length localization. -/
namespace LQG.Continuum.EPRLFreeLengthFullCycle

def geomAlt (d : Rat) := 40/9-4*d^2/63
def innerTetGram (x d e : Rat) :=
  let a:=2-x/4
  let b:=2/3-x/4
  x*(a^2-b^2)-4*a*(d^2+e^2)/63+8*b*d*e/63
def alternateGrams : List Rat :=
  [innerTetGram (geomAlt 7) (-5) (-3),
   innerTetGram (geomAlt 7) (-5) 1,
   innerTetGram (geomAlt 7) (-3) 1,
   innerTetGram (geomAlt (-5)) 7 (-3),
   innerTetGram (geomAlt (-5)) 7 1,
   innerTetGram (geomAlt (-5)) (-3) 1,
   innerTetGram (geomAlt (-3)) 7 (-5),
   innerTetGram (geomAlt (-3)) 7 1,
   innerTetGram (geomAlt (-3)) (-5) 1,
   innerTetGram (geomAlt 1) 7 (-5),
   innerTetGram (geomAlt 1) 7 (-3),
   innerTetGram (geomAlt 1) (-5) (-3)]
theorem exactAlternateGrams :
    alternateGrams=[16/27,16/27,64/27,16/147,16/27,192/49,64/243,2704/11907,
   26896/11907,64/147,16/27,16/1323] := by decide +kernel
theorem alternateSpacelike :
    alternateGrams.all (fun x => decide (x>0))=true ∧
    alternateGrams.all (fun x => decide (x≥16/1323))=true :=
  by decide +kernel

-- gamma=λ^(-1/4), angular/phase tolerance δ=λ^(-1/3),
-- small boost threshold ε_b=λ^(-1/32).
theorem resolvingPowers :
    (1:Rat)/3>1/4 ∧ 1-2*(1:Rat)/3-2*(1:Rat)/32=13/48 ∧
    0<(13:Rat)/48 ∧ 1-2*(1:Rat)/3=1/3 :=
  by decide +kernel

theorem normalRefinementCount :
    44*4-3*6+4+16=178 ∧ 10*4+4+4+16=64 ∧
    178-1=2*64+49 ∧ 226-178=48 :=
  by decide +kernel

theorem triangleBound (a b c r : Rat) (h : a+b+c=r)
    (x : 0≤a) (y : 0≤b) (z : 0≤c) : a≤r ∧ b≤r ∧ c≤r := by grind

end LQG.Continuum.EPRLFreeLengthFullCycle
