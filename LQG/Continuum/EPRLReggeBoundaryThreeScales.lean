import Init.Grind
namespace LQG.Continuum.EPRLReggeBoundaryThreeScales

def q (k : Rat) : Rat := 1/32+2*k
def opening (D k : Rat) : Rat := (25/48)*(D^2-(q k)^2)
def drift (k k' : Rat) : Rat := (25/48)*((q k')^2-(q k)^2)

theorem opening_difference (D k k' : Rat) :
  opening D k-opening D k'=drift k k' := by unfold opening drift; grind

theorem both_equal (k k' : Rat) :
  opening (-1/21) k-opening (-1/21) k'=
  opening (19/42) k-opening (19/42) k' := by
  rw [opening_difference, opening_difference]

theorem endpoint_difference :
  drift 0 (1/512)=425/3145728 := by decide +kernel

theorem both_deficits_contribute :
  let v : Rat := drift 0 (1/512)
  v^2+v^2=180625/4947802324992 := by decide +kernel

theorem difference_of_pair_casimirs (L r : Rat) :
  L*(L+1)-(L-r)*(L-r+1)=r*(2*L-r+1) := by grind

end LQG.Continuum.EPRLReggeBoundaryThreeScales
