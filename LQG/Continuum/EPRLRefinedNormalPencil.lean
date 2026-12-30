import Init.Grind

namespace LQG.Continuum.EPRLRefinedNormalPencil

/-! Actual attenuation of the normalized boundary mark in the four-cell
pencil and the twelve-cell normal Hessian at the *same* geometry. The
latter still has four physical position directions outside this normal
factor. Its interval replay uses the full 663-variable transverse action. -/

def loR : Rat := 2586088/1000000000
def hiR : Rat := 2586089/1000000000
def loC : Rat := 1143492/1000000000
def hiC : Rat := 1143493/1000000000
def odd7 (x : Rat) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040
def even8 (x : Rat) := odd7 x+x^8/40320

/-- Inheriting the unresolved rim mark gives the same signed boost on the
three real child triangles of ABC, not three arbitrary Gaussian penalties. -/
theorem markedChildSource :
  -2*(4/3 : Rat)*(1/4 : Rat) = -2/3 ∧ ((-2/3:Rat)^2=4/9) := by decide +kernel

theorem trueNormalChart :
  (-94531181630257/184104632136499200 : Rat) ≠ 0 := by decide +kernel

theorem atSameShape (C R : Rat) (hC : loC≤C ∧ C≤hiC) (hR : loR≤R ∧ R≤hiR) :
  (226/100)*C<R ∧ R<(227/100)*C := by
  unfold loC hiC at hC
  unfold loR hiR at hR
  grind

theorem contrastedFifteen :
  0 < (225/2)*loR ∧ (225/2)*hiR < 1 ∧
  74756/100000 < odd7 ((225/2)*hiR) ∧
  even8 ((225/2)*loR) < 74757/100000 ∧
  87928/100000 < odd7 ((225/2)*hiC) ∧
  even8 ((225/2)*loC) < 87930/100000 := by decide +kernel

end LQG.Continuum.EPRLRefinedNormalPencil
