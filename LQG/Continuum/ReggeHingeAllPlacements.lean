import Init.Grind
import Init.Data.Rat.Lemmas

namespace LQG.Continuum.ReggeHingeAllPlacements

def denom (b c : Rat) : Rat :=
  314784*b^4+247536*b^3*c-1879932*b^3-2017464*b^2*c+2815512*b^2
  -1154160*b*c^2+4759523*b*c-1250364*b+2989595*c^2-2989595*c

theorem interiorChord (b t : Rat) :
  denom b ((1-b)*t) =
  (1-t)*(12*b*(b-1)^2*(26232*b-104197))+t*(12*b*(b-1)^2*(5604*b-52883))
  -(2989595-1154160*b)*(1-b)^2*t*(1-t) := by unfold denom; grind

def quinticHom (z s : Rat) : Rat :=
  501166248192*z^5-6392334951936*z^4*s+18420042483360*z^3*s^2
  +2750849337600*z^2*s^3-53416948262475*z*s^4+29115755392850*s^5

def posChart (t : Rat) : Rat :=
  29115755392850+92161828701775*t+80240610216200*t^2
  -2671545150190*t^3-29388718058066*t^4-9021469752409*t^5

theorem projectivePolynomial (t : Rat) : quinticHom t (1+t) = posChart t := by
  unfold quinticHom posChart; grind

def sep (x y : Rat) : Rat :=
  29115755392850*(x+y)+92161828701775*(x*y)+(x*y)^2*
  (2671545150190+29388718058066*(x+y)+9021469752409*(x^2+x*y+y^2))

theorem strictSeparationIdentity (x y : Rat) :
  y^2*posChart x-x^2*posChart y=(y-x)*sep x y := by
  unfold posChart sep; grind

theorem noTwoPositiveRationalRoots (x y : Rat) (hx : 0<x) (hxy : x<y)
    (hfirst : posChart x=0) (hsecond : posChart y=0) : False := by
  have hy : 0<y := by grind
  have hs : 0<x+y := by grind
  have hp := Rat.mul_pos hx hy
  have hx2 : 0<x^2 := Rat.pow_pos hx
  have hy2 : 0<y^2 := Rat.pow_pos hy
  have hp2 : 0<(x*y)^2 := Rat.pow_pos hp
  have hsum : 0<x^2+x*y+y^2 := by grind
  have hi : 0<2671545150190+29388718058066*(x+y)+9021469752409*(x^2+x*y+y^2) := by grind
  have hprod := Rat.mul_pos hp2 hi
  have hc : 0<sep x y := by unfold sep; grind
  have hd : 0<y-x := by grind
  have he := Rat.mul_pos hd hc
  have h := strictSeparationIdentity x y
  rw [hfirst, hsecond] at h
  grind

theorem bracketSigns :
  0 < quinticHom (6360080269/10000000000) 1 ∧
  quinticHom (6360080270/10000000000) 1 < 0 := by decide +kernel

end LQG.Continuum.ReggeHingeAllPlacements
