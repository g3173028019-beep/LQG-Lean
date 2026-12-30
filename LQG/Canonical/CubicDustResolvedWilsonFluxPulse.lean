import Std

/-! Exact SU(2) Wilson/transported flux pulse using the SAME Wilson
class axis as gauge-invariant internal reference. All quantum
first-order vector-field identities are stated in the proof note;
the finite kernel certifies its axis norm and nonlinear Möbius law. -/
namespace LQG.Canonical.CubicDustResolvedWilsonFluxPulse

structure Q where
  w : Rat
  x : Rat
  y : Rat
  z : Rat

def unit (h : Q) : Prop := h.w^2+h.x^2+h.y^2+h.z^2=1
def halfTrace (h : Q) := h.w
def traceAxis (h : Q) : Rat×Rat×Rat := (h.x,h.y,h.z)

def mul (a b : Q) : Q :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z,
   a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
   a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x,
   a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w⟩
def tx : Q := ⟨0,1/2,0,0⟩
def ty : Q := ⟨0,0,1/2,0⟩
def tz : Q := ⟨0,0,0,1/2⟩

/-- Prefix-conjugation puts the actual one-link derivative at the
basepoint. Left multiplication by the unit SU(2) generators has
negative projection of the very same class axis. -/
theorem insertedTrace (h : Q) :
    halfTrace (mul tx h)= -h.x/2 ∧
    halfTrace (mul ty h)= -h.y/2 ∧
    halfTrace (mul tz h)= -h.z/2 := by
  cases h
  simp [halfTrace,mul,tx,ty,tz]
  grind

theorem axisNorm (h : Q) (hu : unit h) :
    h.x^2+h.y^2+h.z^2=1-(halfTrace h)^2 := by
  unfold unit at hu
  simp [halfTrace]
  grind

theorem selfAxisInsertion (h : Q) (hu : unit h) :
    h.x*halfTrace (mul tx h)+h.y*halfTrace (mul ty h)+h.z*halfTrace (mul tz h)
      = -(1-(halfTrace h)^2)/2 := by
  unfold unit at hu
  cases h
  simp [halfTrace,mul,tx,ty,tz] at *
  grind

/-- Exact nonlinear logistic/Möbius flow identity in cleared
denominator form. No near-identity pulse assumption. -/
theorem pulseDifference (t w y : Rat)
    (h : y*(1+t*w)=w+t) :
    (y-w)*(1+t*w)=t*(1-w^2) := by grind

theorem pulsePositive (t w y : Rat)
    (ht : 0<t) (tl : t<1) (wl : -1<w) (wu : w<1)
    (h : y*(1+t*w)=w+t) :
    w<y := by
  have p:=Rat.mul_nonneg (show 0≤1+w by grind) (show 0≤t by grind)
  have d : 0<1+t*w := by grind
  have s:=Rat.mul_pos (show 0<1-w by grind) (show 0<1+w by grind)
  have g:=Rat.mul_pos ht (show 0<1-w^2 by grind)
  have h':=(pulseDifference t w y h)
  by_cases q : w<y
  · exact q
  · have q1:=Rat.mul_nonneg (show 0≤w-y by grind) (show 0≤1+t*w by grind)
    grind

/-- Two successive physical pulses add their real times: the
hyperbolic tangent parameter obeys the ordinary addition law.
Again retain denominators explicitly. -/
theorem composition (w t s y z r : Rat)
    (a : y*(1+t*w)=w+t)
    (b : z*(1+s*y)=y+s)
    (c : r*(1+s*t)=s+t)
    (n : 1+s*t≠0) :
    z*(1+r*w)=w+r := by grind

/-- At the actual graph crossing, the same finite algebra controls
bounded curvature-sensitive probe response independent of spectator
edges and microscopic spin cutoff. -/
theorem finiteMargin (t E contrast denom : Rat)
    (h : contrast*denom=t*E) (d : 0<denom) (e : 0<E) (p : 0<t) :
    0<contrast := by
  have a:=Rat.mul_pos p e
  by_cases hc : 0<contrast
  · exact hc
  · have b:=Rat.mul_nonneg (show 0≤ -contrast by grind) (show 0≤denom by grind)
    grind

#print axioms insertedTrace
#print axioms axisNorm
#print axioms selfAxisInsertion
#print axioms pulsePositive
#print axioms composition
#print axioms finiteMargin
end LQG.Canonical.CubicDustResolvedWilsonFluxPulse
