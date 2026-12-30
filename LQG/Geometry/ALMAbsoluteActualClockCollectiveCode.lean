import Lean

/-! Unlike the previously centered relative-frequency code, the
baseline and excitation gaps are BOTH matched, in the actual
unscaled source frequency. -/
namespace LQG.Geometry.ALMAbsoluteActualClockCollectiveCode
open Lean.Grind

/-- A narrow Dirichlet baseline count lies in the available block
capacity, with sufficient positive margins for a further ladder. -/
theorem baselineCapacity (N alpha n reserve e : Rat)
    (hN : 0≤N) (ha : 0<alpha ∧ alpha<1) (he : 0≤e)
    (h1 : -e≤N*alpha-n ∧ N*alpha-n≤e)
    (h2 : reserve+e≤N*alpha)
    (h3 : reserve+e≤N*(1-alpha)) :
    reserve≤n ∧ n+reserve≤N := by grind

/-- Actual total absolute frequency, with NO baseline phase shift. -/
theorem absoluteCenterDifference (N c f n p q j dc df : Rat) :
    (N*f+(n+q*j)*df)-(N*c+p*j*dc)
      =(N*(f-c)+n*df)+j*(q*df-p*dc) := by grind

theorem absoluteCenterError (N c f n p q j d dc df e : Rat)
    (he : 0≤e) (hj : 0≤j ∧ j≤d)
    (hbase : -e≤N*(f-c)+n*df ∧ N*(f-c)+n*df≤e)
    (hgap : -e≤q*df-p*dc ∧ q*df-p*dc≤e) :
    -(d+1)*e≤(N*f+(n+q*j)*df)-(N*c+p*j*dc) ∧
     (N*f+(n+q*j)*df)-(N*c+p*j*dc)≤(d+1)*e := by
  have h1 := OrderedRing.mul_nonneg hj.1 (show 0≤q*df-p*dc+e by grind)
  have h2 := OrderedRing.mul_nonneg hj.1 (show 0≤e-(q*df-p*dc) by grind)
  have h3 := OrderedRing.mul_nonneg he (show 0≤d-j by grind)
  constructor <;> grind

/-- Exact translation of the absolute baseline count approximation
into a physical frequency center error. -/
theorem baselineTranslate (N c f df alpha n e : Rat)
    (h : alpha*df=c-f) (hd : 0≤df) (he : 0≤e)
    (h1 : -e≤N*alpha-n ∧ N*alpha-n≤e) :
    -e*df≤N*(f-c)+n*df ∧ N*(f-c)+n*df≤e*df := by
  have h2 := OrderedRing.mul_nonneg hd (show 0≤N*alpha-n+e by grind)
  have h3 := OrderedRing.mul_nonneg hd (show 0≤e-(N*alpha-n) by grind)
  have eq : N*(f-c)+n*df=-(N*alpha-n)*df := by grind
  rw [eq]
  constructor <;> grind

/-- Add widths of the actual independent true frequency rectangles
to the same absolute center tolerance. -/
theorem absoluteClockError (T nC nF eta d e ec ef gap : Rat)
    (hT : 0≤T)
    (h1 : -nC*eta≤ec ∧ ec≤nC*eta)
    (h2 : -nF*eta≤ef ∧ ef≤nF*eta)
    (h3 : -(d+1)*e≤gap ∧ gap≤(d+1)*e) :
    -T*((nC+nF)*eta+(d+1)*e)≤T*(ef-ec+gap) ∧
    T*(ef-ec+gap)≤T*((nC+nF)*eta+(d+1)*e) := by
  have h4 := OrderedRing.mul_nonneg hT
    (show 0≤ef-ec+gap+(nC+nF)*eta+(d+1)*e by grind)
  have h5 := OrderedRing.mul_nonneg hT
    (show 0≤(nC+nF)*eta+(d+1)*e-(ef-ec+gap) by grind)
  constructor <;> grind

/-- Orthogonal actual count rectangles of successive levels,
including a nonzero fine baseline high-block population. -/
theorem countOrthogonal (n q i j N : Nat)
    (hq : 0<q) (hij : i<j) (hN : n+q*j≤N) :
    n+q*i<n+q*j ∧ n+q*i<N := by
  have h := Nat.mul_lt_mul_of_pos_left hij hq
  omega

end LQG.Geometry.ALMAbsoluteActualClockCollectiveCode
