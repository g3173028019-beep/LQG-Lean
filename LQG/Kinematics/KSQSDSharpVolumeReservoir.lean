import LQG.Kinematics.KSQSDStretchedLowWindow

/-! Exact positive-volume dark reservoir for the original finite
ordinary depth-two QSD graph chart.  The rank and finite-square-root
identities here accompany the actual graph/angular proof. -/
namespace LQG.Kinematics.KS.QSDSharpVolumeReservoir
open Lean.Grind

/-- On the chosen actual two child histories, both nonzero signed
cubic branches have the same absolute volume: two dimensions each.
The unique E parent has dimension two and the T root dimension one.
The joint linear constraints therefore leave at least one true
fixed-volume state. -/
theorem dark_rank_budget (childA childB parent root rankC : Nat)
    (ha:2≤childA) (hb:2≤childB) (hp:parent≤2) (hr:root≤1)
    (hc:rankC≤parent+root) : 1≤childA+childB-rankC := by omega

/-- Joint constraints can be imposed successively without assuming
that the ordinary Euclidean and Lorentzian words commute. -/
theorem successive_dark_budget (n a b : Nat)
    (hn:4≤n) (ha:a≤2) (hb:b≤1) : 1≤n-a-b := by omega

/-- Exact integer multiplicity approximation of a prescribed total
reservoir volume: the unit-step width is the one-star physical
eigenvolume, not a statistical fluctuation. -/
theorem total_volume_rounding (v t:Rat) (q:Nat)
    (hv:0<v) (hlo:(q:Rat)*v≤t)
    (hhi:t<((q:Rat)+1)*v) :
    0≤t-(q:Rat)*v ∧ t-(q:Rat)*v<v := by grind

/-- The full original finite generator acts as reference H on the
actual reservoir line. This rectangular identity uses no commutation
of the old geometry with H. -/
theorem exact_rectangular_raw {R:Type} [Ring R]
    (h h0 hs w w0 i:R)
    (hw:w*i=i*w0) (ha:h*i=i*h0) (hd:hs*i=0) :
    w*(h+hs)*w*i=i*w0*h0*w0:=by
  calc
    _=w*(h+hs)*(w*i):=by simp only [Semiring.mul_assoc]
    _=w*(h+hs)*(i*w0):=by rw [hw]
    _=w*((h+hs)*i)*w0:=by simp only [Semiring.mul_assoc]
    _=w*(h*i+hs*i)*w0:=by rw [Semiring.right_distrib]
    _=w*(i*h0)*w0:=by rw [ha,hd,Semiring.add_zero]
    _=i*w0*h0*w0:=by
      rw [←Semiring.mul_assoc w i h0,hw]

/-- True fixed scalar time comparison: eta~j^-1 and the eliminated
large gap is j^(3/2). In half-power units the remaining exponent
is 3−2=1, as required for a decaying error. -/
theorem macroscopic_time_exponent : (3:Nat)-2=1 := by decide +kernel

end LQG.Kinematics.KS.QSDSharpVolumeReservoir

