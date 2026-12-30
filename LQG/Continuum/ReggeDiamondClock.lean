import Init.Grind
/-! True original-edge Regge diamond cavity. Fractions are cleared using the
positive factor 8 R S a d. Four original 4-simplices per spatial sector;
the separate exact symbolic Gram derivation is in the companion script. -/
namespace LQG.Continuum.ReggeDiamondClock
def radiusMix (rr ss q : Rat) := rr+ss-2*q
def lapse (rr ss q px py : Rat) := (ss-q)*px+(rr-q)*py
def endRow (D dt2 endS slant : Rat) := (D-dt2)*endS-D*slant
def diagRow (D left right slant : Rat) := D*(2*slant-left-right)
theorem eliminate_both_diagonals (D dt2 prev now nxt b c : Rat)
    (hp : diagRow D prev now b=0) (hn : diagRow D now nxt c=0) :
    2*(endRow D dt2 now b+endRow D dt2 now c) =
      -(D*(nxt-2*now+prev)+4*dt2*now) := by
  unfold diagRow at hp hn
  unfold endRow
  grind
/-- A common ring lapse vanishes at the kinetic transition, but an
antisymmetric pair couples whenever the two ring radii differ. -/
theorem differential_drive (rr ss q t : Rat) :
  lapse rr ss q t t=radiusMix rr ss q*t ∧
  lapse rr ss q t (-t)=(ss-rr)*t := by
  unfold lapse radiusMix
  grind
/-- Empty-sphere powers of the two opposite omitted vertices are
2*(rr-q), 2*(ss-q). Both keep their signs in these three examples. -/
theorem same_mixed_empty_sphere_chamber :
    [16,25,36].all (fun q : Int => 2*(1-q)<0 && 0<2*(49-q)) = true ∧
    radiusMix 1 49 16=18 ∧ radiusMix 1 49 25=0 ∧ radiusMix 1 49 36= -22 := by
  decide +kernel
theorem actual_hinge_cancellation_not_each_zero :
    (1-25:Rat)≠0 ∧ (49-25:Rat)≠0 ∧ (1-25:Rat)+(49-25)=0 := by decide +kernel
theorem anisotropic_pin (p q : Rat) :
    20*((12/5:Rat)*(p-q))=2*lapse 1 49 25 p q := by unfold lapse; grind
theorem no_five_sphere (r s q h k : Rat)
    (hr : r≠q) (hs : s≠q) (hrs : r≠s) :
    ¬ ((r-q=h ∧ r-q= -h) ∨ (s-q=k ∧ s-q= -k) ∨
       (r+h=s+k ∧ r-h=s-k)) := by grind
#print axioms eliminate_both_diagonals
#print axioms same_mixed_empty_sphere_chamber
end LQG.Continuum.ReggeDiamondClock
