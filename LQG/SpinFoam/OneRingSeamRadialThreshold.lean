import Std.Tactic

/-! Sharp seam radial support of the 32-colour repaired cap for the
actual bivalent input. All radial variables in this file are doubled
spins; B,C,X,Y,a are integer (undoubled) boundary colours. Only
kinematical support is claimed, not nonzero Lorentzian vertex values. -/
namespace LQG.SpinFoam.OneRingSeamRadialThreshold

/-- Exact three-spin admissibility, in doubled-spin units. -/
def tri (a b c : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b+c ∧ b ≤ c+a ∧ c ≤ a+b ∧
  (a+b+c)%2=0

/-- The internal shape tag on four nonzero legs can be chosen precisely
when the SU(2) coupling intervals overlap with the appropriate parity.
In the witness below the two first legs have equal spin. -/
def quadEqual (a s t : Int) : Prop :=
  ∃ u : Int, tri (2*a) (2*a) u ∧ tri s t u

def base (x y B C : Int) : Int := min (min x y) (min (2*B) (2*C))
def width (x y B C : Int) : Int := max x y - base x y B C

theorem base_caps (x y B C : Int) :
    base x y B C ≤ x ∧ base x y B C ≤ y ∧
    base x y B C ≤ 2*B ∧ base x y B C ≤ 2*C := by
  unfold base
  omega

theorem width_nonneg (x y B C : Int) : 0 ≤ width x y B C := by
  have h:=base_caps x y B C
  unfold width
  omega

/-- For both physical middle vertices, ANY exact admissible history
reaching that outgoing colour must satisfy this same lower bound.
No factorization of the side-tag sum is assumed. -/
theorem necessary (x y B C p q e f t : Int)
    (he:tri p (2*B) e) (hf:tri q (2*C) f)
    (hx:tri p (2*x) t) (hy:tri q (2*y) t)
    (hb:tri e (2*B) t) (hc:tri f (2*C) t) :
    width x y B C ≤ max p q := by
  simp only [tri] at he hf hx hy hb hc
  unfold width base
  omega

/-- Simultaneous explicit lift of the middle radial and its two
neighbouring extreme radials. Integer input colours impose no extra
parity rounding, even if the minimizing physical radius is half-integral. -/
theorem suffices_middle (x y B C w : Int)
    (hx:0≤x) (hy:0≤y) (hb:0≤B) (hc:0≤C)
    (hw:width x y B C ≤ w) :
    let t := w+2*base x y B C
    tri w (2*x) t ∧ tri w (2*y) t ∧
    tri (w+2*B) (2*B) t ∧ tri (w+2*C) (2*C) t := by
  have hpos:=width_nonneg x y B C
  have caps:=base_caps x y B C
  have bpos:0≤base x y B C:=by unfold base; omega
  have upx:x≤w+base x y B C:=by unfold width at hw; omega
  have upy:y≤w+base x y B C:=by unfold width at hw; omega
  simp only [tri]
  omega

theorem extreme_side (w z : Int) (hw:0≤w) (hz:0≤z) :
    tri w (2*z) (w+2*z) := by
  unfold tri
  omega

/-- Complete four-valent matched side. The smallest admissible common
intermediate label |s-t| always works under the stated compact bounds. -/
theorem matched (a s t : Int) (ha:0≤a) (hs:0≤s) (ht:0≤t)
    (hlo:s-t≤4*a) (hhi:t-s≤4*a) (hp:(s+t)%2=0) :
    quadEqual a s t := by
  by_cases h:s≤t
  · refine ⟨t-s,?_,?_⟩ <;> unfold tri <;> omega
  · refine ⟨s-t,?_,?_⟩ <;> unfold tri <;> omega

theorem matched_witness (a w B C : Int) (ha:0≤a) (hw:0≤w)
    (hb:0≤B) (hc:0≤C) (hba:B≤2*a) (hca:C≤2*a) :
    quadEqual a w w ∧ quadEqual a w (w+2*B) ∧
    quadEqual a w (w+2*C) ∧ quadEqual a (w+2*B) (w+2*C) := by
  constructor
  · apply matched <;> omega
  constructor
  · apply matched <;> omega
  constructor <;> apply matched <;> omega

/-- A linear mismatch between the two geometrically repaired areas
forces a linear onset for an actual shared physical radial label. -/
theorem area_mismatch (x y B C d : Int) (h:x+d≤y) :
    d ≤ width x y B C := by
  have k:=base_caps x y B C
  unfold width
  omega

/-- When one repaired label is bigger than the other, any near-optimal
seam radii simultaneously control the defects of two genuine triangle
facets. These defects are zero at the area-difference threshold. -/
theorem edge_defects (p q x y t k : Int)
    (hx:tri p (2*x) t) (hy:tri q (2*y) t)
    (h:max p q≤y-x+k) :
    0≤p+2*x-t ∧ 0≤t+q-2*y ∧
    (p+2*x-t)+(t+q-2*y)≤2*k ∧
    y-x-k≤p ∧ y-x-k≤q := by
  unfold tri at hx hy
  omega

/-- If the cap exceeds twice an old extreme colour, three genuine
triangle defects instead share the same excess cost. -/
theorem extreme_defects (p q B y e t k : Int)
    (he:tri p (2*B) e) (ht:tri e (2*B) t) (hy:tri q (2*y) t)
    (h:max p q≤y-2*B+k) :
    0≤p+2*B-e ∧ 0≤e+2*B-t ∧ 0≤t+q-2*y ∧
    (p+2*B-e)+(e+2*B-t)+(t+q-2*y)≤2*k := by
  unfold tri at he ht hy
  omega

#print axioms necessary
#print axioms suffices_middle
#print axioms matched_witness
#print axioms edge_defects
#print axioms extreme_defects
end LQG.SpinFoam.OneRingSeamRadialThreshold
