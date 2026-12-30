import LQG.SpinFoam.DenseAllNormalFinitePressure
import LQG.SpinFoam.DoubleHotFiniteCutPressure

/- Clearing all logarithmic exponents by twelve. The analytic companion
uses these exact inequalities for the original 24-flag transfer, not a
replacement dense-window scalar kernel. -/
namespace LQG.SpinFoam.AllRadialTightInputPressure

open LQG.SpinFoam.DenseAllNormalFinitePressure (WEdge cut cuts)

/-- A,C,D triangle plus the actual A,C,B,E cycle. Dropping B--D
entirely permits the weighted B frame to gain in the ordinary spin. -/
def frameEdges : List WEdge :=
  [(1,4,1),(2,4,1),(1,8,1),(1,16,1),(4,8,1),(2,16,1)]

theorem actual_frame_cuts :
    cuts.length=15 ∧ cuts.all (fun s => decide (2≤cut frameEdges s))=true := by
  decide +kernel

/-- The physical ordinary color interval is bounded by the
smallest of its output bin and either radial label. -/
def a12 (x z y d e w v : Int) : Int :=
  -2*(x+z)-12*y+3*(d+e+w+v)-2*max d e

/-- Upper exponent with root E, AB/CD opposite magnetic links,
actual paired rank and conditional matched color count. The input
matched dimension h is not replaced by b. -/
def kE12 (h b x z y d e w v : Int) : Int :=
  3*h+9*b-8*x+4*z+6*y-3*(d+e)+3*(w+v)-6*max b d

def kA12 (h b x z y : Int) : Int :=
  21*h+9*b-17*(x+z)+12*y

/-- For uncollapsed matched output, the projected ordinary row
leaves a strict middle loss and a same-pair extreme difference.
Only the genuine common cold-middle extreme direction is critical. -/
theorem noncollapsed (x z y d e w v : Int)
    (hx : z≤x) (hy : 0≤y)
    (hw : d+w≤x+y) (hv : e+v≤z+y)
    (hp : x≤max d e ∨ x≤y) (hde : 0≤max d e) :
    a12 x z y d e w v ≤ z-x-4*y := by
  unfold a12
  omega

/-- Small middle, largest extreme x, root E. -/
theorem collapsed_smallMiddle_rootE (h b x z y : Int)
    (hb : b≤h) (hh : h≤x) (hz : z≤x) :
    2*a12 x z y x z y y + kE12 h b x z y x z y y
      ≤ 3*h-16*x+9*b := by
  unfold a12 kE12
  omega

/-- Both extremes at least h: root A instead of the smallest path E.
Here the gain uses the actual high and small root pair. -/
theorem collapsed_smallMiddle_rootA (h b x z y : Int)
    (hh : h≤z) (hz : z≤x) :
    2*a12 x z y x z y y + kA12 h b x z y
      ≤ 3*h-16*x+9*b := by
  unfold a12 kA12
  omega

/-- Includes y=z with actual E-side triangle cancellation. -/
theorem collapsed_middleBetween (h b x z y e v : Int)
    (hb : b≤h) (hh : h≤x) (hz : z≤y) (hy : y≤x)
    (he : e≤x) (hev : e+v≤z+y) (hv : v≤e) :
    2*a12 x z y x e y v + kE12 h b x z y x e y v
      ≤ 3*h-16*x+9*b := by
  unfold a12 kE12
  omega

/-- Largest radial is middle; extra cheap bound on its surplus. -/
theorem collapsed_hotMiddle (h b x z y : Int)
    (hb : b≤h) (hh : h≤x) (hz : z≤x) (hy : x≤y) :
    2*a12 x z y y y x z + kE12 h b x z y y y x z
      ≤ 3*h-16*x+9*b-22*(y-x) := by
  unfold a12 kE12
  omega

/-- y=x with only the large ordinary D label possibly cancelled. -/
theorem collapsed_oneOrdinaryCancel (h b x z d : Int)
    (hz : z≤x) (hd : d≤x) :
    2*a12 x z x d x d z + kE12 h b x z x d x d z
      ≤ 3*h-16*x+9*b := by
  unfold a12 kE12
  omega

/-- x=y=z: BOTH ordinary labels may be independently depressed.
Choose the larger actual ordinary label d for the HS B-frame. -/
theorem collapsed_twoOrdinaryCancel (h b x d e : Int)
    (hb : b≤h) (hh : h≤d) (hd : d≤x) (he : e≤d) :
    2*a12 x x x d e d e + kE12 h b x x x d e d e
      ≤ 3*h-16*x+9*b := by
  unfold a12 kE12
  omega

/-- q is the charge cost after true small-b CG fusion and the second
option of the weighted B projection. The maximum occurs at the genuine
breakpoints 2b=h and 3b=2h, not a sampled charge grid. -/
def q12 (h b : Int) : Int :=
  9*(h-b)+12*min 0 (2*b-h)-max 0 (4*h-6*b)

theorem collapsed_charge_budget (h b : Int) (hb : 0≤b) (hh : b≤h) :
    2*q12 h b-13*h+9*b ≤ -h := by
  unfold q12
  omega

/-- The two valid pair estimates are combined with 2/3 and 1/3:
the exponent here is multiplied by 36, not by 12. -/
theorem mixed_ledger (h b x a k : Int)
    (hb : 0≤b) (hh : b≤h) (hx : h≤x)
    (hs : 2*a+k≤3*h-16*x+9*b) :
    2*(a+q12 h b)+k≤ -h-16*(x-h) := by
  have hc := collapsed_charge_budget h b hb hh
  omega

theorem extreme_dominant_budget (X sx sy : Int)
    (hs : 8*X-8≤sx) (hy : 0≤sy) (hh : 8*sy≤X) :
    -sx+4*sy≤ -7*X+8 := by omega

#print axioms actual_frame_cuts
#print axioms noncollapsed
#print axioms collapsed_smallMiddle_rootE
#print axioms collapsed_smallMiddle_rootA
#print axioms collapsed_middleBetween
#print axioms collapsed_hotMiddle
#print axioms collapsed_oneOrdinaryCancel
#print axioms collapsed_twoOrdinaryCancel
#print axioms collapsed_charge_budget
#print axioms mixed_ledger
#print axioms extreme_dominant_budget
end LQG.SpinFoam.AllRadialTightInputPressure
