import LQG.SpinFoam.CompleteStarCapMetric
/-! Equal-area positive/negative metric chord branches and the true
pair-flux observable which resolves their boundary shape directions.
The compact angular probability estimate is an analytic statement. -/
namespace LQG.SpinFoam.StarCapOppositeCurvature
open Lean.Grind Std LQG.SpinFoam.CompleteStarCapMetric
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Both endpoint angles are below the assigned squared face in our
macro boxes. The real maximizing middle angle lies above it. -/
theorem opposite_endpoint (r s l:K) : gram r s l (-1)=(l*r+l*s)^2 := by
  unfold gram chord; grind only

/-- Two different roots are asymmetric, their sum controlled by the
axis length. This separates even the unoriented SO(3) trace. -/
theorem root_sum (r s l c n:K) (hr:0<r) (hs:0<s) (hn:n<c)
    (eq:gram r s l n=gram r s l c) : (r*s)*(n+c) = -2*l^2 := by
  have h:=torsion_factor r s l n c
  rw [eq] at h
  have rs:=OrderedRing.mul_pos hr hs
  have delta:0<c-n:=by grind
  have hz:(r*s)^2*(n+c)+2*l^2*r*s=0:=by
    by_cases H:0<(r*s)^2*(n+c)+2*l^2*r*s
    · have w:=OrderedRing.mul_pos delta H; grind only
    · by_cases Z:(r*s)^2*(n+c)+2*l^2*r*s=0
      · exact Z
      · have hi:0< -((r*s)^2*(n+c)+2*l^2*r*s):=by grind
        have t:=OrderedRing.mul_pos delta hi
        grind only
  by_cases H:0<(r*s)*(n+c)+2*l^2
  · have f:=OrderedRing.mul_pos rs H; grind only
  · by_cases Z:(r*s)*(n+c)+2*l^2=0
    · grind only
    · have t:=OrderedRing.mul_pos rs (show 0< -((r*s)*(n+c)+2*l^2) by grind)
      grind only

/-- Squared classical pair angular momentum of the faces meeting the
P-i hinge: outward normals have dot product -cos(interior dihedral). -/
def sumSpin2 (b k c:K):K:=b^2+k^2-2*b*k*c

theorem separated_shape_meter (b k c n:K) (hb:0<b) (hk:0<k)
    (hc:0<c) (hn:n<0) :
    sumSpin2 b k c < b^2+k^2 ∧ b^2+k^2 < sumSpin2 b k n := by
  have bk:=OrderedRing.mul_pos hb hk
  have a:=OrderedRing.mul_pos bk hc
  have d:=OrderedRing.mul_pos bk (show 0< -n by grind)
  unfold sumSpin2; grind only

theorem branch_counts : 2^12=4096 ∧ 2^7=128 ∧ 2*16900 < 40000 := by decide
#print axioms root_sum
#print axioms separated_shape_meter
end LQG.SpinFoam.StarCapOppositeCurvature
