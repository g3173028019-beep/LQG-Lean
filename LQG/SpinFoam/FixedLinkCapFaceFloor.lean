import Std.Tactic
/-! The two shared-h flags (1,3,7),(1,5,7) on the original tilted
metric. These inequalities use the two actual tetrahedral side-area
bounds; they do NOT assume the perpendicular-bisector construction. -/
namespace LQG.SpinFoam.FixedLinkCapFaceFloor
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Reverse triangle uses the *same* physical edge P-1 in the two
flags. Each area bound is local to its own three-dimensional metric. -/
theorem two_flags (A U V M d3 d5 b z x:K) (hA:0≤A)
    (h3:U-M≤d3) (h5:M-V≤d5)
    (a3:A*d3≤b*V+z*U) (a5:A*d5≤b*U+x*V) :
    A*(U-V)≤b*(U+V)+z*U+x*V := by
  have h:U-V≤d3+d5:=by grind only
  have q:=OrderedRing.mul_le_mul_of_nonneg_left h hA
  grind only

/-- A matched peripheral colour F7=Z=X on both neighboring slices
has a necessary lower on F1+F7, not a property of a chosen ansatz. -/
theorem peripheral_floor (A U V M d3 d5 b x:K) (hA:0≤A)
    (h3:U-M≤d3) (h5:M-V≤d5)
    (a3:A*d3≤b*V+x*U) (a5:A*d5≤b*U+x*V) :
    A*(U-V)≤(b+x)*(U+V) := by
  have q:=two_flags A U V M d3 d5 b x x hA h3 h5 a3 a5
  grind only

/-- Four times the squared area based at x when P and i have the
same perpendicular radius R from the common matched edge x-z. -/
def axial (R t s c:K):K:=R^4*(1-c^2)+R^2*(t^2+s^2-2*t*s*c)

/-- p represents |t|; |c|≤1 entails t*c≤p. -/
theorem cylinder_floor (R t p s c:K) (hR:0≤R) (hs:0≤s) (hp:p^2=t^2)
    (hc:c^2≤1) (hct:t*c≤p): R^2*(p-s)^2≤axial R t s c := by
  have RR:=OrderedRing.mul_nonneg hR hR
  have RR':=OrderedRing.mul_nonneg RR RR
  have sR:=OrderedRing.mul_nonneg RR hs
  have m:=OrderedRing.mul_nonneg sR (show 0≤p-t*c by grind)
  have w:=OrderedRing.mul_nonneg RR' (show 0≤1-c^2 by grind)
  have q:R^2*p^2=R^2*t^2:=by rw [hp]
  unfold axial
  grind only

/-- After square roots, the very same axial coordinate p is tested
in both flags. Neither of the two remote/seam cap face areas enters. -/
theorem shared_axis (R p s3 s5 B1 B2:K) (h3:R*(s3-p)≤2*B1)
    (h5:R*(p-s5)≤2*B2) : R*(s3-s5)≤2*(B1+B2) := by grind only

/-- The sharp lower, in lengths intrinsic to the fixed link.
`delta` is U²−V², and `D` the matched edge's true length. -/
theorem sharp_geometry (A D R s3 s5 B delta:K) (hd:0≤D)
    (ha:R*D=2*A) (hs:(s3-s5)*D=delta) (h:R*(s3-s5)≤4*B) :
    A*delta ≤ 2*B*D^2 := by
  have DD:=OrderedRing.mul_nonneg hd hd
  have g:=OrderedRing.mul_le_mul_of_nonneg_right h DD
  have prod:(R*D)*((s3-s5)*D)=2*A*delta:=by rw [ha,hs]
  grind only

/-- Both identically coloured flags approach the same sharp extremum;
at c=1 at both sides the tetrahedra are planar. -/
theorem flat_attains (R t s3 s5:K) (h:2*t=s3+s5) :
    4*axial R t s3 1=R^2*(s3-s5)^2 ∧
    4*axial R t s5 1=R^2*(s3-s5)^2 := by
  have q:(2*t)^2=(s3+s5)^2:=congrArg (fun z:K=>z^2) h
  have t3:2*t*s3=(s3+s5)*s3:=by rw [h]
  have t5:2*t*s5=(s3+s5)*s5:=by rw [h]
  have qR:R^2*(2*t)^2=R^2*(s3+s5)^2:=by rw [q]
  have s3R:R^2*(2*t*s3)=R^2*((s3+s5)*s3):=by rw [t3]
  have s5R:R^2*(2*t*s5)=R^2*((s3+s5)*s5):=by rw [t5]
  constructor <;> unfold axial <;> grind only

/-- Scaled exact margins: A>27/100, U>19/20, V<16/25, U+V<8/5.
If B≤1/96, X≤1/80, Z≤3/50, the upper bound on A(U-V) would be
617/7500 <837/10000. Denominators are cleared exactly. -/
theorem reference_constants :
    3796*400>4200*361 ∧ 3796*625<4200*576 ∧
    1675*625<4200*256 ∧ 1271*10000>16800*729 ∧
    837>800 ∧ 2511>2468 := by decide

#print axioms cylinder_floor
#print axioms sharp_geometry
#print axioms flat_attains
#print axioms two_flags
#print axioms peripheral_floor
end LQG.SpinFoam.FixedLinkCapFaceFloor
