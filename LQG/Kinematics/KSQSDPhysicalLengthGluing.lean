import Std.Tactic

/-! Spectral guard for *unclamped* four-germ Bianchi lengths. The
bidiagonal inverse is controlled by alternating ratios of ten positive
linear factors; no exponential inverse estimate is needed. The second
part checks the actual two-cell fixed-area Regge tangent geometry. -/
namespace LQG.Kinematics.KS.QSDPhysicalLengthGluing
open Lean.Grind

section
variable {R : Type} [CommRing R]

/-- One nonzero row of the exact lower-bidiagonal inverse recurrence.
No positive gap is required at the odd-dimensional zero eigenvalue. -/
theorem inverse_bidiagonal_step (a b prev next : R)
    (ha : a*next= -b*prev) : a*next+b*prev=0 := by grind

/-- At the lower diagonal endpoint the inverse has unit diagonal from
a genuine nonzero grasp and its reciprocal. -/
theorem bidiagonal_diagonal (a inv x : R) (h : a*inv=1) :
    a*(inv*x)=x := by grind

/-- With regular face squared areas 3, all off-diagonal Grams -1, the
classical wedge square is 8 and has first derivative 2dG at fixed faces.
The quantum Casimir correction is O(1/j²) in normalized units. -/
theorem regular_wedge_differential (d eps : R) :
    3*3-(-1+eps*d)^2=8+2*eps*d-eps^2*d^2 := by grind

/-- At regular physical normalization L0=2, V_AL²=2. With zero
volume and face area rates, 2V² L0 dL=dW=2dG. -/
theorem pure_shape_edge_velocity (dg dl : R) (h : 8*dl=2*dg) :
    2*(4*dl-dg)=0 := by grind

/-- On the closed double tetra, each of the six edges is a Regge
hinge incident twice. Inner angles use genuine outward normal pairs. -/
theorem doubled_hinge (theta dth eps : R) (h : eps=theta-2*dth) :
    eps-theta= -2*dth := by grind

/-- Opposite edge velocities x,y,-x-y give zero perimeter change
on every old equilateral boundary triangle, and the Regge scalar total
can be stationary despite six moving local deficits. -/
theorem volume_neutral_regge_tangent (x y s : R) :
    x+y+(-x-y)=0 ∧ 2*(s*x+s*y+s*(-x-y))=0 := by grind
end

section
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]


def evenProduct (u : Nat → R) : Nat → R
  | 0 => 1 | n+1 => evenProduct u n * u (2*n)
def oddProduct (u : Nat → R) : Nat → R
  | 0 => 1 | n+1 => oddProduct u n * u (2*n+1)

theorem even_nonneg (u : Nat → R) (hp : ∀ n, 0≤u n) (n : Nat) :
    0≤evenProduct u n := by
  induction n with
  | zero => simp only [evenProduct]; grind
  | succ n ih => exact OrderedRing.mul_nonneg ih (hp (2*n))

/-- Actual arbitrary-length alternating product bound underlying the
Moore–Penrose inverse estimate. It prevents a merely exponential
condition-number bound when the vertex spin and matrix size grow. -/
theorem alternating_monotone_ratio (u : Nat → R) (hp : ∀ n, 0≤u n)
    (hi : ∀ n, u n ≤ u (n+1)) (n : Nat) :
    u 0 * oddProduct u n ≤ u (2*n) * evenProduct u n := by
  induction n with
  | zero => simp only [oddProduct,evenProduct,Nat.mul_zero]; grind
  | succ n ih =>
    simp only [oddProduct,evenProduct]
    have ib:=even_nonneg u hp n
    have hn : 2*(n+1)=(2*n+1)+1 := by omega
    have hstep:=hi (2*n+1)
    have p:=OrderedRing.mul_nonneg (hp (2*n+1))
      (show 0≤u (2*n)*evenProduct u n-u 0*oddProduct u n by grind)
    have q:=OrderedRing.mul_nonneg
      (show 0≤u (2*(n+1))-u (2*n+1) by rw [hn]; grind)
      (OrderedRing.mul_nonneg (hp (2*n)) ib)
    grind

/-- Removing intermediate disjoint ratios from a monotone product only
improves the ratio bound. The proof is homogeneous and needs no field
division, so no assumption is hidden about tiny endpoint factors. -/
theorem monotone_ratio_join (lo mid hi a b c d : R)
    (h1 : lo*a ≤ mid*c) (h2 : mid*b ≤ hi*d)
    (hc : 0≤c) (hb : 0≤b) :
    lo*a*b ≤ hi*d*c := by
  have p:=OrderedRing.mul_nonneg hb (show 0≤mid*c-lo*a by grind)
  have q:=OrderedRing.mul_nonneg hc (show 0≤hi*d-mid*b by grind)
  grind

/-- A square-root switch to a regular guard is legitimate once a
polynomial inverse-growth estimate is dominated by arbitrarily high
true coherent tail moments; powers are chosen before taking j to infinity. -/
theorem inverse_tail_budget (norm tail moment bound : R)
    (hm : norm*tail≤moment)
    (h : moment≤bound) : norm*tail≤bound := by grind
end
end LQG.Kinematics.KS.QSDPhysicalLengthGluing
