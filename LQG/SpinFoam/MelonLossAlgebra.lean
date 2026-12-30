import Lean

/-! Ordered-field arithmetic of the true normalized endpoint defects
and radial Abel bounds, independent of Mathlib's complex norm and
measure theory. The generic field/order classes have Mathlib adapters
into ℝ. No sampling of spin/boost labels is involved. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

theorem squared_loss_identity (r f b : R)
    (H : r^2=(1-f)*(1-b)) : 1-r^2=f+b-f*b := by grind

theorem normalized_loss_bounds (r f b : R)
    (hr0 : 0≤r) (hr1 : r≤1) (hf0 : 0≤f) (hf1 : f≤1)
    (hb0 : 0≤b) (hb1 : b≤1) (h : r^2=(1-f)*(1-b)) :
    f+b≤4*(1-r) ∧ 1-r≤f+b := by
  have hfb: 0≤f*b := OrderedRing.mul_nonneg hf0 hb0
  have fr:0≤1-f := by grind
  have br:0≤1-b := by grind
  have rr:0≤1-r := by grind
  have X := OrderedRing.mul_nonneg hf0 br
  have Y := OrderedRing.mul_nonneg hb0 fr
  have Z := OrderedRing.mul_nonneg hr0 rr
  have S := OrderedRing.mul_nonneg rr rr
  have H := squared_loss_identity r f b h
  constructor <;> grind

theorem abel_defect_lower (q r c ρ : R)
    (hq : 1≤2*q) (hq0 : 0≤q) (hc : 0≤c) (hρ : 0≤ρ)
    (H : c*ρ≤1-r) :
    2*(1-q)+c*ρ≤2*(1-q*r) := by
  have Q:0≤2*q-1 := by grind
  have D:0≤1-r-c*ρ := by grind
  have X:=OrderedRing.mul_nonneg Q (OrderedRing.mul_nonneg hc hρ)
  have Y:=OrderedRing.mul_nonneg hq0 D
  grind

/-- A CP¹×CP¹ loss lower bound ε+x+y can be separated into two
one-complex-dimensional radial kernels. The underlying polynomial
inequality does not deteriorate as ε approaches zero. -/
theorem pair_radial_denominator (ε x y : R) (he : 0≤ε) (hx : 0≤x) (hy : 0≤y) :
    (ε+x)*(ε+y)≤(ε+x+y)^2 := by
  have A:=OrderedRing.mul_nonneg he hx
  have B:=OrderedRing.mul_nonneg he hy
  have C:=OrderedRing.mul_nonneg hx hy
  have X:=OrderedRing.sq_nonneg (a:=x)
  have Y:=OrderedRing.sq_nonneg (a:=y)
  grind

theorem squared_triangle_loss (a b c : R) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a≤b+c) : a^2≤2*(b^2+c^2) := by
  have D : 0≤b+c-a := by grind
  have E : 0≤b+c+a := by grind
  have N:=OrderedRing.mul_nonneg D E
  have S:=OrderedRing.sq_nonneg (a:=b-c)
  grind

/-- From bounds D|u|≤g+s f and D|v|≤g+r f for the inverse
regular two-endpoint determinant matrix, derive an explicit
coercivity constant with the two determinant contributions shared. -/
theorem regular_norm_coercivity (D u v f g r s : R)
    (hD : 0≤D) (hu : 0≤u) (hv : 0≤v) (hf : 0≤f) (hg : 0≤g)
    (hr : 0≤r) (hs : 0≤s)
    (U : D*u≤g+s*f) (V : D*v≤g+r*f) :
    D^2*(u^2+v^2)≤2*(2+r^2+s^2)*(f^2+g^2) := by
  have A := squared_triangle_loss (D*u) g (s*f)
    (OrderedRing.mul_nonneg hD hu) hg (OrderedRing.mul_nonneg hs hf) U
  have B := squared_triangle_loss (D*v) g (r*f)
    (OrderedRing.mul_nonneg hD hv) hg (OrderedRing.mul_nonneg hr hf) V
  have S:=OrderedRing.sq_nonneg (a:=f)
  have R1:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=r)) (OrderedRing.sq_nonneg (a:=g))
  have R2:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=s)) (OrderedRing.sq_nonneg (a:=g))
  grind

/-- The exact Jordan relation gives |κ| |v|² ≤ g+P|u−v|. This
transverse estimate preserves its quartic nature after taking squares. -/
theorem parabolic_norm_coercivity (κ u v g P : R)
    (hκ : 0≤κ) (hu : 0≤u) (hg : 0≤g) (hP : 0≤P)
    (H : κ*v^2≤g+P*u) :
    κ^2*v^4≤2*(g^2+P^2*u^2) := by
  have A := squared_triangle_loss (κ*v^2) g (P*u)
    (OrderedRing.mul_nonneg hκ (OrderedRing.sq_nonneg (a:=v))) hg (OrderedRing.mul_nonneg hP hu) H
  grind

#print axioms normalized_loss_bounds
#print axioms abel_defect_lower
#print axioms pair_radial_denominator
#print axioms regular_norm_coercivity
#print axioms parabolic_norm_coercivity
end LQG.SpinFoam.ClosedTransport
