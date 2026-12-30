import LQG.SpinFoam.MelonLossAlgebra

/-! Field-generic real/imaginary component algebra for the normalized
Weyl overlap in a physical reduced internal face. This proves the
exact normalized determinant defect identity without relying on the
now inaccessible complex-number Mathlib runtime. The structures are
the literal real/imaginary components, not discretized spinors. -/
namespace LQG.SpinFoam.ClosedTransport.WeylNorm
open Lean.Grind Std

abbrev C (R : Type) := R×R
abbrev Weyl (R : Type) := C R×C R
variable {R : Type} [CommRing R]

def cadd (z w : C R) : C R := (z.1+w.1,z.2+w.2)
def csub (z w : C R) : C R := (z.1-w.1,z.2-w.2)
def cconj (z : C R) : C R := (z.1,-z.2)
def cmul (z w : C R) : C R := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def magnitudeSq (z : C R) : R := z.1^2+z.2^2
def cscale (c : C R) (z : Weyl R) : Weyl R := (cmul c z.1,cmul c z.2)
def herm (z w : Weyl R) : C R := cadd (cmul (cconj z.1) w.1) (cmul (cconj z.2) w.2)
def determinant (z w : Weyl R) : C R := csub (cmul z.1 w.2) (cmul z.2 w.1)
def weylSize (z : Weyl R) : R := magnitudeSq z.1+magnitudeSq z.2
def reverse (z : Weyl R) : Weyl R := (cconj z.2,(-z.1.1,z.1.2))

theorem magnitude_mul (z w : C R) :
    magnitudeSq (cmul z w)=magnitudeSq z*magnitudeSq w := by
  simp only [magnitudeSq,cmul]
  grind

theorem magnitude_conj (z : C R) : magnitudeSq (cconj z)=magnitudeSq z := by
  simp only [cconj,magnitudeSq];grind

theorem size_scale (c : C R) (z : Weyl R) :
    weylSize (cscale c z)=magnitudeSq c*weylSize z := by
  simp only [weylSize,cscale]
  rw [magnitude_mul,magnitude_mul]
  grind

theorem det_scale (a b : C R) (z w : Weyl R) :
    determinant (cscale a z) (cscale b w)=cmul (cmul a b) (determinant z w) := by
  apply Prod.ext <;> simp only [determinant,cscale,csub,cmul] <;> grind

theorem herm_scale (a b : C R) (z w : Weyl R) :
    herm (cscale a z) (cscale b w)=cmul (cmul (cconj a) b) (herm z w) := by
  apply Prod.ext <;> simp only [herm,cscale,cadd,cmul,cconj] <;> grind

theorem reverse_herm (z w : Weyl R) :
    herm (reverse z) (reverse w)=cconj (herm z w) := by
  apply Prod.ext <;> simp only [herm,reverse,cconj,cadd,cmul] <;> grind

theorem lagrange_components (z w : Weyl R) :
    magnitudeSq (herm z w)+magnitudeSq (determinant z w)=weylSize z*weylSize w := by
  simp only [magnitudeSq,herm,determinant,weylSize,cconj,cadd,cmul,csub]
  grind

end LQG.SpinFoam.ClosedTransport.WeylNorm

namespace LQG.SpinFoam.ClosedTransport.WeylNorm
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

theorem magnitude_nonneg (z : C R) : 0≤magnitudeSq z := by
  unfold magnitudeSq
  have A := OrderedRing.sq_nonneg (a:=z.1)
  have B := OrderedRing.sq_nonneg (a:=z.2)
  grind

theorem magnitude_zero_iff (z : C R) : magnitudeSq z=0 ↔ z=(0,0) := by
  constructor
  · intro H
    have h0:=OrderedRing.sq_nonneg (a:=z.1)
    have h1:=OrderedRing.sq_nonneg (a:=z.2)
    unfold magnitudeSq at H
    have A:z.1*z.1=0 := by grind
    have B:z.2*z.2=0 := by grind
    exact Prod.ext ((Field.of_mul_eq_zero A).elim id id) ((Field.of_mul_eq_zero B).elim id id)
  · rintro rfl
    simp only [magnitudeSq];grind

theorem weyl_size_nonneg (z : Weyl R) : 0≤weylSize z := by
  unfold weylSize
  have A:=magnitude_nonneg z.1
  have B:=magnitude_nonneg z.2
  grind

theorem weyl_size_zero_iff (z : Weyl R) : weylSize z=0 ↔ z=((0,0),(0,0)) := by
  constructor
  · intro H
    unfold weylSize at H
    have A:=magnitude_nonneg z.1
    have B:=magnitude_nonneg z.2
    have h0 : magnitudeSq z.1=0 := by grind
    have h1 : magnitudeSq z.2=0 := by grind
    exact Prod.ext ((magnitude_zero_iff z.1).mp h0) ((magnitude_zero_iff z.2).mp h1)
  · rintro rfl
    simp only [weylSize,magnitudeSq];grind

theorem size_positive (z : Weyl R) (hz : z≠((0,0),(0,0))) :
    0<weylSize z := by
  have H:=weyl_size_nonneg z
  have N : weylSize z≠0 := fun h=>hz ((weyl_size_zero_iff z).mp h)
  grind

def overlapSq (z w : Weyl R) : R :=
  magnitudeSq (herm z w)/(weylSize z*weylSize w)

def detDefect (z w : Weyl R) : R :=
  magnitudeSq (determinant z w)/(weylSize z*weylSize w)

theorem overlap_defect_exact (z w : Weyl R)
    (hz : z≠((0,0),(0,0))) (hw : w≠((0,0),(0,0))) :
    overlapSq z w+detDefect z w=1 := by
  have Z := size_positive z hz
  have W := size_positive w hw
  have D : weylSize z*weylSize w≠0 := by
    intro h
    rcases Field.of_mul_eq_zero h with h|h <;> grind
  have H:=lagrange_components z w
  unfold overlapSq detDefect
  grind

theorem projective_defect_invariant (a b : C R) (z w : Weyl R)
    (ha : a≠(0,0)) (hb : b≠(0,0)) :
    detDefect (cscale a z) (cscale b w)=detDefect z w := by
  have A : magnitudeSq a≠0 := fun h=>ha ((magnitude_zero_iff a).mp h)
  have B : magnitudeSq b≠0 := fun h=>hb ((magnitude_zero_iff b).mp h)
  unfold detDefect
  rw [det_scale,magnitude_mul,magnitude_mul,size_scale,size_scale]
  by_cases hz:weylSize z=0
  · rw [hz];grind
  · by_cases hw:weylSize w=0
    · rw [hw];grind
    · grind

/-- Exact squared modulus loss for two normalized source/sink overlaps.
The boost factor has modulus one, and reversing both sink rays
conjugates but does not change the squared modulus. -/
theorem two_end_loss (z0 w0 z1 w1 : Weyl R)
    (hz0 : z0≠((0,0),(0,0))) (hw0 : w0≠((0,0),(0,0)))
    (hz1 : z1≠((0,0),(0,0))) (hw1 : w1≠((0,0),(0,0))) :
    1-overlapSq z0 w0*overlapSq z1 w1 =
      detDefect z0 w0+detDefect z1 w1-detDefect z0 w0*detDefect z1 w1 := by
  have A := overlap_defect_exact z0 w0 hz0 hw0
  have B := overlap_defect_exact z1 w1 hz1 hw1
  grind

#print axioms lagrange_components
#print axioms magnitude_zero_iff
#print axioms overlap_defect_exact
#print axioms projective_defect_invariant
#print axioms two_end_loss
end LQG.SpinFoam.ClosedTransport.WeylNorm
