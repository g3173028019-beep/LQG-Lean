import Std

/-! # True area and radial measure for independent self-dual punctures
In the multi-colour sector the true scaled area is Σ√(1+s_i²), not Σs_i.
At n≈Q^(2/3) the difference produces a finite phase even though it is
subleading in entropy. From the original one-colour mass shell for each
individual s_i this leaf proves the first correction with a positive
explicit remainder for every finite word, and controls the true-area
Jacobian under a common dilation. No statistical moment is assumed. -/
namespace LQG.Phenomenology.SelfDualManyArea
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Puncture (R:Type) [Field R] [LE R] [LT R] where
  s : R
  e : R
  hs : 0<s
  he : 0≤e
  spec : e*e=1+s*s

theorem one_puncture (w:Puncture R) :
    0<w.e-w.s ∧ w.e-w.s<1 ∧
    0≤1/(2*w.s)-(w.e-w.s) ∧ 1/(2*w.s)-(w.e-w.s)≤1/(8*w.s^3) ∧
    0≤w.s-w.s^2/w.e ∧ w.s-w.s^2/w.e≤w.e-w.s := by
  have s:=w.hs; have e:=w.he; have spec:=w.spec
  have s2:=OrderedRing.mul_pos s s
  have ep : 0<w.e+1 := by grind
  have eBig : 1<w.e := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ep).mp; grind
  have ed : 0<w.e+w.s := by grind
  have dpos : 0<w.e-w.s := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ed).mp; grind
  have dsmall : w.e-w.s<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ed).mp; grind
  have sq:=OrderedRing.mul_nonneg (show 0≤w.e-w.s by grind) (show 0≤w.e-w.s by grind)
  have p2:0<2*w.s := by grind
  have s3:=OrderedRing.mul_pos s2 s
  have p8:0<8*w.s^3 := by grind
  have inv₂:=Field.mul_inv_cancel (Preorder.ne_of_gt p2)
  have inv₈:=Field.mul_inv_cancel (Preorder.ne_of_gt p8)
  have ep':0<w.e := by grind
  have invE:=Field.mul_inv_cancel (Preorder.ne_of_gt ep')
  have near:2*w.s*(w.e-w.s)≤1 := by grind
  have lo:=OrderedRing.mul_pos p2 dpos
  have cap:=OrderedRing.mul_nonneg (show 0≤1-2*w.s*(w.e-w.s) by grind)
                 (show 0≤1+2*w.s*(w.e-w.s) by grind)
  have ca:(1/(2*w.s))*(2*w.s)=1 := by simp only [Field.div_eq_mul_inv]; grind
  have cb:(1/(8*w.s^3))*(8*w.s^3)=1 := by simp only [Field.div_eq_mul_inv]; grind
  have ce:(w.s^2/w.e)*w.e=w.s^2 := by
    calc (w.s^2/w.e)*w.e = w.s^2*(w.e*w.e⁻¹) := by simp only [Field.div_eq_mul_inv]; grind
         _ = w.s^2 := by rw [invE]; grind
  have corr:(1/(2*w.s)-(w.e-w.s))*(8*w.s^3)=(2*w.s*(w.e-w.s))^2 := by
    calc _ = 4*w.s^2*((1/(2*w.s))*(2*w.s)-2*w.s*(w.e-w.s)) := by grind
         _ = 4*w.s^2*(1-2*w.s*(w.e-w.s)) := by rw [ca]
         _ = 4*w.s^2*(w.e-w.s)^2 := by congr 1; grind
         _ = _ := by grind
  refine ⟨dpos,dsmall,?_,?_,?_,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p2).mp
    simp only [Field.div_eq_mul_inv]; grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p8).mp
    rw [corr,cb]; grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ep').mp
    have h:=OrderedRing.mul_pos s dpos
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ep').mp
    grind

def acc (f:Puncture R→R) : List (Puncture R)→R
  | [] => 0
  | w::ws => f w + acc f ws

def Area (w:List (Puncture R)) := acc (fun a=>a.e) w
def totalColour (w:List (Puncture R)) := acc (fun a=>a.s) w
def invMoment (w:List (Puncture R)) := acc (fun a=>1/(2*a.s)) w
def cubicRemainder (w:List (Puncture R)) := acc (fun a=>1/(8*a.s^3)) w
def radialNumer (w:List (Puncture R)) := acc (fun a=>a.s^2/a.e) w
def count (w:List (Puncture R)) := acc (fun _=>(1:R)) w

/-- For fixed shape p_i=s_i/S the true derivative is radialNumer/S.
Thus S−n≤S dQ/dS≤S. More sharply, its deficit is bounded by the
actual area excess, not a free parameter fitted to the shell. -/
theorem exact_area_window (w:List (Puncture R)) :
    0≤Area w-totalColour w ∧ Area w-totalColour w≤count w ∧
    0≤invMoment w-(Area w-totalColour w) ∧
    invMoment w-(Area w-totalColour w)≤cubicRemainder w ∧
    0≤totalColour w-radialNumer w ∧ totalColour w-radialNumer w≤Area w-totalColour w := by
  induction w with
  | nil => simp only [Area,totalColour,count,invMoment,cubicRemainder,radialNumer,acc]; grind
  | cons w ws ih =>
    have h:=one_puncture w
    simp only [Area,totalColour,count,invMoment,cubicRemainder,radialNumer,acc] at ih ⊢
    grind
end LQG.Phenomenology.SelfDualManyArea
#print axioms LQG.Phenomenology.SelfDualManyArea.one_puncture
#print axioms LQG.Phenomenology.SelfDualManyArea.exact_area_window
