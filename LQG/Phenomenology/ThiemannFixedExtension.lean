import LQG.Phenomenology.ThiemannThresholdContrast

/-! # Order of the extension and threshold limits

For fixed cot β≠0 every state in an arbitrarily shaped window
0<t≤b has at most 4 b²/cot²β miss probability. This *fixed-extension*
control complements the scale-independent lower bound with cot β=2a.
At cot β=0 the matched reflection is exactly −1 for positive energies.
The last identity evaluates the actual phase velocity in this chart:
its distribution of phase becomes a Cauchy density in t. -/
namespace LQG.Phenomenology.TRVisibility
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem fixed_real_deficit (u:R){t b:R}(T:0<t)(B:t≤b):
    u*u-2*b*b≤u*u*phR u t:=by
  have D:=d_pos u T
  have I:=Field.mul_inv_cancel (Preorder.ne_of_gt D)
  have Q:0≤(b-t)*(b+t):=OrderedRing.mul_nonneg (by grind) (by grind)
  have L:=OrderedRing.mul_nonneg (sq_nn u) Q
  have K:=OrderedRing.mul_nonneg (sq_nn b) (sq_nn t)
  have E:phR u t*d u t=u*u-t*t:=by
    simp only [phR,Field.div_eq_mul_inv];grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right D).mp
  calc _ ≤u*u*(u*u-t*t):=by unfold d;grind
       _=u*u*phR u t*d u t:=by rw [←E];grind

theorem fixed_extension_loss {X:Type}(M:State X R)(u b:R)(t:X→R)
    (range:∀k,0<t k ∧ t k≤b)
    (U:M.admissible fun k=>phR u (t k))(V:M.admissible fun k=>phI u (t k)):
    let x:=M.avg fun k=>phR u (t k);let y:=M.avg fun k=>phI u (t k)
    u*u*(1-x*x-y*y)≤4*b*b:=by
  let x:=M.avg fun k=>phR u (t k);let y:=M.avg fun k=>phI u (t k)
  have W:=M.lower (M.linearDom U V (u*u) 0) (fun k=> show u*u-2*b*b≤_ by
    have h:=fixed_real_deficit u (range k).1 (range k).2;grind)
  rw [M.linear U V] at W
  change u*u-2*b*b≤u*u*x+0*y at W
  have A:=OrderedRing.mul_nonneg (sq_nn u) (sq_nn (1-x))
  have B:=OrderedRing.mul_nonneg (sq_nn u) (sq_nn y)
  change u*u*(1-x*x-y*y)≤4*b*b;grind

theorem vertical_constant {t:R}(T:0<t):phR 0 t= -1 ∧ phI 0 t=0:=by
  have H:=Field.mul_inv_cancel (Preorder.ne_of_gt (d_pos (0:R) T))
  unfold phR phI d at *;simp only [Field.div_eq_mul_inv];constructor <;> grind

/-- Signed current of the logarithmic phase; no global logarithm
is assumed, and both numerator and denominator contribute. -/
theorem cot_current (u t v:R):
    TRDelayCore.argumentRate u t 0 v-TRDelayCore.argumentRate u (-t) 0 (-v)
    =2*u*v/d u t:=by
  have S : TRDelayCore.mag u (-t)=d u t:=by unfold TRDelayCore.mag d;grind
  have N : TRDelayCore.mag u t=d u t:=rfl
  simp only [TRDelayCore.argumentRate,S,N,TRDelayCore.flux,Field.div_eq_mul_inv]
  grind

end LQG.Phenomenology.TRVisibility
#print axioms LQG.Phenomenology.TRVisibility.fixed_extension_loss
#print axioms LQG.Phenomenology.TRVisibility.cot_current
