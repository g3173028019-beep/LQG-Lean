import LQG.Canonical.VarMetricReadout
/-! The true second-displacement tangent is the normalization of
a+s b in the metric RNC, not a itself. Control every affine
directional derivative with no regular-tetrahedron angle assumption. -/
namespace LQG.Canonical.VarReadout.Reg
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def box (x B:R):Prop:=-B≤x ∧ x≤B
theorem widen {x a b:R}(h:box x a)(ab:a≤b):box x b:=by unfold box at *;grind
theorem addBox {x y a b:R}(h:box x a)(k:box y b):box (x+y) (a+b):=by unfold box at *;grind
theorem mulBox {x y a b:R}(h:box x a)(k:box y b):box (x*y) (a*b):=by
  unfold box at *
  have a0:0≤a:=by grind
  have p:=OrderedRing.mul_le_mul_of_nonneg_left k.2 a0
  have n:=OrderedRing.mul_le_mul_of_nonneg_left k.1 a0
  by_cases sign:0≤y
  · have t:=OrderedRing.mul_le_mul_of_nonneg_right h.1 sign
    have r:=OrderedRing.mul_le_mul_of_nonneg_right h.2 sign;grind
  · have t:=OrderedRing.mul_le_mul_of_nonneg_right h.1 (show 0≤-y by grind)
    have r:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (show 0≤-y by grind);grind
theorem close_sum {x y b c E:R}(h:box (x-y) b)(k:box (y-c) E):box (x-c) (b+E):=by unfold box at *;grind
private theorem upperSq {x y:R}(yp:0≤y)(xy:x^2≤y^2):x≤y:=by
   apply Classical.byContradiction;intro n
   have p:=OrderedRing.mul_pos (show 0<x-y by grind) (show 0<x+y by grind);grind

/-- l²=|a+s b|² in the true h-RNC; c=<a,b>. p,q are the
values of the SAME affine covector df on the two parent unit rays. -/
theorem direction (c s l t p q K:R)(cp:box c 1)(s0:0≤s)(ss:2*s≤1)(lp:0≤l)
    (length:l^2=1+2*s*c+s^2)(unit:l*t=1)(pK:box p K)(qK:box q K):
    box (t*(p+s*q)-p) (4*K*s) ∧ box (t*(p+s*q)) (K+4*K*s):=by
  have z:=mulBox (show box s s by unfold box;grind) cp
  unfold box at z
  have lo:=upperSq (x:=1-s) lp (by grind)
  have hi:=upperSq (x:=l) (show 0≤1+s by grind) (by grind)
  have t0:0≤t:=by
     apply Classical.byContradiction;intro n
     have b:=OrderedRing.mul_nonneg lp (show 0≤-t by grind);grind
  have t2: t≤2:=by
     have b:=OrderedRing.mul_nonneg (show 0≤2*l-1 by grind) t0;grind
  have tbox:box t 2:=by unfold box;grind
  have delta:=mulBox tbox (show box (1-l) s by unfold box;grind)
  have tdelta:box (t-1) (2*s):=by unfold box at *;grind
  have d1:=mulBox tdelta pK
  have d2:=mulBox tbox (mulBox (show box s s by unfold box;grind) qK)
  have d:=addBox d1 d2
  have full:=addBox d pK
  unfold box at *;grind
#print axioms direction
end LQG.Canonical.VarReadout.Reg
