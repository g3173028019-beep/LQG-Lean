import LQG.Canonical.VarMetricReadout
/-! Geodesic-free normal-chart model for the actual 3 interkink
separations. For an arbitrary angle c between the first two unit rays,
choose first radius r*ε², second ε², third ε⁸. No identity of the
longest pair is frozen across the crossover c=1/4. -/
namespace LQG.Canonical.VarReadout.Kink
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem sqL {x y:R}(xp:0≤x)(xy:x≤y):x^2≤y^2:=by
  have p:=OrderedRing.mul_nonneg (show 0≤y-x by grind) (show 0≤y+x by grind);grind
private theorem sqUp {x y:R}(yp:0≤y)(e:x^2≤y^2):x≤y:=by
  apply Classical.byContradiction;intro bad;have p:=OrderedRing.mul_pos (show 0<x-y by grind) (show 0<x+y by grind);grind

def isLo (x y z l:R):Prop:=l≤x ∧ l≤y ∧ l≤z ∧ (l=x ∨ l=y ∨ l=z)
def isHi (x y z l:R):Prop:=x≤l ∧ y≤l ∧ z≤l ∧ (l=x ∨ l=y ∨ l=z)
def chord (r c:R):R:=r^2+1-2*r*c
def far (r z t:R):R:=r^2+z^2-2*r*z*t

/-- s is the ordinary positive sqrt(c²+3). No assumption of a
uniform angular separation, as the second cone itself collapses. -/
theorem choose_radius (c s:R)(h1:-1<c)(h2:c<1)(root:s^2=c^2+3)(sp:0≤s):
    ∃r:R,1<r ∧ r≤2 ∧ isLo (chord r c) (r^2) 1 1 ∧ isHi (chord r c) (r^2) 1 4:=by
  by_cases low:4*c≤1
  · have sl:1-c<s:=by
      apply Classical.byContradiction;intro n
      have d:=sqL sp (show s≤1-c by grind);grind
    have sr:s≤2-c:=sqUp (by grind) (by grind)
    have rr:1<c+s:=by grind
    have rr1:=sqL (show (0:R)≤1 by grind) (Std.le_of_lt rr)
    have rr2:=sqL (show 0≤c+s by grind) (show c+s≤2 by grind)
    have cH:chord (c+s) c=4:=by unfold chord;grind
    refine ⟨c+s,rr,by grind,?_,?_⟩ <;>simp only [cH,isLo,isHi] <;>grind
  · refine ⟨2,by grind,by grind,?_,?_⟩ <;>simp only [isLo,isHi,chord] <;>grind

/-- Uniform absolute squared-distance error when the third point
has rescaled radius z≤1 and unit-vector inner product −1≤t≤1. -/
theorem far_bounds (r z t:R)(r0:0≤r)(r2:r≤2)(z0:0≤z)(z1:z≤1)(t0:-1≤t)(t1:t≤1):
   r^2-5*z≤far r z t ∧ far r z t≤r^2+5*z:=by
   have rz:=OrderedRing.mul_nonneg r0 z0
   have rz2:=OrderedRing.mul_le_mul_of_nonneg_right r2 z0
   have a:=OrderedRing.mul_le_mul_of_nonneg_left t0 rz
   have b:=OrderedRing.mul_le_mul_of_nonneg_left t1 rz
   have c:=OrderedRing.mul_le_mul_of_nonneg_left z1 z0
   have d:=OrderedRing.mul_nonneg z0 z0
   unfold far;grind

theorem extremal_error (a b c A B C l h L H E:R)(ep:0≤E)
    (q1:a-E≤A ∧ A≤a+E)(q2:b-E≤B ∧ B≤b+E)(q3:c-E≤C ∧ C≤c+E)
    (x:isLo a b c l)(y:isHi a b c h)(u:isLo A B C L)(v:isHi A B C H):
    l-E≤L ∧ L≤l+E ∧ h-E≤H ∧ H≤h+E:=by
    unfold isLo at x u;unfold isHi at y v;grind

/-- L and H are the ACTUAL measured extrema of the perturbed three
squared distances, not of some fixed ordered pair. z=ε⁶, W=L/H, so
even after dividing 4W−1 by ε it tends to zero. -/
theorem uniform_jet (r c t u z L H W:R)(rp:0<r)(rs:r≤2)(zp:0≤z)(small:4*z≤1)
   (t0:-1≤t)(t1:t≤1)(u0:-1≤u)(u1:u≤1)
   (baseLo:isLo (chord r c) (r^2) 1 1)(baseHi:isHi (chord r c) (r^2) 1 4)
   (low:isLo (chord r c) (far r z t) (far 1 z u) L)
   (high:isHi (chord r c) (far r z t) (far 1 z u) H)(ratio:H*W=L):
   2≤H ∧ -(25*z)≤2*(4*W-1) ∧ 2*(4*W-1)≤25*z:=by
  have e0:0≤5*z:=by grind
  have a:=far_bounds r z t (Std.le_of_lt rp) rs zp (by grind) t0 t1
  have b:=far_bounds 1 z u (by grind) (by grind) zp (by grind) u0 u1
  have y:=extremal_error (chord r c) (r^2) 1 (chord r c) (far r z t) (far 1 z u) 1 4 L H (5*z) e0
     (by grind) a (by grind) baseLo baseHi low high
  have h:2≤H:=by grind
  refine ⟨h,?_,?_⟩
  · apply Classical.byContradiction;intro n
    have w:4*W-1<0:=by grind
    have p:=OrderedRing.mul_nonneg (show 0≤H-2 by grind) (show 0≤1-4*W by grind)
    grind
  · apply Classical.byContradiction;intro n
    have w:0<4*W-1:=by grind
    have p:=OrderedRing.mul_nonneg (show 0≤H-2 by grind) (show 0≤4*W-1 by grind)
    grind
#print axioms choose_radius
#print axioms uniform_jet
end LQG.Canonical.VarReadout.Kink
