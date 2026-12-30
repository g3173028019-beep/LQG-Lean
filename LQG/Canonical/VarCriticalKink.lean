import LQG.Canonical.VarAnisotropicKink
/-! At cos(angle)=1/4 the limiting triangle has two equal longest
sides. The habitat requires three DISTINCT finite distances. On a
constant-metric patch move the first kink inwards by ε⁴. This breaks
the tie at the stipulated order, without assuming stability of the
identity of an extremum. -/
namespace LQG.Canonical.VarReadout.Kink
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem z_bound(s:R)(p:0<s)(small:8*s≤1):0≤s^3 ∧ 64*s^3≤s:=by
  have a:=OrderedRing.mul_le_mul_of_nonneg_right small (Std.le_of_lt p)
  have b:=OrderedRing.mul_le_mul_of_nonneg_right a (Std.le_of_lt p)
  have c:=OrderedRing.mul_pos p p
  have z:=OrderedRing.mul_pos c p;grind

/-- s=ε², z=s³. No restrictions on how the third unit ray projects
onto the first two beyond Cauchy–Schwarz. Four times each physical
squared distance divided by ε⁴ has the same ordering as h,m,l. -/
theorem tie_broken (s c t u:R)(sp:0<s)(small:8*s≤1)(c0:4*c=1)
    (t0:-1≤t)(t1:t≤1)(u0:-1≤u)(u1:u≤1) :
    let r:=2-s;let z:=s^3
    let h:=chord r c;let m:=far r z t;let l:=far 1 z u
    l<m ∧ m<h ∧ 4-4*s≤h ∧ h≤4 ∧ 1-5*z≤l ∧ l≤1+5*z:=by
  dsimp only
  have zb:=z_bound s sp small
  have m:=far_bounds (2-s) (s^3) t (by grind) (by grind) zb.1 (by grind) t0 t1
  have l:=far_bounds 1 (s^3) u (by grind) (by grind) zb.1 (by grind) u0 u1
  have r:=congrArg (fun x:R=>(2-s)*x) c0
  have a:=OrderedRing.mul_pos sp sp
  have b:=OrderedRing.mul_le_mul_of_nonneg_right small (Std.le_of_lt sp)
  unfold chord;grind

/-- After the tie-splitting perturbation the sorted weight W=l/h is
still 1/4+O(s)=1/4+O(ε²), enough after one division by ε. -/
theorem finite_jet (s c t u W:R)(sp:0<s)(small:8*s≤1)(c0:4*c=1)
    (t0:-1≤t)(t1:t≤1)(u0:-1≤u)(u1:u≤1)
    (r:chord (2-s) c*W=far 1 (s^3) u):
    -(5*s)≤2*(4*W-1) ∧ 2*(4*W-1)≤5*s:=by
  have a:=tie_broken s c t u sp small c0 t0 t1 u0 u1
  dsimp only at a
  have z:=z_bound s sp small
  have h:2≤chord (2-s) c:=by grind
  constructor
  · apply Classical.byContradiction;intro bad
    have p:=OrderedRing.mul_nonneg (show 0≤chord (2-s) c-2 by grind) (show 0≤1-4*W by grind);grind
  · apply Classical.byContradiction;intro bad
    have p:=OrderedRing.mul_nonneg (show 0≤chord (2-s) c-2 by grind) (show 0≤4*W-1 by grind);grind

#print axioms tie_broken
#print axioms finite_jet
end LQG.Canonical.VarReadout.Kink
