import LQG.Kinematics.TrefoilSixFluxPunctures
/-! Resolve the physical orientation of all six crossings. Moving along
the positive circular phase chart t*(1−s²+2is)/(1+s²), the actual normal
coordinate of the stereographic knot is a nonvanishing positive factor
times ±s near zero. No derivative of a chosen implicit cut is assumed
(the sum-of-squares cut itself has vanishing gradient on the knot). -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def orient (i:Site):R:=if pos i then 1 else -1
theorem cube_prod (t v:Phase R):cube (t*v)=cube t*cube v:=by
  apply Subtype.ext
  change (((t.val.mul v.val).mul (t.val.mul v.val)).mul (t.val.mul v.val))=
    ((t.val.mul t.val).mul t.val).mul ((v.val.mul v.val).mul v.val)
  apply Z.ext <;> dsimp [Z.mul] <;> grind
def factor (s:R):R:=6-20*s*s+6*s*s*s*s
theorem cubic_velocity (s:R):
    (cube (base s)).val.im*(1+s*s)*(1+s*s)*(1+s*s)=s*factor s:=by
  let a:=1-s*s;let b:=2*s;let D:=1+s*s;let d:=D⁻¹
  have h:D*d=1:=Field.mul_inv_cancel (by dsimp [D];have q:=OrderedRing.sq_nonneg (a:=s);grind)
  change ((Z.mul (Z.mul ⟨a*d,b*d⟩ ⟨a*d,b*d⟩) ⟨a*d,b*d⟩).im)*D*D*D=s*factor s
  have poly:3*a*a*b-b*b*b=s*factor s:=by dsimp [a,b,factor];grind
  dsimp only [Z.mul];grind
theorem group_through (t:Phase R):t*base 0=t:=by
  have zero:base (0:R)=1:=by
    apply Subtype.ext;change (⟨reChart 0,imChart 0⟩:Z R)=Z.one
    have i:=Field.mul_inv_cancel (a:=(1:R)) (by grind);apply Z.ext <;> dsimp [Z.one,reChart,imChart]
    all_goals rw [show 1+(0:R)*0=1 by grind];grind
  rw [zero,unitR]
theorem exact_variation {l r:R} (good:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3) (i:Site) (s:R):
    let q:=site h g half root i*base s
    let D:=1+s*s
    (knot l r q).2.1*(1-(lift l r q).2.im)*D*D*D=l*orient i*s*factor s:=by
  let q:=site h g half root i*base s
  have c:(cube q).val.im=orient i*(cube (base s)).val.im:=by
    dsimp only [q];rw [cube_prod]
    change (Z.mul (cube (site h g half root i)).val (cube (base s)).val).im=_
    rw [label_cubes];dsimp [Z.mul,orient];grind
  have nz:=lift_not_pole good q
  have d:=Field.mul_inv_cancel (a:=1-(lift l r q).2.im) (by grind)
  have physical:(knot l r q).2.1*(1-(lift l r q).2.im)=l*(cube q).val.im:=by
    change ((1-(lift l r q).2.im)⁻¹*(l*(cube q).val.im))*(1-(lift l r q).2.im)=_;grind
  change (knot l r q).2.1*(1-(lift l r q).2.im)*(1+s*s)*(1+s*s)*(1+s*s)=_
  rw [physical,c];have v:=cubic_velocity s;grind
theorem oriented_side {l r:R} (good:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3)
    (i:Site) (s:R) (locality:16*s*s<1):
    0<(knot l r (site h g half root i*base s)).2.1 ↔ 0<orient i*s:=by
  have b:0<factor s:=by have z:=OrderedRing.sq_nonneg (a:=s*s);unfold factor;grind
  have d:0<1+s*s:=by have z:=OrderedRing.sq_nonneg (a:=s);grind
  let q:=site h g half root i*base s
  have p:=lift_not_pole good q
  let F:=(1-(lift l r q).2.im)*(1+s*s)*(1+s*s)*(1+s*s)
  have plus:0<F:=OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos p d) d) d
  have right:0<l*factor s:=OrderedRing.mul_pos good.left b
  have h0:=exact_variation good h g half root i s
  have eq:(knot l r q).2.1*F=(orient i*s)*(l*factor s):=by dsimp only [F,q];dsimp only at h0;grind
  have pos {u v:R} (hv:0<v):0<u*v↔0<u:=by
    constructor
    · intro hh;rcases OrderedRing.mul_pos_iff.mp hh with k|k <;> grind
    · exact fun hu=>OrderedRing.mul_pos hu hv
  change 0<(knot l r q).2.1 ↔ _
  rw [←pos plus,eq,pos right]
#print axioms cubic_velocity
#print axioms exact_variation
#print axioms oriented_side
end LQG.Kinematics.Trefoil
