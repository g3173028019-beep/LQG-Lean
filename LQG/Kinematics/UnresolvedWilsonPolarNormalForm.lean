import LQG.Kinematics.UnresolvedWilsonConditionalMoments
/-! Not merely two moments: every unresolved fundamental Wilson
measurement, at fixed coarse holonomy and insertion, is exactly an
affine function of one Hopf polar coordinate |U₀₀|² of a left-right
translated fine link. Both translating rotations and both radii are
chosen once, independently of that link. No distribution of |U₀₀|²
is assumed in this identity. -/
namespace LQG.Kinematics.PetalOrientation.Tetra
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def polar (x:Spin R):R:=x.val.s*x.val.s+x.val.v.x*x.val.v.x
def axis (l:R):V R:=⟨l,0,0⟩
theorem axis_polar (x:Spin R) (l:R):(x.val.act (axis l)).x=l*(2*polar x-1):=by
  have h:=x.property
  dsimp [Q.act,Q.prod,Q.bar,axis,Q.norm,V.scale,V.cross,V.dot,V.plus,V.neg,polar] at *;grind
theorem aligned_probe (k m x:Spin R) (l r:R) (hk:k.val.v=axis l) (hm:m.val.v=axis r):
    probe k m x=midpoint k m-2*l*r*(2*polar x-1):=by
  change 2*((x.val.move k.val).s*m.val.s-(x.val.move k.val).v.dot m.val.v)=_
  rw [Q.move_scalar _ _ x.property,Q.move_vector,hk,hm]
  dsimp only [V.dot,axis]
  change 2*(k.val.s*m.val.s-
    ((x.val.act (axis l)).x*r+(x.val.act (axis l)).y*0+(x.val.act (axis l)).z*0))=_
  rw [axis_polar];unfold midpoint;grind
theorem translated (g h k m x:Spin R):probe (g*k*g⁻¹) (h*m*h⁻¹) (h*x*g⁻¹)=probe k m x:=by
  let tr:=fun a:Spin R=>a.val.tr
  change tr ((h*x*g⁻¹)*(g*k*g⁻¹)*(h*x*g⁻¹)⁻¹*(h*m*h⁻¹))=tr (x*k*x⁻¹*m)
  have w:(h*x*g⁻¹)*(g*k*g⁻¹)*(h*x*g⁻¹)⁻¹*(h*m*h⁻¹)=h*(x*k*x⁻¹*m)*h⁻¹:=by
    simp only [inv_mul,inv_inv,assoc,inv_left,inv_right]
  rw [w];exact Q.tr_conjugate h.val _ h.property
theorem midpoint_translated (g h k m:Spin R):midpoint (g*k*g⁻¹) (h*m*h⁻¹)=midpoint k m:=by
  change 2*(g.val.move k.val).s*(h.val.move m.val).s=_
  rw [Q.move_scalar _ _ g.property,Q.move_scalar _ _ h.property];rfl
variable [Euclidean R]
theorem axis_alignment (v:V R):∃l:R,∃g:Spin R,l*l=v.dot v ∧ g.val.act v=axis l:=by
  by_cases h:v=V.zero
  · subst v;exact ⟨0,1,by rw [V.dot_zero];grind,Q.identity_act _⟩
  · obtain ⟨t,ht⟩:=Euclidean.normalize v h
    let l:=t*v.dot v
    have lnorm:l*l=v.dot v:=by unfold l;grind
    have eq:v.dot v=(axis l).dot (axis l):=by dsimp [axis,V.dot] at *;grind
    obtain ⟨g,unit,_,map⟩:=align_fixing V.zero v (axis l) eq (by rw [V.dot_comm v,V.dot_comm (axis l),V.dot_zero,V.dot_zero])
    exact ⟨l,⟨g,unit⟩,lnorm,map⟩
theorem affine_polar (k m:Spin R):
    ∃l r:R,∃g h:Spin R,l*l=k.val.v.dot k.val.v ∧ r*r=m.val.v.dot m.val.v ∧
    ∀x:Spin R,probe k m x=midpoint k m-2*l*r*(2*polar (h*x*g⁻¹)-1):=by
  obtain ⟨l,g,hl,ag⟩:=axis_alignment k.val.v
  obtain ⟨r,h,hr,ah⟩:=axis_alignment m.val.v
  refine ⟨l,r,g,h,hl,hr,?_⟩
  intro x;rw [←translated g h k m x]
  have vk:(g*k*g⁻¹:Spin R).val.v=axis l:=(Q.move_vector ..).trans ag
  have vm:(h*m*h⁻¹:Spin R).val.v=axis r:=(Q.move_vector ..).trans ah
  rw [aligned_probe _ _ _ l r vk vm,midpoint_translated]
#print axioms axis_polar
#print axioms affine_polar
end LQG.Kinematics.PetalOrientation.Tetra
