import LQG.Kinematics.UnresolvedWilsonPolarNormalForm
/-! The affine polar description gives the exact range of a coarse
Wilson value after a hidden insertion, not just a variance bound. On
ordinary real coefficients, the admissible Hopf parameters are exactly
[0,1] (take square roots of t and 1−t). The endpoint splitting can
already be seen with the genuine rational unit quaternions i and j. -/
namespace LQG.Kinematics.PetalOrientation.Tetra
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def Allowed (t:R):Prop:=∃a b c d:R,t=a*a+b*b ∧ 1-t=c*c+d*d
theorem polar_range (t:R):(∃q:Spin R,polar q=t) ↔ Allowed t:=by
  constructor
  · rintro ⟨q,rfl⟩
    have u:=q.property
    refine ⟨q.val.s,q.val.v.x,q.val.v.y,q.val.v.z,rfl,?_⟩
    dsimp only [Q.norm,V.dot] at u;unfold polar;grind
  · rintro ⟨a,b,c,d,h,n⟩
    exact ⟨⟨⟨a,⟨b,c,d⟩⟩,by dsimp [Q.norm,V.dot];grind⟩,h.symm⟩
theorem allowed_zero:Allowed (0:R):=⟨0,0,1,0,by grind,by grind⟩
theorem allowed_one:Allowed (1:R):=⟨1,0,0,0,by grind,by grind⟩
theorem attain [Euclidean R] (k m:Spin R):
    ∃l r:R,l*l=k.val.v.dot k.val.v ∧ r*r=m.val.v.dot m.val.v ∧
      ∀z:R,(∃x:Spin R,probe k m x=z) ↔ ∃t:R,Allowed t ∧ z=midpoint k m-2*l*r*(2*t-1):=by
  obtain ⟨l,r,g,h,hl,hr,a⟩:=affine_polar k m
  refine ⟨l,r,hl,hr,?_⟩;intro z
  constructor
  · rintro ⟨x,rfl⟩;exact ⟨_,(polar_range _).mp ⟨h*x*g⁻¹,rfl⟩,a x⟩
  · rintro ⟨t,atT,rfl⟩
    obtain ⟨w,hw⟩:=(polar_range t).mpr atT
    refine ⟨h⁻¹*w*g,?_⟩
    rw [a,show h*(h⁻¹*w*g)*g⁻¹=w from by simp only [assoc,inv_right,inverseR,unitR],hw]

def strongI:Spin R:=⟨signQ .i,sign_unit _⟩
def strongJ:Spin R:=⟨signQ .j,sign_unit _⟩
theorem actual_flat_factorizations (m x:Spin R): x*(x⁻¹*m)=m:=inv_right ..
theorem exact_low:probe (strongI:Spin R) strongI 1= -2:=by
  change ((Q.eye.move (signQ .i:Q R)).prod (signQ .i)).tr= -2
  dsimp [signQ,Q.move,Q.prod,Q.bar,Q.tr,V.ex,V.dot,V.cross,V.plus,V.scale,V.neg,Q.eye,V.zero]
  grind
theorem exact_high:probe (strongI:Spin R) strongI strongJ=2:=by
  dsimp [probe,strongI,strongJ,signQ,Q.move,Q.prod,Q.bar,Q.tr,V.ex,V.ey,V.dot,V.cross,V.plus,V.scale,V.neg]
  grind
/-- Even taking a *gauge-invariant trace* does not restore the lost
fine information when the inserted profile is fixed in its local frame. -/
theorem no_trace_map (hne:(-2:R)≠2):
    ¬∃f:Spin R→R,∀x y:Spin R,f (x*y)=((x*strongI*y).val).tr:=by
  rintro ⟨f,e⟩
  have u (x:Spin R):f strongI=probe strongI strongI x:=by
    have v:=e x (x⁻¹*strongI)
    rw [actual_flat_factorizations] at v
    change f strongI=(x*strongI*x⁻¹*strongI:Spin R).val.tr
    simpa only [assoc] using v
  exact hne (exact_low.symm.trans (((u 1).symm.trans (u strongJ)).trans exact_high))
#print axioms attain
#print axioms exact_low
#print axioms no_trace_map
end LQG.Kinematics.PetalOrientation.Tetra
