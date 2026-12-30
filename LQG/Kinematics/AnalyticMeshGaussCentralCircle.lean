import LQG.Kinematics.AnalyticMeshGaussWilsonStrata
/-! Isomorphism of the commuting noncentral stabilizer with the actual
unit complex circle, including multiplication and inverse, and exact
two-element center over a real field. An axis is a conjugacy-frame
choice; reversing it conjugates the circle parameter. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u}[Lean.Grind.CommRing R]
def Circle (R:Type u)[Lean.Grind.CommRing R]:= {p:R×R // p.1*p.1+p.2*p.2=1}
namespace Circle
def mul (u v:Circle R):Circle R:=
 ⟨(u.val.1*v.val.1-u.val.2*v.val.2,u.val.1*v.val.2+u.val.2*v.val.1),by dsimp;have a:=u.property;have b:=v.property;grind⟩
def inv (u:Circle R):Circle R:=⟨(u.val.1,-u.val.2),by dsimp;have a:=u.property;grind⟩
def spin (a:V R)(ha:unitAxis a)(u:Circle R):Spin R:=
 ⟨⟨u.val.1,V.scale u.val.2 a⟩,by
    dsimp only [Q.norm];rw [V.dot_scale,V.dot_scaleR,show a.dot a=1 from ha]
    have eq:=u.property;grind⟩
theorem lies (a:V R)(ha:unitAxis a)(u:Circle R):side a (spin a ha u):=⟨u.val.2,rfl⟩
theorem recover_param (a:V R)(ha:unitAxis a)(u:Circle R):
 ((spin a ha u).val.s,(spin a ha u).val.v.dot a)=u.val:=by
 change (u.val.1,(V.scale u.val.2 a).dot a)=_;rw [V.dot_scale,show a.dot a=1 from ha];apply Prod.ext <;> dsimp <;> grind
theorem injective (a:V R)(ha:unitAxis a)(u v:Circle R)(eq:spin a ha u=spin a ha v):u=v:=by
 apply Subtype.ext;rw [←recover_param a ha u,←recover_param a ha v,eq]
theorem onto_axis (a:V R)(ha:unitAxis a)(g:Spin R)(h:side a g):∃u:Circle R,spin a ha u=g:=by
 obtain ⟨t,along⟩:=h
 have eq:=g.property;change g.val.s*g.val.s+g.val.v.dot g.val.v=1 at eq
 rw [along,V.dot_scale,V.dot_scaleR,show a.dot a=1 from ha] at eq
 have norm:g.val.s*g.val.s+t*t=1:=by grind
 exact ⟨⟨(g.val.s,t),norm⟩,Subtype.ext (Q.ext rfl (congrArg V.x along.symm) (congrArg V.y along.symm) (congrArg V.z along.symm))⟩
theorem spin_mul (a:V R)(ha:unitAxis a)(u v:Circle R):spin a ha (mul u v)=spin a ha u*spin a ha v:=by
 apply Subtype.ext;change (⟨_,_⟩:Q R)=(⟨_,_⟩:Q R).prod ⟨_,_⟩
 apply Q.ext
 · dsimp only [spin,mul,Q.prod];rw [V.dot_scale,V.dot_scaleR,show a.dot a=1 from ha];grind
 all_goals dsimp [spin,mul,Q.prod,V.scale,V.plus,V.cross] <;> grind
theorem spin_inv (a:V R)(ha:unitAxis a)(u:Circle R):spin a ha (inv u)=(spin a ha u)⁻¹:=by
 apply Subtype.ext;change (⟨_,_⟩:Q R)=(⟨_,_⟩:Q R).bar
 apply Q.ext <;> dsimp [spin,inv,Q.bar,V.neg,V.scale] <;> grind
end Circle
def minusOne:Spin R:=⟨⟨-1,V.zero⟩,by dsimp [Q.norm,V.zero,V.dot];grind⟩
theorem signed_center {F:Type u}[Lean.Grind.Field F](g:Spin F):
 g.val.v=V.zero ↔ g=1 ∨ g=minusOne:=by
 constructor
 · intro h;have n:=g.property;change g.val.s*g.val.s+g.val.v.dot g.val.v=1 at n;rw [h,V.dot_zero] at n
   by_cases s:g.val.s=1
   · exact .inl (Subtype.ext (Q.ext s (congrArg V.x h) (congrArg V.y h) (congrArg V.z h)))
   · have nz:g.val.s-1≠0:=by grind
     have force:(g.val.s-1)*(g.val.s+1)=0:=by grind
     have recip:=Lean.Grind.Field.mul_inv_cancel nz
     have neg:g.val.s= -1:=by grind
     exact .inr (Subtype.ext (Q.ext neg (congrArg V.x h) (congrArg V.y h) (congrArg V.z h)))
 · rintro (rfl|rfl) <;> rfl
#print axioms Circle.spin_mul
#print axioms Circle.onto_axis
#print axioms signed_center
end LQG.Kinematics.PetalOrientation.Spin.Central
