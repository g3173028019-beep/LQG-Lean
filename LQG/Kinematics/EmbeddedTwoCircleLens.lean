import LQG.Kinematics.EntireTwoCircleGauss
/-! Explicit planar unit circles in three-space, with centres (±c,0,0).
Their intersections are EXACTLY (0,±r,0) when c²+r²=1 and cr≠0.
This gives a geometric instance of whole_quotient, without an assumed
incidence table or numerical angle comparison. It works for every ordinary
ordered real field (and rational points when c and r are rational).
The integer winding is the one associated to a fixed seam of each circle. -/
namespace LQG.Kinematics.ClosedCarrier.Gluing.Lens.Plane
universe u v
variable {R:Type v} [Lean.Grind.CommRing R]
abbrev Phase (R:Type v) [Lean.Grind.CommRing R]:={p:R×R // p.1*p.1+p.2*p.2=1}
def point (c:R) (side:Bool) (p:Phase R):R×R×R:=
  ((if side then p.val.1+c else p.val.1-c),p.val.2,0)
def loops (c:R):Atlas Bool (R×R×R):=⟨fun _=>Phase R,point c⟩
def crossing (c r:R) (circle:c*c+r*r=1) (side lower:Bool):Phase R:=
  ⟨(if side then -c else c,if lower then -r else r),by
    cases side <;> cases lower <;> dsimp <;> grind⟩
theorem position (c r:R) (circle:c*c+r*r=1) (side lower:Bool):
    point c side (crossing c r circle side lower)=(0,if lower then -r else r,0):=by
  cases side <;> cases lower <;> dsimp [point,crossing] <;> grind
theorem inject (c:R) (s:Bool) (p q:Phase R) (h:point c s p=point c s q):p=q:=by
  have xx:=congrArg Prod.fst h
  have yy:=congrArg (fun p:R×R×R=>p.2.1) h
  apply Subtype.ext;apply Prod.ext
  · cases s <;> dsimp [point] at xx ⊢ <;> grind
  · exact yy
def exact_geometry (domain:∀a b:R,a*b=0→a=0 ∨ b=0)
    (cancel2:∀a b:R,2*a=2*b→a=b) (c r:R) (hc:c≠0) (hr:r≠0) (n:c*c+r*r=1):
    MeetsTwice (loops c):=by
  refine ⟨fun i=>crossing c r n i false,fun i=>crossing c r n i true,inject c,?_,?_,?_,?_⟩
  · exact (position c r n false false).trans (position c r n true false).symm
  · exact (position c r n false true).trans (position c r n true true).symm
  · intro same
    have eq:=congrArg (fun p:R×R×R=>p.2.1) same
    change r= -r at eq
    exact hr (cancel2 _ _ (by grind))
  · intro a b h
    have xx:=congrArg Prod.fst h;have yy:=congrArg (fun p:R×R×R=>p.2.1) h
    change a.val.1-c=b.val.1+c at xx;change a.val.2=b.val.2 at yy
    have na:=a.property;have nb:=b.property
    have four:2*(2*(c*(a.val.1-c)))=2*(2*0):=by grind
    have axis:c*(a.val.1-c)=0:=cancel2 _ _ (cancel2 _ _ four)
    have ax:a.val.1=c:=by rcases domain _ _ axis with z|z;exact False.elim (hc z);grind
    have bx:b.val.1= -c:=by grind
    have sym:(a.val.2-r)*(a.val.2+r)=0:=by grind
    rcases domain _ _ sym with plus|minus
    · left;constructor
      · apply Subtype.ext;apply Prod.ext;exact ax;change a.val.2=r;grind
      · apply Subtype.ext;apply Prod.ext;exact bx;change b.val.2=r;grind
    · right;constructor
      · apply Subtype.ext;apply Prod.ext;exact ax;change a.val.2= -r;grind
      · apply Subtype.ext;apply Prod.ext;exact bx;change b.val.2= -r;grind
/-- A concrete rational instance; the same conics over ℝ give the two full spatial circles. -/
def rationalPair:MeetsTwice (loops (3/5:Rat)):=by
  have a:(3/5:Rat)*5=3:=Rat.div_mul_cancel (by decide)
  have b:(4/5:Rat)*5=4:=Rat.div_mul_cancel (by decide)
  exact exact_geometry (fun _ _ e=>Rat.mul_eq_zero.mp e) (fun _ _ h=>by grind)
    (3/5) (4/5) (by grind) (by grind) (by grind)
#print axioms exact_geometry
#print axioms rationalPair
end LQG.Kinematics.ClosedCarrier.Gluing.Lens.Plane
