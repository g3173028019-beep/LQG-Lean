import LQG.Kinematics.FourArmOrientedWilson
/-! Four actual rational analytic arcs, not a formal permutation of edges.
They join (0,4,0) to (0,-4,0) on the two radius-five circles centered at
(±3,0,0). The ambient linear reflection (x,y,z)↦(x,-y,z) reverses each
parametrized arc exactly. Its non-Gauss action in FourArmOrientedWilson
therefore has an actual spatial symmetry as a source. No differential
equations or analytic continuations are used for these rational identities. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Geometry
universe u
variable {R:Type u} [Lean.Grind.Field R]
abbrev Point (R:Type u):=R×R×R
abbrev Arm:=Bool×Bool
def den (branch:Bool) (s:R):R:=if branch then 4+s*s else 1+4*s*s
def dx (branch:Bool) (s:R):R:=(if branch then 5*(4-s*s) else 5*(4*s*s-1))*(den branch s)⁻¹
def dy (branch:Bool) (s:R):R:=20*s*(den branch s)⁻¹
def mirror (side:Bool) (x:R):R:=if side then -x else x
def center (side:Bool):R:=mirror side (-3)
def arm (a:Arm) (s:R):Point R:=(mirror a.1 (dx a.2 s-3),dy a.2 s,0)
def flip (p:Point R):Point R:=(p.1,-p.2.1,p.2.2)
def DenOK (R:Type u) [Lean.Grind.Field R]:Prop:=∀b (s:R),den b s≠0
theorem on_conic (nz:DenOK R) (a:Arm) (s:R):
    ((arm a s).1-center a.1)*((arm a s).1-center a.1)+(arm a s).2.1*(arm a s).2.1=25:=by
  obtain ⟨b,c⟩:=a
  have ok:=Lean.Grind.Field.mul_inv_cancel (nz c s)
  cases b <;> cases c <;> dsimp [arm,center,mirror,dx,dy,den] at * <;> grind
theorem denominator_even (b:Bool) (s:R):den b (-s)=den b s:=by
  cases b <;> dsimp [den] <;> grind
theorem genuine_reflection (a:Arm) (s:R):flip (arm a s)=arm a (-s):=by
  have x:dx a.2 (-s)=dx a.2 s:=by
    unfold dx;rw [denominator_even,show (-s)*(-s)=s*s by grind]
    split <;> grind
  have y:dy a.2 (-s)= -dy a.2 s:=by unfold dy;rw [denominator_even];grind
  dsimp only [flip,arm];rw [x,y]
theorem reflected_twice (p:Point R):flip (flip p)=p:=by
  obtain ⟨x,y,z⟩:=p;change (x,- -y,z)=(x,y,z)
  rw [show - -y=y by grind]
theorem common_head (nz:DenOK R) (a:Arm):arm a (1:R)=(0,4,0):=by
  obtain ⟨b,c⟩:=a
  have ok:=Lean.Grind.Field.mul_inv_cancel (nz c 1)
  have x:dx c (1:R)=3:=by cases c <;> dsimp [dx,den] at ok ⊢ <;> grind
  have y:dy c (1:R)=4:=by cases c <;> dsimp [dy,den] at ok ⊢ <;> grind
  dsimp only [arm];rw [x,y]
  have m:mirror b (3-(3:R))=0:=by cases b <;> dsimp [mirror] <;> grind
  rw [m]
theorem common_tail (nz:DenOK R) (a:Arm):arm a (-(1:R))=(0,-4,0):=by
  rw [←genuine_reflection,common_head nz];rfl
theorem open_not_axis (nz:DenOK R) (eight:(8:R)≠0) (a:Arm) (s:R) (h:s*s≠1):(arm a s).1≠0:=by
  obtain ⟨b,c⟩:=a
  have ok:=Lean.Grind.Field.mul_inv_cancel (nz c s)
  intro axis;apply h
  have h8:=Lean.Grind.Field.mul_inv_cancel eight
  cases b <;> cases c <;> dsimp [arm,mirror,dx,den] at axis ok <;> grind
/-- Different carrier circles meet only on the x=0 line, so their open
arms cannot have a common point. No orientation or sampling assumption. -/
theorem distinct_carriers (nz:DenOK R) (twelve:(12:R)≠0) (eight:(8:R)≠0)
    (b c:Bool) (s t:R) (hs:s*s≠1):arm (false,b) s≠arm (true,c) t:=by
  intro meet
  have left:=on_conic nz (false,b) s
  have right:=on_conic nz (true,c) t
  rw [←meet] at right
  change ((arm (false,b) s).1- -3)*((arm (false,b) s).1- -3)+_=25 at left
  change ((arm (false,b) s).1- -(-3))*((arm (false,b) s).1- -(-3))+_=25 at right
  apply open_not_axis nz eight (false,b) s hs
  have cancel:=Lean.Grind.Field.mul_inv_cancel twelve
  grind
#print axioms on_conic
#print axioms genuine_reflection
#print axioms distinct_carriers
end LQG.Kinematics.PetalOrientation.ArmReflection.Geometry
