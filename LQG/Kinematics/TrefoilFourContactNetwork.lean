import LQG.Kinematics.ProperTorusNetwork
/-! Actual (3,2) and (1,2) spatial windings on the same torus meet in
four points. This gives two independent monodromies and three independent
shared-vertex lenses already over any ordered real coefficient field;
no phase-counting theorem for arbitrary complex roots is used. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
open Lean.Grind ClosedCarrier ClosedCarrier.Laws ClosedCarrier.Gluing CommonCycles
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def A:Slope:=⟨3,2,1,-1,by decide⟩
def B:Slope:=⟨1,2,1,0,by decide⟩
theorem windings:det A B=4:=rfl
inductive Mark | E | N | W | S deriving DecidableEq
def axes (m:Mark):Z R:=match m with | .E=>⟨1,0⟩|.N=>⟨0,1⟩|.W=>⟨-1,0⟩|.S=>⟨0,-1⟩
def phase (m:Mark):Phase R:=⟨axes m,by cases m <;> dsimp [axes,Z.norm] <;> grind⟩
private theorem double {x:R} (e:x*x=1):x=1 ∨ x= -1:=by
  by_cases y:x=1;exact .inl y
  have k:=Field.mul_inv_cancel (a:=x-1) (by grind);right;grind
private theorem square_real (x:Phase R) (one:x*x=1):x.val.im=0:=by
  have q:=congrArg (fun a:Phase R=>a.val.re) one;change x.val.re*x.val.re-x.val.im*x.val.im=1 at q
  have N:=x.property;dsimp [Z.norm] at N
  by_cases b:x.val.im=0;exact b
  have i:=Field.mul_inv_cancel b;grind
private theorem fourth (x:Phase R):deckPower x 4=(x*x)*(x*x):=by
  change x*(x*(x*(x*1)))=(x*x)*(x*x);rw [unitR,assoc]
theorem all_axes (x:Phase R):deckPower x 4=1 ↔ ∃m:Mark,x=phase m:=by
  constructor
  · rw [fourth];intro h
    have z:=square_real (x*x) h;change x.val.re*x.val.im+x.val.im*x.val.re=0 at z
    have N:=x.property;dsimp [Z.norm] at N
    by_cases f:x.val.re=0
    · rcases double (x:=x.val.im) (by grind) with n|s
      · exact ⟨.N,Subtype.ext (Z.ext f n)⟩
      · exact ⟨.S,Subtype.ext (Z.ext f s)⟩
    · have r:=Field.mul_inv_cancel f;have g:x.val.im=0:=by grind
      rcases double (x:=x.val.re) (by grind) with e|w
      · exact ⟨.E,Subtype.ext (Z.ext e g)⟩
      · exact ⟨.W,Subtype.ext (Z.ext w g)⟩
  · rintro ⟨m,rfl⟩;rw [fourth];apply Subtype.ext
    change ((axes m).mul (axes m)).mul ((axes m).mul (axes m))=Z.one
    cases m <;> apply Z.ext <;> dsimp [axes,Z.mul,Z.one] <;> grind
def vertex (m:Mark):Roots (R:=R) A B:=⟨phase m,(all_axes _).mpr ⟨m,rfl⟩⟩
theorem distinct {a b:Mark} (e:vertex (R:=R) a=vertex b):a=b:=by
  have x:=congrArg (fun p:Roots (R:=R) A B=>p.val.val.re) e
  have y:=congrArg (fun p:Roots (R:=R) A B=>p.val.val.im) e
  change (axes a).re=(axes b).re at x;change (axes a).im=(axes b).im at y
  cases a <;> cases b <;> dsimp [axes] at x y <;> grind
theorem exhaustive (v:Roots (R:=R) A B):∃m:Mark,vertex m=v:=by
  obtain ⟨m,eq⟩:=(all_axes v.val).mp v.property
  exact ⟨m,Subtype.ext eq.symm⟩
def location (l r:R) (m:Mark):Space R:=match m with
  | .E=>(l,0,r)| .N=>(0,-l,-r)| .W=>(-l,0,r)| .S=>(0,l,-r)
private def z3 (m:Mark):Z R:=match m with | .E=>⟨1,0⟩|.N=>⟨0,-1⟩|.W=>⟨-1,0⟩|.S=>⟨0,1⟩
private def z2 (m:Mark):R:=match m with | .E|.W=>1 | .N|.S=>-1
private theorem cub (m:Mark):(deckPower (phase (R:=R) m) 3).val=z3 m:=by
  change (axes m).mul ((axes m).mul ((axes m).mul Z.one))=z3 m
  cases m <;> apply Z.ext <;> dsimp [axes,Z.mul,Z.one,z3] <;> grind
private theorem sq (m:Mark):(deckPower (phase (R:=R) m) 2).val=⟨z2 m,0⟩:=by
  change (axes m).mul ((axes m).mul Z.one)=⟨z2 m,0⟩
  cases m <;> apply Z.ext <;> dsimp [axes,Z.mul,Z.one,z2] <;> grind
theorem four_sites {l r:R} (h:Radii l r) (m:Mark):(touch h A B (vertex m)).val=location l r m:=by
  change project (Z.scale l (deckPower (phase m) 3).val, Z.scale r (deckPower (phase m) 2).val)=_
  rw [cub,sq]
  have u:((1:R)⁻¹)=1:=by have j:=Field.mul_inv_cancel (a:=(1:R)) (by grind);grind
  dsimp only [project,Z.scale]
  rw [show r*0=0 by grind,show (1:R)-0=1 by grind,u]
  cases m <;> apply Prod.ext <;> (first | apply Prod.ext | skip) <;> dsimp [z3,z2,location] <;> grind
theorem true_vertices {l r:R} (h:Radii l r) (p:Space R):
    equation A l r p=0 ∧ equation B l r p=0 ↔ ∃m:Mark,p=location l r m:=by
  constructor
  · rintro ⟨x,y⟩
    let v:Hit (curves l r A B):=⟨p,x,y⟩
    obtain ⟨t,e⟩:=all_touches h A B v;obtain ⟨m,f⟩:=exhaustive t
    refine ⟨m,?_⟩
    exact (congrArg Subtype.val e).symm.trans ((congrArg (fun w=>(touch h A B w).val) f).symm.trans (four_sites h m))
  · rintro ⟨m,rfl⟩;rw [←four_sites h m];exact (touch h A B (vertex m)).property
#print axioms all_axes
#print axioms true_vertices
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
