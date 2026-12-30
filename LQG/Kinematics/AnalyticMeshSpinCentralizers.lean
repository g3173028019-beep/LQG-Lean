import LQG.Kinematics.AnalyticMeshGaussIsotropy
/-! Detect the actual little group of a bank of compact spin holonomies.
The nonabelian, noncentral-abelian and entirely central cases are
different; neither single nor pair Wilson values are formal coordinates
assumed to be realizable. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
universe u v
variable {R:Type u}[Lean.Grind.CommRing R]{I:Type v}
def holds (B:I→Spin R)(g:Spin R):Prop:=∀i,g*(B i)=B i*g
private theorem zcross (a:V R):V.zero.cross a=V.zero:=by apply V.ext <;> dsimp [V.cross,V.zero] <;> grind
private theorem cross_symm (a b:V R):a.cross b=V.zero ↔ b.cross a=V.zero:=by
 have reverse (x y:V R)(h:x.cross y=V.zero):y.cross x=V.zero:=by
   have i:=congrArg V.x h;have j:=congrArg V.y h;have k:=congrArg V.z h
   apply V.ext <;> dsimp [V.cross,V.zero] at * <;> grind
 exact ⟨reverse a b,reverse b a⟩
theorem commutes (d:∀a b:R,2*a=2*b→a=b)(p q:Spin R):
 p*q=q*p ↔ p.val.v.cross q.val.v=V.zero:=by
 constructor
 · intro h
   have x:=congrArg (fun z:Spin R=>z.val.v.x) h;have y:=congrArg (fun z:Spin R=>z.val.v.y) h
   have z:=congrArg (fun z:Spin R=>z.val.v.z) h
   change (p.val.prod q.val).v.x=(q.val.prod p.val).v.x at x
   change (p.val.prod q.val).v.y=(q.val.prod p.val).v.y at y
   change (p.val.prod q.val).v.z=(q.val.prod p.val).v.z at z
   apply V.ext <;> apply d <;> dsimp [Q.prod,V.zero,V.plus,V.scale,V.cross] at * <;> grind
 · intro h
   have x:=congrArg V.x h;have y:=congrArg V.y h;have z:=congrArg V.z h
   apply Subtype.ext;change p.val.prod q.val=q.val.prod p.val;apply Q.ext <;> dsimp [Q.prod,V.dot,V.zero,V.plus,V.scale,V.cross] at * <;> grind

def unitAxis (a:V R):Prop:=a.dot a=1
private theorem proj_id (a b:V R)(ha:unitAxis a)(cross:a.cross b=V.zero):b=V.scale (a.dot b) a:=by
 have x:=congrArg V.x cross;have y:=congrArg V.y cross;have z:=congrArg V.z cross
 have vector:V.scale (a.dot b) a=(V.scale (a.dot a) b).plus (a.cross (a.cross b)):=by
   apply V.ext <;> dsimp [V.scale,V.dot,V.plus,V.cross] <;> grind
 rw [show a.dot a=1 from ha,cross] at vector
 rw [vector];apply V.ext <;> dsimp [V.scale,V.plus,V.cross,V.zero] <;> grind
private theorem crossScaled (s t:R)(a:V R):(V.scale s a).cross (V.scale t a)=V.zero:=by
 apply V.ext <;> dsimp [V.scale,V.cross,V.zero] <;> grind
private theorem cross_scaleL (t:R)(a b:V R)(h:a.cross b=V.zero):(V.scale t a).cross b=V.zero:=by
 have u:=congrArg V.x h;have v:=congrArg V.y h;have w:=congrArg V.z h
 apply V.ext <;> dsimp [V.scale,V.cross,V.zero] at * <;> grind
def side (a:V R)(q:Spin R):Prop:=∃t:R,q.val.v=V.scale t a
theorem center_bank (d:∀a b:R,2*a=2*b→a=b)(B:I→Spin R)(all:∀i,(B i).val.v=V.zero):
 ∀g:Spin R,holds B g:=by
 intro g i;apply (commutes d g (B i)).2;apply (cross_symm _ _).2;rw [all];apply zcross
variable [Euclidean R]
theorem axis_bank (d:∀a b:R,2*a=2*b→a=b)(B:I→Spin R)(ab:∀i j,B i*B j=B j*B i)(i:I)(nz:(B i).val.v≠V.zero):
 ∃a:V R,unitAxis a ∧ (∀j,side a (B j)) ∧ (∀g:Spin R,holds B g ↔ side a g):=by
 obtain ⟨r,norm⟩:=Euclidean.normalize _ nz
 let a:=V.scale r (B i).val.v
 have unit:unitAxis a:=by change (V.scale _ _).dot (V.scale _ _)=1;rw [V.dot_scale,V.dot_scaleR];grind
 have all (j:I):side a (B j):=⟨_,proj_id a _ unit (cross_scaleL r _ _ ((commutes d _ _).1 (ab i j)))⟩
 refine ⟨a,unit,all,?_⟩;intro g;constructor
 · intro h;exact ⟨_,proj_id a _ unit (cross_scaleL r _ _ ((cross_symm _ _).1 ((commutes d _ _).1 (h i))))⟩
 · rintro ⟨t,gt⟩ j;obtain ⟨s,ws⟩:=all j;apply (commutes d g _).2;rw [gt,ws];apply crossScaled
theorem irreducible_bank (d:∀a b:R,2*a=2*b→a=b)(B:I→Spin R)(i j:I)(nc:B i*B j≠B j*B i)(g:Spin R):
 holds B g ↔ g.val.v=V.zero:=by
 constructor
 · intro h;by_cases gz:g.val.v=V.zero
   · exact gz
   · exfalso;apply nc
     obtain ⟨r,norm⟩:=Euclidean.normalize _ gz
     let a:=V.scale r g.val.v
     have unit:unitAxis a:=by change (V.scale _ _).dot (V.scale _ _)=1;rw [V.dot_scale,V.dot_scaleR];grind
     have along (l:I):(B l).val.v=V.scale (a.dot (B l).val.v) a:=proj_id a _ unit (cross_scaleL r _ _ ((commutes d _ _).1 (h l)))
     apply (commutes d _ _).2;conv=>lhs;rw [along i,along j]
     exact crossScaled .. 
 · intro h i;apply (commutes d _ _).2;rw [h];apply zcross
#print axioms commutes
#print axioms axis_bank
#print axioms irreducible_bank
end LQG.Kinematics.PetalOrientation.Spin.Central
