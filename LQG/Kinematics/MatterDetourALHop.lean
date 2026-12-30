import LQG.Kinematics.MatterEndpointHaar
import LQG.Kinematics.MatterTreeOpenSector
import LQG.Kinematics.MatterOpenFermionHopping
/-! Actual polynomial detours with common fermion endpoints and otherwise
disjoint interiors. They form a single orbit under globally invertible
volume-preserving analytic shears fixing both endpoints. A true transported
one-link fermion hop erases every one to the *same* two-doublon state;
independent AL holonomies still make distinct initial states orthogonal. -/
namespace LQG.Kinematics.Matter.Detours
open Lean.Grind TwoPetal GraphReduction
variable {K:Type} [Field K]
abbrev Pt (K:Type):=K×K×K
def bump (x:K):K:=x*(1-x)
def edge (t x:K):Pt K:=(x,t*bump x,0)
def shear (t:K) (p:Pt K):Pt K:=(p.1,p.2.1+t*bump p.1,p.2.2)
theorem edges_end (t:K):edge t 0=(0,0,0) ∧ edge t 1=(1,0,0):=by
 constructor <;> apply Prod.ext <;> (try apply Prod.ext) <;> dsimp [edge,bump] <;> grind
theorem move (a t x:K):shear a (edge t x)=edge (a+t) x:=by
 apply Prod.ext <;> (try apply Prod.ext) <;> dsimp [shear,edge] <;> grind
theorem inverse (a:K) (v:Pt K):shear (-a) (shear a v)=v:=by
 apply Prod.ext <;> (try apply Prod.ext) <;> dsimp [shear] <;> grind
theorem different (a t x y:K) (x0:x≠0) (x1:x≠1)
 (eq:edge a x=edge t y):a=t ∧ x=y:=by
 have e:=congrArg Prod.fst eq
 have k:=congrArg (fun p:Pt K=>p.2.1) eq
 change x=y at e;subst y;have w:1-x≠0:=by grind
 have u:=Field.mul_inv_cancel x0
 have v:=Field.mul_inv_cancel w
 dsimp [edge,bump] at k
 have h:=congrArg (fun z:K=>z*x⁻¹*(1-x)⁻¹) k
 exact ⟨by grind,rfl⟩

variable (s:Scalars K)
theorem link_inner_polynomial (X:M K):BoundedPolynomial s (fun a=>hs s X (line s a)):=by
 have h (i j:Bool):BoundedPolynomial s (fun a=>s.bar (entry X i j)*entry (line s a) i j):=
   (BoundedPolynomial.constant (s.bar (entry X i j))).mul (line_poly s i j)
 have e:(fun a=>hs s X (line s a)) =
    (fun a=> (s.bar (entry X false false)*entry (line s a) false false+
               s.bar (entry X true false)*entry (line s a) true false)+
              (s.bar (entry X false true)*entry (line s a) false true+
               s.bar (entry X true true)*entry (line s a) true true)):=by
   funext a;dsimp [hs,dagger,M.prod,M.tr,entry] <;> grind
 rw [e];exact ((h false false).add (h true false)).add ((h false true).add (h true true))
theorem other_arc_mean (H:LinkHaar s) (X:M K):H.integral (fun a=>hs s X (line s a))=0:=by
 let f:=fun a=>hs s X (line s a)
 have p:BoundedPolynomial s f:=link_inner_polynomial s X
 have vanish:(fun a=>f a+f (negative s*a))=fun _=>0:=by
   funext a;dsimp only [f];rw [negative_left];dsimp [hs,M.prod,M.scale,M.tr];grind
 have h:=congrArg H.integral vanish
 rw [H.add p (p.shift _),H.left p,H.const] at h;exact s.twice _ h
theorem independent_gram (H:LinkHaar s):
 H.integral (fun a=>H.integral (fun b=>hs s (line s a) (line s b)))=0:=by
 have e:(fun a=>H.integral (fun b=>hs s (line s a) (line s b)))=fun _=>0:=
  funext fun a=>other_arc_mean s H (line s a)
 rw [e,H.const]
theorem same_gram (H:LinkHaar s):H.integral (fun a=>hs s (line s a) (line s a))=2:=by
 have eq:(fun a=>hs s (line s a) (line s a))=fun _=>2:=by
   funext a;have h:=epsilon_inner s 1 1 a;unfold packet at h
   have hx:M.scale (1:K) (line s a)=line s a:=by apply M.ext <;> dsimp [M.scale] <;> grind
   rw [hx,s.one] at h;grind
 rw [eq,H.const]
open Fock
def separated:Coeff K:=⟨0,1,0⟩
def doubles:Coeff K:=⟨1,0,1⟩
theorem actual_erasure (g:U s):
 wedgeK s g (array (field s (separated:Coeff K) g))=array (⟨2,M.scale 0 M.eye,2⟩:Sector K):=by
 rw [physical_hopping];apply congrArg array;apply Sector.ext
 · dsimp [field,separated,effective];grind
 · apply M.ext <;> dsimp [field,separated,effective,packet,M.scale] <;> grind
 · dsimp [field,separated,effective];grind
#print axioms different
#print axioms independent_gram
#print axioms actual_erasure
end LQG.Kinematics.Matter.Detours
