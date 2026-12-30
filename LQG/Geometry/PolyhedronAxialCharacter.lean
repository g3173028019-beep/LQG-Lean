import LQG.Geometry.TetraChiralSelection
/-! Exact finite-spin handedness selection for arbitrary labelled
axially cyclic polyhedra, including unequal spins, any number of rings,
and unequal north/south axial weights. A sufficient zero condition,
not its converse absent the regular four-equal-face evaluation. -/
namespace LQG.Geometry.PolyhedronAxialCharacter
open Std Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.ComplexFrameProjection
open LQG.Geometry.PacketRelabeling (perm_sites)
open LQG.Geometry.VolumeEigenChannel (cancelF)
variable {R:Type} [Field R]
-- Affine coordinate a is arbitrary, including zero for the north pole.
inductive Chart (R:Type) | finite (a:R) | south deriving DecidableEq
open Chart

def ray : Chart R→Spinor R | finite x=>fun b=>if b then x else 1 | south=>fun b=>if b then 1 else 0
def turn (w:R):Chart R→Chart R | finite x=>finite (w*x) | south=>south
def southWeight (w:R):Chart R→R | finite _=>1 | south=>w
def southCount : List (Chart R)→Nat | []=>0 | finite _::t=>southCount t | south::t=>southCount t+1
def zturn (w:R):Frame R:=⟨1,0,0,w⟩
theorem detturn (w:R):det (zturn w)=w:=by unfold det zturn;simp;grind
theorem cov (w:R) (x:Chart R):act (zturn w) (ray x)=smul (southWeight w x) (ray (turn w x)):=by
 funext s;cases x <;> cases s <;> simp [act,zturn,ray,smul,southWeight,turn] <;> grind

def cross (n:Nat) (s:List (Chart R)):R:=polarized ray ray n s
theorem scalepoles (w:R) (s:List (Chart R)):
 scaled (fun p=>southWeight w p*southWeight w p) s=(w*w)^(southCount s) := by
 induction s with
 | nil=>simp [scaled,southCount,Semiring.pow_zero]
 | cons x s ih=>cases x <;> simp only [scaled,List.map_cons,List.prod_cons] at ih ⊢ <;>
    simp only [southWeight,southCount,Semiring.pow_succ] at * <;> grind
theorem normturn (n:Nat) (w:R) (s:List (Chart R)) :
 (w*w)^n*cross n s=(w*w)^(southCount s)*cross n (s.map (turn w)) := by
 have h:=frame_law (zturn w) (zturn w) (fun _:Chart R=>(1:R)) (fun _:Chart R=>(1:R)) ray ray n s
 have e:smul (1:R)=(fun z=>z):=by funext x s;simp [smul];grind
 have d:=LQG.Geometry.TetraChiralSelection.ones (R:=R) s
 simp only [e,detturn,Semiring.mul_one,d] at h
 have g:=haf_scaled (fun p q=>bracket (ray (turn w p)) (ray (turn w q))*bracket (ray (turn w p)) (ray (turn w q)))
   (fun p=>southWeight w p*southWeight w p) (1:R) n s
 have eq:(fun p q=>bracket (act (zturn w) (ray p)) (act (zturn w) (ray q))*bracket (act (zturn w) (ray p)) (act (zturn w) (ray q)))=
    (fun p q=> ((1:R)*(southWeight w p*southWeight w p)*(southWeight w q*southWeight w q))*
    (bracket (ray (turn w p)) (ray (turn w q))*bracket (ray (turn w p)) (ray (turn w q)))) := by
   funext p q;rw [cov,cov,local_scale];grind
 unfold cross;rw [←h,expand,eq,g,Semiring.one_pow,Semiring.one_mul,scalepoles,expand,haf_map]

/-- Normalized and unnormalized crossed amplitudes have the same zeros
whenever the ray itself survives the Gauss projection. -/
theorem mirror_zero (n:Nat) (w:R) (s:List (Chart R)) (perm:(s.map (turn w)).Perm s)
 (neq:(w*w)^n≠(w*w)^(southCount s)):cross n s=0 := by
 have p:=perm_sites n [] (perm.map (fun x=>tensor (ray x) (ray x)))
 change cross n (s.map (turn w))=cross n s at p
 have e:=normturn n w s;rw [p] at e
 have d:(w*w)^n-(w*w)^(southCount s)≠0:=by intro h;apply neq;grind
 apply cancelF _ _ _ d;grind
#print axioms normturn
#print axioms mirror_zero
end LQG.Geometry.PolyhedronAxialCharacter
