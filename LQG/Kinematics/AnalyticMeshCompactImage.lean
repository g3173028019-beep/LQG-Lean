import LQG.Kinematics.AnalyticMeshExceptionalPositions
/-! Projection of contacts with a *compact* parameter window is closed.
The proof does not assume a global inverse to either spatial path, nor
closedness of its image: finite-cover the second parameter to produce a
single separating neighborhood in the first. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def closedRange (a b t:R):Prop:=a≤t ∧ t≤b
def openRange (a b t:R):Prop:=a<t ∧ t<b
def apart (f g:R→P):Prop:=∀t s,f t≠g s→∃d:R,0<d ∧ ∀u v,near d t u→near d s v→f u≠g v
theorem swap_apart {f g:R→P}(sep:apart f g):apart g f:=by
 intro s t ne;obtain ⟨d,dp,rule⟩:=sep t s (Ne.symm ne)
 exact ⟨d,dp,fun v u hv hu=>Ne.symm (rule u v hu hv)⟩
theorem scalar_lt_window (f g:R→R)(t s:R)(x:continuouslyAt f t)(y:continuouslyAt g s)(h:f t<g s):
 ∃d:R,0<d ∧ ∀u v,near d t u→near d s v→f u<g v:=by
 have i:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 let e:=(g s-f t)*(2:R)⁻¹
 have ep:0<e:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (show (0:R)<2 by grind))
 have e2:e+e=g s-f t:=by dsimp [e];grind
 obtain ⟨a,ap,A⟩:=x e ep;obtain ⟨b,bp,B⟩:=y e ep
 obtain ⟨d,dp,da,db⟩:=smaller a b ap bp;refine ⟨d,dp,?_⟩;intro u v hu hv
 have U:=A u (by dsimp [near] at *;grind)
 have V:=B v (by dsimp [near] at *;grind)
 dsimp [near] at U V;grind
theorem scalar_apart (f g:R→R)(ctsF:∀t,continuouslyAt f t)(ctsG:∀s,continuouslyAt g s):apart f g:=by
 intro t s n;by_cases h:f t<g s
 · obtain ⟨d,dp,k⟩:=scalar_lt_window f g t s (ctsF t) (ctsG s) h
   exact ⟨d,dp,fun u v a b=>by have q:=k u v a b;grind⟩
 · obtain ⟨d,dp,k⟩:=scalar_lt_window g f s t (ctsG s) (ctsF t) (by grind)
   exact ⟨d,dp,fun u v a b=>by have q:=k v u b a;grind⟩
theorem project_apart (f g:R→P)(c:P→R)(t s:R)(n:c (f t)≠c (g s))
 (a:apart (fun z=>c (f z)) (fun z=>c (g z))):
 ∃d:R,0<d ∧ ∀u v,near d t u→near d s v→f u≠g v:=by
 obtain ⟨d,dp,q⟩:=a t s n;exact ⟨d,dp,fun u v hu hv e=>q u v hu hv (congrArg c e)⟩
def pathContinuous (f:R→V R):Prop:=
 (∀t,continuouslyAt (fun u=>(f u).x) t) ∧ (∀t,continuouslyAt (fun u=>(f u).y) t) ∧ (∀t,continuouslyAt (fun u=>(f u).z) t)
theorem vector_apart (f g:R→V R)(a:pathContinuous f)(b:pathContinuous g):apart f g:=by
 intro t s ne;by_cases x:(f t).x=(g s).x
 · by_cases y:(f t).y=(g s).y
   · have z:(f t).z≠(g s).z:=fun z=>ne (V.ext x y z)
     exact project_apart f g V.z t s z (scalar_apart _ _ a.2.2 b.2.2)
   · exact project_apart f g V.y t s y (scalar_apart _ _ a.2.1 b.2.1)
 · exact project_apart f g V.x t s x (scalar_apart _ _ a.1 b.1)
def reaches (f g:R→P)(b c t:R):Prop:=∃s,closedRange b c s ∧ f t=g s
theorem neighborhood_outside {b c s:R}(h:¬closedRange b c s):
 ∃r:R,0<r ∧ ∀v,near r s v→¬closedRange b c v:=by
 by_cases q:s<b
 · exact ⟨b-s,by grind,fun v n k=>by have l:=k.1;have p:=n.2;grind⟩
 · have t:c<s:=by by_cases t:c<s;exact t;exact False.elim (h ⟨by grind,by grind⟩)
   exact ⟨s-c,by grind,fun v n k=>by have l:=k.2;have p:=n.1;grind⟩
theorem misses_open (complete:orderComplete R)(f g:R→P)(sep:apart f g)
 {b c t:R}(b0:0≤b)(c1:c≤1)(no:¬reaches f g b c t):
 ∃d:R,0<d ∧ ∀u,near d t u→¬reaches f g b c u:=by
 classical
 have loc (s:R):∃d:R,0<d ∧ ∀u v,near d t u→near d s v→closedRange b c v→f u≠g v:=by
   by_cases h:closedRange b c s
   · obtain ⟨d,dp,k⟩:=sep t s (fun eq=>no ⟨s,h,eq⟩)
     exact ⟨d,dp,fun u v x y _=>k u v x y⟩
   · obtain ⟨r,rp,k⟩:=neighborhood_outside h
     exact ⟨r,rp,fun _ v _ a b=>False.elim (k v a b)⟩
 let width:=fun s=>Classical.choose (loc s)
 have W (s:R):0<width s ∧ ∀u v,near (width s) t u→near (width s) s v→closedRange b c v→f u≠g v:=
   Classical.choose_spec (loc s)
 obtain ⟨bank,_,covers⟩:=finite_line complete width (fun s _=>(W s).1)
 obtain ⟨d,dp,dw⟩:=below_all bank width (fun s _=>(W s).1)
 refine ⟨d,dp,?_⟩;intro u hu hit;obtain ⟨s,hs,eq⟩:=hit
 obtain ⟨a,mem,n⟩:=covers s (by have l:=hs.1;grind) (by have h:=hs.2;grind)
 have dSmall:=dw a mem
 exact (W a).2 u s (by dsimp [near] at *;grind) n hs eq
#print axioms vector_apart
#print axioms misses_open
end LQG.Kinematics.AnalyticMesh
