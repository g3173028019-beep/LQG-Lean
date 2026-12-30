import LQG.Kinematics.AnalyticMeshCompactImage
/-! Connectedness of every open atom and a separate closure-of-endpoints
step. Closed images alone do not imply that meeting subpaths coincide:
analytic continuation supplies relative openness at their contact. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def stableOn (P:R→Prop)(U:R→Prop):Prop:=∀x,U x→∃d:R,0<d ∧ ∀y,U y→near d x y→(P x↔P y)
theorem propagate (complete:orderComplete R)(P:R→Prop){a b:R}(ab:a≤b)
 (localP:stableOn P (closedRange a b))(Pa:P a):P b:=by
 classical
 let S:=fun x=>closedRange a b x ∧ P x
 have start:S a:=⟨⟨by grind,ab⟩,Pa⟩
 obtain ⟨c,upper,lub⟩:=complete S ⟨a,start⟩ ⟨b,fun _ h=>h.1.2⟩
 have inC:closedRange a b c:=⟨upper _ start,lub _ (fun _ h=>h.1.2)⟩
 obtain ⟨d,dp,rule⟩:=localP c inC
 have pc:P c:=by
   by_cases p:P c
   · exact p
   · have earlier:∀x,S x→x≤c-d:=by
       intro x h;by_cases before:x≤c-d
       · exact before
       · have u:=upper x h
         exact False.elim (p ((rule x h.1 (by dsimp [near];grind)).2 h.2))
     have contradiction:=lub _ earlier;grind
 have eq:c=b:=by
   by_cases e:c=b
   · exact e
   · obtain ⟨v,vp,vd,room⟩:=smaller d (b-c) dp (by have h:=inC.2;grind)
     have nxt:closedRange a b (c+v):=by have h:=inC.1;constructor <;> grind
     have hit:S (c+v):=⟨nxt,(rule _ nxt (by dsimp [near];grind)).1 pc⟩
     have contra:=upper _ hit;grind
 exact eq ▸ pc
theorem open_constant (complete:orderComplete R)(P:R→Prop){l h x:R}
 (localP:stableOn P (openRange l h))(inside:openRange l h x)(hit:P x):
 ∀y,openRange l h y→P y:=by
 intro y hy
 have restr (U:R→Prop)(k:stableOn U (openRange l h)){a b:R}(ha:openRange l h a)(hb:openRange l h b):
    stableOn U (closedRange a b):=by
   have sub:∀z,closedRange a b z→openRange l h z:=by
     intro z hz;dsimp [closedRange,openRange] at *;constructor <;> grind
   intro z hz;obtain ⟨d,dp,R⟩:=k z (sub _ hz)
   exact ⟨d,dp,fun w hw n=>R w (sub _ hw) n⟩
 by_cases direction:x≤y
 · exact propagate complete P direction (restr P localP inside hy) hit
 · by_cases p:P y
   · exact p
   · have ng:stableOn (fun t=>¬P t) (openRange l h):=by
       intro z hz;obtain ⟨d,dp,k⟩:=localP z hz
       exact ⟨d,dp,fun w hw n=>not_congr (k _ hw n)⟩
     exact False.elim ((propagate complete (fun t=>¬P t) (show y≤x by grind) (restr _ ng hy inside) p) hit)
theorem endpoint_closure (P:R→Prop)(l h:R)(strict:l<h)(inside:∀t,openRange l h t→P t)
 (miss:∀t,¬P t→∃d:R,0<d ∧ ∀u,near d t u→¬P u):∀t,closedRange l h t→P t:=by
 intro t ht;by_cases pt:P t
 · exact pt
 · obtain ⟨d,dp,no⟩:=miss t pt
   obtain ⟨v,vp,vd,vh⟩:=smaller d (h-l) dp (by grind)
   by_cases lo:t=l
   · subst t;exact False.elim ((no (l+v) (by dsimp [near];grind)) (inside _ ⟨by grind,by grind⟩))
   by_cases hi:t=h
   · subst t;exact False.elim ((no (h-v) (by dsimp [near];grind)) (inside _ ⟨by grind,by grind⟩))
   exact inside _ (by dsimp [closedRange] at ht;constructor <;> grind)
#print axioms open_constant
#print axioms endpoint_closure
end LQG.Kinematics.AnalyticMesh
