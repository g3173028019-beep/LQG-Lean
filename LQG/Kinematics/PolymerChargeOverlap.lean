import LQG.Kinematics.PolymerMatterMarkedVertex
import LQG.Kinematics.MatterDetourVertexRigging
/-! Exact exceptional frequency set for *pairs* of arbitrary finite
polymer charge packets, before or after fixing a gravitational vertex.
At lambda outside the computed finite difference set all overlaps are
zero, not merely small. -/
namespace LQG.Kinematics.Polymer
open Lean.Grind LQG.Kinematics.Matter LQG.Kinematics.Matter.Detours.Rig
universe u v w
variable {O:Type} {K:Type} [CommRing K] {C:Type} [CommRing C]
variable [DecidableEq O]
def diffs (t:O→K) (f g:List (O×C)):List K:=
 f.flatMap (fun l=>g.map (fun r=>t l.1-t r.1))
def amplitude (s:Scalars C) (U:K→O→O) (f g:List (O×C)) (z:K):C:=
 fold f (fun l=>fold g (fun r=>if l.1=U z r.1 then s.bar l.2*r.2 else 0))
theorem excludes (t:O→K) (U:K→O→O) (add:∀z o,t (U z o)=t o+z)
 (f g:List (O×C)) (z:K) (outside:z∉diffs t f g)
 {l r:O×C} (lh:l∈f) (rh:r∈g):l.1≠U z r.1:=by
 intro eq;apply outside
 have edge:t l.1-t r.1=z:=by rw [eq,add];grind
 exact List.mem_flatMap.mpr ⟨l,lh,List.mem_map.mpr ⟨r,rh,edge⟩⟩
theorem off_support (s:Scalars C) (t:O→K) (U:K→O→O) (add:∀z o,t (U z o)=t o+z)
 (f g:List (O×C)) (z:K) (outside:z∉diffs t f g):amplitude s U f g z=0:=by
 unfold amplitude
 have inner (l:O×C) (lh:l∈f):fold g (fun r=>if l.1=U z r.1 then s.bar l.2*r.2 else 0)=0:=by
   have h (r:O×C) (rh:r∈g):(if l.1=U z r.1 then s.bar l.2*r.2 else 0)=(fun _ : O×C=>(0:C)) r:=by
     rw [if_neg (excludes t U add f g z outside lh rh)]
   rw [congr_fold _ _ _ h,fold_nil]
 rw [congr_fold _ _ _ inner,fold_nil]
theorem marked_off_support {X:Type} [DecidableEq X] (p:X) (m:Motion X→Prop) (s:Scalars C)
 [DecidableEq (Orbit p m K)] (f g:List (Orbit p m K×C)) (z:K) (away:z∉diffs (tag p m) f g):
 amplitude s (vertexShift p m) f g z=0:=by
 exact off_support s (tag p m) (vertexShift p m) (vertex_tag p m) f g z away

/-- A pairwise distinct probe sequence eventually avoids every finite
list of charge differences, even if its frequencies converge to zero
in the usual real topology. Choose the last index of each possible hit. -/
theorem eventually_away {T:Type} (z:Nat→T) (separate:∀i j,z i=z j→i=j) (l:List T):
 ∃N,∀n,N≤n→z n∉l:=by
 induction l with
 | nil=>exact ⟨0,by simp⟩
 | cons h t ih=>
  obtain ⟨M,am⟩:=ih;by_cases hit:∃n,z n=h
  · obtain ⟨j,hj⟩:=hit;refine ⟨max M (j+1),?_⟩;intro n hn mem
    rcases List.mem_cons.mp mem with e|e
    · have bad:=separate n j (e.trans hj.symm);omega
    · exact am n (by omega) e
  · exact ⟨M,fun n hn e=>by rcases List.mem_cons.mp e with f|g;exact hit ⟨n,f⟩;exact am n hn g⟩
#print axioms off_support
#print axioms eventually_away
end LQG.Kinematics.Polymer
