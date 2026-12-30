import LQG.Kinematics.AnalyticMeshOneVariableIdentity
/-! Adapt an embedded analytic edge to a genuine signed surface level.
A contained *interval* of contact cannot end at an unmarked point; on
the compact parameter domain either the whole edge lies in the surface
or there are only finitely many zeroes (tangencies included). -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def flat (h:R→R)(x:R):Prop:=ev x (fun y=>h y=0)
def levelTest (h:R→R):Prop:=∀x,segment x→flat h x ∨ ev x (fun y=>h y=0→y=x)
theorem flat_neighborhood {h:R→R}{x:R}(H:flat h x):ev x (flat h):=by
 obtain ⟨r,rp,run⟩:=H;refine ⟨r,rp,?_⟩;intro y hy
 obtain ⟨d,dp,K⟩:=subwindow r x y hy
 exact ⟨d,dp,fun z hz=>run z (K _ hz)⟩
theorem flat_stable (h:R→R)(test:levelTest h):stableOn (flat h) segment:=by
 intro x hx;by_cases atX:flat h x
 · obtain ⟨d,dp,all⟩:=flat_neighborhood atX;exact ⟨d,dp,fun y _ n=>⟨fun _=>all y n,fun _=>atX⟩⟩
 · obtain ⟨r,rp,k⟩:=(test x hx).resolve_left atX
   refine ⟨r,rp,?_⟩;intro y _ neigh
   constructor
   · intro z;exact False.elim (atX z)
   · intro z;have eq:=k y neigh z.here;exact eq ▸ z
theorem transfer_closed (complete:orderComplete R)(P:R→Prop)(loc:stableOn P segment)
 {x:R}(x0:segment x)(hx:P x):∀y,segment y→P y:=by
 intro y hy
 have sub {a b:R}(ha:segment a)(hb:segment b):∀z,closedRange a b z→segment z:=by
   intro z hz;obtain ⟨l,u⟩:=hz;have al:=ha.1;have bh:=hb.2;constructor <;> grind
 have same (Q:R→Prop)(ok:stableOn Q segment){a b:R}(ha:segment a)(hb:segment b):stableOn Q (closedRange a b):=by
   intro z hz;obtain ⟨d,dp,k⟩:=ok z (sub ha hb _ hz)
   exact ⟨d,dp,fun w hw n=>k _ (sub ha hb _ hw) n⟩
 by_cases dir:x≤y
 · exact propagate complete P dir (same P loc x0 hy) hx
 · by_cases py:P y
   · exact py
   · have negative:stableOn (fun t=>¬P t) segment:=by
       intro t ht;obtain ⟨d,dp,k⟩:=loc t ht;exact ⟨d,dp,fun u hu n=>not_congr (k u hu n)⟩
     exact False.elim ((propagate complete _ (show y≤x by grind) (same _ negative hy x0) py) hx)
theorem contained_or_finite (complete:orderComplete R)(h:R→R)(test:levelTest h):
 (∀t,segment t→h t=0) ∨ ∃ts:List R,(∀t∈ts,segment t ∧ h t=0) ∧ ∀t,segment t→h t=0→t∈ts:=by
 classical
 by_cases contained:∃x,segment x ∧ flat h x
 · obtain ⟨x,x0,zero⟩:=contained
   exact .inl (fun t ht=>(transfer_closed complete (flat h) (flat_stable h test) x0 zero t ht).here)
 · have iso (x:R)(hx:segment x):ev x (fun y=>h y=0→y=x):=(test _ hx).resolve_left (fun a=>contained ⟨x,hx,a⟩)
   let r:=fun x:R=>if m:segment x then Classical.choose (iso x m) else 1
   have k (x:R)(hx:segment x):0<r x ∧ ∀y,near (r x) x y→h y=0→y=x:=by
     dsimp [r];rw [dif_pos hx];exact Classical.choose_spec (iso x hx)
   obtain ⟨bank,physical,all⟩:=finite_line complete r (fun x hx=>(k x hx).1)
   let zs:=bank.filter (fun x=>decide (h x=0))
   right;refine ⟨zs,?_,?_⟩
   · intro t m;obtain ⟨m,v⟩:=List.mem_filter.mp m;exact ⟨physical t m,of_decide_eq_true v⟩
   · intro t ht hit;obtain ⟨x,m,q⟩:=all t ht.1 ht.2
     have e:t=x:=(k x (physical _ m)).2 t q hit
     exact List.mem_filter.mpr ⟨e.symm ▸ m,decide_eq_true hit⟩
theorem signed_atom (complete:orderComplete R)(h:R→R)(cts:∀t,continuouslyAt h t)
 (a b:R)(positive:a<b)(nz:∀t,openRange a b t→h t≠0):
 (∀t,openRange a b t→0<h t) ∨ (∀t,openRange a b t→h t<0):=by
 have loc:stableOn (fun t=>0<h t) (openRange a b):=by
   intro x hx;by_cases p:0<h x
   · obtain ⟨d,dp,k⟩:=cts x (h x) p
     exact ⟨d,dp,fun y _ n=>⟨fun _=>by have l:=(k y n).1;grind,fun _=>p⟩⟩
   · have n:h x<0:=by have k:=nz x hx;grind
     obtain ⟨d,dp,k⟩:=cts x (-(h x)) (by grind)
     exact ⟨d,dp,fun y _ q=>⟨fun v=>False.elim (p v),fun v=>by have u:=(k y q).2;grind⟩⟩
 by_cases any:∃t,openRange a b t ∧ 0<h t
 · obtain ⟨t,ht,f⟩:=any;exact .inl (open_constant complete _ loc ht f)
 · exact .inr (fun t ht=>by have n:=nz _ ht;by_cases q:0<h t;exact False.elim (any ⟨t,ht,q⟩);grind)
#print axioms contained_or_finite
#print axioms signed_atom
end LQG.Kinematics.AnalyticMesh
