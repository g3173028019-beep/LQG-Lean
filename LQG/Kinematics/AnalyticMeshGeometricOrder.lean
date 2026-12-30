import LQG.Kinematics.AnalyticMeshPhysicalReparametrization
/-! The unique spatial reparametrization is strictly monotone or
strictly antitone, with the verdict decided by the *actual endpoints*.
This excludes a putative scrambled order of gauge factors even if the
same closed image and all edge endpoints have been matched. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {P R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def injectInterval (v:R→R)(a b:R):Prop:=∀x y,closedRange a b x→closedRange a b y→v x=v y→x=y
def increasing (v:R→R)(a b:R):Prop:=∀x y,closedRange a b x→closedRange a b y→x<y→v x<v y
def decreasing (v:R→R)(a b:R):Prop:=∀x y,closedRange a b x→closedRange a b y→x<y→v y<v x
theorem restrict_range {a b l h:R}(al:a≤l)(hb:h≤b):∀x,closedRange l h x→closedRange a b x:=by
 intro x p;obtain ⟨i,j⟩:=p;constructor <;> grind
theorem intermediate (complete:orderComplete R)(v:R→R){a b l h z:R}(cts:relContinuous v a b)
 (al:a≤l)(lh:l≤h)(hb:h≤b)(lo:v l<z)(hi:z<v h):∃x,closedRange l h x ∧ v x=z:=by
 by_cases found:∃x,closedRange l h x ∧ v x=z
 · exact found
 · have localP:stableOn (fun x=>v x<z) (closedRange l h):=by
     intro x hx;have ax:=restrict_range al hb x hx;by_cases below:v x<z
     · obtain ⟨d,dp,k⟩:=cts x ax (z-v x) (by grind);refine ⟨d,dp,?_⟩;intro y hy n
       have upper:=(k y (restrict_range al hb y hy) n).2
       exact ⟨fun _=>by grind,fun _=>below⟩
     · have neq:v x≠z:=fun e=>found ⟨x,hx,e⟩
       obtain ⟨d,dp,k⟩:=cts x ax (v x-z) (by grind);refine ⟨d,dp,?_⟩;intro y hy n
       have lower:=(k y (restrict_range al hb y hy) n).1
       exact ⟨fun p=>False.elim (below p),fun _=>by grind⟩
   have impossible:=propagate complete _ lh localP lo;grind
theorem order_from_lower (complete:orderComplete R)(v:R→R){a b:R}(ab:a≤b)(cts:relContinuous v a b)
 (inj:injectInterval v a b)(least:∀y,closedRange a b y→v a≤v y):increasing v a b:=by
 intro x y hx hy xy;by_cases good:v x<v y
 · exact good
 · have neq:v x≠v y:=fun e=>by have eq:=inj x y hx hy e;grind
   have ya:v a<v y:=by
     have ya:=least _ hy;have hxa:=hx.1
     by_cases e:v a=v y
     · have trash:=inj a y ⟨by grind,ab⟩ hy e;grind
     · grind
   obtain ⟨z,az,ez⟩:=intermediate complete v cts (show a≤a by grind) hx.1 hx.2 ya (show v y<v x by grind)
   have bz:=inj z y (restrict_range (show a≤a by grind) hx.2 z az) hy ez
   have zx:=az.2;grind
theorem order_from_upper (complete:orderComplete R)(v:R→R){a b:R}(ab:a≤b)(cts:relContinuous v a b)
 (inj:injectInterval v a b)(greatest:∀y,closedRange a b y→v y≤v a):decreasing v a b:=by
 let w:=fun x=> -v x
 have wc:relContinuous w a b:=by
   intro x hx d dp;obtain ⟨r,rp,k⟩:=cts x hx d dp;refine ⟨r,rp,?_⟩;intro y hy nb
   obtain ⟨l,u⟩:=k y hy nb;dsimp [near,w];constructor <;> grind
 have wi:injectInterval w a b:=by intro x y h j eq;apply inj x y h j;dsimp [w] at eq;grind
 have wl:∀y,closedRange a b y→w a≤w y:=by intro y hy;have h:=greatest y hy;dsimp [w];grind
 have monotone:=order_from_lower complete w ab wc wi wl
 intro x y hx hy xy;have e:=monotone x y hx hy xy;dsimp [w] at e;grind
theorem actual_order (complete:orderComplete R){f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(sep:apart f g)(fi:embedding f)(gi:embedding g):
 let τ:=timeOf f g b.lo b.hi
 (f a.lo=g b.lo ∧ increasing τ a.lo a.hi) ∨ (f a.lo=g b.hi ∧ decreasing τ a.lo a.hi):=by
 let v:=timeOf f g b.lo b.hi
 have c:relContinuous v a.lo a.hi:=actual_continuity complete f g same sep gi b.begin0 b.end1
 have k:∀y,closedRange a.lo a.hi y→closedRange b.lo b.hi (v y) ∧ f y=g (v y):=fun y hy=>time_hit f g b.lo b.hi y (same.1 y hy)
 have inj:injectInterval v a.lo a.hi:=by
   intro x y h j eq;exact fi _ _ (on_segment a h) (on_segment a j) ((k x h).2.trans ((congrArg g eq).trans (k y j).2.symm))
 have ad:=a.direction;have bd:=b.direction
 rcases matched_orientation a b fi same with ⟨l,_⟩|⟨u,_⟩
 · have start:v a.lo=b.lo:=move_unique f g b.lo b.hi a.lo b.lo gi b.begin0 b.end1 ⟨by grind,by grind⟩ l
   exact .inl ⟨l,order_from_lower complete v (by grind) c inj (fun y hy=>start.symm ▸ (k y hy).1.1)⟩
 · have start:v a.lo=b.hi:=move_unique f g b.lo b.hi a.lo b.hi gi b.begin0 b.end1 ⟨by grind,by grind⟩ u
   exact .inr ⟨u,order_from_upper complete v (by grind) c inj (fun y hy=>start.symm ▸ (k y hy).1.2)⟩
#print axioms intermediate
#print axioms actual_order
end LQG.Kinematics.AnalyticMesh
