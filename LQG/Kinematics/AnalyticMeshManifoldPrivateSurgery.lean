import LQG.Kinematics.AnalyticMeshManifoldEndGerms
import LQG.Kinematics.AnalyticMeshActualPulseChart
/-! Intrinsic private-disk surgery across arbitrary chart traversals. The
single active point is explicitly put into a *global finite graph*. The
disk need not admit a globally extended analytic defining function, and
no remote continuation is used to read either side of the pulse. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
def Disk.rot (d:Disk a t)(K:P→Spin R){f:R→P}{m:List P}(v:Atom f m→Spin R)(b:Atom f m):Spin R:=
 d.factor K b true*v b*(d.factor K b false)⁻¹
def evalTree {f:R→P}{m:List P}(v:Atom f m→Spin R){l h:R}(T:Tree f m l h):Spin R:=foldWord v (leaves T)
theorem eval_agrees {f:R→P}{m:List P}{l h:R}(T:Tree f m l h)(V W:Atom f m→Spin R)
 (agree:∀e∈leaves T,V e=W e):evalTree V T=evalTree W T:=by
 have go (xs:List (Atom f m))(ev:∀e∈xs,V e=W e):foldWord V xs=foldWord W xs:=by
   induction xs with
   | nil=>rfl
   | cons e es ih=>change V e*foldWord V es=W e*foldWord W es;rw [ev _ List.mem_cons_self,ih (fun x hx=>ev x (List.mem_cons_of_mem _ hx))]
 exact go _ agree
theorem eval_joined {f:R→P}{m:List P}{l s h:R}(T:Tree f m l s)(U:Tree f m s h)(v:Atom f m→Spin R):
 evalTree v (.join T U)=evalTree v T*evalTree v U:=fold_join v _ _
theorem telescope {f:R→P}{m:List P}(v:Atom f m→Spin R)(frame:R→Spin R){l h:R}(T:Tree f m l h):
 evalTree (fun e=>frame e.lo*v e*(frame e.hi)⁻¹) T=frame l*evalTree v T*(frame h)⁻¹:=by
 induction T with
 | leaf e=>simp only [evalTree,leaves,foldWord,unitR]
 | join l h il ih=>rw [eval_joined,eval_joined,il,ih];simp only [assoc,inv_left]
theorem Disk.acted_half (ops:HoodOps S)(d:Disk a t)(K:P→Spin R){m:List P}(V:Atom a.edge.path m→Spin R)
 {l h:R}(T:Tree a.edge.path m l h)(bounds: a.atom.lo≤l ∧ h≤a.atom.hi)(σ:Side)
 (germs:∀e∈leaves T,∀b:Bool,endTime e b=t→germSide e b d.level=σ):
 let v:=timeMask t (atGerm σ (K (a.edge.path t)))
 evalTree (d.rot K V) T=v l*evalTree V T*(v h)⁻¹:=by
 let v:=timeMask t (atGerm σ (K (a.edge.path t)))
 apply Eq.trans _ (telescope V v T);apply eval_agrees;intro e he
 obtain ⟨el,eu⟩:=bounds_tree T e he;obtain ⟨ll,uu⟩:=bounds
 have fit:Subarc e a.atom.lo a.atom.hi:=⟨by grind,by grind⟩
 have term (b:Bool):d.factor K e b=v (endTime e b):=by
   by_cases atT:endTime e b=t
   · unfold Disk.factor;rw [atT];simp only [ops.here _ d.region d.around,d.regular_origin,and_self,if_true,germs e he b atT,v,timeMask]
   · rw [d.same_edge_quiet K e fit b atT];simp only [v,timeMask,if_neg atT]
 change d.factor K e true*V e*(d.factor K e false)⁻¹=v e.lo*V e*(v e.hi)⁻¹
 rw [term true,term false];rfl
theorem Disk.actual_pulse (ops:HoodOps S)(d:Disk a t)(K:P→Spin R){m:List P}(V:Atom a.edge.path m→Spin R)
 (inside:openRange a.atom.lo a.atom.hi t)(L:Tree a.edge.path m a.atom.lo t)(U:Tree a.edge.path m t a.atom.hi):
 evalTree (d.rot K V) (.join L U)=evalTree V L*(K (a.edge.path t)*K (a.edge.path t))*evalTree V U:=by
 have l:=inside.1;have u:=inside.2
 have gL (e:Atom a.edge.path m)(he:e∈leaves L)(b:Bool)(atP:endTime e b=t):germSide e b d.level=.below:=by
   obtain ⟨x,y⟩:=bounds_tree L e he;have dir:=e.direction
   cases b
   · exact (d.germ_incident e ⟨x,by grind⟩).1 atP
   · change e.lo=t at atP;exact False.elim (by grind)
 have gU (e:Atom a.edge.path m)(he:e∈leaves U)(b:Bool)(atP:endTime e b=t):germSide e b d.level=.above:=by
   obtain ⟨x,y⟩:=bounds_tree U e he;have dir:=e.direction
   cases b
   · change e.hi=t at atP;exact False.elim (by grind)
   · exact (d.germ_incident e ⟨by grind,y⟩).2 atP
 rw [eval_joined,d.acted_half ops K V L ⟨by grind,by grind⟩ .below gL,d.acted_half ops K V U ⟨by grind,by grind⟩ .above gU]
 simp only [atGerm,timeMask,if_neg (show a.atom.lo≠t by grind),if_neg (show a.atom.hi≠t by grind),if_true,inv_inv,inv_unit,unitL,unitR,assoc]
theorem Disk.spectator (d:Disk a t)(K:P→Spin R)(c:Cell D)(present:c∈basisOf D)(notA:c.key≠a.key){m:List P}
 (V:Atom c.edge.path m→Spin R)(T:Tree c.edge.path m c.atom.lo c.atom.hi):
 evalTree (d.rot K V) T=evalTree V T:=by
 apply eval_agrees;intro e he;obtain ⟨l,u⟩:=bounds_tree T e he
 simp only [rot,d.other_factor K c present notA e ⟨l,u⟩ true,d.other_factor K c present notA e ⟨l,u⟩ false,inv_unit,unitL,unitR]
#print axioms Disk.actual_pulse
#print axioms Disk.spectator
end LQG.Kinematics.AnalyticMesh.AtlasGeom
