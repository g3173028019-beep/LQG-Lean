import LQG.Kinematics.ParallelCarrierBundle
/-! The actual rigid half-turn (x,y,z)↦(1−x,−y,z), around the spatial line
x=1/2,y=0. It preserves the graph category and reverses marked endpoints;
its action is not an ad hoc permutation on a finite Hilbert model. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.HalfTurn
open PL Set
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
def spatial (v:Point):Point:=![1-v 0,-v 1,v 2]
theorem invol (v:Point):spatial (spatial v)=v:=by funext i;fin_cases i <;> simp [spatial]
theorem smooth:AnalyticOnNhd ℝ spatial univ:=by
  intro p _;apply analyticAt_pi_iff.mpr;intro i
  have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
  fin_cases i
  · exact analyticAt_const.sub (ev 0)
  · exact (ev 1).neg
  · exact ev 2
def homeo:Point≃ₜPoint:=⟨⟨spatial,spatial,invol,invol⟩,continuousOn_univ.mp smooth.continuousOn,continuousOn_univ.mp smooth.continuousOn⟩
def curved (c:XGraph):XGraph:=⟨fun t=>-c.y (1-t),fun t=>c.z (1-t),
  fun _ _=>((c.ya _ (mem_univ _)).comp (analyticAt_const.sub analyticAt_id)).neg,
  fun _ _=>(c.za _ (mem_univ _)).comp (analyticAt_const.sub analyticAt_id)⟩
def track:Track→Track
  | .X c=>.X (curved c)
  | .Y x m k=>.Y (1-x) (-m) k
  | .Z x y=>.Z (1-x) (-y)
def clock:Track→ℝ→ℝ
  | .X _,t=>1-t
  | .Y ..,t=>-t
  | .Z ..,t=>t
theorem geom (j:Track) (t:ℝ):point (track j) (clock j t)=spatial (point j t):=by
  cases j <;> funext i <;> fin_cases i <;> simp [point,track,curved,clock,spatial] <;> ring
theorem onto (j:Track):Function.Surjective (clock j):=by
  cases j with
  | X c=>intro u;exact ⟨1-u,by simp [clock]⟩
  | Y x m k=>intro u;exact ⟨-u,by simp [clock]⟩
  | Z x y=>exact Function.surjective_id
theorem supports (j:Track):support (track j)=spatial '' support j:=by
  ext p;constructor
  · rintro ⟨t,rfl⟩;obtain ⟨s,rfl⟩:=onto j t;exact ⟨point j s,mem_range_self s,(geom j s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩;exact ⟨clock j s,geom j s⟩
def F:G:=⟨homeo,⟨fun j=>⟨track j,supports j⟩,fun j=>⟨track j,supports j⟩⟩⟩
theorem square:F*F=1:=by apply Subtype.ext;apply Homeomorph.ext;exact invol
theorem dest (j:Track):Symmetry.dest F j=track j:=support_injective ((Symmetry.dest_support F j).trans (supports j).symm)
theorem param (j:Track) (t:ℝ):Symmetry.param F j t=clock j t:=by
  apply point_inj (track j);have e:=Symmetry.actual F j t;rw [dest] at e;exact e.trans (geom j t).symm
#print axioms square
#print axioms dest
end LQG.Kinematics.Graph.Curved.Atlas.HalfTurn

