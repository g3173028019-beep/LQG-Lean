import LQG.Kinematics.ALRealAllPathFullSupport
import LQG.Kinematics.ALCountableCylinderObserver
import LQG.Kinematics.AnalyticMeshManifoldRealPathRelations
import LQG.Kinematics.ImportedSpinRep
import Mathlib.Analysis.Real.Cardinality
/-! In the *original* coordinate measurable space no nonempty
measurable set can consist only of coherent raw arc transporters.
The uncountable witnesses are subarcs of one actual embedded arc,
and the genuine centre −I supplies the single raw-coordinate defect. -/
noncomputable section
open Set Filter MeasureTheory
open LQG.Kinematics.RawArc
namespace LQG.Kinematics.RawArc
def watchedSigma (I G:Type):MeasurableSpace (I→G) where
 MeasurableSet' S:=Cylinder (fun x=>x∈S)
 measurableSet_empty:=.empty
 measurableSet_compl _ h:=.neg h
 measurableSet_iUnion f hf:=.congr (.unionN _ hf) (fun _=>Set.mem_iUnion.symm)
theorem original_tests {I G:Type}[MeasurableSpace G] (S:Set (I→G))(h:MeasurableSet S):
 Cylinder (fun x=>x∈S):=by
 have dominated:MeasurableSpace.pi≤watchedSigma I G:=by
   apply iSup_le;intro i
   intro U hu;obtain ⟨B,_,rfl⟩:=hu
   exact Cylinder.coord i (fun z=>z∈B)
 exact dominated S h
end LQG.Kinematics.RawArc
namespace LQG.Kinematics.Graph.ManifoldAL.RadonModel
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open GeneralAnalyticAL (quat_injective)
open LQG.Kinematics.Graph.WilsonMatrix.HiddenLink (quaternion_inv)
attribute [local instance] completeSigma completeBorel completeCompact completeT2
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
abbrev Cut:=Set.Ioo (0:ℝ) 1
def truncated (e:Arc M)(t:Cut):Arc M:=e.sub (le_refl 0) t.2.1 t.2.2.le
theorem cut_start (e:Arc M)(t:Cut):(truncated e t).path 0=e.path 0:=by
 change e.path (AtlasGeom.aff 0 t.val 0)=_
 rw [(AtlasGeom.aff_end _ _).1]
theorem cut_end (e:Arc M)(t:Cut):(truncated e t).path 1=e.path t.val:=by
 change e.path (AtlasGeom.aff 0 t.val 1)=_
 rw [(AtlasGeom.aff_end _ _).2]
theorem cut_inj (e:Arc M):Function.Injective (truncated e):=by
 intro a b h;apply Subtype.ext
 apply e.embedded _ _ ⟨a.2.1.le,a.2.2.le⟩ ⟨b.2.1.le,b.2.2.le⟩
 simpa only [cut_end] using congrArg (fun k:Arc M=>k.path 1) h
theorem cut_distinct_from_inverse (e:Arc M)(t:Cut):(truncated e t).rev≠truncated e t:=by
 intro h
 have diff:=congrArg (fun x:Arc M=>x.path 0) h
 change (truncated e t).path (1-0)=(truncated e t).path 0 at diff
 simp only [sub_zero,cut_end,cut_start] at diff
 exact t.2.1.ne' (e.embedded _ _ ⟨t.2.1.le,t.2.2.le⟩ ⟨le_rfl,zero_le_one⟩ diff)
theorem fresh_cut (e:Arc M)(w:Watch (Arc M)):∃t:Cut,∀s,w s≠some (truncated e t):=by
 classical
 let watched:Set Cut:=(fun t=>some (truncated e t)) ⁻¹' Set.range w
 have someInj:Function.Injective (@Option.some (Arc M)):=fun _ _ h=>Option.some.inj h
 have count:watched.Countable:=(Set.countable_range w).preimage (someInj.comp (cut_inj e))
 by_contra! no
 have univ:(Set.univ:Set Cut).Countable:=count.mono fun t _=>by
   obtain ⟨s,eq⟩:=no t
   exact ⟨s,eq⟩
 have real:(Set.Ioo (0:ℝ) 1).Countable:=Set.countable_coe_iff.mp (Set.countable_univ_iff.mp univ)
 norm_num at real
theorem true_reversal {x:Whole M}(good:x∈C)(e:Arc M):x.down e.rev=(x.down e)⁻¹:=by
 classical
 let J:Finset (Arc M):={e,e.rev}
 let i:J:=⟨e,by simp [J]⟩;let j:J:=⟨e.rev,by simp [J]⟩
 obtain ⟨z,h⟩:=good J
 have step:(chart J).observe z j=((chart J).observe z i)⁻¹:=by
   apply quat_injective;rw [quaternion_inv,evaluated_chart,evaluated_chart]
   exact AtlasGeom.geometry_reverses (mesh J) i.val.edge j.val.edge (includes J i) (includes J j) rfl _
 exact (congrFun h j).symm.trans (step.trans (congrArg Inv.inv (congrFun h i)))
theorem matrix_minus_one_ne:Lightlike.SU2.negOne≠(1:SU2):=by
 intro h
 have z:=congrArg (fun a:SU2=>(a:Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
 rw [Lightlike.SU2.negOne_coe] at z
 norm_num at z
theorem no_raw_measurable_inside (e:Arc M)(B:Set (Arc M→SU2))(hm:MeasurableSet B)
 (only:∀a∈B,ULift.up a∈C):B=∅:=by
 classical
 obtain ⟨w,test⟩:=countably_determined (original_tests B hm)
 obtain ⟨t,fresh⟩:=fresh_cut e w
 let k:=truncated e t
 let r:=k.rev
 have neq:r≠k:=cut_distinct_from_inverse e t
 apply Set.eq_empty_iff_forall_notMem.mpr;intro a ah
 let b:=Function.update a k (Lightlike.SU2.negOne*a k)
 have alike:indist w a b:=by
   intro s i hi
   have key:i≠k:=fun eq=>fresh s (hi.trans (congrArg some eq))
   simp [b,Function.update_of_ne key]
 have bh:b∈B:=(test a b alike).1 ah
 have old:=true_reversal (only a ah) k
 have new:=true_reversal (only b bh) k
 change b r=(b k)⁻¹ at new
 have left:b r=a r:=Function.update_of_ne neq _ _
 have right:b k=Lightlike.SU2.negOne*a k:=Function.update_self ..
 rw [left,right,show a r=(a k)⁻¹ from old] at new
 have same:a k=Lightlike.SU2.negOne*a k:=by simpa using congrArg Inv.inv new
 exact matrix_minus_one_ne (mul_right_cancel (same.symm.trans (one_mul _).symm))
theorem down_is_cylmeas:Measurable (ULift.down:Whole M→Arc M→SU2):=
 Measurable.of_eval fun i=>((continuous_apply i).comp continuous_uliftDown).measurable
theorem returns_original:((measure (M:=M)).map ULift.down)=law:=by
 apply measure_unique
 intro J
 have m:Measurable (J.restrict:(Arc M→SU2)→(J→SU2)):=Measurable.of_eval fun j=>measurable_pi_apply _
 rw [Measure.map_map m down_is_cylmeas]
 exact actual_matrix_marginal J
def rawGood:Set (Arc M→SU2):={a|ULift.up a∈C}
theorem full_superset (B:Set (Arc M→SU2))(mB:MeasurableSet B)(incl:rawGood⊆B):
 law B=1:=by
 rw [←returns_original,Measure.map_apply down_is_cylmeas mB]
 apply (mem_ae_iff_prob_eq_one (mB.preimage down_is_cylmeas)).1
 exact Filter.mem_of_superset all_simultaneous (fun x hx=>incl (show x.down∈rawGood from hx))
/-- Measure evaluation at a nonmeasurable set here is *outer* measure. -/
theorem outer_one:law (rawGood (M:=M))=1:=by
 have h:=full_superset (toMeasurable law (rawGood (M:=M)))
   (measurableSet_toMeasurable _ _) (subset_toMeasurable _ _)
 simpa only [measure_toMeasurable] using h
theorem not_in_completion (e:Arc M):¬NullMeasurableSet (rawGood (M:=M)) law:=by
 intro supposed
 obtain ⟨B,sub,mB,eq⟩:=supposed.exists_measurable_subset_ae_eq
 have empty:=no_raw_measurable_inside e B mB (fun a ha=>sub ha)
 have masses:=measure_congr eq
 rw [empty,measure_empty,outer_one] at masses
 exact zero_ne_one masses
end LQG.Kinematics.Graph.ManifoldAL.RadonModel
