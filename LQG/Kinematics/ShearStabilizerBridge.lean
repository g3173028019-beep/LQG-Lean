import LQG.Kinematics.AtlasSymmetryRepresentation
import LQG.Kinematics.AnalyticShearOrbit
/-! Embed the explicitly constructed analytic transverse shears in the
whole-carrier stabilizer and identify the two *actual* unitary actions.
This also transfers the Wilson obstruction to the full stabilizer
representation, rather than to an unrelated family of loop labels. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Symmetry
open PL MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
theorem reparam_surj (η:XGraph) (j:Track):Function.Surjective (reparam η j):=by
  cases j with
  | X c=>exact Function.surjective_id
  | Y x m b=>intro u;exact ⟨u-η.y x,sub_add_cancel _ _⟩
  | Z x y=>intro u;exact ⟨u-η.z x,sub_add_cancel _ _⟩
theorem moves_support (η:XGraph) (j:Track):support (move η j)=spatial η '' support j:=by
  ext p;constructor
  · rintro ⟨t,rfl⟩;obtain ⟨s,rfl⟩:=reparam_surj η j t;exact ⟨point j s,mem_range_self s,(geometric η j s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩;exact ⟨reparam η j s,geometric η j s⟩
def fiber (η:XGraph):G:=⟨diffeo η,⟨fun j=>⟨move η j,moves_support η j⟩,fun j=>⟨move (neg η) j,moves_support (neg η) j⟩⟩⟩
theorem dest_fiber (η:XGraph) (j:Track):dest (fiber η) j=move η j:=support_injective ((dest_support (fiber η) j).trans (moves_support η j).symm)
theorem param_fiber (η:XGraph) (j:Track) (t:ℝ):param (fiber η) j t=reparam η j t:=by
  apply point_inj (move η j);have h:=actual (fiber η) j t;rw [dest_fiber] at h;exact h.trans (geometric η j t).symm
theorem edge_fiber (η:XGraph) (e:Edge):imageEdge (fiber η) e=Atlas.imageEdge η e:=by simp only [imageEdge,Atlas.imageEdge,dest_fiber,param_fiber]
theorem U_fiber (η:XGraph) (v:Hilbert):U (fiber η) v=Atlas.U η v:=by
  apply same
  funext a e;exact congrArg a (edge_fiber η e)
where
  same {f k:(Edge→SU2)→Edge→SU2} (a:MeasurePreserving f Curved.law Curved.law) (b:MeasurePreserving k Curved.law Curved.law) (v:Hilbert) (e:f=k):
    Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
theorem not_strongly_continuous (j:ℕ) (nz:j≠0) (t:ℝ):¬ContinuousAt (fun s=>fixedUnitary (fiber (quad s)) ⟨Shear.state j 0,base_gauss j⟩) t:=by
  have equality:(fun s=>fixedUnitary (fiber (quad s)) ⟨Shear.state j 0,base_gauss j⟩)=(fun s=>gaussUnitary (quad s) ⟨Shear.state j 0,base_gauss j⟩):=by
    funext s;exact Subtype.ext (U_fiber (quad s) (Shear.state j 0))
  rw [equality];exact physical_not_strong j nz t
def vertical (t:ℝ):XGraph:=⟨fun _=>0,fun _=>t,analyticOnNhd_const,analyticOnNhd_const⟩
theorem translate_z (t:ℝ) (p:Point):(fiber (vertical t)).val p=![p 0,p 1,p 2+t]:=by
  funext i;fin_cases i <;> simp [fiber,diffeo,spatial,vertical]
#print axioms U_fiber
#print axioms not_strongly_continuous
end LQG.Kinematics.Graph.Curved.Atlas.Symmetry
