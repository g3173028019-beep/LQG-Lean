import LQG.Kinematics.HaarRefinement
/-! Four independently Haar arm holonomies are equivalent in law to two
whole-circle monodromies U,V, their independent mixed lens L, and an
independent disposable reference frame D. The two circle orbital
orientations seen at the poles separately become independent Haar frames.
No false independence of two loops sharing an edge is assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.MeridianHaar
open MeasureTheory MeasureTheory.Measure
variable {G:Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (H₀:Measure G) [IsProbabilityMeasure H₀] [IsMulLeftInvariant H₀] [IsMulRightInvariant H₀]
abbrev Four (G:Type*):=G×(G×(G×G))
def law4:Measure (Four G):=H₀.prod (H₀.prod (H₀.prod H₀))
/-- (D,L,U,V) to (D,B,A,C), with U=A B^-1, V=C D^-1, L=B D^-1. -/
def toArms (s:Four G):Four G:=(s.1,(s.2.1*s.1,(s.2.2.1*(s.2.1*s.1),s.2.2.2*s.1)))
def fromArms (s:Four G):Four G:=(s.1,(s.2.1*s.1⁻¹,(s.2.2.1*s.2.1⁻¹,s.2.2.2*s.1⁻¹)))
theorem starts (s:Four G):fromArms (toArms s)=s:=by rcases s with ⟨d,l,u,v⟩;simp [toArms,fromArms]
theorem ends (s:Four G):toArms (fromArms s)=s:=by rcases s with ⟨d,b,a,c⟩;simp [toArms,fromArms,mul_assoc]
theorem product_to_actual:MeasurePreserving (toArms (G:=G)) (law4 H₀) (law4 H₀):=by
  let step (d:G) (s:G×(G×G)):G×(G×G):=(s.1*d,(s.2.1*(s.1*d),s.2.2*d))
  have fixed (d:G):MeasurePreserving (step d) (H₀.prod (H₀.prod H₀)) (H₀.prod (H₀.prod H₀)):=
    (measurePreserving_mul_right H₀ d).skew_product (g:=fun l (s:G×G)=>(s.1*(l*d),s.2*d))
      (by fun_prop) (Filter.Eventually.of_forall fun l=>
        ((measurePreserving_mul_right H₀ (l*d)).prod (measurePreserving_mul_right H₀ d)).map_eq)
  exact (MeasurePreserving.id H₀).skew_product (g:=step) (by unfold step;fun_prop)
    (Filter.Eventually.of_forall fun d=>(fixed d).map_eq)
theorem actual_to_product:MeasurePreserving (fromArms (G:=G)) (law4 H₀) (law4 H₀):=by
  refine ⟨by unfold fromArms;fun_prop,?_⟩
  have h:Measurable (fromArms (G:=G)):=by unfold fromArms;fun_prop
  have eq:(fromArms (G:=G)) ∘ toArms=id:=funext starts
  calc (law4 H₀).map fromArms=((law4 H₀).map toArms).map fromArms:=congrArg (fun m:Measure (Four G)=>m.map fromArms) (product_to_actual H₀).map_eq.symm
       _=(law4 H₀).map (fromArms ∘ toArms):=Measure.map_map h (product_to_actual H₀).measurable
       _=law4 H₀:=by rw [eq,Measure.map_id]

def orientations (s:G×(G×G)):G×G:=(s.1⁻¹*s.2.1,s.1⁻¹*s.2.2*s.2.1)
theorem independent_frames:MeasurePreserving (orientations (G:=G)) (H₀.prod (H₀.prod H₀)) (H₀.prod H₀):=by
  let pair (x:G) (s:G×G):G×G:=(x⁻¹*s.1,x⁻¹*s.2*s.1)
  have fixed (x:G):MeasurePreserving (pair x) (H₀.prod H₀) (H₀.prod H₀):=
    (measurePreserving_mul_left H₀ x⁻¹).skew_product (g:=fun y (l:G)=>x⁻¹*l*y) (by fun_prop)
      (Filter.Eventually.of_forall fun y=>((measurePreserving_mul_right H₀ y).comp (measurePreserving_mul_left H₀ x⁻¹)).map_eq)
  exact measurePreserving_snd.comp ((MeasurePreserving.id H₀).skew_product (g:=pair) (by unfold pair;fun_prop)
    (Filter.Eventually.of_forall fun x=>(fixed x).map_eq))
#print axioms product_to_actual
#print axioms actual_to_product
#print axioms independent_frames
end LQG.Kinematics.Graph.MeridianHaar
