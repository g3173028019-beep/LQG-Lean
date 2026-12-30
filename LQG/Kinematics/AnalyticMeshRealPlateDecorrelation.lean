import LQG.Kinematics.AnalyticMeshAcrossScales
import LQG.Kinematics.AnalyticMeshRealPlateCharacteristic
/-! Cross-scale cancellation on a common genuine independent edge bank.
The integration variable flipped by the center is a single actual edge;
loops do not need to be disjoint and the same joint connection occurs
in both readings. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.FaceElimination
open CommonGrid (Box Edge word)
open SpatialPW (travel_cont travel_code)
open WilsonMatrix.HiddenLink (quaternion spin_mul)
open PetalOrientation.WilsonReference.Fund (minusOne tr)
attribute [local instance] Classical.decEq
def pool (s t:Box):Finset Edge:=((word s++word t).map Prod.fst).toFinset
def bank {P:Finset Edge}(left:P→SU2)(e:Edge):SU2:=if h:e∈P then left ⟨e,h⟩ else 1
theorem bank_cont (P:Finset Edge):Continuous (bank (P:=P)):=by
 apply continuous_pi;intro i;by_cases h:i∈P
 · simpa [bank,h] using (continuous_apply (⟨i,h⟩:P):Continuous (fun x:P→SU2=>x ⟨i,h⟩))
 · simpa [bank,h] using (continuous_const:Continuous (fun _:P→SU2=>(1:SU2)))
def rawBank {P:Finset Edge}(s:Box)(a:P→SU2):ℝ:=raw (travel (bank a) (word s))
theorem codes {P:Finset Edge}(s:Box)(a:P→SU2):rawBank s a=tr (evalWord (quaternion∘bank a) (word s)):=by
 change tr (quaternion (travel _ _))=_;rw [travel_code]
theorem cross_zero {s t:Box}(unequal:s.w≠t.w):
 (∫p:pool s t→SU2,rawBank s p*rawBank t p ∂graphHaar (pool s t))=0:=by
 obtain ⟨c,first,safe,absent⟩:=CommonGrid.exposedPair s t unequal
 let P:=pool s t
 have ip:c.pivot∈P:=by have v:=c.has_pivot;rw [first] at v;exact List.mem_toFinset.mpr (by simpa [List.map_append] using (List.mem_append_left ((word t).map Prod.fst) v))
 let center:=(fun p:P→SU2=>fun i:P=>if i.val=c.pivot then turn*p i else p i)
 have one (i:P):MeasurePreserving (fun q:SU2=>if i.val=c.pivot then turn*q else q) H H:=by
   by_cases h:i.val=c.pivot
   · simpa [h] using measurePreserving_mul_left H turn
   · simpa [h] using MeasurePreserving.id H
 have mp:MeasurePreserving center (graphHaar P) (graphHaar P):=measurePreserving_pi (fun _:P=>H) (fun _=>H) one
 have eo (a:P→SU2):quaternion∘bank (center a)=CenterTest.flip c.pivot (quaternion∘bank a):=by
   funext i;by_cases q:i=c.pivot
   · subst i;change quaternion (bank (center a) c.pivot)=_
     simp only [bank,dif_pos ip,center,if_pos rfl,spin_mul,CenterTest.flip,here,Function.comp_apply]
     rw [show quaternion turn=minusOne from Subtype.ext (WilsonMatrix.fromUnit_code ..)]
   · rw [CenterTest.flip,there _ _ q];by_cases h:i∈P <;> simp [bank,center,h,q]
 let F:=fun a:P→SU2=>rawBank s a*rawBank t a
 have cF:Continuous F:=((raw_cont.comp ((travel_cont _).comp (bank_cont P))).mul (raw_cont.comp ((travel_cont _).comp (bank_cont P))))
 have neg (a:P→SU2):F (center a)= -F a:=by
   dsimp only [F];simp only [codes,eo,←first]
   exact CenterTest.mixed_odd c safe (word t) absent (quaternion∘bank a)
 have same:=mp.integral_comp cF.aestronglyMeasurable
 change (∫a,F (center a) ∂graphHaar P)=(∫a,F a ∂graphHaar P) at same
 simp_rw [neg] at same;rw [integral_neg] at same;change (∫a,F a ∂graphHaar P)=0;linarith
#print axioms cross_zero
end LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
