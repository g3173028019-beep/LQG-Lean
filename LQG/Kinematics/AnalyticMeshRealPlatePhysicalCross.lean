import LQG.Kinematics.AnalyticMeshRealCommonSubarcs
/-! Pinned continuum statement for a single fixed square. Cell centers or
boundary coincidences across scales are immaterial: a coarse face is
rewritten on the actual common subdivision before the mixing integral.
The same continuum AL sample is used throughout. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Common
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open CommonGrid (Box Edge word pieces cell)
open SpatialPW (travel_code travel_cont)
open GeneralAnalyticAL (quat_injective)
open WilsonMatrix.HiddenLink (quaternion)
open Noise (raw raw_cont)
private theorem read_hor (A:Arc Three→SU2){h:ℝ}(hp:0<h)(i j m:ℕ):
 ((strip false (((i*m:ℕ):ℝ)*h) (((j*m:ℕ):ℝ)*h) hp m).map A).prod=
 travel (fun e=>A (unitEdge hp e)) (CommonGrid.flag true (CommonGrid.hor (i*m) (j*m) m)):=by
 unfold strip travel CommonGrid.hor CommonGrid.flag
 simp only [List.map_map];apply congrArg List.prod;apply List.map_congr_left;intro a _
 dsimp [Function.comp_def,unitEdge,segmentArc,xy,vertical,shiftX,shiftY]
 apply congrArg A;apply ext_arc;funext u;ext <;> dsimp [Tiny.coord,xyz,shiftX,shiftY] <;> push_cast <;> ring
private theorem read_ver (A:Arc Three→SU2){h:ℝ}(hp:0<h)(i j m:ℕ):
 ((strip true (((i*m:ℕ):ℝ)*h) (((j*m:ℕ):ℝ)*h) hp m).map A).prod=
 travel (fun e=>A (unitEdge hp e)) (CommonGrid.flag true (CommonGrid.ver (i*m) (j*m) m)):=by
 unfold strip travel CommonGrid.ver CommonGrid.flag
 simp only [List.map_map];apply congrArg List.prod;apply List.map_congr_left;intro a _
 dsimp [Function.comp_def,unitEdge,segmentArc,xy,vertical,shiftX,shiftY]
 apply congrArg A;apply ext_arc;funext u;ext <;> dsimp [Tiny.coord,xyz,shiftX,shiftY] <;> push_cast <;> ring
theorem coarse_edge {n:ℕ}{h:ℝ}(hp:0<h)(k:ℕ)(e:Grid.Edges n):
 ∀ᵐ A ∂law,A (arc (h:=((k:ℝ)+1)*h) (by positivity) e)=travel (fun z=>A (unitEdge hp z)) (pieces (k+1) e):=by
 cases e with
 | inl p=>
   rcases p with ⟨i,j⟩
   let X:=((i.val*(k+1):ℕ):ℝ)*h;let Y:=((j.val*(k+1):ℕ):ℝ)*h
   filter_upwards [ae_strip false X Y hp k] with A eq
   have same:arc (n:=n) (h:=((k:ℝ)+1)*h) (by positivity) (Grid.H i j)=segmentArc false X Y (d:=((k:ℝ)+1)*h) (by positivity):=by
     rw [realized];apply ext_arc;funext t;ext <;> dsimp [unitEdge,Grid.H,label,vertical,xy,segmentArc,Tiny.coord,xyz,shiftX,shiftY,X,Y] <;> push_cast <;> ring
   rw [same,eq];exact read_hor A hp i.val j.val (k+1)
 | inr p=>
   rcases p with ⟨i,j⟩
   let X:=((i.val*(k+1):ℕ):ℝ)*h;let Y:=((j.val*(k+1):ℕ):ℝ)*h
   filter_upwards [ae_strip true X Y hp k] with A eq
   have same:arc (n:=n) (h:=((k:ℝ)+1)*h) (by positivity) (Grid.Vt i j)=segmentArc true X Y (d:=((k:ℝ)+1)*h) (by positivity):=by
     rw [realized];apply ext_arc;funext t;ext <;> dsimp [unitEdge,Grid.Vt,label,vertical,xy,segmentArc,Tiny.coord,xyz,shiftX,shiftY,X,Y] <;> push_cast <;> ring
   rw [same,eq];exact read_ver A hp i.val j.val (k+1)
theorem coarse_face {n:ℕ}{h:ℝ}(hp:0<h)(k:ℕ)(f:Grid.Faces n):
 ∀ᵐ A ∂law,loops (h:=((k:ℝ)+1)*h) (by positivity) A f=
 travel (fun z=>A (unitEdge hp z)) (word (cell (k+1) (by omega) f)):=by
 have ev:=ae_all_iff.mpr (fun e:Grid.Edges n=>coarse_edge hp k e)
 filter_upwards [ev] with A links;apply quat_injective
 rw [loops,travel_code,FaceElimination.walked,travel_code]
 have eq:(quaternion∘fun e:Grid.Edges n=>A (arc (h:=((k:ℝ)+1)*h) (by positivity) e))=
   (fun e=>evalWord (fun z=>quaternion (A (unitEdge hp z))) (pieces (k+1) e)):=by funext e;change quaternion _=_;rw [links e,travel_code];rfl
 rw [eq];exact CommonGrid.refined _ _ _ _
theorem physical_cross {k l:ℕ}(ne:k≠l)(f:Grid.Faces (k+1))(g:Grid.Faces (l+1)):
 (∫A,raw (unit_mesh k A f)*raw (unit_mesh l A g) ∂law)=0:=by
 let h:ℝ:=pitch k*pitch l;have hp:0<h:=mul_pos (pitch_pos k) (pitch_pos l)
 have ek:((l:ℝ)+1)*h=pitch k:=by dsimp [h,pitch];field_simp <;> ring
 have el:((k:ℝ)+1)*h=pitch l:=by dsimp [h,pitch];field_simp <;> ring
 let S:=cell (l+1) (by omega) f;let T:=cell (k+1) (by omega) g
 let P:=Noise.pool S T;let read:=fun A:Arc Three→SU2=>fun i:P=>A (unitEdge hp i.val)
 have input:MeasurePreserving read law (graphHaar P):=FaceLaw.arcs_product _ (fun d=>apart hp (fun e=>d (Subtype.ext e)))
 have stays (A:Arc Three→SU2)(u:Box)(supported:∀i∈(word u).map Prod.fst,i∈P):
   Noise.rawBank u (read A)=raw (travel (fun z=>A (unitEdge hp z)) (word u)):=by
   apply congrArg raw;apply quat_injective;rw [travel_code,travel_code];apply word_congr;intro z hz;simp [Noise.bank,read,supported z hz]
 have one:=coarse_face hp l f;have two:=coarse_face hp k g;rw [ek] at one;rw [el] at two
 let F:=fun a:P→SU2=>Noise.rawBank S a*Noise.rawBank T a
 have equal:(fun A=>raw (unit_mesh k A f)*raw (unit_mesh l A g))=ᵐ[law](F∘read):=by
   filter_upwards [one,two] with A a b
   change raw (loops _ A f)*raw (loops _ A g)=Noise.rawBank S (read A)*Noise.rawBank T (read A)
   rw [a,b,stays A S (fun i h=>by simpa [P,Noise.pool,List.map_append] using Or.inl (b:=i∈(word T).map Prod.fst) h),
     stays A T (fun i h=>by simpa [P,Noise.pool,List.map_append] using Or.inr (a:=i∈(word S).map Prod.fst) h)]
 have c:Continuous F:=((raw_cont.comp ((travel_cont _).comp (Noise.bank_cont P))).mul (raw_cont.comp ((travel_cont _).comp (Noise.bank_cont P))))
 rw [integral_congr_ae equal,input.integral_comp c.aestronglyMeasurable]
 exact Noise.cross_zero (s:=S)(t:=T) (by change l+1≠k+1;omega)
#print axioms coarse_face
#print axioms physical_cross
end LQG.Kinematics.Graph.ManifoldAL.Plate.Common
