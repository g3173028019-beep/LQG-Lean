import LQG.Continuum.HanOrderedSquare
import LQG.Continuum.HanNoncompactReanchoring
/-! The normalized signed partition is genuinely invariant under a
cyclic permutation of all FOUR spacetime axes, including the distinguished
gauge-fixed original half-edge. This is not a symmetry of an independent-
plaquette approximation. -/
noncomputable section
open Finset Matrix MeasureTheory
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket HanReflect
def turnAxis:Axis≃Axis:=Equiv.ofBijective ![1,2,3,0] (by decide)
def turnHalf:Half≃Half:=Equiv.ofBijective ![2,3,4,5,6,7,0,1] (by decide)
def turnPlane:Plane≃Plane:=Equiv.ofBijective ![3,4,0,5,1,2] (by decide)
theorem turn_slot (a:Axis)(b:Bool):turnHalf (half a b)=half (turnAxis a) b:=by decide +revert
theorem turn_pair (d:Plane):
 (turnAxis (firstAxis d)=firstAxis (turnPlane d) ∧ turnAxis (secondAxis d)=secondAxis (turnPlane d)) ∨
 (turnAxis (firstAxis d)=secondAxis (turnPlane d) ∧ turnAxis (secondAxis d)=firstAxis (turnPlane d)):=by decide +revert
theorem reanchored_wedge (g:ℝ)(n:ℕ)(X:CubeStar.Config)(a b:Half)(σ:Half≃Half):
 matAt g n (repin σ X) a b=matAt g n X (σ a) (σ b):=by
  unfold matAt;simp only [repin_at,_root_.mul_inv_rev,inv_inv,_root_.mul_assoc,mul_inv_cancel_left]
variable {V W:Type*}[Fintype V][Fintype W][AddCommGroup V][AddCommGroup W]
def turnField (X:CubeStar.Field V):CubeStar.Field V:=fun v=>repin turnHalf (X v)
theorem turn_field_law:MeasurePreserving (turnField (V:=V)) (siteMeasure V) (siteMeasure V):=
 measurePreserving_pi (fun _:V=>starHaar) (fun _:V=>starHaar) (fun _=>repin_law turnHalf)
theorem turned_rows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V):
 rows (δ∘turnAxis) g v d (turnField X)=rows δ g v (turnPlane d) X:=by
  funext i
  rw [physical_ordered,physical_ordered]
  have eq (a b:Axis):orderedRead (δ∘turnAxis) g v a b (turnField X) i=orderedRead δ g v (turnAxis a) (turnAxis b) X i:=by
    simp only [orderedRead,turnField,reanchored_wedge,turn_slot,Function.comp_apply]
  rw [eq]
  rcases turn_pair d with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,ordered_symmetric]
theorem turn_amplitude (δ:Axis→V)(m:ℕ)(l g:ℝ)(X:CubeStar.Field V):
 fullModel (δ∘turnAxis) (3*m+1) l g (turnField X)=fullModel δ (3*m+1) l g X:=by
  unfold fullModel microModel;simp_rw [rows_average,turned_rows]
  apply Finset.prod_congr rfl;intro v _
  exact Equiv.prod_comp turnPlane (fun d:Plane=>(HanFace.mean l (3*m+1) (realPacket (rows δ g v d X)):ℂ))
def frameBox (δ:Axis→V)(m:ℕ)(l g:ℝ):ℂ:=∫X,fullModel δ (3*m+1) l g X ∂siteMeasure V
theorem turn_signed (δ:Axis→V)(m:ℕ)(l g:ℝ):frameBox (δ∘turnAxis) m l g=frameBox δ m l g:=by
  have P:=turn_field_law (V:=V)
  have I:=integral_map P.measurable.aemeasurable ((full_measurable (δ∘turnAxis) (3*m+1) l g).aestronglyMeasurable (μ:=Measure.map turnField (siteMeasure V)))
  rw [P.map_eq] at I
  exact I.trans (integral_congr_ae (Filter.Eventually.of_forall (turn_amplitude δ m l g)))
theorem relabel_signed (e:V≃+W)(δ:Axis→V)(d:Axis→W)(ed:∀a,e (δ a)=d a)(m:ℕ)(l g:ℝ):
 frameBox δ m l g=frameBox d m l g:=by
  let F:=fun X:CubeStar.Field W=>fun v:V=>X (e v)
  let E:=MeasurableEquiv.piCongrLeft (fun _:V=>CubeStar.Config) e.toEquiv.symm
  have P:MeasurePreserving F (siteMeasure W) (siteMeasure V):=by
    have h:=measurePreserving_piCongrLeft (fun _:V=>starHaar) e.toEquiv.symm
    have eq:E=F:=by funext X i;change Equiv.piCongrLeft (fun _:V=>CubeStar.Config) e.toEquiv.symm X i=_;rw [Equiv.piCongrLeft_apply_eq_cast];rfl
    rwa [←eq]
  have r(v:V)(j:Plane)(X:CubeStar.Field W):rows δ g v j (F X)=rows d g (e v) j X:=by
    funext i;rw [physical_ordered,physical_ordered];simp only [orderedRead,F,map_add,ed]
  have amp(X:CubeStar.Field W):fullModel δ (3*m+1) l g (F X)=fullModel d (3*m+1) l g X:=by
    unfold fullModel microModel;simp_rw [rows_average,r];exact Equiv.prod_comp e.toEquiv (fun w:W=>∏j:Plane,(HanFace.mean l (3*m+1) (realPacket (rows d g w j X)):ℂ))
  have I:=integral_map P.measurable.aemeasurable ((full_measurable δ (3*m+1) l g).aestronglyMeasurable (μ:=Measure.map F (siteMeasure W)))
  rw [P.map_eq] at I
  exact I.trans (integral_congr_ae (Filter.Eventually.of_forall amp))
#print axioms turn_signed
#print axioms relabel_signed
end LQG.Continuum.HanBulk

