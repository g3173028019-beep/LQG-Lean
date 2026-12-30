import LQG.Canonical.HolstLapse
import LQG.Canonical.CartanBianchi

/-! Shift variation of the tetrad time leg. All curves appearing in the
Legendre, lapse and shift calculations vary the same local four-form. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

theorem shift_time_leg (u : V) (r p : V3) (s α : ℝ) (F : Bivector) :
    coupled α (u+s • spatialLeg r) (spatialLeg p) F =coupled α u (spatialLeg p) F+
      s*((r ⨯₃ p) ⬝ᵥ (F.1+α • F.2)) := by
  have b : twoLeg (u+s • spatialLeg r) (spatialLeg p)=twoLeg u (spatialLeg p)+(0,-(s • (r ⨯₃ p))) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      norm_num [twoLeg,toSpace,spatialLeg,cross_apply,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [coupled_components,coupled_components,b]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,add_dotProduct,smul_dotProduct,smul_eq_mul,neg_dotProduct,
    dotProduct_add,dotProduct_smul]; ring

theorem shift_faces (p : FiberForm) (F : FiberTwo) (hs : ∀ a b,F a b= -F b a) (k : Coord) :
    (p k ⨯₃ p 0) ⬝ᵥ F 1 2 - (p k ⨯₃ p 1) ⬝ᵥ F 0 2 + (p k ⨯₃ p 2) ⬝ᵥ F 0 1 =
      -vectorComponent (fiberFlux p) F k := by
  have hd (i : Coord) : F i i=0 := by
    funext j; have h:=congrFun (hs i i) j; change F i i j= -F i i j at h; change F i i j=0; linarith
  have c10:= (cross_anticomm (p 0) (p 1)).symm
  have c21:= (cross_anticomm (p 1) (p 2)).symm
  have c02:= (cross_anticomm (p 2) (p 0)).symm
  have h10:=hs 1 0; have h20:=hs 2 0; have h21:=hs 2 1
  let S (j : Coord) : Prop := (p j ⨯₃ p 0) ⬝ᵥ F 1 2 - (p j ⨯₃ p 1) ⬝ᵥ F 0 2 + (p j ⨯₃ p 2) ⬝ᵥ F 0 1 =
      -vectorComponent (fiberFlux p) F j
  have all : S 0 ∧ S 1 ∧ S 2 := by
    refine ⟨?_,?_,?_⟩ <;> dsimp only [S] <;>
      simp only [vectorComponent,Fin.sum_univ_three,fiberFlux,cons_val,hd,c10,c02,c21,h10,h20,h21,
        cross_self,dotProduct_zero,zero_dotProduct,neg_dotProduct,dotProduct_neg] <;> ring
  fin_cases k
  · exact all.1
  · exact all.2.1
  · exact all.2.2

def shiftShape (α : ℝ) (Γ K : Form1) (x : V3) (a b : Coord) :=
  covCurl Γ K x a b + α • shapeF Γ K x a b

theorem shift_shape_skew (α : ℝ) (Γ K : Form1) (x : V3) (a b : Coord) :
    shiftShape α Γ K x a b= -shiftShape α Γ K x b a := by
  rw [shiftShape,shiftShape,shape_skew Γ K x a b,curl_skew Γ K x a b,smul_neg,neg_add]

theorem shift_affine (W : Conn) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (α s : ℝ) (k : Coord)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x)) :
    actionValue α (timeGauge (u+s • spatialLeg (p k)) p) W (slice t x) =
      actionValue α (timeGauge u p) W (slice t x) - s*vectorComponent (fiberFlux p)
        (shiftShape α (intrinsicSlice W t) (extrinsicSlice W t) x) k := by
  let Γ:=intrinsicSlice W t
  let K:=extrinsicSlice W t
  let y:=slice t x
  have cur (a b : Coord) : pack (curv W a.succ b.succ y)=(covCurl Γ K x a b,shapeF Γ K x a b) := space_curvature W t x a b hw hs
  have c12 : pack (curv W 2 3 y)=(covCurl Γ K x 1 2,shapeF Γ K x 1 2):=cur 1 2
  have c02 : pack (curv W 1 3 y)=(covCurl Γ K x 0 2,shapeF Γ K x 0 2):=cur 0 2
  have c01 : pack (curv W 1 2 y)=(covCurl Γ K x 0 1,shapeF Γ K x 0 1):=cur 0 1
  have f:=shift_faces p (shiftShape α Γ K x) (shift_shape_skew α Γ K x) k
  dsimp only [shiftShape] at f
  change fourDensity α (timeGauge (u+s • spatialLeg (p k)) p) (fun a b=>pack (curv W a b y))=
    fourDensity α (timeGauge u p) (fun a b=>pack (curv W a b y))-s*vectorComponent (fiberFlux p) (shiftShape α Γ K x) k
  simp only [fourDensity,timeGauge,cons_val,c12,c02,c01,shift_time_leg]
  linear_combination s*f

theorem shift_jet (W : Conn) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (α : ℝ) (k : Coord)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x)) :
    HasDerivAt (fun s : ℝ=>actionValue α (timeGauge (u+s • spatialLeg (p k)) p) W (slice t x))
       (-vectorComponent (fiberFlux p) (shiftShape α (intrinsicSlice W t) (extrinsicSlice W t) x) k) 0 := by
  simp_rw [fun s=>shift_affine W t x u p α s k hw hs]
  simpa using (hasDerivAt_const (0:ℝ) (actionValue α (timeGauge u p) W (slice t x))).fun_sub
    ((hasDerivAt_id (0:ℝ)).mul_const (vectorComponent (fiberFlux p) (shiftShape α (intrinsicSlice W t) (extrinsicSlice W t) x) k))

#print axioms shift_jet
end
end LQG.Canonical.Cartan4
