import LQG.Continuum.EPRLNativeComplementRod
import LQG.Continuum.EPRLNativeOriginalGeometricReadouts

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open Matrix
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

abbrev Lin4:=Matrix (Fin 4) (Fin 4) ℝ
def affineMotion (f:Flag) (dX:Fin 5→Vec):Lin4 :=
  edgeVelocityMatrix dX*nativeNormalMatrix f

theorem actual_motion_on_edges (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (i:Fin 5):affineMotion f dX*ᵥedgeVector f i=dX i := by
  have rev:=mul_eq_one_comm.mp (native_inverse_pair f hf)
  by_cases hi:i=0
  · subst i
    have h0:edgeVector f 0=0:=by
      funext l;fin_cases l <;> simp [edgeVector,EPRLNativeMetricDifferential.castPoint,psub]
    have hN:nativeNormalMatrix f*ᵥdX 0=0:=by
      funext l
      have h:=hInv l.succ 0
      simpa [h0,pair,nativeNormalMatrix,Matrix.mulVec,dotProduct] using h
    have hh:=congrArg (fun z:Vec=>nativeEdgeMatrix f*ᵥz) hN
    rw [Matrix.mulVec_mulVec,rev,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    rw [h0,Matrix.mulVec_zero,hh]
  · obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr hi
    subst i
    have hh:nativeNormalMatrix f*ᵥedgeVector f j.succ=Pi.single j 1 := by
      funext l
      change pair (covector f l.succ) (edgeVector f j.succ)=_
      rw [actual_dual_pair f hf]
      simp [Pi.single_apply,eq_comm]
    rw [affineMotion,←Matrix.mulVec_mulVec,hh,Matrix.mulVec_single_one]
    rfl

theorem actual_motion_on_normals (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (i:Fin 5):D i= -(covector f i ᵥ* affineMotion f dX) := by
  have h:D i ᵥ* nativeEdgeMatrix f= -(covector f i ᵥ* edgeVelocityMatrix dX) := by
    funext l
    change pair (D i) (edgeVector f l.succ)= -pair (covector f i) (dX l.succ)
    linarith [hInv i l.succ]
  have hh:=congrArg (fun z:Vec=>z ᵥ* nativeNormalMatrix f) h
  have rev:=mul_eq_one_comm.mp (native_inverse_pair f hf)
  rw [Matrix.vecMul_vecMul,rev,Matrix.vecMul_one] at hh
  rw [Matrix.neg_vecMul,Matrix.vecMul_vecMul] at hh
  exact hh

theorem actual_det_scale_velocity (f:Flag) (dX:Fin 5→Vec) (c:ℝ):
    scaleVelocity f c dX=c*(affineMotion f dX).trace := by
  unfold scaleVelocity affineMotion
  rw [Matrix.trace_mul_comm]

theorem wedge_motion_jet (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (c:ℝ) (a b:Tet) (i j:Fin 4):
    HasDerivAt (fun t=>geomForm (f:=f) c dX D a b t i j)
      (c*tangentForm (affineMotion f dX) (wedgeEntry (covector f a) (covector f b)) i j) 0 := by
  have h:=actual_geometric_wedge_first_jet f hf c dX D a b i j
  rw [actual_det_scale_velocity] at h
  convert h using 1
  · rfl
  · unfold tangentForm wedgeJet wedgeEntry
    rw [actual_motion_on_normals f hf dX D hInv a,actual_motion_on_normals f hf dX D hInv b]
    simp [Matrix.vecMul,dotProduct,Matrix.trace,Fin.sum_univ_four]
    ring

def movingPrimal (f:Flag) (dX:Fin 5→Vec) (a b:Fin 5) (t:ℝ):Vec :=
  fun l=>edgeVector f b l-edgeVector f a l+t*(dX b l-dX a l)
def movingU (f:Flag) (dX:Fin 5→Vec) (e:Face) (t:ℝ):Vec :=
  movingPrimal f dX (triBase e) (triLeg e) t
def movingV (f:Flag) (dX:Fin 5→Vec) (e:Face) (t:ℝ):Vec :=
  movingPrimal f dX (triBase e) (triLeg' e) t

theorem moving_primal_jet (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (a b:Fin 5) (l:Fin 4):
    HasDerivAt (fun t=>movingPrimal f dX a b t l)
      ((affineMotion f dX *ᵥ (edgeVector f b-edgeVector f a)) l) 0 := by
  rw [Matrix.mulVec_sub,actual_motion_on_edges f hf dX D hInv b,
    actual_motion_on_edges f hf dX D hInv a]
  unfold movingPrimal
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dX b l-dX a l)).const_add (edgeVector f b l-edgeVector f a l)

theorem moving_dual_jet (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (e:Face) (l m:Fin 4):
    HasDerivAt (fun t=>dualWedge (movingU f dX e t) (movingV f dX e t) l m)
      (tangentForm (affineMotion f dX) (dualWedge (triU f e) (triV f e)) l m) 0 := by
  rw [←dualWedge_tangent]
  have hU (i:Fin 4):HasDerivAt (fun t=>movingU f dX e t i) ((affineMotion f dX*ᵥtriU f e) i) 0 :=
    moving_primal_jet f hf dX D hInv (triBase e) (triLeg e) i
  have hV (i:Fin 4):HasDerivAt (fun t=>movingV f dX e t i) ((affineMotion f dX*ᵥtriV f e) i) 0 :=
    moving_primal_jet f hf dX D hInv (triBase e) (triLeg' e) i
  have hu0: movingU f dX e 0=triU f e := by
    funext i;simp [movingU,movingPrimal,triU]
  have hv0: movingV f dX e 0=triV f e := by
    funext i;simp [movingV,movingPrimal,triV]
  have hP (i j:Fin 4):HasDerivAt (fun t=>wedge2 (movingU f dX e t) (movingV f dX e t) i j)
      (wedge2 (affineMotion f dX*ᵥtriU f e) (triV f e) i j+
        wedge2 (triU f e) (affineMotion f dX*ᵥtriV f e) i j) 0 := by
    have h:=((hU i).fun_mul (hV j)).fun_sub ((hU j).fun_mul (hV i))
    convert h using 1 <;> simp [hu0,hv0,wedge2] <;> ring
  fin_cases l <;> fin_cases m <;> simp [dualWedge] <;>
    first | exact hP _ _ | exact (hP _ _).neg.congr_deriv (by ring) | exact hasDerivAt_const _ _

/-- The true determinant-normal wedge tangent agrees with the
oriented primal triangle-edge complementary wedge tangent. This
removes the last independent normal chart from the actual area map. -/
theorem actual_rods_wedge_sameJet (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (c:ℝ) (e:Face):
    ∃ s:ℝ,s^2=1 ∧ ∀ l m,SameJet
      (fun t=>geomForm (f:=f) c dX D e.val.1 e.val.2 t l m)
      (fun t=>c*s*dualWedge (movingU f dX e t) (movingV f dX e t) l m) := by
  obtain ⟨s,hs,hW⟩:=actual_reference_complement f hf e
  refine ⟨s,hs,?_⟩
  intro l m
  have hG:=wedge_motion_jet f hf dX D hInv c e.val.1 e.val.2 l m
  have hP:=(moving_dual_jet f hf dX D hInv e l m).const_mul (c*s)
  refine same_jet_of_deriv ?_ ?_ hP
  · have hu0: movingU f dX e 0=triU f e := by funext i;simp [movingU,movingPrimal,triU]
    have hv0: movingV f dX e 0=triV f e := by funext i;simp [movingV,movingPrimal,triV]
    have hn0 (a:Tet):affineNormal f D a 0=covector f a:=by funext k;simp [affineNormal]
    unfold geomForm
    rw [geometricScale_zero f hf,hn0,hn0,hu0,hv0,hW l m]
    ring
  · apply hG.congr_deriv
    unfold tangentForm
    simp only [Fin.sum_univ_four]
    simp only [hW]
    ring

theorem bivGram_common_scale (p q:Fin 4→Fin 4→ℝ) (k:ℝ):
    bivGram (fun i j=>k*p i j) (fun i j=>k*q i j)=k^2*bivGram p q := by
  simp [bivGram,Fin.sum_univ_four]
  ring

/-- Squared physical spin area has the true local triangle squared
Gram derivative with one fixed calibrated scalar. -/
theorem actual_rods_area_squared_jet (f:Flag) (hf:f∈nativeFlags) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (c:ℝ) (e:Face):
    SameJet (geomGram (f:=f) c dX D e.val.1 e.val.2 e.val.2)
      (fun t=>c^2*(46656:ℝ)^2*primalGram (movingU f dX e t) (movingV f dX e t)/4) := by
  obtain ⟨s,hs,hP⟩:=actual_rods_wedge_sameJet f hf dX D hInv c e
  have h:=bivGram_jet hP hP
  have he:(fun t=>bivGram
    (fun l m=>c*s*dualWedge (movingU f dX e t) (movingV f dX e t) l m)
    (fun l m=>c*s*dualWedge (movingU f dX e t) (movingV f dX e t) l m))=
    fun t=>c^2*(46656:ℝ)^2*primalGram (movingU f dX e t) (movingV f dX e t)/4 := by
    funext t
    calc
      _ = (c*s)^2*bivGram (dualWedge (movingU f dX e t) (movingV f dX e t))
        (dualWedge (movingU f dX e t) (movingV f dX e t)) :=
          bivGram_common_scale _ _ _
      _ = _ := by rw [complementary_area_norm,mul_pow,hs];ring
  rw [he] at h
  exact h


def rodNormSq (u:Vec):ℝ :=
  ∑ i:Fin 4,(![-1/4,256/81,256/81,256/81] : Fin 4→ℝ) i*u i*u i

theorem primalGram_heron (u v:Vec):
    primalGram u v=EPRLNativeAreaJacobian.heronRad (rodNormSq u) (rodNormSq v) (rodNormSq (v-u))/4 := by
  simp [primalGram,rodNormSq,EPRLNativeAreaJacobian.heronRad,Fin.sum_univ_four]
  ring

def rodArea (f:Flag) (dX:Fin 5→Vec) (e:Face) (t:ℝ):ℝ :=
  Real.sqrt (primalGram (movingU f dX e t) (movingV f dX e t)/4)

theorem rodArea_heron (f:Flag) (dX:Fin 5→Vec) (e:Face) (t:ℝ):
    rodArea f dX e t=EPRLNativeAreaJacobian.heronArea
      (rodNormSq (movingU f dX e t)) (rodNormSq (movingV f dX e t))
      (rodNormSq (movingV f dX e t-movingU f dX e t)) := by
  rw [rodArea,primalGram_heron,EPRLNativeAreaJacobian.heronArea]
  rw [show EPRLNativeAreaJacobian.heronRad (rodNormSq (movingU f dX e t))
    (rodNormSq (movingV f dX e t)) (rodNormSq (movingV f dX e t-movingU f dX e t))/4/4 =
    EPRLNativeAreaJacobian.heronRad (rodNormSq (movingU f dX e t))
    (rodNormSq (movingV f dX e t)) (rodNormSq (movingV f dX e t-movingU f dX e t))/16 by ring,
    Real.sqrt_div' _ (by norm_num:0≤(16:ℝ)),show Real.sqrt (16:ℝ)=4 by rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]

theorem physical_rod_base (f:Flag) (hf:f∈nativeFlags) (dX:Fin 5→Vec) (e:Face):
    primalGram (movingU f dX e 0) (movingV f dX e 0)/4=(physicalArea f e.val.1 e.val.2)^2 := by
  let p:=pointChartI f.vs[basepoint e]!
  let u:=psub (pointChartI f.vs[legpoint e]!) p
  let v:=psub (pointChartI f.vs[legpoint' e]!) p
  have hu: movingU f dX e 0=fun i=>(pointI u i:ℝ):=by
    funext i
    change movingU f dX e 0 i=(triU_I f e i:ℝ)
    simpa [movingU,movingPrimal,triU] using (triU_cast f e i).symm
  have hv: movingV f dX e 0=fun i=>(pointI v i:ℝ):=by
    funext i
    change movingV f dX e 0 i=(triV_I f e i:ℝ)
    simpa [movingV,movingPrimal,triV] using (triV_cast f e i).symm
  have hH:physicalTriGram f e.val.1.val e.val.2.val =
      dotI u (metricI u)*dotI v (metricI v)-(dotI u (metricI v))^2 := rfl
  have hpos:0<(physicalTriGram f e.val.1.val e.val.2.val:ℝ) := by
    exact_mod_cast (native_pair_data f hf e.val.1 e.val.2 e.property).1
  rw [physicalArea,div_pow,Real.sq_sqrt hpos.le,hu,hv,hH]
  simp [primalGram,pointI,dotI,metricI,Fin.sum_univ_four]
  push_cast
  ring

/-- Calibration is forced by the exact physical base area, not by
independent assignment of a scale. Every true original readout area
has the same first jet as the actual three edge squared Heron area. -/
theorem actual_geometric_Heron_jet {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b))
    (e:Face):SameJet (rodArea f dX e) (V.spin e) := by
  have h0:=hArea e.val.1 e.val.2 e.property.ne
  have hS:faceSpin V e.val.1 e.val.2=V.spin e:=by
    funext t;simp [faceSpin,e.property]
  rw [hS] at h0
  have hR:=physical_rod_base f hf dX e
  have hP:=actual_rods_area_squared_jet f hf dX D hInv c e
  have hpos:0<(V.spin e 0)^2:=sq_pos_of_pos (V.spin_positive e)
  have hBase:primalGram (movingU f dX e 0) (movingV f dX e 0)/4=(V.spin e 0)^2 := by
    simpa [V.spin0] using hR
  have hGpos:0<geomGram (f:=f) c dX D e.val.1 e.val.2 e.val.2 0 := by
    have hh:=h0.1
    unfold geomArea at hh
    exact Real.sqrt_pos.mp (hh.symm ▸ V.spin_positive e)
  have hGsq:geomGram (f:=f) c dX D e.val.1 e.val.2 e.val.2 0=(V.spin e 0)^2 := by
    have hh:=congrArg (fun x:ℝ=>x^2) h0.1
    simpa [geomArea,Real.sq_sqrt hGpos.le] using hh
  have hc: c^2*(46656:ℝ)^2=1 := by
    have hh:=hP.1
    rw [hGsq] at hh
    have hMul:c^2*(46656:ℝ)^2*((V.spin e 0)^2)=(V.spin e 0)^2 := by
      calc
        _ = c^2*(46656:ℝ)^2*(primalGram (movingU f dX e 0) (movingV f dX e 0)/4) := by rw [hBase]
        _ = (V.spin e 0)^2 := by dsimp only at hh;linear_combination -hh
    exact mul_right_cancel₀ hpos.ne' (by simpa using hMul)
  have hEq:(fun t=>c^2*(46656:ℝ)^2*primalGram (movingU f dX e t) (movingV f dX e t)/4)=
    fun t=>primalGram (movingU f dX e t) (movingV f dX e t)/4 := by
      funext t;rw [hc,one_mul]
  rw [hEq] at hP
  have hSqrt := hP.sqrt (hBase.symm ▸ hpos)
  exact hSqrt.symm.trans h0

#print axioms actual_geometric_Heron_jet
#print axioms primalGram_heron
#print axioms actual_motion_on_edges
#print axioms actual_motion_on_normals
#print axioms actual_rods_wedge_sameJet
#print axioms actual_rods_area_squared_jet
end
end LQG.Continuum.EPRLNativeFluxGramReadout
