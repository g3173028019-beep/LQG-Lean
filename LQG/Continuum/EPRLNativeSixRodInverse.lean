import LQG.Continuum.EPRLNativeTetraSeam

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open Filter Matrix
open scoped BigOperators Matrix Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

theorem SameJet.add {F G H K:ℝ→ℝ} (h:SameJet F G) (h':SameJet H K):
    SameJet (fun t=>F t+H t) (fun t=>G t+K t) :=
  same_jet_of_deriv (by rw [h.1,h'.1]) (h.first.fun_add h'.first) (h.2.2.hasDerivAt.fun_add h'.2.2.hasDerivAt)

theorem SameJet.sub {F G H K:ℝ→ℝ} (h:SameJet F G) (h':SameJet H K):
    SameJet (fun t=>F t-H t) (fun t=>G t-K t) :=
  same_jet_of_deriv (by rw [h.1,h'.1]) (h.first.fun_sub h'.first) (h.2.2.hasDerivAt.fun_sub h'.2.2.hasDerivAt)

theorem SameJet.sq {F G:ℝ→ℝ} (h:SameJet F G):
    SameJet (fun t=>F t^2) (fun t=>G t^2) := by simpa only [pow_two] using h.mul h

theorem SameJet.detJet {G H:ℝ→Fin 4→Fin 4→ℝ}
    (h:∀ i j,SameJet (fun t=>G t i j) (fun t=>H t i j)):
    SameJet (fun t=>measuredDet (G t)) (fun t=>measuredDet (H t)) :=
  (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub (h 1 2).sq)).sub
    ((h 0 1).mul (((h 0 1).mul (h 2 2)).sub ((h 0 2).mul (h 1 2))))).add
      ((h 0 2).mul (((h 0 1).mul (h 1 2)).sub ((h 1 1).mul (h 0 2))))

theorem SameJet.pairMinorJet {G H:ℝ→Fin 4→Fin 4→ℝ}
    (h:∀ i j,SameJet (fun t=>G t i j) (fun t=>H t i j)) (i j:Fin 4):
    SameJet (fun t=>pairMinor (G t) i j) (fun t=>pairMinor (H t) i j) :=
  ((h i i).mul (h j j)).sub (h i j).sq

theorem SameJet.inverseRodJet {G H:ℝ→Fin 4→Fin 4→ℝ}
    (h:∀ i j,SameJet (fun t=>G t i j) (fun t=>H t i j))
    (hp:0<measuredDet (H 0)) (k:Fin 6):
    SameJet (fun t=>inverseRod (G t) k) (fun t=>inverseRod (H t) k) :=
  ((SameJet.pairMinorJet h (sharedRodFaces k).1 (sharedRodFaces k).2).const_mul 2).div
    ((SameJet.detJet h).sqrt hp) (Real.sqrt_pos.2 hp).ne'

def tetEdgeI (f:Flag) (a:Tet) (i:Fin 3):Point :=
  psub (pointChartI f.vs[(tetVertex a i.succ).val]!) (pointChartI f.vs[(tetVertex a 0).val]!)
def gramI (f:Flag) (a:Tet) (i j:Fin 3):Int :=
  dotI (tetEdgeI f a i) (metricI (tetEdgeI f a j))
def detI (f:Flag) (a:Tet):Int :=
  let x:=gramI f a 0 0
  let y:=gramI f a 1 1
  let z:=gramI f a 2 2
  let p:=gramI f a 0 1
  let q:=gramI f a 0 2
  let r:=gramI f a 1 2
  x*(y*z-r^2)-p*(p*z-q*r)+q*(p*r-q*y)

theorem tet_spacelike_certificate :
    nativeFlags.all (fun f=>(List.finRange 5).all fun a=>decide (0<detI f a))=true := by decide +kernel

def metricDetCurve (f:Flag) (dX:Fin 5→Vec) (a:Tet) (t:ℝ):ℝ :=
  let g:=tetMetric f dX a t
  metricDet (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)

theorem native_tet_metric_pos (f:Flag) (hf:f∈nativeFlags) (dX:Fin 5→Vec) (a:Tet):
    0<metricDetCurve f dX a 0 := by
  have hI:0<detI f a := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp tet_spacelike_certificate f hf) a (by simp))
  have edge0 (i:Fin 3):
      movingPrimal f dX (tetVertex a 0) (tetVertex a i.succ) 0 =
        (fun l=>(pointI (tetEdgeI f a i) l:ℝ)) := by
    funext l
    simpa [movingPrimal,tetEdgeI] using (edge_diff_point f (tetVertex a i.succ) (tetVertex a 0) l).symm
  have g0 (i j:Fin 3):
      metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a i.succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a j.succ) 0)=(gramI f a i j:ℝ)/324 := by
    rw [edge0,edge0]
    simp [metricInner,pointI,gramI,dotI,metricI,Fin.sum_univ_four]
    push_cast
    ring
  have hEq:metricDetCurve f dX a 0=(detI f a:ℝ)/324^3 := by
    unfold metricDetCurve tetMetric
    dsimp only
    change metricDet (metricInner (tetU f dX a 0) (tetU f dX a 0))
      (metricInner (tetV f dX a 0) (tetV f dX a 0))
      (metricInner (tetW f dX a 0) (tetW f dX a 0))
      (metricInner (tetU f dX a 0) (tetV f dX a 0))
      (metricInner (tetU f dX a 0) (tetW f dX a 0))
      (metricInner (tetV f dX a 0) (tetW f dX a 0))=_
    change metricDet
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (0:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (0:Fin 3).succ) 0))
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (1:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (1:Fin 3).succ) 0))
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (2:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (2:Fin 3).succ) 0))
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (0:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (1:Fin 3).succ) 0))
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (0:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (2:Fin 3).succ) 0))
      (metricInner (movingPrimal f dX (tetVertex a 0) (tetVertex a (1:Fin 3).succ) 0)
        (movingPrimal f dX (tetVertex a 0) (tetVertex a (2:Fin 3).succ) 0))=_
    simp_rw [g0]
    unfold metricDet detI
    push_cast
    ring
  rw [hEq]
  positivity

theorem metricDetCurve_continuous (f:Flag) (dX:Fin 5→Vec) (a:Tet):
    Continuous (metricDetCurve f dX a) := by
  unfold metricDetCurve tetMetric
  change Continuous (fun t=>metricDet
    (metricInner (tetU f dX a t) (tetU f dX a t))
    (metricInner (tetV f dX a t) (tetV f dX a t))
    (metricInner (tetW f dX a t) (tetW f dX a t))
    (metricInner (tetU f dX a t) (tetV f dX a t))
    (metricInner (tetU f dX a t) (tetW f dX a t))
    (metricInner (tetV f dX a t) (tetW f dX a t)))
  unfold metricDet metricInner tetU tetV tetW movingPrimal
  fun_prop

def sharedTetRod (k:Fin 6):Fin 4×Fin 4 := ![(0,1),(0,2),(0,3),(2,3),(1,3),(1,2)] k
def actualTetRod (f:Flag) (dX:Fin 5→Vec) (a:Tet) (k:Fin 6) (t:ℝ):ℝ :=
  rodNormSq (movingPrimal f dX (tetVertex a (sharedTetRod k).1) (tetVertex a (sharedTetRod k).2) t)

theorem trueRodSquared_actual (f:Flag) (dX:Fin 5→Vec) (a:Tet) (k:Fin 6) (t:ℝ):
    let g:=tetMetric f dX a t
    trueRodSquared (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) k=actualTetRod f dX a k t := by
  fin_cases k <;> simp [trueRodSquared,tetMetric,tetU,tetV,tetW,actualTetRod,sharedTetRod,rodNormSq_inner]
  · rw [movingPrimal_sub f dX (tetVertex a 0) (tetVertex a 2) (tetVertex a 3) t,metricInner_sub_left,metricInner_sub_right,metricInner_sub_right,metricInner_symm
      (movingPrimal f dX (tetVertex a 0) (tetVertex a 3) t) (movingPrimal f dX (tetVertex a 0) (tetVertex a 2) t)]
    ring
  · rw [movingPrimal_sub f dX (tetVertex a 0) (tetVertex a 1) (tetVertex a 3) t,metricInner_sub_left,metricInner_sub_right,metricInner_sub_right,metricInner_symm
      (movingPrimal f dX (tetVertex a 0) (tetVertex a 3) t) (movingPrimal f dX (tetVertex a 0) (tetVertex a 1) t)]
    ring
  · rw [movingPrimal_sub f dX (tetVertex a 0) (tetVertex a 1) (tetVertex a 2) t,metricInner_sub_left,metricInner_sub_right,metricInner_sub_right,metricInner_symm
      (movingPrimal f dX (tetVertex a 0) (tetVertex a 2) t) (movingPrimal f dX (tetVertex a 0) (tetVertex a 1) t)]
    ring

/-- Exact calibration of the common geometric scale from the
actual positive native reference spin and actual squared area. -/
theorem actual_common_calibration {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b)):
    c^2*(46656:ℝ)^2=1 := by
  let e:Face:=⟨(0,1),by decide⟩
  have h0:=hArea e.val.1 e.val.2 e.property.ne
  have hS:faceSpin V e.val.1 e.val.2=V.spin e:=by funext t;simp [faceSpin,e.property]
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
  have hh:=hP.1
  rw [hGsq] at hh
  have hMul:c^2*(46656:ℝ)^2*((V.spin e 0)^2)=(V.spin e 0)^2 := by
    calc
      _ = c^2*(46656:ℝ)^2*(primalGram (movingU f dX e 0) (movingV f dX e 0)/4) := by rw [hBase]
      _ = (V.spin e 0)^2 := by dsimp only at hh;linear_combination -hh
  exact mul_right_cancel₀ hpos.ne' (by simpa using hMul)

/-- The actual full coherent shape-and-area Gram first jet determines
all six literal shared tetra rods, through the physical metric's
signed cofactor inverse. No independent local rest-frame equivalence
or omitted geometric scale is a hypothesis. -/
theorem actual_intrinsic_six_rod_jets {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b))
    (hGram:∀ a b d,SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d))
    (a:Tet) (k:Fin 6):
    SameJet (fun t=>inverseRod (fun i j=>coherentGram V a (tetOpp a i) (tetOpp a j) t) k)
      (actualTetRod f dX a k) := by
  have hc:=actual_common_calibration V c dX D hInv hArea
  obtain ⟨s,hs,hG⟩:=actual_tet_metric_gram_jet f hf c dX D hInv hc a
  have hJ (i j:Fin 4):SameJet (fun t=>coherentGram V a (tetOpp a i) (tetOpp a j) t)
      (fun t=>tetMixedGram f dX a s t i j) :=
    (hGram a (tetOpp a i) (tetOpp a j)).symm.trans (hG i j)
  have hDpos:0<metricDetCurve f dX a 0:=native_tet_metric_pos f hf dX a
  have he:measuredDet (tetMixedGram f dX a s 0)=(metricDetCurve f dX a 0)^2/64 := by
    unfold tetMixedGram metricDetCurve
    rw [signed_det _ _ _ _ _ _ s hs,area_gram_det]
  have hp:0<measuredDet (tetMixedGram f dX a s 0):=by rw [he];positivity
  have hI:=SameJet.inverseRodJet hJ hp k
  apply hI.congr_right
  filter_upwards [(metricDetCurve_continuous f dX a).continuousAt.eventually (lt_mem_nhds hDpos)] with t ht
  unfold tetMixedGram
  rw [signed_area_inverse _ _ _ _ _ _ s hs ht]
  exact trueRodSquared_actual f dX a k t

#print axioms native_tet_metric_pos
#print axioms actual_common_calibration
#print axioms actual_intrinsic_six_rod_jets
end
end LQG.Continuum.EPRLNativeFluxGramReadout
