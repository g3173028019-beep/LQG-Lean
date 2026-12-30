import LQG.Continuum.EPRLNativeActualIntrinsicChart

/-! Physical coherent area and the concrete five normalized Gram
shape jets, directly from the already matched actual native Gram. -/
namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open EPRLNativeConormalRigidity EPRLNativeWedgeDerivative EPRLNativeFullRealLoss
open EPRLNativeIntrinsicRodReadout EPRLTetraShapeReconstruction
open LQG.SpinFoam Filter
open scoped Topology
set_option maxHeartbeats 500000

variable {f:Flag}{hf:f∈nativeFlags}{R:NativeReference f hf}(V:VertexVariation R)

private theorem coherent_tet_sqrt_eq (a:Tet) (i:Fin 4):
    (fun t=>Real.sqrt (coherentGram V a (tetOpp a i) (tetOpp a i) t))=ᶠ[𝓝 0]
      (faceSpin V a (tetOpp a i)) := by
  have h:=tetOpp_ne a i
  filter_upwards [coherentAxis_unit V a (tetOpp a i) h,
    (faceSpin_diff V a (tetOpp a i)).continuousAt.eventually (lt_mem_nhds (faceSpin_positive V a _ h))] with t ht hp
  rw [coherentGram_shape,ht,mul_one,←pow_two,Real.sqrt_sq hp.le]

private theorem coherent_tet_diag_pos (a:Tet) (i:Fin 4):0<coherentGram V a (tetOpp a i) (tetOpp a i) 0 := by
  have h:=tetOpp_ne a i
  rw [coherentGram_shape,(coherentAxis_unit V a _ h).self_of_nhds,mul_one]
  exact mul_pos (faceSpin_positive V a _ h) (faceSpin_positive V a _ h)

/-- Every actual coherent spin-area and concrete normalized shape
row is the true intrinsic metric cofactor readout at first order. -/
theorem actual_intrinsic_area_shape_jets (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b))
    (hGram:∀ a b d,SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d))
    (a:Tet) :
    (∀ i,SameJet (fun t=>areaRead (fun k=>actualTetRod f dX a k t) i) (faceSpin V a (tetOpp a i))) ∧
    (∀ k:Fin 5,SameJet (fun t=>shapeRead (fun i=>actualTetRod f dX a i t) k)
      (coherentShape V a (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2))) := by
  have hG:=actual_intrinsic_gram_same_chart V c dX D hInv hArea hGram a
  have hA (i:Fin 4) : SameJet (fun t=>areaRead (fun k=>actualTetRod f dX a k t) i)
      (faceSpin V a (tetOpp a i)) :=
    ((hG i i).symm.sqrt (coherent_tet_diag_pos V a i)).congr_right (coherent_tet_sqrt_eq V a i)
  refine ⟨hA,?_⟩
  intro k
  let i:=(shapePair k).1;let j:=(shapePair k).2
  have hi:=tetOpp_ne a i
  have hj:=tetOpp_ne a j
  have hDen : SameJet (fun t=>Real.sqrt (gramOfRods (fun k=>actualTetRod f dX a k t) i i*
       gramOfRods (fun k=>actualTetRod f dX a k t) j j))
      (fun t=>Real.sqrt (coherentGram V a (tetOpp a i) (tetOpp a i) t*
        coherentGram V a (tetOpp a j) (tetOpp a j) t)) :=
    (((hG i i).symm.mul (hG j j).symm).sqrt
      (mul_pos (coherent_tet_diag_pos V a i) (coherent_tet_diag_pos V a j)))
  have hP:(fun t=>Real.sqrt (coherentGram V a (tetOpp a i) (tetOpp a i) t*
      coherentGram V a (tetOpp a j) (tetOpp a j) t))=ᶠ[𝓝 0]
        (fun t=>faceSpin V a (tetOpp a i) t*faceSpin V a (tetOpp a j) t) := by
    filter_upwards [(coherentAxis_unit V a _ hi),(coherentAxis_unit V a _ hj),
      (faceSpin_diff V a _).continuousAt.eventually (lt_mem_nhds (faceSpin_positive V a _ hi)),
      (faceSpin_diff V a _).continuousAt.eventually (lt_mem_nhds (faceSpin_positive V a _ hj))] with t h1 h2 h3 h4
    rw [coherentGram_shape,coherentGram_shape,h1,h2,mul_one,mul_one,←pow_two,←pow_two,
      ←mul_pow,Real.sqrt_sq (mul_pos h3 h4).le]
  have hDen' := hDen.congr_right hP
  have hS := (hG i j).symm.div hDen' (mul_pos (faceSpin_positive V a _ hi) (faceSpin_positive V a _ hj)).ne'
  apply hS.congr_right
  filter_upwards [(faceSpin_diff V a _).continuousAt.eventually_ne (faceSpin_positive V a _ hi).ne',
    (faceSpin_diff V a _).continuousAt.eventually_ne (faceSpin_positive V a _ hj).ne'] with t h1 h2
  rw [coherentGram_shape,mul_div_cancel_left₀ _ (mul_ne_zero h1 h2)]

#print axioms actual_intrinsic_area_shape_jets
end
end LQG.Continuum.EPRLNativeFluxGramReadout
