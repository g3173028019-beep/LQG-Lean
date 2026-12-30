import LQG.Continuum.EPRLNativeIntrinsicActualJet
import LQG.Continuum.EPRLNativeGeometricParity

/-! Actual native simplex local geometric motion and true ten
physical squared-rod derivatives, in the literal chosen flag slots.
This joins the original native dX tangent to the actual concrete
intrinsic readout coordinates. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeConormalRigidity EPRLNativeWedgeDerivative EPRLNativeMetricDifferential
open EPRLNativeFluxGramReadout EPRLNativeAreaJacobian EPRLBulkGeometricPencil
open EPRLNativeIntrinsicRodReadout Matrix Finset
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def nativeFlagOf (f:Fin 24) : Flag := flag pzero (localOrder f)

theorem native_flagOf_mem (f:Fin 24) : nativeFlagOf f∈nativeFlags := by
  have h:∀ f:Fin 24,nativeFlagOf f∈nativeFlags := by decide +kernel
  exact h f

def localRodMotion (f:Fin 24) (dX:Fin 5→Vec) (k:Fin 10) (t:ℝ):ℝ :=
  let (a,b):=ed[k.val]!
  rodNormSq (movingPrimal (nativeFlagOf f) dX (Fin.ofNat 5 a) (Fin.ofNat 5 b) t)
def nativeRodVelocity (f:Fin 24) (dX:Fin 5→Vec) (k:Fin 10):ℝ:=deriv (localRodMotion f dX k) 0

theorem localRodMotion_jet (f:Fin 24) (dX:Fin 5→Vec) (k:Fin 10) :
    HasDerivAt (localRodMotion f dX k) (nativeRodVelocity f dX k) 0 := by
  apply DifferentiableAt.hasDerivAt
  rcases he:ed[k.val]! with ⟨a,b⟩
  unfold localRodMotion
  rw [he]
  dsimp only
  unfold rodNormSq movingPrimal
  fun_prop

private theorem local_native_edge_shift : ∀ f:Fin 24,∀ k:Fin 10,
    let (a,b):=ed[k.val]!
    psub (pointChartI (nativeFlagOf f).vs[b]!) (pointChartI (nativeFlagOf f).vs[a]!)=
    pointChartI (maskPoint ((flagVertices f.val)[b]!-(flagVertices f.val)[a]!)) := by decide +kernel

private theorem moving_primal_zero (f:Flag) (dX:Fin 5→Vec) (a b:Fin 5):
    movingPrimal f dX a b 0=castPoint (psub (pointChartI f.vs[b.val]!) (pointChartI f.vs[a.val]!)) := by
  ext i
  fin_cases i <;> simp [movingPrimal,edgeVector,castPoint,psub] <;> ring

private theorem actual_mask_rod_sq (m:Fin 16) :
    rodNormSq (castPoint (pointChartI (maskPoint m.val)))=(EPRLBulkGeometricPencil.sq m.val:ℝ)/324 := by
  fin_cases m <;> norm_num [rodNormSq,castPoint,pointChartI,maskPoint,EPRLBulkGeometricPencil.sq,
    EPRLBulkGeometricPencil.bm,Fin.sum_univ_four] <;> ring

private theorem local_edge_bounds : ∀ k:Fin 10,(ed[k.val]!).1<5 ∧ (ed[k.val]!).2<5 := by decide +kernel
private theorem local_mask_bounds : ∀ f:Fin 24,∀ k:Fin 10,
    let (a,b):=ed[k.val]!
    (flagVertices f.val)[b]!-(flagVertices f.val)[a]!<16 := by decide +kernel

/-- The actual four-dimensional native moving edge at t=0 has the
old physical squared interval, exactly 1/324 times its integer row. -/
theorem localRodMotion_base (f:Fin 24) (dX:Fin 5→Vec) (k:Fin 10) :
    let (a,b):=ed[k.val]!
    localRodMotion f dX k 0=nativeSquaredR (localOrder f) a b := by
  obtain ⟨ha,hb⟩:=local_edge_bounds k
  have hs:=local_native_edge_shift f k
  have hm:=local_mask_bounds f k
  rcases he:ed[k.val]! with ⟨a,b⟩
  simp only [he] at ha hb hs hm ⊢
  unfold localRodMotion
  rw [he]
  dsimp only
  rw [moving_primal_zero]
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,hs]
  have hsq:=actual_mask_rod_sq ⟨(flagVertices f.val)[b]!-(flagVertices f.val)[a]!,hm⟩
  rw [hsq]
  simp only [actual_vertex_table]
  rfl

private theorem tet_local_edge_indices : ∀ a:Fin 5,∀ k:Fin 6,
    ed[(localTetRodIdx a k).val]! = ((a.succAbove (sharedTetRod k).1).val,(a.succAbove (sharedTetRod k).2).val) := by decide +kernel

/-- Each actual intrinsic tetrahedral rod is literally one of the
same ten native local moving physical rods (six slots of the flag). -/
theorem actual_tet_local_motion (f:Fin 24) (dX:Fin 5→Vec) (a:Fin 5) (k:Fin 6) :
    actualTetRod (nativeFlagOf f) dX a k=localRodMotion f dX (localTetRodIdx a k) := by
  funext t
  unfold actualTetRod localRodMotion tetVertex
  rw [tet_local_edge_indices]
  dsimp only
  congr 3 <;> apply Fin.ext <;> simp

theorem local_tet_motion_base (f:Fin 24) (dX:Fin 5→Vec) (a:Fin 5) :
    (fun k=>actualTetRod (nativeFlagOf f) dX a k 0)=tetBaseSquared (tetType (tetInc f a)) := by
  funext k
  rw [actual_tet_local_motion]
  have h1:=localRodMotion_base f dX (localTetRodIdx a k)
  have h2:=actual_local_rod_squares f a k
  rcases he:ed[(localTetRodIdx a k).val]! with ⟨b,c⟩
  simpa only [he] using (show localRodMotion f dX (localTetRodIdx a k) 0=
    tetBaseSquared (tetType (tetInc f a)) k from by
      simp only [he] at h1 h2
      exact h1.trans h2)

theorem local_tet_motion_deriv (f:Fin 24) (dX:Fin 5→Vec) (a:Fin 5) (k:Fin 6):
    HasDerivAt (actualTetRod (nativeFlagOf f) dX a k)
      (nativeRodVelocity f dX (localTetRodIdx a k)) 0 := by
  rw [actual_tet_local_motion]
  exact localRodMotion_jet f dX _

/-- Every intrinsic shape or area row of the concrete physical
readout is the derivative along the ACTUAL native affine vertex
motion; this is not just a readout of a replacement affine metric. -/
theorem native_intrinsic_motion_jet (f:Fin 24) (dX:Fin 5→Vec) (a:Fin 5) (s:Read):
    HasDerivAt (fun t=>readValue s (fun k=>actualTetRod (nativeFlagOf f) dX a k t))
      (realReadout (tetBaseSquared (tetType (tetInc f a)))
        (fun k=>nativeRodVelocity f dX (localTetRodIdx a k)) s) 0 := by
  have hB:=local_tet_motion_base f dX a
  have ht:tetType (tetInc f a)∈tetTypes:=native_shared_type_census.2.2.2.2.2 _
  have H:=actual_intrinsic_component_curve_jet
    (fun t k=>actualTetRod (nativeFlagOf f) dX a k t)
    (fun k=>nativeRodVelocity f dX (localTetRodIdx a k))
    (by intro i;rw [hB];exact actual_tetra_area_positive _ ht i)
    (local_tet_motion_deriv f dX a) s
  rw [hB] at H
  exact H

#print axioms localRodMotion_base
#print axioms actual_tet_local_motion
#print axioms native_intrinsic_motion_jet
end
end LQG.Continuum.EPRLNativeSewnIncidence
