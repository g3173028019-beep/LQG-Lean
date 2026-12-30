import LQG.Continuum.EPRLNativeConcreteShapeChart

/-! The concrete shape chart and the original local Heron area
slots read the very same intrinsic physical tetrahedron. The
face-order permutation is the actual omitted-vertex order. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout EPRLNativeFluxGramReadout
open EPRLNativeAreaJacobian EPRLBulkGeometricPencil Matrix Finset
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def orderedFaceRods (i:Fin 4):Fin 6×Fin 6×Fin 6 := ![(1,2,3),(0,2,4),(0,1,5),(5,4,3)] i
lemma actual_gram_diag_ordered (r:R6) (i:Fin 4) :
    gramOfRods r i i=heronRad (r (orderedFaceRods i).1) (r (orderedFaceRods i).2.1) (r (orderedFaceRods i).2.2)/16 := by
  rw [actual_gram_diag_Heron]
  fin_cases i <;> simp [faceRods,orderedFaceRods,heronRad] <;> ring

theorem actual_intrinsic_area_Heron (r:R6) (i:Fin 4) :
    areaRead r i=heronArea (r (orderedFaceRods i).1) (r (orderedFaceRods i).2.1) (r (orderedFaceRods i).2.2) := by
  unfold areaRead heronArea
  rw [actual_gram_diag_ordered,Real.sqrt_div' _ (by norm_num:0≤(16:ℝ)),show Real.sqrt (16:ℝ)=4 by rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]

def localFaceIx (f:Fin 24) (a:Fin 5) (i:Fin 4):Fin 10 := tetraFaceLocal (tetInc f a) (oppIndex i)

theorem actual_face_rod_slots : ∀ f:Fin 24,∀ a:Fin 5,∀ i:Fin 4,
    let (b,c,d):=tr[(localFaceIx f a i).val]!
    let (k,l,m):=orderedFaceRods i
    ed[(localTetRodIdx a k).val]! = (b,c) ∧
    ed[(localTetRodIdx a l).val]! = (b,d) ∧
    ed[(localTetRodIdx a m).val]! = (c,d) := by decide +kernel

theorem actual_local_rod_squaresI : ∀ f:Fin 24,∀ a:Fin 5,∀ k:Fin 6,
    let (b,c):=ed[(localTetRodIdx a k).val]!
    EPRLBulkGeometricPencil.sq ((flagVertices f.val)[c]!-(flagVertices f.val)[b]!)=
      tetBaseSquaredI (tetType (tetInc f a)) k := by decide +kernel

theorem actual_local_rod_squares (f:Fin 24) (a:Fin 5) (k:Fin 6) :
    let (b,c):=ed[(localTetRodIdx a k).val]!
    nativeSquaredR (localOrder f) b c=tetBaseSquared (tetType (tetInc f a)) k := by
  have h:=actual_local_rod_squaresI f a k
  rcases he:ed[(localTetRodIdx a k).val]! with ⟨b,c⟩
  simp only [he] at h ⊢
  rw [actual_vertex_table f] at h
  unfold nativeSquaredR nativeSquaredI localOrder tetBaseSquared
  rw [h]

private theorem native_edge_unique : ∀ i j:Fin 10,
    ed[i.val]! = ed[j.val]! ↔ i=j := by decide +kernel

lemma actual_edge_direction (p:Fin 10→ℝ) (k:Fin 10):
    edgeDir p (ed[k.val]!).1 (ed[k.val]!).2=p k := by
  unfold edgeDir
  simp only [Prod.mk.eta,native_edge_unique]
  simp

/-- Same physical tetra area curve, computed either from the actual
local simplex Heron slot or from the actual six intrinsic rods. -/
theorem actual_intrinsic_area_curve (f:Fin 24) (a:Fin 5) (i:Fin 4) (p:Fin 10→ℝ) (t:ℝ) :
    areaRead (tetBaseSquared (tetType (tetInc f a))+t•(fun k=>p (localTetRodIdx a k))) i=
      nativeAreaCurve (localOrder f) (localFaceIx f a i) p t := by
  have h:=actual_face_rod_slots f a i
  rcases he:tr[(localFaceIx f a i).val]! with ⟨b,c,d⟩
  rcases hk:orderedFaceRods i with ⟨k,l,m⟩
  simp only [he,hk] at h
  obtain ⟨h1,h2,h3⟩:=h
  rw [actual_intrinsic_area_Heron]
  simp only [hk,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hk0:=actual_local_rod_squares f a k
  have hk1:=actual_local_rod_squares f a l
  have hk2:=actual_local_rod_squares f a m
  simp only [h1] at hk0
  simp only [h2] at hk1
  simp only [h3] at hk2
  have hd0:=actual_edge_direction p (localTetRodIdx a k)
  have hd1:=actual_edge_direction p (localTetRodIdx a l)
  have hd2:=actual_edge_direction p (localTetRodIdx a m)
  simp only [h1] at hd0
  simp only [h2] at hd1
  simp only [h3] at hd2
  unfold nativeAreaCurve
  rw [he]
  dsimp only
  rw [hk0,hk1,hk2,hd0,hd1,hd2]

/-- The area component of the actual intrinsic readout differential
is the actual local Heron row. This is checked on the literal
physical curve, including all four opposite-vertex face positions. -/
theorem actual_intrinsic_real_area_row (f:Fin 24) (a:Fin 5) (i:Fin 4) (p:Fin 10→ℝ) :
    realReadout (tetBaseSquared (tetType (tetInc f a))) (fun k=>p (localTetRodIdx a k)) (.inl i)=
      (localHeron f (fun j=>(p j:ℂ)) (localFaceIx f a i)).re := by
  have ht:tetType (tetInc f a)∈tetTypes:=native_shared_type_census.2.2.2.2.2 _
  have h1:=real_readout_jet (tetBaseSquared (tetType (tetInc f a))) (fun k=>p (localTetRodIdx a k))
    (actual_tetra_area_positive _ ht) (.inl i)
  have h2:=native_local_real_Heron f p (localFaceIx f a i)
  have he:(fun t:ℝ=>readValue (.inl i) (tetBaseSquared (tetType (tetInc f a))+t•(fun k=>p (localTetRodIdx a k))))=
      nativeAreaCurve (localOrder f) (localFaceIx f a i) p := funext fun t=>actual_intrinsic_area_curve f a i p t
  rw [he] at h1
  exact h1.deriv.symm.trans h2.deriv

/-- Complexified physical Heron row, with no loss of the actual
real/imaginary Bloch amplitudes. -/
theorem localHeron_re (f:Fin 24) (p:Selected) (i:Fin 10) :
    (localHeron f p i).re=(localHeron f (fun j=>((p j).re:ℂ)) i).re := by
  simp [localHeron,Matrix.mulVec,dotProduct,Complex.div_ofReal_re,Complex.re_sum,Complex.mul_re]
theorem localHeron_im (f:Fin 24) (p:Selected) (i:Fin 10) :
    (localHeron f p i).im=(localHeron f (fun j=>((p j).im:ℂ)) i).re := by
  simp [localHeron,Matrix.mulVec,dotProduct,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.im_sum,
    Complex.re_sum,Complex.mul_im,Complex.mul_re]

theorem actual_intrinsic_complex_area_row (f:Fin 24) (a:Fin 5) (i:Fin 4) (p:Selected) :
    complexReadout (tetBaseSquared (tetType (tetInc f a))) (intrinsicLocalRods p a) (.inl i)=
      localHeron f p (localFaceIx f a i) := by
  apply Complex.ext
  · simp only [complexReadout,intrinsicLocalRods,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    exact (actual_intrinsic_real_area_row f a i (fun j=>(p j).re)).trans (localHeron_re f p _).symm
  · simp only [complexReadout,intrinsicLocalRods,Complex.add_im,Complex.ofReal_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,zero_add]
    exact (actual_intrinsic_real_area_row f a i (fun j=>(p j).im)).trans (localHeron_im f p _).symm

#print axioms actual_intrinsic_area_curve
#print axioms actual_intrinsic_complex_area_row
end
end LQG.Continuum.EPRLNativeSewnIncidence
