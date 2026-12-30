import LQG.SpinFoam.BoostVariation
import LQG.SpinFoam.PrescriptionShift

/-! BDFHP's second, boost-weighted tetrahedral closure derived from the
actual ten-wedge exponential, at a maximum with positive spins. For p=γj
it is redundant; for the finite shifted representation labels it need not be.
This does not identify finite-label critical points with the stationary points
of the leading homogeneous action in the large-spin expansion. -/
namespace LQG.SpinFoam
open Complex Finset
open scoped BigOperators
noncomputable section

def boostFrameAt (D : VertexDatum) (a : Tet) (k : Fin 3) (t : ℝ) : VertexDatum :=
  {D with frame := fun i => if i=a then D.frame i*LightlikePort.boostCurve k t else D.frame i}

def labelledFace (p : Face→ℝ) (D : VertexDatum) (e : Face) : ℂ :=
  coherentKernel (D.twoSpin e) (p e) (transport (D.frame e.val.1) (D.z e))
    (transport (D.frame e.val.2) (D.z e)) (D.front e) (D.back e)
def labelledVertex (p : Face→ℝ) (D : VertexDatum) := ∏ e,labelledFace p D e
def weightedClosure (p : Face→ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3) :=
  ∑ e,p e*nodeComponent D a k e

theorem zeroBoost (D : VertexDatum) (a : Tet) (k : Fin 3) : boostFrameAt D a k 0=D := by
  have h := (LightlikePort.isCurveThrough_boostCurve k).1
  simp [boostFrameAt,h]

theorem boost_face_first (p : Face→ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3) (e : Face)
    (hmax : rate D=1) (hn : D.twoSpin e≠0) :
    HasDerivAt (fun t => labelledFace p (boostFrameAt D a k t) e)
      (labelledFace p D e * (-I*↑(p e*nodeComponent D a k e))) 0 := by
  have H := (rate_eq_one D).mp hmax e hn
  obtain ⟨n,N⟩ := Nat.exists_eq_succ_of_ne_zero hn
  by_cases src : e.val.1=a
  · have tgt : e.val.2≠a := fun h => (ne_of_lt e.property) (src.trans h.symm)
    simp only [labelledFace,boostFrameAt,src,ite_true,tgt,ite_false,transport_mul_frame,N,nodeComponent]
    have hh := boost_source_deriv n (p e) k (transport_ne_zero (D.frame e.val.1) (D.nonzero e))
      (transport_ne_zero (D.frame e.val.2) (D.nonzero e)) (D.unitFront e) H.1 H.2
    simpa only [src] using hh
  · by_cases tgt : e.val.2=a
    · simp only [labelledFace,boostFrameAt,src,ite_false,tgt,ite_true,transport_mul_frame,N,nodeComponent]
      have hh := boost_target_deriv n (p e) k (transport_ne_zero (D.frame e.val.1) (D.nonzero e))
        (transport_ne_zero (D.frame e.val.2) (D.nonzero e)) (D.unitBack e) H.1 H.2
      simpa only [tgt] using hh
    · simpa [labelledFace,boostFrameAt,src,tgt,nodeComponent] using
        hasDerivAt_const (0:ℝ) (labelledFace p D e)

theorem boost_vertex_first (p : Face→ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3)
    (hmax : rate D=1) (hn : ∀ e,D.twoSpin e≠0) :
    HasDerivAt (fun t => labelledVertex p (boostFrameAt D a k t))
      (labelledVertex p D * (-I*(weightedClosure p D a k:ℂ))) 0 := by
  have hh := HasDerivAt.fun_finsetProd (u:=(univ:Finset Face)) (fun e _ => boost_face_first p D a k e hmax (hn e))
  apply hh.congr_deriv
  simp only [zeroBoost,smul_eq_mul,weightedClosure,ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [←mul_assoc,Finset.prod_erase_mul _ _ (mem_univ _)]
  rfl

theorem labelled_vertex_modulus (p : Face→ℝ) (D : VertexDatum) :
    normSq (labelledVertex p D)=rate D := by
  simp only [labelledVertex,labelledFace,map_prod,coherentKernel_normSq,rate,faceRatio,lorentzRatio]

theorem boosts_stationary_iff (p : Face→ℝ) (D : VertexDatum) (a : Tet)
    (hmax : rate D=1) (hn : ∀ e,D.twoSpin e≠0) :
    (∀ k,deriv (fun t => labelledVertex p (boostFrameAt D a k t)) 0=0) ↔
    ∀ k,weightedClosure p D a k=0 := by
  have hK : labelledVertex p D≠0 := by
    intro h; have hh := labelled_vertex_modulus p D; simp [h,hmax] at hh
  simp only [(boost_vertex_first p D a _ hmax hn).deriv]
  simp [hK,I_ne_zero]

def shiftLabel (γ η : ℝ) (D : VertexDatum) (e : Face) := γ*((D.twoSpin e:ℝ)/2+η)

theorem labelled_shift (γ η : ℝ) (D : VertexDatum) :
    labelledVertex (shiftLabel γ η D) D=shiftedKernel γ η D 1 := by
  simp [labelledVertex,labelledFace,shiftLabel,shiftedKernel]

theorem boost_shift_decomposition (γ η : ℝ) (D : VertexDatum) (a : Tet) (k : Fin 3) :
    weightedClosure (shiftLabel γ η D) D a k =
      γ*nodeClosure D a k + γ*η*(∑ e,nodeComponent D a k e) := by
  unfold weightedClosure shiftLabel nodeClosure
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _;ring

theorem redundant_original_boost (γ : ℝ) (D : VertexDatum) (a : Tet) (hmax : rate D=1)
    (hn : ∀ e,D.twoSpin e≠0)
    (hr : ∀ k, deriv (fun t => vertexKernel γ (rotateFrameAt D a k t) 1) 0=0) :
    ∀ k,deriv (fun t => labelledVertex (shiftLabel γ 0 D) (boostFrameAt D a k t)) 0=0 := by
  apply (boosts_stationary_iff _ D a hmax hn).mpr
  intro k
  simp [boost_shift_decomposition,(stationary_rotations_iff_closure γ D a hmax).mp hr k]

theorem shifted_boost_requires_unweighted (γ η : ℝ) (D : VertexDatum) (a : Tet) (hmax : rate D=1)
    (hn : ∀ e,D.twoSpin e≠0) (hg : γ≠0) (he : η≠0) (hc : ∀ k,nodeClosure D a k=0) :
    (∀ k,deriv (fun t => labelledVertex (shiftLabel γ η D) (boostFrameAt D a k t)) 0=0) ↔
      ∀ k,(∑ e,nodeComponent D a k e)=0 := by
  rw [boosts_stationary_iff _ D a hmax hn]
  simp [boost_shift_decomposition,hc,hg,he]

#print axioms boost_vertex_first
#print axioms redundant_original_boost
#print axioms shifted_boost_requires_unweighted
end
end LQG.SpinFoam
