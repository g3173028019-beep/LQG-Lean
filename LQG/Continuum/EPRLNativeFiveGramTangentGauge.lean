import LQG.Continuum.EPRLNativeFiveGramChart
import LQG.Continuum.EPRLNativeFluxGramJet

namespace LQG.Continuum.EPRLNativeFiveGramChart
noncomputable section
open Matrix Filter
open LQG.Continuum.EPRLNativeFluxGramReadout (SameJet)
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 500000

def skew (w:V3):Matrix (Fin 3) (Fin 3) ℝ:=
  !![0,-w 2,w 1;w 2,0,-w 0;-w 1,w 0,0]

theorem skew_transpose (w:V3):(skew w)ᵀ= -skew w := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [skew]

theorem skew_anti_dot (w u v:V3):
    d u (skew w*ᵥv)+d (skew w*ᵥu) v=0 := by
  simp [d,skew,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- Infinitesimal reconstruction of the actual 5-Gram shape chart:
two tangent vectors of the same unit normals with the same five
Gram derivatives differ by ONE common spatial rotation. The proof
uses the same nondegenerate original two-normal frame and signed
transverse coordinates, not a dimension or rank count. -/
theorem common_rotation_of_five_gram (n δ:Fin 4→V3)
    (hu:∀ i,d (n i) (n i)=1) (hb:0<1-(fiveGram n 0)^2)
    (hz2:toCoord n (n 2) 2≠0) (hz3:toCoord n (n 3) 2≠0)
    (hunit:∀ i,d (n i) (δ i)=0)
    (hshape:∀ k:Fin 5,
      d (n (fivePair k).1) (δ (fivePair k).2)+
        d (δ (fivePair k).1) (n (fivePair k).2)=0):
    ∃ A:Matrix (Fin 3) (Fin 3) ℝ,Aᵀ= -A ∧ ∀ i,δ i=A*ᵥn i := by
  have hO:=frame_orthonormal n hu hb
  let N:=fun i:Fin 4=>toCoord n (n i)
  let D:=fun i:Fin 4=>toCoord n (δ i)
  let α:=fiveGram n 0
  let b:=beta (fiveGram n)
  have bn:b≠0:=(Real.sqrt_pos.2 hb).ne'
  have hN0:N 0=![1,0,0]:=toCoord_first n hO
  have hN1:N 1=![α,b,0]:=toCoord_second n hO hb
  have hU (i:Fin 4):d (N i) (D i)=0:=by unfold N D;rw [toCoord_dot n hO,hunit]
  have hS (k:Fin 5):d (N (fivePair k).1) (D (fivePair k).2)+
      d (D (fivePair k).1) (N (fivePair k).2)=0:=by
    unfold N D
    rw [toCoord_dot n hO,toCoord_dot n hO,hshape]
  have dx0:D 0 0=0:=by have h:=hU 0;rw [hN0] at h;simpa [d,vec3_dotProduct,Matrix.vecHead] using h
  have dx1:D 1 0= -b*D 0 1:=by
    have h:=hS 0
    change d (N 0) (D 1)+d (D 0) (N 1)=0 at h
    rw [hN0,hN1] at h
    simp [d,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,dx0] at h
    linarith
  have dy1:D 1 1=α*D 0 1:=by
    have h:=hU 1
    rw [hN1] at h
    simp [d,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,dx1] at h
    apply (mul_right_cancel₀ bn)
    nlinarith
  let w:V3:=![(D 1 2-D 0 2*α)/b,-D 0 2,D 0 1]
  have hd0:D 0=skew w*ᵥN 0:=by
    rw [hN0]
    funext i;fin_cases i <;>simp [w,skew,Matrix.mulVec,dotProduct,Fin.sum_univ_three,dx0]
  have hd1:D 1=skew w*ᵥN 1:=by
    rw [hN1]
    funext i
    fin_cases i <;> simp [w,skew,Matrix.mulVec,dotProduct,Fin.sum_univ_three,dx1,dy1]
    all_goals first | (field_simp [bn];ring) | ring
  have hd (i:Fin 4) (hi0:d (N 0) (D i)+d (D 0) (N i)=0)
      (hi1:d (N 1) (D i)+d (D 1) (N i)=0) (hz:N i 2≠0):
      D i=skew w*ᵥN i := by
    let R:=D i-skew w*ᵥN i
    have hr0:d (N 0) R=0:=by
      unfold R d
      rw [dotProduct_sub]
      have hh:=skew_anti_dot w (N 0) (N i)
      rw [←hd0] at hh
      unfold d at hh hi0
      linarith
    have hr1:d (N 1) R=0:=by
      unfold R d
      rw [dotProduct_sub]
      have hh:=skew_anti_dot w (N 1) (N i)
      rw [←hd1] at hh
      unfold d at hh hi1
      linarith
    have hrN:d (N i) R=0:=by
      unfold R d
      rw [dotProduct_sub]
      have hh:=skew_anti_dot w (N i) (N i)
      unfold d at hh
      rw [dotProduct_comm (skew w*ᵥN i) (N i)] at hh
      have h:=hU i
      unfold d at h
      linarith
    rw [hN0] at hr0
    rw [hN1] at hr1
    have hrx:R 0=0:=by simpa [d,vec3_dotProduct,Matrix.vecHead] using hr0
    have hry:R 1=0:=by
      simp [d,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,hrx] at hr1
      exact hr1.resolve_left bn
    have hrz:R 2=0:=by
      simp [d,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,hrx,hry] at hrN
      exact hrN.resolve_left hz
    have hR:R=0:=by funext j;fin_cases j <;> assumption
    exact sub_eq_zero.mp hR
  have hAll (i:Fin 4):D i=skew w*ᵥN i:=by
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd 2 (hS 1) (hS 3) hz2
    · exact hd 3 (hS 2) (hS 4) hz3
  let A:=frame n*skew w*(frame n)ᵀ
  have hA:Aᵀ= -A:=by
    simp only [A,Matrix.transpose_mul,Matrix.transpose_transpose,skew_transpose,Matrix.neg_mul,Matrix.mul_neg]
    rw [Matrix.mul_assoc]
  refine ⟨A,hA,?_⟩
  intro i
  have h:=congrArg (fromCoord n) (hAll i)
  change fromCoord n (toCoord n (δ i))=frame n*ᵥ(skew w*ᵥ((frame n)ᵀ*ᵥn i)) at h
  rw [from_to_cancel n hO,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at h
  exact h

/-- The 3×3 skew generator is exactly an infinitesimal proper
rotation in the original physical rest frame. -/
theorem skew_generator_cross (A:Matrix (Fin 3) (Fin 3) ℝ) (h:Aᵀ= -A):
    ∃ w:V3,∀ v:V3,A*ᵥv=w ⨯₃ v := by
  let w:V3:=![A 2 1,A 0 2,A 1 0]
  have hR (i j:Fin 3):A j i= -A i j:=by
    exact congrArg (fun B:Matrix (Fin 3) (Fin 3) ℝ=>B i j) h
  have hDiag (i:Fin 3):A i i=0:=by linarith [hR i i]
  have hK:A=skew w:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew,w,hDiag] <;>
      try linarith [hR 0 1,hR 0 2,hR 1 2]
  refine ⟨w,?_⟩
  intro v
  rw [hK]
  funext i
  fin_cases i <;> simp [skew,cross_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- Actual first-jet differences: the geometric metric normals and
the concrete boundary chart with the same five readout coefficients
differ only by a common rotation in each tetrahedron. -/
theorem same_five_gram_first_rotation (N M:Fin 4→ℝ→V3) (dn dm:Fin 4→V3)
    (hbase:∀ i,N i 0=M i 0)
    (hn:∀ i k,HasDerivAt (fun t=>N i t k) (dn i k) 0)
    (hm:∀ i k,HasDerivAt (fun t=>M i t k) (dm i k) 0)
    (hunitN:∀ i,∀ᶠ t in 𝓝 0,d (N i t) (N i t)=1)
    (hunitM:∀ i,∀ᶠ t in 𝓝 0,d (M i t) (M i t)=1)
    (hshape:∀ k:Fin 5,SameJet
      (fun t=>fiveGram (fun i=>N i t) k) (fun t=>fiveGram (fun i=>M i t) k))
    (hb:0<1-(fiveGram (fun i=>N i 0) 0)^2)
    (hz2:toCoord (fun i=>N i 0) (N 2 0) 2≠0) (hz3:toCoord (fun i=>N i 0) (N 3 0) 2≠0):
    ∃ w:V3,∀ i,dn i-dm i=w ⨯₃ (N i 0) := by
  let n:=fun i:Fin 4=>N i 0
  let δ:=fun i:Fin 4=>dn i-dm i
  have hu(i:Fin 4):d (n i) (n i)=1:=(hunitN i).self_of_nhds
  have hND(i j:Fin 4):HasDerivAt (fun t=>d (N i t) (N j t))
      (d (dn i) (n j)+d (n i) (dn j)) 0 := by
    unfold d dotProduct
    have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(hn i k).fun_mul (hn j k))
    convert H using 1
    simp [n,Finset.sum_add_distrib]
  have hMD(i j:Fin 4):HasDerivAt (fun t=>d (M i t) (M j t))
      (d (dm i) (n j)+d (n i) (dm j)) 0 := by
    unfold d dotProduct
    have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(hm i k).fun_mul (hm j k))
    convert H using 1
    simp [n,hbase,Finset.sum_add_distrib]
  have hU(i:Fin 4):d (n i) (δ i)=0 := by
    have hN:=(hND i i).congr_of_eventuallyEq ((hunitN i).mono (fun t ht=>ht.symm))
    have hM:=(hMD i i).congr_of_eventuallyEq ((hunitM i).mono (fun t ht=>ht.symm))
    have hN0:=hN.deriv.symm.trans (deriv_const (0:ℝ) (1:ℝ))
    have hM0:=hM.deriv.symm.trans (deriv_const (0:ℝ) (1:ℝ))
    unfold δ d
    rw [dotProduct_sub]
    unfold d at hN0 hM0
    rw [dotProduct_comm (dn i) (n i)] at hN0
    rw [dotProduct_comm (dm i) (n i)] at hM0
    linarith
  have hS(k:Fin 5):
      d (n (fivePair k).1) (δ (fivePair k).2)+d (δ (fivePair k).1) (n (fivePair k).2)=0 := by
    let i:=(fivePair k).1
    let j:=(fivePair k).2
    have hEq:deriv (fun t=>d (N i t) (N j t)) 0=deriv (fun t=>d (M i t) (M j t)) 0 :=
      (hshape k).first.deriv
    rw [(hND i j).deriv,(hMD i j).deriv] at hEq
    unfold δ d at *
    rw [dotProduct_sub,sub_dotProduct]
    linarith
  obtain ⟨A,hA,hδ⟩:=common_rotation_of_five_gram n δ hu hb hz2 hz3 hU hS
  obtain ⟨w,hw⟩:=skew_generator_cross A hA
  exact ⟨w,fun i=>(hδ i).trans (hw _)⟩

#print axioms common_rotation_of_five_gram
#print axioms same_five_gram_first_rotation
end
end LQG.Continuum.EPRLNativeFiveGramChart
