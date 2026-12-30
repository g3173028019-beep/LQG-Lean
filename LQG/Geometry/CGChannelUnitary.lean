import LQG.Geometry.CGChannelMatrix
import LQG.Kinematics.SpinGaugeNetwork
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace LQG.Geometry.CGChannelUnitary
noncomputable section
open Matrix Finset Complex MeasureTheory
open scoped MatrixOrder ComplexOrder
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (PairIndex Channel sizeAt)
open LQG.Geometry.CGChannelMatrix

theorem Dright (n:ℕ) (g:SU2) : D n g*(D n g)ᴴ=1 := Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep n g).property

theorem pairD_inv (a b:ℕ) (g:SU2) : pairD a b g⁻¹=(pairD a b g)ᴴ := by
  ext p q
  simp [pairD,Dinv,Matrix.conjTranspose_apply,star_mul']

theorem adjoint_intertwiner {a b c:ℕ} {C:Matrix (PairIndex a b) (Fin (c+1)) ℂ} (h:∀g:SU2,pairD a b g*C=C*D c g) (g:SU2) :
    D c g*Cᴴ=Cᴴ*pairD a b g := by
  have hh:=congrArg Matrix.conjTranspose (h g⁻¹)
  simpa only [conjTranspose_mul,Dinv,pairD_inv,conjTranspose_conjTranspose] using hh.symm

theorem cross_intertwines {a b c d:ℕ} {C:Matrix (PairIndex a b) (Fin (c+1)) ℂ} {W:Matrix (PairIndex a b) (Fin (d+1)) ℂ}
    (hC:∀g:SU2,pairD a b g*C=C*D c g) (hW:∀g:SU2,pairD a b g*W=W*D d g) (g:SU2) :
    D c g*(Cᴴ*W)=(Cᴴ*W)*D d g := by
  rw [←Matrix.mul_assoc,adjoint_intertwiner hC g,Matrix.mul_assoc,hW g,←Matrix.mul_assoc]

theorem twirl_fixed {c d:ℕ} (A:Matrix (Fin (c+1)) (Fin (d+1)) ℂ) (h:∀g:SU2,D c g*A=A*D d g) : twirl A=A := by
  unfold twirl mean
  ext i j
  change (∫g:SU2,conjugate A g i j ∂H)=_
  have he (g:SU2) : conjugate A g=A := by unfold conjugate;rw [h g,Matrix.mul_assoc,Dright,Matrix.mul_one]
  simp_rw [he]
  simp

theorem rectangular_schur_zero {c d:ℕ} (A:Matrix (Fin (c+1)) (Fin (d+1)) ℂ) (h:∀g:SU2,D c g*A=A*D d g) (hne:c≠d) : A=0 := by rw [←twirl_fixed A h,twirl_off A hne]

theorem gram_scalar {a b c:ℕ} (C:Matrix (PairIndex a b) (Fin (c+1)) ℂ) (h:∀g:SU2,pairD a b g*C=C*D c g) (hne:C≠0) :
    ∃r:ℝ,0<r ∧ Cᴴ*C=(r:ℂ) •1 := by
  let z:ℂ:=(Cᴴ*C).trace/(c+1:ℂ)
  have hg : Cᴴ*C=z •1 := by
    calc
      _ = twirl (Cᴴ*C) := (twirl_fixed _ (cross_intertwines h h)).symm
      _ = z • 1 := twirl_diagonal _
  have hp : 0≤ z := by
    have hh : 0≤(Cᴴ*C) 0 0 := (Matrix.posSemidef_conjTranspose_mul_self C).diag_nonneg
    rw [hg,Matrix.smul_apply,Matrix.one_apply,if_pos rfl,smul_eq_mul,mul_one] at hh
    exact hh
  have hz : z≠0 := by
    intro h0
    have h1 : Cᴴ*C=0 := by rw [hg,h0,zero_smul]
    apply hne
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [h1,Matrix.trace_zero]
  have hre:0≤ z.re ∧ z.im=0 := by have h:=Complex.le_def.mp hp;exact ⟨by simpa using h.1,by simpa using h.2.symm⟩
  have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hre.2]
  refine ⟨z.re,?_,?_⟩
  · apply lt_of_le_of_ne hre.1
    intro h0;apply hz;rw [he,←h0,Complex.ofReal_zero]
  · exact hg.trans (congrArg (fun w:ℂ=>w •(1:Matrix (Fin (c+1)) (Fin (c+1)) ℂ)) he)

theorem isometric_channel (a b:ℕ) (k:Channel a b) :
    ∃W:Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ,Wᴴ*W=1 ∧∀g:SU2,pairD a b g*W=W*D (sizeAt a b k) g := by
  obtain ⟨C,hne,hC⟩:=actual_intertwiner_nonzero a b k
  obtain ⟨r,hr,hg⟩:=gram_scalar C hC hne
  let w:ℂ:=↑((Real.sqrt r)⁻¹:ℝ)
  let W:=w •C
  have hw : star w=w := by unfold w;simp
  have hww : w*w*(r:ℂ)=1 := by
    have h : (Real.sqrt r)⁻¹*((Real.sqrt r)⁻¹*r)=1 := by rw [←mul_assoc,←pow_two,inv_pow,Real.sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']
    unfold w;rw [←mul_assoc] at h
    exact_mod_cast h
  refine ⟨W,?_,?_⟩
  · unfold W
    rw [conjTranspose_smul,hw,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hg,smul_smul,hww,one_smul]
  · intro g;unfold W;rw [Matrix.mul_smul,Matrix.smul_mul,hC g]

theorem channels_orthogonal {a b:ℕ} (k l:Channel a b) (hne:k≠l)
    (C:Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ) (W:Matrix (PairIndex a b) (Fin (sizeAt a b l+1)) ℂ)
    (hC:∀g:SU2,pairD a b g*C=C*D (sizeAt a b k) g) (hW:∀g:SU2,pairD a b g*W=W*D (sizeAt a b l) g) : Cᴴ*W=0 := by
  apply rectangular_schur_zero _ (cross_intertwines hC hW)
  intro he
  apply hne
  exact LQG.SpinFoam.Edge.unique_size a b he

#print axioms gram_scalar
#print axioms isometric_channel
#print axioms channels_orthogonal
end
end LQG.Geometry.CGChannelUnitary
