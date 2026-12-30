import LQG.Continuum.HanAllClockTraceControl
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
/-! Insert a genuinely arbitrary complex contraction in the signed
finite boundary trace, not merely a commuting probe. The positive
comparison transfer is obtained in the true eigenbasis and has exactly
the same two-step evolution. Bounds hold for every positive time clock. -/
noncomputable section
open Finset Matrix Filter Unitary
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
variable {J:Type*}[Fintype J][DecidableEq J]
def modulusTransfer {H:Matrix J J ℂ}(h:H.IsHermitian):Matrix J J ℂ:=
 (conjStarAlgAut ℂ _ h.eigenvectorUnitary) (diagonal (fun i=>Complex.ofReal |h.eigenvalues i|))
theorem modulus_positive {H:Matrix J J ℂ}(h:H.IsHermitian):(modulusTransfer h).PosSemidef:=by
  rw [modulusTransfer,conjStarAlgAut_apply]
  apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).mpr
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i=>(Complex.zero_le_real).mpr (abs_nonneg _))
theorem modulus_square {H:Matrix J J ℂ}(h:H.IsHermitian):(modulusTransfer h)^2=H^2:=by
  conv_rhs=>rw [h.spectral_theorem]
  unfold modulusTransfer
  rw [←map_pow,←map_pow,diagonal_pow,diagonal_pow]
  congr 2;ext i
  simp only [Pi.pow_apply,Function.comp_apply,←Complex.ofReal_pow,sq_abs]
  exact Complex.ofReal_pow _ _
def probeWeights (U:unitary (Matrix J J ℂ))(B:Matrix J J ℂ):J→ℂ:=
 fun i=>(conjStarAlgAut ℂ _ U).symm B i i
theorem probe_weights_contract (U:unitary (Matrix J J ℂ))(B:Matrix J J ℂ)(bh:‖B‖≤1)(i:J):‖probeWeights U B i‖≤1:=by
  apply (Matrix.norm_apply_le_l2_opNorm ((conjStarAlgAut ℂ _ U).symm B) i i).trans
  simpa only [conjStarAlgAut_symm_apply,←Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul] using bh
theorem inserted_trace (U:unitary (Matrix J J ℂ))(B:Matrix J J ℂ)(d:J→ℂ)(N:ℕ):
 (B*((conjStarAlgAut ℂ _ U) (diagonal d))^N).trace=∑i,probeWeights U B i*d i^N:=by
  let f:=conjStarAlgAut ℂ (Matrix J J ℂ) U
  have invariant (X:Matrix J J ℂ):(f X).trace=X.trace:=by
    simp only [f,conjStarAlgAut_apply,trace_mul_cycle _ _ (star (U:Matrix J J ℂ)),Unitary.coe_star_mul_self,one_mul]
  change (B*(f (diagonal d))^N).trace=_
  calc _=(f (f.symm B*(diagonal d)^N)).trace:=by rw [map_mul,map_pow,f.apply_symm_apply]
       _=(f.symm B*(diagonal d)^N).trace:=invariant _
       _=_:=by rw [diagonal_pow];simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Pi.pow_apply,probeWeights,f]
theorem inserted_modulus_gap {H:Matrix J J ℂ}(h:H.IsHermitian)(B:Matrix J J ℂ)(bh:‖B‖≤1)(N:ℕ){e:ℝ}
 (G:∑i,|h.eigenvalues i^N-|h.eigenvalues i|^N|≤e):
 ‖(B*H^N).trace-(B*(modulusTransfer h)^N).trace‖≤e:=by
  let x:=h.eigenvalues;let U:=h.eigenvectorUnitary
  have a:(B*H^N).trace=∑i,probeWeights U B i*(x i:ℂ)^N:=by
    conv_lhs=>rw [h.spectral_theorem]
    exact inserted_trace U B _ N
  rw [a,modulusTransfer,inserted_trace]
  exact thermal_probe_gap x _ (probe_weights_contract U B bh) N G
theorem modulus_trace {H:Matrix J J ℂ}(h:H.IsHermitian)(N:ℕ):
 ((modulusTransfer h)^N).trace=Complex.ofReal (∑i,|h.eigenvalues i|^N):=by
  have a:=inserted_trace h.eigenvectorUnitary (1:Matrix J J ℂ) (fun i=>Complex.ofReal |h.eigenvalues i|) N
  simpa only [probeWeights,map_one,one_apply_eq,one_mul,modulusTransfer,Complex.ofReal_sum,Complex.ofReal_pow] using a
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem physical_contraction_gap {t:ℝ}(ht:t∈band)(nt:eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C q:ℝ,0≤C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀ (hm : 1 ≤ m),permitted D t m →
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false)),
 let h:=transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F
 let H:=transferMatrix D F;let P:=modulusTransfer h
 ∀(n:ℕ)(B:Matrix (Fin F.size) (Fin F.size) ℂ),‖B‖≤1 →
 0<(partitionAt D (3*m+1) (t^3/4) g (n+1) (by omega)).re ∧
 ‖(B*H^(n+1)).trace-(B*P^(n+1)).trace‖ ≤ C*q^m*(P^(n+1)).trace.re:=by
  obtain ⟨C,q,c,qp,q1,Q⟩:=physical_all_clocks ht nt D g
  refine ⟨C,q,c,qp,q1,Q.mono ?_⟩
  intro m E hm ok F h H P n B bh
  obtain ⟨_,G,pos⟩:=E hm ok F n
  refine ⟨pos,?_⟩
  rw [show (P^(n+1)).trace=_ from modulus_trace h (n+1),Complex.ofReal_re]
  exact inserted_modulus_gap h B bh _ G
#print axioms modulus_positive
#print axioms modulus_square
#print axioms inserted_modulus_gap
#print axioms physical_contraction_gap
end LQG.Continuum.HanBulk

