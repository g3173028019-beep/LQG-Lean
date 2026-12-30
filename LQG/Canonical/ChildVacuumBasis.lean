import LQG.Canonical.ChildSpectralResidue
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Four distinct secular eigenvectors exhaust the packet subspace.
This is a basis statement for the parent-accessible compression, not
for the entire magnetic graph matrix. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def packetMap (κ:ℝ) (w:B→ℂ):Amp→ₗ[ℂ](B⊕Rows→ℂ) where
  toFun:=packet κ w
  map_add' a b:=by
    funext z;cases z with
    | inl q=>simp [packet,add_mul]
    | inr q=>simp [packet,add_mul,Finset.sum_add_distrib]
  map_smul' t a:=by
    funext z;cases z with
    | inl q=>simp [packet,mul_assoc]
    | inr q=>simp [packet,Finset.mul_sum,mul_assoc]
namespace InputData
structure Roots (p:InputData) where
  value:Fin 4→ℝ
  increasing:StrictMono value
  off:∀i k,value i≠p.pole k
  root:∀i,p.secular (value i)=0
theorem real_basis_exists (p:InputData) (hg:p.κ₁≠0) (hc:0<p.c₆) (hL:0<p.κ₆):Nonempty p.Roots:=by
  obtain ⟨x,⟨q0,q1,q2,q3,q4,q5⟩,off,root⟩:=p.four_roots hg hc hL
  refine ⟨⟨x,?_,off,root⟩⟩
  exact Fin.strictMono_iff_lt_succ.mpr (fun i=>by fin_cases i <;>dsimp <;>linarith)
namespace Roots
variable {p:InputData} (r:p.Roots)
theorem independent (w:B→ℂ) (hw:gauss leg w) (wn:w≠0):
    LinearIndependent ℂ (fun i=>p.amplitudes (r.value i)):=by
  apply LinearIndependent.of_comp (packetMap p.κ₁ w)
  apply Module.End.eigenvectors_linearIndependent' p.matrix.mulVecLin (fun i=>(r.value i:ℂ))
    (Complex.ofReal_injective.comp r.increasing.injective)
  intro i;constructor
  · exact Module.End.mem_eigenspace_iff.mpr (p.secular_state _ (r.off i) (r.root i) _ hw)
  · exact p.state_nonzero _ _ wn
theorem expands (w:B→ℂ) (hw:gauss leg w) (wn:w≠0):
    ∃a:Fin 4→ℂ,(∑i:Fin 4,a i •p.eigenstate (r.value i) w)=vacuum w:=by
  have dim:Fintype.card (Fin 4)=Module.finrank ℂ Amp:=by
    simp [Amp,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  let E:=basisOfLinearIndependentOfCardEqFinrank (r.independent w hw wn) dim
  have ex(i:Fin 4):E i=p.amplitudes (r.value i):=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨fun i=>E.repr input i,?_⟩
  have h:=congrArg (packetMap p.κ₁ w) (E.sum_repr input)
  simp only [map_sum,map_smul,ex] at h
  exact h.trans (old_packet _ _)
theorem orthogonal (i j:Fin 4) (ij:i≠j) (w:B→ℂ) (hw:gauss leg w):
    star (p.eigenstate (r.value i) w) ⬝ᵥp.eigenstate (r.value j) w=0:=by
  let v:=p.eigenstate (r.value i) w;let u:=p.eigenstate (r.value j) w
  have hi:p.matrix*ᵥv=(r.value i:ℂ) •v:=p.secular_state _ (r.off i) (r.root i) _ hw
  have hj:p.matrix*ᵥu=(r.value j:ℂ) •u:=p.secular_state _ (r.off j) (r.root j) _ hw
  have H:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
  have h:=adjacent p.matrix v u
  rw [H.eq,hi,hj,dotProduct_smul] at h
  have a:star ((r.value i:ℂ) •v)=(r.value i:ℂ) •star v:=by
    funext q;simp [Complex.star_def,mul_comm]
  rw [a,smul_dotProduct] at h
  have c:(r.value j:ℂ)-(r.value i:ℂ)≠0:=sub_ne_zero.mpr (Complex.ofReal_injective.ne (r.increasing.injective.ne ij.symm))
  apply (mul_eq_zero.mp (show ((r.value j:ℂ)-(r.value i:ℂ))*(star v ⬝ᵥu)=0 by linear_combination h)).resolve_left c
end Roots
end InputData
#print axioms InputData.Roots.independent
#print axioms InputData.Roots.expands
#print axioms InputData.Roots.orthogonal
end
end LQG.Canonical.ChildOpen
