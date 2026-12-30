import LQG.Canonical.CoarseTetraFlux
import LQG.Geometry.ActualVolume

/-! Orthogonal pair-spin projection as an actual magnetic matrix, not as
an externally posited two-by-two effective operator. -/
namespace LQG.Canonical.CoarseTetra
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
def flipB (s:B):B:=s ∘ Equiv.swap (0:Fin 4) 1
theorem undoes (s:B):flipB (flipB s)=s:=by funext j;simp [flipB]
def exchange:Mat B:=fun s t=>if t=flipB s then 1 else 0
theorem exchange_action (w:B→ℂ):exchange*ᵥw=swap w:=by
  funext s;change (∑t:B,(if t=flipB s then (1:ℂ) else 0)*w t)=w (flipB s)
  rw [Finset.sum_eq_single (flipB s)]
  · simp
  · intro t _ h;simp [h]
  · simp
theorem exchange_hermitian:exchange.IsHermitian:=by
  ext s t;change star (if s=flipB t then (1:ℂ) else 0)=(if t=flipB s then 1 else 0)
  have hh:s=flipB t ↔ t=flipB s:=⟨fun h=>by rw [h];exact (undoes t).symm,fun h=>by rw [h];exact (undoes s).symm⟩
  by_cases h:s=flipB t <;> simp [h,←hh,undoes]
def Pmat : Mat B:=(1/2:ℂ) •(1+exchange)
theorem project (w:B→ℂ):Pmat*ᵥw=proj w:=by
  rw [Pmat,smul_mulVec,add_mulVec,one_mulVec,exchange_action]
  funext s;simp [proj];ring
theorem Ph:Pmat.IsHermitian:=by
  unfold Pmat Matrix.IsHermitian
  rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,exchange_hermitian.eq]
  norm_num
theorem P2:Pmat*Pmat=Pmat:=by
  apply Matrix.ext_iff_mulVec.mpr;intro v;simp only [←mulVec_mulVec,project,idempotent]
def sandwich (A:Mat B):Mat B:=Pmat*A*Pmat
theorem sandwich_herm (A:Mat B) (hA:A.IsHermitian):(sandwich A).IsHermitian:=by
  unfold sandwich Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,Ph.eq,hA.eq,mul_assoc]
theorem sandwich_action (A:Mat B) (w:B→ℂ): sandwich A*ᵥw=proj (A*ᵥproj w):=by
  rw [sandwich,←mulVec_mulVec,←mulVec_mulVec,project,project]
#print axioms P2
#print axioms Ph
#print axioms sandwich_herm
end
end LQG.Canonical.CoarseTetra
