import LQG.Geometry.HighValenceSchurChannels
import LQG.Geometry.HighValenceChannelCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LQG.Geometry.HighValencePhysicalDecomposition
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceChannelFrame (mult)
open LQG.Geometry.HighValenceChannelCount (Top AllLabel allLabel_card)
open LQG.Geometry.HighValenceSchurChannels
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def coupling (n:ι→ℕ) : Matrix (SpinBasis n) (AllLabel n) ℂ := fun p q=>channel n (q.1:ℕ) q.2.1 p q.2.2

theorem coupling_left (n:ι→ℕ) : (coupling n)ᴴ*coupling n=1 := by
  ext p q
  rcases p with ⟨c,⟨k,i⟩⟩
  rcases q with ⟨d,⟨l,j⟩⟩
  by_cases hc:c=d
  · subst d
    by_cases hk:k=l
    · subst l
      have h:=congrArg (fun A:Matrix (Fin (c.val+1)) (Fin (c.val+1)) ℂ=>A i j) (same_gram n c k k)
      simpa [coupling,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h
    · have h:=congrArg (fun A:Matrix (Fin (c.val+1)) (Fin (c.val+1)) ℂ=>A i j) (same_gram n c k l)
      have hn : (⟨c,(k,i)⟩:AllLabel n)≠⟨c,(l,j)⟩ := by
        intro h'
        apply hk
        apply Fin.ext
        exact congrArg (fun q:AllLabel n=>q.2.1.val) h'
      simpa [coupling,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,hk,hn] using h
  · have hv : (c:ℕ)≠(d:ℕ) := fun h=>hc (Fin.ext h)
    have h:=congrArg (fun A:Matrix (Fin (c.val+1)) (Fin (d.val+1)) ℂ=>A i j) (different_gram n hv k l)
    have hn : (⟨c,(k,i)⟩:AllLabel n)≠⟨d,(l,j)⟩ := fun h'=>hc (congrArg Sigma.fst h')
    simpa [coupling,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,hn] using h

theorem coupling_injective (n:ι→ℕ) : Function.Injective (coupling n).mulVecLin := by
  intro v w h
  change coupling n*ᵥv=coupling n*ᵥw at h
  have hh:=congrArg (fun z=>(coupling n)ᴴ*ᵥz) h
  simpa only [mulVec_mulVec,coupling_left,one_mulVec] using hh

theorem coupling_surjective (n:ι→ℕ) : Function.Surjective (coupling n).mulVecLin := by
  have he : Module.finrank ℂ (AllLabel n→ℂ)=Module.finrank ℂ (SpinBasis n→ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card]
    exact allLabel_card n
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (coupling_injective n)

theorem coupling_right (n:ι→ℕ) : coupling n*(coupling n)ᴴ=1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v,hv⟩:=coupling_surjective n w
  change coupling n*ᵥv=w at hv
  calc
    _=coupling n*ᵥ((coupling n)ᴴ*ᵥw) := by rw [mulVec_mulVec]
    _=coupling n*ᵥ((coupling n)ᴴ*ᵥ(coupling n*ᵥv)) := by rw [hv]
    _=coupling n*ᵥv := by
      have hh : (coupling n)ᴴ*ᵥ(coupling n*ᵥv)=v := by rw [mulVec_mulVec,coupling_left,one_mulVec]
      rw [hh]
    _=_ := by rw [hv,one_mulVec]

#print axioms coupling_left
#print axioms coupling_surjective
#print axioms coupling_right
end
end LQG.Geometry.HighValencePhysicalDecomposition
