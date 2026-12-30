import LQG.Geometry.CGChannelUnitary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LQG.Geometry.CGPhysicalDecomposition
noncomputable section
open Matrix Finset
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (PairIndex Channel sizeAt Coupled magneticCoupling)
open LQG.Geometry.CGChannelMatrix
open LQG.Geometry.CGChannelUnitary

def channelMat (a b:ℕ) (k:Channel a b) : Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ := Classical.choose (isometric_channel a b k)

theorem channel_isometry (a b:ℕ) (k:Channel a b) : (channelMat a b k)ᴴ*channelMat a b k=1 := (Classical.choose_spec (isometric_channel a b k)).1

theorem channel_intertwines (a b:ℕ) (k:Channel a b) (g:SU2) : pairD a b g*channelMat a b k=channelMat a b k*D (sizeAt a b k) g := (Classical.choose_spec (isometric_channel a b k)).2 g

def coupling (a b:ℕ) : Matrix (PairIndex a b) (Coupled a b) ℂ := fun p q=>channelMat a b q.1 p q.2

theorem coupling_left (a b:ℕ) : (coupling a b)ᴴ*coupling a b=1 := by
  ext i j
  rcases i with ⟨k,m⟩
  rcases j with ⟨l,n⟩
  by_cases hk:k=l
  · subst l
    have h := congrArg (fun A:Matrix (Fin (sizeAt a b k+1)) (Fin (sizeAt a b k+1)) ℂ=>A m n) (channel_isometry a b k)
    simpa [coupling,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h
  · have h := channels_orthogonal k l hk (channelMat a b k) (channelMat a b l) (channel_intertwines a b k) (channel_intertwines a b l)
    have hh:=congrArg (fun A:Matrix (Fin (sizeAt a b k+1)) (Fin (sizeAt a b l+1)) ℂ=>A m n) h
    have hn : (⟨k,m⟩:Coupled a b)≠⟨l,n⟩ := fun he=>hk (congrArg Sigma.fst he)
    simpa [coupling,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,hn] using hh

theorem coupling_injective (a b:ℕ) : Function.Injective (coupling a b).mulVecLin := by
  intro v w h
  change coupling a b*ᵥv=coupling a b*ᵥw at h
  have hh:=congrArg (fun u=>(coupling a b)ᴴ*ᵥu) h
  simpa only [mulVec_mulVec,coupling_left,one_mulVec] using hh

theorem coupling_surjective (a b:ℕ) : Function.Surjective (coupling a b).mulVecLin := by
  have hdim : Module.finrank ℂ (Coupled a b→ℂ)=Module.finrank ℂ (PairIndex a b→ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (magneticCoupling a b).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (coupling_injective a b)

theorem coupling_right (a b:ℕ) : coupling a b*(coupling a b)ᴴ=1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v,hv⟩:=coupling_surjective a b w
  change coupling a b*ᵥv=w at hv
  calc
    _=coupling a b*ᵥ((coupling a b)ᴴ*ᵥ(coupling a b*ᵥv)) := by rw [hv,mulVec_mulVec]
    _=coupling a b*ᵥv := by
      have hh : (coupling a b)ᴴ*ᵥ(coupling a b*ᵥv)=v := by
        rw [mulVec_mulVec,coupling_left,one_mulVec]
      rw [hh]
    _=_ := by rw [hv,one_mulVec]

def coupledD (a b:ℕ) (g:SU2) : Matrix (Coupled a b) (Coupled a b) ℂ := fun p q=>
  if h:p.1=q.1 then D (sizeAt a b p.1) g p.2 (h.symm▸q.2) else 0

theorem coupling_intertwines (a b:ℕ) (g:SU2) : pairD a b g*coupling a b=coupling a b*coupledD a b g := by
  ext p q
  rcases q with ⟨k,j⟩
  have h := congrArg (fun A:Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ=>A p j) (channel_intertwines a b k g)
  change (pairD a b g*channelMat a b k) p j=_ at h
  change (pairD a b g*channelMat a b k) p j=(coupling a b*coupledD a b g) p ⟨k,j⟩
  rw [h]
  let F (l:Channel a b) (i:Fin (sizeAt a b l+1)) : ℂ :=
    channelMat a b l p i*(if h:l=k then D (sizeAt a b l) g i (h.symm▸j) else 0)
  change (∑ l : Fin (sizeAt a b k+1), channelMat a b k p l * D (sizeAt a b k) g l j) =
    ∑ q : Coupled a b, F q.1 q.2
  have hh := Fintype.sum_sigma' (f:=F)
  rw [hh]
  have he : (∑ l:Channel a b,∑i:Fin (sizeAt a b l+1),F l i)=∑i:Fin (sizeAt a b k+1),channelMat a b k p i*D (sizeAt a b k) g i j := by
    rw [Finset.sum_eq_single k]
    · simp [F]
    · intro l _ ne;simp [F,ne]
    · simp
  exact he.symm

theorem physical_decomposition (a b:ℕ) (g:SU2) : pairD a b g=coupling a b*coupledD a b g*(coupling a b)ᴴ := by
  rw [←coupling_intertwines,Matrix.mul_assoc,coupling_right,Matrix.mul_one]

#print axioms coupling_left
#print axioms coupling_intertwines
#print axioms physical_decomposition
end
end LQG.Geometry.CGPhysicalDecomposition
