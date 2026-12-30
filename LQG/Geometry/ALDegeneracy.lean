import LQG.Geometry.ALVolumeSpectral
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace LQG.Geometry.ALDegeneracy
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite
variable {m : Type} [Fintype m] [DecidableEq m]

theorem transpose_negative (A : Mat m) (hh : Aᴴ=A) (hc : cjM A=-A) : Aᵀ=-A := by
  ext i j
  have h1 : star (A j i)=A i j := congrFun (congrFun hh i) j
  have h2 : star (A j i)=-A j i := congrFun (congrFun hc j) i
  change A j i=-A i j
  rw [←h1,h2,neg_neg]

theorem odd_kernel (A : Mat m) (hh : Aᴴ=A) (hc : cjM A=-A)
    (ho : Odd (Fintype.card m)) : ∃ v:m→ℂ, v≠0 ∧ A*ᵥv=0 := by
  have h : A.det=-A.det := by
    calc
      _ = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [transpose_negative A hh hc]
      _ = _ := by rw [Matrix.det_neg,ho.neg_one_pow,neg_one_mul]
  exact Matrix.exists_mulVec_eq_zero_iff.mpr (by linear_combination (1/2:ℂ)*h)

theorem signed_independent (A : Mat m) (v w : m→ℂ) (r : ℝ)
    (hr : r≠0) (hv : v≠0) (hw : w≠0)
    (he : A*ᵥv=(r:ℂ) • v) (he' : A*ᵥw=((-r:ℝ):ℂ) • w)
    (α β : ℂ) (hz : α • v+β • w=0) : α=0 ∧ β=0 := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr
  have hmat : α • ((r:ℂ) • v)+β • (((-r:ℝ):ℂ) • w)=0 := by
    have H := congrArg (fun x=>A*ᵥx) hz
    simpa only [mulVec_add,mulVec_smul,mulVec_zero,he,he'] using H
  have hh (i : m) : α*v i=0 ∧ β*w i=0 := by
    have H1 := congrFun hz i
    have H2 := congrFun hmat i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Complex.ofReal_neg] at H1 H2
    have Hα : (r:ℂ)*(α*v i)=0 := by linear_combination ((r:ℂ)/2)*H1+(1/2:ℂ)*H2
    have Hβ : (r:ℂ)*(β*w i)=0 := by linear_combination ((r:ℂ)/2)*H1-(1/2:ℂ)*H2
    exact ⟨(mul_eq_zero.mp Hα).resolve_left hrC,(mul_eq_zero.mp Hβ).resolve_left hrC⟩
  constructor
  · by_contra hα
    apply hv; funext i
    exact (mul_eq_zero.mp (hh i).1).resolve_left hα
  · by_contra hβ
    apply hw; funext i
    exact (mul_eq_zero.mp (hh i).2).resolve_left hβ

theorem volume_pair_independent (A : Mat m) (hA : A.IsHermitian) (hc : cjM A=-A)
    (v : m→ℂ) (r : ℝ) (hr : r≠0) (hv : v≠0)
    (he : A*ᵥv=(r:ℂ) • v) :
    ALVolumeSpectral.volume A hA*ᵥv=(Real.sqrt |r|:ℂ) • v ∧
    ALVolumeSpectral.volume A hA*ᵥcjV v=(Real.sqrt |r|:ℂ) • cjV v ∧
    (∀ α β:ℂ, α • v+β • cjV v=0 → α=0 ∧ β=0) := by
  obtain ⟨he',hn⟩ := orientation_partner A hc v r he hv
  obtain ⟨h1,h2,_⟩ := ALVolumeSpectral.opposite_same_volume A hA hc v r hv he
  exact ⟨h1,h2,fun α β h=>signed_independent A _ _ r hr hv hn he he' α β h⟩

#print axioms transpose_negative
#print axioms odd_kernel
#print axioms signed_independent
#print axioms volume_pair_independent
end
end LQG.Geometry.ALDegeneracy
