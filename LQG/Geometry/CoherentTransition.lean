import LQG.Geometry.CoherentGraspReadout

namespace LQG.Geometry.CoherentTransition
noncomputable section
open Matrix Finset Complex
open Lightlike.SU2
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.Graph.Spin
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.SpinCoherentProduct
open LQG.Geometry.CoherentGraspReadout (coherent_ray)
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)

def transition (u v:Fin 2→ℂ) (a:Two) : ℂ := star u ⬝ᵥ(a*ᵥv)
def tensorTransition (n:ℕ) (u v:Fin 2→ℂ) (a:Big n) := star (pure n u) ⬝ᵥ(a*ᵥpure n v)

theorem slot_transition (n:ℕ) (u v:Fin 2→ℂ) (i:Fin (n+1)) (a:Two) :
    tensorTransition (n+1) u v (slot i a)=transition u v a*(star u ⬝ᵥv)^n := by
  unfold tensorTransition SpinCoherentProduct.pure slot
  rw [tensor_action,product_inner]
  have h (j:Fin (n+1)) : star u ⬝ᵥ(oneAt i a j*ᵥv)=if j=i then transition u v a else star u ⬝ᵥv := by
    by_cases hj:j=i <;> simp [oneAt,hj,transition]
  simp_rw [h]
  rw [←Finset.prod_erase_mul univ (fun j=>if j=i then transition u v a else star u ⬝ᵥv) (mem_univ i)]
  have hh : (∏ j∈univ.erase i,if j=i then transition u v a else star u ⬝ᵥv)=(star u ⬝ᵥv)^n := by
    calc
      _ = ∏ _j∈univ.erase i,star u ⬝ᵥv := by apply Finset.prod_congr rfl;intro j hj;simp [(Finset.mem_erase.mp hj).1]
      _ = _ := by simp [Finset.card_erase_of_mem]
  rw [hh,if_pos rfl,mul_comm]

theorem full_transition (n:ℕ) (u v:Fin 2→ℂ) (a:Two) :
    tensorTransition (n+1) u v (full (n+1) a)=(n+1:ℂ)*transition u v a*(star u ⬝ᵥv)^n := by
  calc
    _ = ∑ i:Fin (n+1),tensorTransition (n+1) u v (slot i a) := by simp only [tensorTransition,full,sum_mulVec,dotProduct_sum]
    _ = _ := by simp [slot_transition,nsmul_eq_mul];ring

theorem small_transition (n:ℕ) (u v:Fin 2→ℂ) (a:Two) :
    star (coherent (n+1) u) ⬝ᵥ(small (n+1) a*ᵥcoherent (n+1) v)=
      (n+1:ℂ)*transition u v a*(star u ⬝ᵥv)^n := by
  rw [←embed_inner (n+1),embed_small,coherent_emb,coherent_emb]
  exact full_transition n u v a

theorem magnetic_transition (n:ℕ) (g h:SU2) (a:Axis) :
    star (fun m=>D (n+1) g m 0) ⬝ᵥ(localSpin (n+1) a*ᵥ(fun m=>D (n+1) h m 0))=
      (n+1:ℂ)*transition (fun i=>g.val i 0) (fun i=>h.val i 0) (half (index a))*herm (ray g) (ray h)^n := by
  rw [←coherent_ray,←coherent_ray]
  change star (coherent (n+1) (fun i=>g.val i 0)) ⬝ᵥ(small (n+1) (half (index a))*ᵥcoherent (n+1) (fun i=>h.val i 0))=_
  rw [small_transition]
  have h0 : (star (fun i:Fin 2=>g.val i 0) ⬝ᵥ(fun i:Fin 2=>h.val i 0))=herm (ray g) (ray h) := by
    simp [dotProduct,Fin.sum_univ_two,herm,ray]
  rw [h0]

#print axioms slot_transition
#print axioms full_transition
#print axioms magnetic_transition
end
end LQG.Geometry.CoherentTransition
