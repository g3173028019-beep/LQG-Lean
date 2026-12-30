import LQG.Geometry.CoherentTransition

namespace LQG.Geometry.CoherentSecondTransition
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinDiff
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.SpinCoherentProduct (pure product_inner tensor_action coherent embed_inner embed_small coherent_emb)
open LQG.Geometry.CoherentTransition
open LQG.Geometry.CoherentGraspReadout (coherent_ray)
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)

theorem diff_slot_transition (n:ℕ) (u v:Fin 2→ℂ) (i j:Fin (n+2)) (hij:i≠j) (a b:Two) :
    tensorTransition (n+2) u v (slot i a*slot j b)=transition u v a*transition u v b*(star u ⬝ᵥv)^n := by
  rw [slot,slot,tensor_mul]
  unfold tensorTransition LQG.Geometry.SpinCoherentProduct.pure
  rw [tensor_action,product_inner]
  have h (k:Fin (n+2)) : star u ⬝ᵥ((oneAt i a k*oneAt j b k)*ᵥv)=
      if k=i then transition u v a else if k=j then transition u v b else star u ⬝ᵥv := by
    by_cases hi:k=i
    · subst k;simp [oneAt,hij,transition]
    · by_cases hj:k=j
      · subst k;simp [oneAt,hij.symm,transition]
      · simp [oneAt,hi,hj]
  simp_rw [h]
  let f:=fun k:Fin (n+2)=>if k=i then transition u v a else if k=j then transition u v b else star u ⬝ᵥv
  change (∏ k,f k)=_
  have hj:j∈(univ:Finset (Fin (n+2))).erase i := mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  rw [←prod_erase_mul univ f (mem_univ i),←prod_erase_mul (univ.erase i) f hj]
  have hP : (∏ k∈(univ.erase i).erase j,f k)=(star u ⬝ᵥv)^n := by
    calc
      _ = ∏ _k∈(univ.erase i).erase j,star u ⬝ᵥv := by
        apply prod_congr rfl
        intro k hk
        have hki := (mem_erase.mp (mem_erase.mp hk).2).1
        have hkj := (mem_erase.mp hk).1
        simp [f,hki,hkj]
      _ = _ := by simp [card_erase_of_mem hj,card_erase_of_mem (mem_univ i)]
  rw [hP]
  simp [f,hij.symm]
  ring

theorem pair_slot_transition (n:ℕ) (u v:Fin 2→ℂ) (i j:Fin (n+2)) (a b:Two) :
    tensorTransition (n+2) u v (slot i a*slot j b)=
      if j=i then transition u v (a*b)*(star u ⬝ᵥv)^(n+1) else transition u v a*transition u v b*(star u ⬝ᵥv)^n := by
  by_cases h:j=i
  · subst j;rw [slot_mul,if_pos rfl];exact slot_transition (n+1) u v i (a*b)
  · rw [if_neg h];exact diff_slot_transition n u v i j (Ne.symm h) a b

theorem full_second_transition (n:ℕ) (u v:Fin 2→ℂ) (a b:Two) :
    tensorTransition (n+2) u v (full (n+2) a*full (n+2) b)=
      (n+2:ℂ)*transition u v (a*b)*(star u ⬝ᵥv)^(n+1)+
      (n+2:ℂ)*(n+1:ℂ)*transition u v a*transition u v b*(star u ⬝ᵥv)^n := by
  let A:=transition u v (a*b)*(star u ⬝ᵥv)^(n+1)
  let B:=transition u v a*transition u v b*(star u ⬝ᵥv)^n
  have h (i j:Fin (n+2)) : tensorTransition (n+2) u v (slot i a*slot j b)=B+(if j=i then A-B else 0) := by
    rw [pair_slot_transition]
    by_cases hh:j=i <;> simp [hh,A,B] <;> ring
  calc
    _ = ∑ i:Fin (n+2),∑ j:Fin (n+2),tensorTransition (n+2) u v (slot i a*slot j b) := by simp only [tensorTransition,full,sum_mul_sum,sum_mulVec,dotProduct_sum]
    _ = ∑ i:Fin (n+2),∑ j:Fin (n+2),(B+(if j=i then A-B else 0)) := by simp_rw [h]
    _ = _ := by simp [sum_add_distrib,nsmul_eq_mul,A,B];ring

theorem small_second_transition (n:ℕ) (u v:Fin 2→ℂ) (a b:Two) :
    star (coherent (n+2) u) ⬝ᵥ((small (n+2) a*small (n+2) b)*ᵥcoherent (n+2) v)=
      (n+2:ℂ)*transition u v (a*b)*(star u ⬝ᵥv)^(n+1)+
      (n+2:ℂ)*(n+1:ℂ)*transition u v a*transition u v b*(star u ⬝ᵥv)^n := by
  rw [←embed_inner (n+2),←mulVec_mulVec,embed_small,embed_small,coherent_emb,coherent_emb,mulVec_mulVec]
  exact full_second_transition n u v a b

theorem magnetic_second_transition (n:ℕ) (g h:SU2) (a b:Axis) :
    star (fun m=>D (n+2) g m 0) ⬝ᵥ((localSpin (n+2) a*localSpin (n+2) b)*ᵥ(fun m=>D (n+2) h m 0))=
      (n+2:ℂ)*transition (fun i=>g.val i 0) (fun i=>h.val i 0) (half (index a)*half (index b))*herm (ray g) (ray h)^(n+1)+
      (n+2:ℂ)*(n+1:ℂ)*transition (fun i=>g.val i 0) (fun i=>h.val i 0) (half (index a))*transition (fun i=>g.val i 0) (fun i=>h.val i 0) (half (index b))*herm (ray g) (ray h)^n := by
  rw [←coherent_ray,←coherent_ray]
  change star (coherent (n+2) (fun i=>g.val i 0)) ⬝ᵥ((small (n+2) (half (index a))*small (n+2) (half (index b)))*ᵥcoherent (n+2) (fun i=>h.val i 0))=_
  rw [small_second_transition]
  have h0 : (star (fun i:Fin 2=>g.val i 0) ⬝ᵥ(fun i:Fin 2=>h.val i 0))=herm (ray g) (ray h) := by simp [dotProduct,Fin.sum_univ_two,herm,ray]
  rw [h0]

#print axioms diff_slot_transition
#print axioms full_second_transition
#print axioms magnetic_second_transition
end
end LQG.Geometry.CoherentSecondTransition
