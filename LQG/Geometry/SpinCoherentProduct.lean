import LQG.Kinematics.PhysicalSpinCasimir

namespace LQG.Geometry.SpinCoherentProduct
noncomputable section
open Matrix Finset
open Lightlike.SU2
open LQG.Kinematics.Graph.SpinDiff
variable {n:ℕ}

def productVec (v:Fin n→Fin 2→ℂ) : Str n→ℂ := fun s=>∏ i,v i (s i)
def pure (n:ℕ) (u:Fin 2→ℂ) := productVec (fun _ : Fin n=>u)

theorem tensor_action (a:Fin n→Two) (v:Fin n→Fin 2→ℂ) :
    tensor a*ᵥproductVec v=productVec (fun i=>a i*ᵥv i) := by
  funext s
  change (∑ t:Str n,(∏ i,a i (s i) (t i))*(∏ i,v i (t i)))=∏ i,∑ c:Fin 2,a i (s i) c*v i c
  simp only [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:Fin n) (c:Fin 2)=>a i (s i) c*v i c)).symm

theorem product_inner (v w:Fin n→Fin 2→ℂ) :
    star (productVec v) ⬝ᵥ productVec w=∏ i,star (v i) ⬝ᵥ w i := by
  change (∑ s:Str n,star (∏ i,v i (s i))*(∏ i,w i (s i)))=∏ i,∑ c:Fin 2,star (v i c)*w i c
  simp only [star_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:Fin n) (c:Fin 2)=>star (v i c)*w i c)).symm

theorem pure_sym (n:ℕ) (u:Fin 2→ℂ) : IsSym (pure n u) := by
  intro σ s
  exact Equiv.prod_comp σ (fun i=>u (s i))

def coherent (n:ℕ) (u:Fin 2→ℂ) : Fin (n+1)→ℂ := (emb n)ᴴ*ᵥpure n u

theorem coherent_emb (n:ℕ) (u:Fin 2→ℂ) : emb n*ᵥcoherent n u=pure n u := by
  have h : pure n u∈symSubspace n := pure_sym n u
  rw [symSubspace_eq_range] at h
  obtain ⟨v,hv⟩ := h
  change emb n*ᵥv=pure n u at hv
  have hc : coherent n u=v := by
    unfold coherent
    rw [←hv,mulVec_mulVec,emb_conjTranspose_mul_emb,one_mulVec]
  rw [hc,hv]

theorem embed_inner (n:ℕ) (v w:Fin (n+1)→ℂ) :
    star (emb n*ᵥv) ⬝ᵥ (emb n*ᵥw)=star v ⬝ᵥ w := by
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,emb_conjTranspose_mul_emb,one_mulVec]

theorem coherent_norm (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) :
    star (coherent n u) ⬝ᵥ coherent n u=1 := by
  rw [←embed_inner n,coherent_emb,pure,product_inner]
  simp only [hu,prod_const_one]

def mean (u:Fin 2→ℂ) (a:Two) := star u ⬝ᵥ (a*ᵥu)
def measured (n:ℕ) (u:Fin 2→ℂ) (A:Big n) := star (pure n u) ⬝ᵥ (A*ᵥpure n u)

theorem tensor_moment (a:Fin n→Two) (u:Fin 2→ℂ) : measured n u (tensor a)=∏ i,mean u (a i) := by
  unfold measured pure
  rw [tensor_action,product_inner]
  rfl

theorem mean_one (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) : mean u 1=1 := by simp only [mean,one_mulVec,hu]

theorem slot_mean (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (i:Fin n) (a:Two) :
    measured n u (slot i a)=mean u a := by
  rw [slot,tensor_moment]
  have h (k:Fin n) : mean u (oneAt i a k) = if k=i then mean u a else 1 := by
    by_cases hk:k=i <;> simp only [oneAt,hk,if_true,if_false,mean_one u hu]
  simp_rw [h]
  exact Fintype.prod_ite_eq' i (fun _=>mean u a)

theorem diff_slot_mean (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (i j:Fin n) (hij:i≠j) (a b:Two) :
    measured n u (slot i a*slot j b)=mean u a*mean u b := by
  rw [slot,slot,tensor_mul,tensor_moment]
  have h (k:Fin n) : mean u (oneAt i a k*oneAt j b k)=
      (if k=i then mean u a else 1)*(if k=j then mean u b else 1) := by
    by_cases hi:k=i
    · subst k; simp [oneAt,hij]
    · by_cases hj:k=j
      · subst k; simp [oneAt,hij.symm]
      · simp [oneAt,hi,hj,mean_one u hu]
  simp_rw [h]
  rw [prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq']

theorem pair_mean (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (i j:Fin n) (a:Two) :
    measured n u (slot i a*slot j a)= (mean u a)^2+if i=j then mean u (a*a)-(mean u a)^2 else 0 := by
  by_cases hij:i=j
  · subst j;rw [slot_mul,slot_mean u hu];simp
  · rw [diff_slot_mean u hu i j hij];simp [hij,pow_two]

theorem full_mean (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (a:Two) :
    measured n u (full n a)=(n:ℂ)*mean u a := by
  calc
    _ = ∑ i:Fin n,measured n u (slot i a) := by simp only [measured,full,sum_mulVec,dotProduct_sum]
    _ = _ := by simp [slot_mean u hu,nsmul_eq_mul]

theorem full_second (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (a:Two) :
    measured n u (full n a*full n a)=(n:ℂ)*mean u (a*a)+((n:ℂ)^2-n)*(mean u a)^2 := by
  calc
    _ = ∑ i:Fin n,∑ j:Fin n,measured n u (slot i a*slot j a) := by
      simp only [measured,full,sum_mul_sum,sum_mulVec,dotProduct_sum]
    _ = _ := by simp [pair_mean u hu,Finset.sum_add_distrib,nsmul_eq_mul]; ring

theorem embed_small (n:ℕ) (a:Two) (v:Fin (n+1)→ℂ) :
    emb n*ᵥ(small n a*ᵥv)=full n a*ᵥ(emb n*ᵥv) := by
  rw [mulVec_mulVec,←full_intertwine,←mulVec_mulVec]

theorem coherent_mean (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (a:Two) :
    star (coherent n u) ⬝ᵥ (small n a*ᵥcoherent n u)=(n:ℂ)*mean u a := by
  rw [←embed_inner n,embed_small,coherent_emb]
  exact full_mean n u hu a

theorem coherent_second (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (a:Two) :
    star (coherent n u) ⬝ᵥ ((small n a*small n a)*ᵥcoherent n u)=
      (n:ℂ)*mean u (a*a)+((n:ℂ)^2-n)*(mean u a)^2 := by
  rw [←embed_inner n,←mulVec_mulVec,embed_small,embed_small,coherent_emb,mulVec_mulVec]
  exact full_second n u hu a

#print axioms coherent_emb
#print axioms coherent_norm
#print axioms coherent_mean
#print axioms coherent_second
end
end LQG.Geometry.SpinCoherentProduct
