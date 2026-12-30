import LQG.SpinFoam.CompressedCartan
import LQG.SpinFoam.VertexNodeGauge

/-! Identify the normalized holomorphic monomial basis used by the radial
spectral analysis with the *actual unitary* tensor-symmetric SU₂ spin
representation, including its magnetic Clebsch binomial normalization. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin Edge Laplace
open Lightlike.SU2 Complex Finset Matrix
noncomputable section

theorem down_count (n k:ℕ):clsCard n k=n.choose k:=by
  classical
  let f(s:Str n):Finset (Fin n):=univ.filter fun i=>s i=1
  have eq: (cls n k).card=((univ:Finset (Fin n)).powersetCard k).card:=by
    apply card_bij (fun s _=>f s)
    · intro s hs;apply mem_powersetCard.mpr
      exact ⟨subset_univ _,(mem_filter.mp hs).2⟩
    · intro s hs t ht H;funext i
      have prop:s i=1 ↔ t i=1:=by
        have a:i∈f s ↔ i∈f t:=by rw [H]
        simpa [f] using a
      exact (show ∀u v:Fin 2,(u=1 ↔ v=1) → u=v by decide) _ _ prop
    · intro T hT
      let s:Str n:=fun i=>if i∈T then 1 else 0
      have R:f s=T:=by ext i;by_cases h:i∈T <;>simp [f,s,h]
      have size:(f s).card=k:=R ▸ (mem_powersetCard.mp hT).2
      exact ⟨s,mem_filter.mpr ⟨mem_univ _,size⟩,R⟩
  simpa [clsCard,card_powersetCard] using eq

theorem highest_column (n:ℕ)(g:SU2)(k:MagIx n):
    D n g k 0=coherentColumn n (ray g) k:=by
  let A:=g.val;let s:=k.val
  have inner(z:Str n):(kron n A*emb n) z 0=A 0 0^(n-downs z)*A 1 0^(downs z):=by
    rw [Matrix.mul_apply,sum_eq_single (up n)]
    · rw [zero_column,if_pos rfl,mul_one,kron_apply]
      exact prod_fin_two (f:=fun j=>A j 0) z
    · intro b _ hb;rw [zero_column,if_neg hb,mul_zero]
    · simp
  have eval(z:Str n):(emb n)ᴴ k z*(kron n A*emb n) z 0=
       if z∈cls n k then nrm n k*(A 0 0^(n-k.val)*A 1 0^k.val) else 0:=by
    rw [inner,Matrix.conjTranspose_apply,emb_apply]
    by_cases h:downs z=k <;> simp [cls,h,star_nrm]
  have hp:0<(n.choose k:ℝ):=by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)
  have N:(clsCard n k:ℂ)*nrm n k=(Real.sqrt (n.choose k):ℝ):=by
    rw [nrm,down_count,←Complex.ofReal_natCast,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [←div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hp).ne',Real.mul_self_sqrt hp.le]
  change spinMat n A k 0=_
  rw [spinMat,Matrix.mul_assoc,Matrix.mul_apply];simp only [eval,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  change (clsCard n k:ℂ)*(nrm n k*(A 0 0^(n-k.val)*A 1 0^k.val))=_
  rw [←mul_assoc,N];change _=((Real.sqrt (n.choose k):ℝ):ℂ)*A 0 0^(n-k.val)*A 1 0^k.val;ring

theorem column_rotates (n:ℕ)(g h:SU2):
    coherentColumn n (act g.val (ray h))=D n g*ᵥ(coherentColumn n (ray h)):=by
  funext k
  rw [←ray_mul,←highest_column,Dmul,Matrix.mul_apply]
  change _=∑p,D n g k p*coherentColumn n (ray h) p
  simp_rw [highest_column]

#print axioms highest_column
#print axioms column_rotates
end
end LQG.SpinFoam.Magnetic
