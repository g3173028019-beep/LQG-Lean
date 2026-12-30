import LQG.Geometry.CGChannelInvariant

namespace LQG.Geometry.CGChannelMatrix
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (Spins PairIndex Channel sizeAt highest)
open LQG.Geometry.ActualAL
open LQG.Geometry.OrientedVertex
open LQG.Geometry.CGChannelInvariant

instance (a b:ℕ) : Fintype (PairIndex a b) := inferInstanceAs (Fintype (Fin (a+1) × Fin (b+1)))
instance (a b:ℕ) : DecidableEq (PairIndex a b) := inferInstanceAs (DecidableEq (Fin (a+1) × Fin (b+1)))

def pairD (a b:ℕ) (g:SU2) : Matrix (PairIndex a b) (PairIndex a b) ℂ := fun p q=>D a g p.1 q.1*D b g p.2 q.2

def idx (a b c:ℕ) (p:PairIndex a b) (j:Fin (c+1)) : SpinBasis (colors a b c) := by
  refine Fin.cases (motive := fun l : Fin 4 => dim (colors a b c) l) p.1 ?_
  refine Fin.cases p.2 ?_
  refine Fin.cases j ?_
  intro l
  exact 0

def reshapeEquiv (a b c:ℕ) : SpinBasis (colors a b c) ≃ PairIndex a b×Fin (c+1) where
  toFun v := ((v 0,v 1),v 2)
  invFun q := idx a b c q.1 q.2
  left_inv v := by
    funext l
    fin_cases l
    · rfl
    · rfl
    · rfl
    · change (0:Fin 1) = v 3
      exact Subsingleton.elim _ _
  right_inv q := by rcases q with ⟨⟨p,r⟩,j⟩;rfl

def toMat {a b c:ℕ} (v:SpinBasis (colors a b c)→ℂ) : Matrix (PairIndex a b) (Fin (c+1)) ℂ := fun p j=>v (idx a b c p j)

theorem toMat_injective {a b c:ℕ} : Function.Injective (@toMat a b c) := by
  intro u v h
  funext q
  have hh := congrArg (fun M:Matrix (PairIndex a b) (Fin (c+1)) ℂ=>M ((reshapeEquiv a b c) q).1 ((reshapeEquiv a b c) q).2) h
  have he : idx a b c ((reshapeEquiv a b c) q).1 ((reshapeEquiv a b c) q).2=q := (reshapeEquiv a b c).left_inv q
  change u (idx a b c _ _)=v (idx a b c _ _) at hh
  rw [he] at hh
  exact hh

theorem toMat_zero (a b c:ℕ) : @toMat a b c 0=0 := rfl

theorem oriented_entry (a b c:ℕ) (g:SU2) (p q:PairIndex a b) (j l:Fin (c+1)) :
    orientNet (colors a b c) incoming g (idx a b c p j) (idx a b c q l)=pairD a b g p q*star (D c g j l) := by
  have h : D 0 g 0 0=1 := by rw [highest];simp
  change Lightlike.SU2.spinMat 0 g.val 0 0=1 at h
  simp [orientNet,tensor,Fin.prod_univ_four,atEnd,incoming,colors,idx,pairD,D]
  change D a g p.1 q.1 * D b g p.2 q.2 * star (D c g j l) * D 0 g 0 0 =
    D a g p.1 q.1 * D b g p.2 q.2 * star (D c g j l)
  have h0 : D 0 g 0 0 = 1 := h
  rw [h0,mul_one]

theorem reshape_action (a b c:ℕ) (g:SU2) (v:SpinBasis (colors a b c)→ℂ) :
    toMat (orientNet (colors a b c) incoming g*ᵥv)=pairD a b g*toMat v*(D c g)ᴴ := by
  ext p j
  change (∑ q:SpinBasis (colors a b c),orientNet (colors a b c) incoming g (idx a b c p j) q*v q)=_
  rw [←(reshapeEquiv a b c).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [reshapeEquiv,Equiv.symm_apply_apply,oriented_entry,toMat,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro q _
  change orientNet (colors a b c) incoming g (idx a b c p j) (idx a b c q l) * v (idx a b c q l) = _
  rw [oriented_entry]
  ring

theorem actual_intertwiner_nonzero (a b:ℕ) (k:Channel a b) :
    ∃ C:Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ,C≠0 ∧∀g:SU2,pairD a b g*C=C*D (sizeAt a b k) g := by
  let c:=sizeAt a b k
  obtain ⟨v,hv,hfixed⟩:=incoming_nonzero a b k
  let C:Matrix (PairIndex a b) (Fin (c+1)) ℂ:=toMat v
  have hC : C≠0 := by
    intro h
    apply hv
    apply toMat_injective
    exact h.trans (toMat_zero a b c).symm
  refine ⟨C,hC,?_⟩
  intro g
  have h := reshape_action a b c g v
  rw [hfixed g] at h
  change C=pairD a b g*C*(D c g)ᴴ at h
  have hh:=congrArg (fun M=>M*D c g) h.symm
  simpa only [Matrix.mul_assoc,Dstar,Matrix.mul_one] using hh

#print axioms toMat_injective
#print axioms reshape_action
#print axioms actual_intertwiner_nonzero
end
end LQG.Geometry.CGChannelMatrix
