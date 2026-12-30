import LQG.SpinFoam.TetraChannelRank
import LQG.SpinFoam.RepairMagneticCarrierTrace

/-! Actual normalized invariant one-leg Schur marginal used in the
CP18 positive projector matching and cap-isometry estimates.
The true four-leg tensor and its normalized magnetic Haar action are
the original TetraHaarEdge definitions. -/
namespace LQG.SpinFoam.Edge
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 10000
attribute [local irreducible] D action

abbrev RestIx(s:Spins):=∀i:Fin 3,Fin (s i.succ+1)
abbrev FirstIx(s:Spins):=Fin (s 0+1)
def asRow(s:Spins)(v:Ix s → ℂ):Matrix (FirstIx s) (RestIx s) ℂ :=
  Matrix.of fun i r=>v (Fin.cons i r)

def restAction(s:Spins)(g:SU2):Matrix (RestIx s) (RestIx s) ℂ :=
  Matrix.of fun p q=>∏i:Fin 3,D (s i.succ) g (p i) (q i)

lemma restAction_unitary(s:Spins)(g:SU2):
    (restAction s g)ᴴ*restAction s g=1 := by
  classical
  ext p q
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,restAction,Matrix.of_apply,star_prod,
    ←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i:Fin 3)(r:Fin (s i.succ+1))=>
    star (D (s i.succ) g r (p i))*D (s i.succ) g r (q i))]
  have he(i:Fin 3):(∑r:Fin (s i.succ+1),star (D (s i.succ) g r (p i))*
      D (s i.succ) g r (q i))=if p i=q i then 1 else 0 := by
    have H:=congrArg (fun M:Matrix (Fin (s i.succ+1)) (Fin (s i.succ+1)) ℂ=>M (p i) (q i))
      (Dstar (s i.succ) g)
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using H
  simp_rw [he]
  by_cases H:p=q
  · subst q; simp
  · have hne:∃i,p i≠q i:=by
      by_contra! H'
      exact H (funext H')
    obtain ⟨i,hi⟩:=hne
    rw [Matrix.one_apply,if_neg H]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma transpose_rest_unitary(s:Spins)(g:SU2):
    (restAction s g)ᵀ*((restAction s g)ᵀ)ᴴ=1 := by
  have h:=congrArg Matrix.transpose (restAction_unitary s g)
  rw [Matrix.transpose_mul,Matrix.transpose_one] at h
  have he:((restAction s g)ᴴ)ᵀ=((restAction s g)ᵀ)ᴴ:=by
    ext i j; rfl
  rw [he] at h
  exact h

lemma actualInvariantRow(s:Spins)(v:intertwinerSpace s)(g:SU2):
    D (s 0) g*asRow s v.val*(restAction s g)ᵀ=asRow s v.val := by
  classical
  ext i r
  have Hinv:action s g *ᵥ v.val=v.val:=v.property g
  have inv:=congrFun Hinv (Fin.cons i r)
  change (∑q:Ix s,action s g (Fin.cons i r) q*v.val q)=v.val (Fin.cons i r) at inv
  have eq(q:FirstIx s×RestIx s):
      action s g (Fin.cons i r) (Fin.cons q.1 q.2)*v.val (Fin.cons q.1 q.2)=
      D (s 0) g i q.1*v.val (Fin.cons q.1 q.2)*restAction s g r q.2 := by
    simp only [action,Matrix.of_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,restAction]
    ring
  have hsum:(∑q:Ix s,action s g (Fin.cons i r) q*v.val q)=
      ∑q:FirstIx s×RestIx s,D (s 0) g i q.1*v.val (Fin.cons q.1 q.2)*restAction s g r q.2 := by
    let e:=Fin.consEquiv (fun i:Fin 4=>Fin (s i+1))
    exact (Fintype.sum_equiv e
      (fun q:FirstIx s×RestIx s=>D (s 0) g i q.1*v.val (Fin.cons q.1 q.2)*restAction s g r q.2)
      (fun q:Ix s=>action s g (Fin.cons i r) q*v.val q)
      (fun q=>by exact (eq q).symm)).symm
  rw [hsum,Fintype.sum_prod_type] at inv
  simp only [Matrix.mul_apply,Matrix.transpose_apply,asRow,Matrix.of_apply,Finset.sum_mul]
  rw [sum_comm]
  exact inv

/-- Actual one-leg reduced density of a four-leg Haar invariant. -/
def oneMarginal(s:Spins)(v:Ix s → ℂ):Matrix (FirstIx s) (FirstIx s) ℂ :=
  asRow s v*(asRow s v)ᴴ

lemma actual_marginal_fixed(s:Spins)(v:intertwinerSpace s)(g:SU2):
    D (s 0) g*oneMarginal s v.val*(D (s 0) g)ᴴ=oneMarginal s v.val := by
  let A:=D (s 0) g*asRow s v.val
  let W:=(restAction s g)ᵀ
  have he:A*W=asRow s v.val:=actualInvariantRow s v g
  have hu:W*Wᴴ=1:=transpose_rest_unitary s g
  have h1:D (s 0) g*oneMarginal s v.val*(D (s 0) g)ᴴ=A*Aᴴ:=by
    unfold A oneMarginal
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [h1]
  change A*Aᴴ=asRow s v.val*(asRow s v.val)ᴴ
  calc
    _ = (A*(W*Wᴴ))*Aᴴ := by rw [hu,Matrix.mul_one]
    _ = (A*W)*(A*W)ᴴ := by
      rw [show (A*W)ᴴ=Wᴴ*Aᴴ from Matrix.conjTranspose_mul A W]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

theorem actual_marginal_scalar(s:Spins)(v:intertwinerSpace s):
    oneMarginal s v.val=((oneMarginal s v.val).trace/((s 0:ℂ)+1)) • 1 := by
  have ht:twirl (oneMarginal s v.val)=oneMarginal s v.val:=by
    ext i j
    change (∫g,conjugate (oneMarginal s v.val) g i j ∂H)=_
    have h(g:SU2):conjugate (oneMarginal s v.val) g=oneMarginal s v.val:=actual_marginal_fixed s v g
    simp_rw [h]
    simp
  exact ht.symm.trans (twirl_diagonal _)

theorem actual_marginal_normalized(s:Spins)(v:intertwinerSpace s)
    (hv:∑p:Ix s,v.val p*conj (v.val p)=1):
    oneMarginal s v.val=(((s 0:ℂ)+1)⁻¹) • 1 := by
  have ht:(oneMarginal s v.val).trace=1:=by
    unfold oneMarginal Matrix.trace
    simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,asRow,Matrix.of_apply,
      Complex.star_def]
    rw [←Fintype.sum_prod_type (f:=fun q:FirstIx s×RestIx s=>
      v.val (Fin.cons q.1 q.2)*conj (v.val (Fin.cons q.1 q.2)))]
    let e:=Fin.consEquiv (fun i:Fin 4=>Fin (s i+1))
    exact (Fintype.sum_equiv e _ _ (fun q=>rfl)).trans hv
  rw [actual_marginal_scalar,ht,one_div]

#print axioms actualInvariantRow
#print axioms actual_marginal_normalized
end
end LQG.SpinFoam.Edge
