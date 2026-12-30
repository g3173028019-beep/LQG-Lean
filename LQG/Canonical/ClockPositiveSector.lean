import LQG.Canonical.ClockVacuumVariance
/-! A nonempty positive populated subspace for the AALM local clock.
For c₄=c₆=5 all three child energies are positive. Any nonzero creation
coupling below the explicit Schur threshold leaves all four secular
levels positive, although their square-root dispersion is strictly positive. -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def inversePoleMass(p:InputData):ℝ:=∑k:Fin 3,mass k/p.pole k
theorem threshold (p:InputData):
    ∑k:Fin 3,p.weight k/p.pole k=p.κ₁^2*p.inversePoleMass:=by
  unfold weight inversePoleMass;rw [mul_sum];apply sum_congr rfl;intro k _;ring
theorem schur_positive (p:InputData) (hg:p.κ₁≠0) (d:∀k,0<p.pole k)
    (gap:p.κ₁^2*p.inversePoleMass<p.old) (x:ℝ) (hx:p.secular x=0):0<x:=by
  by_contra! xn
  have le(k:Fin 3):p.weight k/(p.pole k-x)≤p.weight k/p.pole k:=by
    exact (div_le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt xn (d k))) (d k)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (p.weight_pos hg k).le)
  have minus(k:Fin 3):p.weight k/(x-p.pole k)= -(p.weight k/(p.pole k-x)):=by
    rw [←div_neg,neg_sub]
  have b:=sum_le_sum (fun k (_:k∈(univ:Finset (Fin 3)))=>le k)
  rw [p.threshold] at b
  simp only [secular,minus,sum_neg_distrib,sub_neg_eq_add] at hx
  linarith
def incidenceFive(β g a b:ℝ):InputData:=⟨β,g,a,b,5,5⟩
theorem incidenceFive_poles (β g a b:ℝ) (hb:0<b) (k:Fin 3):
    0<(incidenceFive β g a b).pole k:=by
  have h5:(5:ℕ)≤cut k:=by fin_cases k <;> decide
  have hp:=((level_sign 5 (by decide) k).1.mpr h5)
  change 0<scale β b*realLevel 5 k
  exact mul_pos (by unfold scale SpecialLoop.rweight;positivity) hp
theorem incidenceFive_old (β g a b:ℝ) (ha:0<a):0<(incidenceFive β g a b).old:=by
  have hp:=((WedgeDynamics.incidence_sign 5 (by decide)).1.mpr (by decide))
  change 0<2*(SpecialLoop.rweight β a*WedgeDynamics.coefficient 5)
  exact mul_pos (by norm_num) (mul_pos (by unfold SpecialLoop.rweight;positivity) hp)
theorem populated_example (β a b:ℝ) (ha:0<a) (hb:0<b):
    ∃g:ℝ,0<g ∧ ∃r:(incidenceFive β g a b).Roots,
      (∀i,0<r.value i) ∧ ∀(w:B→ℂ),gauss leg w→star w ⬝ᵥw=1→
      0<r.meanRoot ∧ r.meanRoot<Real.sqrt (incidenceFive β g a b).old:=by
  let base:=incidenceFive β 0 a b
  have hd:∀k,0<base.pole k:=incidenceFive_poles β 0 a b hb
  have ho:0<base.old:=incidenceFive_old β 0 a b ha
  have hs:0<base.inversePoleMass:=by
    unfold inversePoleMass
    apply sum_pos _ univ_nonempty
    intro k _
    exact div_pos (by fin_cases k <;>norm_num [mass]) (hd k)
  let g:=Real.sqrt (base.old/(2*base.inversePoleMass))
  have hg:0<g:=Real.sqrt_pos.mpr (div_pos ho (by positivity))
  let p:=incidenceFive β g a b
  obtain ⟨r⟩:=real_basis_exists p hg.ne' (by norm_num [p,incidenceFive]) hb
  have rg:g^2*(base.inversePoleMass)=base.old/2:=by
    rw [show g^2=base.old/(2*base.inversePoleMass) from Real.sq_sqrt (by positivity)]
    field_simp [hs.ne']
  have gap:p.κ₁^2*p.inversePoleMass<p.old:=by
    change g^2*base.inversePoleMass<base.old
    linarith only [rg,ho]
  have pos(i:Fin 4):0<r.value i:=schur_positive p hg.ne' hd gap _ (r.root i)
  exact ⟨g,hg,r,pos,fun w hw u=>r.strict_root pos w hw u hg.ne'⟩
#print axioms schur_positive
#print axioms populated_example
end
end LQG.Canonical.ChildOpen.InputData
