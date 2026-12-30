import LQG.Geometry.AngleMatrix
import LQG.Geometry.HalfSpinActual

namespace LQG.Geometry.AngleNoncommuting
noncomputable section
open Matrix Finset
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.AngleMatrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def scale (k:ℕ) : ℝ := (Real.sqrt (c k))⁻¹

theorem scale_pos (k:ℕ) (hk:0<k) : 0<scale k := inv_pos.mpr (Real.sqrt_pos.mpr (c_pos _ hk))

theorem cosine_scaled (n:ι→ℕ) (i j:ι) :
    cosine n i j=((scale (n i)*scale (n j):ℝ):ℂ) • dot (geomLegs n i) (geomLegs n j) := by
  unfold cosine normalized scale
  rw [dot_scaled,Complex.ofReal_mul]

def factor (n:ι→ℕ) (t:Triple ι) : ℝ :=
  (scale (n t.1)*scale (n t.2.1))*(scale (n t.2.1)*scale (n t.2.2))

theorem cosine_commutator (n:ι→ℕ) (t:Triple ι) (hd:distinct t) :
    br (cosine n t.1 t.2.1) (cosine n t.2.1 t.2.2)=
      -((factor n t:ℂ) • (Complex.I • grasp (geomLegs n) t)) := by
  rw [cosine_scaled,cosine_scaled,br_smul_l,br_smul,dot_grasp _ t hd (legs_commute n) (geom_leg_lie n)]
  simp only [smul_neg,smul_smul,factor,Complex.ofReal_mul]
  simp only [mul_assoc]

/-- Adjacent angular observables cannot share a sharp eigenstate if the
 oriented triple flux, hence the oriented tetrahedral volume radicand,
 has a nonzero eigenvalue in that state. -/
theorem no_common_sharp (n:ι→ℕ) (t:Triple ι) (hd:distinct t)
    (hi:0<n t.1) (hj:0<n t.2.1) (hk:0<n t.2.2)
    (v:SpinBasis n→ℂ) (r:ℝ) (hr:r≠0) (hv:v≠0) (he:grasp (geomLegs n) t*ᵥv=(r:ℂ) • v) :
    ¬∃ x y:ℂ,cosine n t.1 t.2.1*ᵥv=x • v ∧ cosine n t.2.1 t.2.2*ᵥv=y • v := by
  intro h
  obtain ⟨x,y,hx,hy⟩:=h
  have hz : br (cosine n t.1 t.2.1) (cosine n t.2.1 t.2.2)*ᵥv=0 := by
    simp only [br,sub_mulVec,←mulVec_mulVec,hx,hy,mulVec_smul,smul_smul,mul_comm,sub_self]
  have hp : 0<factor n t := mul_pos (mul_pos (scale_pos _ hi) (scale_pos _ hj)) (mul_pos (scale_pos _ hj) (scale_pos _ hk))
  have hα : (factor n t:ℂ)≠0 := by exact_mod_cast hp.ne'
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  rw [cosine_commutator n t hd,neg_mulVec,smul_mulVec,smul_mulVec,he] at hz
  have hnonzero : (factor n t:ℂ) • (Complex.I • ((r:ℂ) • v))≠0 :=
    smul_ne_zero hα (smul_ne_zero Complex.I_ne_zero (smul_ne_zero hr' hv))
  exact hnonzero (neg_eq_zero.mp hz)

open LQG.Geometry.HalfSpinActual (eigenstate eigenstate_grasp eigenstate_nonzero n)

theorem physical_half_angle_incompatibility (r:ℝ) (hr:r^2=3) :
    ¬∃ x y:ℂ,cosine n 0 1*ᵥeigenstate (r:ℂ)=x • eigenstate (r:ℂ) ∧
      cosine n 1 2*ᵥeigenstate (r:ℂ)=y • eigenstate (r:ℂ) := by
  have hn : r/4≠0 := by
    intro h
    nlinarith [hr]
  exact no_common_sharp n (0,1,2) (by norm_num [distinct]) (by decide) (by decide) (by decide)
    (eigenstate (r:ℂ)) (r/4) hn (eigenstate_nonzero _) (eigenstate_grasp r hr)

#print axioms cosine_commutator
#print axioms no_common_sharp
#print axioms physical_half_angle_incompatibility
end
end LQG.Geometry.AngleNoncommuting
