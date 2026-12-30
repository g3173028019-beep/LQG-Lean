import LQG.SpinFoam.RepairCompactChartRadialLaw
import LQG.SpinFoam.RepairCompactChargeDecomposition
import LQG.Kinematics.FluxCartan

/-! The actual Hopf section and torus fibre in the original affine
principal-series chart. The exact physical matrix and phase
identities link every higher fixed-charge column, not just the
lowest coherent column. -/
noncomputable section
namespace LQG.SpinFoam.CompactChartMeasure
open Matrix Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.CompactCarrierChart LQG.SpinFoam.CompactCarrier
open scoped Matrix

def unitPhase (g:SU2) : ℂ := g.val 0 0/(‖g.val 0 0‖:ℂ)
theorem unitPhase_norm (g:SU2) (hg:g.val 0 0≠0) : ‖unitPhase g‖=1 :=
  LightlikePort.norm_phase hg

def phaseCircle (g:SU2) (hg:g.val 0 0≠0) : Circle :=
  ⟨unitPhase g,mem_sphere_zero_iff_norm.mpr (unitPhase_norm g hg)⟩

theorem torusExp_circle (θ:ℝ) :
    torusExp θ=Flux.torus (Circle.exp θ) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusExp,Lightlike.SU2.torus,Flux.torus,Circle.coe_exp,Circle.coe_inv,
      Complex.star_def,←Complex.exp_conj,←Complex.exp_neg,Complex.conj_ofReal]

theorem right_coord_circle (g:SU2) (u:Circle) : coord (g*Flux.torus u)=coord g := by
  unfold coord
  change (g.val*(Flux.torus u).val) 1 0/(g.val*(Flux.torus u).val) 0 0=_
  simp only [Flux.torus,Matrix.mul_diagonal,Matrix.cons_val_zero]
  exact mul_div_mul_right _ _ (Circle.coe_ne_zero u)

theorem right_phase_circle (g:SU2) (u:Circle) :
    unitPhase (g*Flux.torus u)=unitPhase g*(u:ℂ) := by
  unfold unitPhase
  change (g.val*(Flux.torus u).val) 0 0/(‖(g.val*(Flux.torus u).val) 0 0‖:ℂ)=_
  simp only [Flux.torus,Matrix.mul_diagonal,Matrix.cons_val_zero,norm_mul,Circle.norm_coe,mul_one]
  ring

private theorem opposite_entries (g:SU2) :
    g.val 0 1= -star (g.val 1 0) ∧ g.val 1 1=star (g.val 0 0) := by
  have hu:g.valᴴ*g.val=1:=Matrix.mem_unitaryGroup_iff'.mp g.property.1
  have hd:=(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  have ha:=Matrix.mul_adjugate g.val
  rw [hd,one_smul] at ha
  have hj:g.valᴴ=g.val.adjugate :=calc
    _=g.valᴴ*(g.val*g.val.adjugate):=by rw [ha,Matrix.mul_one]
    _=_:=by rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hj
  have h1:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℂ=>M 1 0) hj
  have h2:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℂ=>M 0 0) hj
  change star (g.val 0 1)= -g.val 1 0 at h1
  change star (g.val 0 0)=g.val 1 1 at h2
  exact ⟨by simpa using congrArg star h1,h2.symm⟩

theorem first_column_determines (g h:SU2)
    (h0:g.val 0 0=h.val 0 0) (h1:g.val 1 0=h.val 1 0) : g=h := by
  have hg:=opposite_entries g
  have hh:=opposite_entries h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact hg.1.trans ((by rw [h1,←hh.1] : -star (g.val 1 0)=h.val 0 1).trans rfl)
  · exact h1
  · exact hg.2.trans ((by rw [h0,←hh.2] : star (g.val 0 0)=h.val 1 1).trans rfl)

theorem coord_radius_exact (g:SU2) (hg:g.val 0 0≠0) :
    radius (coord g)=‖g.val 0 0‖⁻¹ := by
  have hpos:=norm_pos_iff.mpr hg
  have hu:=ray_unit g
  change normSq (g.val 0 0)+normSq (g.val 1 0)=1 at hu
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hu
  unfold radius coord
  rw [norm_div,div_pow]
  have he : 1+‖g.val 1 0‖^2/‖g.val 0 0‖^2=(‖g.val 0 0‖^2)⁻¹ := by
    field_simp [hpos.ne'] <;> nlinarith only [hu]
  rw [he,Real.sqrt_inv,Real.sqrt_sq hpos.le]

theorem actual_chart_fibre (g:SU2) (hg:g.val 0 0≠0) :
    g=chartLift (coord g)*Flux.torus (phaseCircle g hg) := by
  have hp:0<‖g.val 0 0‖ := norm_pos_iff.mpr hg
  have hrad:=coord_radius_exact g hg
  apply first_column_determines
  · change g.val 0 0=((chartLift (coord g)).val*(Flux.torus (phaseCircle g hg)).val) 0 0
    simp only [Flux.torus,Matrix.mul_diagonal,Matrix.cons_val_zero]
    change _=((1:ℂ)/(radius (coord g):ℂ))*unitPhase g
    rw [hrad]
    unfold unitPhase
    push_cast
    field_simp [hp.ne',hg]
  · change g.val 1 0=((chartLift (coord g)).val*(Flux.torus (phaseCircle g hg)).val) 1 0
    simp only [Flux.torus,Matrix.mul_diagonal,Matrix.cons_val_zero]
    change _=(coord g/(radius (coord g):ℂ))*unitPhase g
    rw [hrad]
    unfold unitPhase coord
    push_cast
    field_simp [hp.ne',hg]

theorem torus_circle_matrix (l:ℕ) (u:Circle) :
    D l (Flux.torus u)=Matrix.diagonal (fun j:I l=>
      (u:ℂ)^(l-j.val)*((u⁻¹:Circle):ℂ)^j.val) := by
  change Lightlike.SU2.spinMat l (Flux.torus u).val=_
  rw [Flux.torus,Lightlike.SU2.spinMat_diagonal]
  rfl

theorem actual_circle_column (n:ℕ) (s:Selected (n:ℤ)) (g:SU2) (u:Circle) :
    coefficient s.val (g*Flux.torus u)=(u:ℂ)^n*coefficient s.val g := by
  unfold coefficient
  rw [Dmul,torus_circle_matrix,Matrix.mul_diagonal]
  have hi:=actual_type_index n s
  have hminus:s.val.twiceJ-s.val.tgt.val=n+s.val.tgt.val := by omega
  rw [hminus,Circle.coe_inv,pow_add,mul_assoc ((u:ℂ)^n),←mul_pow,
    mul_inv_cancel₀ (Circle.coe_ne_zero u),one_pow,mul_one]
  ring

/-- On the actual non-pole Haar chart, each higher selected compact
column is exactly its physical circle charge times the actual
affine-section column. -/
theorem actual_section_column (n:ℕ) (s:Selected (n:ℤ)) (g:SU2) (hg:g.val 0 0≠0) :
    coefficient s.val g=unitPhase g^n*coefficient s.val (chartLift (coord g)) := by
  have hh:=actual_circle_column n s (chartLift (coord g)) (phaseCircle g hg)
  rw [←actual_chart_fibre g hg] at hh
  exact hh

#print axioms actual_chart_fibre
#print axioms actual_section_column
end LQG.SpinFoam.CompactChartMeasure
