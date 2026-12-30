import LQG.SpinFoam.RepairCompactChartWeighted

/-! Surjective unitary identification of the original homogeneous
principal-series plane with the actual compact fixed-charge carrier.
The measured chart, actual fibre identity, physical phase multiplier
and all higher magnetic columns are used explicitly. -/
noncomputable section
namespace LQG.SpinFoam.CompactChartMeasure
open MeasureTheory Complex Matrix Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactCarrierChart
open scoped InnerProductSpace
set_option maxHeartbeats 250000

theorem original_weight_equiv (n:ℕ) (p θ:ℝ) (g:SU2) :
    liftWeight n p (g*torusExp θ)=phase (n:ℤ) θ*liftWeight n p g := by
  have hpow:((Circle.exp θ:Circle):ℂ)^n=phase (n:ℤ) θ := by
    rw [Circle.coe_exp,←Complex.exp_nat_mul]
    unfold phase
    push_cast
    ring
  unfold liftWeight
  rw [torusExp_circle,right_phase_circle,right_coord_circle,mul_pow,hpow]
  ring

theorem actual_plane_charge (n:ℕ) (p:ℝ) (f:Plane) :
    planeToCompact n p f∈chargeSpace (n:ℤ) := by
  intro θ
  apply Lp.ext
  have h0:=Lp.coeFn_compMeasurePreserving (planeToCompact n p f) (measurePreserving_mul_right H (torusExp θ))
  have h1:=(measurePreserving_mul_right H (torusExp θ)).quasiMeasurePreserving.ae_eq_comp
    (planeToCompact_ae n p f)
  have h2:=Lp.coeFn_smul (phase (n:ℤ) θ) (planeToCompact n p f)
  have h3:=planeToCompact_ae n p f
  filter_upwards [h0,h1,h2,h3] with g hg0 hg1 hg2 hg3
  change (Lp.compMeasurePreserving (fun x:SU2=>x*torusExp θ) (measurePreserving_mul_right H (torusExp θ))
    (planeToCompact n p f):Hilbert) g=_
  rw [hg0,hg1,hg2]
  change liftWeight n p (g*torusExp θ)*f (coord (g*torusExp θ))=
      phase (n:ℤ) θ*(planeToCompact n p f:Hilbert) g
  rw [hg3,original_weight_equiv,show coord (g*torusExp θ)=coord g by
    rw [torusExp_circle,right_coord_circle]]
  ring

def selectedChart (n:ℕ) (p:ℝ) (s:Selected (n:ℤ)) : Plane :=
  chartColumn s.val.twiceJ p s.val.src s.val.tgt

theorem chartColumn_ae (l:ℕ) (p:ℝ) (i j:I l) :
    chartColumn l p i j=ᵐ[volume] fun z=>((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)*rawColumn l p i j z := by
  unfold chartColumn
  filter_upwards [Lp.coeFn_smul ((Real.sqrt ((l:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)
      ((rawColumn_mem l p i j).toLp _),MemLp.coeFn_toLp (rawColumn_mem l p i j)] with z h1 h2
  simp only [Pi.smul_apply,smul_eq_mul,h2] at h1
  exact h1

/-- Every actual higher selected chart column maps exactly to the
corresponding genuine compact normalized Haar column. -/
theorem actual_selected_transport (n:ℕ) (p:ℝ) (s:Selected (n:ℤ)) :
    planeToCompact n p (selectedChart n p s)=CompactCarrier.state s.val := by
  apply Lp.ext
  have h1:=planeToCompact_ae n p (selectedChart n p s)
  have h2:=chart_quasiPreserving.ae_eq_comp
    (chartColumn_ae s.val.twiceJ p s.val.src s.val.tgt)
  have h3:=Lp.coeFn_smul (CompactCarrier.scale s.val) (embedding (coefficientC s.val))
  have h4:=ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H (coefficientC s.val)
  filter_upwards [h1,h2,h3,h4,chart_pole_null] with g hg1 hg2 hg3 hg4 hg
  simp only [Pi.smul_apply,smul_eq_mul] at hg3
  rw [hg1]
  change liftWeight n p g * selectedChart n p s (coord g) = (CompactCarrier.scale s.val•embedding (coefficientC s.val):Hilbert) g
  change selectedChart n p s (coord g)=_ at hg2
  rw [hg2,hg3,hg4]
  change liftWeight n p g*
      (((Real.sqrt ((s.val.twiceJ:ℝ)+1)/Real.sqrt Real.pi:ℝ):ℂ)*
      rawColumn s.val.twiceJ p s.val.src s.val.tgt (coord g)) = _ 
  -- reassociate the scalar amplitude before using the exact fibre
  unfold liftWeight rawColumn CompactCarrier.scale
  change _= (Real.sqrt (s.val.twiceJ+1):ℝ)*coefficient s.val g
  rw [actual_section_column n s g hg]
  unfold coefficient
  have hphase : phaseWeight p (1+‖coord g‖^2)≠0 := by
    unfold phaseWeight
    exact div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (by positivity : (0:ℝ)<1+‖coord g‖^2).ne')
  have hpi : (Real.sqrt Real.pi:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp [hphase,hpi]

def planeToCharge (n:ℕ) (p:ℝ) : Plane→ₗᵢ[ℂ]chargeSpace (n:ℤ) where
  toFun f := ⟨planeToCompact n p f,actual_plane_charge n p f⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)
  norm_map' f := (planeToCompact n p).norm_map f

/-- Actual surjectivity follows because the original compact
fixed-charge space is exhausted by the selected Haar basis, and
each such basis vector is the exact image of its true higher
principal-series chart column. -/
theorem actual_planeToCharge_surjective (n:ℕ) (p:ℝ) :
    Function.Surjective (planeToCharge n p) := by
  let K := (planeToCompact n p).toLinearMap.range
  have hclosed : IsClosed (K:Set Hilbert) := (planeToCompact n p).isometry.isClosedEmbedding.isClosed_range
  have hspan : Submodule.span ℂ (Set.range (selectedState (n:ℤ)))≤K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact ⟨selectedChart n p s,actual_selected_transport n p s⟩
  have hclosure := (Submodule.span ℂ (Set.range (selectedState (n:ℤ)))).topologicalClosure_minimal hspan hclosed
  intro x
  have hx : x.val∈K := hclosure (by rw [exact_charge_decomposition];exact x.property)
  obtain ⟨f,hf⟩:=hx
  exact ⟨f,Subtype.ext hf⟩

def actual_compact_plane_equiv (n:ℕ) (p:ℝ) : Plane≃ₗᵢ[ℂ]chargeSpace (n:ℤ) :=
  LinearIsometryEquiv.ofSurjective (planeToCharge n p) (actual_planeToCharge_surjective n p)

#print axioms actual_plane_charge
#print axioms actual_selected_transport
#print axioms actual_compact_plane_equiv
end LQG.SpinFoam.CompactChartMeasure
