import LQG.Kinematics.UnitarySurfaceFlux
/-! A surface flux acts on a continuous finite chart through a larger but
still finite collection of actual edge and split-edge transports. Strong
continuity on these charts follows from compactness of the finite target,
not any asserted regularity of configurations in physical space. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open MeasureTheory SpinAxis
set_option backward.isDefEq.respectTransparency false
theorem curve_cont (d:Direction) : Continuous (curve d) := by
  apply Continuous.subtype_mk
  apply continuous_matrix; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [curve,pairMat,spinA,spinB,Complex.mk_eq_add_mul_I] <;> fun_prop

abbrev Triple (J : Finset Segment) := (Atoms J→SU2) × (Atoms J→SU2) × (Atoms J→SU2)
def readings (n:Plane) (J:Finset Segment) (a:Segment→SU2) : Triple J :=
  ((canonicalGrid J).flat a,
    (fun i=>let s := (canonicalGrid J).segment i; a (s.1,hit n s.1 s.2)),
    (fun i=>let s := (canonicalGrid J).segment i; a (hit n s.1 s.2,s.2)))
theorem readings_meas (n:Plane) (J:Finset Segment) : Measurable (readings n J) :=
  (finiteMP J).measurable.prodMk ((measurable_pi_iff.mpr fun _=>measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _=>measurable_pi_apply _))
def jointLaw (n:Plane) (J:Finset Segment) := law.map (readings n J)
theorem jointMP (n:Plane) (J:Finset Segment) : MeasurePreserving (readings n J) law (jointLaw n J) :=
  ⟨readings_meas _ _,rfl⟩
instance jointProb (n:Plane) (J:Finset Segment) : IsProbabilityMeasure (jointLaw n J) :=
  (Measure.isProbabilityMeasure_map_iff (readings_meas n J).aemeasurable).mpr inferInstance

def evolve (n:Plane) (d:Point→Direction) (J:Finset Segment) (z:ℝ×Triple J) (i:Atoms J) : SU2 :=
  let s := (canonicalGrid J).segment i
  let c := curve (d (hit n s.1 s.2)) z.1
  if 0<n s.1 then (if 0<n s.2 then z.2.1 i else z.2.2.1 i*c⁻¹*z.2.2.2 i)
    else (if 0<n s.2 then z.2.2.1 i*c*z.2.2.2 i else z.2.1 i)

theorem evolve_cont (n:Plane) (d:Point→Direction) (J:Finset Segment) : Continuous (evolve n d J) := by
  apply continuous_pi; intro i
  let s := (canonicalGrid J).segment i
  have hc : Continuous (fun z:ℝ×Triple J=>curve (d (hit n s.1 s.2)) z.1) := (curve_cont _).comp continuous_fst
  by_cases l:0<n s.1 <;> by_cases r:0<n s.2 <;>
    simp only [evolve,←show s=(canonicalGrid J).segment i from rfl,l,r,ite_true,ite_false] <;> fun_prop

theorem evolve_spec (n:Plane) (d:Point→Direction) (J:Finset Segment) (t:ℝ) (a:Segment→SU2) :
    (canonicalGrid J).flat (rotate n (fun p=>curve (d p) t) a) = evolve n d J (t,readings n J a) := rfl

def curr (n:Plane) (d:Point→Direction) (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) : C(ℝ,C(Triple J,ℂ)) :=
  (f.comp ⟨evolve n d J,evolve_cont _ _ _⟩).curry
def cuspPull (n:Plane) (J:Finset Segment) : Lp ℂ 2 (jointLaw n J) →ₗᵢ[ℂ] GlobalH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (jointMP n J)
theorem orbit_rep (n:Plane) (d:Point→Direction) (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) (t:ℝ) :
    flow n d t (finitePull J (embed f)) =
    cuspPull n J (ContinuousMap.toLp 2 (jointLaw n J) ℂ (curr n d J f t)) := by
  let g := fun p=>curve (d p) t
  have joint := jointMP n J; have flat := finiteMP J; have move := flux_haar n g
  have X := (flat.comp move).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar _) f)
  have Y := joint.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (jointLaw n J) (curr n d J f t))
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (embed f)) = Lp.compMeasurePreserving _ _ _
  rw [← Lp.compMeasurePreserving_comp_apply]; apply Lp.ext
  have L := Lp.coeFn_compMeasurePreserving (embed f) (flat.comp move)
  have R := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (jointLaw n J) ℂ (curr n d J f t)) joint
  filter_upwards [L,R,X,Y] with a aL aR aX aY
  exact aL.trans (aX.trans (aY.symm.trans aR.symm))

theorem chart_continuous (n:Plane) (d:Point→Direction) (J:Finset Segment) (f:C(Atoms J→SU2,ℂ)) :
    Continuous (fun t=>flow n d t (finitePull J (embed f))) := by
  simp only [orbit_rep]
  exact (cuspPull n J).continuous.comp ((ContinuousMap.toLp 2 (jointLaw n J) ℂ (E:=ℂ)).continuous.comp (curr n d J f).continuous)

#print axioms chart_continuous
end LQG.Kinematics.Graph.PL.Surface
