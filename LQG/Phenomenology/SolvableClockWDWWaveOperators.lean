import LQG.Phenomenology.SolvableClockWDWCoherentLimit

/-! # Two nonperturbative sLQC wave operators on every physical state
Take limits of genuine isometric lattice readouts, not of their squared
moduli alone. Both strong limits preserve amplitude, relative phases and
the norm of every superposition; the gamma representation is fixed on a
dense core. No claim that arbitrary two-sided Fourier data lie in the
range of a positive-frequency theory. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem strong_all (past:Bool)(g:Spe):
    ∃y:RadiationSpace,Tendsto (fun τ:ℝ=>movingRead past τ g) atTop (𝓝 y):=by
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr;refine ⟨by infer_instance,?_⟩
  intro ε hε
  have e:0<ε/4:=by positivity
  obtain ⟨n,hn⟩:=((resolved_dense g).eventually (gt_mem_nhds e)).exists
  let P:=cut_resolved g n
  let v:=P.physical.toLp (cutPacket g n)
  let w:=limitingWave P past
  have d:dist g v<ε/4:=by rw [dist_comm,dist_eq_norm];exact hn
  have c:∀ᶠ τ:ℝ in atTop,dist (movingRead past τ v) w<ε/4:=(Metric.tendsto_nhds.mp (coherent_core P past)) (ε/4) e
  refine ⟨Metric.ball w (ε/2),?_,?_⟩
  · change ∀ᶠ τ:ℝ in atTop,dist (movingRead past τ g) w<ε/2
    filter_upwards [c] with τ h
    have S:=dist_triangle (movingRead past τ g) (movingRead past τ v) w
    rw [(movingRead past τ).dist_map] at S;linarith
  · intro x hx y hy
    have q:=dist_triangle x w y
    rw [dist_comm w y] at q
    change dist x w<ε/2 at hx;change dist y w<ε/2 at hy;linarith

def radiation (past:Bool):Spe→ₗᵢ[ℂ]RadiationSpace where
  toFun g:=Classical.choose (strong_all past g)
  map_add' g h:=by
    have t:=(Classical.choose_spec (strong_all past g)).add (Classical.choose_spec (strong_all past h))
    apply tendsto_nhds_unique (Classical.choose_spec (strong_all past (g+h)))
    simpa only [map_add,Pi.add_apply] using t
  map_smul' c g:=by
    have t:=(Classical.choose_spec (strong_all past g)).const_smul c
    apply tendsto_nhds_unique (Classical.choose_spec (strong_all past (c•g)))
    simpa only [map_smul,Pi.smul_apply,RingHom.id_apply] using t
  norm_map' g:=by
    have t:=(Classical.choose_spec (strong_all past g)).norm
    simp_rw [LinearIsometry.norm_map] at t
    exact tendsto_nhds_unique t tendsto_const_nhds

theorem strong_radiation (past:Bool)(g:Spe):
    Tendsto (fun τ:ℝ=>movingRead past τ g) atTop (𝓝 (radiation past g)):=Classical.choose_spec (strong_all _ _)

theorem fixed_on_gamma {f:ℝ→ℂ}(P:ResolvedInput f)(past:Bool):
    radiation past (P.physical.toLp f)=limitingWave P past:=
  tendsto_nhds_unique (strong_radiation past _) (coherent_core P past)

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.strong_radiation
#print axioms LQG.Phenomenology.ClockReturn.WDW.fixed_on_gamma
