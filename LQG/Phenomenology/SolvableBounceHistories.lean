import LQG.Phenomenology.SolvableSpectralClock

/-! # Asymptotic two-time probabilities with no volume-domain hypothesis
Under the sLQC spectral realization, each bounded discrete volume interval
is finite-dimensional. Two Heisenberg large-volume projections, in their
actual chronological order, give a branch vector converging to the
initial state as the first and second clocks independently run to opposite
ends. The complementary history has norm zero and its decoherence matrix
element vanishes. No independence of measurements or self-adjoint volume
expectation is assumed (Craig–Singh, arXiv:1306.6142, §IV C).
-/
namespace LQG.Phenomenology.SolvableProb
open Filter Topology
open scoped InnerProductSpace
noncomputable section

def large (V : Submodule ℂ State) [FiniteDimensional ℂ V] (t : ℝ) (f : State) : State :=
  (clock t).symm (Vᗮ.starProjection (clock t f))

theorem large_gap (V : Submodule ℂ State) [FiniteDimensional ℂ V] (t : ℝ) (f : State) :
    ‖large V t f-f‖=‖V.starProjection (clock t f)‖ := by
  unfold large
  rw [Submodule.starProjection_orthogonal_val,(clock t).symm.map_sub,
    (clock t).symm_apply_apply]
  rw [sub_sub_cancel_left,norm_neg,(clock t).symm.norm_map]

theorem large_contraction (V : Submodule ℂ State) [FiniteDimensional ℂ V] (t : ℝ) (f g : State) :
    ‖large V t f-large V t g‖≤‖f-g‖ := by
  unfold large
  rw [←(clock t).symm.map_sub,(clock t).symm.norm_map,←map_sub,←(clock t).map_sub]
  exact (Vᗮ.norm_starProjection_apply_le _).trans_eq ((clock t).norm_map _)

def bigBig (U V : Submodule ℂ State) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (T : ℝ×ℝ) (f : State) := large V T.2 (large U T.1 f)

theorem history_gap (U V : Submodule ℂ State) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (T : ℝ×ℝ) (f : State) : ‖bigBig U V T f-f‖≤
    ‖U.starProjection (clock T.1 f)‖+‖V.starProjection (clock T.2 f)‖ := by
  calc
    _ ≤ ‖large V T.2 (large U T.1 f)-large V T.2 f‖+‖large V T.2 f-f‖ := by
      simpa only [dist_eq_norm,bigBig] using dist_triangle (large V T.2 (large U T.1 f)) (large V T.2 f) f
    _ ≤ ‖large U T.1 f-f‖+‖large V T.2 f-f‖ :=
      add_le_add (large_contraction V T.2 (large U T.1 f) f) (le_refl ‖large V T.2 f-f‖)
    _ = _ := by rw [large_gap,large_gap]

/-- Independent two-clock limit, not one clock tracking minus the other. -/
theorem history_limit (U V : Submodule ℂ State) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (f : State) : Tendsto (fun T=>bigBig U V T f)
      ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 f) := by
  have h1:=((finite_rank_escape U f).2.norm).comp
    (tendsto_fst (f:=atBot) (g:=(atTop : Filter ℝ)))
  have h2:=((finite_rank_escape V f).1.norm).comp
    (tendsto_snd (f:=(atBot : Filter ℝ)) (g:=atTop))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun T=>norm_nonneg _) (fun T=>history_gap U V T f)
  simpa [Function.comp_def] using h1.add h2

/-- Probabilities are the diagonal of the histories decoherence
functional. Including its off-diagonal entry prevents inferring a joint
probability simply by multiplying the two one-time Born probabilities. -/
theorem histories_decohere (U V : Submodule ℂ State) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    {f : State} (hn : ‖f‖=1) :
    let F:=(atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)
    Tendsto (fun T=>‖bigBig U V T f‖^2) F (𝓝 1) ∧
    Tendsto (fun T=>‖f-bigBig U V T f‖^2) F (𝓝 0) ∧
    Tendsto (fun T=>inner ℂ (bigBig U V T f) (f-bigBig U V T f)) F (𝓝 0) := by
  dsimp only
  have h:=history_limit U V f
  have hs : Tendsto (fun T=>f-bigBig U V T f) ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=f)).sub h
  exact ⟨by simpa [hn] using h.norm.pow 2,by simpa using hs.norm.pow 2,by simpa using h.inner hs⟩

end
end LQG.Phenomenology.SolvableProb

#print axioms LQG.Phenomenology.SolvableProb.history_limit
#print axioms LQG.Phenomenology.SolvableProb.histories_decohere
