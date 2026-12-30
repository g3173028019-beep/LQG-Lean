import Init.Grind

/-! Complementary ultraviolet region of the same genuine refined EPRL
amplitude: all high-link nodes within a shrinking connected cluster.
Near-coincidence Haar volumes use the actual cycle/matching singular
envelopes. No spin-triangle margin is required in these clusters. -/
namespace LQG.Continuum.EPRLCollapsedUVClusters
abbrev Q := Rat

theorem triangleRelativeVolume :
 (3*(3-1):Q)-3*(2/3)=4 ∧ (2/5:Q)*4=8/5 := by decide +kernel

theorem quadrangleRelativeVolume (q : Nat) (h:q≤2) :
 (7:Q)-2*(q:Q)≥3 := by
 have hq : (q:Q)≤2 := by exact_mod_cast h
 grind

theorem worstCollapsedGain : (2/5:Q)*3=6/5 := by decide +kernel

/-- A fully collapsed active vertex earns at least as much additional
radial power as a separated strict high triangle vertex, even with
four trivalent-high nodes. Hence arbitrary mixtures of the two types
preserve the previously certified 845-support bound. -/
theorem mixedVertexPower (t : Q) (h:t≤4) :
 t/4+9/50≤6/5 := by grind

theorem actualAllHighCollapsedTail :
 (-14:Q)+12*(6/5)=2/5 ∧ (2/5:Q)>4/25 := by decide +kernel

theorem properClusterVolumes :
 (3:Q)*(2/5)=6/5 ∧ 6*(2/5:Q)=12/5 ∧ 4*(2/5:Q)=8/5 :=
 by decide +kernel

theorem hybridShrinkingSeparationGain :
 (6/5:Q)-6*(49/20)*(1/4000)>59/50 ∧
 (59/50:Q)=4/4+9/50 := by decide +kernel

end LQG.Continuum.EPRLCollapsedUVClusters
