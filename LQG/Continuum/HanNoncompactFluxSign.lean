import LQG.Continuum.HanPolarFluxTube
/-! The only unsuppressed sign of the full Lorentzian signed path integral
on an odd-sided spatially finite four-torus is the parity of six measured
physical SU(2) flux periods. No sector counts are used as probabilities. -/
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue Angular Transfer HanFace
def physicalFluxPhase {l:ℕ}(t:ℝ)(m:ℕ)(U:Links (NBox l)):ℝ:=
 if Odd (l+1) ∧ (∑p:Fin 6,Sheet.Twist.flux (Sheet.asLinks U) (Sheet.planes p).1 (Sheet.planes p).2)≠0 then Sheet.cutoffPhase t m else 1
theorem physical_flux_unit {l:ℕ}(t:ℝ)(m:ℕ)(U:Links (NBox l)):|physicalFluxPhase t m U|=1:=by
  unfold physicalFluxPhase;split
  · exact Sheet.polarity_abs _
  · norm_num
theorem flux_on_tube {l L:ℕ}{t g b:ℝ}{m:ℕ}(H:LocalSign t m L b (Sheet.cutoffPhase t m)){Y:Both (NBox l)}(h:Y∈fluxTube l L g b):
 0<physicalFluxPhase t m Y.2*(model (CubeStar.step (l+1)) (3*m+1) (t^3/4) g Y).re:=by
  classical
  let δ:=CubeStar.step (l+1)
  let q:=Sheet.cutoffPhase t m
  let w:=fun p:Sheet.FaceIdx l=>mean (t^3/4) (3*m+1) (realPacket (polarRows δ g p.1 p.2 Y))
  let n:=fun p:Sheet.FaceIdx l=>Cube.bitCount (Cube.negative (Sheet.faceAt Y.2 p))
  have each(p:Sheet.FaceIdx l):0<q^(n p)*w p:=by
    apply H _ _ _ (tube_readout h p).2;intro i;rw [←section_rows];exact rows_bound ..
  have P:=Finset.prod_pos (s:=Finset.univ) (fun p _=>each p)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at P
  have sc:physicalFluxPhase t m Y.2=q^(∑p,n p):=
    (Sheet.Twist.period_character (tube_closed_cochain h) q).symm.trans (Sheet.center_character q (Sheet.phase_cases t m) Y.2)
  have row(v d):rows δ g v d (representative δ Y)=polarRows δ g v d Y:=funext (section_rows δ g v d Y)
  have value:(model δ (3*m+1) (t^3/4) g Y).re=∏p,w p:=by
    rw [←section_value];unfold fullModel microModel;simp_rw [rows_average,row]
    simp only [←Complex.ofReal_prod,Complex.ofReal_re,Fintype.prod_prod_type];rfl
  rw [sc,value];exact P
theorem wrong_sector_exponential (l:ℕ){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 ∃B r:ℝ,0≤B ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,
 polarProb (CubeStar.step (l+1)) t g m {Y|physicalFluxPhase t m Y.2*(model (CubeStar.step (l+1)) (3*m+1) (t^3/4) g Y).re≤0}≤B*r^m:=by
  obtain ⟨L,b,_,b1,S⟩:=prescribed_row_phase ht nt
  let δ:=CubeStar.step (l+1);let U:=fluxTube l L g b
  have d:Disjoint Uᶜ (physicalCenters δ):=Set.disjoint_left.mpr (fun _ h p=>h (fluxTube_contains l L g b1 p))
  obtain ⟨B,r,lo,r0,r1,Q⟩:=outside_physical_vacua ht δ g (fluxTube_open l L g b).isClosed_compl d
  refine ⟨B,r,lo,r0,r1,?_⟩
  filter_upwards [S,eventually_ge_atTop (1:ℕ)] with m J hm
  apply le_trans (polar_subset ht δ g hm ?_) (Q m hm)
  intro Y bad ok;exact (flux_on_tube J ok).not_ge bad
#print axioms flux_on_tube
#print axioms wrong_sector_exponential
end LQG.Continuum.Pocket
