import LQG.Phenomenology.IncomingKasnerGeometry

/-! # A calibrated two-ended anisotropy dictionary in massless mLQC-I
Classical incoming Kasner exponents, measured in the proper-time metric,
determine and can in turn be reconstructed from the late de Sitter
fractional axis-ratio tails. The overall incoming volume slope is
used to calibrate the volume clock. This does not reconstruct the
scalar sign or a full metric from three uncalibrated shear magnitudes.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def calibratedTail (M:Model) (p:ℝ) (Z:Vec) (i:Fin 3):=
    attenuation M/expansionRateΛ M*(kasnerIndex M p Z i-kasnerIndex M p Z (axisSucc i))

theorem tail_charge (M:Model) {p:ℝ} (hp:p≠0) (Z:Vec) (i:Fin 3):
    (-((Z i-Z (axisSucc i))*attenuation M/M.γ)/expansionRateΛ M)/contractionSpeed M p Z=
       calibratedTail M p Z i:=by
  unfold calibratedTail kasnerIndex irCharge contractionSpeed
  field_simp [(mean_positive M hp _).ne',M.γ_pos.ne'];ring

theorem indices_of_tails (M:Model) {p:ℝ} (hp:p≠0) (Z:Vec) (i:Fin 3):
    kasnerIndex M p Z i =
       (1+expansionRateΛ M/attenuation M*(2*calibratedTail M p Z i+calibratedTail M p Z (axisSucc i)))/3:=by
  have hD:0<attenuation M:=(show (0:ℝ)<1/4 by norm_num).trans (attenuation_range M).1
  have hE:0<expansionRateΛ M:=by unfold expansionRateΛ;positivity [M.lam_pos,A_pos M]
  have hs:= (kasner_constraint M hp Z).1
  unfold calibratedTail
  rw [show expansionRateΛ M/attenuation M*
    (2*(attenuation M/expansionRateΛ M*(kasnerIndex M p Z i-kasnerIndex M p Z (axisSucc i)))+
    attenuation M/expansionRateΛ M*(kasnerIndex M p Z (axisSucc i)-kasnerIndex M p Z (axisSucc (axisSucc i))))=
    2*kasnerIndex M p Z i-kasnerIndex M p Z (axisSucc i)-kasnerIndex M p Z (axisSucc (axisSucc i)) by
      field_simp [hD.ne',hE.ne'];ring]
  fin_cases i <;> dsimp [axisSucc] <;> linarith

theorem kasner_to_future (M:Model) (hg:M.γ=19/80) {p:ℝ} (hp:p≠0)
    (u z:ℝ→Vec) (h:∀t,CanonicalAt M (energy p) u z t) (s:ℝ)
    (hl:plusPhase M<phaseMean M (u s) (z s)) (hr:phaseMean M (u s) (z s)<0)
    (ha:classicalShearFraction M.γ (amplitude M p (z s))<threshold M.γ):
    Tendsto (fun t=>chartVolume (u t)/(-t)) atBot (𝓝 (contractionSpeed M p (z s))) ∧
    ∀i,(Tendsto (fun t=>logScale (u t) i/log (-t)) atBot (𝓝 (kasnerIndex M p (z s) i))) ∧
      ∃r:ℝ,0<r ∧ Tendsto (fun t=>metricRatio (u t) i) atTop (𝓝 r) ∧
        Tendsto (fun t=>(chartVolume (u t)/contractionSpeed M p (z s))*(metricRatio (u t) i/r-1))
          atTop (𝓝 (calibratedTail M p (z s) i)):=by
  obtain ⟨_,hb,_⟩:=past_classical_vacuum M hg hp u z h s hl hr ha
  obtain ⟨b,hb0,hu,_,_⟩:=reversed_dissipation M hg hp u z h s hr ha
  obtain ⟨hV,_,hA,_⟩:=incoming_geometry hp u z h s (fun t=>(hu t).trans hb0) hb
  refine ⟨hV,fun i=>⟨hA i,?_⟩⟩
  obtain ⟨r,hrP,hR,hC⟩:=basin_future_metric M hg hp u z h s hl hr ha i
  refine ⟨r,hrP,hR,?_⟩
  have hh:=hC.div_const (contractionSpeed M p (z s))
  rw [tail_charge M hp] at hh
  exact hh.congr (fun t=>by ring)

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.kasner_to_future
#print axioms LQG.Phenomenology.CanonicalLife.indices_of_tails
