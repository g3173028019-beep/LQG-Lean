import LQG.Canonical.HolstVelocityJet
import LQG.Canonical.VolumeBracket

/-! Real-time-gauge Legendre derivative of the Lorentz Holst four-form.
The tetrad time leg is unrestricted (hence arbitrary lapse and shift); the
velocity in the connection time leg is not required to vanish either. We
choose the orientation/sign for +E·δK at α=0. Compare Holst,
gr-qc/9511026v1 Eqs. (8)–(11), with the overall oriented-action convention. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def fourDensity (α : ℝ) (E : Idx→V) (R : Idx→Idx→Bivector) : ℝ :=
  coupled α (E 0) (E 1) (R 2 3) - coupled α (E 0) (E 2) (R 1 3) +
  coupled α (E 0) (E 3) (R 1 2) + coupled α (E 2) (E 3) (R 0 1) -
  coupled α (E 1) (E 3) (R 0 2) + coupled α (E 1) (E 2) (R 0 3)

def timeGauge (timeLeg : V) (p : FiberForm) : Idx→V :=
  ![timeLeg,spatialLeg (p 0),spatialLeg (p 1),spatialLeg (p 2)]
def actionValue (α : ℝ) (E : Idx→V) (W : Conn) (x : V) :=
  fourDensity α E (fun a b=>pack (curv W a b x))
def velK (Z : Idx→Bivector) (a : Fin 3) := (Z a.succ).1
def velG (Z : Idx→Bivector) (a : Fin 3) := (Z a.succ).2

theorem action_affine_velocity (W : Conn) (x u : V) (p : FiberForm) (Z : Idx→Bivector) (s α : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) x) :
    actionValue α (timeGauge u p) (varyW W x Z s) x =
    actionValue α (timeGauge u p) W x + s *
      fiberPair (fiberFlux p) (fun a=>velK Z a+α • velG Z a) := by
  have sp (a b : Idx) (ha:a≠0) (hb:b≠0):=curv_spatial_unchanged W x Z s hw a b ha hb
  have tm (a : Idx) (ha:a≠0):=curv_temporal_shift W x Z s hw a ha
  simp only [actionValue,fourDensity,sp 2 3 (by decide) (by decide),sp 1 3 (by decide) (by decide),
    sp 1 2 (by decide) (by decide),tm 1 (by decide),tm 2 (by decide),tm 3 (by decide),
    pack_add,pack_smul,pack_endOf,coupled_linear]
  have h (a : Fin 3) : timeGauge u p a.succ=spatialLeg (p a) := by fin_cases a <;> rfl
  rw [show timeGauge u p 1=spatialLeg (p 0) from h 0,
    show timeGauge u p 2=spatialLeg (p 1) from h 1,show timeGauge u p 3=spatialLeg (p 2) from h 2]
  simp only [spatial_pair,fiberPair,Fin.sum_univ_three,fiberFlux,cons_val,velK,velG]
  rw [show p 0 ⨯₃ p 2= -(p 2 ⨯₃ p 0) from (cross_anticomm _ _).symm,neg_dotProduct]
  change _ = _+s*((p 1 ⨯₃ p 2) ⬝ᵥ ((Z 1).1+α • (Z 1).2)+(p 2 ⨯₃ p 0) ⬝ᵥ ((Z 2).1+α • (Z 2).2)+(p 0 ⨯₃ p 1) ⬝ᵥ ((Z 3).1+α • (Z 3).2)); simp only [neg_dotProduct]; ring

/-- Independently differentiated, physical boost/rotation velocities. The
coefficient of ∂ₜK is E, that of ∂ₜΓ is E/γ, before dividing by κ. -/
theorem time_gauge_legendre (W : Conn) (x u : V) (p : FiberForm) (Z : Idx→Bivector) (γ : ℝ)
    (hg : γ≠0) (hw : ∀ b,DifferentiableAt ℝ (W b) x) :
    HasDerivAt (fun s=>actionValue γ⁻¹ (timeGauge u p) (varyW W x Z s) x)
      (γ⁻¹*fiberPair (fiberFlux p) (fun a=>velG Z a+γ • velK Z a)) 0 := by
  simp_rw [fun s=>action_affine_velocity W x u p Z s γ⁻¹ hw]
  let E:=fiberFlux p
  have d:= (hasDerivAt_const (0:ℝ) (actionValue γ⁻¹ (timeGauge u p) W x)).fun_add
    ((hasDerivAt_id (0:ℝ)).mul_const (fiberPair E (fun a=>velK Z a+γ⁻¹ • velG Z a)))
  convert d using 1
  dsimp [E]
  simp only [fiberPair,dotProduct_add,dotProduct_smul,smul_eq_mul,Finset.mul_sum,zero_add,one_mul]
  exact Finset.sum_congr rfl (fun a _=>by field_simp; ring)

#print axioms time_gauge_legendre
end
end LQG.Canonical.Cartan4
