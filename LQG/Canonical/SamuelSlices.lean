import LQG.Canonical.SamuelHolonomy

/-! Real Barbero–Samuel obstruction: evaluate the one and the same Minkowski
circle on a plane and on a spacelike hyperboloid, including a radius at
which the two conjugacy classes differ for every real Immirzi parameter. -/
namespace LQG.Canonical.Samuel
open Matrix LQG.Canonical.Cartan4
noncomputable section

theorem unit_boost (r : ℝ) : timeCoord r^2-r^2=1 := by
  have h:=Real.sq_sqrt (show 0≤1+r^2 by positivity)
  dsimp [timeCoord]; nlinarith

theorem flat_wilson (γ : ℝ) : (transporter γ 0 1 (2*Real.pi)).trace=3 := by
  rw [traced γ 0 1 _ (by norm_num)]; norm_num [speed]

theorem hyperbolic_speed (γ r : ℝ) : speed γ r (timeCoord r)=Real.sqrt (1+(1+γ^2)*r^2) := by
  unfold speed; congr 1; nlinarith [unit_boost r]

theorem hyperbolic_wilson (γ r : ℝ) :
    (transporter γ r (timeCoord r) (2*Real.pi)).trace =
    1+2*Real.cos (2*Real.pi*Real.sqrt (1+(1+γ^2)*r^2)) := by
  rw [traced γ r _ _ (unit_boost r),hyperbolic_speed,mul_comm (Real.sqrt _)]

def witnessRadius (γ : ℝ) := Real.sqrt ((5/4)/(1+γ^2))

theorem witness_speed (γ : ℝ) : 0<witnessRadius γ ∧ speed γ (witnessRadius γ) (timeCoord (witnessRadius γ))=3/2 := by
  have d : 0<1+γ^2 := by positivity
  have hp : (0:ℝ)<(5/4)/(1+γ^2) := by positivity
  have z : (witnessRadius γ)^2=(5/4)/(1+γ^2) := Real.sq_sqrt hp.le
  refine ⟨Real.sqrt_pos.mpr hp,?_⟩
  rw [hyperbolic_speed,z,show 1+(1+γ^2)*((5/4)/(1+γ^2))=9/4 by field_simp; ring]
  norm_num

/-- The flat spin-one Wilson trace is +3; the unit hyperboloidal trace of
exactly the same closed loop is −1. This rules out conjugacy, independently
of endpoint frame. -/
theorem flat_hyperbolic_witness (γ : ℝ) :
    ∃ r : ℝ,0<r ∧ (∀ t,(circle r t) 0=timeCoord r ∧ eta (circle r t) (circle r t)= -1 ∧ (circle r t) 3=0) ∧
    (transporter γ 0 1 (2*Real.pi)).trace=3 ∧ (transporter γ r (timeCoord r) (2*Real.pi)).trace= -1 := by
  let r:=witnessRadius γ
  have o:=witness_speed γ
  refine ⟨r,o.1,same_circle r,flat_wilson γ,?_⟩
  rw [traced γ r _ _ (unit_boost r),show speed γ r (timeCoord r)=3/2 from o.2]
  rw [show (3/2:ℝ)*(2*Real.pi)=Real.pi+2*Real.pi by ring,Real.cos_add_two_pi,Real.cos_pi]
  norm_num

theorem no_endpoint_rotation (γ : ℝ) : ∃ r : ℝ,0<r ∧
    ¬∃ P Q : Rot,P*Q=1 ∧ transporter γ r (timeCoord r) (2*Real.pi)=Q*transporter γ 0 1 (2*Real.pi)*P := by
  obtain ⟨r,hr,_,hf,hh⟩:=flat_hyperbolic_witness γ
  refine ⟨r,hr,?_⟩
  rintro ⟨P,Q,hI,h⟩
  rw [h,Matrix.trace_mul_comm,←Matrix.mul_assoc,hI,Matrix.one_mul,hf] at hh
  norm_num at hh

#print axioms flat_hyperbolic_witness
#print axioms no_endpoint_rotation
end
end LQG.Canonical.Samuel
