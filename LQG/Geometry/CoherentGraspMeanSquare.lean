import LQG.Geometry.CoherentGraspVarianceLimit
import LQG.Geometry.CFCGeometryEnergy

namespace LQG.Geometry.CoherentGraspMeanSquare
noncomputable section
open Matrix Complex Filter
open scoped Topology
open LQG.Geometry.CoherentNormalizedError (normRead reduced)
open LQG.Geometry.CoherentProjectedSquare (normRead2 reduced2)
open LQG.Geometry.CoherentGraspVarianceLimit (reduced_square_limit normRead_real)
open LQG.Geometry.CoherentGraspClassicalLimit (reduced_limit)
open LQG.Geometry.CoherentGraspTransition (Q)
open LQG.Geometry.CoherentProjectedIntegral (Q_herm)
open LQG.Geometry.CoherentAreaScale (normalized normalized_unit)
open LQG.Geometry.CFCGeometryEnergy (energy)

def classical : ℝ := 2/27

theorem classical_pos : 0<classical := by unfold classical;norm_num

def qCentered (n:ℕ) := (((n:ℂ)^3)⁻¹) • (Q n*ᵥnormalized n)-(classical:ℂ) •normalized n

theorem centered_energy (n:ℕ) : energy (qCentered n)=(reduced2 n-2*(classical:ℂ)*reduced n+(classical:ℂ)^2).re := by
  let v:=normalized n
  let w:=Q n*ᵥv
  let a:=((n:ℂ)^3)⁻¹
  have ha:star a=a := by unfold a;simp
  have hc:star (classical:ℂ)=(classical:ℂ) := by simp
  have h1 : star v ⬝ᵥw=normRead n := rfl
  have h2 : star w ⬝ᵥv=normRead n := by unfold w;rw [star_mulVec,←dotProduct_mulVec,Q_herm];rfl
  have h3 : star w ⬝ᵥw=normRead2 n := by unfold w;rw [star_mulVec,←dotProduct_mulVec,Q_herm,mulVec_mulVec];rfl
  have hv : star v ⬝ᵥv=1 := normalized_unit n
  change (star (a •w-(classical:ℂ) •v) ⬝ᵥ(a •w-(classical:ℂ) •v)).re=_
  apply congrArg Complex.re
  simp only [star_sub,star_smul,ha,hc,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,h1,h2,h3,hv,smul_eq_mul]
  unfold reduced2 reduced a
  rw [show (n:ℂ)^6=((n:ℂ)^3)^2 by ring]
  simp only [inv_pow,div_eq_mul_inv]
  ring

theorem mean_square_limit : Tendsto (fun n:ℕ=>energy (qCentered (n+2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n:ℕ=>reduced (n+2)) atTop (𝓝 (2/27:ℂ)) := by
    simpa only [Function.comp_def,Nat.add_assoc] using reduced_limit.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n:ℕ=>reduced2 (n+2)-2*(classical:ℂ)*reduced (n+2)+(classical:ℂ)^2) atTop (𝓝 0) := by
    have h:= (reduced_square_limit.sub (h1.const_mul (2*(classical:ℂ)))).add_const ((classical:ℂ)^2)
    have hz : (2/27:ℂ)^2-2*(classical:ℂ)*(2/27:ℂ)+(classical:ℂ)^2 = 0 := by unfold classical; norm_num
    rw [hz] at h
    exact h
  have h3 := (Complex.continuous_re.tendsto (0:ℂ)).comp h2
  simp_rw [centered_energy]
  simpa only [Function.comp_def,Complex.zero_re] using h3

#print axioms centered_energy
#print axioms mean_square_limit
end
end LQG.Geometry.CoherentGraspMeanSquare
