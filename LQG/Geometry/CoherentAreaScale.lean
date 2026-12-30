import LQG.Geometry.CoherentNormBound
import LQG.Geometry.VertexAreaGeneral
import LQG.Geometry.AngleMatrix

namespace LQG.Geometry.CoherentAreaScale
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.VertexAreaGeneral
open LQG.Geometry.GeneralGraspCasimir (cas dot)
open LQG.Geometry.PhysicalGraspCasimir (geom_leg_casimir)
open LQG.Geometry.AngleMatrix (c c_cast)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentNormBound (nondegenerate_actual_lower)
open LQG.Geometry.NondegenerateCoherentTetra (dirs)
open LQG.Geometry.GaussBell (P P_range)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def singleSide (i k:ι) : Side := if k=i then .up else .down

theorem upper_single (n:ι→ℕ) (i:ι) : U n (singleSide i)=geomLegs n i := by
  funext a
  have hf : (univ.filter fun k:ι=>singleSide i k=Side.up)={i} := by
    ext k
    by_cases hk:k=i <;> simp [singleSide,hk]
  rw [U,group,hf,sum_singleton]

theorem tangential_zero (n:ι→ℕ) (i:ι) (a:Axis) : T n (singleSide i) a=0 := by
  have hf : (univ.filter fun k:ι=>singleSide i k=Side.tangent)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _
    by_cases hk:k=i <;> simp [singleSide,hk]
  rw [T,group,hf,sum_empty]

theorem upper_eigen (n:ι→ℕ) (i:ι) (v:SpinBasis n→ℂ) : cas (U n (singleSide i))*ᵥv=(c (n i):ℂ) •v := by
  rw [upper_single,geom_leg_casimir,←c_cast,smul_mulVec,one_mulVec]

theorem lower_eigen (n:ι→ℕ) (i:ι) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    cas (D n (singleSide i))*ᵥv=(c (n i):ℂ) •v := by
  have h (a:Axis) : (U n (singleSide i) a*U n (singleSide i) a)*ᵥv=(D n (singleSide i) a*D n (singleSide i) a)*ᵥv := by
    apply closure_square
    · have hh : U n (singleSide i) a+D n (singleSide i) a=∑ k,geomLegs n k a := by
        simpa only [tangential_zero,add_zero] using partition_gauss n (singleSide i) a
      rw [hh];exact hv a
    · exact group_commute n (singleSide i) .up .down (by decide) a a
  have hh : cas (U n (singleSide i))*ᵥv=cas (D n (singleSide i))*ᵥv := by simp only [cas,dot,add_mulVec,h]
  exact hh.symm.trans (upper_eigen n i v)

theorem true_single_area (κ:ℝ) (n:ι→ℕ) (i:ι) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    area κ n (singleSide i)*ᵥv=((κ*Real.sqrt (c (n i)):ℝ):ℂ) •v := by
  have ht : cas (T n (singleSide i))*ᵥv=(0:ℂ) •v := by simp [cas,dot,tangential_zero]
  have h := linked_area κ n (singleSide i) v hv (c (n i)) (c (n i)) 0 (upper_eigen n i v) (lower_eigen n i v hv) (by simpa using ht)
  have hroot : κ/2*Real.sqrt (2*c (n i)+2*c (n i)-0)=κ*Real.sqrt (c (n i)) := by
    rw [show 2*c (n i)+2*c (n i)-0=4*c (n i) by ring,Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num]
    ring
  rwa [hroot] at h

def rawPacket (m:ℕ) : Ix (pairedSpins m m)→ℂ := packet (pairedSpins m m) dirs
def normSq (m:ℕ) : ℝ := (star (rawPacket m) ⬝ᵥrawPacket m).re

theorem norm_pos (m:ℕ) : 0<normSq m :=
  lt_of_lt_of_le (by positivity : 0<(25/81:ℝ)^m/((m:ℝ)+1)^2) (nondegenerate_actual_lower m)

def weight (m:ℕ) : ℂ := ↑((Real.sqrt (normSq m))⁻¹:ℝ)
def normalized (m:ℕ) : Ix (pairedSpins m m)→ℂ := weight m •rawPacket m

theorem raw_norm_real (m:ℕ) : star (rawPacket m) ⬝ᵥrawPacket m=(normSq m:ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_dotProduct (rawPacket m) (rawPacket m)).symm).symm

theorem normalized_unit (m:ℕ) : star (normalized m) ⬝ᵥnormalized m=1 := by
  have hr : star (weight m)=weight m := by simp [weight]
  rw [normalized,star_smul,hr,smul_dotProduct,dotProduct_smul,raw_norm_real,smul_eq_mul,smul_eq_mul]
  have he : (Real.sqrt (normSq m))⁻¹*((Real.sqrt (normSq m))⁻¹*normSq m)=1 := by
    calc
      _ = ((Real.sqrt (normSq m))⁻¹)^2*normSq m := by ring
      _ = _ := by rw [inv_pow,Real.sq_sqrt (norm_pos m).le,inv_mul_cancel₀ (norm_pos m).ne']
  unfold weight
  exact_mod_cast he

theorem normalized_gauss (m:ℕ) : gauss (geomLegs (pairedSpins m m)) (normalized m) := by
  have h : gauss (geomLegs (pairedSpins m m)) (rawPacket m) := P_range _ _
  intro a
  rw [normalized,mulVec_smul,h a,smul_zero]

theorem normalized_area (m:ℕ) (i:Fin 4) (κ:ℝ) :
    area κ (pairedSpins m m) (singleSide i)*ᵥnormalized m=((κ*Real.sqrt (c m):ℝ):ℂ) •normalized m := by
  have hm : pairedSpins m m i=m := by fin_cases i <;> rfl
  have h:=true_single_area κ (pairedSpins m m) i (normalized m) (normalized_gauss m)
  rwa [hm] at h

theorem sqrt_c_gap (m:ℕ) : 0≤Real.sqrt (c m)-(m/2:ℝ) ∧ Real.sqrt (c m)-(m/2:ℝ)≤1/2 := by
  let j:ℝ := m/2
  have hj:0≤j:=by dsimp [j];positivity
  change 0≤Real.sqrt (j*(j+1))-j ∧ Real.sqrt (j*(j+1))-j≤1/2
  constructor
  · have h:=Real.sqrt_le_sqrt (show j^2≤j*(j+1) by nlinarith)
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hj] at h
    linarith
  · have h:=Real.sqrt_le_sqrt (show j*(j+1)≤(j+1/2)^2 by ring_nf;norm_num)
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity:0≤j+1/2)] at h
    linarith

theorem classical_area_gap (m:ℕ) (κ:ℝ) (hκ:0≤κ) :
    0≤κ*Real.sqrt (c m)-κ*(m/2:ℝ) ∧ κ*Real.sqrt (c m)-κ*(m/2:ℝ)≤κ/2 := by
  have h1:=mul_nonneg hκ (sqrt_c_gap m).1
  have h2:=mul_le_mul_of_nonneg_left (sqrt_c_gap m).2 hκ
  constructor <;> nlinarith

theorem relative_gap (m : ℕ) (hm : 0 < m) :
    0 ≤ Real.sqrt (c m) / ((m : ℝ) / 2) - 1 ∧
    Real.sqrt (c m) / ((m : ℝ) / 2) - 1 ≤ 1 / (m : ℝ) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hj : 0 < ((m : ℝ) / 2) := by positivity
  have h : Real.sqrt (c m) / ((m : ℝ) / 2) - 1 = (Real.sqrt (c m) - (m / 2 : ℝ)) / ((m : ℝ) / 2) := by field_simp [hp.ne'] <;> ring
  rw [h]
  refine ⟨div_nonneg (sqrt_c_gap m).1 hj.le,?_⟩
  calc
    _ ≤ (1/2) / ((m : ℝ) / 2) := div_le_div_of_nonneg_right (sqrt_c_gap m).2 hj.le
    _ = _ := by ring

#print axioms true_single_area
#print axioms normalized_unit
#print axioms normalized_area
#print axioms classical_area_gap
#print axioms relative_gap
end
end LQG.Geometry.CoherentAreaScale
