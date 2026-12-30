import LQG.Geometry.VertexAreaExactSupport

namespace LQG.Geometry.VertexAreaGap
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.VertexAreaGeneral (Side area)
open LQG.Geometry.HighValenceMeasuredSpin (casReal)
open LQG.Geometry.VertexJointAreaSpectrum (areaValue)
open LQG.Geometry.VertexAreaAdmissible (admissibleSector)
open LQG.Geometry.VertexAreaExactSupport (exact_area_support)
open LQG.SpinFoam.Edge (admissibleTriple)

def rad (u d t:ℕ) : ℝ := 2*casReal u+2*casReal d-casReal t

theorem triangle_lower (u d t:ℕ) (h:admissibleTriple u d t) :
    ((u:ℝ)-d)^2/4+((u:ℝ)+d)/2≤rad u d t := by
  have ht : (t:ℝ)≤(u:ℝ)+d := by exact_mod_cast h.2.2.1
  have hh:=mul_nonneg (sub_nonneg.mpr ht) (show 0≤(u:ℝ)+d+t+2 by positivity)
  unfold rad casReal
  nlinarith only [hh]

theorem positive_crossing_gap (u d t:ℕ) (h:admissibleTriple u d t) (hcross:0<u+d) : 3/4≤rad u d t := by
  have hl:=triangle_lower u d t h
  by_cases hs:u+d=1
  · have hcases:(u=0 ∧ d=1) ∨ (u=1 ∧ d=0) := by omega
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hl ⊢ <;> linarith
  · have hh:2≤u+d := by omega
    have hR: (2:ℝ)≤(u:ℝ)+d := by exact_mod_cast hh
    nlinarith only [hl,hR,sq_nonneg ((u:ℝ)-d)]

theorem branch_gap (κ:ℝ) (hκ:0<κ) (u d t:ℕ) (h:admissibleTriple u d t) : areaValue κ u d t=0 ∨ κ*Real.sqrt 3/4≤areaValue κ u d t := by
  by_cases hz:u+d=0
  · left
    have hu:u=0 := by omega
    have hd:d=0 := by omega
    have ht:t=0 := by have hh:=h.2.2.1;omega
    simp [hu,hd,ht,areaValue,casReal]
  · right
    have hg:=positive_crossing_gap u d t h (by omega)
    have hh:=Real.sqrt_le_sqrt hg
    have he : Real.sqrt (3/4:ℝ)=Real.sqrt 3/2 := by rw [Real.sqrt_div (by norm_num:0≤(3:ℝ))];norm_num
    rw [he] at hh
    unfold areaValue
    change κ*Real.sqrt 3/4≤κ/2*Real.sqrt (rad u d t)
    nlinarith only [mul_le_mul_of_nonneg_left hh hκ.le]

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem physical_vertex_gap (κ lam:ℝ) (hκ:0<κ) (n:ι→ℕ) (sides:ι→Side) (v:SpinBasis n→ℂ) (hn:v≠0) (hg:gauss (geomLegs n) v) (he:area κ n sides*ᵥv=(lam:ℂ) •v) : lam=0 ∨ κ*Real.sqrt 3/4≤lam := by
  obtain ⟨u,d,t,hadm,rfl⟩:=(exact_area_support κ lam n sides).mp ⟨v,hn,hg,he⟩
  exact branch_gap κ hκ u d t hadm.1

#print axioms triangle_lower
#print axioms physical_vertex_gap
end
end LQG.Geometry.VertexAreaGap
