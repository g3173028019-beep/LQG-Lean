import LQG.SpinFoam.RepairBandPressure
import Mathlib.Analysis.SpecificLimits.Normed
namespace LQG.SpinFoam.RepairBandPressure
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 350000

abbrev SideIndex := {e:RepairMatchingAnchor.PhysicalEdge // e∈edgeSet}
abbrev RadialIndex := {u:ℕ//u∈radiusSet}
/-- The exact 36 input + 36 output + 14 original radial coordinates,
never separately counted at the incident vertices. -/
abbrev ShellIndex := (SideIndex ⊕ SideIndex) ⊕ RadialIndex
abbrev Shell := ShellIndex → ℕ

theorem shell_dimension:Fintype.card ShellIndex=86 := by decide +kernel

def envelopeBox (l s c:ℕ):Finset Shell :=
  Fintype.piFinset (fun _:ShellIndex=>range (l+s+c+1))

def physicalHeight (f:Shell):ℕ :=
  univ.sup (fun i:ShellIndex=> match i with
    | .inl (.inl e) => if e.val∈RepairMatchingAnchor.designatedSet then 0 else f i
    | .inl (.inr e) => if e.val∈RepairMatchingAnchor.designatedSet then 0 else f i
    | .inr _ => f i)

/-- Height s may retain nominal matched colors at scale l+s+c.
The others are all true independent physical logs, and no extra tag
count has been inserted. -/
def actualShells (l s c:ℕ):Finset Shell :=
  (envelopeBox l s c).filter (fun f=>physicalHeight f=s)

theorem actual_shell_count (l s c:ℕ):(actualShells l s c).card≤(l+s+c+1)^86 := by
  apply (card_filter_le _ _).trans_eq
  have he:edgeSet.card=36:=by decide +kernel
  have hr:radiusSet.card=14:=by decide +kernel
  simp [envelopeBox,Fintype.card_piFinset,he,hr]

/-- All polynomial dyadic counts are summed in the actual shell height,
including arbitrary radial hierarchy. -/
lemma weighted_geo_summable (B:ℕ)(q:ℝ)(hq0:0<q)(hq1:q<1):
    Summable (fun s:ℕ=>((s:ℝ)+1)^B*q^s) := by
  have hq:‖q‖<1:=by simpa only [norm_of_nonneg hq0.le] using hq1
  have H:=summable_pow_mul_geometric_of_norm_lt_one B hq
  have H':Summable (fun s:ℕ=>(s+1:ℝ)^B*q^(s+1)):=by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff (f:=fun s:ℕ=>(s:ℝ)^B*q^s) 1).2 H
  have H'' := H'.mul_right q⁻¹
  convert H'' using 1
  funext s
  rw [pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ hq0.ne',mul_one]

/-- Tail of the original height grouping. The polynomial dependence
on the fixed matching scale is kept separate from the exponential
decay of every genuine omitted mixed-scale shell. -/
theorem dyadic_height_tail (B:ℕ)(q:ℝ)(hq0:0<q)(hq1:q<1):
    ∃ C:ℝ,0≤C ∧ ∀ l k:ℕ,
    Summable (fun s:ℕ=>if k≤s then ((l:ℝ)+s+1)^B*(q*q)^s else 0) ∧
    (∑' s:ℕ,if k≤s then ((l:ℝ)+s+1)^B*(q*q)^s else 0)≤
      C*((l:ℝ)+1)^B*q^k := by
  let a:ℕ → ℝ:=fun s=>((s:ℝ)+1)^B*q^s
  have ha:Summable a:=weighted_geo_summable B q hq0 hq1
  have han(s:ℕ):0≤a s:=by unfold a;positivity
  refine ⟨∑'s,a s,tsum_nonneg han,?_⟩
  intro l k
  have he(s:ℕ): (if k≤s then ((l:ℝ)+s+1)^B*(q*q)^s else 0) ≤
      (((l:ℝ)+1)^B*q^k)*a s:=by
    split_ifs with h
    · have hp : ((l:ℝ)+s+1)^B ≤ (((l:ℝ)+1)*((s:ℝ)+1))^B:=by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg (α:=ℝ) s)]
      have hq : q^s≤q^k:=pow_le_pow_of_le_one hq0.le hq1.le h
      rw [mul_pow] at hp
      rw [mul_pow]
      calc
        _ ≤ ((((l:ℝ)+1)^B)*((s:ℝ)+1)^B)*(q^k*q^s) :=
          mul_le_mul hp (mul_le_mul_of_nonneg_right hq (pow_nonneg hq0.le _))
            (by positivity) (by positivity)
        _ = _ := by unfold a;ring
    · exact mul_nonneg (by positivity) (han s)
  have hN(s:ℕ):0≤(if k≤s then ((l:ℝ)+s+1)^B*(q*q)^s else 0):=by
    split_ifs <;> positivity
  have hG:=ha.mul_left (((l:ℝ)+1)^B*q^k)
  have hS:=Summable.of_nonneg_of_le hN he hG
  refine ⟨hS,?_⟩
  apply (hS.tsum_le_tsum he hG).trans_eq
  rw [tsum_mul_left]
  ring

#print axioms actual_shell_count
#print axioms dyadic_height_tail
end
end LQG.SpinFoam.RepairBandPressure
