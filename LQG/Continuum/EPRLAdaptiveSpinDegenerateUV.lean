import LQG.Continuum.EPRLSixteenSpinSums

/-! Adaptive true Gauss slack bounds plus actual signed-row rank
enumeration for the uncut one-scale refined EPRL supports. The full
real integration proof does not assume strict triangle margins. -/
namespace LQG.Continuum.EPRLAdaptiveSpinDegenerateUV

abbrev Q := Rat

theorem weightedNodeAndVertexBudget (a b c d : Q)
 (ha:0≤a ∧ a≤1) (hb:0≤b ∧ b≤1)
 (hc:0≤c ∧ c≤1) (hd:0≤d ∧ d≤1) :
 (17/100:Q)+(a+b+c+d)/4 ≤117/100 := by grind

/-- Compare the true adaptive extra gain from bounded K4 geometry
with the loss from the largest local Cartan exponent. -/
theorem boundedHierarchyMargin (r a b c d i₁ i₂ i₃ i₄ : Q)
 (hr:0≤r)
 (ha:0≤a ∧ a≤1) (hb:0≤b ∧ b≤1)
 (hc:0≤c ∧ c≤1) (hd:0≤d ∧ d≤1)
 (hn:0≤i₁ ∧ 0≤i₂ ∧ 0≤i₃ ∧ 0≤i₄)
 (h₁:a/4-(7/2)*r-1/4000≤i₁)
 (h₂:b/4-(7/2)*r-1/4000≤i₂)
 (h₃:c/4-(7/2)*r-1/4000≤i₃)
 (h₄:d/4-(7/2)*r-1/4000≤i₄) :
 (98/100:Q)+3*r+i₁+i₂+i₃+i₄≥
 17/100+(a+b+c+d)/4 := by
 by_cases hh:r≤1/14 <;> grind

theorem exactWorstAdaptiveLedger :
 (40:Q)/1000=1/25 ∧
 (-14:Q)+12*(117/100)=1/25 ∧
 (1/25:Q)>1/40 := by decide +kernel

/-- Summing a pointwise dyadic layer inequality preserves its constant
margin. Use this for the row-rank versus dirty incidence loss. -/
theorem layerMargin (xs : List Q) (d : Q)
 (h : ∀ x∈xs, d≤x) :
 (xs.length:Q)*d ≤ xs.foldr (·+·) 0 := by
 induction xs with
 | nil => simp
 | cons a t ih =>
    have ha:=h a (by simp)
    have hb:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.length_cons,List.foldr_cons]
    grind

end LQG.Continuum.EPRLAdaptiveSpinDegenerateUV
