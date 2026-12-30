import LQG.SpinFoam.MelonCutMultipliers
import LQG.SpinFoam.MelonVacuumCountingSeries

/-! The Gauss-projected vacuum support is summed over the apex plus
three disjoint positive cut sectors. Its cubic physical dimension
weights become the finite rational moment expression evaluated at
three-/four-face cut products. This is an alternative sum under the
physical integral, not a replacement of the original finite spin
amplitudes. -/
namespace LQG.SpinFoam.Melon
open Complex Finset Filter
noncomputable section

abbrev DisjointChart := (Fin 4→ℕ) ⊕ (Fin 3×(Fin 6→ℕ))

def disjointChartEquiv : DisjointChart ≃ BulkParity.CutChart where
  toFun := Sum.elim (fun x => (BulkParity.fourWeight x,none))
    (fun p => (BulkParity.sixWeight p.2,some (p.1,p.2 4,p.2 5)))
  invFun p := match p.2 with
    | none => .inl ![p.1.a0,p.1.a1,p.1.a2,p.1.a3]
    | some (s,x,y) => .inr (s,![p.1.a0,p.1.a1,p.1.a2,p.1.a3,x,y])
  left_inv p := by
    rcases p with x|⟨s,x⟩
    · congr 1;funext i;fin_cases i <;> rfl
    · congr 2;funext i;fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨a,p⟩:=p
    cases a
    cases p with
    | none=>rfl
    | some p=>obtain ⟨s,x,y⟩:=p;rfl

def chartSpin (t : BulkParity.CutChart) : Melon.Spins :=
    spinsOf (BulkParity.labelFromChart t)

lemma chart_injective : Function.Injective chartSpin := by
  intro t u h
  have H := congrArg (fun n => BulkParity.chartFromLabel (integerLabels n)) h
  simpa only [chartSpin,label_inverse,BulkParity.label_read] using H

def rankAllowed (n : Melon.Spins) : Prop :=
  BulkParity.sewnRank BulkParity.vacuumBoundary (integerLabels n)=1

def chartSupportEquiv : BulkParity.CutChart ≃ {n : Melon.Spins // rankAllowed n} where
  toFun t := ⟨chartSpin t,by simp [rankAllowed,chartSpin,label_inverse,BulkParity.chart_rank_one]⟩
  invFun n := BulkParity.chartFromLabel (integerLabels n.val)
  left_inv t := by simp [chartSpin,label_inverse,BulkParity.label_read]
  right_inv n := by
    apply Subtype.ext
    change spinsOf (BulkParity.labelFromChart (BulkParity.chartFromLabel (integerLabels n.val)))=n.val
    rw [BulkParity.label_write _ n.property,spins_inverse]

lemma physical_monomial_eq (z : Internal→ℂ) (n : Melon.Spins) :
    physicalSpinMonomial z n=∏e:Internal,((n e:ℂ)+1)^3*z e ^ n e := by
  rw [physicalSpinMonomial,faceMonomial,prod_mul_distrib]

def cutRational (z : Internal→ℂ) : ℂ :=
  sectorRational (fun _=>0) apexA (multiplier z apexA)+
    ∑ s:Fin 3,faceMonomial z (sectorC s)*sectorRational (sectorC s) (sectorA s) (multiplier z (sectorA s))

theorem chart_state_sum (z : Internal→ℂ) (h : ∀e,‖z e‖<1) :
    HasSum (fun t : BulkParity.CutChart => physicalSpinMonomial z (chartSpin t))
      (cutRational z) := by
  have whole : Summable (physicalSpinMonomial z) := by
    simp only [physical_monomial_eq]
    exact (cube_family z h).summable
  have C : Summable (fun t => physicalSpinMonomial z (chartSpin t)) :=
    whole.comp_injective chart_injective
  have posInj : Function.Injective (fun p : Fin 3×(Fin 6→ℕ)=> disjointChartEquiv (.inr p)) :=
    disjointChartEquiv.injective.comp Sum.inr_injective
  have pos : Summable (fun p : Fin 3×(Fin 6→ℕ) =>
      physicalSpinMonomial z (spinsOf (BulkParity.sectorLabels p.1 p.2))) :=
    C.comp_injective posInj
  have K := pos.hasSum.prod_fiberwise (fun s=>positive_sector_rational z h s)
  have Q : HasSum (fun p : Fin 3×(Fin 6→ℕ) =>
      physicalSpinMonomial z (spinsOf (BulkParity.sectorLabels p.1 p.2)))
      (∑ s:Fin 3,faceMonomial z (sectorC s)*sectorRational (sectorC s) (sectorA s) (multiplier z (sectorA s))) :=
    (K.unique (hasSum_fintype _)) ▸ pos.hasSum
  let F (p:DisjointChart) := physicalSpinMonomial z (chartSpin (disjointChartEquiv p))
  have R : HasSum F (cutRational z) := HasSum.sum (apex_rational z h) Q
  exact disjointChartEquiv.hasSum_iff.mp R

theorem supported_state_sum (z : Internal→ℂ) (h : ∀e,‖z e‖<1) :
    HasSum (fun n : Melon.Spins => if rankAllowed n then physicalSpinMonomial z n else 0)
      (cutRational z) := by
  have H := chart_state_sum z h
  have H' : HasSum (fun n:{n:Melon.Spins // rankAllowed n}=>physicalSpinMonomial z n.val)
      (cutRational z) := chartSupportEquiv.hasSum_iff.mp H
  have K := hasSum_subtype_iff_indicator.mp H'
  apply K.congr
  intro n
  rfl

#print axioms chart_state_sum
#print axioms supported_state_sum
end
end LQG.SpinFoam.Melon
