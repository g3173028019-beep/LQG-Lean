import LQG.SpinFoam.RepairBandPressure
import LQG.SpinFoam.RepairCapSurplusAnchor
namespace LQG.SpinFoam.RepairBandPressure
open Finset Real
open RepairMatchingAnchor
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem flag_count : flagSet.card=24 := by decide +kernel

def radialTotal (r:ℕ → ℝ):ℝ:=∑t∈flagSet,(r (radial0 t)+r (radial1 t)+r (radial2 t))

/-- The actual true Q recovers both complete cap surpluses and the
original 6/4/6 radial occurrences, plus exactly the finite log slack. -/
theorem wholeSurplus_identity (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ):
    wholeSurplus (fun u=>Real.log (r u)) (fun e=>Real.log (m e))
      (fun e=>Real.log (n e)) (fun t=>Real.log (h t)) +48*Real.log 3 =
      radialTotal (fun u=>Real.log (r u))+totalSurplus h m+totalSurplus h n := by
  unfold wholeSurplus radialTotal totalSurplus capSurplus
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,flag_count,nsmul_eq_mul]
  rw [←mul_sum]
  ring

lemma radialTotal_nonneg (r:ℕ → ℝ)(hr:∀u∈radiusSet,1≤r u):
    0≤radialTotal (fun u=>Real.log (r u)) := by
  unfold radialTotal
  apply sum_nonneg
  intro t ht
  obtain ⟨h0,h1,h2⟩:=genuine_radials t ht
  exact add_nonneg (add_nonneg (log_nonneg (hr _ h0)) (log_nonneg (hr _ h1))) (log_nonneg (hr _ h2))

lemma radialTotal_controls (r:ℕ → ℝ)(hr:∀u∈radiusSet,1≤r u)(u:ℕ)(hu:u∈radiusSet):
    Real.log (r u)≤radialTotal (fun u=>Real.log (r u)) := by
  have h:∀t∈flagSet,0≤Real.log (r (radial0 t))+Real.log (r (radial1 t))+Real.log (r (radial2 t)):=by
    intro t ht
    obtain ⟨h0,h1,h2⟩:=genuine_radials t ht
    exact add_nonneg (add_nonneg (log_nonneg (hr _ h0)) (log_nonneg (hr _ h1))) (log_nonneg (hr _ h2))
  have existsT:∃t∈flagSet,radial0 t=u∨radial1 t=u∨radial2 t=u:=by
    rcases radial_each u hu with h0|h1|h2
    · have hf:(flagSet.filter (fun t=>radial0 t=u)).Nonempty:=card_pos.mp (by rw [h0.1];decide)
      obtain ⟨t,ht⟩:=hf
      exact ⟨t,(mem_filter.mp ht).1,Or.inl (mem_filter.mp ht).2⟩
    · have hf:(flagSet.filter (fun t=>radial1 t=u)).Nonempty:=card_pos.mp (by rw [h1.2.1];decide)
      obtain ⟨t,ht⟩:=hf
      exact ⟨t,(mem_filter.mp ht).1,Or.inr (Or.inl (mem_filter.mp ht).2)⟩
    · have hf:(flagSet.filter (fun t=>radial2 t=u)).Nonempty:=card_pos.mp (by rw [h2.2.2];decide)
      obtain ⟨t,ht⟩:=hf
      exact ⟨t,(mem_filter.mp ht).1,Or.inr (Or.inr (mem_filter.mp ht).2)⟩
  obtain ⟨t,ht,hu'⟩:=existsT
  obtain ⟨h0,h1,h2⟩:=genuine_radials t ht
  have hi:Real.log (r u)≤Real.log (r (radial0 t))+Real.log (r (radial1 t))+Real.log (r (radial2 t)):=by
    rcases hu' with he|he|he <;> rw [←he] <;>
      linarith [log_nonneg (hr _ h0),log_nonneg (hr _ h1),log_nonneg (hr _ h2)]
  exact hi.trans (single_le_sum h ht)

/-- Original actual radial/ordinary full complement controlling all
single physical labels simultaneously. Both input and target marked
nominal h arrays are fixed while all other labels may grow independently. -/
theorem wholeSurplus_coercive
    (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)(dm dn:Flag → PhysicalEdge)
    (J η A:ℝ)(hJ:0<J)(hη:0<η)(hA:1≤A)(hη1:η≤1)
    (hr:∀u∈radiusSet,1≤r u)
    (hm:∀e∈edgeSet,1≤m e)(hn:∀e∈edgeSet,1≤n e)
    (pM:RepairMatchingAnchor.Polygon h m)(pN:RepairMatchingAnchor.Polygon h n)
    (hpos:∀t∈flagSet,0<h t)
    (topM:∀t∈flagSet,dm t∈sideSet t ∧ ∀f∈sideSet t,m f≤m (dm t))
    (topN:∀t∈flagSet,dn t∈sideSet t ∧ ∀f∈sideSet t,n f≤n (dn t))
    (hbig:∀t∈flagSet,3*(η*J)<h t)(hupper:∀t∈flagSet,h t≤A*J)
    (hsep:∀e∈edgeSet,e∉FiniteJSmallRadialComplement.equalityGraph.toFinset  → 
      ∀t∈flagSet,∀u∈flagSet,t≠u → FiniteJSmallRadialComplement.carries e t=true → 
      FiniteJSmallRadialComplement.carries e u=true → 4*(η*J)< |h t-h u|) :
    let Q:=wholeSurplus (fun u=>log (r u)) (fun e=>log (m e)) (fun e=>log (n e)) (fun t=>log (h t))
    let slack:=48*log 3+(log A-log η)/2
    (∀u∈radiusSet,log (r u)/2-slack≤Q) ∧
    (∀e∈edgeSet,e∉designatedSet → log (m e)/2-slack≤Q) ∧
    (∀e∈edgeSet,e∉designatedSet → log (n e)/2-slack≤Q) := by
  have h0:=radialTotal_nonneg r hr
  have h1:0≤totalSurplus h m:=sum_nonneg (surplus_nonnegative h m dm pM hpos hm topM)
  have h2:0≤totalSurplus h n:=sum_nonneg (surplus_nonnegative h n dn pN hpos hn topN)
  have h3:=wholeSurplus_identity r m n h
  have hC:0≤log A-log η:=sub_nonneg.mpr (by linarith [log_nonneg hA,log_nonpos hη.le hη1])
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro u hu
    linarith [radialTotal_controls r hr u hu]
  · intro e he hne
    have z:=cap_surplus_controls_nonnominal h m dm J η A hJ hη hA hη1 pM hpos hm topM hbig hupper hsep e he hne
    linarith
  · intro e he hne
    have z:=cap_surplus_controls_nonnominal h n dn J η A hJ hη hA hη1 pN hpos hn topN hbig hupper hsep e he hne
    linarith

#print axioms wholeSurplus_coercive
end
end LQG.SpinFoam.RepairBandPressure
