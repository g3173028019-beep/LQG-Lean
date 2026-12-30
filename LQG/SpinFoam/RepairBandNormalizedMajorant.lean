import LQG.SpinFoam.RepairBandSurplus
import LQG.SpinFoam.RepairBandDyadic

/-! Actual physical shell coercivity followed by the exponential
normalization of the old matched pressure proof. Each shell coordinate
is a genuine dyadic bin of exactly one original physical color. -/
namespace LQG.SpinFoam.RepairBandPressure
open Finset Real
open RepairMatchingAnchor RepairMixedSidePressure
noncomputable section
set_option maxHeartbeats 400000

structure BinLower (f:Shell)(r:ℕ → ℝ)(m n:PhysicalEdge → ℝ):Prop where
  input : ∀ e:SideIndex, (f (.inl (.inl e)):ℝ)*log 2≤log (m e.val)
  output : ∀e:SideIndex, (f (.inl (.inr e)):ℝ)*log 2≤log (n e.val)
  radial : ∀u:RadialIndex, (f (.inr u):ℝ)*log 2≤log (r u.val)

/-- Actual max-height among nonnominal ordinary and all radial
physical labels; the competing large matching colors are not counted
again. -/
theorem physicalHeight_coercivity (f:Shell)(r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(Q C:ℝ)
    (hBin:BinLower f r m n)(hQ: -C≤Q)
    (hr:∀u∈radiusSet,log (r u)/2-C≤Q)
    (hm:∀e∈edgeSet,e∉designatedSet → log (m e)/2-C≤Q)
    (hn:∀e∈edgeSet,e∉designatedSet → log (n e)/2-C≤Q) :
    ((physicalHeight f:ℝ)*log 2)/2-C≤Q := by
  let g:ShellIndex → ℕ:=fun i=>match i with
    | .inl (.inl e)=>if e.val∈designatedSet then 0 else f i
    | .inl (.inr e)=>if e.val∈designatedSet then 0 else f i
    | .inr _=>f i
  have he:(univ:Finset ShellIndex).Nonempty:=card_pos.mp (by rw [card_univ,shell_dimension];decide)
  obtain ⟨i,hi,hg⟩:=exists_mem_eq_sup univ he g
  have heq:physicalHeight f=(univ:Finset ShellIndex).sup g:=by
    unfold physicalHeight
    apply congrArg ((univ:Finset ShellIndex).sup)
    funext j
    rcases j with (e|e)|u
    · by_cases h:e.val∈designatedSet <;> simp [g,h]
    · by_cases h:e.val∈designatedSet <;> simp [g,h]
    · rfl
  have hg':g i=physicalHeight f:=hg.symm.trans heq.symm
  rw [←hg']
  rcases i with (e|e)|u
  · simp only [g]
    split_ifs with h
    · simpa using hQ
    · linarith [hBin.input e,hm e.val e.property h]
  · simp only [g]
    split_ifs with h
    · simpa using hQ
    · linarith [hBin.output e,hn e.val e.property h]
  · simp only [g]
    linarith [hBin.radial u,hr u.val u.property]

def normalizedBandMajorant (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)
    (da db:Flag → Fin 3 → ℝ)(fa fb:Flag → ℝ) : ℝ :=
  exp (2*(∑t∈flagSet,log (h t)) -
      ((∑t∈flagSet,gain (coordinates (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb t)) -
        wholeCost (log∘r) (log∘m) (log∘n)))

/-- Whole mixed-side log coercivity gives precisely J^48-normalized
exponential height decay, for every actual compatible shell. The only
analytic input here is the true already-derived local map gain (Gains);
the shell estimate itself follows, not an assumed pressure bound. -/
theorem actual_normalized_majorant (f:Shell)
    (r:ℕ → ℝ)(m n:PhysicalEdge → ℝ)(h:Flag → ℝ)(dm dn:Flag → PhysicalEdge)
    (J η A:ℝ)(hJ:0<J)(hη:0<η)(hA:1≤A)(hη1:η≤1)
    (hr:∀u∈radiusSet,1≤r u)
    (hm:∀e∈edgeSet,1≤m e)(hn:∀e∈edgeSet,1≤n e)
    (pM:RepairMatchingAnchor.Polygon h m)(pN:RepairMatchingAnchor.Polygon h n)
    (hpos:∀t∈flagSet,0<h t)
    (topM:∀t∈flagSet,dm t∈sideSet t ∧ ∀e∈sideSet t,m e≤m (dm t))
    (topN:∀t∈flagSet,dn t∈sideSet t ∧ ∀e∈sideSet t,n e≤n (dn t))
    (hbig:∀t∈flagSet,3*(η*J)<h t)(hupper:∀t∈flagSet,h t≤A*J)
    (hsep:∀e∈edgeSet,e∉FiniteJSmallRadialComplement.equalityGraph.toFinset  → 
      ∀t∈flagSet,∀u∈flagSet,t≠u → FiniteJSmallRadialComplement.carries e t=true → 
      FiniteJSmallRadialComplement.carries e u=true → 4*(η*J)< |h t-h u|)
    (hBin:BinLower f r m n)
    (da db:Flag → Fin 3 → ℝ)(fa fb:Flag → ℝ)(B:Flag → Branch)
    (g:∀t∈flagSet,Gains (coordinates (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb t))
    (p:∀t∈flagSet,RepairMixedSidePressure.Polygon
      (coordinates (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb t) (B t)):
    normalizedBandMajorant r m n h da db fa fb ≤
      exp ((48*log 3+(log A-log η)/2)/96)*exp (-log 2*(physicalHeight f:ℝ)/192) := by
  let Q:=wholeSurplus (log∘r) (log∘m) (log∘n) (log∘h)
  let C:=48*log 3+(log A-log η)/2
  have hc:=wholeSurplus_coercive r m n h dm dn J η A hJ hη hA hη1 hr hm hn pM pN
    hpos topM topN hbig hupper hsep
  have hQ:-C≤Q:=by
    have hne:radiusSet.Nonempty:=by decide +kernel
    obtain ⟨u,hu⟩:=hne
    have hlog:=log_nonneg (hr u hu)
    exact (by linarith : -C≤log (r u)/2-C).trans (hc.1 u hu)
  have hQh:=physicalHeight_coercivity f r m n Q C hBin hQ hc.1 hc.2.1 hc.2.2
  have hmarg:=actual_band_strict (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb B g p
  unfold normalizedBandMajorant
  rw [←exp_add]
  apply exp_le_exp.mpr
  change 2*(∑t∈flagSet,(log∘h) t) -
    ((∑t∈flagSet,gain (coordinates (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb t)) -
      wholeCost (log∘r) (log∘m) (log∘n)) ≤
    C/96 + -log 2*(physicalHeight f:ℝ)/192
  change (∑t∈flagSet,gain (coordinates (log∘r) (log∘m) (log∘n) (log∘h) da db fa fb t)) -
    wholeCost (log∘r) (log∘m) (log∘n)≥2*(∑t∈flagSet,(log∘h) t)+Q/96 at hmarg
  linarith

#print axioms actual_normalized_majorant
end
end LQG.SpinFoam.RepairBandPressure
