import LQG.SpinFoam.RepairMixedSidePressure
import LQG.SpinFoam.FiniteJSmallRadialComplement

/-! Original 24-flag geometry anchor used by the strict pressure tail.
The finite leaf identity is stronger than the old matching enumeration:
every true designated edge is forced by a degree-one endpoint in the
actual nominal equality graph. No new graph or approximation. -/
namespace LQG.SpinFoam.RepairMatchingAnchor
open Finset
open FiniteJSmallRadialComplement
abbrev Flag := FiniteJSmallRadialComplement.Face
abbrev PhysicalEdge := FiniteJSmallRadialComplement.Edge
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def sideSet (t:Flag):Finset PhysicalEdge := edges.toFinset.filter (fun e=>carries e t)
def eqSet (t:Flag):Finset PhysicalEdge := equalityGraph.toFinset.filter (fun e=>carries e t)
def flagSet : Finset Flag := flags.toFinset
def designatedSet : Finset PhysicalEdge := designated.toFinset

theorem each_flag_three (t:Flag)(ht:t∈flagSet): (sideSet t).card=3 := by
  have H:∀t∈flags,(sideSet t).card=3 := by decide +kernel
  exact H t (by simpa [flagSet] using ht)

theorem each_edge_two (e:PhysicalEdge)(he:e∈edges.toFinset):
    (flagSet.filter (fun t=>carries e t)).card=2 := by
  have H:∀e∈edges,(flagSet.filter (fun t=>carries e t)).card=2 := by decide +kernel
  exact H e (by simpa using he)

theorem designated_incidence (t:Flag)(ht:t∈flagSet):
    (designatedSet.filter (fun e=>carries e t)).card=1 := by
  have H:∀t∈flags,(designatedSet.filter (fun e=>carries e t)).card=1 := by decide +kernel
  exact H t (by simpa [flagSet] using ht)

theorem designated_forced (e:PhysicalEdge)(he:e∈designatedSet):
    ∃t∈flagSet,eqSet t={e} := by
  have H:∀e∈designated,∃t∈flags,eqSet t={e} := by decide +kernel
  obtain ⟨t,ht,heq⟩:=H e (by simpa [designatedSet] using he)
  exact ⟨t,by simpa [flagSet] using ht,heq⟩

/-- For each real flag one chooses an actual incident dominant, by
maximizing its three physical ordinary colors. -/
theorem exists_dominant (t:Flag)(ht:t∈flagSet)(w:PhysicalEdge → ℝ):
    ∃ e∈sideSet t,∀ f∈sideSet t,w f≤w e := by
  have hn:(sideSet t).Nonempty:=card_pos.mp (by rw [each_flag_three t ht];decide)
  exact exists_max_image _ w hn

def Polygon (h:Flag → ℝ)(w:PhysicalEdge → ℝ):Prop :=
  ∀t∈flagSet,h t≤∑e∈sideSet t,w e ∧
    ∀e∈sideSet t,w e≤h t+∑f∈(sideSet t).erase e,w f

/-- Actual compact cap polygon, rank and shared edge identities imply
the dominant-to-h mismatch is bounded by the two genuine side lows. -/
theorem dominant_estimates (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(t:Flag)(ht:t∈flagSet)
    (hp:Polygon h w)(e:PhysicalEdge)(he:e∈sideSet t)
    (hdom:∀f∈sideSet t,w f≤w e)
    (L:ℝ)(hsmall:∀f∈sideSet t,f≠e → w f≤L):
    h t≤3*w e ∧ |w e-h t|≤2*L := by
  have h1 : (∑f∈sideSet t,w f)≤3*w e := by
    have z:=sum_le_sum hdom
    simpa [each_flag_three t ht] using z
  have h2 : (∑f∈(sideSet t).erase e,w f)≤2*L := by
    have z:=sum_le_sum (s:=(sideSet t).erase e)
      (fun f hf=>hsmall f (mem_erase.mp hf).2 (mem_erase.mp hf).1)
    simpa [card_erase_of_mem he,each_flag_three t ht] using z
  have hs:=sum_erase_add _ w he
  refine ⟨(hp t ht).1.trans h1,?_⟩
  apply abs_le.mpr
  constructor <;> linarith [(hp t ht).1,(hp t ht).2 e he]

/-- For the original equality graph, if all actual non-dominant
incident dimensions lie below the macroscopic threshold then the
dominants form exactly its nominal matching. This is the global
matching constraint that rules out nonnominal collapsing color branches. -/
theorem nominal_dominants (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(dom:Flag → PhysicalEdge)(L:ℝ)
    (hp:Polygon h w)
    (htop:∀t∈flagSet,dom t∈sideSet t ∧ ∀f∈sideSet t,w f≤w (dom t))
    (hsmall:∀t∈flagSet,∀f∈sideSet t,f≠dom t → w f≤L)
    (hbig:∀t∈flagSet,3*L<h t)
    (hsep:∀e∈edges.toFinset, e∉equalityGraph.toFinset  → 
      ∀t∈flagSet,∀u∈flagSet,t≠u → carries e t=true → carries e u=true → 4*L < |h t-h u|):
    ∀t∈flagSet,dom t∈designatedSet := by
  classical
  have hb(t:Flag)(ht:t∈flagSet):L<w (dom t):=by
    have z:=(dominant_estimates h w t ht hp (dom t) (htop t ht).1 (htop t ht).2
      L (fun f hf hne=>hsmall t ht f hf hne)).1
    linarith [hbig t ht]
  have hshare(t u:Flag)(ht:t∈flagSet)(hu:u∈flagSet)(hc:carries (dom t) u=true):
      dom u=dom t:=by
    by_contra hh
    have hm:dom t∈sideSet u := by
      have he:dom t∈edges.toFinset:=(mem_filter.mp (htop t ht).1).1
      exact mem_filter.mpr ⟨he,by simpa using hc⟩
    have z:=hsmall u hu (dom t) hm (Ne.symm hh)
    exact (not_le_of_gt (hb t ht)) z
  have heq(t:Flag)(ht:t∈flagSet):dom t∈eqSet t:=by
    have h0:=mem_filter.mp (htop t ht).1
    have hh:(flagSet.filter (fun u=>carries (dom t) u)).card=2:=each_edge_two _ h0.1
    have hm : t∈flagSet.filter (fun u=>carries (dom t) u):=mem_filter.mpr ⟨ht,h0.2⟩
    have hn:((flagSet.filter (fun u=>carries (dom t) u)).erase t).Nonempty:=
      card_pos.mp (by rw [card_erase_of_mem hm,hh]; decide)
    obtain ⟨u,hu⟩:=hn
    have hu' := mem_filter.mp (mem_erase.mp hu).2
    have hs:=hshare t u ht hu'.1 (by simpa using hu'.2)
    have m₁:|w (dom t)-h t|≤2*L:=(dominant_estimates h w t ht hp _ (htop t ht).1
      (htop t ht).2 L (fun f hf hne=>hsmall t ht f hf hne)).2
    have m₂:|w (dom t)-h u|≤2*L:=by
      rw [←hs]
      exact (dominant_estimates h w u hu'.1 hp _ (htop u hu'.1).1 (htop u hu'.1).2 L
        (fun f hf hne=>hsmall u hu'.1 f hf hne)).2
    have hdiff:|h t-h u|≤4*L:=by
      calc
        _ = |(h t-w (dom t))+(w (dom t)-h u)|:=by ring_nf
        _ ≤ |h t-w (dom t)|+|w (dom t)-h u|:=abs_add_le _ _
        _ ≤ _ := by rw [abs_sub_comm (h t)];linarith
    have he:dom t∈equalityGraph.toFinset:=by
      by_contra hne
      exact (not_lt_of_ge hdiff) (hsep (dom t) h0.1 hne t ht u hu'.1
        (Ne.symm (mem_erase.mp hu).1) (by simpa using h0.2) (by simpa using hu'.2))
    exact mem_filter.mpr ⟨he,h0.2⟩
  have hforced(e:PhysicalEdge)(hE:e∈designatedSet):∀t∈flagSet,carries e t=true → dom t=e:=by
    obtain ⟨u,hu,huE⟩:=designated_forced e hE
    have hx:=heq u hu
    rw [huE,mem_singleton] at hx
    intro t ht hc
    have hc' : carries (dom u) t=true:=by rw [hx];exact hc
    exact (hshare u t hu ht hc').trans hx
  intro t ht
  have hne : (designatedSet.filter (fun e=>carries e t)).Nonempty:=
    card_pos.mp (by rw [designated_incidence t ht];decide)
  obtain ⟨e,he⟩:=hne
  have hm:=mem_filter.mp he
  rw [hforced e hm.1 t ht (by simpa using hm.2)]
  exact hm.1

/-- A whole physical nonnominal color is necessarily a nondominant
one at some flag, unless the small-side condition already fails. -/
theorem nonnominal_low (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(dom:Flag → PhysicalEdge)(L:ℝ)
    (hp:Polygon h w)(htop:∀t∈flagSet,dom t∈sideSet t ∧ ∀f∈sideSet t,w f≤w (dom t))
    (hsmall:∀t∈flagSet,∀f∈sideSet t,f≠dom t → w f≤L)
    (hbig:∀t∈flagSet,3*L<h t)
    (hsep:∀e∈edges.toFinset,e∉equalityGraph.toFinset → 
      ∀t∈flagSet,∀u∈flagSet,t≠u → carries e t=true → carries e u=true → 4*L < |h t-h u|)
    (e:PhysicalEdge)(he:e∈edges.toFinset)(hn:e∉designatedSet): w e≤L := by
  have hnom:=nominal_dominants h w dom L hp htop hsmall hbig hsep
  have hne:(flagSet.filter (fun t=>carries e t)).Nonempty:=card_pos.mp
    (by rw [each_edge_two e he];decide)
  obtain ⟨t,ht⟩:=hne
  obtain ⟨ht',hc⟩:=mem_filter.mp ht
  have hs:e∈sideSet t:=mem_filter.mpr ⟨he,hc⟩
  exact hsmall t ht' e hs (fun heq=>hn (heq ▸ hnom t ht'))

#print axioms nominal_dominants
#print axioms nonnominal_low
end
end LQG.SpinFoam.RepairMatchingAnchor
