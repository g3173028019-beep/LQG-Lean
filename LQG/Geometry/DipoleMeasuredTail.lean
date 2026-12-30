import LQG.Geometry.DipoleFluxTailBounds
/-! Link the survival variable directly to a sum over actual measured
magnetic spin projections. Entire aggregated events, including median
or large-deviation thresholds, require no appeal to a separate 6j rule. -/
namespace LQG.Geometry.DipoleMeasuredTail
open Lean.Grind
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.NewtonSpectralInversion
open LQG.Geometry.DipolePhysicalSpectralLaw LQG.Geometry.HermitianSpinorCriterion
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.TwoBundleFluxNoise
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.LabeledMagneticFunctional
open LQG.Geometry.MarkedMagneticRead LQG.Geometry.FluxSpectralComponents
open LQG.Geometry.SubsetFluxCasimir
variable {I A R:Type} [Field R] [DecidableEq A]
attribute [local instance] Semiring.natCast Ring.intCast

def select (ok:Nat→Bool) (L:List (Nat×R)) := (L.map (fun p=>if ok p.1 then p.2 else 0)).sum

theorem pick_add (ok:Nat→Bool) (h:Nat) (w z:Nat→R) :
    select ok (ranked h (fun i=>w i+z i))=select ok (ranked h w)+select ok (ranked h z) := by
  induction h with
  | zero=>simp [select,ranked];grind
  | succ h ih=>
    simp only [ranked,select,List.map_cons,List.sum_cons] at ih ⊢
    cases e:ok h <;> simp [e,ih] <;> grind

theorem pick_atom (ok:Nat→Bool) (h q:Nat) (x:R) :
    select ok (ranked h (fun i=>if q=i then x else 0))=
    if q<h ∧ ok q then x else 0 := by
  induction h with
  | zero=>simp [select,ranked]
  | succ h ih=>
    simp only [ranked,select,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    by_cases e:q=h
    · subst q;cases eo:ok h <;> simp [eo] <;> grind
    · have eq:(q<h+1)=(q<h):=by apply propext;omega
      cases eo:ok h <;> simp [eo,e,eq] <;> grind

theorem pick_zero (ok:Nat→Bool) (h:Nat) : select ok (ranked h (fun _=>(0:R)))=0 := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    simp only [ranked,select,List.map_cons,List.sum_cons] at ih ⊢
    cases e:ok h <;> simp [e,ih] <;> grind

theorem pick_density (ok:Nat→Bool) (h:Nat) (xs:List I) (q:I→Nat) (p:I→R)
    (hb:∀t,t∈xs→q t<h) :
    select ok (ranked h (density xs q p))=(xs.map (fun t=>if ok (q t) then p t else 0)).sum := by
  induction xs with
  | nil=>exact pick_zero ok h
  | cons t ts ih=>
    have e1:=hb t (by simp);have e2:=ih (fun i hi=>hb i (by simp [hi]))
    have e:density (t::ts) q p=fun i=>(if q t=i then p t else 0)+density ts q p i:=by
      funext i;simp only [density,List.map_cons,List.sum_cons]
    rw [e,pick_add,pick_atom,e2];simp [e1]

theorem range_tail (f:Nat→Rat) (u h:Nat) :
    ((List.range h).map (fun t=>if u≤t then f t-f (t+1) else 0)).sum=
    if u≤h then f u-f h else 0 := by
  induction h with
  | zero=>by_cases he:u=0 <;> simp [he] <;> grind
  | succ h ih=>
    simp [List.range_succ,ih]
    by_cases e:u≤h
    · simp [e,show u≤h+1 by omega];grind
    · by_cases he:u=h+1
      · subst u;simp;grind
      · simp [e,show ¬u≤h+1 by omega];grind

/-- Sum of the actual eigencomponent amplitudes for j≥d/2+u, equal to
the original full packet amplitude times the rational survival function. -/
theorem actual_upper_event (e:Inclusion Rat R) (inj:Function.Injective (fun (n:Nat)=>(n:R)))
    (a b d u:Nat) (hu:u≤min a b+1) (tag:A→Bool) (v out:List A) (hd:(v++out).Nodup)
    (hl:(v++out).length=(a+b+d)+(a+b+d)) (hc:cnt tag (v++out) true=a+b+d)
    (hr:cnt tag v true=a+d) (hs:cnt tag v false=a) (br ke:Bool→Spinor R) :
    select (fun q=>decide (q+u≤a))
      ((components v (v.length/2+1) (waveOn (v++out) (ke∘tag))).map
      (fun c=>(c.1,fullRead (a+b+d) (v++out) (br∘tag) c.2)))=
      normNum (a+b+d) tag v out br ke*e.f (surv a b d u) := by
  let H:=normNum (a+b+d) tag v out br ke
  have hv:=total_cnt tag v;rw [hr,hs] at hv
  rw [exact_readings e inj a b d tag v out hd hl hc hr hs br ke,
      pick_density _ _ _ _ _ (by intro t ht;omega)]
  have hm:(List.range (min a b+1)).map (fun t=>if decide ((a-t)+u≤a) then e.f (mass a b d t)*H else 0)=
      (List.range (min a b+1)).map (fun t=>H*e.f (if u≤t then mass a b d t else 0)) := by
    apply List.map_congr_left;intro t ht;have he:=List.mem_range.mp ht
    by_cases hh:u≤t
    · simp [hh,show a-t+u≤a by omega];grind
    · simp [hh,show ¬a-t+u≤a by omega,e.zero];grind
  change _=H*_
  rw [hm,TwoRayCoherentIntertwiner.sum_out_factor]
  have hx:=inc_sum e ((List.range (min a b+1)).map (fun t=>if u≤t then mass a b d t else 0))
  simp only [List.map_map,Function.comp_def] at hx
  rw [←hx];unfold mass
  rw [range_tail,if_pos hu,zero_after a b d (min a b+1) (Nat.lt_succ_self _)]
  have e0:surv a b d u-0=surv a b d u:=by grind
  rw [e0]

#print axioms actual_upper_event
end LQG.Geometry.DipoleMeasuredTail
