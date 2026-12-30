import LQG.Phenomenology.HorizonClosedAreaMeasurement
import LQG.Phenomenology.HorizonQuantumCasimirProjection

/-! # Spectrally projected, closed-area horizon entropy
Each terminal spin contributes its fusion multiplicity times the number
of magnetic basis directions passing *both* the q-Casimir and magnetic
measurements. While c<k, no second lowering direction from a different
magnetic period can satisfy these tests. Even comparing different (growing)
levels for the stationary and rotating ensembles leaves an exponential
entropy deficit at a fixed macroscopic rotation fraction. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset Filter
open scoped Topology
noncomputable section

def projectedClosed(k:ℕ)(u:ℝ)(hu:0<u)(A ε:ℝ)(c:ℕ):ℝ:=
  ∑a∈range (k+1),angularMultiplicity k c a*closedShell k u hu A ε a

theorem interior_projected {k c:ℕ}(hc:c<k){u:ℝ}(hu:0<u)(A ε:ℝ):
    projectedClosed k u hu A ε c=closedShell k u hu A ε c:=by
  unfold projectedClosed
  calc _=∑a∈range (k+1),if a=c then closedShell k u hu A ε c else 0:=by
          apply sum_congr rfl;intro a ha
          rw [projected_multiplicity (Nat.lt_succ_iff.mp (mem_range.mp ha)) hc]
          split_ifs with h
          · subst a;simp
          · simp
       _=_:=by simp [mem_range.mpr (show c<k+1 by omega)]

theorem unwrapped_macroscopic_deficit {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k k₀ c:ι→ℕ}{u β v ε:ℝ}
    (hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hv:0<v)(he:0<ε)
    (hA:Tendsto A l atTop)(hk₀:Tendsto k₀ l atTop)(hc:∀ᶠ i in l,c i<k i)
    (hm:∀ᶠ i in l,v*A i≤(c i:ℝ)):
    ∃d C:ℝ,0<d ∧ 0<C ∧ ∀ᶠ i in l,
      projectedClosed (k i) u hu (A i) ε (c i)/projectedClosed (k₀ i) u hu (A i) ε 0≤C*exp (-d*A i):=by
  obtain ⟨d,C,hd,hC,HM⟩:=macroscopic_suppression hu hb hr (show 0<v/2 by positivity)
  refine ⟨d/2,C*exp ((β-d)*ε),by positivity,by positivity,?_⟩
  have g:=(closed_stationary hA hk₀ hu hb hr he).eventually_const_lt (show β-d/2<β by linarith)
  obtain ⟨D,HP⟩:=narrow_nonempty hu he
  filter_upwards [g,hA.eventually_gt_atTop 0,hA.eventually_ge_atTop ε,hA.eventually_ge_atTop D,hk₀.eventually_ge_atTop 2,hc,hm]
    with i hi hp hE ha Hk Hc hJ
  rw [interior_projected Hc,interior_projected (by omega : 0<k₀ i)]
  have p:0<closedShell (k₀ i) u hu (A i) ε 0:=(HP _ Hk _ ha).trans_le (half_inside_closed _ hu he.le _ _)
  have h:exp ((β-d/2)*A i)≤closedShell (k₀ i) u hu (A i) ε 0:=by
    rw [←exp_log p];exact exp_le_exp.mpr ((lt_div_iff₀ hp).mp hi).le
  have m:v/2*(A i+ε)≤(c i:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left hE hv.le,hJ]
  have tt:(micro (k i) u hu (A i+ε) (c i):ℝ)≤macroCount (k i) u hu (v/2) (A i+ε):=by exact_mod_cast individual_le_macro hu Hc.le m
  have t:=tt.trans (HM _ _ (by positivity))
  rw [div_le_iff₀ p]
  calc _≤C*exp ((β-d)*(A i+ε)):=(closed_inside_cumulative _ hu _ _ _).trans t
       _=C*exp ((β-d)*ε)*exp (-(d/2)*A i)*exp ((β-d/2)*A i):=by
          rw [mul_assoc,mul_assoc,←exp_add,←exp_add];congr 2;ring
       _≤_:=mul_le_mul_of_nonneg_left h (by positivity)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.unwrapped_macroscopic_deficit
