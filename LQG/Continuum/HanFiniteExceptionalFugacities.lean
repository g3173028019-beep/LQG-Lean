import LQG.Continuum.HanIntegratedFugacityPolynomial
import LQG.Continuum.HanGenericEvenPressure
/-! At A=3m+1 the 2^4 box has 96 faces and its original partition is
a polynomial of degree ≤96m in λ. Outside at most that many candidate
values at the given cap, a nonzero 2^4 seed guarantees positivity
and existence of the actual thermodynamic pressure for ALL even boxes.
This does not imply uniform lower large-m weights for those fugacities. -/
noncomputable section
open Polynomial Finset Filter Real Set
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem raw_normalized_box (a b c d:ℕ){m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0):
 rawBox (generators a b c d) (3*m+1) (t^3/4) g h=
 siteFactor h (t^3/4) (3*m+1)^(vbox a b c d)*rectangle a b c d m t g:=by
  have lp:0<t^3/4:=by positivity
  rw [raw_box _ (by omega:3 ≤ 3*m+1) lp,four_card,←frame_box_polar _ hm lp];rfl
theorem upper_benchmark:upperT∈band ∧ eta upperT≠0:=by
  have b:upperT∈band:=right_mem_Icc.mpr (by norm_num [lowerT,upperT])
  have q:1/100000 < packet true upperT 0 0:=by norm_num [packet,CenterResidue.step,probe,CenterResidue.rel,HanFace.cas,upperT,Fin.reduceFinMk]
  have e:=(abs_le.mp (uniform_error true b 0)).1
  have a:0<allMean true upperT 0:=by linarith
  have d:=denominator_lower b
  exact ⟨b,(mul_pos (by norm_num [upperT]:0<(upperT^3-1)/(upperT^3+1)) (div_pos a (by linarith))).ne'⟩
theorem finite_exceptional {g:ℝ}{h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∃E:Finset ℝ,E.card ≤ 96*m ∧ ∀t:ℝ,0<t→
 ((t^3/4∈E)↔∀a b c d,rawBox (generators a b c d) (3*m+1) (t^3/4) g h=0) ∧
 (t^3/4∉E→HasPressure m t g ∧ ∀a b c d,0<rawBox (generators a b c d) (3*m+1) (t^3/4) g h):=by
  classical
  obtain ⟨b,nz⟩:=upper_benchmark
  filter_upwards [uniform_even_raw_signed b nz g hp (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m certified hm
  obtain ⟨Q,degree,model⟩:=integrated_fugacity (generators 0 0 0 0) (by omega:3 ≤ 3*m+1) g h
  have nz:Q≠0:=by
    intro bad;have h:=model (upperT^3/4)
    rw [bad,eval_zero] at h;exact (certified 0 0 0 0).1.ne' h.symm
  let E:=Q.roots.toFinset
  have cap:polynomialCap (Four 0 0 0 0) (3*m+1)=96*m:=by
    rw [polynomialCap,four_card,show vbox 0 0 0 0=16 by rfl,show (3*m+1)/3=m by omega];omega
  refine ⟨E,Q.roots.toFinset_card_le.trans ((Polynomial.card_roots' Q).trans (degree.trans cap.le)),?_⟩
  intro t tp
  have lp:0<t^3/4:=by positivity
  let K:=siteFactor h (t^3/4) (3*m+1)
  have kp:0<K:=mul_pos (pow_pos (show 0<(h:ℝ) from hp) _) (pow_pos (HanFace.positive_partition lp (by omega:3 ≤ 3*m+1)) _)
  have root:t^3/4∈E↔rectangle 0 0 0 0 m t g=0:=by
    rw [show (t^3/4∈E)↔ Q.IsRoot (t^3/4) from Multiset.mem_toFinset.trans (Polynomial.mem_roots nz),Polynomial.IsRoot,
        model,raw_normalized_box 0 0 0 0 hm tp]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ kp.ne'))
  constructor
  · constructor
    · intro e a b c d
      rw [raw_normalized_box a b c d hm tp,zero_all_boxes hm tp g (root.mp e),mul_zero]
    · intro zero;apply root.mpr
      have s:=zero 0 0 0 0
      rw [raw_normalized_box 0 0 0 0 hm tp] at s;exact (mul_eq_zero.mp s).resolve_left (pow_ne_zero _ kp.ne')
  · intro notbad
    have z:rectangle 0 0 0 0 m t g≠0:=fun z=>notbad (root.mpr z)
    obtain ⟨L,_⟩:=universal_levels 0 0 0 hm tp g
    have pos:0<rectangle 0 0 0 0 m t g:=lt_of_le_of_ne (by rw [cylinder_moment L];positivity) z.symm
    obtain ⟨u,up,S⟩:=universal_floor hm tp g pos
    refine ⟨generic_pressure hm tp g pos,?_⟩;intro a b c d
    rw [raw_normalized_box a b c d hm tp];exact mul_pos (pow_pos kp _) ((pow_pos up _).trans_le (S a b c d))
#print axioms finite_exceptional
end LQG.Continuum.HanBulk
