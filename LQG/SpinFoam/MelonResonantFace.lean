import LQG.SpinFoam.MelonDualPair
import LQG.SpinFoam.MelonFaceResolvent
/-! The singularity of the radial internal-spin generating function tests
a *closed two-vertex cycle*, not just saturation of each isolated wedge.
Both coherent spinors have to align at both ends AND the two physical
complex wedge phases must coincide. No stationarity of every other
integration variable follows from this face equation alone. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
lemma contractions(a b:ℂ)(A:‖a‖≤1)(B:‖b‖≤1):
    conj a*b=1 ↔ ‖a‖=1 ∧ a=b:=by
  have self (h:‖a‖=1):conj a*a=1:=by rw [←normSq_eq_conj_mul_self,normSq_eq_norm_sq,h];norm_num
  constructor
  · intro H;have v:=congrArg norm H;simp only [norm_mul,norm_conj,norm_one] at v
    have k:‖a‖=1:=le_antisymm A (v ▸ mul_le_of_le_one_right (norm_nonneg a) B)
    refine ⟨k,?_⟩
    calc a=a*(conj a*b):=by rw [H,mul_one]
         _=(conj a*a)*b:=by ring
         _=b:=by rw [self k,one_mul]
  · rintro ⟨h,rfl⟩;exact self h
def aligned(D:Boundary)(u:Rays)(x:Point)(e:Face):Prop:=
  (∃c:ℂ,front u e=scale c (transport (fixLast x.1 e.1.1) (chart (x.2 e)))) ∧
  (∃d:ℂ,antipode (back D u e)=scale d (transport (fixLast x.1 e.1.2) (chart (x.2 e))))
lemma alignment_iff(γ:ℝ)(D:Boundary)(u:Rays)(x:Point)(e:Face):
    ‖phase γ D u x e‖=1 ↔ aligned D u x e:=by
  have eq:‖phase γ D u x e‖^2=lorentzRatio (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (chart (x.2 e)) (front u e) (back D u e):=by
    rw [←normSq_eq_norm_sq,phase,eprlIntegrand_normSq,pow_one]
  have H:lorentzRatio (fixLast x.1 e.1.1) (fixLast x.1 e.1.2) (chart (x.2 e)) (front u e) (back D u e)=1 ↔ aligned D u x e:=saturated_iff_aligned _ _ (chart_ne _) ((boundary 0 0 D u).source_norm e) ((boundary 0 0 D u).sink_norm e)
  rw [←H,←eq]
  constructor;intro h;rw [h,one_pow];intro h;nlinarith [norm_nonneg (phase γ D u x e)]
lemma resonant_iff(γ:ℝ)(A B:Boundary)(t:Sample)(e:Internal):
    cycle γ A B t e=1 ↔ aligned A t.1 t.2.1 e ∧ aligned B t.1 t.2.2 e ∧ phase γ A t.1 t.2.1 e=phase γ B t.1 t.2.2 e:=by
  rw [cycle,contractions _ _ (phase_bound ..) (phase_bound ..),←alignment_iff γ A,←alignment_iff γ B]
  constructor
  · rintro ⟨a,h⟩;exact ⟨a,h ▸ a,h⟩
  · rintro ⟨a,_,h⟩;exact ⟨a,h⟩
lemma no_singularity{z:ℂ}(hn:z≠1):ContinuousAt resolvent z:=
  (by unfold resolvent numerator;fun_prop (disch:=exact pow_ne_zero 6 (sub_ne_zero.mpr hn.symm)))
lemma threshold_numerator:numerator 1=120:=by norm_num [numerator]
#print axioms resonant_iff
end
end LQG.SpinFoam.Melon
