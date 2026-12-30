import LQG.Continuum.BoostJetDominated
import LQG.Continuum.BoostJetMoments
/-! First and second genuine derivatives of the compressed Lorentz boost
before specialising its principal-series label. The unbounded CP¹ chart
integral has been differentiated under the integral sign. -/
noncomputable section
open Real Set Complex Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.BoostJet
open LQG.SpinFoam.Magnetic
def V (n k:ℕ) (f:Polar→ℂ):ℂ:=((n:ℂ)+1)*∫t in Ioi (0:ℝ),(base n k t:ℂ)*f (angular t)
theorem magnetic_exact (g r:ℝ) (n k:ℕ):magneticTransfer g r n k=V n k (K n (g*n) r):=by
  unfold magneticTransfer V;congr 1;apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact magnetic_factor g r ht.le _ _
theorem jet_diff {n k:ℕ} (hk:k≤n) (rho r:ℝ):
    HasDerivAt (fun s=>V n k (K n rho s)) (V n k (K1 n rho r)) r ∧
    HasDerivAt (fun s=>V n k (K1 n rho s)) (V n k (K2 n rho r)) r:=by
  obtain ⟨c,d,e⟩:=continuity_jets n rho
  have h:=weighted_diff (base n k) (base_int hk) angular angular_continuous.measurable c d (dK n rho) r
  have j:=weighted_diff (base n k) (base_int hk) angular angular_continuous.measurable d e (dK1 n rho) r
  exact ⟨h.const_mul _,j.const_mul _⟩
private theorem real_monomial (n k j:ℕ) : V n k (fun u=>(u.val:ℂ)^j)=(rawMoment n k j:ℂ):=by
  unfold V rawMoment
  push_cast
  congr 1
  rw [←integral_complex_ofReal]
  apply integral_congr_ae;apply Eventually.of_forall;intro t;push_cast;rfl
private theorem complex_base {n k:ℕ} (hk:k≤n) : IntegrableOn (fun t=>(base n k t:ℂ)) (Ioi (0:ℝ)):=(base_int hk).ofReal
private theorem norm_base {n k:ℕ} (hk:k≤n):V n k (fun _=>1)=1:=by
  have e:rawMoment n k 0=moment n k 0:=by unfold rawMoment moment momentDensity;simp
  simpa [e,moment_zero hk] using real_monomial n k 0
theorem integrated_first {n k:ℕ}(hk:k≤n) (rho:ℝ):
    V n k (K1 n rho 0)=(rho:ℂ)*I*((n:ℂ)-2*k)/((n:ℂ)+2):=by
  let z:ℂ:=(rho:ℂ)*I
  have e:V n k (K1 n rho 0)=z*V n k (fun u=>(u.val:ℂ)^1):=by
    unfold V;simp only [zero_K1,pow_one];simp_rw [show ∀t:ℝ,(base n k t:ℂ)*((rho:ℂ)*I*((angular t).val:ℂ))=z*((base n k t:ℂ)*((angular t).val:ℂ)) by intro;dsimp [z];ring]
    rw [integral_const_mul];ring
  rw [e,real_monomial,angular_mean hk];unfold z;push_cast;ring
theorem integrated_second {n k:ℕ}(hk:k≤n) (rho:ℝ):
    V n k (K2 n rho 0)= -((n:ℂ)+2)+((n:ℂ)+2-(rho:ℂ)^2)*
      ((((n:ℂ)-2*k)^2+n+2)/(((n:ℂ)+2)*((n:ℂ)+3))):=by
  let a:ℂ:=-((n:ℂ)+2);let b:ℂ:=(n:ℂ)+2-(rho:ℂ)^2
  let F:=fun t=>(base n k t:ℂ)
  let U:=fun t=>((angular t).val:ℂ)^2
  have cu:Continuous U:=(Complex.continuous_ofReal.comp (continuous_subtype_val.comp angular_continuous)).pow 2
  have hi:=complex_base hk
  have hf:IntegrableOn (fun t=>F t*U t) (Ioi (0:ℝ)):=hi.mul_bdd cu.aestronglyMeasurable (c:=1) (Eventually.of_forall (fun t=>by
    rw [show ‖U t‖=|(angular t).val|^2 by simp [U,norm_pow]];exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (angular t).property)))
  have e:V n k (K2 n rho 0)=a*V n k (fun _=>1)+b*V n k (fun u=>(u.val:ℂ)^2):=by
    unfold V;simp only [zero_K2,mul_one]
    have h(t:ℝ): F t*(a+b*U t)=a*F t+b*(F t*U t):=by ring
    change ((n:ℂ)+1)*(∫t in Ioi (0:ℝ),F t*(a+b*U t))=_
    simp_rw [h];rw [integral_add (hi.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul];dsimp [F,U];ring
  rw [e,norm_base hk,real_monomial,angular_square hk];dsimp [a,b];push_cast;ring
#print axioms jet_diff
#print axioms integrated_second
end LQG.Continuum.BoostJet
