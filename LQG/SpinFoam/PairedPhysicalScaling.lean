import LQG.SpinFoam.PhysicalMagneticLayer
import LQG.SpinFoam.PairedBoosterScaling

/-! For every real Barbero–Immirzi parameter the normalized double-singlet
radial integrand stays coherent on a genuine (2j+1)^(-1/2) layer.
Its absolute integral has sharp order (2j+1)^(-3/2); the implicit
positive constants are allowed to depend on γ. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Real Finset Set Filter LightlikePort
open scoped Topology
noncomputable section

def physicalWidth (γ:ℝ)(n:ℕ):ℝ:=identityWidth n/coherencePenalty γ

theorem full_four_core (γ:ℝ)(n:ℕ){R:ℝ}(low:0 ≤ R)(high:R ≤ physicalWidth γ n):
    (1/16:ℝ)*R^2 ≤ pairedProfile γ n R:=by
  let P:=coherencePenalty γ;let d:=spinDim n;let δ:=identityWidth n
  have p1:1 ≤ P:=by dsimp [P,coherencePenalty];linarith [mul_nonneg (sq_nonneg γ) (sq_nonneg angularRate)]
  have pp:0<P:=lt_of_lt_of_le zero_lt_one p1
  have dp:0<d:=by dsimp [d,spinDim];positivity
  have de:0<δ:=by dsimp [δ,identityWidth,spinDim];positivity
  have s:δ^2=d⁻¹:=by dsimp [δ,identityWidth];rw [inv_pow,Real.sq_sqrt dp.le]
  have d1:1≤d:=by dsimp [d,spinDim];linarith [Nat.cast_nonneg n (α:=ℝ)]
  have x1:δ≤1:=by have v:d⁻¹≤1:=(inv_le_one₀ dp).mpr d1;nlinarith [s]
  have pr:P*R≤δ:=by simpa only [mul_comm R P] using (le_div_iff₀ pp).mp high
  have hp:R≤P*R:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right p1 low
  have R1:R/2≤1:=by linarith
  have sq:P*R^2≤d⁻¹:=by
    have u:0≤P*R:=mul_nonneg pp.le low
    calc P*R^2 = (P*R)*R:=by ring
         _ ≤ (P*R)*(P*R):=mul_le_mul_of_nonneg_left hp u
         _ = (P*R)^2:=by ring
         _ ≤ δ^2:=pow_le_pow_left₀ u pr _
         _ = _:=s
  have nr:((n:ℝ)+2)/d ≤ 2:=by apply (div_le_iff₀ dp).mpr;dsimp [d,spinDim];linarith [Nat.cast_nonneg n (α:=ℝ)]
  have cap:P*((n:ℝ)+2)*(R/2)^2 ≤ 1/2:=by
    have h:=mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ (n:ℝ)+2)
    rw [←div_eq_mul_inv] at h;nlinarith only [h,nr]
  have half(k:ℕ)(hk:k∈range (n+1)):(1/2:ℝ)≤‖magneticTransfer γ (R/2) n k‖:=by
    have u:=magnetic_layer_loss (Nat.lt_succ_iff.mp (mem_range.mp hk)) γ (by linarith:0≤R/2) R1
    change 1-P*((n:ℝ)+2)*(R/2)^2 ≤ _ at u;linarith only [u,cap]
  have h(k:ℕ)(hk:k∈range (n+1)):(1/2:ℝ)^2≤‖magneticTransfer γ (R/2) n k‖^2:=
    pow_le_pow_left₀ (by norm_num) (half k hk) _
  have m:d*(1/2:ℝ)^2 ≤ magneticMass γ R n:=by simpa [d,spinDim,magneticMass] using (sum_le_sum h)
  have b:(1/2:ℝ)^2 ≤ magneticMass γ R n/d:=(le_div_iff₀ dp).mpr (by linarith only [m])
  unfold pairedProfile
  have t:=mul_le_mul (pow_le_pow_left₀ low (self_le_sinh_iff.mpr low) 2)
    (pow_le_pow_left₀ (sq_nonneg _) b 2) (sq_nonneg _) (sq_nonneg _)
  apply le_trans _ t;apply le_of_eq;ring

theorem paired_four_lower_all (γ:ℝ):∃c:ℝ,0<c ∧ ∀ᶠ n:ℕ in atTop,c*(identityWidth n)^3≤pairedArea γ n:=by
  let P:=coherencePenalty γ
  have pp:0<P:=by dsimp [P,coherencePenalty];positivity
  refine ⟨1/(48*P^3),by positivity,?_⟩
  obtain ⟨A,ap,b⟩:=bounded_radial_flux γ
  filter_upwards [b] with n h
  let e:=physicalWidth γ n
  have ep:0<e:=div_pos (by unfold identityWidth spinDim;positivity) pp
  have i:IntegrableOn (pairedProfile γ n) (Ioi 0):=(shell_estimate γ A ap h).1
  have ie:IntegrableOn (pairedProfile γ n) (Ioc 0 e):=i.mono_set (fun _ hx=>hx.1)
  have m: (∫R in Ioc (0:ℝ) e,pairedProfile γ n R)≤pairedArea γ n:=
    setIntegral_mono_set i (Eventually.of_forall (fun x=>by change 0≤pairedProfile γ n x;unfold pairedProfile;positivity))
      (Eventually.of_forall (fun _ hx=>hx.1))
  have j:IntegrableOn (fun x:ℝ=>(1/16:ℝ)*x^2) (Ioc 0 e):=(continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have l:=integral_mono_ae j ie (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx;exact full_four_core γ n hx.1.le hx.2)
  apply le_trans _ (l.trans m);apply le_of_eq
  rw [←intervalIntegral.integral_of_le ep.le,intervalIntegral.integral_const_mul,integral_pow]
  simp [e,physicalWidth,P];ring

#print axioms full_four_core
#print axioms paired_four_lower_all
end
end LQG.SpinFoam.Magnetic
