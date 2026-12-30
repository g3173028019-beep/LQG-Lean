import LQG.Phenomenology.SolvableClockMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! # Moving-grid limit shared by the weighted physical clock channels
Each odd frequency is exactly the midpoint of a cell of width 2π/s.
The floor map is used only to unfold the true pole sum into a Bochner
integral. A common integrable majorant holds for every insertion and
all sufficiently small grid spacings. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bin (h:ℝ)(n:ℕ):Set ℝ:=Ico (grid h n) (grid h (n+1))
def index (h t:ℝ):ℕ:=⌊t/h⌋₊
def midPoint (h t:ℝ):ℝ:=grid h (index h t)+h/2
def bandKernel (m:ℕ)(t:ℝ):ℂ:=((pole t)^(m+4))⁻¹

theorem in_bin {h t:ℝ}(hh:0<h)(ht:0≤t)(n:ℕ):t∈bin h n ↔ index h t=n:=by
  rw [index,Nat.floor_eq_iff (div_nonneg ht hh.le),bin,mem_Ico,grid_succ]
  unfold grid
  rw [le_div_iff₀ hh,div_lt_iff₀ hh]
  simp [add_mul]

theorem all_bins {h:ℝ}(hh:0<h):(⋃n:ℕ,bin h n)=Ici 0:=by
  ext t;rw [mem_iUnion,mem_Ici]
  constructor
  · rintro ⟨n,hn⟩;exact le_trans (show 0≤grid h n by unfold grid;positivity) hn.1
  · intro ht;exact ⟨index h t,(in_bin hh ht _).mpr rfl⟩

theorem distinct_bins {h:ℝ}(hh:0<h):Pairwise (fun n m=>Disjoint (bin h n) (bin h m)):=by
  intro n m hn;apply disjoint_left.mpr;intro t ht hs
  have h0:0≤t:=le_trans (show 0≤grid h n by unfold grid;positivity) ht.1
  exact hn (((in_bin hh h0 _).mp ht).symm.trans ((in_bin hh h0 _).mp hs))

theorem midpoint_error {h t:ℝ}(hh:0<h)(ht:0≤t):|midPoint h t -t|≤h/2:=by
  have H: t∈bin h (index h t):=(in_bin hh ht _).mpr rfl
  rcases H with ⟨h₁,h₂⟩;rw [grid_succ] at h₂
  unfold midPoint;rw [abs_le];constructor <;> linarith

theorem continuous_band (m:ℕ):Continuous (bandKernel m):=by
  unfold bandKernel;exact ((show Continuous pole by unfold pole;fun_prop).pow _).inv₀ (fun t=>pow_ne_zero _ (pole_ne t))

theorem midpoint_meas (h:ℝ):Measurable (midPoint h):=by unfold midPoint grid index;fun_prop

theorem dominated_band {h t:ℝ}(hh:0<h)(h1:h≤1)(ht:0≤t)(m:ℕ):
     ‖bandKernel m (midPoint h t)‖≤ 2*(1+t^2)⁻¹:=by
  let u:=midPoint h t
  have hu:0≤u:=by dsimp [u,midPoint,grid];positivity
  have hdiff:=midpoint_error hh ht
  change |u-t|≤h/2 at hdiff;rw [abs_le] at hdiff
  have htu:t≤u+1/2:=by linarith [hdiff.1]
  have hs:t^2≤(u+1/2)^2:=pow_le_pow_left₀ ht htu 2
  have hb:1+t^2≤2*(1+u^2):=by nlinarith [sq_nonneg (u-1/2)]
  have hn:‖pole u‖^2=1+u^2:=by rw [←Complex.normSq_eq_norm_sq];simp [pole,Complex.normSq_apply];ring
  have hn1:1≤‖pole u‖:=by nlinarith [sq_nonneg u,norm_nonneg (pole u)]
  have up:=pow_le_pow_right₀ hn1 (by omega : 2≤m+4)
  change ‖bandKernel m u‖≤_;unfold bandKernel;rw [norm_inv,norm_pow]
  rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity [lt_of_lt_of_le zero_lt_one hn1]) (by positivity)]
  nlinarith

theorem grid_integral {h:ℝ}(hh:0<h)(h1:h≤1)(m:ℕ):
    (∑'n:ℕ,(h:ℂ)*bandKernel m (grid h n+h/2))=
    ∫t in Ici (0:ℝ),bandKernel m (midPoint h t):=by
  let f:=fun t=>bandKernel m (midPoint h t)
  have hI:IntegrableOn f (Ici 0):=by
    apply (integrable_inv_one_add_sq.integrableOn.const_mul (2:ℝ)).mono' (((continuous_band m).measurable.comp (midpoint_meas h)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht;exact dominated_band hh h1 ht m
  rw [←all_bins hh] at hI ⊢
  have H:=integral_iUnion (fun n:ℕ=>show MeasurableSet (bin h n) from measurableSet_Ico) (distinct_bins hh) hI
  rw [H];apply tsum_congr;intro n
  rw [show (∫t in bin h n,f t)=∫_t in bin h n,bandKernel m (grid h n+h/2) by
    apply setIntegral_congr_fun measurableSet_Ico;intro t ht
    have ht':0≤t:=le_trans (show 0≤grid h n by unfold grid;positivity) ht.1
    simp [f,midPoint,(in_bin hh ht' n).mp ht]]
  rw [setIntegral_const,bin,Real.volume_real_Ico_of_le (by rw [grid_succ];linarith),grid_succ,add_sub_cancel_left];rfl

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.grid_integral
