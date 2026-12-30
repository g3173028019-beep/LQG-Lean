import LQG.Canonical.ChangingSpinPowerFront
import LQG.Canonical.ChangingSpinHighMoment
import LQG.Canonical.ChangingSpinTightSections
/-! Bind the unique-geodesic and exact factorial calculations to the
original Hilbert space, actual square-root hopping amplitudes and graph
of the self-adjoint changing-spin operator. -/
namespace LQG.Canonical.ChangingSpinTree.HighRay
noncomputable section
open Finset
open scoped InnerProductSpace

abbrev amp (p:Word) (b:Bool) : ℂ := (hop p b : ℂ)
abbrev potential (g:ℝ) (p:Word) : ℂ := (diag g p : ℂ)
abbrev coeff (g:ℝ) := HistoryPower.wave (potential g) amp
abbrev geo := HistoryPower.geodesic amp
def ray : ℕ → Word
  | 0 => []
  | n+1 => true :: ray n
@[simp] theorem ray_len (n:ℕ) : (ray n).length=n := by induction n <;> simp_all [ray]
theorem ray_twice (n:ℕ) : twice (ray (n+1))=n+3 := by
  induction n with
  | zero => decide
  | succ n ih => change max 2 (twice (ray (n+1)))+1=_;rw [ih];omega

theorem ray_edge (n:ℕ) : (HighMoment.edgeD n:ℝ)*(hop (ray n) true)^2 = HighMoment.edgeN n := by
  cases n with
  | zero =>
    have E := (spine_rates 0 0).2.1
    change hop [] true=up at E
    change (24:ℝ)*(hop [] true)^2=1
    rw [E,up]
    have z : 0<Real.sqrt 3 := by positivity
    simp only [div_pow,even_two.neg_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  | succ n =>
    let j:ℝ:=((n:ℝ)+3)/2
    have sp : spin (ray (n+1))=j := by simp [spin,ray_twice,j]
    have hj : 1≤j := by dsimp [j];have : 0≤(n:ℝ):=by positivity;linarith
    have et : eta (ray (n+1))=j := by simp [eta,sp,hj]
    have om : omega (ray (n+1))= -2 := by simp [omega,sp,not_lt.mpr hj]
    have j0 : 0≤j := le_trans (by norm_num) hj
    have j1 : 0≤j*(j+1) := by positivity
    have jd : 0≤2*j+1 := by positivity
    simp only [hop,zeta,if_true,Bool.true_eq,et,om,mul_pow,div_pow,Real.sq_sqrt j0,
      Real.sq_sqrt j1,Real.sq_sqrt jd,HighMoment.edgeD,HighMoment.edgeN,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have z : 2*j+1≠0 := by linarith
    field_simp [z]
    dsimp [j];ring

theorem geo_square (n:ℕ) : (HighMoment.den n:ℝ)*‖geo (ray n)‖^2=HighMoment.num n := by
  induction n with
  | zero => simp [geo,HistoryPower.geodesic,ray,HighMoment.den,HighMoment.num]
  | succ n ih =>
    change ((HighMoment.den n * HighMoment.edgeD n : ℕ):ℝ)*
      ‖amp (ray n) true*geo (ray n)‖^2 = ((HighMoment.num n*HighMoment.edgeN n:ℕ):ℝ)
    simp only [Nat.cast_mul,norm_mul,mul_pow,amp,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    calc
      _ = ((HighMoment.den n:ℝ)*‖geo (ray n)‖^2)*
          ((HighMoment.edgeD n:ℝ)*(hop (ray n) true)^2) := by ring
      _ = _ := by rw [ih,ray_edge]

def packet (g:ℝ) (n:ℕ) : H := ∑p∈depthCut n,coeff g n p •ket p
theorem eval_packet (g:ℝ) (n:ℕ) (p:Word) : packet g n p=coeff g n p := by
  classical
  rw [←ket_eval p,packet,inner_sum]
  simp only [inner_smul_right,ket_inner,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have out := HistoryPower.outside (potential g) amp (mul_zero : ∀z:ℂ,z*0=0)
        (zero_add : ∀z:ℂ,0+z=z) n p
    exact (out (by have := not_congr (cut_depth p n) |>.mp h;omega)).symm

theorem packet_zero (g:ℝ) : packet g 0=ket [] := by
  apply lp.ext;funext p;rw [eval_packet,ket_coeff];cases p <;> rfl

theorem power_graph (g:ℝ) (n:ℕ) : (packet g n,packet g (n+1))∈G g := by
  apply (maximal_graph g _ _).mpr; intro p
  have pr: parentValue (packet g n) p=HistoryPower.incoming amp (coeff g n) p := by
    cases p <;> simp [parentValue,HistoryPower.incoming,eval_packet,amp]
  rw [eval_packet,tree_row,pr,eval_packet,eval_packet,eval_packet];rfl

theorem packet_front (g:ℝ) (n:ℕ) : packet g n (ray n)=geo (ray n) := by
  rw [eval_packet]
  simpa only [ray_len] using HistoryPower.first_arrival (potential g) amp mul_zero zero_add (ray n)

/-- Finite support and self-adjoint domain membership are constructed for
all powers; no functional-calculus or spectral-measure moment assumption
enters the lower bound. -/
theorem true_power_unbounded (g:ℝ) (R:ℕ) : ∃ n, 0<n ∧ (R:ℝ)^(2*n) < ‖packet g n‖^2 := by
  obtain ⟨n,hn,h⟩:=HighMoment.outruns R
  have q : (HighMoment.den n:ℝ)*(R:ℝ)^(2*n) < (HighMoment.num n:ℝ) := by exact_mod_cast h
  rw [←geo_square n, ←packet_front g n] at q
  have hr : (0:ℝ)<HighMoment.den n:=by exact_mod_cast HighMoment.den_pos n
  have e:=lp.norm_apply_le_norm (p:=2) (by norm_num) (packet g n) (ray n)
  exact ⟨n,hn,lt_of_lt_of_le ((mul_lt_mul_iff_right₀ hr).mp q)
    (pow_le_pow_left₀ (norm_nonneg _) e 2)⟩
#print axioms ray_edge
#print axioms power_graph
#print axioms true_power_unbounded
end
end LQG.Canonical.ChangingSpinTree.HighRay
