import LQG.Phenomenology.QuantumDensityJostAmplitude
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Exact outgoing flux normalization on the closed disk
The binomial coefficient convolution equals one at every power, so
the squared generating function is (1−w)⁻¹. Abel summation extends
this to the boundary amplitude away from its two threshold points. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set Finset
open scoped Topology
noncomputable section

def conv (n:ℕ):ℝ:=∑ij∈antidiagonal n,wallis ij.1*wallis ij.2
def gen (w:ℂ):ℂ:=∑'k:ℕ,(wallis k:ℂ)*w^k

theorem c_factor (j:ℕ):((j:ℝ)+1)*wallis (j+1)=((j:ℝ)+1/2)*wallis j:=by
  rw [wallis_step];field_simp

theorem convolution_one (n:ℕ):conv n=1:=by
  induction n with
  | zero=>norm_num [conv,wallis,Nat.centralBinom]
  | succ n ih=>
    let t:=fun ij:ℕ×ℕ=>wallis ij.1*wallis ij.2
    have fold (m:ℕ):∑ij∈antidiagonal m,(((ij.1:ℝ)+(ij.2:ℝ))*t ij)=(m:ℝ)*conv m:=by
      unfold conv;rw [Finset.mul_sum];apply sum_congr rfl;intro ij hh
      rw [←Nat.cast_add,Finset.mem_antidiagonal.mp hh]
    have left:∑ij∈antidiagonal (n+1),(ij.1:ℝ)*t ij=∑ij∈antidiagonal n,((ij.1:ℝ)+1/2)*t ij:=by
      rw [Finset.Nat.sum_antidiagonal_succ];simp only [Nat.cast_zero,zero_mul,zero_add]
      apply sum_congr rfl;intro ij _;dsimp [t];push_cast;linear_combination (wallis ij.2)*(c_factor ij.1)
    have right:∑ij∈antidiagonal (n+1),(ij.2:ℝ)*t ij=∑ij∈antidiagonal n,((ij.2:ℝ)+1/2)*t ij:=by
      rw [Finset.Nat.sum_antidiagonal_succ'];simp only [Nat.cast_zero,zero_mul,zero_add]
      apply sum_congr rfl;intro ij _;dsimp [t];push_cast;linear_combination (wallis ij.1)*(c_factor ij.2)
    have h:((n+1:ℕ):ℝ)*conv (n+1)=(n:ℝ)*conv n+conv n:=by
      rw [←fold,←fold];simp_rw [add_mul];rw [Finset.sum_add_distrib,left,right,←Finset.sum_add_distrib]
      change (∑ij∈antidiagonal n,_)=_+∑ij∈antidiagonal n,t ij
      rw [←Finset.sum_add_distrib];apply sum_congr rfl;intro ij _;ring
    rw [ih] at h;push_cast at h;nlinarith [show (0:ℝ)<n+1 by positivity]

theorem gen_summable {w:ℂ}(hw:‖w‖<1):
    Summable (fun k:ℕ=>‖(wallis k:ℂ)*w^k‖):=by
  apply (summable_geometric_of_lt_one (norm_nonneg w) hw).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wallis_bounds _).1,norm_pow]
  simpa using mul_le_mul_of_nonneg_right (wallis_bounds k).2 (pow_nonneg (norm_nonneg _) k)

theorem gen_squares {w:ℂ}(hw:‖w‖<1):(1-w)*gen w^2=1:=by
  have h:gen w*gen w=∑'n:ℕ,w^n:=by
    unfold gen;rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (gen_summable hw) (gen_summable hw)]
    apply tsum_congr;intro n
    calc
      _=∑ij∈antidiagonal n,((wallis ij.1*wallis ij.2:ℝ):ℂ)*w^n:=by
        apply sum_congr rfl;intro ij hi;rw [←Finset.mem_antidiagonal.mp hi,pow_add];push_cast;ring
      _=(conv n:ℂ)*w^n:=by unfold conv;push_cast;rw [Finset.sum_mul]
      _=_:=by rw [convolution_one];simp
  rw [sq,h,tsum_geometric_of_norm_lt_one hw,mul_inv_cancel₀]
  intro h;rw [←sub_eq_zero.mp h,norm_one] at hw;exact (lt_irrefl _ hw)

theorem scalar_in_disk {w:ℂ}(hw:‖w‖<1):scalarNumerator w=(1-w)*gen w:=by
  let a:=fun k:ℕ=>(wallis k:ℂ)*w^k
  have ha:Summable a:=(gen_summable hw).of_norm
  have hb:=ha.hasSum.mul_left w
  have hc:=((summable_nat_add_iff 1).mpr ha).hasSum
  have hd:(∑'k:ℕ,(dropC k:ℂ)*w^(k+1))=w*gen w-(gen w-1):=by
    have ht:(∑'k,a (k+1))=gen w-1:=by
      have h:=ha.tsum_eq_zero_add;change gen w=_ at h;simpa [a,wallis,Nat.centralBinom] using (eq_sub_of_add_eq' h.symm)
    rw [←ht];apply HasSum.tsum_eq
    convert hb.sub hc using 1 <;> try rfl
    funext k;unfold a dropC;push_cast;rw [pow_succ];ring
  unfold scalarNumerator;rw [hd];ring

theorem scalar_continuous:ContinuousOn scalarNumerator {z:ℂ|‖z‖≤1}:=by
  unfold scalarNumerator;apply continuousOn_const.sub
  apply continuousOn_tsum _ dropC_sum
  · intro k z hz;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (dropC_nonneg _),norm_pow]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (dropC_nonneg k)
  · intro k;fun_prop

theorem radial {w:ℂ}(hw:‖w‖≤1):
    Tendsto (fun r:ℝ=>(r:ℂ)*w) (𝓝[<] 1) (𝓝[{z:ℂ|‖z‖≤1}] w) ∧
    ∀ᶠ (r:ℝ) in 𝓝[<](1:ℝ),‖(r:ℂ)*w‖<1:=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun r:ℝ=>(r:ℂ)*w) (𝓝[<] 1) (𝓝 w):=by simpa using (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const w)
  have hlt:∀ᶠ (r:ℝ) in 𝓝[<](1:ℝ),‖(r:ℂ)*w‖<1:=by
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r hr h1
    change 0<r at hr;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hw hr.le).trans_lt (by simpa using (show r<1 from h1))
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨h,hlt.mono (fun _ h=>h.le)⟩,hlt⟩

theorem amplitude_square {w:ℂ}(hw:‖w‖≤1)(h1:w≠1):(1-w)*amplitude w^2=1:=by
  obtain ⟨hr,hi⟩:=radial hw
  have hc:=((scalar_continuous w hw).tendsto.comp hr)
  have hd:=(tendsto_const_nhds (x:=(1:ℂ))).sub (hr.mono_right nhdsWithin_le_nhds)
  have h:=hd.mul ((hc.div hd (sub_ne_zero.mpr h1.symm)).pow 2)
  apply tendsto_nhds_unique_of_eventuallyEq h (tendsto_const_nhds (x:=(1:ℂ)))
  filter_upwards [hi] with r hh
  let z:ℂ:=(r:ℂ)*w
  have hn:1-z≠0:=by intro he;have hh':‖z‖<1:=hh;rw [←sub_eq_zero.mp he,norm_one] at hh';exact (lt_irrefl _ hh')
  change (1-z)*(scalarNumerator z/(1-z))^2=1
  rw [scalar_in_disk hh,mul_div_cancel_left₀ _ hn,gen_squares hh]

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.amplitude_square
