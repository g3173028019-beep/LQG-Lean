import LQG.Continuum.HanAtomicClockClass
import LQG.Continuum.ClockDustPackets
import Mathlib.Topology.Order.LiminfLimsup
/-! If the fixed-spatial-box Eq.29 traces actually converge at one
physical time and all its integer multiples, there is a countable
low-energy spectrum of integer multiplicities. A nonempty spectrum
has an isolated ground level; a continuous threshold with a power
prefactor cannot replace it. This proves a condition, NOT existence,
and concerns finite physical space, not its thermodynamic limit. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.AtomicClock
open HanBulk SpectralTail
theorem actual_fixed_box {t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)
 (a b c n m:ℕ→ℕ)(hm:∀k,1≤m k)(press:ℕ→ℝ)(z:ℕ→ℝ)
 (lim:∀r,Tendsto (fun k=>boxClock (a k) (b k) (c k) (n k) (m k) t g h (press k) r) atTop (𝓝 (z r))):
 Nonempty (Profile z):=by
 choose L P H using fun k=>actual_modes (a k) (b k) (c k) (n k) (m k) (hm k) tp g h (press k)
 have Z(r):Tendsto (fun k=>totalPower (r+1) (L k)) atTop (𝓝 (z r)):=by simpa only [H] using lim r
 obtain ⟨B,bound⟩:=(Z 0).bddAbove_range
 exact classification L P B (fun k=>bound ⟨k,rfl⟩) z Z

/-- The largest normalized transfer weight has a positive-integer
degeneracy K. The entire residual after K copies has a strictly smaller
exponential rate e. Zero is allowed as e, e.g. an exactly finite trace. -/
theorem isolated_ground {z:ℕ→ℝ}(P:Profile z)(hp:0<P.level 0):
 ∃K:ℕ,0<K ∧ ∃e:ℝ,0≤e ∧ e<P.level 0 ∧ ∀r:ℕ,
  0≤z (r+1)-K*(P.level 0)^(r+2) ∧
  z (r+1)-K*(P.level 0)^(r+2)≤z 0*e^(r+1):=by
 classical
 have ex:∃i,P.level i<P.level 0:=by
   obtain ⟨i,hi⟩:=eventually_atTop.mp (P.finite_mass.tendsto_atTop_zero.eventually_lt_const hp)
   exact ⟨i,hi i le_rfl⟩
 let K:=Nat.find ex;let e:=P.level K
 have small:e<P.level 0:=Nat.find_spec ex
 have kp:0<K:=by by_contra! h;have Z:K=0:=by omega;simp [e,Z] at small
 have top(i:ℕ)(hi:i<K):P.level i=P.level 0:=le_antisymm (P.decreases (Nat.zero_le _))
   (not_lt.mp (Nat.find_min ex hi))
 refine ⟨K,kp,e,P.positive K,small,?_⟩;intro r
 let f:=fun i=>(P.level i)^(r+2)
 have sm:Summable f:=(P.later r).summable
 have total:∑'i,f i=z (r+1):=(P.later r).tsum_eq
 have pre:∑i∈range K,f i=K*(P.level 0)^(r+2):=by
   rw [sum_congr rfl (g:=fun _=>P.level 0^(r+2)) (fun i hi=>by simp [f,top i (mem_range.mp hi)])];simp
 have split:=sm.sum_add_tsum_nat_add K
 rw [pre,total] at split
 have S:Summable (fun i=>f (i+K)):=sm.comp_injective (fun x y s=>Nat.add_right_cancel s)
 have E:P.level K=e:=rfl
 have bd(i):f (i+K)≤P.level i*e^(r+1):=by
   have w:P.level (i+K)≤e:=P.decreases (by omega:K≤i+K)
   have k:P.level (i+K)≤P.level i:=P.decreases (by omega:i≤i+K)
   dsimp [f];rw [pow_succ]
   exact (mul_le_mul (pow_le_pow_left₀ (P.positive _) w _) k (P.positive _) (pow_nonneg (P.positive K) _)).trans_eq (mul_comm ..)
 have norm:=S.tsum_le_tsum bd (P.finite_mass.mul_right (e^(r+1)))
 rw [tsum_mul_right] at norm
 have u:=mul_le_mul_of_nonneg_right P.anchor (pow_nonneg (P.positive K) (r+1))
 have nn:0≤∑'i,f (i+K):=tsum_nonneg (fun i=>pow_nonneg (P.positive _) _)
 constructor <;> linarith
/-- Sharp mathematical alternative at the anchor. No claim that this
particular UV sequence is realized by Han's transfer. -/
theorem explicit_uv_dust (d:ℝ)(r:ℕ):
 Tendsto (fun k:ℕ=>totalPower (r+2) (List.replicate (k+1) (d/((k:ℝ)+1)))) atTop (𝓝 0):=by
 have fp(k:ℕ):((k+1:ℕ):ℝ)*(d/((k:ℝ)+1))=d:=by push_cast;field_simp
 have eq(k:ℕ):totalPower (r+2) (List.replicate (k+1) (d/((k:ℝ)+1)))=
  d*(d/((k:ℝ)+1))^(r+1):=by
   simpa [totalPower] using ClockDust.finite_dust ([]:List ℝ) d (d/((k:ℝ)+1)) (k+1) (fp k) (r+1)
 simp_rw [eq]
 have inv:Tendsto (fun k:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 have small:Tendsto (fun k:ℕ=>d/((k:ℝ)+1)) atTop (𝓝 0):=by
   simpa [one_div,div_eq_mul_inv] using inv.const_mul d
 simpa only [zero_pow (by omega:r+1≠0),mul_zero] using (small.pow (r+1)).const_mul d
#print axioms actual_fixed_box
#print axioms isolated_ground
end LQG.Continuum.AtomicClock
