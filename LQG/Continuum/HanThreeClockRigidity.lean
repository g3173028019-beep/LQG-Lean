import LQG.Continuum.ClockTraceRankRigidity
import LQG.Continuum.HanBoxClockPositivity
import Mathlib.Algebra.BigOperators.Fin
/-! At a given physical spatial box, sample the pressure-compensated
microscopic signed integral at times T,2T,3T with T even. The same
real transfer matrix and bulk subtraction feed all three. Equal
finite continuum limits at these three times must be nonnegative
INTEGERS: a noninteger plateau is forbidden even though the Hilbert
rank, cutoff, spatial periods and anchoring clock can all diverge.
This diagnostic does not assume that any such plateau actually occurs. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect ClockMoments
def boxClock (a b c n m:ℕ)(t g:ℝ)(h:ℝ≥0)(p:ℝ)(r:ℕ):ℝ:=
 subtracted a b c ((n+1)*(r+1)-1) m t g h p
private theorem list_trace (L:List ℝ)(r:ℕ):
 SpectralTail.totalPower r L=(L.map (fun x=>x^r)).sum:=by
 induction L with
 | nil=>rfl
 | cons x L ih=>simp [SpectralTail.totalPower,ih]
theorem actual_modes (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(p:ℝ):
 ∃L:List ℝ,(∀x∈L,0 ≤ x) ∧ ∀r:ℕ,boxClock a b c n m t g h p r=SpectralTail.totalPower (r+1) L:=by
 obtain ⟨d,w,pos,E⟩:=true_clock_moments a b c hm tp g h p
 let L:=List.ofFn (fun i:Fin d=>(w i)^(n+1))
 refine ⟨L,(List.forall_mem_ofFn_iff).2 (fun i=>pow_nonneg (pos i) _),?_⟩
 intro r
 have nz:1 ≤ (n+1)*(r+1):=Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
 rw [boxClock,E,Nat.sub_add_cancel nz,list_trace]
 simp [L,List.map_ofFn,List.sum_ofFn,powerSum,Function.comp_def,pow_mul]

/-- Correct threshold moments and multiplicity at *one* cutoff. -/
theorem three_measurements (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(p:ℝ):
 let Z:=boxClock a b c n m t g h p
 ∃K:ℕ,(Z 0-K)^2 ≤ 4*Z 0*(Z 2-2*Z 1+Z 0):=by
 obtain ⟨L,pos,H⟩:=actual_modes a b c n m hm tp g h p
 exact ⟨TraceRigidity.rank L,by simpa only [H] using TraceRigidity.three_trace_rank L pos⟩

/-- A bound B at the anchor gives a common at-most-B/delta-dimensional
spectrum for every integer later clock, with quantitative trace loss.
The retained list is literally the threshold-filter of true states,
not an independent approximation for each time. -/
theorem retained_tail (a b c n m:ℕ)(hm:1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(p:ℝ)
 {B δ:ℝ}(d0:0 ≤ δ)(bd:boxClock a b c n m t g h p 0 ≤ B):
 ∃kept:List ℝ,(kept.length:ℝ)*δ ≤ B ∧ ∀r:ℕ,
 0 ≤ boxClock a b c n m t g h p r-SpectralTail.totalPower (r+1) kept ∧
 boxClock a b c n m t g h p r-SpectralTail.totalPower (r+1) kept ≤ B*δ^r:=by
 obtain ⟨L,pos,E⟩:=actual_modes a b c n m hm tp g h p
 have hL:SpectralTail.totalPower 1 L ≤ B:=(E 0) ▸ bd
 let kept:=SpectralTail.resolved δ L
 have H(r:ℕ):=(SpectralTail.finite_rank_budget L d0 pos hL r (ε:=B*δ^r) le_rfl)
 exact ⟨kept,(H 0).1,fun r=>by rw [E];exact (H r).2⟩

/-- Finite normalized Eq.29 plateau, if observed, cannot be a freely
adjustable positive noninteger. We never insert a finite prefactor
that is not an exponential bulk factor shared by all three clocks. -/
theorem integer_physical_plateau (a b c n:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(p:ℕ→ℝ)
 (z:ℝ)(lim:∀r:Fin 3,Tendsto (fun m=>boxClock (a m) (b m) (c m) (n m) m t g h (p m) r.val)
 atTop (𝓝 z)):∃K:ℕ,z=K:=by
 let Z:=fun m r=>boxClock (a m) (b m) (c m) (n m) m t g h (p m) r
 have H1:Tendsto (fun m=>Z m 0) atTop (𝓝 z):=lim 0
 have H2:Tendsto (fun m=>Z m 1) atTop (𝓝 z):=lim 1
 have H3:Tendsto (fun m=>Z m 2) atTop (𝓝 z):=lim 2
 have zp:0 ≤ z:=by
   apply ge_of_tendsto H1
   filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
   obtain ⟨L,P,T⟩:=actual_modes (a m) (b m) (c m) (n m) m hm tp g h (p m)
   change 0 ≤ boxClock _ _ _ _ _ _ _ _ _ _
   rw [T,list_trace];exact List.sum_nonneg fun x hx=>by
     obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact pow_nonneg (P y hy) _
 let k:=⌊z⌋₊
 by_contra fail
 have kl:(k:ℝ)<z:=lt_of_le_of_ne (Nat.floor_le zp) (fun hz=>fail ⟨k,hz.symm⟩)
 have ku:z<(k:ℝ)+1:=Nat.lt_floor_add_one z
 let δ:=min (z-(k:ℝ)) ((k:ℝ)+1-z)/2
 have dp:0<δ:=half_pos (lt_min (sub_pos.mpr kl) (sub_pos.mpr ku))
 have L:(k:ℝ)+δ<z:=by have v:=min_le_left (z-(k:ℝ)) ((k:ℝ)+1-z);dsimp [δ];linarith
 have U:z<(k:ℝ)+1-δ:=by have v:=min_le_right (z-(k:ℝ)) ((k:ℝ)+1-z);dsimp [δ];linarith
 have right:Tendsto (fun m=>4*Z m 0*(Z m 2-2*Z m 1+Z m 0)) atTop (𝓝 0):=by
   convert (H1.const_mul 4).mul ((H3.sub (H2.const_mul 2)).add H1) using 1 <;> ring
 have incompatible:δ^2 ≤ (0:ℝ):=by
   apply ge_of_tendsto right
   filter_upwards [eventually_ge_atTop (1:ℕ),H1.eventually_gt_const L,H1.eventually_lt_const U] with m hm low high
   obtain ⟨xs,P,T⟩:=actual_modes (a m) (b m) (c m) (n m) m hm tp g h (p m)
   have E(r:ℕ):Z m r=SpectralTail.totalPower (r+1) xs:=T r
   rw [E 0] at low high
   simp only [E]
   exact TraceRigidity.between_integers xs P k δ dp.le low.le high.le
 exact (not_le_of_gt (sq_pos_of_pos dp)) incompatible
#print axioms three_measurements
#print axioms integer_physical_plateau
end LQG.Continuum.HanBulk
