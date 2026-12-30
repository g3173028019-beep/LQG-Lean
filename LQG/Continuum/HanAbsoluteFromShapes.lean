import LQG.Continuum.HanThermodynamicCubeReadout
/-! No second subsequence is necessary once the *relative* profile is
known and nonzero. The absolute anchor is reconstructed from that
profile, with an explicit relative O(1/z) error for observations at
finite aspect ratio z. All pressures are true thermodynamic limits
of the original signed SL2 model, not fitted constants. -/
noncomputable section
open Real Filter Set
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open HanBulk CenterResidue Pocket
/-- The sole pressure-free lower bound can be sampled only frequently:
this still yields one true cofinal, absolute, positive box family. -/
theorem absolute_from_two_boxes {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k:ℕ→ℕ)(grow:Tendsto k atTop atTop)(d:ℝ)(dp:0<d)
 (noncollapse:∃ᶠm in atTop,d≤ratio (k m) m 1 t g h):
 ∃φ:ℕ→ℕ,StrictMono φ ∧ ∃c∈Icc (1:ℝ) (1/d),
 Tendsto (fun s=>renBox (k (φ s)) (k (φ s)) (k (φ s)) (k (φ s)) (φ s) t g h) atTop (𝓝 c) ∧
 ∀x:Fin 4→ℝ,(∀i,0≤x i)→∃v∈Icc (1:ℝ) (c^boxFactor x),∀u:ℕ→Fin 4→ℕ,
 (∀i,Tendsto (fun s=>gridUnit (k (φ s)) (u s i)) atTop (𝓝 (x i)))→
 Tendsto (fun s=>absoluteSample (k (φ s)) (φ s) t g h (u s)) atTop (𝓝 v):=by
 apply absolute_from_one_cube ht nt g hp k grow (1/d)
 apply (noncollapse.and_eventually ((doubled_test ht nt g hp).and (compensated_even_floor ht nt g hp))).mono
 rintro m ⟨lo,Q,C⟩
 have G:anchor (k m) m t g h≤ -log d:=(Q (k m)).1.trans (neg_le_neg (Real.log_le_log dp lo))
 have pos:0<renBox (k m) (k m) (k m) (k m) m t g h:=zero_lt_one.trans_le (C ..)
 have exp:=Real.exp_le_exp.mpr G
 simpa only [anchor,Real.exp_log pos,Real.exp_neg,Real.exp_log dp,one_div] using exp
/-- If the complete relative profile converges and its doubled cube
does not vanish, every finite dilation has a strictly positive limit.
Proof uses genuine signed-trace Jensen four times at each regulator. -/
theorem positive_ratios {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(cof:Tendsto cut atTop atTop)(r:ℕ→ℝ)
 (lim:∀q,0<q→Tendsto (fun n=>ratio (k n) (cut n) q t g h) atTop (𝓝 (r q)))(one:0<r 1):
 ∀q,0<q→0<r q:=by
 intro q qp
 have posone:= (lim 1 (by decide)).eventually_const_lt (show r 1/2<r 1 by linarith)
 apply lt_of_lt_of_le (show 0<Real.exp ((q:ℝ)^4*log (r 1/2)) from Real.exp_pos _)
 apply ge_of_tendsto (lim q qp)
 filter_upwards [cof.eventually (finite_shape_growth ht nt g hp),
   cof.eventually (reference_range ht nt g hp),posone] with s gr range lo
 let K:=k s;let m:=cut s
 have P:0<ratio K m q t g h:=(range K _ _ _ _ (by dsimp [side];omega)
   (by dsimp [side];omega) (by dsimp [side];omega) (by dsimp [side];omega)).1
 have grq:=gr K 1 (q-1)
 have e:q-1+1=q:=by omega
 rw [Nat.one_mul,e] at grq
 have castE:((q-1:ℕ):ℝ)+1=q:=by exact_mod_cast e
 rw [castE] at grq
 have ell:=Real.log_le_log (by linarith : (0:ℝ)<r 1/2) lo.le
 apply (Real.le_log_iff_exp_le P).mp
 dsimp [cost] at grq
 exact (mul_le_mul_of_nonneg_left ell (by positivity : 0≤(q:ℝ)^4)).trans (by linarith only [grq])
/-- Reconstructions with the same noncollapsed ratios in all integer
dilations have the same absolute reference. No boundedness of an
absolute partition is assumed; it follows already from dilation two. -/
theorem same_subsequence_anchor {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(cof:Tendsto cut atTop atTop)(r:ℕ→ℝ)
 (R:∀q,0<q→Tendsto (fun s=>ratio (k s) (cut s) q t g h) atTop (𝓝 (r q)))(one:0<r 1):
 ∃G:ℝ,0≤G ∧ Tendsto (fun s=>anchor (k s) (cut s) t g h) atTop (𝓝 G) ∧
 Tendsto (fun q:ℕ=> -log (r q)/((q:ℝ)+1)^4) atTop (𝓝 G):=by
 let F:=fun s=>anchor (k s) (cut s) t g h
 let M:=fun s q=>cost (k s) (cut s) q t g h
 let f:=fun s (q:ℕ)=>M s q/((q:ℝ)+1)^4
 let y:=fun q:ℕ=> -log (r q)/((q:ℝ)+1)^4
 have rpos:=positive_ratios ht nt g hp k cut cof r R one
 have ell(q:ℕ)(qp:0<q):Tendsto (fun s=>M s q) atTop (𝓝 (-log (r q))):=
   ((Real.continuousAt_log (rpos q qp).ne').tendsto.comp (R q qp)).neg
 have ys(q:ℕ)(qp:0<q):Tendsto (fun s=>f s q) atTop (𝓝 (y q)):=(ell q qp).div_const _
 let K:=|-log (r 1)|+1
 have Kpos:0<K:=by dsimp [K];positivity
 have tiny:Tendsto (fun q:ℕ=>4*K/((q:ℝ)+1)) atTop (𝓝 0):=by
   simpa only [div_eq_mul_inv,one_div,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (4*K)
 have cap:∀ᶠs in atTop,F s≤K:=by
   have L: -log (r 1)<K:=by dsimp [K];linarith only [le_abs_self (-log (r 1))]
   filter_upwards [cof.eventually (doubled_test ht nt g hp),(ell 1 (by decide)).eventually_lt_const L] with s B C
   exact (B (k s)).1.trans C.le
 have control(q:ℕ)(qp:0<q):∀ᶠs in atTop,dist (F s) (f s q)≤4*K/((q:ℝ)+1):=by
   filter_upwards [cof.eventually (finite_relative_error ht nt g hp),cap] with s B C
   have e:=B (k s) q qp
   rw [Real.dist_eq,abs_of_nonneg e.1];exact e.2.trans (div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left C (by norm_num)) (by positivity))
 have cauchy:CauchySeq F:=by
   apply Metric.cauchySeq_iff.mpr;intro ε ep
   obtain ⟨q,hq,small⟩:=((eventually_gt_atTop (0:ℕ)).and
     (tiny.eventually_lt_const (show (0:ℝ)<ε/4 by linarith))).exists
   obtain ⟨N,D⟩:=eventually_atTop.mp (control q hq)
   obtain ⟨P,S⟩:=Metric.cauchySeq_iff.mp (ys q hq).cauchySeq (ε/4) (by linarith)
   refine ⟨max N P,?_⟩;intro a ha b hb
   have A:=D a ((le_max_left ..).trans ha);have B:=D b ((le_max_left ..).trans hb)
   have Y:=S a ((le_max_right ..).trans ha) b ((le_max_right ..).trans hb)
   linarith only [small,A,B,Y,dist_triangle (F a) (f a q) (F b),
      dist_triangle (f a q) (f b q) (F b),dist_comm (f b q) (F b)]
 obtain ⟨G,H⟩:=cauchySeq_tendsto_of_complete cauchy
 have Gpos:0≤G:=by
   apply ge_of_tendsto H
   filter_upwards [cof.eventually (compensated_even_floor ht nt g hp)] with s flo
   exact Real.log_nonneg (flo ..)
 refine ⟨G,Gpos,H,?_⟩
 apply Metric.tendsto_atTop.mpr;intro ε ep
 obtain ⟨N,B⟩:=eventually_atTop.mp (tiny.eventually_lt_const ep)
 refine ⟨max N 1,?_⟩;intro q high
 have qp:0<q:=lt_of_lt_of_le (by decide : 0<1) ((le_max_right ..).trans high)
 have l:=le_of_tendsto_of_tendsto (H.dist (ys q qp)) tendsto_const_nhds (control q qp)
 rw [dist_comm];exact l.trans_lt (B q ((le_max_left ..).trans high))
#print axioms absolute_from_two_boxes
#print axioms same_subsequence_anchor
end LQG.Continuum.HanCubeReadout
