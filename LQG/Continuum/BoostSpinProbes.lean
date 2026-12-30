import LQG.Continuum.BoostCondensateLimit
/-! Critical field response is independent to leading order of *any*
bounded occupation probe, including m-dependent signed parities; this is
a quantitative factorization, not a claim of probabilistic independence
for the interacting plaquette ensemble. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace LQG.Continuum.BoostJet
open HanFace Transfer
def complexMean {A:ℕ}(l:ℝ)(f:Occupation A→ℂ):ℂ:=
  (∑N∈states A,(weight l N:ℂ)*f N)/(((HanFace.face l A).eval (1:ℝ):ℝ):ℂ)
theorem complexMean_bound {A:ℕ}(hA:3 ≤ A){l:ℝ}(hl:0<l)(f:Occupation A→ℂ):
    ‖complexMean l f‖  ≤  mean l A (fun n=>‖f n‖):=by
  have hp:=positive_partition hl hA;unfold complexMean;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (norm_sum_le _ _).trans_eq;apply sum_congr rfl;intro n _;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive_weight hl n),mul_comm]
theorem probe_bound {A:ℕ}(hA:3 ≤ A){l:ℝ}(hl:0<l)(C f:Occupation A→ℂ)(w:ℂ)
    (h:∀n∈states A,‖C n‖ ≤ 1):
    ‖complexMean l (fun n=>C n*f n)-complexMean l C*w‖  ≤  mean l A (fun n=>‖f n-w‖):=by
  have e:complexMean l (fun n=>C n*f n)-complexMean l C*w=complexMean l (fun n=>C n*(f n-w)):=by
    unfold complexMean
    simp only [mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul]
    ring
  rw [e];apply (complexMean_bound hA hl _).trans;apply mean_mono_on hA hl;intro n hn
  rw [norm_mul];simpa using mul_le_mul_of_nonneg_right (h n hn) (norm_nonneg (f n-w))
theorem spin_probe_factorizes {l:ℝ}(hl:0<l)(hs:(9:ℝ)^3<(4:ℝ)^8*l^5)(g:ℝ)(xs:List Insertion)
    (C:(m:ℕ)→Occupation (3*m+1)→ℂ)(hC:∀m n,‖C m n‖ ≤ 1)
    {r:ℕ→ℝ}(hr:Tendsto r atTop (𝓝 0)):
    Tendsto (fun m=>complexMean l (fun n=>C m n*packet n g xs (r m))-
       complexMean l (C m)*(strandShape 0 g xs (r m))^m) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr;intro ε he
  let δ:=ε/(2*errBound l)
  have hp:=errBound_pos l
  have hd:0<δ:=by dsimp [δ];positivity
  filter_upwards [eventually_ge_atTop 1,hr.eventually (uniformly_casimir_small g xs hd),
    hr.eventually (strand_diff_small 0 g xs hd)] with m hm S H
  have A:3  ≤  3*m+1:=by omega
  rw [dist_zero_right]
  calc _  ≤  mean l (3*m+1) (fun n=>‖packet n g xs (r m)-(strandShape 0 g xs (r m))^m‖):=
           probe_bound A hl _ _ _ (fun n _=>hC m n)
       _  ≤  mean l (3*m+1) (fun n=>δ*errors n):=mean_mono_on A hl (fun n hn=>packet_close hn _ _ _ hd.le (fun i _=>S i) H)
       _ = δ*mean l (3*m+1) errors:=mean_scale ..
       _  ≤  δ*errBound l:=mul_le_mul_of_nonneg_left (bounded_mean_error hl hs hm) hd.le
       _ < ε:=by dsimp [δ];field_simp [hp.ne'];linarith
#print axioms spin_probe_factorizes
end LQG.Continuum.BoostJet
