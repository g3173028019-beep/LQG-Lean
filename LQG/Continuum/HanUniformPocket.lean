import LQG.Continuum.SignedCondensatePocket
import LQG.Continuum.HanPointwiseReality
import LQG.Continuum.SecondCapCenter
/-! Uniform finite-row stability for the actual noncompact plaquette.
The rows are exact signed real traces, not hypothetical positive amplitudes.
A single fixed finite set controls all cutoffs in the condensation band. -/
noncomputable section
open Finset Matrix Complex MeasureTheory
namespace LQG.Continuum.Pocket
open Angular CenterResidue HanFace Transfer BoostRadial HanPolar
def realPacket {m:ℕ}(z:ℕ→ℝ)(N:Occupation (3*m+1)):=∏i:Fin (3*m+1),(z i.val)^(N i).val
theorem real_factor {m:ℕ}{N:Occupation (3*m+1)}(h:N∈states (3*m+1))(z:ℕ→ℝ)(p:0<z 0):
 realPacket z N=(z 0)^m*ratio z N:=by
  simp only [realPacket,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,smallProduct,ratio,spec]
  have e:(N 0).val+loss N=m:=Nat.add_sub_of_le (half_cap h)
  rw [show (z 0)^m=(z 0)^(N 0).val*(z 0)^loss N by rw [←pow_add,e]];field_simp [p.ne']
theorem averaged_lower {t:ℝ}(ht:t∈band){m L:ℕ}(hm:1 ≤ m)(K:2*tiltRatio^L*momentBound ≤ 1/4)
 {z:ℕ→ℝ}(hz:∀k,|z k| ≤ 1)(hx:100/101 ≤ z 0){b:ℝ}(hb:0 ≤ b)(h1:b ≤ 1)
 (hrows:∀i:ℕ,i ≤ 3*L+1→b ≤ z i)(hp:1/2 ≤ b^(3*L+1)):
 (z 0)^m/4  ≤  mean (t^3/4) (3*m+1) (realPacket z):=by
  let l:=t^3/4
  have hl:0<l:=(band_switch ht).1
  have ha:3 ≤ 3*m+1:=by omega
  have monot:=mean_mono_on ha hl (fun N hn=>loss_estimate hn hz hx hb h1 hrows hp)
  rw [mean_sub,mean_const ha hl,mean_scale] at monot
  have e:=mul_le_mul_of_nonneg_left (loss_moment hm ht) (show 0 ≤ 2*tiltRatio^L by unfold tiltRatio;positivity)
  have lower:1/4 ≤ mean l (3*m+1) (ratio z):=by linarith
  have xp:0<z 0:=by linarith
  have K':mean l (3*m+1) (realPacket z)=mean l (3*m+1) (fun N=>(z 0)^m*ratio z N):=by
    unfold mean moment;congr 1;apply sum_congr rfl;intro N hn;rw [real_factor hn z xp]
  rw [K',mean_scale];nlinarith only [mul_nonneg (pow_nonneg xp.le m) (sub_nonneg.mpr lower)]
theorem physical_rows:∃(L:ℕ)(b:ℝ),0 ≤ b ∧ b<1 ∧ 1/2 ≤ b^(3*L+1) ∧ 2*tiltRatio^L*momentBound ≤ 1/4:=by
  obtain ⟨L,K⟩:=pocket_cut
  let d:ℝ:= (3*L+1:ℕ)
  have hd:1 ≤ d:=by dsimp [d];exact_mod_cast (by omega : 1 ≤ 3*L+1)
  have hdp:0<d:=by linarith
  have a:0<1/(2*d):=by positivity
  have a1:1/(2*d) ≤ 1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
  refine ⟨L,1-1/(2*d),by linarith,by linarith,?_,K⟩
  have H:=one_add_mul_le_pow (a:= -(1/(2*d))) (by linarith) (3*L+1)
  have X:1+d*(-(1/(2*d)))=(1/2:ℝ):=by field_simp [hdp.ne'];ring
  change 1+d*(-(1/(2*d))) ≤ (1 + -(1/(2*d)))^(3*L+1) at H
  rw [X] at H;simpa only [sub_eq_add_neg] using H
open CubeStar LQG.SpinFoam
variable {V:Type*}[Fintype V][AddCommGroup V]
def rows (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V)(i:ℕ):ℝ:=
 (readSpin δ v d (i+1) g (pinned X) 1).re
theorem rows_real (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V)(i:ℕ):
 ((rows δ g v d X i:ℝ):ℂ)=readSpin δ v d (i+1) g (pinned X) 1:=
 Complex.conj_eq_iff_re.mp (actual_read_real ..)
theorem rows_bound (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V)(i:ℕ):|rows δ g v d X i| ≤ 1:=by
  have H:=mode_bound (-g) i (rawList δ v d X)
  unfold mode at H;rw [HanPolar.half_word] at H
  change |(readSpin δ v d (i+1) g (pinned X) 1).re| ≤ 1
  exact (Complex.abs_re_le_norm _).trans H
theorem rows_cont (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ):Continuous (fun X=>rows δ g v d X i):=by
  apply Complex.continuous_re.comp;apply Continuous.div_const;apply Continuous.matrix_trace
  exact (factor_cont δ g _ v d 0).matrix_mul ((factor_cont δ g _ v d 1).matrix_mul
    ((factor_cont δ g _ v d 2).matrix_mul (factor_cont δ g _ v d 3)))
theorem rows_unit (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ):rows δ g v d 1 i=1:=by
  have P:pinned (1:CubeStar.Field V)=1:=by funext u h;induction h using Fin.cases <;> rfl
  rw [rows,P,trivial_read];rfl
theorem rows_average (δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(X:CubeStar.Field V)(m:ℕ)(l:ℝ):
 microFace δ (3*m+1) l g v d (pinned X) 1=(mean l (3*m+1) (realPacket (rows δ g v d X)):ℝ):=by
  change observe (3*m+1) l (fun i=>readSpin δ v d (i.val+1) g (pinned X) 1)=_
  simp_rw [←rows_real δ g v d X]
  simp only [observe,mean,moment,realPacket,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,mul_comm]
#print axioms averaged_lower
#print axioms rows_average
end LQG.Continuum.Pocket

