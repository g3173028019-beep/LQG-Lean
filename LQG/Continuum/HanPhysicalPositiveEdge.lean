import LQG.Continuum.HanPhysicalAlternatingEdge
import LQG.Continuum.HanLongTimeEdge
/-! The odd and even clock limits are the same positive integer for
the actual signed partition on the matched large-cutoff branch.
No assumption that the spatial potential is nonnegative, no rank
cutoff in the estimate, and no exchange with a physical-volume limit. -/
noncomputable section
open Finset Filter Matrix MeasureTheory
open scoped Topology
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar Pocket CenterResidue
private theorem one_edge_profile {J:Type*}[Fintype J][DecidableEq J](x:J→ℝ){R:ℝ}(hr:0<R)
 (bound:∀j,|x j|≤R)(noMinus:∀j,x j≠-R):
 Tendsto (fun n:ℕ=>(∑j,x j^(n+1))/R^(n+1)) atTop
  (𝓝 ((univ.filter (fun j=>x j=R)).card:ℝ)):=by
  have lim(j:J):Tendsto (fun n:ℕ=>(x j/R)^(n+1)) atTop (𝓝 (if x j=R then (1:ℝ) else 0)):=by
    by_cases h:x j=R
    · simp [h,hr.ne']
    · have b:=abs_le.mp (bound j)
      have lo:-R<x j:=lt_of_le_of_ne b.1 (Ne.symm (noMinus j))
      have u:x j<R:=lt_of_le_of_ne b.2 h
      have norm:|x j/R|<1:=by rw [abs_div,abs_of_pos hr,div_lt_one hr];exact abs_lt.mpr ⟨lo,u⟩
      simpa only [h,if_false,pow_succ,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one norm).mul_const (x j/R)
  have l:=tendsto_finsetSum univ (fun j _=>lim j)
  simp only [div_pow,←Finset.sum_div,←Finset.sum_filter] at l
  simpa using l
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem positive_thermal_edge {t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,aligned t m→∃R:ℝ,0<R ∧ ∃deg:ℕ,0<deg ∧
 Tendsto (fun n:ℕ=>(partitionAt D (3*m+1) (t^3/4) g (n+1) (by omega)).re/R^(n+1)) atTop (𝓝 (deg:ℝ)):=by
  classical
  obtain ⟨C,q,_,q0,q1,E⟩:=alternating_edge_decouples ht nt D g
  have cv:Tendsto (fun m:ℕ=>C*q^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).const_mul C
  obtain ⟨L,lp,floor⟩:=pair_signed_floor D ht nt g (s:=1/2) (by norm_num) (by norm_num)
  filter_upwards [E,floor,cv.eventually_lt_const (by norm_num:(0:ℝ)<1)] with m edge fl sm;intro hm al
  let A:=3*m+1;let l:=t^3/4
  have p:0<l:=(band_switch ht).1
  have ha:3≤A:=by dsimp [A];omega
  obtain ⟨F⟩:=make_features (seam_PD D ha p g false)
  let h:=transfer_hermitian D ha p g F
  let x:=h.eigenvalues
  have notZero:¬∀i,x i=0:=by
    intro zz
    have pos:0<(L*(1/2:ℝ)^m):=by positivity
    have f:L*(1/2:ℝ)^m≤∑i,x i^2:=fl hm al F
    simp only [zz,zero_pow (by decide:2≠0),Finset.sum_const_zero] at f
    exact (not_lt_of_ge f) pos
  push_neg at notZero;obtain ⟨i,hi⟩:=notZero
  obtain ⟨j,_,mx⟩:=exists_max_image (univ:Finset (Fin F.size)) (fun j=>|x j|) ⟨i,mem_univ _⟩
  let R:=|x j|
  have bd(k:Fin F.size):|x k|≤R:=mx k (mem_univ k)
  have hr:0<R:=(abs_pos.mpr hi).trans_le (bd i)
  have small:C*q^m*R<R:=by simpa using mul_lt_mul_of_pos_right sm hr
  have below(k:Fin F.size):max 0 (-x k)<R:=(edge hm al F R hr.le bd k).trans_lt small
  have noMinus(k:Fin F.size):x k≠-R:=by intro e;have v:=below k;rw [e,neg_neg,max_eq_right hr.le] at v;exact v.false
  have top:x j=R:=by
    by_cases b:0≤x j
    · exact (abs_of_nonneg b).symm
    · exact False.elim (noMinus j (by dsimp [R];rw [abs_of_neg (lt_of_not_ge b),neg_neg]))
  let d:=(univ.filter (fun k=>x k=R)).card
  have dp:0<d:=Finset.card_pos.mpr ⟨j,by simp [top]⟩
  refine ⟨R,hr,d,dp,?_⟩
  have tr(n:ℕ):(partitionAt D A l g (n+1) (by omega)).re=∑i,x i^(n+1):=by
    rw [thermal_trace D ha p g F n,hermitian_power_trace h,Complex.ofReal_re]
  change Tendsto (fun n:ℕ=>(partitionAt D A l g (n+1) (by omega)).re/R^(n+1)) atTop (𝓝 (d:ℝ))
  simp only [tr];exact one_edge_profile x hr bd noMinus
#print axioms positive_thermal_edge
end LQG.Continuum.HanReflect
