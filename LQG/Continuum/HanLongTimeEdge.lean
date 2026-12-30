import LQG.Continuum.HanPhysicalTimeSpectrum
import Mathlib.Analysis.SpecificLimits.Basic
/-! Fixed-volume large Euclidean time, without a radial cutoff. Degeneracy
at opposite edges ±ρ adds at even time and subtracts at odd time.
The theorem identifies what is not fixed by reflection positivity alone:
the two extremal multiplicities and the possibility of signed cancellation. -/
noncomputable section
open Complex Finset Filter
open scoped Topology
namespace LQG.Continuum.HanReflect
theorem parity_power (q:ℝ)(b:|q|≤1)(p:ℕ):
 Tendsto (fun n:ℕ=>q^(2*(n+1)+p)) atTop (𝓝 ((if q=1 then (1:ℝ) else 0)+(if q= -1 then (-1:ℝ)^p else 0))):=by
  by_cases e:q=1
  · subst q;simp <;> norm_num
  by_cases f:q= -1
  · subst q;simp only [pow_add,pow_mul,neg_one_sq,one_pow,one_mul,if_pos,neg_eq_self,one_ne_zero,if_false,zero_add];simp
  simp only [e,f,if_false,add_zero]
  have a:=abs_le.mp b
  have hb:q^2<1:=by nlinarith [mul_pos (show 0<1-q by grind) (show 0<1+q by grind)]
  have L:=tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) hb
  have E(n:ℕ):q^(2*(n+1)+p)=(q^2)^n*q^(2+p):=by rw [show 2*(n+1)+p=2*n+(2+p) by omega,pow_add,pow_mul]
  simpa only [E,zero_mul] using L.mul_const (q^(2+p))
theorem sum_indicator {d:ℕ}(P:Fin d→Prop)[DecidablePred P](c:ℝ):
 (∑i:Fin d,if P i then c else 0)=((univ.filter P).card:ℝ)*c:=by
  rw [←Finset.sum_filter];simp
theorem edge_profile {d:ℕ}(s:Fin d→ℝ){r:ℝ}(hr:0<r)(bd:∀i,|s i|≤r)(p:ℕ):
 Tendsto (fun n:ℕ=>(∑i,s i^(2*(n+1)+p))/r^(2*(n+1)+p)) atTop
  (𝓝 (((univ.filter (fun i=>s i=r)).card:ℝ)+((univ.filter (fun i=>s i= -r)).card:ℝ)*(-1:ℝ)^p)):=by
  have L(i:Fin d):Tendsto (fun n:ℕ=>(s i/r)^(2*(n+1)+p)) atTop
   (𝓝 ((if s i=r then (1:ℝ) else 0)+(if s i= -r then (-1:ℝ)^p else 0))):=by
    have B:|s i/r|≤1:=by rw [abs_div,abs_of_pos hr,div_le_one hr];exact bd i
    have E:s i/r=1↔s i=r:=by rw [div_eq_iff hr.ne',one_mul]
    have F:s i/r= -1↔s i= -r:=by rw [div_eq_iff hr.ne',neg_one_mul]
    simpa only [E,F] using parity_power (s i/r) B p
  have T:=tendsto_finsetSum univ (fun i _=>L i)
  simp only [Finset.sum_add_distrib,sum_indicator,mul_one,div_pow,←Finset.sum_div] at T
  exact T
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem physical_long_time (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):
 (∀(N:ℕ)(h:0<N),partitionAt D A l g N h=0) ∨
 ∃r:ℝ,0<r ∧ ∃u v:ℕ,0<u+v ∧ ∀b:ℕ,Tendsto (fun n:ℕ=>(partitionAt D A l g (2*(n+1)+b) (by omega)).re/r^(2*(n+1)+b))
 atTop (𝓝 ((u:ℝ)+(v:ℝ)*(-1:ℝ)^b)):=by
  classical
  obtain ⟨d,s,H⟩:=finite_time_spectrum D ha p g
  by_cases Z:∀i,s i=0
  · left;intro N h;rw [H];simp [Z,zero_pow h.ne']
  right;push_neg at Z;obtain ⟨i,hi⟩:=Z
  obtain ⟨j,_,J⟩:=exists_max_image (univ:Finset (Fin d)) (fun i=>|s i|) ⟨i,mem_univ _⟩
  let r:=|s j|
  have hr:0<r:=(abs_pos.mpr hi).trans_le (J i (mem_univ _))
  refine ⟨r,hr,(univ.filter (fun a=>s a=r)).card,(univ.filter (fun a=>s a= -r)).card,?_,?_⟩
  · by_cases hp:(0:ℝ) ≤ s j
    · have V:0<(univ.filter (fun a=>s a=r)).card:=Finset.card_pos.mpr ⟨j,by simp [r,abs_of_nonneg hp]⟩
      omega
    · have V:0<(univ.filter (fun a=>s a= -r)).card:=Finset.card_pos.mpr ⟨j,by simp [r,abs_of_neg (lt_of_not_ge hp)]⟩
      omega
  · intro b;simp only [H,Complex.ofReal_re];exact edge_profile s hr (fun i=>J i (mem_univ i)) b
#print axioms physical_long_time
end LQG.Continuum.HanReflect
