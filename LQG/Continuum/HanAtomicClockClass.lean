import LQG.Continuum.ClockSortedStateTail
import LQG.Continuum.HanThreeClockRigidity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
/-! An actual finite physical thermal box with bounded anchor trace
cannot acquire an arbitrary continuum of *finite* energies in an
arithmetic-time limit. Countably many state slots carry integer
multiplicity. Escaping UV levels can leave positive mass ONLY in
the first measured clock. No limit existence, boundedness, or
normalization of the original Han box is assumed without hypotheses. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.AtomicClock
open ClockSortedTrace SpectralTail
private theorem prefix (L:List ℝ)(K r:ℕ):
 ∑i∈range K,(slot L i)^(r+1)=totalPower (r+1) (L.take K):=by
 induction L generalizing K with
 | nil=>simp [slot,totalPower]
 | cons x xs ih=>cases K with
  | zero=>simp [totalPower]
  | succ K=>rw [sum_range_succ'];simp only [slot,List.take_succ_cons,totalPower,ih];ring
private theorem adjacent (L:List ℝ)(pos:∀a∈L,0≤a)(h:falling L)(i:ℕ):slot L (i+1)≤slot L i:=by
 induction L generalizing i with
 | nil=>simp [slot]
 | cons x xs ih=>cases i with
   | zero=>cases xs with
     | nil=>exact pos x (by simp)
     | cons a t=>exact h.1 a (by simp)
   | succ i=>exact ih (fun y e=>pos y (by simp [e])) h.2 i
structure Profile (z:ℕ→ℝ) where
 level : ℕ→ℝ
 positive : ∀i,0≤level i
 decreases : Antitone level
 finite_mass : Summable level
 anchor : ∑'i,level i ≤ z 0
 later : ∀r:ℕ,HasSum (fun i=>level i^(r+2)) (z (r+1))
 rank_bound : ∀i,((i:ℝ)+1)*level i ≤ z 0

/-- No common dimension and no common choice of eigenvectors at any
two cutoffs are required, only an anchor trace bound. -/
theorem classification (L:ℕ→List ℝ)(pos:∀m,∀a∈L m,0≤a)(B:ℝ)
 (cap:∀m,totalPower 1 (L m)≤B)(z:ℕ→ℝ)
 (Z:∀r:ℕ,Tendsto (fun m=>totalPower (r+1) (L m)) atTop (𝓝 (z r))):
 Nonempty (Profile z):=by
 classical
 let xs:=fun m=>sorted (L m)
 have qp(m):∀a∈xs m,0≤a:=fun a mem=>pos m a ((sorted_mem _ _).mp mem)
 have so(m):falling (xs m):=order _
 have tr(m r):totalPower r (xs m)=totalPower r (L m):=total_sorted .. 
 have rb(m i):((i:ℝ)+1)*slot (xs m) i≤totalPower 1 (L m):=by
   simpa only [Nat.cast_succ,tr] using ranked (xs m) (qp m) (so m) i
 have sp(m i):0≤slot (xs m) i:=slot_pos _ (qp m) i
 have one(m i):slot (xs m) i≤B:=by
   have j:=rb m i;have b:=cap m
   nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sp m i)]
 let series:=fun m i=>(⟨slot (xs m) i,sp m i,one m i⟩:Set.Icc (0:ℝ) B)
 obtain ⟨y,φ,hφ,H⟩:=CompactSpace.tendsto_subseq series
 let v:=fun i=>(y i:ℝ)
 have hcoord(i):Tendsto (fun m=>slot (xs (φ m)) i) atTop (𝓝 (v i)):=
   continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp H) i)
 have V(r):Tendsto (fun m=>totalPower (r+1) (L (φ m))) atTop (𝓝 (z r)):= (Z r).comp hφ.tendsto_atTop
 have P(K r):Tendsto (fun m=>totalPower (r+1) ((xs (φ m)).take K)) atTop
    (𝓝 (∑i∈range K,(v i)^(r+1))):=by
   simp_rw [←prefix];exact tendsto_finsetSum _ (fun i _=>(hcoord i).pow _)
 have inequalities(K r):
   0≤z r-∑i∈range K,(v i)^(r+1) ∧
   ((K:ℝ)+1)^r*(z r-∑i∈range K,(v i)^(r+1))≤(z 0)^(r+1):=by
   have G(m):0≤totalPower (r+1) (L (φ m))-totalPower (r+1) ((xs (φ m)).take K) ∧
     ((K:ℝ)+1)^r*(totalPower (r+1) (L (φ m))-totalPower (r+1) ((xs (φ m)).take K))
      ≤ (totalPower 1 (L (φ m)))^(r+1):=by
     simpa only [Nat.cast_succ,tr] using tail_control (xs (φ m)) (qp _) (so _) K r
   have d:=(V r).sub (P K r)
   exact ⟨ge_of_tendsto' d (fun m=>(G m).1),
     le_of_tendsto_of_tendsto' (d.const_mul _) ((V 0).pow _) (fun m=>(G m).2)⟩
 have vp(i):0≤v i:=(y i).2.1
 have pa(K):∑i∈range K,v i≤z 0:=by simpa using sub_nonneg.mp (inequalities K 0).1
 have sm:=summable_of_sum_range_le vp pa
 refine ⟨⟨v,vp,antitone_nat_of_succ_le (fun i=>le_of_tendsto_of_tendsto'
   (hcoord (i+1)) (hcoord i) (fun m=>adjacent _ (qp _) (so _) i)),sm,
   sm.tsum_le_of_sum_range_le pa,?_,fun i=>le_of_tendsto_of_tendsto'
   ((hcoord i).const_mul _) (V 0) (fun m=>rb (φ m) i)⟩⟩
 intro r
 apply (hasSum_iff_tendsto_nat_of_nonneg (fun i=>pow_nonneg (vp i) _) _).mpr
 have inv:Tendsto (fun K:ℕ=>1/((K:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 have rate:Tendsto (fun K:ℕ=>(z 0)^(r+2)*(1/((K:ℝ)+1))^(r+1)) atTop (𝓝 0):=by
   simpa only [zero_pow (by omega:r+1≠0),mul_zero] using (inv.pow (r+1)).const_mul ((z 0)^(r+2))
 apply Metric.tendsto_atTop.mpr;intro ε hp
 obtain ⟨N,nN⟩:=eventually_atTop.mp (rate.eventually_lt_const hp)
 refine ⟨N,?_⟩;intro K kN
 have a:=inequalities K (r+1)
 rw [Real.dist_eq,abs_of_nonpos (by linarith only [a.1])]
 have edge:z (r+1)-∑i∈range K,(v i)^(r+2)≤(z 0)^(r+2)/(((K:ℝ)+1)^(r+1)):=by
   apply (le_div_iff₀ (by positivity)).mpr;simpa only [mul_comm] using a.2
 have f:=nN K kN
 rw [one_div,inv_pow,←div_eq_mul_inv] at f
 linarith only [edge,f]
#print axioms classification
end LQG.Continuum.AtomicClock
