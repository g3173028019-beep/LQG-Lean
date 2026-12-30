import LQG.Phenomenology.QuantumDensityEdges
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Density form for all square-summable nonzero-volume amplitudes
In the physical volume representation f=Vω (discarding the fixed
conversion factor), so Xₙ=fₙ/√n. On an arbitrary ℓ² state the two
edge-square sums converge and add exactly to four times the ℓ² norm
squared. No finite moment of volume, Schwartz hypothesis, or classical
assumption on f is involved. The boundary term at infinity is proved
to vanish rather than omitted in an infinite summation by parts.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def low (f:Tape) (n:ℕ):=edge n*mag (fromScaled f (n+1)-fromScaled f n)
def high (f:Tape) (n:ℕ):=edge n*mag (fromScaled f (n+1)+fromScaled f n)
def mass (f:Tape):=∑'n:ℕ,mag (f n)
def quantumDensity (M:Model) (f:Tape):=rhoC M*((∑'n:ℕ,low f n)/(4*mass f))

theorem mag_from (f:Tape) (n:ℕ):mag (fromScaled f n)=mag (f n)/(n:ℝ):=by
  rw [show fromScaled f n=(((sqrt (n:ℝ))⁻¹:ℝ):ℂ)*f n by simp [fromScaled,div_eq_inv_mul],mag_scale,inv_pow,
    sq_sqrt (Nat.cast_nonneg n),div_eq_inv_mul]

theorem hilbert_weight (f:Tape) (hf:f 0=0) (N:ℕ):weight N (fromScaled f)=∑j∈range (N+1),mag (f j):=by
  unfold weight;apply sum_congr rfl;intro j _
  by_cases hz:j=0
  · simp [hz,hf,mag_zero]
  · rw [mag_from];field_simp [show (j:ℝ)≠0 by exact_mod_cast hz]

theorem split_partial (f:Tape) (hf:f 0=0) (N:ℕ):
    (∑j∈range (N+1),low f j)+(∑j∈range (N+1),high f j)=
      4*(∑j∈range (N+1),mag (f j))+2*(edge N*mag (f (N+1))/(N+1:ℕ)):=by
  have hP (a b:ℂ):mag (a-b)+mag (a+b)=2*(mag a+mag b):=by rw [mag_sub,mag_add];ring
  rw [←sum_add_distrib]
  have hh (j:ℕ):low f j+high f j=2*(edge j*(mag (fromScaled f (j+1))+mag (fromScaled f j))):=by
    unfold low high;rw [←mul_add,hP];ring
  simp_rw [hh];rw [←mul_sum,diagonal_identity,hilbert_weight f hf,mag_from,mag_from,hf,mag_zero];ring

theorem boundary_est (f:Tape) (N:ℕ):
    0≤edge N*mag (f (N+1))/(N+1:ℕ) ∧ edge N*mag (f (N+1))/(N+1:ℕ)≤mag (f (N+1)):=by
  have hN:0<((N+1:ℕ):ℝ):=by positivity
  constructor
  · exact div_nonneg (mul_nonneg (edge_pos _).le (mag_nonneg _)) hN.le
  · apply (div_le_iff₀ hN).2
    change ((N:ℝ)+1/2)*mag (f (N+1))≤mag (f (N+1))* _
    push_cast; nlinarith [mag_nonneg (f (N+1))]

theorem split_hilbert (f:Tape) (hf:f 0=0) (hs:Summable (fun j=>mag (f j))):
    Summable (low f) ∧ Summable (high f) ∧ (∑'j:ℕ,low f j)+(∑'j:ℕ,high f j)=4*mass f:=by
  have hL (j):0≤low f j:=mul_nonneg (edge_pos _).le (mag_nonneg _)
  have hR (j):0≤high f j:=mul_nonneg (edge_pos _).le (mag_nonneg _)
  have hm:0≤mass f:=tsum_nonneg (fun _=>mag_nonneg _)
  have hb (n): (∑j∈range n,low f j)+(∑j∈range n,high f j)≤6*mass f:=by
    cases n with
    | zero=>simp;linarith
    | succ n=>
      rw [split_partial f hf]
      have h₀: (∑j∈range (n+1),mag (f j))≤mass f:=hs.sum_le_tsum _ (fun _ _=>mag_nonneg _)
      have h₁:mag (f (n+1))≤mass f:=hs.le_tsum _ (fun _ _=>mag_nonneg _)
      linarith [(boundary_est f n).2]
  have sl : Summable (low f):=summable_of_sum_range_le (c:=6*mass f) hL (fun n=>by
    linarith [hb n, sum_nonneg (fun (j:ℕ) (_:j∈range n)=>hR j)])
  have su : Summable (high f):=summable_of_sum_range_le (c:=6*mass f) hR (fun n=>by
    linarith [hb n,sum_nonneg (fun (j:ℕ) (_:j∈range n)=>hL j)])
  have hb0:Tendsto (fun N=>edge N*mag (f (N+1))/(N+1:ℕ)) atTop (𝓝 0):=
    squeeze_zero (fun n=>(boundary_est f n).1) (fun n=>(boundary_est f n).2)
       (hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
  have HL:=(sl.hasSum.tendsto_sum_nat.add su.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have HR:= ((hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (4:ℝ)).add (hb0.const_mul 2)
  refine ⟨sl,su,tendsto_nhds_unique HL ?_⟩
  rw [mul_zero,add_zero] at HR
  exact HR.congr (fun t=>(split_partial f hf t).symm)

theorem all_states_bound (M:Model) (f:Tape) (hf:f 0=0) (hs:Summable (fun j=>mag (f j))):
    0≤quantumDensity M f ∧ quantumDensity M f≤rhoC M:=by
  obtain ⟨_,_,he⟩:=split_hilbert f hf hs
  have hl:0≤∑'j:ℕ,low f j:=tsum_nonneg (fun n=>mul_nonneg (edge_pos n).le (mag_nonneg _))
  have hh:0≤∑'j:ℕ,high f j:=tsum_nonneg (fun n=>mul_nonneg (edge_pos n).le (mag_nonneg _))
  have hm:0≤mass f:=tsum_nonneg (fun _=>mag_nonneg _)
  have hρ:0<rhoC M:=by unfold rhoC;positivity [pi_pos,M.G_pos,M.lam_pos,M.γ_pos]
  unfold quantumDensity
  by_cases hz:mass f=0
  · simp [hz,hρ.le]
  · have hp:0<4*mass f:=by positivity [hm.lt_of_ne' hz]
    exact ⟨mul_nonneg hρ.le (div_nonneg hl hp.le),mul_le_of_le_one_right hρ.le ((div_le_one hp).mpr (by linarith))⟩

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.all_states_bound
