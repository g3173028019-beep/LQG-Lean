import LQG.Canonical.VarSingle

/-! A specific nonvanishing local vertex matrix element in the Euclidean
density-4/3 prescription of Varadarajan (arXiv:2205.10779v2), §§2–5.
Primary geometry: four spin-½ edges with regular tetrahedral tangents,
a positive RS-inverse basis eigenvalue λ, RNC lapse components N=1,
M=x¹ near the marked vertex, test profile f=1+x¹. Spectator factors
are suppressed. The independently regulated electric shift uses the
bare j(j+1) factor AND the 24-fold loop-area normalization (5.54).
This is not the real-Barbero Lorentzian Hamiltonian algebra. -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Filter Topology Matrix Finset LQG.Geometry.FluxTetrahedron
set_option backward.isDefEq.respectTransparency false

def lapseN (_:V):ℝ:=1
def lapseM (x:V):ℝ:=x 0

/-- Two finite regulators. λ is read in the RS eigenbasis; the measured
kink weights, parent subtraction, all ordered edge labels, and child
direction-dependent shifts occur before taking either limit. -/
def mixed (lv:ℝ) (N M:V→ℝ) (e d:ℝ):ℝ:=cH*lv*N 0*∑i,mean (fun σ=>
 (firstW e i σ*firstAction lv (M (e •edge i)) (e •edge i) (child e i) (nestedW e i) d-
   (1/4)*firstAction lv (M 0) 0 edge firstW d)/e)
def witness (lv e d:ℝ):ℝ:=mixed lv lapseN lapseM e d-mixed lv lapseM lapseN e d
def profile (lv e:ℝ):ℝ:=cH^2*lv^2*weight e*multiplier e/3
def answer (lv:ℝ):ℝ:=3*lv^2/(64*Real.pi^2)

private theorem form (lv:ℝ) {e:ℝ} (he:0<e) (hs:e<1/2) (d:ℝ):
   witness lv e d=cH*lv*∑i,weight e/e*
     firstAction lv (e*edge i 0) (e •edge i) (child e i) (nestedW e i) d:=by
  have h: firstAction lv 0 0 edge firstW d=0:=by simp [firstAction]
  simp only [witness,mixed,lapseN,lapseM,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,mul_one,mul_zero,zero_mul,
      h,sub_zero,first_weight he hs,mean_const]
  congr 1;apply sum_congr rfl;intro i _;ring

theorem inner_commutator (lv:ℝ) {e:ℝ} (he:0<e) (hs:e<1/2):
    Tendsto (witness lv e) (𝓝[>] 0) (𝓝 (profile lv e)):=by
  simp_rw [show witness lv e=(fun d=>cH*lv*∑i,weight e/e*firstAction lv (e*edge i 0) (e •edge i) (child e i) (nestedW e i) d) from funext (form lv he hs)]
  have t:=((tendsto_finsetSum univ (fun (i:E) _=>
    (displaced_limit lv (e*edge i 0) (e •edge i) he hs i).const_mul (weight e/e))).const_mul (cH*lv))
  have hsimp (i:E):weight e/e*(cH*lv*(e*edge i 0)*(1/4*multiplier e*edge i 0))=
       (weight e*cH*lv*(1/4)*multiplier e)*(edge i 0*edge i 0):=by field_simp [he.ne']
  simp only [hsimp,←Finset.mul_sum,tight,ite_true] at t
  convert t using 2
  · simp only [Finset.mul_sum]
  · unfold profile;ring

theorem profile_limit (lv:ℝ):Tendsto (profile lv) (𝓝[>] 0) (𝓝 (answer lv)):=by
  have w:Continuous weight:=by unfold weight;fun_prop
  have h:Continuous (profile lv):=((continuous_const.mul w).mul multiplier_cont).div_const (3:ℝ)
  have eq: profile lv 0=answer lv:=by
    unfold profile multiplier weight answer cH;rw [cone_zero]
    field_simp [Real.pi_ne_zero];ring
  rw [←eq];exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The independently regularized classical bracket. The smearing
covector is d(x¹); the classical spin Casimir and the chosen loop-area
rescaling are explicit, not inferred from the Hamiltonian result. -/
def electricReal (lv e:ℝ):ℝ:=
 (2/(4*Real.pi/3)^2)*lv^2*∑i:E,(edge i 0)*((1/2:ℝ)*(1/2+1))*
   ((f (e •edge i)-f 0)/((128*((1/2:ℝ)*(1/2+1))/4)*e))
def electric (lv e:ℝ):ℂ:=-Complex.I*(electricReal lv e:ℂ)

theorem electric_value (lv:ℝ) {e:ℝ} (he:e≠0) : electricReal lv e=answer lv:=by
  have q (i:E):edge i 0*((1/2:ℝ)*(1/2+1))*((f (e •edge i)-f 0)/((128*((1/2:ℝ)*(1/2+1))/4)*e))=
      (1/32:ℝ)*(edge i 0*edge i 0):=by
    simp only [f,Pi.zero_apply,Pi.smul_apply,smul_eq_mul];field_simp [he];ring
  simp only [electricReal,q,←Finset.mul_sum,tight,ite_true]
  unfold answer;field_simp [Real.pi_ne_zero];ring

theorem nonzero_match {lv:ℝ} (hlv:lv≠0) :
    (∀ᶠ e in 𝓝[>] (0:ℝ),Tendsto (witness lv e) (𝓝[>] 0) (𝓝 (profile lv e))) ∧
    Tendsto (profile lv) (𝓝[>] 0) (𝓝 (answer lv)) ∧
    (∀ e:ℝ,e≠0 → (answer lv:ℂ)=Complex.I*electric lv e) ∧ 0<answer lv:=by
  refine ⟨?_,profile_limit lv,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with e hp hs
    exact inner_commutator _ hp hs
  · intro e he;rw [electric,electric_value lv he];linear_combination (answer lv:ℂ)*Complex.I_sq
  · unfold answer;positivity

#print axioms nonzero_match
end
end LQG.Canonical.VarTetra
