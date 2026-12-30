import LQG.Phenomenology.QuantumDensityBound

/-! # Sharpness of both quantum density bounds, without a spectral ansatz
Use finite physical cuts N and normalize by their actual inverse-volume
quadratic norm. In Xₙ=√nωₙ variables a plateau on sites 1,...,N and its
sign-alternating partner have exact density fractions (2N)⁻¹ and
1−(2N)⁻¹. Thus neither uniform endpoint bound may be improved on the
finite-support core; no finite packet is claimed to attain the upper end.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def plateau (N:ℕ):Tape:=fun n=>if 0<n ∧ n≤N then 1 else 0
def stagger (X:Tape):Tape:=fun n=>(-1:ℂ)^n*X n
def fromScaled (X:Tape):Tape:=fun n=>X n/(sqrt (n:ℝ):ℂ)

theorem mag_neg (a:ℂ):mag (-a)=mag a:=by simp [mag,dot,Complex.neg_re,Complex.neg_im]
theorem mag_sign (j:ℕ) (a:ℂ):mag ((-1:ℂ)^j*a)=mag a:=by
  induction j with
  | zero=>simp
  | succ j ih=>simpa only [pow_succ,mul_neg_one,neg_mul,mag_neg] using ih

theorem stagger_weight (N:ℕ) (X:Tape):weight N (stagger X)=weight N X:=by simp [weight,stagger,mag_sign]
theorem stagger_pair (N:ℕ) (X:Tape):edgeForm N (stagger X)=plusForm N X:=by
  unfold edgeForm plusForm
  apply sum_congr rfl
  intro j _;congr 1;unfold stagger
  rw [show (-1:ℂ)^(j+1)*X (j+1)-(-1:ℂ)^j*X j= -((-1:ℂ)^j*(X (j+1)+X j)) by rw [pow_succ];ring,
    mag_neg,mag_sign]

theorem recovered {X:Tape} (h:X 0=0):scaled (fromScaled X)=X:=by
  funext n
  by_cases hn:n=0
  · simp [hn,h,scaled,fromScaled]
  · have hN:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    have hd:(sqrt (n:ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr hN).ne'
    unfold scaled fromScaled;field_simp [hd]

theorem plateau_mass (N:ℕ):weight N (plateau N)=(N:ℝ)*(N+1)/2:=by
  have hh: weight N (plateau N)=∑j∈range (N+1),(j:ℝ):=by
    unfold weight;apply sum_congr rfl;intro j hj
    by_cases hz:j=0
    · simp [hz]
    · have hp:0<j ∧ j≤N:=⟨Nat.pos_of_ne_zero hz,Nat.lt_succ_iff.mp (mem_range.mp hj)⟩
      simp [plateau,hp,mag,dot]
  rw [hh]
  clear hh
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,ih];push_cast;ring

theorem plateau_energy {N:ℕ} (h:0<N):edgeForm N (plateau N)=(N:ℝ)+1:=by
  have hh {j:ℕ} (hj:j∈range (N+1)):edge j*mag (plateau N (j+1)-plateau N j)=
     (if j=0 then edge 0 else 0)+(if j=N then edge N else 0):=by
    have hJ:=mem_range.mp hj
    by_cases hz:j=0
    · subst j;simp [plateau,h,Nat.succ_le_iff,h.ne',h.ne,mag,dot]
    · by_cases hN:j=N
      · subst j;simp [plateau,h,h.ne',mag,dot]
      · have h1:0<j ∧ j≤N:=⟨by omega,by omega⟩
        have h2:0<j+1 ∧ j+1≤N:=⟨by omega,by omega⟩
        simp [plateau,h1,h2,hN,hz,mag_zero]
  unfold edgeForm
  rw [sum_congr rfl (fun j hj=>hh hj),sum_add_distrib]
  simp [edge];ring

theorem test_quotient (M:Model) {hb:ℝ} (hh:0<hb) (N:ℕ) (X:Tape) (h0:X 0=0) (hN:X (N+1)=0):
    densityQuotient M hb N (fromScaled X)=rhoC M*(edgeForm N X/(4*weight N X)):=by
  have hs : fromScaled X (N+1)=0:=by simp [fromScaled,hN]
  rw [density_factor M hh,quantum_green N _ hs,←scaled_weight,recovered h0]

theorem density_edge_packets (M:Model) {hb:ℝ} (hh:0<hb) {N:ℕ} (h:0<N):
    densityQuotient M hb N (fromScaled (plateau N))=rhoC M/(2*(N:ℝ)) ∧
    densityQuotient M hb N (fromScaled (stagger (plateau N)))=rhoC M*(1-1/(2*(N:ℝ))):=by
  have h0:plateau N 0=0:=by simp [plateau]
  have hN:plateau N (N+1)=0:=by simp [plateau]
  have he:=gradient_identity N (plateau N) h0 hN
  have hv:plusForm N (plateau N)=4*weight N (plateau N)-edgeForm N (plateau N):=by linarith [he.1,he.2]
  have hR:0<(N:ℝ):=by exact_mod_cast h
  constructor
  · rw [test_quotient M hh N _ h0 hN,plateau_energy h,plateau_mass]
    field_simp [hR.ne',show (N:ℝ)+1≠0 by positivity];ring
  · rw [test_quotient M hh N _ (by simp [stagger,h0]) (by simp [stagger,hN]),stagger_weight,stagger_pair,hv,
      plateau_energy h,plateau_mass]
    field_simp [hR.ne',show (N:ℝ)+1≠0 by positivity];ring

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.density_edge_packets
