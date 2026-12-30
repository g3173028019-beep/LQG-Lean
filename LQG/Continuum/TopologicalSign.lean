import LQG.Continuum.EvenSign
/-! The possible sign on odd-sided tori is a cohomological character of
the measured center two-cochain, not a freedom to choose plaquette signs
independently. Integrating its Z₂ coboundary over the cycle formed by all
positive plaquettes gives zero on every periodic torus size. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue
abbrev Cochain₂ (l:ℕ):=Lattice l→Dir→Dir→ZMod 2
def net {l:ℕ} (b:Cochain₂ l):ZMod 2:=∑p:FaceIdx l,b p.1 (planes p.2).1 (planes p.2).2
def edgeBoundary {l:ℕ} (e:Lattice l→Dir→ZMod 2):Cochain₂ l:=fun x i j=>
  e x i+e (next x i) j+e x j+e (next x j) i

theorem neutral_exact {l:ℕ} (e:Lattice l→Dir→ZMod 2):net (edgeBoundary e)=0:=by
  have sh (i j:Dir):(∑x:Lattice l,e (next x i) j)=∑x:Lattice l,e x j:=
    Equiv.sum_comp (Equiv.addRight (Pi.single i 1:Lattice l)) (fun x=>e x j)
  have hsum (i j:Dir):(∑x:Lattice l,edgeBoundary e x i j)=0:=by
    simp only [edgeBoundary,Finset.sum_add_distrib,sh]
    let A:=∑x:Lattice l,e x i
    let B:=∑x:Lattice l,e x j
    change A+B+B+A=0
    calc _=(A+A)+(B+B):=by abel
         _=0:=by simp [CharTwo.add_self_eq_zero]
  unfold net;rw [Fintype.sum_prod_type,Finset.sum_comm];simp [hsum]

theorem net_cohomologous {l:ℕ} (b:Cochain₂ l) (e:Lattice l→Dir→ZMod 2):
    net (fun x i j=>b x i j+edgeBoundary e x i j)=net b:=by
  unfold net;rw [Finset.sum_add_distrib,show (∑p:FaceIdx l,edgeBoundary e p.1 (planes p.2).1 (planes p.2).2)=0 from neutral_exact e,add_zero]

def sectorFactor {l:ℕ} (q:ℝ) (b:Cochain₂ l):ℝ:=if net b=0 then 1 else q
def cutoffPhase (t:ℝ) (m:ℕ):ℝ:=polarity (fluxSign m*eta t)
def centerFactor {l:ℕ} (t:ℝ) (m:ℕ) (U:Config l):ℝ:=sectorFactor (cutoffPhase t m) (measured U)
theorem phase_cases (t:ℝ) (m:ℕ):cutoffPhase t m=1 ∨ cutoffPhase t m= -1:=by
  unfold cutoffPhase polarity;split <;> simp
theorem factor_abs {l:ℕ} (t:ℝ) (m:ℕ) (U:Config l):|centerFactor t m U|=1:=by
  unfold centerFactor sectorFactor cutoffPhase;split <;> simp [polarity_abs]
theorem center_character {l:ℕ} (q:ℝ) (hq:q=1∨q= -1) (U:Config l):
    sectorFactor q (measured U) = q^(∑p:FaceIdx l,bitCount (negative (faceAt U p))):=by
  let n:=∑p:FaceIdx l,bitCount (negative (faceAt U p))
  have hn:(n:ZMod 2)=net (measured U):=by simp [n,net,measured,faceAt]
  change (if net (measured U)=0 then 1 else q)=q^n
  by_cases he:Even n
  · rw [←hn,if_pos he.natCast_zmod_two]
    rcases hq with rfl|rfl
    · simp
    · exact he.neg_one_pow.symm
  · rw [←hn,if_neg (fun hh=>he (ZMod.natCast_eq_zero_iff_even.mp hh))]
    rcases hq with rfl|rfl
    · simp
    · exact (Nat.not_even_iff_odd.mp he).neg_one_pow.symm

private theorem sign_eq_exp (p:ℕ) (t:ℝ) (n:ℕ) (b:Bool):
    polarity (cornerValue p t b)=cutoffPhase t (parityCut p n)^bitCount b:=by
  have he:fluxSign (parityCut p n)=fluxSign p:=cut_sign p n
  cases b <;> simp [cutoffPhase,polarity,cornerValue,he,bitCount]

theorem measured_phase {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀g:SU2,goodCut t < |su2HalfTr g| →
       0 < cutoffPhase t m^bitCount (negative g)*physical t m g:=by
  obtain ⟨N,hN⟩:=eventually_atTop.1 (uniform_sign ht h0 0)
  obtain ⟨M,hM⟩:=eventually_atTop.1 (uniform_sign ht h0 1)
  apply eventually_atTop.2;refine ⟨2*max N M+2,?_⟩;intro m hm g hg
  have hsplit:m=parityCut 0 (m/2) ∨ m=parityCut 1 (m/2):=by unfold parityCut;omega
  rcases hsplit with hh|hh
  · have hv:=hN (m/2) (by omega) g hg
    rwa [sign_eq_exp 0 t (m/2),←hh] at hv
  · have hv:=hM (m/2) (by omega) g hg
    rwa [sign_eq_exp 1 t (m/2),←hh] at hv

theorem topological_weight {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀ l:ℕ,∀U:Config l,U∉defect l (signThreshold t)→
      signedWeight t m U=centerFactor t m U*absoluteWeight t m U:=by
  filter_upwards [measured_phase ht h0] with m hm
  intro l U hu
  let f:=fun p:FaceIdx l=>physical t m (faceAt U p)
  let b:=fun p:FaceIdx l=>bitCount (negative (faceAt U p))
  let q:=cutoffPhase t m
  have h (p:FaceIdx l): 0 < q^(b p)*f p:=by
    apply hm
    exact (le_max_right _ _).trans_lt (lt_of_not_ge (fun w=>hu (mem_iUnion.mpr ⟨p,w⟩)))
  have hx:0 < (∏p:FaceIdx l,q^b p)*(∏p:FaceIdx l,f p):=by
    rw [←Finset.prod_mul_distrib];apply Finset.prod_pos;intro p _;exact h p
  rw [Finset.prod_pow_eq_pow_sum] at hx
  have hchar:centerFactor t m U=q^(∑p:FaceIdx l,b p):=center_character q (phase_cases t m) U
  change 0 < q^(∑p:FaceIdx l,b p)*signedWeight t m U at hx
  rw [←hchar] at hx
  have ha:=abs_of_pos hx
  rw [abs_mul,factor_abs,one_mul] at ha
  have he:centerFactor t m U=1 ∨ centerFactor t m U= -1:=
    (abs_eq (by norm_num : (0:ℝ)≤1)).mp (factor_abs t m U)
  change signedWeight t m U =centerFactor t m U*|signedWeight t m U|
  rcases he with he|he <;> simp only [he,one_mul,neg_one_mul] at * <;> linarith
#print axioms neutral_exact
#print axioms net_cohomologous
#print axioms topological_weight
end LQG.Continuum.Sheet
