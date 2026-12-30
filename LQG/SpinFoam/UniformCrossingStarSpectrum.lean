import LQG.SpinFoam.ActualCornerResidualProbe

/-! The scalar finite pieces in the actual simultaneous two-loop
symbol estimate: positive averaging contraction, paired L2 envelopes,
and promotion from joint/fixed-spin laws to uniform all-loop spin
lower. Infinite hyperbolic integration and approximate identities
remain the analytic argument of the companion. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Squared positive-weight average bounded by the second moment.
This does not require any sign restriction on the averaged vector. -/
theorem weighted_jensen {n : Nat} (w f : Fin n→K)
    (hw:∀i,0≤w i) (hs:sumF n w=1) :
    (sumF n (fun i=>w i*f i))^2≤sumF n (fun i=>w i*(f i)^2) := by
  let m:=sumF n (fun i=>w i*f i)
  have h0:=sumF_nonneg n (fun i=>w i*(f i-m)^2)
    (fun i=>OrderedRing.mul_nonneg (hw i) OrderedRing.sq_nonneg)
  have he:(fun i=>w i*(f i-m)^2) =
      (fun i=>w i*(f i)^2+(-(2*m))*(w i*f i)+m^2*w i) := by
    funext i
    grind only
  rw [he,sumF_add,sumF_add,sumF_mul_left,sumF_mul_left,hs] at h0
  change m^2≤_
  have h1:sumF n (fun i=>w i*f i)=m := rfl
  rw [h1] at h0
  grind

/-- Exact finite doubly-stochastic smoothing contracts ALL L2
directions, not just positive or separable inputs. -/
theorem finite_bistochastic_l2 {n : Nat} (A : Fin n→Fin n→K)
    (hpos:∀i j,0≤A i j)
    (hrow:∀i,sumF n (A i)=1)
    (hcol:∀j,sumF n (fun i=>A i j)=1)
    (f:Fin n→K) : normSq (analysis A f)≤normSq f := by
  unfold normSq analysis dotF
  have h1 : sumF n (fun i=>(sumF n (fun j=>A i j*f j))^2) ≤
      sumF n (fun i=>sumF n (fun j=>A i j*(f j)^2)) :=
    sumF_mono n _ _ (fun i=>weighted_jensen (A i) f (hpos i) (hrow i))
  rw [sumF_swap] at h1
  have h2:(fun j=>sumF n (fun i=>A i j*(f j)^2)) =
      (fun j=>(f j)^2) := by
    funext j
    rw [sumF_mul_right,hcol,Semiring.one_mul]
  rw [h2] at h1
  exact h1

/-- Finite weighted L1/L-infinity interpolation: the actual scalar
symbol twirl is positive, so its L2 squared envelope is at most
its L1 mass times a pointwise upper. -/
theorem positive_l2_envelope {n : Nat} (w f : Fin n→K)
    (hw:∀i,0≤w i) (hf:∀i,0≤f i)
    (u l : K) (hu:∀i,f i≤u) (hu0:0≤u)
    (hl:sumF n (fun i=>w i*f i)≤l) :
    sumF n (fun i=>w i*(f i)^2)≤u*l := by
  have h1 : sumF n (fun i=>w i*(f i)^2)≤
      sumF n (fun i=>u*(w i*f i)) := by
    apply sumF_mono
    intro i
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (hu i) (hf i)
    have w1:=OrderedRing.mul_le_mul_of_nonneg_left e (hw i)
    grind only
  rw [sumF_mul_left] at h1
  exact IsPreorder.le_trans _ _ _ h1 (OrderedRing.mul_le_mul_of_nonneg_left hl hu0)

/-- This is the exact common root-spoke envelope of the geometric
twirl and of the matrix twirl after two-cycle norm normalization:
if both asymmetric estimates hold, its fourth power is at most
(a*b)^3. This strict interpolation is what makes the actual K5
noncompact cut sum integrable. -/
theorem paired_envelope (a b z : K) (ha:0≤a) (hb:0≤b) (hz:0≤z)
    (h1:z≤a^2*b) (h2:z≤a*b^2) : z^2≤(a*b)^3 := by
  have p1:=OrderedRing.mul_le_mul_of_nonneg_right h1 hz
  have a2:0≤a^2*b := OrderedRing.mul_nonneg OrderedRing.sq_nonneg hb
  have p2:=OrderedRing.mul_le_mul_of_nonneg_left h2 a2
  grind only

theorem twirl_symbol_envelope {n : Nat} (w f : Fin n→K)
    (hw:∀i,0≤w i) (hf:∀i,0≤f i)
    (a b : K) (ha:0≤a) (hb:0≤b)
    (hA:∀i,f i≤a) (hB:∀i,f i≤b)
    (hL1:sumF n (fun i=>w i*f i)≤a*b) :
    (sumF n (fun i=>w i*(f i)^2))^2≤(a*b)^3 := by
  have e1:=positive_l2_envelope w f hw hf a (a*b) hA ha hL1
  have e2:=positive_l2_envelope w f hw hf b (a*b) hB hb hL1
  have he:0≤sumF n (fun i=>w i*(f i)^2) :=
    sumF_nonneg n _ (fun i=>OrderedRing.mul_nonneg (hw i) OrderedRing.sq_nonneg)
  apply paired_envelope a b _ ha hb he <;> grind only

/-- Uniform finite exceptional slots lemma: finitely many
fixed-low-spin positive laws supply ONE common threshold and
positive constant. The joint-high lower handles all remaining
external labels, so no relation of the two spin growth rates is used. -/
theorem finite_fixed_slots (f : Nat→Nat→K) (N : Nat)
    (h : ∀b,b<N→∃A c,0<c ∧ ∀a,A≤a→c≤f a b) :
    ∃A c,0<c ∧ ∀a b,A≤a→b<N→c≤f a b := by
  induction N with
  | zero =>
    refine ⟨0,1,?_,?_⟩
    · grind
    · intro a b ha hb
      omega
  | succ N ih =>
    have hprev : ∀b,b<N→∃A c,0<c ∧ ∀a,A≤a→c≤f a b :=
      fun b hb=>h b (by omega)
    obtain ⟨A0,c0,hc0,h0⟩:=ih hprev
    obtain ⟨A1,c1,hc1,h1⟩:=h N (by omega)
    by_cases e:c0≤c1
    · refine ⟨max A0 A1,c0,hc0,?_⟩
      intro a b ha hb
      have ha0:A0≤a := by omega
      have ha1:A1≤a := by omega
      by_cases hb0:b<N
      · exact h0 a b ha0 hb0
      · have hb1:b=N := by omega
        rw [hb1]
        exact IsPreorder.le_trans _ _ _ e (h1 a ha1)
    · have e':c1≤c0 := by grind
      refine ⟨max A0 A1,c1,hc1,?_⟩
      intro a b ha hb
      have ha0:A0≤a := by omega
      have ha1:A1≤a := by omega
      by_cases hb0:b<N
      · exact IsPreorder.le_trans _ _ _ e' (h0 a b ha0 hb0)
      · have hb1:b=N := by omega
        rw [hb1]
        exact h1 a ha1

theorem uniform_high_first_spin (f : Nat→Nat→K)
    (hjoint : ∃N c,0<c ∧ ∀a b,N≤a→N≤b→c≤f a b)
    (hfixed : ∀b,∃A c,0<c ∧ ∀a,A≤a→c≤f a b) :
    ∃A c,0<c ∧ ∀a b,A≤a→c≤f a b := by
  obtain ⟨N,cj,hcj,hj⟩:=hjoint
  obtain ⟨A0,c0,hc0,h0⟩:=finite_fixed_slots f N (fun b _=>hfixed b)
  by_cases e:c0≤cj
  · refine ⟨max A0 N,c0,hc0,?_⟩
    intro a b ha
    have ha0:A0≤a := by omega
    have haN:N≤a := by omega
    by_cases hb:b<N
    · exact h0 a b ha0 hb
    · exact IsPreorder.le_trans _ _ _ e (hj a b haN (by omega))
  · have e':cj≤c0 := by grind
    refine ⟨max A0 N,cj,hcj,?_⟩
    intro a b ha
    have ha0:A0≤a := by omega
    have haN:N≤a := by omega
    by_cases hb:b<N
    · exact IsPreorder.le_trans _ _ _ e' (h0 a b ha0 hb)
    · exact hj a b haN (by omega)

/-- The true source-free disjoint color events or positive spectral
weights can be summed with their individual verified lower. -/
theorem orthogonal_band_weight {n : Nat}
    (w : Fin n→K) (c : K) (h : ∀i,c≤w i) :
    repeatScalar c n≤sumF n w := by
  rw [←sumF_const_repeated]
  exact sumF_mono n _ _ h

theorem orthogonal_amplitude_square_band {n : Nat}
    (a : Fin n→K) (c : K) (hc:0≤c) (h:∀i,c≤a i) :
    repeatScalar (c^2) n≤sumF n (fun i=>(a i)^2) := by
  apply orthogonal_band_weight
  intro i
  have hi:0≤a i := by have z:=h i; grind
  have e1:=OrderedRing.mul_le_mul_of_nonneg_right (h i) hc
  have e2:=OrderedRing.mul_le_mul_of_nonneg_left (h i) hi
  grind

#print axioms weighted_jensen
#print axioms finite_bistochastic_l2
#print axioms positive_l2_envelope
#print axioms paired_envelope
#print axioms twirl_symbol_envelope
#print axioms finite_fixed_slots
#print axioms uniform_high_first_spin
#print axioms orthogonal_amplitude_square_band
end LQG.SpinFoam.PrincipalGramAlgebra
