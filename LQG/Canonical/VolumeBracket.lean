import LQG.Canonical.TriadGauss
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The classical volume Poisson bracket, before quantization
Hamiltonian regularization replaces the inverse triad by a Poisson bracket with V.
We derive this in real coordinates from actual directional derivatives of √det E
(the open positive-determinant sector), not by declaring the bracket value as input.
For a coframe E=cof(e), det(E)=det(e)² and V=|det e|, so either nondegenerate spatial
orientation lies in this sector. The orientation sign is not discarded.
Reference: T. Thiemann, https://arxiv.org/abs/gr-qc/9606089, classical identities.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def fiberDet (e : FiberForm) : ℝ := e 0 ⬝ᵥ e 1 ⨯₃ e 2
def fiberVolume (E : FiberForm) : ℝ := Real.sqrt (fiberDet E)
def fiberPair (X Y : FiberForm) : ℝ := ∑ a, X a ⬝ᵥ Y a
def perturbRows (E U : FiberForm) (t : ℝ) : FiberForm := fun a => E a + t • U a

@[simp] theorem perturbRows_zero (E U : FiberForm) : perturbRows E U 0 = E := by
  funext a; simp [perturbRows]

private theorem cof_cycle (a b c : V3) : (c ⨯₃ a) ⨯₃ (a ⨯₃ b) = (a ⬝ᵥ b ⨯₃ c) • a := by
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (c ⨯₃ a) b, ← triple_product_permutation a b c,
    dot_cross_self, zero_smul, sub_zero]

theorem cofactor_twice (e : FiberForm) (a : Coord) :
    fiberFlux (fiberFlux e) a = fiberDet e • e a := by
  fin_cases a
  · exact cof_cycle (e 0) (e 1) (e 2)
  · change (e 0 ⨯₃ e 1) ⨯₃ (e 1 ⨯₃ e 2) = fiberDet e • e 1
    rw [fiberDet, triple_product_permutation (e 0) (e 1) (e 2)]
    exact cof_cycle (e 1) (e 2) (e 0)
  · change (e 1 ⨯₃ e 2) ⨯₃ (e 2 ⨯₃ e 0) = fiberDet e • e 2
    rw [fiberDet, ← triple_product_permutation (e 2) (e 0) (e 1)]
    exact cof_cycle (e 2) (e 0) (e 1)

theorem det_cofactor (e : FiberForm) : fiberDet (fiberFlux e) = (fiberDet e)^2 := by
  change (e 1 ⨯₃ e 2) ⬝ᵥ ((e 2 ⨯₃ e 0) ⨯₃ (e 0 ⨯₃ e 1)) = (fiberDet e)^2
  rw [cof_cycle, dotProduct_smul, dotProduct_comm (e 1 ⨯₃ e 2) (e 0)]
  simp [fiberDet, smul_eq_mul, pow_two]

theorem volume_cofactor (e : FiberForm) : fiberVolume (fiberFlux e) = |fiberDet e| := by
  rw [fiberVolume, det_cofactor, Real.sqrt_sq_eq_abs]

theorem det_perturb_exact (E U : FiberForm) (t : ℝ) :
    fiberDet (perturbRows E U t) = fiberDet E + t * fiberPair U (fiberFlux E) +
      t^2 * fiberPair E (fiberFlux U) + t^3 * fiberDet U := by
  simp only [perturbRows, fiberDet, fiberPair, fiberFlux, Fin.sum_univ_three, cons_val,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [triple_product_permutation (E 0) (U 1) (E 2), ← triple_product_permutation (U 2) (E 0) (E 1),
    triple_product_permutation (U 0) (E 1) (U 2), ← triple_product_permutation (E 2) (U 0) (U 1)]
  ring

theorem det_hasVariation (E U : FiberForm) :
    HasDerivAt (fun t => fiberDet (perturbRows E U t)) (fiberPair U (fiberFlux E)) 0 := by
  simp_rw [det_perturb_exact]
  convert ((((hasDerivAt_const (0:ℝ) (fiberDet E)).fun_add
     ((hasDerivAt_id' (0:ℝ)).mul_const (fiberPair U (fiberFlux E)))).fun_add
     ((hasDerivAt_pow 2 (0:ℝ)).mul_const (fiberPair E (fiberFlux U)))).fun_add
     ((hasDerivAt_pow 3 (0:ℝ)).mul_const (fiberDet U))) using 1; norm_num

theorem volume_hasVariation (E U : FiberForm) (hE : 0 < fiberDet E) :
    HasDerivAt (fun t => fiberVolume (perturbRows E U t))
      (fiberPair U (fiberFlux E) / (2*fiberVolume E)) 0 := by
  have h := (det_hasVariation E U).sqrt (by simpa using ne_of_gt hE)
  simpa only [fiberVolume, perturbRows_zero] using h

theorem volume_coframe_hasVariation (e U : FiberForm) (he : fiberDet e ≠ 0) :
    HasDerivAt (fun t => fiberVolume (perturbRows (fiberFlux e) U t))
      (fiberDet e / (2*|fiberDet e|) * fiberPair U e) 0 := by
  have hpos : 0 < fiberDet (fiberFlux e) := by rw [det_cofactor]; positivity
  have h := volume_hasVariation (fiberFlux e) U hpos
  have hp : fiberPair U (fiberFlux (fiberFlux e)) = fiberDet e * fiberPair U e := by
    simp only [fiberPair, cofactor_twice, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  rw [hp, volume_cofactor] at h
  convert h using 1; ring

def singleComponent (a i : Coord) : FiberForm := Pi.single a (Pi.single i 1)

theorem fiberPair_single (a i : Coord) (e : FiberForm) : fiberPair (singleComponent a i) e = e a i := by
  classical
  unfold fiberPair
  rw [Finset.sum_eq_single a]
  · simp [singleComponent, dotProduct, Pi.single_apply, ite_mul]
  · intro b _ hba
    simp [singleComponent, Pi.single_eq_of_ne hba]
  · simp

/-- The continuum point bracket, stripped of the δ-distribution by varying one fiber
component; on det e>0 it reduces to κγ eₐⁱ/2. Negative orientation flips the sign. -/
def volumeFiberBracket (κ γ : ℝ) (E : FiberForm) (a i : Coord) : ℝ :=
  κ*γ * deriv (fun t => fiberVolume (perturbRows E (singleComponent a i) t)) 0

theorem volumeFiberBracket_coframe (κ γ : ℝ) (e : FiberForm) (he : fiberDet e ≠ 0) (a i : Coord) :
    volumeFiberBracket κ γ (fiberFlux e) a i =
      κ*γ * (fiberDet e / (2*|fiberDet e|)) * e a i := by
  rw [volumeFiberBracket, (volume_coframe_hasVariation e (singleComponent a i) he).deriv,
    fiberPair_single]; ring

theorem volumeFiberBracket_pos (κ γ : ℝ) (e : FiberForm) (he : 0 < fiberDet e) (a i : Coord) :
    volumeFiberBracket κ γ (fiberFlux e) a i = κ*γ/2 * e a i := by
  rw [volumeFiberBracket_coframe κ γ e he.ne', abs_of_pos he]
  field_simp

#print axioms volume_coframe_hasVariation
#print axioms volumeFiberBracket_coframe
#print axioms volumeFiberBracket_pos
end
end LQG.Canonical
