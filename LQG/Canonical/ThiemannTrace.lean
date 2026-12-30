import LQG.Canonical.LegendrePotential
import LQG.Canonical.Integrated

/-! # The Euclidean Hamiltonian–volume bracket actually generates trace K on the chart
We vary the curvature of A along the actual volume Hamiltonian vector field with
densitized triad fixed. The t-linear coefficient yields {H_E[1],V}=γ²∫E·K in
our conventions. This part takes an oriented positive nondegenerate coframe;
no equations of motion and no Gauss/symmetric K are needed. See Thiemann,
Class. Quant. Grav. 15 (1998) 839, https://arxiv.org/abs/gr-qc/9606089 .
-/
namespace LQG.Canonical
open Matrix MeasureTheory
noncomputable section

def triadAt (e : Form1) (x : V3) : FiberForm := fiberFlux (fun i => e i x)
def euclidDensity (κ : ℝ) (e A : Form1) (x : V3) :=
  triadContract (triadAt e x) (curvature A x) / (2*κ*fiberVolume (triadAt e x))

def traceK (e K : Form1) (x : V3) := fiberPair (triadAt e x) (fun i => K i x)

def volFlow (κ γ : ℝ) (e : Form1) : Form1 :=
  fun a x i => volumeFiberBracket κ γ (triadAt e x) a i

theorem volFlow_positive (κ γ : ℝ) (e : Form1) (hD : ∀ y, 0 < fiberDet (fun i => e i y)) :
    volFlow κ γ e = fun a y => (κ*γ/2) • e a y := by
  funext a y i
  exact volumeFiberBracket_pos κ γ _ (hD y) a i

theorem chartRegular_connection (Γ K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) : ChartRegular (connection Γ K γ) x :=
  fun i j k => (hΓ i j k).fun_add ((hK i j k).const_mul γ)

private theorem mixed_torsion (Γ K e : Form1) (x : V3) (γ : ℝ)
    (hT : ∀ i j, covCurl Γ e x i j=0) (i j : Coord) :
    covCurl (connection Γ K γ) e x i j=γ • (K i x ⨯₃ e j x - K j x ⨯₃ e i x) := by
  have h := hT i j
  simp only [covCurl,covDerivative,connection,LinearMap.add_apply,map_add,LinearMap.smul_apply,
    map_smul,smul_sub] at h ⊢
  linear_combination (norm := abel) h

private theorem coframe_bidual (p : FiberForm) (hn : fiberDet p≠0) (i j : Coord) :
    fiberFlux p i ⬝ᵥ p j = if i=j then fiberDet p else 0 := by
  have d := dual_pair p hn i j
  simp only [dualFrame,smul_dotProduct,smul_eq_mul] at d
  split_ifs at d ⊢ <;> field_simp [hn] at d <;> linarith

/-- This contraction is not restricted to diagonal K or homogeneous fields. -/
theorem traceK_contraction (Γ e K : Form1) (x : V3) (γ : ℝ)
    (hn : fiberDet (fun i => e i x) ≠ 0) (hT : ∀ i j, covCurl Γ e x i j=0) :
    triadContract (triadAt e x) (covCurl (connection Γ K γ) e x) =
      4*γ*fiberDet (fun i => e i x)*traceK e K x := by
  let p : FiberForm := fun i => e i x
  have eq (i j : Coord) : triadAt e x i ⬝ᵥ e j x =
      if i=j then fiberDet p else 0 := coframe_bidual _ hn i j
  simp only [triadContract, mixed_torsion Γ K e x γ hT, dotProduct_smul, smul_eq_mul,
    dotProduct_sub,cross_dot_cross,eq,traceK,fiberPair,Fin.sum_univ_three]
  norm_num
  change _ = 4*γ*fiberDet p*_
  ring

def linearEuclid (κ : ℝ) (e A u : Form1) (x : V3) : ℝ :=
  triadContract (triadAt e x) (covCurl A u x)/(2*κ*fiberVolume (triadAt e x))
def quadEuclid (κ : ℝ) (e u : Form1) (x : V3) : ℝ :=
  triadContract (triadAt e x) (fun i j => u i x ⨯₃ u j x)/(2*κ*fiberVolume (triadAt e x))

theorem euclid_polynomial (κ t : ℝ) (e A u : Form1) (x : V3)
    (hA : ChartRegular A x) (hu : ChartRegular u x) :
    euclidDensity κ e (connection A u t) x = euclidDensity κ e A x +
      t*linearEuclid κ e A u x+t^2*quadEuclid κ e u x := by
  simp only [euclidDensity,linearEuclid,quadEuclid,triadContract,barbero_curvature A u x t hA hu,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem euclid_volume_polynomial (κ γ t : ℝ) (Γ e K : Form1) (x : V3) (hκ : κ≠0)
    (hD : ∀ y, 0 < fiberDet (fun i => e i y)) (hT : ∀ i j, covCurl Γ e x i j=0)
    (he : ChartRegular e x) (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) :
    let A := connection Γ K γ
    euclidDensity κ e (connection A (volFlow κ γ e) t) x = euclidDensity κ e A x +
      t*(γ^2 * traceK e K x) + t^2*((κ*γ/2)^2*quadEuclid κ e e x) := by
  let A := connection Γ K γ
  let c := κ*γ/2
  have ha := chartRegular_connection Γ K x γ hΓ hK
  have shift :
      connection A (volFlow κ γ e) t=connection A e (t*c) := by
    rw [volFlow_positive _ _ _ hD]
    funext a y
    simp only [connection, smul_smul,c]
  have coeff : c*linearEuclid κ e A e x=γ^2*traceK e K x := by
    unfold linearEuclid
    rw [traceK_contraction Γ e K x γ (hD x).ne' hT,
       show fiberVolume (triadAt e x) = fiberDet (fun i => e i x) by
         rw [triadAt,volume_cofactor,abs_of_pos (hD x)]]
    dsimp [c]
    field_simp [hκ,(hD x).ne']; ring
  change euclidDensity κ e (connection A (volFlow κ γ e) t) x = _
  rw [shift,euclid_polynomial κ (t*c) e A e x ha he]
  change _ = euclidDensity κ e A x + t*(γ^2*traceK e K x)+t^2*(c^2*quadEuclid κ e e x)
  linear_combination (norm := ring) t*coeff

theorem euclid_volume_rate (κ γ : ℝ) (Γ e K : Form1) (x : V3) (hκ : κ≠0)
    (hD : ∀ y, 0 < fiberDet (fun i => e i y)) (hT : ∀ i j, covCurl Γ e x i j=0)
    (he : ChartRegular e x) (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) :
    HasDerivAt (fun t => euclidDensity κ e
      (connection (connection Γ K γ) (volFlow κ γ e) t) x) (γ^2*traceK e K x) 0 := by
  simp_rw [euclid_volume_polynomial κ γ _ Γ e K x hκ hD hT he hΓ hK]
  simpa using (((hasDerivAt_const (0:ℝ) (euclidDensity κ e (connection Γ K γ) x)).fun_add
     ((hasDerivAt_id' (0:ℝ)).mul_const (γ^2*traceK e K x))).fun_add
     ((hasDerivAt_pow 2 (0:ℝ)).mul_const ((κ*γ/2)^2*quadEuclid κ e e x)))

#print axioms traceK_contraction
#print axioms euclid_volume_rate
end
end LQG.Canonical
