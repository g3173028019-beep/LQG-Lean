import LQG.Canonical.HLLActualHaarHolonomyWord

/-! Physical reversal of an edge in the true SU(2) Peter–Weyl space.
Use the actual symmetric-power representation and the SU(2)
pseudoreality intertwiner, not an abstract inversion permutation of
magnetic labels. -/
namespace LQG.Canonical.HLLActualSpinReorientation
open Set MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLActualGaussSpinCore
open LQG.Canonical.HLLActualHaarHolonomyWord
open Lightlike.SU2
noncomputable section
attribute [local instance] Classical.decEq

def Jmat : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]

def Jsu : SU2 := ⟨Jmat,by
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Jmat,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Matrix.one_apply]
  · simp [Jmat,Matrix.det_fin_two]⟩

theorem Jinv_entry (i j : Fin 2) : ((Jsu⁻¹ : SU2).val) i j = -Jmat i j := by
  change star (Jmat j i) = _
  fin_cases i <;> fin_cases j <;> simp [Jmat]

/-- The actual compact fundamental representation has its invariant
alternating tensor. No reality of the physical SU(2) entries assumed. -/
theorem fund_pseudoreal (g : SU2) :
    g.val.map (starRingEnd ℂ) = (Jsu*g*Jsu⁻¹).val := by
  let G := g.val
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![G 1 1,-G 0 1;-G 1 0,G 0 0]
  have detG : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
    simpa only [Matrix.det_fin_two] using h
  have hG : G * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring_nf at * <;> assumption
  have hL : star G * G = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hH : H = star G := by
    calc
      H = (star G * G)*H := by rw [hL,one_mul]
      _ = star G := by rw [mul_assoc,hG,mul_one]
  have hC (i j : Fin 2) : star (G i j) = H j i := by
    rw [hH]
    rfl
  ext i j
  change star (G i j) = ((Jmat*G)*(Jsu⁻¹ : SU2).val) i j
  rw [hC]
  fin_cases i <;> fin_cases j <;>
    simp [Jmat,H,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Jinv_entry]

private theorem emb_real (n : ℕ) :
    (emb n).map (starRingEnd ℂ) = emb n := by
  ext s k
  change star (emb n s k) = emb n s k
  simp only [emb_apply]
  split_ifs <;> simp [star_nrm]

private theorem embAdj_real (n : ℕ) :
    ((emb n)ᴴ).map (starRingEnd ℂ) = (emb n)ᴴ := by
  ext i j
  simp only [Matrix.map_apply,Matrix.conjTranspose_apply]
  have hh := congrArg (fun M : Matrix (Str n) (Fin (n+1)) ℂ => M j i) (emb_real n)
  change star (emb n j i) = emb n j i at hh
  change star (star (emb n j i)) = star (emb n j i)
  rw [star_star,hh]

private theorem kron_conj (n : ℕ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron n a).map (starRingEnd ℂ) = kron n (a.map (starRingEnd ℂ)) := by
  ext i j
  simp [Matrix.map_apply,kron_apply,map_prod]

theorem spinMat_conj (n : ℕ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinMat n a).map (starRingEnd ℂ) = spinMat n (a.map (starRingEnd ℂ)) := by
  simp only [spinMat, Matrix.map_mul]
  rw [embAdj_real,emb_real,kron_conj]

theorem D_pseudoreal (n : ℕ) (g : SU2) :
    (D n g).map (starRingEnd ℂ) = D n (Jsu*g*Jsu⁻¹) := by
  change (spinMat n g.val).map (starRingEnd ℂ) = spinMat n (Jsu*g*Jsu⁻¹).val
  rw [spinMat_conj,fund_pseudoreal]

/-- Exact reversed input coefficient as a finite linear combination
of the same actual spin block. -/
theorem reversed_D (n : ℕ) (g : SU2) (i j : I n) :
    D n g⁻¹ i j = ∑ a : I n, ∑ b : I n,
      (D n Jsu j a * D n Jsu⁻¹ b i) * D n g a b := by
  rw [Dinv,Matrix.conjTranspose_apply]
  have h := congrArg (fun M : Matrix (I n) (I n) ℂ => M j i) (D_pseudoreal n g)
  change star (D n g j i) = _ at h
  rw [h,Dmul,Dmul,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

variable {E : Type*} [Fintype E]
def reorient (r : E → Bool) (a : E → SU2) (e : E) :=
  if r e then (a e)⁻¹ else a e

theorem reorient_measure (r : E → Bool) :
    MeasurePreserving (reorient r) (graphHaar E) (graphHaar E) := by
  change MeasurePreserving (fun a : E → SU2 => fun e => if r e then (a e)⁻¹ else a e)
    (Measure.pi fun _ : E => H) (Measure.pi fun _ : E => H)
  refine measurePreserving_pi (fun _ : E => H) (fun _ : E => H) (f := fun e (a : SU2) => if r e then a⁻¹ else a) ?_
  intro e
  cases he : r e
  · change MeasurePreserving (id : SU2 → SU2) H H
    exact MeasurePreserving.id H
  · simpa [he] using reverse_haar

def coeff (r : E → Bool) {n : E → ℕ} (p q : Indices n) (e : E) : ℂ :=
  if r e then D (n e) Jsu (p e).2 (q e).1 * D (n e) Jsu⁻¹ (q e).2 (p e).1
  else if p e=q e then 1 else 0

theorem reorient_expand (r : E → Bool) {n : E → ℕ} (p : Indices n) (a : E → SU2) :
    net n p (reorient r a) = ∑ q : Indices n, (∏ e, coeff r p q e)*net n q a := by
  change (∏ e, D (n e) (reorient r a e) (p e).1 (p e).2) = _
  have one (e : E) : D (n e) (reorient r a e) (p e).1 (p e).2 =
      ∑ q : I (n e) × I (n e), (if r e then D (n e) Jsu (p e).2 q.1 *
        D (n e) Jsu⁻¹ q.2 (p e).1 else if p e=q then 1 else 0)* D (n e) (a e) q.1 q.2 := by
    by_cases hr : r e
    · simp only [reorient,hr,if_true,Fintype.sum_prod_type]
      exact reversed_D _ _ _ _
    · simp [reorient,hr]
  simp_rw [one]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.prod_mul_distrib]
  rfl

/-- The Haar pullback by actual edge inversions is a unitary
reparametrization of the pre-Gauss graph, and it preserves the normalized
finite-spin span thanks to the physical same-spin expansion above. -/
def reoC (r : E → Bool) : C(E → SU2,E → SU2) :=
  ⟨reorient r,by
    apply continuous_pi
    intro e
    by_cases he : r e
    · have hc : Continuous (fun a : E → SU2 => a e) := continuous_apply e
      simpa [reorient,he] using hc.inv
    · have hc : Continuous (fun a : E → SU2 => a e) := continuous_apply e
      simpa [reorient,he] using hc⟩

def reoL2 (r : E → Bool) : Space E →ₗᵢ[ℂ] Space E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (reorient_measure r)

theorem reoL2_embed (r : E → Bool) (f : C(E → SU2,ℂ)) :
    reoL2 r (embed f) = embed (f.comp (reoC r)) := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving (embed f) (reorient_measure r)
  have A := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) f
  have B := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (f.comp (reoC r))
  exact h.trans (((reorient_measure r).quasiMeasurePreserving.ae_eq_comp A).trans B.symm)

theorem reo_mode_expansion (r : E → Bool) (n : E → ℕ) (p : Indices n) :
    reoL2 r (mode n p) = ∑ q : Indices n, (∏ e, coeff r p q e) • mode n q := by
  let c : ℂ := (Real.sqrt (∏ e, ((n e : ℝ)+1)) : ℝ)
  have hmode (q : Indices n) : mode n q = c • embed (net n q) := rfl
  simp_rw [hmode,map_smul,reoL2_embed]
  have hh : (net n p).comp (reoC r) = ∑ q : Indices n, (∏ e, coeff r p q e) • net n q := by
    ext a
    change net n p (reorient r a) = _
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact reorient_expand r p a
  rw [hh,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun q _ => by rw [map_smul,smul_comm])

theorem reo_basis_mem (r : E → Bool) (s : E → Label) :
    reoL2 r (basis E s) ∈ preCore (E := E) := by
  rw [basis_apply]
  obtain ⟨n,p,hp⟩ := every_mode s
  rw [hp,reo_mode_expansion]
  exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨labels n q,by rw [basis_apply]; rfl⟩))

theorem reo_core_mem (r : E → Bool) (x : Space E) (hx : x ∈ preCore (E := E)) :
    reoL2 r x ∈ preCore (E := E) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s,rfl⟩ := h; exact reo_basis_mem r s
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def reoCore (r : E → Bool) : preCore (E:=E) →ₗᵢ[ℂ] preCore (E:=E) where
  toLinearMap := ((reoL2 r).toLinearMap.comp (preCore (E:=E)).subtype).codRestrict _
    (fun x => reo_core_mem r x.val x.property)
  norm_map' x := (reoL2 r).norm_map x.val

@[simp] theorem reoCore_value (r : E → Bool) (x : preCore (E:=E)) :
    (reoCore r x : Space E) = reoL2 r x.val := rfl

theorem reorient_involution (r : E → Bool) (a : E → SU2) :
    reorient r (reorient r a) = a := by
  funext e
  by_cases hr : r e <;> simp [reorient,hr]

theorem reoCore_involution (r : E → Bool) (x : preCore (E:=E)) :
    reoCore r (reoCore r x) = x := by
  apply Subtype.ext
  simp only [reoCore_value]
  obtain ⟨f,hf⟩ := continuous_representative x.val x.property
  rw [←hf,reoL2_embed,reoL2_embed]
  apply congrArg (embed (E := E))
  ext a
  change f (reorient r (reorient r a)) = f a
  rw [reorient_involution]

def reoEquiv (r : E → Bool) : preCore (E:=E) ≃ₗᵢ[ℂ] preCore (E:=E) where
  toLinearEquiv := LinearEquiv.ofLinearMap (reoCore r).toLinearMap (reoCore r).toLinearMap
    (by apply LinearMap.ext; intro x; exact reoCore_involution r x)
    (by apply LinearMap.ext; intro x; exact reoCore_involution r x)
  norm_map' := (reoCore r).norm_map

variable {V : Type*} [Fintype V]
def reoGraph (Γ : Graph V E) (r : E → Bool) : Graph V E :=
  ⟨fun e => if r e then Γ.target e else Γ.source e,
   fun e => if r e then Γ.source e else Γ.target e⟩

theorem reorient_gauge (Γ : Graph V E) (r : E → Bool) (g : V → SU2) (a : E → SU2) :
    reorient r (Γ.gauge g a) = (reoGraph Γ r).gauge g (reorient r a) := by
  funext e
  by_cases hr : r e <;> simp [reorient,reoGraph,Graph.gauge,hr,mul_assoc]

theorem reoCore_intertwine (Γ : Graph V E) (r : E → Bool) (g : V → SU2) (x : preCore (E:=E)) :
    gaugeCore Γ g (reoCore r x) = reoCore r (gaugeCore (reoGraph Γ r) g x) := by
  apply Subtype.ext
  simp only [gaugeCore_value,reoCore_value]
  obtain ⟨f,hf⟩ := continuous_representative x.val x.property
  rw [←hf,reoL2_embed,Γ.gaugeL2_embed,(reoGraph Γ r).gaugeL2_embed,reoL2_embed]
  apply congrArg (embed (E := E))
  ext a
  change f (reorient r (Γ.gauge g a)) = f ((reoGraph Γ r).gauge g (reorient r a))
  rw [reorient_gauge]


#print axioms fund_pseudoreal
#print axioms reversed_D
#print axioms reorient_expand
#print axioms reoEquiv
#print axioms reoCore_intertwine
end
end LQG.Canonical.HLLActualSpinReorientation
