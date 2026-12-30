import LQG.Kinematics.RepairALStarVolumeHilbert
import LQG.Geometry.HLLActualGramMeasurement

/-! Actual spectral collars in the full outgoing-star Haar space used
by the CP18 original HLL regular-shell/microlocal argument. The
diagonal basis is the proved actual Q/AL-volume basis, not an assumed
abstract model. -/
namespace LQG.Geometry.HLLActualRegularCollar
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.ALStarVolume LQG.Kinematics.Diagonal
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open scoped LinearPMap InnerProductSpace
noncomputable section

section Diagonal
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H)

theorem bounded_domain (w : ι→ℝ) (B : ℝ) (hb : ∀ i, |w i|≤B) (ψ : H) :
    ψ∈(op b w).domain := by
  rw [weighted_domain]
  have h := ((B:ℂ) • b.repr ψ).memℓp'
  apply h.mono'
  intro i
  change ‖(w i:ℂ)*b.repr ψ i‖≤‖(B:ℂ)*b.repr ψ i‖
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right ((hb i).trans (Real.le_norm_self _)) (norm_nonneg _)

def boundedAction (w : ι→ℝ) (B : ℝ) (hb : ∀ i, |w i|≤B) (ψ : H) : H :=
  op b w ⟨ψ,bounded_domain b w B hb ψ⟩

theorem boundedAction_coeff (w : ι→ℝ) (B : ℝ) (hb : ∀ i, |w i|≤B) (ψ : H) (i : ι) :
    b.repr (boundedAction b w B hb ψ) i=(w i:ℂ)*b.repr ψ i := by
  simp only [boundedAction,b.repr_apply_apply]
  exact coefficients b w ⟨ψ,bounded_domain b w B hb ψ⟩ i

theorem boundedAction_norm (w : ι→ℝ) (B : ℝ) (hb : ∀ i, |w i|≤B) (hB : 0≤B) (ψ : H) :
    ‖boundedAction b w B hb ψ‖≤B*‖ψ‖ := by
  rw [← b.repr.norm_map (boundedAction b w B hb ψ),← b.repr.norm_map ψ]
  calc
    _ ≤ ‖(B:ℂ) • b.repr ψ‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      rw [boundedAction_coeff]
      change ‖(w i:ℂ)*b.repr ψ i‖≤‖(B:ℂ)*b.repr ψ i‖
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
    _ = _ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hB]

end Diagonal

variable (E : Type) [Fintype E] [LinearOrder E]
variable (T : E→LQG.Geometry.FluxTetrahedron.V)

/-- The true elliptic spin weight in the note, with physical spin
j = twiceJ/2, not a guessed high-spin parameter. -/
def spinWeight (s : Index E) : ℝ :=
  Real.sqrt (1+∑ e,((s.1 e:ℝ)/2)*((s.1 e:ℝ)/2+1))
def qEigen (s : Index E) : ℝ := (herm s.1 T).eigenvalues s.2.2
def regularSet (L a : ℝ) (s : Index E) : Prop :=
  L≤spinWeight E s ∧ spinWeight E s<2*L ∧ a*L^3≤|qEigen E T s|
def regularWeight (L a : ℝ) (s : Index E) : ℝ :=
  by classical exact if regularSet E T L a s then 1 else 0
theorem regular_bound (L a : ℝ) (s : Index E) : |regularWeight E T L a s|≤1 := by
  classical
  unfold regularWeight; split_ifs <;> norm_num

def regularProjection (L a : ℝ) (ψ : Space E) : Space E :=
  boundedAction (volumeBasis E T) (regularWeight E T L a) 1 (regular_bound E T L a) ψ

theorem regularProjection_coeff (L a : ℝ) (ψ : Space E) (s : Index E) :
    (volumeBasis E T).repr (regularProjection E T L a ψ) s =
      (regularWeight E T L a s:ℂ)*(volumeBasis E T).repr ψ s :=
  boundedAction_coeff _ _ _ _ _ _

theorem regularProjection_idempotent (L a : ℝ) (ψ : Space E) :
    regularProjection E T L a (regularProjection E T L a ψ)=regularProjection E T L a ψ := by
  apply (volumeBasis E T).repr.injective
  ext s
  classical
  simp only [regularProjection_coeff,regularWeight]
  split_ifs <;> simp

theorem regularProjection_contract (L a : ℝ) (ψ : Space E) :
    ‖regularProjection E T L a ψ‖≤‖ψ‖ := by
  simpa [regularProjection] using boundedAction_norm (volumeBasis E T)
    (regularWeight E T L a) 1 (regular_bound E T L a) (by norm_num) ψ

/-- Actual normalized smooth proxy of the physical original volume.
The scalar mother is a chosen smooth function f matching sqrt|·|
on the genuine noncollapsed spectral collar. -/
def proxyWeight (κ L : ℝ) (f : ℝ→ℝ) (s : Index E) : ℝ :=
  Real.sqrt (κ^3*L^3/8)*f (qEigen E T s/L^3)
theorem proxy_bound (κ L M : ℝ) (f : ℝ→ℝ) (hf : ∀ x,|f x|≤M) (s : Index E) :
    |proxyWeight E T κ L f s|≤Real.sqrt (κ^3*L^3/8)*M := by
  unfold proxyWeight
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf _) (Real.sqrt_nonneg _)

theorem proxy_matches_regular (κ L a : ℝ) (hκ : 0≤κ) (hL : 0<L) (f : ℝ→ℝ)
    (hf : ∀ x, a≤|x| → f x=Real.sqrt |x|)
    (s : Index E) (hs : regularSet E T L a s) :
    proxyWeight E T κ L f s=weights E T κ s := by
  have hp : 0<L^3 := by positivity
  have hq : a≤|qEigen E T s/L^3| := by
    rw [abs_div,abs_of_pos hp]
    exact (le_div_iff₀ hp).2 hs.2.2
  unfold proxyWeight weights shape
  rw [hf _ hq,← Real.sqrt_mul (by positivity : 0≤κ^3*L^3/8)]
  congr 1
  rw [abs_div,abs_of_pos hp]
  change κ^3*L^3/8*(|qEigen E T s|/L^3)=κ^3*|qEigen E T s|/8
  field_simp [hL.ne']

def proxy (κ L M : ℝ) (f : ℝ→ℝ) (hf : ∀ x,|f x|≤M) (ψ : Space E) : Space E :=
  boundedAction (volumeBasis E T) (proxyWeight E T κ L f) _ (proxy_bound E T κ L M f hf) ψ

/-- Exact original full-space volume/regular-proxy equality on the
actual spectral collar. This is a domain-and-action graph theorem,
not a finite matrix substitution by a hypothesized eigenbasis. -/
theorem actual_volume_proxy_graph (κ L a M : ℝ) (hκ : 0≤κ) (hL : 0<L)
    (f : ℝ→ℝ) (hf : ∀ x,|f x|≤M)
    (hmatch : ∀ x,a≤|x| → f x=Real.sqrt |x|)
    (ψ : Space E) :
    (regularProjection E T L a ψ,proxy E T κ L M f hf (regularProjection E T L a ψ))
      ∈ (volumeOp E T κ).graph := by
  have hM : Matches (volumeBasis E T) (weights E T κ)
    (regularProjection E T L a ψ) (proxy E T κ L M f hf (regularProjection E T L a ψ)) := by
    intro s
    rw [← (volumeBasis E T).repr_apply_apply,← (volumeBasis E T).repr_apply_apply]
    unfold proxy
    rw [boundedAction_coeff,regularProjection_coeff]
    classical
    unfold regularWeight
    split_ifs with hs
    · rw [proxy_matches_regular E T κ L a hκ hL f hmatch s hs]
    · simp
  rw [LinearPMap.mem_graph_iff]
  refine ⟨⟨_,⟨_,hM⟩⟩,rfl,?_⟩
  exact unique _ _ (coefficients _ _ _) hM


/-- Actual loss from replacing the original full Haar AL volume by
its smooth proxy is paid solely by the escaped true spectral collar.
B is the actual finite expanded spin-shell volume bound (from the
original spin-growth result). No assumption that holonomies preserve
the shape projection is made. -/
theorem actual_volume_proxy_spill (κ L a M B : ℝ) (hκ : 0≤κ) (hL : 0<L)
    (hM : 0≤M) (hB : 0≤B) (f : ℝ→ℝ) (hf : ∀ x,|f x|≤M)
    (hmatch : ∀ x,a≤|x| → f x=Real.sqrt |x|)
    (ψ : (volumeOp E T κ).domain)
    (hcap : ∀ s, (volumeBasis E T).repr ψ.val s≠0 → |weights E T κ s|≤B) :
    ‖volumeOp E T κ ψ-proxy E T κ L M f hf ψ.val‖≤
      (B+Real.sqrt (κ^3*L^3/8)*M)*‖ψ.val-regularProjection E T L a ψ.val‖ := by
  let b := volumeBasis E T
  let C := B+Real.sqrt (κ^3*L^3/8)*M
  have hC : 0≤C := by dsimp [C]; positivity
  change ‖volumeOp E T κ ψ-proxy E T κ L M f hf ψ.val‖≤C*_
  rw [← b.repr.norm_map (volumeOp E T κ ψ-proxy E T κ L M f hf ψ.val),
    ← b.repr.norm_map (ψ.val-regularProjection E T L a ψ.val)]
  calc
    _ ≤ ‖(C:ℂ) • b.repr (ψ.val-regularProjection E T L a ψ.val)‖ := by
      apply lp.norm_mono (by norm_num)
      intro s
      have hV : b.repr (volumeOp E T κ ψ) s = (weights E T κ s:ℂ)*b.repr ψ.val s := by
        simp only [b,HilbertBasis.repr_apply_apply]
        exact coefficients (volumeBasis E T) (weights E T κ) ψ s
      have hP : b.repr (proxy E T κ L M f hf ψ.val) s =
          (proxyWeight E T κ L f s:ℂ)*b.repr ψ.val s :=
        boundedAction_coeff _ _ _ _ _ _
      have hR := regularProjection_coeff E T L a ψ.val s
      rw [map_sub,map_sub]
      change ‖b.repr (volumeOp E T κ ψ) s-b.repr (proxy E T κ L M f hf ψ.val) s‖≤
        ‖(C:ℂ)*(b.repr ψ.val s-b.repr (regularProjection E T L a ψ.val) s)‖
      rw [hV,hP,hR]
      classical
      unfold regularWeight
      split_ifs with hs
      · rw [proxy_matches_regular E T κ L a hκ hL f hmatch s hs]
        simp
        positivity
      · simp only [Complex.ofReal_zero,zero_mul,sub_zero,← sub_mul,
          ← Complex.ofReal_sub,norm_mul,Complex.norm_real]
        by_cases hzero : b.repr ψ.val s=0
        · simp [hzero]
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [Real.norm_eq_abs,Real.norm_of_nonneg hC]
          exact (abs_sub _ _).trans (add_le_add (hcap s hzero) (proxy_bound E T κ L M f hf s))
    _ = _ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hC]

#print axioms actual_volume_proxy_spill

#print axioms regularProjection_idempotent
#print axioms regularProjection_contract
#print axioms proxy_matches_regular
#print axioms actual_volume_proxy_graph
end
end LQG.Geometry.HLLActualRegularCollar
