import LQG.Canonical.HLLActualVolumeLinearGrowth
import LQG.Kinematics.RepairALMicroscopicTotalRay

/-! Original raw nested AL volume commutator in the Lorentzian QSD
word. On the exact original magnetic blocks use the actual Q and
its actual spectral volume V, the two raw cubic insertion bounds,
and genuine fixed holonomy/curvature factors. The proof supplies
the nested cancellation and the true inner K norm and outer product
growth, not arithmetic exponent certificates alone. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay.RawGrowth
open LQG.Canonical.HLLActualCubicGrowth LQG.Canonical.HLLActualFluxNorm
open LQG.Canonical.HLLGaplessVolumeCommutator
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.FluxTetrahedron
open Matrix ContinuousLinearMap
open scoped Matrix
set_option maxHeartbeats 450000

section Algebra
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem nested_cancel (Q V:K→L[ℂ]K) (q v:H→L[ℂ]H) (X:H→L[ℂ]K)
    (h:Q*V=V*Q) (h':q*v=v*q) :
    delta (delta X V v) Q q=delta (delta X Q q) V v := by
  ext z
  have he (x:K) : Q (V x)=V (Q x) := congrArg (fun T:K→L[ℂ]K=>T x) h
  have he' (x:H) : q (v x)=v (q x) := congrArg (fun T:H→L[ℂ]H=>T x) h'
  change Q (V (X z)-X (v z))-(V (X (q z))-X (v (q z))) =
    V (Q (X z)-X (q z))-(Q (X (v z))-X (q (v z)))
  rw [map_sub,map_sub,he,he']
  abel

theorem left_outer_delta (Q:K→L[ℂ]K) (q:H→L[ℂ]H)
    (F:K→L[ℂ]K) (Y:H→L[ℂ]K) :
    delta (F.comp Y) Q q=(Q*F-F*Q).comp Y+F.comp (delta Y Q q) := by
  ext x
  change Q (F (Y x))-F (Y (q x)) = (Q (F (Y x))-F (Q (Y x)))+F (Q (Y x)-Y (q x))
  rw [map_sub]
  abel

end Algebra

variable {E F:Type} [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F]

def magQ (n:E→ℕ) (T:E→V) : magnetic n→L[ℂ]magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (actualQ n T)
def magV (κ:ℝ) (n:E→ℕ) (T:E→V) : magnetic n→L[ℂ]magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ n T)

theorem actual_volume_commutes (κ:ℝ) (n:E→ℕ) (T:E→V) :
    magQ n T*magV κ n T=magV κ n T*magQ n T := by
  unfold magQ magV Vop
  rw [← map_mul,← map_mul]
  rw [((Commute.refl (actualQ n T)).cfc_real (shape κ)).eq]

/-- A single genuine Euclidean ordered product retains the actual
rectangular volume difference, with no smooth substitute. -/
def rawEuclidean (κ:ℝ) (n:E→ℕ) (m:F→ℕ) (T:E→V) (S:F→V)
    (X:magnetic m→L[ℂ]magnetic n) (G:magnetic n→L[ℂ]magnetic n) :
    magnetic m→L[ℂ]magnetic n :=
  G.comp (delta X (magV κ n T) (magV κ m S))

/-- Inner K in the same original ordinary QSD word, without a
positive-volume restriction. The exact definitions act on the
input/output physical magnetic blocks. -/
def rawK (κ:ℝ) (n:E→ℕ) (m:F→ℕ) (T:E→V) (S:F→V)
    (X:magnetic m→L[ℂ]magnetic n) (G:magnetic n→L[ℂ]magnetic n) :
    magnetic m→L[ℂ]magnetic n :=
  delta (rawEuclidean κ n m T S X G) (magV κ n T) (magV κ m S)

/-- Exact improved nested raw estimate. Individual true insertion
bounds dJ² and d₂J⁴ are on the original cubic, not on an assumed K,
Euclidean or Lorentzian output. -/
theorem actual_inner_K_growth (κ c:ℝ) (hc:0≤c) (spectral:FiniteHermitianIntegral κ c)
    (n:E→ℕ) (m:F→ℕ) (T:E→V) (S:F→V)
    (X:magnetic m→L[ℂ]magnetic n) (G:magnetic n→L[ℂ]magnetic n)
    (J x d d₂ g f:ℝ) (hJ:0≤J) (hx:0≤x) (hd:0≤d) (hd₂:0≤d₂)
    (hg:0≤g) (hf:0≤f) (hX:‖X‖≤x) (hG:‖G‖≤g)
    (hQX:‖delta X (magQ n T) (magQ m S)‖≤d*J^2)
    (hQQX:‖delta (delta X (magQ n T) (magQ m S)) (magQ n T) (magQ m S)‖≤d₂*J^4)
    (hQG:‖magQ n T*G-G*magQ n T‖≤f*J^2) :
    let A:=6*c*Real.sqrt (x*d)
    let B:=6*c*Real.sqrt (d*d₂)
    ‖rawK κ n m T S X G‖≤6*c*Real.sqrt ((g*A)*(f*A+g*B))*J^2 := by
  let Q:=magQ n T
  let q:=magQ m S
  let V₁:=magV κ n T
  let V₀:=magV κ m S
  let Y:=delta X Q q
  let Z:=delta X V₁ V₀
  let A:=6*c*Real.sqrt (x*d)
  let B:=6*c*Real.sqrt (d*d₂)
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hZ : ‖Z‖≤A*J := by
    have hh := actual_AL_rectangular κ c hc spectral n m T S X
    change ‖Z‖≤6*c*Real.sqrt (‖X‖*‖Y‖) at hh
    calc
      _≤6*c*Real.sqrt (x*(d*J^2)) := hh.trans (by gcongr)
      _=_ := by
        unfold A
        rw [show x*(d*J^2)=x*d*J^2 by ring,Real.sqrt_mul (mul_nonneg hx hd),Real.sqrt_sq hJ]
        ring
  have hδZ : ‖delta Z Q q‖≤B*J^3 := by
    have hcancel : delta Z Q q=delta Y V₁ V₀ :=
      nested_cancel Q V₁ q V₀ X (actual_volume_commutes κ n T) (actual_volume_commutes κ m S)
    rw [hcancel]
    have hh := actual_AL_rectangular κ c hc spectral n m T S Y
    change ‖delta Y V₁ V₀‖≤6*c*Real.sqrt (‖Y‖*‖delta Y Q q‖) at hh
    calc
      _≤6*c*Real.sqrt (d*J^2*(d₂*J^4)) := hh.trans (by gcongr)
      _=_ := by
        unfold B
        rw [show d*J^2*(d₂*J^4)=d*d₂*(J^3)^2 by ring,Real.sqrt_mul (mul_nonneg hd hd₂),
          Real.sqrt_sq (pow_nonneg hJ _)]
        ring
  let e:=rawEuclidean κ n m T S X G
  have he : ‖e‖≤g*A*J := by
    change ‖G.comp Z‖≤_
    exact (opNorm_comp_le _ _).trans (by rw [mul_assoc]; gcongr)
  have hδe : ‖delta e Q q‖≤(f*A+g*B)*J^3 := by
    change ‖delta (G.comp Z) Q q‖≤_
    rw [left_outer_delta]
    calc
      _≤‖(Q*G-G*Q).comp Z‖+‖G.comp (delta Z Q q)‖ := norm_add_le _ _
      _≤‖Q*G-G*Q‖*‖Z‖+‖G‖*‖delta Z Q q‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _≤f*J^2*(A*J)+g*(B*J^3) := by gcongr
      _=_ := by ring
  have hh := actual_AL_rectangular κ c hc spectral n m T S e
  change ‖delta e V₁ V₀‖≤6*c*Real.sqrt (‖e‖*‖delta e Q q‖) at hh
  change ‖delta e V₁ V₀‖≤_
  calc
    _≤6*c*Real.sqrt (g*A*J*((f*A+g*B)*J^3)) := hh.trans (by gcongr)
    _=_ := by
      rw [show g*A*J*((f*A+g*B)*J^3)=(g*A)*(f*A+g*B)*(J^2)^2 by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_sq (pow_nonneg hJ _)]
      ring


section Outer
variable {H₀ H₁ H₂ H₃:Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- The actual chronological Lorentzian local product has two outer K
differences and one outer V difference. Each map retains its original
rectangular input and output space. -/
def rawTWord (K₁:H₁→L[ℂ]H₁) (K₂:H₂→L[ℂ]H₂) (K₃:H₃→L[ℂ]H₃)
    (V₀:H₀→L[ℂ]H₀) (V₁:H₁→L[ℂ]H₁)
    (X₁:H₀→L[ℂ]H₁) (X₂:H₁→L[ℂ]H₂) (X₃:H₂→L[ℂ]H₃) : H₀→L[ℂ]H₃ :=
  (delta X₃ K₃ K₂).comp ((delta X₂ K₂ K₁).comp (delta X₁ V₁ V₀))

theorem actual_rawTWord_growth (K₁:H₁→L[ℂ]H₁) (K₂:H₂→L[ℂ]H₂) (K₃:H₃→L[ℂ]H₃)
    (V₀:H₀→L[ℂ]H₀) (V₁:H₁→L[ℂ]H₁)
    (X₁:H₀→L[ℂ]H₁) (X₂:H₁→L[ℂ]H₂) (X₃:H₂→L[ℂ]H₃)
    (J C d x:ℝ) (hJ:0≤J) (hC:0≤C) (hd:0≤d) (hx:0≤x)
    (hK₁:‖K₁‖≤C*J^2) (hK₂:‖K₂‖≤C*J^2) (hK₃:‖K₃‖≤C*J^2)
    (hX₂:‖X₂‖≤x) (hX₃:‖X₃‖≤x) (hV:‖delta X₁ V₁ V₀‖≤d*J) :
    ‖rawTWord K₁ K₂ K₃ V₀ V₁ X₁ X₂ X₃‖≤4*C^2*x^2*d*J^5 := by
  have h₂ : ‖delta X₂ K₂ K₁‖≤2*C*x*J^2 := by
    unfold delta
    calc
      _≤‖K₂.comp X₂‖+‖X₂.comp K₁‖ := norm_sub_le _ _
      _≤‖K₂‖*‖X₂‖+‖X₂‖*‖K₁‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _≤C*J^2*x+x*(C*J^2) := by gcongr
      _=_ := by ring
  have h₃ : ‖delta X₃ K₃ K₂‖≤2*C*x*J^2 := by
    unfold delta
    calc
      _≤‖K₃.comp X₃‖+‖X₃.comp K₂‖ := norm_sub_le _ _
      _≤‖K₃‖*‖X₃‖+‖X₃‖*‖K₂‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _≤C*J^2*x+x*(C*J^2) := by gcongr
      _=_ := by ring
  unfold rawTWord
  calc
    _≤‖delta X₃ K₃ K₂‖*‖(delta X₂ K₂ K₁).comp (delta X₁ V₁ V₀)‖ := opNorm_comp_le _ _
    _≤(2*C*x*J^2)*(‖delta X₂ K₂ K₁‖*‖delta X₁ V₁ V₀‖) := by
      exact mul_le_mul h₃ (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
    _≤(2*C*x*J^2)*((2*C*x*J^2)*(d*J)) := by gcongr
    _=_ := by ring
end Outer
#print axioms actual_rawTWord_growth

#print axioms actual_volume_commutes
#print axioms nested_cancel
#print axioms actual_inner_K_growth
end LQG.Kinematics.ALFourRay.RawGrowth
