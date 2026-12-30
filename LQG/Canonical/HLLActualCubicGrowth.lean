import LQG.Canonical.HLLActualFluxNorm
import LQG.Canonical.HLLGaplessVolumeCommutator

/-! Exact original oriented AL cubic polynomial: the actual six signed
products in every unordered triple, with a dimension-free quadratic
commutator bound. The proof retains both distinct input/output spin
blocks, including all singular-volume blocks. -/
namespace LQG.Canonical.HLLActualCubicGrowth
open Matrix ContinuousLinearMap
open scoped Matrix InnerProductSpace
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite
open HLLActualFluxNorm HLLGaplessVolumeCommutator
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def delta (X : H→L[ℂ] K) (A : K→L[ℂ] K) (B : H→L[ℂ] H) :=
  A.comp X-X.comp B

theorem delta_mul (X : H→L[ℂ] K) (A C : K→L[ℂ] K) (B D : H→L[ℂ] H) :
    delta X (A*C) (B*D) = A.comp (delta X C D)+(delta X A B).comp D := by
  ext x
  simp [delta,sub_apply,add_apply,map_sub] <;> abel

theorem delta_add (X : H→L[ℂ] K) (A C : K→L[ℂ] K) (B D : H→L[ℂ] H) :
    delta X (A+C) (B+D) = delta X A B+delta X C D := by
  ext x
  simp [delta,sub_apply,add_apply,map_add] <;> abel

theorem delta_sub (X : H→L[ℂ] K) (A C : K→L[ℂ] K) (B D : H→L[ℂ] H) :
    delta X (A-C) (B-D) = delta X A B-delta X C D := by
  ext x
  simp [delta,sub_apply,map_sub] <;> abel

theorem delta_smul (X : H→L[ℂ] K) (c : ℂ) (A : K→L[ℂ] K) (B : H→L[ℂ] H) :
    delta X (c•A) (c•B) = c•delta X A B := by
  ext x
  simp [delta,sub_apply,map_smul,smul_sub]

theorem delta_sum {I : Type*} (X : H→L[ℂ] K) (s : Finset I)
    (A : I→K→L[ℂ] K) (B : I→H→L[ℂ] H) :
    delta X (∑ i∈s,A i) (∑ i∈s,B i) = ∑ i∈s,delta X (A i) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | insert i s hi ih => simp [Finset.sum_insert hi,delta_add,ih]

theorem delta_mul3 (X : H→L[ℂ] K) (A C E : K→L[ℂ] K) (B D F : H→L[ℂ] H)
    (l d : ℝ) (hl : 0≤l) (hd : 0≤d)
    (hA : ‖A‖≤l) (hC : ‖C‖≤l) (hD : ‖D‖≤l) (hF : ‖F‖≤l)
    (ha : ‖delta X A B‖≤d) (hc : ‖delta X C D‖≤d) (he : ‖delta X E F‖≤d) :
    ‖delta X (A*C*E) (B*D*F)‖≤3*l^2*d := by
  have hAC : ‖A*C‖≤l*l := by
    exact (opNorm_comp_le A C).trans (mul_le_mul hA hC (norm_nonneg _) hl)
  have hCD : ‖delta X (A*C) (B*D)‖≤2*l*d := by
    rw [delta_mul]
    calc
      _≤‖A.comp (delta X C D)‖+‖(delta X A B).comp D‖ := norm_add_le _ _
      _≤‖A‖*‖delta X C D‖+‖delta X A B‖*‖D‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _≤l*d+d*l := by gcongr
      _=_ := by ring
  rw [delta_mul]
  calc
    _≤‖(A*C).comp (delta X E F)‖+‖(delta X (A*C) (B*D)).comp F‖ := norm_add_le _ _
    _≤‖A*C‖*‖delta X E F‖+‖delta X (A*C) (B*D)‖*‖F‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _≤l*l*d+2*l*d*l := by gcongr
    _=_ := by ring

variable {E : Type} [Fintype E] [LinearOrder E]

def Q (n : E→ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) : magnetic n→L[ℂ] magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n) (actualQ n T)

def term (n : E→ℕ) (t : Triple E) : magnetic n→L[ℂ] magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n) (grasp (geomLegs n) t)

theorem term_expand (n : E→ℕ) (t : Triple E) :
    term n t =
    flux n t.1 .x * flux n t.2.1 .y * flux n t.2.2 .z +
    flux n t.1 .y * flux n t.2.1 .z * flux n t.2.2 .x +
    flux n t.1 .z * flux n t.2.1 .x * flux n t.2.2 .y -
    flux n t.1 .x * flux n t.2.1 .z * flux n t.2.2 .y -
    flux n t.1 .z * flux n t.2.1 .y * flux n t.2.2 .x -
    flux n t.1 .y * flux n t.2.1 .x * flux n t.2.2 .z := by
  simp only [term,grasp,flux,map_add,map_sub,map_mul]

theorem Q_expand (n : E→ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V) :
    Q n T = ∑ t∈(triples (ι:=E)), ((orientation T t:ℝ):ℂ) • term n t := by
  simp only [Q,actualQ,raw,map_sum,map_smul,term]

theorem orientation_bound (T : E→LQG.Geometry.FluxTetrahedron.V) (t : Triple E) :
    ‖((orientation T t:ℝ):ℂ)‖≤1 := by
  unfold orientation
  dsimp only
  split_ifs
  · change ‖(1:ℂ)‖≤1
    simp
  · change ‖(-1:ℂ)‖≤1
    simp
  · change ‖(0:ℂ)‖≤1
    simp

theorem term_delta (m n : E→ℕ) (X : magnetic m→L[ℂ] magnetic n)
    (t : Triple E) (J d : ℝ) (hJ : 0≤J) (hd : 0≤d)
    (hm : ∀ e, (m e:ℝ)+1≤J) (hn : ∀ e, (n e:ℝ)+1≤J)
    (h : ∀ e a, ‖delta X (flux n e a) (flux m e a)‖≤d) :
    ‖delta X (term n t) (term m t)‖≤18*J^2*d := by
  have h₁ (a b c : Axis) :
      ‖delta X (flux n t.1 a * flux n t.2.1 b * flux n t.2.2 c)
        (flux m t.1 a * flux m t.2.1 b * flux m t.2.2 c)‖≤3*J^2*d :=
    delta_mul3 X _ _ _ _ _ _ J d hJ hd
      ((flux_norm_linear n t.1 a).trans (hn _))
      ((flux_norm_linear n t.2.1 b).trans (hn _))
      ((flux_norm_linear m t.2.1 b).trans (hm _))
      ((flux_norm_linear m t.2.2 c).trans (hm _))
      (h _ _) (h _ _) (h _ _)
  rw [term_expand,term_expand,delta_sub,delta_sub,delta_sub,delta_add,delta_add]
  rw [show (18:ℝ)*J^2*d = (3*J^2*d+3*J^2*d+3*J^2*d)+3*J^2*d+3*J^2*d+3*J^2*d by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h₁ .y .x .z))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h₁ .z .y .x))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h₁ .x .z .y))
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₁ .z .x .y))
  exact (norm_add_le _ _).trans (add_le_add (h₁ .x .y .z) (h₁ .y .z .x))

theorem actual_Q_delta (m n : E→ℕ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (X : magnetic m→L[ℂ] magnetic n) (J d : ℝ) (hJ : 0≤J) (hd : 0≤d)
    (hm : ∀ e, (m e:ℝ)+1≤J) (hn : ∀ e, (n e:ℝ)+1≤J)
    (h : ∀ e a, ‖delta X (flux n e a) (flux m e a)‖≤d) :
    ‖delta X (Q n T) (Q m T)‖ ≤ (triples (ι:=E)).card * (18*J^2*d) := by
  rw [Q_expand,Q_expand,delta_sum]
  calc
    _≤∑ t∈triples (ι:=E),‖delta X (((orientation T t:ℝ):ℂ) • term n t)
        (((orientation T t:ℝ):ℂ) • term m t)‖ := norm_sum_le _ _
    _≤∑ _t∈triples (ι:=E),18*J^2*d := by
      apply Finset.sum_le_sum
      intro t _
      rw [delta_smul,norm_smul]
      exact (mul_le_mul (orientation_bound T t) (term_delta m n X t J d hJ hd hm hn h)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _=_ := by simp

#print axioms delta_mul3
#print axioms actual_Q_delta
end
end LQG.Canonical.HLLActualCubicGrowth
