import LQG.Geometry.HLLMetricMollification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The degree-one Lorentzian Regge interpolation in paper 28.
Barycentric components are affine, tensor values are the actual bilinear
forms on affine tangent vectors, tested by true edge and triangular
integrals. Non-null signature does not enter the linear unisolvence. -/
namespace LQG.Geometry.ReggeAffineMoment
open MeasureTheory Matrix Finset
noncomputable section

abbrev Bary := Fin 5 → ℝ
abbrev Coeff := Fin 5 → Fin 5 → Fin 5 → ℝ

def coordinate (i : Fin 5) : Bary := Pi.single i 1
def edgeTangent (i j : Fin 5) : Bary := coordinate j-coordinate i
def edgePoint (i j : Fin 5) (t : ℝ) : Bary :=
  (1-t) • coordinate i+t • coordinate j
def trianglePoint (i j k : Fin 5) (t u : ℝ) : Bary :=
  (1-t-u) • coordinate i+t • coordinate j+u • coordinate k

def p (c : Coeff) (x : Bary) (i j : Fin 5) : ℝ := ∑ k,c i j k*x k
def tensor (c : Coeff) (x u v : Bary) : ℝ :=
  ∑ i, ∑ j, p c x i j*u i*v j
def SymmetricPair (c : Coeff) : Prop := ∀ i j k,c i j k=c j i k
def DiagonalFree (c : Coeff) : Prop := ∀ i k,c i i k=0

theorem p_sym (c : Coeff) (hs : SymmetricPair c) (x : Bary) (i j : Fin 5) :
    p c x i j=p c x j i := by
  unfold p; apply sum_congr rfl; intro k hk; rw [hs i j k]
theorem p_diag (c : Coeff) (hd : DiagonalFree c) (x : Bary) (i : Fin 5) :
    p c x i i=0 := by
  unfold p
  exact sum_eq_zero (fun k _ => by rw [hd i k,zero_mul])

theorem coordinate_eval (c : Coeff) (i j k : Fin 5) :
    p c (coordinate k) i j=c i j k := by
  simp [p,coordinate,Pi.single_apply]

theorem p_edge (c : Coeff) (i j a b : Fin 5) (t : ℝ) :
    p c (edgePoint i j t) a b=(1-t)*c a b i+t*c a b j := by
  simp only [p,edgePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
  simp [coordinate,Pi.single_apply] <;> ring

theorem p_triangle (c : Coeff) (i j k a b : Fin 5) (t u : ℝ) :
    p c (trianglePoint i j k t u) a b=(1-t-u)*c a b i+t*c a b j+u*c a b k := by
  simp only [p,trianglePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
  simp [coordinate,Pi.single_apply] <;> ring

theorem tensor_tangent_edge (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (x : Bary) (i j : Fin 5) :
    tensor c x (edgeTangent i j) (edgeTangent i j)=-2*p c x i j := by
  simp only [tensor,edgeTangent,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
  simp [coordinate,Pi.single_apply,p_diag c hd,p_sym c hs x j i]
  ring

/-- The actual tangential tensor value divided by the nonzero fixed
factor -2 is the coefficient of the dual edge metric basis on any
point of the ambient simplex. -/
def edgeRead (c : Coeff) (i j : Fin 5) (x : Bary) : ℝ :=
  -(tensor c x (edgeTangent i j) (edgeTangent i j))/2

theorem edgeRead_eq (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (i j : Fin 5) (x : Bary) : edgeRead c i j x=p c x i j := by
  unfold edgeRead
  rw [tensor_tangent_edge c hs hd]; ring

/-- Two actual polynomial moments of the restriction on the affine edge. -/
def edgeMoment0 (c : Coeff) (i j : Fin 5) : ℝ :=
  ∫ t in (0:ℝ)..1, edgeRead c i j (edgePoint i j t)
def edgeMoment1 (c : Coeff) (i j : Fin 5) : ℝ :=
  ∫ t in (0:ℝ)..1, t*edgeRead c i j (edgePoint i j t)

/-- Constant tangential metric moment on the actual reference triangle.
The normalized reference area is 1/2 and the complementary barycentric
mean is 1/3; the Jacobian of a nondegenerate physical triangle only
multiplies this by a nonzero fixed factor. -/
def triangleMoment (c : Coeff) (i j k : Fin 5) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..(1-t), edgeRead c i j (trianglePoint i j k t u)

theorem edge_moments (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (i j : Fin 5) :
    edgeMoment0 c i j=(c i j i+c i j j)/2 ∧
      edgeMoment1 c i j=c i j i/6+c i j j/3 := by
  have h0 : (fun t => edgeRead c i j (edgePoint i j t)) =
      fun t => c i j i+(c i j j-c i j i)*t := by
    funext t; rw [edgeRead_eq c hs hd,p_edge]; ring
  have h1 : (fun t => t*edgeRead c i j (edgePoint i j t)) =
      fun t => c i j i*t+(c i j j-c i j i)*t^2 := by
    funext t; rw [edgeRead_eq c hs hd,p_edge]; ring
  constructor
  · unfold edgeMoment0
    rw [h0,intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    norm_num; ring
  · unfold edgeMoment1
    rw [h1,intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
    norm_num; ring

theorem triangle_complementary_moment (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (i j k : Fin 5) (hi : c i j i=0) (hj : c i j j=0) :
    triangleMoment c i j k=c i j k/6 := by
  have h (t : ℝ) : (∫ u in (0:ℝ)..(1-t), edgeRead c i j (trianglePoint i j k t u)) =
      c i j k/2*(1-t)^2 := by
    have hu : (fun u => edgeRead c i j (trianglePoint i j k t u)) = fun u => c i j k*u := by
      funext u; rw [edgeRead_eq c hs hd,p_triangle,hi,hj]; ring
    rw [hu,intervalIntegral.integral_const_mul,integral_id]
    ring
  unfold triangleMoment
  have hh : (fun t => ∫ u in (0:ℝ)..(1-t), edgeRead c i j (trianglePoint i j k t u)) =
    fun t => c i j k/2*(1-2*t+t^2) := by funext t; rw [h]; ring
  rw [hh,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num; ring

/-- Paper 28's unisolvence, from the actual metric moments. All affine
coefficients vanish, not only the moment labels. -/
theorem actual_regge_unisolvent (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (he : ∀ i j, i≠j → edgeMoment0 c i j=0 ∧ edgeMoment1 c i j=0)
    (ht : ∀ i j k, i≠j → j≠k → i≠k → triangleMoment c i j k=0) :
    c=0 := by
  have hE (i j : Fin 5) (hij : i≠j) : c i j i=0 ∧ c i j j=0 := by
    obtain ⟨hm0,hm1⟩ := he i j hij
    obtain ⟨h0,h1⟩ := edge_moments c hs hd i j
    rw [hm0] at h0
    rw [hm1] at h1
    constructor <;> linarith
  funext i j k
  change c i j k=0
  by_cases hij : i=j
  · subst j; exact hd i k
  · have heij := hE i j hij
    by_cases hik : i=k
    · subst k; exact heij.1
    · by_cases hjk : j=k
      · subst k; exact heij.2
      · have ht0 := ht i j k hij hjk hik
        have ht1 := triangle_complementary_moment c hs hd i j k heij.1 heij.2
        rw [ht0] at ht1
        linarith


theorem actual_triangle_moment (c : Coeff) (hs : SymmetricPair c) (hd : DiagonalFree c)
    (i j k : Fin 5) :
    triangleMoment c i j k=(c i j i+c i j j+c i j k)/6 := by
  have h (t : ℝ) : (∫ u in (0:ℝ)..(1-t), edgeRead c i j (trianglePoint i j k t u)) =
      (c i j i+(c i j j-c i j i)*t)*(1-t)+(c i j k-c i j i)/2*(1-t)^2 := by
    have hu : (fun u => edgeRead c i j (trianglePoint i j k t u)) =
      fun u => (c i j i+(c i j j-c i j i)*t)+(c i j k-c i j i)*u := by
      funext u; rw [edgeRead_eq c hs hd,p_triangle]; ring
    rw [hu,intervalIntegral.integral_add
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  unfold triangleMoment
  have hh : (fun t => ∫ u in (0:ℝ)..(1-t), edgeRead c i j (trianglePoint i j k t u)) =
    fun t => (c i j i+c i j k)/2+(c i j j-c i j i-c i j k)*t+
      ((c i j k+c i j i)/2-c i j j)*t^2 := by funext t; rw [h]; ring
  rw [hh,intervalIntegral.integral_add
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
       (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num; ring

/-- Matching genuine edge and triangle moments on a shared face forces
the entire ambient-independent tangential bilinear restriction to match.
This is the degree-one Regge condition itself, not length-only matching. -/
theorem actual_shared_face_trace (c d : Coeff) (F : Finset (Fin 5))
    (hc : SymmetricPair c) (hd : SymmetricPair d)
    (hc0 : DiagonalFree c) (hd0 : DiagonalFree d)
    (he : ∀ i∈F, ∀ j∈F, i≠j →
      edgeMoment0 c i j=edgeMoment0 d i j ∧ edgeMoment1 c i j=edgeMoment1 d i j)
    (ht : ∀ i∈F, ∀ j∈F, ∀ k∈F, i≠j → j≠k → i≠k →
      triangleMoment c i j k=triangleMoment d i j k)
    (x u v : Bary) (hx : ∀ i, i∉F → x i=0)
    (hu : ∀ i, i∉F → u i=0) (hv : ∀ i, i∉F → v i=0) :
    tensor c x u v=tensor d x u v := by
  have hE (i j : Fin 5) (hi : i∈F) (hj : j∈F) (hij : i≠j) :
      c i j i=d i j i ∧ c i j j=d i j j := by
    obtain ⟨hc1,hc2⟩ := edge_moments c hc hc0 i j
    obtain ⟨hd1,hd2⟩ := edge_moments d hd hd0 i j
    obtain ⟨h1,h2⟩ := he i hi j hj hij
    rw [hc1,hd1] at h1
    rw [hc2,hd2] at h2
    constructor <;> linarith
  have hC (i j k : Fin 5) (hi : i∈F) (hj : j∈F) (hk : k∈F) : c i j k=d i j k := by
    by_cases hij : i=j
    · subst j; rw [hc0,hd0]
    · obtain ⟨h1,h2⟩ := hE i j hi hj hij
      by_cases hik : i=k
      · subst k; exact h1
      · by_cases hjk : j=k
        · subst k; exact h2
        · have h := ht i hi j hj k hk hij hjk hik
          rw [actual_triangle_moment c hc hc0,actual_triangle_moment d hd hd0] at h
          linarith
  have hP (i j : Fin 5) (hi : i∈F) (hj : j∈F) : p c x i j=p d x i j := by
    unfold p; apply sum_congr rfl
    intro k _
    by_cases hk : k∈F
    · rw [hC i j k hi hj hk]
    · rw [hx k hk,mul_zero,mul_zero]
  unfold tensor
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i∈F
  · by_cases hj : j∈F
    · rw [hP i j hi hj]
    · rw [hv j hj,mul_zero,mul_zero]
  · rw [hu i hi,mul_zero,zero_mul,mul_zero,zero_mul]


structure MomentData where
  edge0 : Fin 5→Fin 5→ℝ
  edge1 : Fin 5→Fin 5→ℝ
  tri : Fin 5→Fin 5→Fin 5→ℝ

def orderedCoefficients (M : MomentData) (i j k : Fin 5) : ℝ :=
  if k=i then 4*M.edge0 i j-6*M.edge1 i j
  else if k=j then 6*M.edge1 i j-2*M.edge0 i j
  else 6*M.tri i j k-2*M.edge0 i j

/-- Explicit inverse of the 50 physical Regge moment map. Only ordered
edge pairs are used as independent input data. -/
def interpolate (M : MomentData) : Coeff :=
  fun i j k => if i=j then 0 else if i<j then orderedCoefficients M i j k
    else orderedCoefficients M j i k

theorem interpolant_sym (M : MomentData) : SymmetricPair (interpolate M) := by
  intro i j k
  unfold interpolate
  by_cases h : i=j
  · subst j; simp
  · rcases lt_or_gt_of_ne h with hl|hg
    · simp [h,ne_comm.mp h,hl,not_lt_of_gt hl]
    · simp [h,ne_comm.mp h,hg,not_lt_of_gt hg]
theorem interpolant_diag (M : MomentData) : DiagonalFree (interpolate M) := by
  intro i k; simp [interpolate]

theorem interpolant_edge_moment (M : MomentData) (i j : Fin 5) (hij : i<j) :
    edgeMoment0 (interpolate M) i j=M.edge0 i j ∧
    edgeMoment1 (interpolate M) i j=M.edge1 i j := by
  obtain ⟨h0,h1⟩ := edge_moments (interpolate M) (interpolant_sym M) (interpolant_diag M) i j
  simp [interpolate,orderedCoefficients,hij,ne_of_lt hij,ne_of_gt hij] at h0 h1
  constructor <;> linarith

theorem interpolant_triangle_moment (M : MomentData) (i j k : Fin 5)
    (hij : i<j) (hik : i≠k) (hjk : j≠k) :
    triangleMoment (interpolate M) i j k=M.tri i j k := by
  rw [actual_triangle_moment (interpolate M) (interpolant_sym M) (interpolant_diag M)]
  simp [interpolate,orderedCoefficients,hij,ne_of_lt hij,ne_of_gt hij,
    ne_comm.mp hik,ne_comm.mp hjk]
  ring

#print axioms interpolant_edge_moment
#print axioms interpolant_triangle_moment

#print axioms actual_triangle_moment
#print axioms actual_shared_face_trace

#print axioms tensor_tangent_edge
#print axioms edge_moments
#print axioms triangle_complementary_moment
#print axioms actual_regge_unisolvent
end
end LQG.Geometry.ReggeAffineMoment
