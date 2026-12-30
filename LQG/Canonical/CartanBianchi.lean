import LQG.Canonical.CurvatureCommutator
import LQG.Canonical.ScalarGaussReduction

/-! First Cartan Bianchi identity from the differential torsion equation on
a chart. A second application of D is not replaced by algebraic jets; smooth
mixed derivatives are justified by the existing commutator theorem. -/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem cartan_first_bianchi (Γ e : Form1) (x : V3) (hΓ : ChartRegular Γ x)
    (he : ∀ i, CTwo (e i)) (hT : ∀ y a b, covCurl Γ e y a b=0) (a b c : Coord) :
    (curvature Γ x a b ⨯₃ e c x)+(curvature Γ x b c ⨯₃ e a x)+(curvature Γ x c a ⨯₃ e b x)=0 := by
  have sw (i j : Coord) :
      (fun y=>covDerivative Γ (e i) y j)=(fun y=>covDerivative Γ (e j) y i) := by
    funext y; exact sub_eq_zero.1 (hT y j i)
  rw [←covDerivative_commutator Γ (e c) x a b hΓ (he c),
    ←covDerivative_commutator Γ (e a) x b c hΓ (he a),
    ←covDerivative_commutator Γ (e b) x c a hΓ (he b),sw c b,sw c a,sw a b]
  abel

def vectorComponent (E : FiberForm) (F : FiberTwo) (b : Coord) : ℝ := ∑ a,E a ⬝ᵥ F b a

/-- Full contraction of e∧F controls precisely the intrinsic vector term
Eᵃ_i F_Γ ba^i. No inverse coframe is used in the implication. -/
theorem intrinsic_contraction (e : FiberForm) (F : FiberTwo) (hs : ∀a b,F a b= -F b a) (b : Coord) :
    vectorComponent (fiberFlux e) F b = e b ⬝ᵥ
      ((F 1 2 ⨯₃ e 0)+(F 2 0 ⨯₃ e 1)+(F 0 1 ⨯₃ e 2)) := by
  have hd (i : Coord) : F i i=0 := by
    funext j; have h:=congrFun (hs i i) j
    change F i i j= -F i i j at h; change F i i j=0; linarith
  have h10:=hs 1 0; have h21:=hs 2 1; have h02:=hs 0 2
  fin_cases b <;> norm_num [vectorComponent,Fin.sum_univ_three,fiberFlux,hd,h10,h21,h02,
    vec3_dotProduct,cross_apply,Matrix.vecHead,Matrix.vecTail] <;> ring


theorem spin_vector_zero (Γ e : Form1) (x : V3) (hΓ : ChartRegular Γ x)
    (he : ∀ i,CTwo (e i)) (hT : ∀ y a b,covCurl Γ e y a b=0) (b : Coord) :
    vectorComponent (fiberFlux (fun i=>e i x)) (curvature Γ x) b=0 := by
  rw [intrinsic_contraction _ _ (curvature_antisymm Γ x),cartan_first_bianchi Γ e x hΓ he hT]
  simp

theorem quadratic_vector_gauss (K E : FiberForm) (b : Coord) :
    vectorComponent E (fun i j=>K i ⨯₃ K j) b = K b ⬝ᵥ extrinsicGauss K E := by
  simp only [vectorComponent,extrinsicGauss,dotProduct_sum]
  exact Finset.sum_congr rfl (fun a _=>triple_product_permutation (E a) (K b) (K a))

theorem vector_codazzi_off_gauss (Γ e K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x)
    (he : ∀ i,CTwo (e i)) (hT : ∀ y a b,covCurl Γ e y a b=0) (b : Coord) :
    let E:=fiberFlux (fun i=>e i x)
    vectorComponent E (curvature (connection Γ K γ) x) b =
      γ*vectorComponent E (covCurl Γ K x) b + γ^2*(K b x ⬝ᵥ extrinsicGauss (fun a=>K a x) E) := by
  dsimp only
  rw [←quadratic_vector_gauss (fun i=>K i x) (fiberFlux (fun i=>e i x)) b]
  have hz:=spin_vector_zero Γ e x hΓ he hT b
  simp only [barbero_curvature Γ K x γ hΓ hK, dotProduct_add,dotProduct_smul,smul_eq_mul,
    Finset.sum_add_distrib,←Finset.mul_sum,vectorComponent] at hz ⊢
  rw [hz,zero_add]

#print axioms cartan_first_bianchi
#print axioms vector_codazzi_off_gauss
end
end LQG.Canonical
