import LQG.Canonical.ClockRadialPrimitive
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! Weight-correct scalar-clock data on a Riemannian ADM spatial chart.
C and the *lowered* Dᵢ are the actual gravitational Hamiltonian and
diffeomorphism densities from the verified Lightlike implementation. -/
namespace LQG.Canonical.ADMClock
noncomputable section
open Matrix Finset Vendor.Lightlike ADMVariation
open ClockCurl (OneForm basis)
set_option backward.isDefEq.respectTransparency false
structure Gravity where
  g:Tensor
  π:Tensor
  spatial:∀x,(g x).PosDef
  symmetric:∀x,(π x)ᵀ=π x
def volume (G:Gravity)(x:V3):ℝ:=Real.sqrt (G.g x).det
theorem positive (G:Gravity)(x:V3):0<volume G x:=Real.sqrt_pos.2 (G.spatial x).det_pos
def C (G:Gravity)(x:V3):ℝ:=Vendor.Lightlike.Canonical.hamiltonianDensity G.g G.π x
def D (G:Gravity)(x:V3):V3:=fun i=> -2*∑j:Coord,G.g x i j*Vendor.Lightlike.Canonical.momentumDivergence G.g G.π j x
def normQ (G:Gravity)(x:V3)(p:V3):ℝ:=p ⬝ᵥ((G.g x)⁻¹*ᵥp)
theorem norm_smul (G:Gravity)(x:V3)(c:ℝ)(p:V3):normQ G x (c •p)=c^2*normQ G x p:=by
  simp only [normQ,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul];ring
def H (G:Gravity)(x:V3):ℝ:=C G x/volume G x
def F (G:Gravity)(x:V3):ℝ:=normQ G x (D G x)/volume G x^2
def Patch (G:Gravity):Prop:=∀x,ScalarClock.regular (H G x) (F G x)
def r (G:Gravity)(x:V3):ℝ:=ScalarClock.value (H G x) (F G x)
def momentum (G:Gravity)(x:V3):ℝ:=volume G x*r G x
def target (G:Gravity)(x:V3):V3:=(-(momentum G x)⁻¹) •D G x
def lift (p:V3):V3→L[ℝ]ℝ:=∑i:Coord,p i • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Coord=>ℝ) i)
def form (G:Gravity):OneForm:=fun x=>lift (target G x)
theorem lift_basis (p:V3)(i:Coord):lift p (basis i)=p i:=by
  simp [lift,basis,Pi.single_apply,mul_ite]
theorem separate (u:V3):u=∑i:Coord,u i •basis i:=by
  funext j;simp [basis,Finset.sum_apply,Pi.single_apply,mul_ite]
theorem eq_on_basis {a b:V3→L[ℝ]ℝ}(h:∀i:Coord,a (basis i)=b (basis i)):a=b:=by
  ext u;rw [separate u];simp only [map_sum,map_smul,h]
def grad (φ:V3→ℝ)(x:V3):V3:=fun i=>pd i φ x
def scalarH (G:Gravity)(x:V3)(p:ℝ)(v:V3):ℝ:=(p^2/volume G x+volume G x*normQ G x v)/2
def shell (G:Gravity)(φ:V3→ℝ)(x:V3):Prop:=
  C G x+scalarH G x (momentum G x) (grad φ x)=0 ∧ ∀i,D G x i+momentum G x*pd i φ x=0
theorem shift_iff (G:Gravity)(h:Patch G)(φ:V3→ℝ)(x:V3):
    (∀i,D G x i+momentum G x*pd i φ x=0) ↔ fderiv ℝ φ x=form G x:=by
  have nz:momentum G x≠0:=(mul_pos (positive G x) (ScalarClock.value_pos (h x))).ne'
  constructor
  · intro hh;apply eq_on_basis;intro i
    rw [form,lift_basis];change pd i φ x= -(momentum G x)⁻¹*D G x i
    have z:=hh i;field_simp [nz];linarith
  · intro e i;change D G x i+momentum G x*(fderiv ℝ φ x (basis i))=0
    rw [e,form,lift_basis];change D G x i+momentum G x*(-(momentum G x)⁻¹*D G x i)=0
    field_simp [nz];ring
#print axioms lift_basis
#print axioms shift_iff
end
end LQG.Canonical.ADMClock
