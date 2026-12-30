import LQG.Canonical.VarSmoothBracket

/-! The complete local principal symbol of the matched matrix element:
the antisymmetric lapse covector contracts the RNC spatial gradient of
the test with an isotropic inverse metric, not a preferred one-axis
shift. A null smearing or an orthogonal gradient vanishes exactly. -/
namespace LQG.Canonical.VarTetra.Smooth
noncomputable section
open Filter Topology Matrix Finset LQG.Geometry.FluxTetrahedron
def basis (i:Fin 3):V:=Pi.single i 1
def components (D:Covector):V:=fun i=>D (basis i)
theorem covector_action (D:Covector) (u:V):D u=components D ⬝ᵥ u:=by
  have h: (∑a,u a •basis a)=u:=by
    ext i;simp [basis,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  calc
    D u=D (∑a,u a •basis a):=by rw [h]
    _=components D ⬝ᵥ u:=by simp [dotProduct,components,mul_comm]
theorem reconstruct (a:Fin 3):∑i,edge i a •edge i=(4/3:ℝ) •basis a:=by
  ext b;simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tight]
  by_cases eq:a=b <;> simp [basis,Pi.single_apply,eq,eq_comm]
theorem contract (D:Covector):∑i,D (edge i) •edge i=(4/3:ℝ) •components D:=by
  ext a
  calc
    (∑i,D (edge i) •edge i) a=∑i,D (edge i a •edge i):=by
      simp [Finset.sum_apply,Pi.smul_apply,mul_comm]
    _=D (∑i,edge i a •edge i):=by rw [map_sum]
    _=((4/3:ℝ) •components D) a:=by rw [reconstruct];simp [components]
theorem tight_dual (D G:Covector): ∑i,D (edge i)*G (edge i)=(4/3:ℝ)*(components D ⬝ᵥ components G):=by
  calc
    ∑i,D (edge i)*G (edge i)=G (∑i,D (edge i) •edge i):=by simp
    _=(4/3:ℝ)*(components D ⬝ᵥ components G):=by
      rw [contract,map_smul];simp only [smul_eq_mul];rw [covector_action, dotProduct_comm]
def smearing (N M:V→ℝ):Covector:=N 0 •fderiv ℝ M 0-M 0 •fderiv ℝ N 0
theorem smear_component (N M:V→ℝ) (i:E):omega N M i=smearing N M (edge i):=by
  simp [omega,smearing,directional]
theorem principal_symbol (lv:ℝ) (F N M:V→ℝ):
    continuum lv F N M=answer lv*(components (smearing N M) ⬝ᵥ components (fderiv ℝ F 0)):=by
  have h (i:E):(1/4:ℝ)*omega N M i*directional F 0 (edge i)=
      (1/4:ℝ)*(smearing N M (edge i)*fderiv ℝ F 0 (edge i)):=by
    rw [smear_component];unfold directional;ring
  simp only [continuum,h,←Finset.mul_sum,tight_dual]
  unfold cH answer;ring
#print axioms tight_dual
#print axioms principal_symbol
end
end LQG.Canonical.VarTetra.Smooth
