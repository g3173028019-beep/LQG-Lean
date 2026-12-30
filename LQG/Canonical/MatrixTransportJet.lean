import LQG.Canonical.PlaquetteWilson
import LQG.Canonical.BarberoCurvature

/-! Matrix-valued first jets and the concrete faithful Lie algebra map, with
the same orientation and normalization as the continuum Barbero curvature. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix
noncomputable section

def jet (F : ℝ → M2) (U : M2) (x : ℝ) := ∀ i j, HasDerivAt (fun t => F t i j) (U i j) x

theorem jet_const (A : M2) (x : ℝ) : jet (fun _ => A) 0 x := fun i j => hasDerivAt_const _ _

theorem jet_mul {F G : ℝ→ M2} {A B : M2} {x : ℝ} (hf : jet F A x) (hg : jet G B x) :
    jet (fun t => F t * G t) (A*G x + F x*B) x := by
  intro i j; simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)

theorem jet_add {F G : ℝ→ M2} {A B : M2} {x : ℝ} (hf : jet F A x) (hg : jet G B x) :
    jet (fun t => F t+G t) (A+B) x := fun i j => (hf i j).add (hg i j)

theorem jet_scalar {p : ℝ→ℝ} {x w : ℝ} (h : HasDerivAt p w x) (M : M2) :
    jet (fun t => p t • M) (w • M) x := fun i j => h.smul_const _

def path (n : Direction) (a : ℝ) : M2 := (curve n a).val

@[simp] theorem path_zero (n : Direction) : path n 0=1 := by simp [path,curve_zero]

theorem path_add (n : Direction) (a b : ℝ) : path n (a+b) = path n a * path n b := by
  simp [path,curve_add]

@[simp] theorem path_mul_neg (n : Direction) (a : ℝ) : path n a * path n (-a)=1 := by
  rw [←path_add,add_neg_cancel,path_zero]

theorem jet_curve {p : ℝ→ℝ} {x w : ℝ} (n : Direction)
    (h : HasDerivAt p w x) (hz : p x=0) :
    jet (fun t => path n (p t)) (w • generator n) x := by
  intro i j; exact (curve_tangent n i j).scomp_of_eq x h hz.symm

def axis (n : Direction) : V3 := ![n.x,n.y,n.z]
def hat (u : V3) : M2 := pairMat ⟨0,u 2/2⟩ ⟨u 0/2,u 1/2⟩

@[simp] theorem hat_axis (n : Direction) : hat (axis n) = generator n := rfl

theorem hat_cross (u v : V3) : hat (u ⨯₃ v) = hat u * hat v - hat v * hat u := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hat,pairMat,cross_apply,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
    <;> ring

theorem hat_add (u v : V3) : hat (u+v)=hat u+hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hat,pairMat] <;> ring

theorem hat_smul (r : ℝ) (u : V3) : hat (r • u) = r • hat u := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hat,pairMat,Complex.real_smul] <;> ring

theorem hat_injective : Function.Injective hat := by
  intro u v h
  have h1 := congrArg (fun m : M2 => (m 0 1).re) h
  have h2 := congrArg (fun m : M2 => (m 0 1).im) h
  have h3 := congrArg (fun m : M2 => (m 0 0).im) h
  funext i; fin_cases i <;> simp [hat,pairMat] at h1 h2 h3 ⊢ <;> linarith

#print axioms hat_cross
#print axioms hat_injective
end
end LQG.Canonical.Plaquette
