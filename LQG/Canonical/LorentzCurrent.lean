import LQG.Canonical.CovariantCartan4
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Minkowski contraction and actual derivative of the e∧T Lorentz current. -/
namespace LQG.Canonical.Cartan4
noncomputable section

def eta (u v : V) : ℝ := -(u 0*v 0)+u 1*v 1+u 2*v 2+u 3*v 3

theorem eta_symm (u v : V) : eta u v=eta v u := by simp [eta,mul_comm]
theorem eta_sub_l (u v z : V) : eta (u-v) z=eta u z-eta v z := by simp [eta]; ring
theorem eta_sub_r (u v z : V) : eta u (v-z)=eta u v-eta u z := by simp [eta]; ring
theorem eta_add_l (u v z : V) : eta (u+v) z=eta u z+eta v z := by simp [eta]; ring
theorem eta_add_r (u v z : V) : eta u (v+z)=eta u v+eta u z := by simp [eta]; ring

def MetricConnectionAt (W : Conn) (x : V) : Prop :=
  ∀ a u v,eta (W a x u) v+eta u (W a x v)=0

def line (x : V) (a : Idx) (t : ℝ) := x+t • dir a

theorem line_jet {f : V→V} {x : V} (hf : DifferentiableAt ℝ f x) (a : Idx) :
    HasDerivAt (fun t=>f (line x a t)) (pD a f x) 0 :=
  (hf.lineDifferentiableAt (v:=dir a)).hasDerivAt.congr_deriv hf.lineDeriv_eq_fderiv

theorem pair_jet (W : Conn) (f g : V→V) (x : V) (a : Idx)
    (hh : MetricConnectionAt W x) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t=>eta (f (line x a t)) (g (line x a t)))
      (eta (nab W a f x) (g x)+eta (f x) (nab W a g x)) 0 := by
  have h (i : Idx) := (hasDerivAt_pi.mp (line_jet hf a) i).fun_mul
    (hasDerivAt_pi.mp (line_jet hg a) i)
  have z:=(((h 0).neg.fun_add (h 1)).fun_add (h 2)).fun_add (h 3)
  have eq : eta (nab W a f x) (g x)+eta (f x) (nab W a g x)=
      eta (pD a f x) (g x)+eta (f x) (pD a g x) := by
    simp only [nab,eta_add_l,eta_add_r]
    linarith [hh a (f x) (g x)]
  rw [eq]; apply z.congr_deriv
  simp [eta,line]; ring

def current (W : Conn) (e : EField) (a b c : Idx) (x : V) : ℝ :=
  eta (e a x) (tor W e b c x)-eta (e b x) (tor W e a c x)+eta (e c x) (tor W e a b x)

def pairRate (W : Conn) (e : EField) (a b c d : Idx) (x : V) :=
  eta (nab W a (e b) x) (tor W e c d x)+eta (e b x) (nab W a (tor W e c d) x)

theorem current_jet (W : Conn) (e : EField) (x : V) (hh : MetricConnectionAt W x)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i)) (a b c d : Idx) :
    HasDerivAt (fun t=>current W e b c d (line x a t))
      (pairRate W e a b c d x-pairRate W e a c b d x+pairRate W e a d b c x) 0 := by
  have z (i j k : Idx):= pair_jet W (e i) (tor W e j k) x a hh
    ((he i).differentiable (by norm_num) x) (tor_diff hw he j k)
  exact ((z b c d).fun_sub (z c b d)).fun_add (z d b c)

#print axioms current_jet
end
end LQG.Canonical.Cartan4
