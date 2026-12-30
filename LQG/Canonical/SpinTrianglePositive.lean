import LQG.Canonical.SpinCrossSquare

/-! Exact strictly-positive bivector weight for admissible nonzero
first and second spins, even at either saturation of the triangle. -/
namespace LQG.Canonical.SpinCross
noncomputable section
open LQG.Geometry.PhysicalGraspCasimir
def spin (n:Fin 3→ℕ) (i:Fin 3):ℝ:=(n i:ℝ)/2
def ang (a:ℝ):=a*(a+1)
def pairCos (a b c:ℝ):=(ang c-ang a-ang b)/2
def bev (a b c:ℝ):=ang a*ang b-(pairCos a b c)^2-pairCos a b c

private theorem ordered {a b c:ℝ} (ha:0<a) (hab:a≤b) (hmin:b-a≤c) (hmax:c≤a+b) :
    0<bev a b c:=by
  have hb:0<b:=lt_of_lt_of_le ha hab
  have hc:0≤c:=le_trans (sub_nonneg.mpr hab) hmin
  let d:=pairCos a b c
  have hd:d≤a*b:=by
    dsimp [d,pairCos,ang];nlinarith [mul_nonneg (sub_nonneg.mpr hmax) (show 0≤a+b+c+1 by linarith)]
  have hl: -(a*(b+1))≤d:=by
    dsimp [d,pairCos,ang];nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0≤c+(b-a)+1 by linarith)]
  change 0<ang a*ang b-d^2-d
  by_cases hh:0≤2*d+1
  · have e:0≤(a*b-d)*(a*b+d+1):=mul_nonneg (sub_nonneg.mpr hd) (by nlinarith)
    have p:0<a*b*(a+b):=by positivity
    dsimp [ang];nlinarith
  · have e:0≤(d+a*(b+1))*(a*(b+1)-d-1):=mul_nonneg (by linarith) (by nlinarith)
    have p:0<a*(b+1)*(b-a+1):=mul_pos (by positivity) (by linarith)
    dsimp [ang];nlinarith

theorem trivalent_bivector_pos {a b c:ℝ} (ha:0<a) (hb:0<b) (hmin:|a-b|≤c) (hmax:c≤a+b) :
    0<bev a b c:=by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hmin;apply ordered ha h (by linarith) hmax
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hmin
    have p:=ordered hb h hmin (by linarith : c≤b+a)
    have e:bev a b c=bev b a c:=by unfold bev pairCos;ring
    rwa [e]

theorem coeff_as_real (n:Fin 3→ℕ) :
    crossCoeff n=((bev (spin n 0) (spin n 1) (spin n 2):ℝ):ℂ):=by
  unfold crossCoeff pairValue spinCoeff bev pairCos ang spin
  push_cast;ring

theorem cross_nonzero (n:Fin 3→ℕ) (h0:0<n 0) (h1:0<n 1) (hl:|spin n 0-spin n 1|≤ spin n 2)
     (hu:spin n 2≤ spin n 0+spin n 1):crossCoeff n≠0:=by
  rw [coeff_as_real,Complex.ofReal_ne_zero]
  exact (trivalent_bivector_pos (by unfold spin;positivity) (by unfold spin;positivity) hl hu).ne'

#print axioms cross_nonzero
end
end LQG.Canonical.SpinCross
