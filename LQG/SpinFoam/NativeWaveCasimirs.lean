import LQG.SpinFoam.CoherentHomogeneity
import LQG.SpinFoam.PortHomogeneousCasimirs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The two derived Lorentz-generator Casimirs act on the very wavefunctions
used by the native CP¹ matrix coefficients. No smoothness postulate is
attached to a formal representation label: smoothness is proved away from the
vertex of the homogeneous spinor cone. -/
namespace LQG.SpinFoam
open Complex
noncomputable section

def orientedWave (n : ℕ) (p : ℝ) (xi : Spinor) (z : LightlikePort.C2) : ℂ :=
  cohWave n p xi (z 1,z 0)

theorem swap_spinor_ne {z : LightlikePort.C2} (hz : z≠0) :
    ((z 1,z 0):Spinor)≠(0,0) := by
  intro h
  apply hz
  ext i
  fin_cases i
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

theorem oriented_homog (n : ℕ) (p : ℝ) (xi : Spinor) :
    LightlikePort.IsHomog n p (orientedWave n p xi) := by
  intro c z hc hz
  change cohWave n p xi (scale c (z 1,z 0))=LightlikePort.mult n p c * cohWave n p xi (z 1,z 0)
  exact @wave_homogeneous n p xi (z 1,z 0) c (swap_spinor_ne hz) hc

theorem oriented_wave_smooth (n : ℕ) (p : ℝ) (xi : Spinor) (z : LightlikePort.C2) (hz : z≠0) :
    ContDiffAt ℝ 2 (orientedWave n p xi) z := by
  let A (v : LightlikePort.C2) := sizeSq (v 1,v 0)
  let H (v : LightlikePort.C2) := herm xi (v 1,v 0)
  have re (i : Fin 2) : ContDiffAt ℝ 2 (fun v : LightlikePort.C2 => (v i).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z (contDiffAt_apply ℝ (fun _ : Fin 2 => ℂ) i z)
  have im (i : Fin 2) : ContDiffAt ℝ 2 (fun v : LightlikePort.C2 => (v i).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_apply ℝ (fun _ : Fin 2 => ℂ) i z)
  have intoC {f : LightlikePort.C2 → ℝ} (h : ContDiffAt ℝ 2 f z) :
      ContDiffAt ℝ 2 (fun v => (f v:ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z h
  have hA : ContDiffAt ℝ 2 A z := by
    exact (((re 1).mul (re 1)).add ((im 1).mul (im 1))).add (((re 0).mul (re 0)).add ((im 0).mul (im 0)))
  have hH : ContDiffAt ℝ 2 H z := by
    simp only [H,herm]
    fun_prop
  have hp : 0<A z := sizeSq_pos (swap_spinor_ne hz)
  have hp' : (A z:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq : ((Real.sqrt (A z):ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hlog : ContDiffAt ℝ 2 (fun v => Real.log (A v)) z := hA.log hp.ne'
  have hs : ContDiffAt ℝ 2 (fun v => Real.sqrt (A v)) z := hA.sqrt hp.ne'
  change ContDiffAt ℝ 2 (fun v => exp (↑(p*Real.log (A v))*I)/(A v:ℂ)*
    (H v/((Real.sqrt (A v):ℝ):ℂ))^n) z
  have e1 : ContDiffAt ℝ 2 (fun v => p*Real.log (A v)) z := contDiffAt_const.mul hlog
  have e2 : ContDiffAt ℝ 2 (fun v => (↑(p*Real.log (A v)):ℂ)*I) z :=
    (intoC e1).mul contDiffAt_const
  have e3 : ContDiffAt ℝ 2 (fun v => exp (↑(p*Real.log (A v))*I)) z := e2.cexp
  have e4 : ContDiffAt ℝ 2 (fun v => exp (↑(p*Real.log (A v))*I)/(A v:ℂ)) z :=
    by simpa only [div_eq_mul_inv,Pi.inv_apply] using e3.mul ((intoC hA).inv hp')
  have e5 : ContDiffAt ℝ 2 (fun v => H v/((Real.sqrt (A v):ℝ):ℂ)) z :=
    by simpa only [div_eq_mul_inv,Pi.inv_apply] using hH.mul ((intoC hs).inv hq)
  exact e4.mul (e5.pow n)

theorem oriented_chart (n : ℕ) (p : ℝ) (xi : Spinor) :
    LightlikePort.chart (orientedWave n p xi)=fun u => cohWave n p xi (chart u) := by
  rfl

theorem native_wave_casimirs (n : ℕ) (p : ℝ) (xi : Spinor) (u : ℂ) :
    let ψ := fun v => cohWave n p xi (chart v)
    LightlikePort.chartCasimir1 n p ψ u=(((n:ℂ)/2)^2-(p:ℂ)^2-1)*ψ u ∧
    LightlikePort.chartCasimir2 n p ψ u=(((n:ℂ)/2)*(p:ℂ))*ψ u := by
  dsimp only
  constructor
  · simpa only [oriented_chart,Int.cast_natCast] using
      LightlikePort.chartCasimir1_eq (oriented_homog n p xi) (oriented_wave_smooth n p xi) u
  · simpa only [oriented_chart,Int.cast_natCast] using
      LightlikePort.chartCasimir2_eq (oriented_homog n p xi) (oriented_wave_smooth n p xi) u

#print axioms oriented_wave_smooth
#print axioms native_wave_casimirs
end
end LQG.SpinFoam
