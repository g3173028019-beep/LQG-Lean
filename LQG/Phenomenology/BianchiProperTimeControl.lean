import LQG.Phenomenology.BianchiChartDirections
import LQG.Phenomenology.BianchiRateBounds

/-! # A global growth envelope for the physical Bianchi Hamiltonian
The reciprocal-volume dependence is not globally Lipschitz in the six
canonical coordinates. Retain V and 1/V alongside the original chart:
the common charge drift is then at most linear, because the V multiplying
each holonomy phase cancels its denominator. The resulting finite-interval
continuation bound does not assume expansion, a shear cutoff, or H=0.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge Real
open scoped BigOperators
noncomputable section

abbrev Lift := Chart × (ℝ × ℝ)
def lift (v : Chart) : Lift := (v,chartVolume v.1,(chartVolume v.1)⁻¹)
def dBound (M : Model) := 2+16*lorentz M
def fBound (M : Model) := 3*(1+4*lorentz M)
def uBound (M : Model) := M.γ/M.lam*dBound M
def qScale (M : Model) := 4*Real.pi*M.G*M.γ
def qBound (M : Model) (p : ℝ) := qScale M*(potScale M*(fBound M+M.lam*(3*dBound M))+p^2/2)

theorem pair_bound (M : Model) (x y z : ℝ) : |pairTerm M x y z|≤1+4*lorentz M := by
  have h2 (a b : ℝ) : |cos a+cos b|≤2 := by linarith [abs_add_le (cos a) (cos b),abs_cos_le_one a,abs_cos_le_one b]
  have hL:0≤lorentz M:=(Lpos M).le
  have hh : |lorentz M*(cos x+cos z)*(cos y+cos z)|≤lorentz M*2*2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hL]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h2 x z) hL) (h2 y z) (abs_nonneg _) (by positivity)
  have hs : |sin x*sin y|≤1 := by
    rw [abs_mul];simpa using mul_le_mul (abs_sin_le_one x) (abs_sin_le_one y) (abs_nonneg _) (by norm_num)
  let e:=lorentz M*(cos x+cos z)*(cos y+cos z)
  have he:|1-e|≤1+4*lorentz M:=by linarith [abs_sub (1:ℝ) e,abs_one (α:=ℝ)]
  unfold pairTerm;rw [abs_mul];simpa using mul_le_mul hs he (abs_nonneg _) (by norm_num)

theorem F_bound (M : Model) (x y z : ℝ) : |F M x y z|≤fBound M := by
  let a:=pairTerm M x y z;let b:=pairTerm M y z x; let c:=pairTerm M z x y
  change |a+b+c|≤3*(1+4*lorentz M)
  linarith [abs_add_le (a+b) c,abs_add_le a b,pair_bound M x y z,pair_bound M y z x,pair_bound M z x y]

theorem triad_bound (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    |(drift M p v).1 i|≤uBound M := by
  have g : |atGrad M v i|≤dBound M:=by
    fin_cases i <;> exact grad_bound M _ _ _
  rw [(drift_coords M p v i).1,abs_mul,abs_div,abs_neg,abs_of_pos M.γ_pos,abs_of_pos M.lam_pos]
  exact mul_le_mul_of_nonneg_left g (div_nonneg M.γ_pos.le M.lam_pos.le)

theorem charge_expansion (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    let V:=chartVolume v.1;let b:=phaseTrip M v.1 v.2
    (drift M p v).2 i=qScale M*(potScale M*(V*F M (b 0) (b 1) (b 2)-
      M.lam*(grad M (b 0) (b 1) (b 2)*v.2 0+grad M (b 1) (b 2) (b 0)*v.2 1+
        grad M (b 2) (b 0) (b 1)*v.2 2))-(p^2/2)*V⁻¹) := by
  dsimp only
  rw [(drift_coords M p v i).2,charge_dilation M _ _ i (energy_deriv p (exp_pos _))]
  unfold weightedGrad qScale rho phaseTrip holonomyPhase
  field_simp [show chartVolume v.1≠0 from (exp_pos _).ne']
  <;> ring

theorem charge_bound (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    |(drift M p v).2 i|≤qBound M p*‖lift v‖ := by
  let V:=chartVolume v.1;let b:=phaseTrip M v.1 v.2
  let R:=‖lift v‖
  have hr : 0≤R:=norm_nonneg _
  have hV : |V|≤R:=(norm_fst_le (lift v).2).trans (norm_snd_le _)
  have hi : |V⁻¹|≤R:=(norm_snd_le (lift v).2).trans (norm_snd_le _)
  have hz (j : Fin 3) : |v.2 j|≤R:=(norm_le_pi_norm v.2 j).trans ((norm_snd_le v).trans (norm_fst_le (lift v)))
  let D:=dBound M
  have hD:0≤D:=by unfold D dBound;positivity [Lpos M]
  have hF:0≤fBound M:=by unfold fBound;positivity [Lpos M]
  have hP : 0≤potScale M:=by unfold potScale;positivity [M.G_pos,M.lam_pos,Real.pi_pos]
  have hQ : 0≤qScale M:=by unfold qScale;positivity [M.G_pos,M.γ_pos,Real.pi_pos]
  have hProd (j : Fin 3) (x y z : ℝ) : |grad M x y z *v.2 j|≤D*R := by
    rw [abs_mul];exact mul_le_mul (grad_bound M x y z) (hz j) (abs_nonneg _) hD
  let A:=grad M (b 0) (b 1) (b 2)*v.2 0;let B:=grad M (b 1) (b 2) (b 0)*v.2 1
  let C:=grad M (b 2) (b 0) (b 1)*v.2 2
  have hsum:|A+B+C|≤3*D*R:=by
    linarith [abs_add_le (A+B) C,abs_add_le A B,hProd 0 (b 0) (b 1) (b 2),
      hProd 1 (b 1) (b 2) (b 0),hProd 2 (b 2) (b 0) (b 1)]
  let E:=F M (b 0) (b 1) (b 2)
  have hvf : |V*E|≤R*fBound M:=by rw [abs_mul];exact mul_le_mul hV (F_bound M _ _ _) (abs_nonneg _) hr
  have hls : |M.lam*(A+B+C)|≤M.lam*(3*D*R):=by rw [abs_mul,abs_of_pos M.lam_pos];exact mul_le_mul_of_nonneg_left hsum M.lam_pos.le
  have hdiff : |V*E-M.lam*(A+B+C)|≤(fBound M+M.lam*(3*D))*R:=by
    linarith [abs_sub (V*E) (M.lam*(A+B+C))]
  let Y:=V*E-M.lam*(A+B+C)
  have hf:|potScale M*Y|≤potScale M*((fBound M+M.lam*(3*D))*R):=by
    rw [abs_mul,abs_of_nonneg hP];exact mul_le_mul_of_nonneg_left hdiff hP
  have hmat:|p^2/2*V⁻¹|≤p^2/2*R:=by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤p^2/2)];gcongr
  rw [charge_expansion]
  change |qScale M*(potScale M*Y-p^2/2*V⁻¹)|≤qScale M*_ *R
  rw [abs_mul,abs_of_nonneg hQ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ
  linarith [abs_sub (potScale M*Y) (p^2/2*V⁻¹)]

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.charge_bound
