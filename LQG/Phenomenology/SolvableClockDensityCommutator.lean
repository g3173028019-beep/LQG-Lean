import LQG.Phenomenology.SolvableClockTwoTimeDomain
import LQG.Phenomenology.QuantumDensityHopping

/-! # Exact energy/density comparison on the physical volume lattice
For the published inverse-volume ordering D=V⁻¹ΘV⁻¹/4 (dimensionless
N=|ν|/4λ), the difference from Θ/(4N²) has two nearest-neighbour
coefficients of order 1/N. This uses the true ordered row, not a
commutation of momentum and inverse volume. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open Real Complex
noncomputable section

def energyRow (f:ℕ→ℂ):ℕ→ℂ
  | 0=>(diag 0:ℂ)*f 0-(off 0:ℂ)*f 1
  | n+1=>(diag (n+1):ℂ)*f (n+1)-(off n:ℂ)*f n-(off (n+1):ℂ)*f (n+2)
def nearFlux (f:ℕ→ℂ):ℕ→ℂ
  | 0=>(hopping 0:ℂ)*f 1
  | n+1=>(hopping (n+1):ℂ)*f (n+2)-(hopping n:ℂ)*f n

theorem scaled_off (n:ℕ):(off n:ℂ)=4*(hopping n:ℂ)*((n:ℂ)+1)*((n:ℂ)+2):=by
  have h:4*(hopping n:ℂ)*(siteWeight n:ℂ)*(siteWeight (n+1):ℂ)=(edge (n+1):ℂ):=by
    convert! hop_weight n using 1;unfold edge;push_cast;ring
  unfold off;push_cast;rw [←h]
  calc
    _=4*(hopping n:ℂ)*(siteWeight n:ℂ)^2*(siteWeight (n+1):ℂ)^2:=by ring
    _=_:=by rw [weight_square,weight_square];push_cast;ring

theorem density_split (f:Hilb)(n:ℕ):dimensionlessDensity f n=
    energyRow f n/(4*((n:ℂ)+1)^2)+nearFlux f n/((n:ℂ)+1):=by
  cases n with
  | zero=>rw [boundary_row,energyRow,nearFlux,scaled_off];norm_num [diag];ring
  | succ n=>
    rw [interior_row,energyRow,nearFlux,scaled_off,scaled_off]
    unfold diag;push_cast
    field_simp [show (n:ℂ)+1+1≠0 by exact_mod_cast (show (n:ℝ)+1+1≠0 by positivity)];ring

theorem hopping_small (n:ℕ):‖(hopping n:ℂ)‖≤1:=by
  have hn:=Nat.cast_nonneg (α:=ℝ) n
  have h₁:2≤64*((n:ℝ)+1)*((n:ℝ)+2):=by nlinarith [sq_nonneg (n:ℝ)]
  have hb:1/(64*((n:ℝ)+1)*((n:ℝ)+2))≤1/2:=div_le_div_of_nonneg_left zero_le_one (by norm_num) h₁
  rw [Complex.norm_real,Real.norm_eq_abs];apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp;rw [sq_abs];nlinarith [hopping_square n]

theorem flux_bound {f:Hilb}{H:ℝ}(hf:∀n,‖f n‖≤H)(n:ℕ):‖nearFlux f n‖≤2*H:=by
  have hH:0≤H:=(norm_nonneg _).trans (hf 0)
  have aux (a b:ℕ):‖(hopping a:ℂ)*f b‖≤H:=by
    rw [norm_mul];exact (mul_le_mul (hopping_small a) (hf b) (norm_nonneg _) zero_le_one).trans_eq (one_mul H)
  cases n with
  | zero=>rw [nearFlux];linarith [aux 0 1]
  | succ n=>rw [nearFlux];exact (norm_sub_le _ _).trans (by linarith [aux (n+1) (n+2),aux n n])

theorem square_frontier {f:Hilb}{H Q:ℝ}(hf:∀n,‖f n‖≤H)(hQ:∀n,‖energyRow f n‖≤Q)(n:ℕ):
    ‖dimensionlessDensity f n‖≤(Q/4+2*H)/((n:ℝ)+1):=by
  let N:ℝ:=(n:ℝ)+1;have hN:1≤N:=by unfold N;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hNp:0<N:=by linarith
  have hQp:0≤Q:=(norm_nonneg _).trans (hQ 0)
  have hz:‖(n:ℂ)+1‖=N:=by rw [show (n:ℂ)+1=(N:ℂ) by unfold N;push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hNp]
  rw [density_split];apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,Complex.norm_ofNat,norm_pow,hz]
  calc
    _≤Q/(4*N^2)+(2*H)/N:=by gcongr <;> first | exact hQ n | exact flux_bound hf n
    _≤Q/(4*N)+(2*H)/N:=by gcongr;nlinarith
    _= _:=by change Q/(4*N)+2*H/N=(Q/4+2*H)/N;field_simp [hNp.ne'] <;> ring

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.density_split
#print axioms LQG.Phenomenology.ClockReturn.Dilution.square_frontier
