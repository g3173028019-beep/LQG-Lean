import LQG.Phenomenology.QuantumDensityVolumePolys
import LQG.Phenomenology.QuantumDensitySoftEdges

/-! # How soft-edge weight depends on the prepared positive volume
The spectral polynomial for the n-th site, evaluated at zero, is
√(n+1)·Σ_{j=0}^n 1/(2j+1), not the value of a free Chebyshev
polynomial. The upper-edge value acquires (−1)^n. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityInversion LQG.Phenomenology.DensityFlux
open Real Filter Finset
open scoped Topology
noncomputable section

def oddSum (n:ℕ):ℝ:=∑j∈range (n+1),1/(2*(j:ℝ)+1)
def edgeMode (n:ℕ):ℝ:=siteWeight n*oddSum n
def siteShape (n:ℕ)(x:ℝ):ℝ:=(poly n x)^2*lineShape x

theorem odd_flux (n:ℕ):((n:ℝ)+3/2)*(oddSum (n+1)-oddSum n)=1/2:=by
  unfold oddSum;rw [sum_range_succ];push_cast;field_simp;ring

theorem ar_hop (n:ℕ):4*hopping n*siteWeight n*siteWeight (n+1)=(n:ℝ)+3/2:=by
  unfold siteWeight hopping edge;push_cast;field_simp;ring

theorem real_weight_square (n:ℕ):siteWeight n^2=(n:ℝ)+1:=by exact_mod_cast weight_square n

theorem edge_rec (n:ℕ):hopping (n+1)*edgeMode (n+2)=1/2*edgeMode (n+1)-hopping n*edgeMode n:=by
  have h:=odd_flux (n+1);push_cast at h
  have hseq:((n:ℝ)+1+3/2)*oddSum (n+2)=2*((n:ℝ)+2)*oddSum (n+1)-((n:ℝ)+3/2)*oddSum n:=by linear_combination h-odd_flux n
  have hn:=ar_hop (n+1);push_cast at hn
  have hs:=real_weight_square (n+1);push_cast at hs
  apply (mul_left_cancel₀ (show 4*siteWeight (n+1)≠0 by positivity [weight_pos (n+1)]))
  unfold edgeMode
  linear_combination (oddSum (n+2))*hn+(oddSum n)*ar_hop n-2*oddSum (n+1)*hs+hseq

theorem edge_init:edgeMode 0=1 ∧ hopping 0*edgeMode 1=1/2:=by
  have ho:oddSum 1=4/3:=by norm_num [oddSum,sum_range_succ]
  have hz:siteWeight 0=1:=by norm_num [siteWeight]
  have h:=ar_hop 0;rw [hz] at h;norm_num at h
  constructor
  · norm_num [edgeMode,oddSum,hz]
  · unfold edgeMode;rw [ho];nlinarith only [h]

theorem poly_at_zero (n:ℕ):poly n 0=edgeMode n:=by
  induction n using Nat.twoStepInduction with
  | zero=>exact edge_init.1.symm
  | one=>rw [poly,smul_apply,middle_value,sub_zero];change (hopping 0)⁻¹*(1/2)=edgeMode 1;rw [←edge_init.2,←mul_assoc,inv_mul_cancel₀ (hopping_pos _).ne',one_mul]
  | more n ih ih'=>
    rw [poly];change (hopping (n+1))⁻¹*(middle 0*poly (n+1) 0-hopping n*poly n 0)=_
    rw [middle_value,sub_zero,ih,ih',←edge_rec,←mul_assoc,inv_mul_cancel₀ (hopping_pos _).ne',one_mul]

theorem poly_reflection (n:ℕ)(x:ℝ):poly n (1-x)=(-1:ℝ)^n*poly n x:=by
  have hM:middle (1-x)= -middle x:=by rw [middle_value,middle_value];ring
  induction n using Nat.twoStepInduction with
  | zero=>simp [poly]
  | one=>simp [poly,hM,smul_eq_mul]
  | more n ih ih'=>
    change (hopping (n+1))⁻¹*(middle (1-x)*poly (n+1) (1-x)-hopping n*poly n (1-x))= (-1:ℝ)^(n+2)*((hopping (n+1))⁻¹*(middle x*poly (n+1) x-hopping n*poly n x))
    rw [hM,ih,ih',pow_succ (n:=n+1),pow_succ (n:=n)];ring

theorem poly_at_one (n:ℕ):poly n 1=(-1:ℝ)^n*edgeMode n:=by simpa only [sub_zero,poly_at_zero] using poly_reflection n 0

theorem site_soft_edges (n:ℕ):
    Tendsto (fun x:ℝ=>siteShape n x*Real.log x^2) (𝓝[>] 0) (𝓝 (32*edgeMode n^2)) ∧
    Tendsto (fun x:ℝ=>siteShape n x*Real.log (1-x)^2) (𝓝[<] 1) (𝓝 (32*edgeMode n^2)):=by
  have h₀:=(((poly n).continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).pow 2
  have h₁:=(((poly n).continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))).pow 2
  have hl:=h₀.mul density_soft_edges.1;rw [poly_at_zero,mul_comm] at hl
  have hu:=h₁.mul density_soft_edges.2;rw [poly_at_one,mul_pow,←pow_mul,Nat.mul_comm,pow_mul] at hu;norm_num at hu;rw [mul_comm] at hu
  exact ⟨hl.congr' (Eventually.of_forall (fun x=>by unfold siteShape;ring)),hu.congr' (Eventually.of_forall (fun x=>by unfold siteShape;ring))⟩

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.site_soft_edges
