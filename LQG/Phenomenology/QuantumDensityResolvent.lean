import LQG.Phenomenology.QuantumDensityAbel
import LQG.Phenomenology.QuantumDensitySpectrumType

/-! # Exact volume-ground-site resolvent for the quantum matter density
D = V⁻¹pφ²V⁻¹/(2ρ_c), on the positive ε=0 sLQC volume lattice.
For λ=(1-(q+q⁻¹)/2)/2, 0<|q|<1, the resolvent's 00 entry is
−8 q F₁(q²)/F₀(q²). We construct the ℓ² Weyl solution from the
actual off-diagonal coefficients and prove the exact boundary source. -/
namespace LQG.Phenomenology.DensityWeyl
open LQG.Phenomenology.QuantumDensity
open Real Filter Set
open scoped Topology ENNReal
noncomputable section

def siteWeight (j:ℕ):ℝ:=sqrt ((j+1:ℕ):ℝ)
def ampTape (q:ℂ)(j:ℕ):ℂ:=(siteWeight j:ℂ)*mode q (j+1)
def energy (q:ℂ):ℂ:=(1-joukowski q)/2

theorem weight_pos (n:ℕ):0<siteWeight n:=sqrt_pos.mpr (by positivity)
theorem weight_square (j:ℕ):(siteWeight j:ℂ)^2=((j:ℂ)+1):=by
  have hr:(siteWeight j)^2=(j:ℝ)+1:=by unfold siteWeight;rw [sq_sqrt (by positivity)];push_cast;rfl
  exact_mod_cast hr

theorem ampTape_mem {q:ℂ}(hq:‖q‖<1): Memℓp (ampTape q) 2:=by
  have hw:‖q^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  let r:=‖q‖^2
  have hr:‖r‖<1:=by change |‖q‖^2|<1;rw [abs_of_nonneg (sq_nonneg _)];simpa only [norm_pow] using hw
  let B:=(1-‖q^2‖)⁻¹
  have hs:Summable (fun k:ℕ=>(k:ℝ)*r^k):=by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hh:=((summable_nat_add_iff 1).mpr hs).mul_right (B^2)
  apply Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply hh.of_nonneg_of_le (fun k=>sq_nonneg _);intro k
  change ‖(siteWeight k:ℂ)*(q^(k+1)*expansion (k+1) 0 (q^2))‖^2≤(↑(k+1):ℝ)*r^(k+1)*B^2
  simp only [norm_mul,norm_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_pos (weight_pos k)]
  have hsk:siteWeight k^2=((k+1:ℕ):ℝ):=sq_sqrt (by positivity)
  rw [hsk]
  have hh:=pow_le_pow_left₀ (norm_nonneg _) (series_bound (k+1) 0 hw) 2
  rw [show (‖q‖^(k+1))^2=r^(k+1) by unfold r;rw [←pow_mul,←pow_mul,Nat.mul_comm]]
  calc
    _=((k+1:ℕ):ℝ)*r^(k+1)*‖expansion (k+1) 0 (q^2)‖^2:=by push_cast;ring
    _≤_:=mul_le_mul_of_nonneg_left hh (by dsimp [r];positivity)

def vector {q:ℂ}(hq:‖q‖<1):Hilb:=⟨ampTape q,ampTape_mem hq⟩

theorem hop_weight (n:ℕ):4*(hopping n:ℂ)*(siteWeight n:ℂ)*(siteWeight (n+1):ℂ)=(n:ℂ)+3/2:=by
  have hr:4*hopping n*siteWeight n*siteWeight (n+1)=(n:ℝ)+3/2:=by
    unfold siteWeight hopping edge;push_cast;field_simp;ring
  simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using congrArg Complex.ofReal hr

theorem driven_vector {q:ℂ}(h0:q≠0)(hq:‖q‖<1):
    (algebraMap ℂ (Hilb→L[ℂ]Hilb) (energy q)-dimensionlessDensity) (vector hq)=(-mode q 0/8) • eye 0:=by
  rw [Algebra.algebraMap_eq_smul_one];apply lp.ext;funext j
  change (energy q)*ampTape q j-dimensionlessDensity (vector hq) j=(-mode q 0/8)*(eye 0 j)
  cases j with
  | zero=>
    rw [boundary_row];change energy q*ampTape q 0-((1/2)*ampTape q 0-(hopping 0:ℂ)*ampTape q 1)=(-mode q 0/8)*(lp.single (E:=fun _:ℕ=>ℂ) 2 0 1 0)
    rw [lp.single_apply_self];unfold ampTape energy
    have h00:siteWeight 0=1:=by norm_num [siteWeight]
    have hh:=hop_weight 0;rw [h00] at hh;norm_num at hh
    rw [h00,Complex.ofReal_one,one_mul];linear_combination -(mode_row h0 hq 0)/4+mode q 2*hh/4
  | succ j=>
    rw [interior_row];change _=(_ : ℂ)*lp.single (E:=fun _:ℕ=>ℂ) 2 0 1 (j+1)
    rw [lp.single_apply_ne _ _ _ (by omega),mul_zero]
    change energy q*ampTape q (j+1)-((1/2)*ampTape q (j+1)-(hopping j:ℂ)*ampTape q j-(hopping (j+1):ℂ)*ampTape q (j+2))=0
    apply mul_left_cancel₀ (show 4*(siteWeight (j+1):ℂ)≠0 by exact mul_ne_zero (by norm_num) (by exact_mod_cast (weight_pos _).ne'))
    rw [mul_zero];unfold ampTape energy
    have hs:=weight_square (j+1);push_cast at hs
    have hm:=mode_row h0 hq (j+1);push_cast at hm
    have ha:=hop_weight (j+1);push_cast at ha
    linear_combination -hm+mode q (j+1)*hop_weight j+mode q (j+3)*ha-2*joukowski q*mode q (j+2)*hs

theorem resolvent_site {q:ℂ}(h0:q≠0)(hq:‖q‖<1)(hr:energy q∈resolventSet ℂ dimensionlessDensity):
    resolvent dimensionlessDensity (energy q) (eye 0) 0= -8*q*expansion 1 0 (q^2)/expansion 0 0 (q^2):=by
  let A:=algebraMap ℂ (Hilb→L[ℂ]Hilb) (energy q)-dimensionlessDensity
  let G:=resolvent dimensionlessDensity (energy q)
  have hGA:G*A=1:=(spectrum.resolvent_eq_iff_mul_right_eq_one hr).mp rfl
  have hv:=congrArg G (driven_vector h0 hq)
  have hi:G (A (vector hq))=vector hq:=by change (G*A) (vector hq)=_;rw [hGA];rfl
  change G (A (vector hq))=G _ at hv;rw [hi,map_smul] at hv
  have h:=congrArg (fun f:Hilb=>f 0) hv
  change ampTape q 0= (-mode q 0/8)*G (eye 0) 0 at h
  have hw:‖q^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  norm_num [ampTape,siteWeight,mode] at h
  change G (eye 0) 0=_
  field_simp [disk_denominator hw];linear_combination 8*h

theorem nonreal_resolvent {v:ℂ}(h:v.im≠0):v∈resolventSet ℂ dimensionlessDensity:=by
  have hD:dimensionlessDensity.IsPositive:=ContinuousLinearMap.isPositive_adjoint_comp_self diffusionOp
  rw [spectrum.mem_resolventSet_iff,←spectrum.notMem_iff]
  rw [←hD.isSelfAdjoint.spectrumRestricts.algebraMap_image]
  rintro ⟨r,_,rfl⟩;exact h rfl

end
end LQG.Phenomenology.DensityWeyl
#print axioms LQG.Phenomenology.DensityWeyl.resolvent_site
