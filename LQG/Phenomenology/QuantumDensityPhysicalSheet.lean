import LQG.Phenomenology.QuantumDensityResolvent
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The physical upper-half-plane resolvent extends to the open band
For 0<x<1 the physical inverse Joukowski map is the branch with
q(x)=1−2x+2i√(x(1−x)). At nearby energies with Im v>0 it maps
inside the convergence disk. The lattice diagonal therefore has an
actual unrestricted nontangential *and tangential* limit from above. -/
namespace LQG.Phenomenology.DensityWeyl
open LQG.Phenomenology.QuantumDensity
open Complex Filter Set
open scoped Topology
noncomputable section

def root (v:ℂ):ℂ:=(v*(1-v))^(1/2:ℂ)
def coordinate (v:ℂ):ℂ:=1-2*v+2*I*root v
def siteResponse (v:ℂ):ℂ:=resolvent dimensionlessDensity v (eye 0) 0
def limitingResponse (q:ℂ):ℂ:=-8*q*boundaryNumerator 1 (q^2)/boundaryNumerator 0 (q^2)

theorem root_sq (v:ℂ):root v^2=v*(1-v):=by
  unfold root;rw [←Complex.cpow_mul_nat];norm_num

theorem coordinate_inverse (v:ℂ):coordinate v*(1-2*v-2*I*root v)=1:=by
  unfold coordinate;linear_combination -4*I^2*(root_sq v)-4*v*(1-v)*(Complex.I_sq)

theorem coordinate_ne (v:ℂ):coordinate v≠0:=by
  intro h;have hh:=coordinate_inverse v;rw [h,zero_mul] at hh;exact zero_ne_one hh

theorem energy_coordinate (v:ℂ):energy (coordinate v)=v:=by
  have hi:(coordinate v)⁻¹=1-2*v-2*I*root v:=by
    apply mul_left_cancel₀ (coordinate_ne v);rw [mul_inv_cancel₀ (coordinate_ne v),coordinate_inverse]
  unfold energy joukowski;rw [hi];unfold coordinate;ring

theorem root_real {x:ℝ}(hx:0<x)(h1:x<1):root (x:ℂ)=(Real.sqrt (x*(1-x)):ℂ):=by
  have h:0<x*(1-x):=mul_pos hx (sub_pos.mpr h1)
  unfold root;rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow h.le];push_cast;rfl

theorem coordinate_at_band {x:ℝ}(hx:0<x)(h1:x<1):
    (coordinate x).im=2*Real.sqrt (x*(1-x)) ∧ ‖coordinate x‖=1 ∧ ((coordinate x)^2).re<1:=by
  have hs:0<Real.sqrt (x*(1-x)):=Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr h1))
  have hsq:=Real.sq_sqrt hs.le
  have u:coordinate x=(1-2*x:ℝ)+((2*Real.sqrt (x*(1-x)):ℝ):ℂ)*I:=by
    unfold coordinate;rw [root_real hx h1];push_cast;ring
  have hi:(coordinate x).im=2*Real.sqrt (x*(1-x)):=by rw [u];simp
  have hr:(coordinate x).re=1-2*x:=by rw [u];simp
  have he:‖coordinate x‖^2=1:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hi,hr];nlinarith [Real.sq_sqrt (mul_pos hx (sub_pos.mpr h1)).le]
  refine ⟨hi,by nlinarith [norm_nonneg (coordinate x)],?_⟩
  rw [sq,Complex.mul_re,hi,hr];nlinarith [Real.sq_sqrt (mul_pos hx (sub_pos.mpr h1)).le,sq_pos_of_pos hs]

theorem coordinate_continuous {x:ℝ}(hx:0<x)(h1:x<1):ContinuousAt coordinate (x:ℂ):=by
  have hp:((x:ℂ)*(1-x))∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr;left;simpa using mul_pos hx (sub_pos.mpr h1)
  have hb:ContinuousAt (fun v:ℂ=>v*(1-v)) (x:ℂ):=continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
  have hr:ContinuousAt root (x:ℂ):=(continuousAt_cpow_const (b:=(1/2:ℂ)) hp).tendsto.comp hb.tendsto
  have hl:ContinuousAt (fun v:ℂ=>1-2*v) (x:ℂ):=continuousAt_const.sub (continuousAt_id.const_mul 2)
  exact hl.add (hr.const_mul (2*I))

theorem energy_im (q:ℂ): (energy q).im=q.im*(1/‖q‖^2-1)/4:=by
  unfold energy joukowski
  simp only [div_ofNat_im,Complex.sub_im,Complex.one_im,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq];ring

theorem upper_goes_inside {v:ℂ}(hv:0<v.im)(hq:0<(coordinate v).im):‖coordinate v‖<1:=by
  have hn:0<‖coordinate v‖:=norm_pos_iff.mpr (coordinate_ne _)
  have h:=energy_im (coordinate v);rw [energy_coordinate] at h
  by_contra! he
  have he':1≤‖coordinate v‖^2:=by nlinarith [sq_nonneg (‖coordinate v‖-1)]
  have h' :1/‖coordinate v‖^2≤1:=(div_le_one (sq_pos_of_pos hn)).mpr he'
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr h')]

theorem ratio_at_disk {v:ℂ}(hv:0<v.im)(hq:0<(coordinate v).im):
    siteResponse v=limitingResponse (coordinate v):=by
  let q:=coordinate v
  have hq':‖q‖<1:=upper_goes_inside hv hq
  have he:energy q=v:=energy_coordinate _
  have hr:energy q∈resolventSet ℂ dimensionlessDensity:=by rw [he];exact nonreal_resolvent hv.ne'
  have hres:=resolvent_site (coordinate_ne v) hq' hr
  rw [he] at hres
  have hw:‖q^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hq' (by decide)
  have hn:1-q^2≠0:=sub_ne_zero.mpr (by intro hh;rw [←hh,norm_one] at hw;exact (lt_irrefl _ hw))
  change _=limitingResponse q
  rw [show siteResponse v= -8*q*expansion 1 0 (q^2)/expansion 0 0 (q^2) from hres,limitingResponse,boundary_in_disk 0 hw,boundary_in_disk 1 hw]
  field_simp

theorem upper_boundary_value {x:ℝ}(hx:0<x)(h1:x<1):
  Tendsto siteResponse (𝓝[{v:ℂ|0<v.im}] (x:ℂ)) (𝓝 (limitingResponse (coordinate x))):=by
  let L:=𝓝[{v:ℂ|0<v.im}] (x:ℂ)
  have hc:=coordinate_continuous hx h1
  obtain ⟨hi,hn,hr⟩:=coordinate_at_band hx h1
  have hqi:0<(coordinate x).im:=by rw [hi];exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr h1)))
  have hq:Tendsto coordinate L (𝓝 (coordinate x)):=hc.tendsto.mono_left nhdsWithin_le_nhds
  have hi':∀ᶠ v in L,0<(coordinate v).im:= (Complex.continuous_im.continuousAt.tendsto.comp hq).eventually (lt_mem_nhds hqi)
  have hUpper:∀ᶠ v in L,0<v.im:=self_mem_nhdsWithin
  have hdisk:∀ᶠ v in L,‖coordinate v‖<1:=(hUpper.and hi').mono (fun v h=>upper_goes_inside h.1 h.2)
  have hq2:Tendsto (fun v=>coordinate v^2) L (𝓝[{w:ℂ|‖w‖≤1}] ((coordinate x)^2)):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨hq.pow 2,?_⟩
    filter_upwards [hdisk] with v hv;change ‖_‖≤1;rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hv.le
  have he:‖coordinate x^2‖≤1:=by rw [norm_pow,hn,one_pow]
  have ha (n:ℕ):Tendsto (fun v=>boundaryNumerator n (coordinate v^2)) L (𝓝 (boundaryNumerator n (coordinate x^2))):=(boundary_continuous n _ he).tendsto.comp hq2
  have ha0:boundaryNumerator 0 ((coordinate x)^2)≠0:=by intro hh;have hh':=boundary_positive 0 he hr;rw [hh,Complex.zero_re] at hh';exact (lt_irrefl _ hh')
  apply (((hq.const_mul (-8)).mul (ha 1)).div (ha 0) ha0).congr'
  filter_upwards [hUpper,hi'] with v huv hiv;exact (ratio_at_disk huv hiv).symm

end
end LQG.Phenomenology.DensityWeyl
#print axioms LQG.Phenomenology.DensityWeyl.upper_boundary_value
