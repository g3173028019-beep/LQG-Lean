import LQG.Canonical.WilsonSpatialVariance
import LQG.Canonical.WilsonVacuumNoLimit
import Mathlib.Data.Fintype.Pi

/-! Fixed physical-volume smearing in a concrete unit cube of ℝ³.
At spacing h=1/d there are d³ distinct positively oriented horizontal
plaquettes, one per cell. Summing with the Riemann volume h³ does not cure
the divergence: any scalar subtraction leaves variance exactly d⁵/4. -/
namespace LQG.Canonical.Plaquette.Lattice
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Cubic Finset MeasureTheory Filter Topology
noncomputable section

def origin (d:ℕ) : (Fin 3→Fin d) ↪ Vertex where
  toFun k i := ((k i).val : ℤ)
  inj' := by
    intro a b h; funext i; apply Fin.ext
    have hi : (((a i).val:ℕ):ℤ)=(((b i).val:ℕ):ℤ) := congrFun h i
    exact_mod_cast hi

def cube (d:ℕ) : Finset Vertex := univ.map (origin d)
theorem cube_card (d:ℕ) : (cube d).card=d^3 := by simp [cube]

theorem coordinate_range {d:ℕ} (hd:0<d) {p:Vertex} (hp:p∈cube d) (i:Fin 3) :
    0≤(p i:ℝ)/(d:ℝ) ∧ (p i:ℝ)/(d:ℝ)<1 := by
  obtain ⟨k,_,rfl⟩ := mem_map.1 hp
  have h : 0<(d:ℝ):=by exact_mod_cast hd
  change 0≤((k i).val:ℝ)/d ∧ ((k i).val:ℝ)/d<1
  constructor
  · positivity
  · exact (div_lt_one h).2 (by exact_mod_cast (k i).isLt)

def cubeEnergy (d:ℕ) := spatial (cube d) (fun _=>((d:ℝ)^3)⁻¹) (((d:ℝ)⁻¹)^2)

theorem cube_energy (d:ℕ) (hd:0<d) (c:ℝ) :
    (∫ a,(cubeEnergy d a-c)^2 ∂Eμ)=((d:ℝ)^4-c)^2+(d:ℝ)^5/4 := by
  rw [cubeEnergy,spatial_norm]; simp [cube_card]
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  field_simp

theorem cube_regular (n:ℕ) (c:ℝ) : Continuous (fun a:Config=>cubeEnergy (2^n) a-c) := by
  simp only [cubeEnergy,spatial]
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum; intro p hp
  apply Continuous.const_mul; unfold deficit
  change Continuous (fun a=>(1-W p a)/_)
  exact (continuous_const.sub (contW p)).div_const _

theorem cube_projective (n:ℕ) (c:ℝ) :
    (∫ a,(cubeEnergy (2^n) (a n)-c)^2 ∂Cubic.μ)=((16:ℝ)^n-c)^2+(32:ℝ)^n/4 := by
  have hm:=integral_map (marginal n).measurable.aemeasurable
    (((cube_regular n c).pow 2).aestronglyMeasurable (μ:=Cubic.μ.map (fun a=>a n)))
  rw [(marginal n).map_eq] at hm
  have h:=hm.symm.trans (cube_energy (2^n) (by positivity) c)
  have e (k:ℕ) : ((2:ℝ)^n)^k=((2:ℝ)^k)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,e 4,e 5,Pi.pow_apply,
    show (2:ℝ)^4=16 by norm_num,show (2:ℝ)^5=32 by norm_num] using h

theorem volume_no_L2_convergence (c : ℕ→ℝ) : ¬∃ F : ℕ→Lp ℝ 2 Cubic.μ,
    (∀ n,F n =ᵐ[Cubic.μ] fun a=>cubeEnergy (2^n) (a n)-c n) ∧
    ∃ G:Lp ℝ 2 Cubic.μ,Tendsto F atTop (𝓝 G) := by
  rintro ⟨F,rep,G,conv⟩
  have norm (n:ℕ): ‖F n‖^2 = ((16:ℝ)^n-c n)^2+(32:ℝ)^n/4 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,←cube_projective]; apply integral_congr_ae
    filter_upwards [rep n] with a h; simp [h,Real.norm_eq_abs,sq_abs]
  have div : Tendsto (fun n:ℕ=>(32:ℝ)^n/4) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(32:ℝ))).atTop_div_const (by norm_num)
  have big : Tendsto (fun n:ℕ=>‖F n‖^2) atTop atTop :=
    tendsto_atTop_mono (fun n=>by rw [norm]; linarith [sq_nonneg ((16:ℝ)^n-c n)]) div
  exact not_tendsto_nhds_of_tendsto_atTop big _ (conv.norm.pow _)

#print axioms cube_projective
#print axioms volume_no_L2_convergence
end
end LQG.Canonical.Plaquette.Lattice
