import LQG.Continuum.HanRectangularStretch
/-! A 2×2×2×2 signed Lorentzian seed works for either cap parity,
by its actual transverse Z₂ characters. Its arbitrary subunit
exponential rate lifts to any positive-even four-period geometry. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect RectFlux
def binaryCoord (k:Fin 3):Four 0 0 0 0→+ZMod 2:=
 let p:Triple 0 0 0→+ZMod 2:=![AddMonoidHom.fst _ _,(AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _),
    (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)] k
 p.comp (AddMonoidHom.fst _ _)
theorem binary_generators (k:Fin 3)(i:Axis):
 binaryCoord k (generators 0 0 0 0 i)=if i=k.castSucc then 1 else 0:=by fin_cases k <;>fin_cases i <;>decide
theorem binary_checks:Checks (generators 0 0 0 0):=by
  intro i j;obtain ⟨k,ik,jk⟩:=missing_spatial i j
  refine ⟨k.castSucc,binaryCoord k,?_,?_,?_⟩ <;>simp only [binary_generators,ik,jk,ite_false,ite_true]
theorem integral_real_part {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}(h:Integrable f μ):
 (∫v,(f v).re ∂μ)=(∫v,f v ∂μ).re:=integral_re (𝕜:=ℂ) h
theorem seed_floor {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃L:ℝ,0<L ∧ L ≤ 1 ∧ ∀ᶠm:ℕ in atTop,rectFloor 0 0 0 0 m t g (L*s^m):=by
  let δ:=generators 0 0 0 0
  obtain ⟨K,kp,Z⟩:=vacuum_subexponential ht δ g sp s1
  obtain ⟨B,r,_,rp,r1,sg⟩:=rectangular_sign binary_checks ht nt g
  have cv:Tendsto (fun m:ℕ=>B*r^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul B
  let L:=min 1 (K/2);have lp:0<L:=lt_min one_pos (by positivity);have l1:L ≤ 1:=min_le_left .. 
  refine ⟨L,lp,l1,?_⟩
  filter_upwards [cv.eventually_lt_const (by norm_num:(0:ℝ)<1/2),sg,eventually_ge_atTop (1:ℕ)] with m close h hm
  have A:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (Z m hm)
  rw [ENNReal.toReal_ofReal (mul_nonneg kp.le (pow_nonneg sp.le _))] at A
  have ap:=absMass_real_pos ht δ g hm
  have d:1/2 ≤ meanSign δ t g m:=by linarith only [h.2,close]
  have zz:=(le_div_iff₀ ap).mp d
  have hZ:L*s^m ≤ rectangle 0 0 0 0 m t g:=by
    change _ ≤ (∫Y,fullModel δ (3*m+1) (t^3/4) g Y ∂siteMeasure _).re
    let f:=fullModel δ (3*m+1) (t^3/4) g
    have I:Integrable f (siteMeasure (Four 0 0 0 0)):=full_L1 δ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g
    rw [←integral_real_part I]
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 (K/2)) (pow_nonneg sp.le _)).trans (by linarith only [A,zz])
  have u0:0 ≤ L*s^m:=by positivity
  have u1:L*s^m ≤ 1:=mul_le_one₀ l1 (pow_nonneg sp.le _) (pow_le_one₀ sp.le s1.le)
  apply le_trans _ hZ
  change (L*s^m)^16 ≤ L*s^m
  rw [show (16:ℕ)=15+1 by decide,pow_succ]
  exact mul_le_of_le_one_left u0 (pow_le_one₀ u0 u1)
theorem global_even_floor {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃D:ℝ,0<D ∧ ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,rectFloor a b c d m t g (D*(s^16)^m):=by
  obtain ⟨L,lp,_,h⟩:=seed_floor ht nt g sp s1
  refine ⟨L^16/stretchCost^15,div_pos (pow_pos lp _) (pow_pos stretch_pos _),?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with m seed hm;intro a b c d
  have Q:=all_even_from_seed ht g hm (mul_pos lp (pow_pos sp _)) seed a b c d
  have eq:nextBase (nextBase (nextBase (nextBase (L*s^m))))=(L^16/stretchCost^15)*(s^16)^m:=by
    simp only [nextBase,div_pow,mul_pow,←pow_mul]
    rw [show m*2*2*2*2=16*m by omega]
    field_simp [stretch_pos.ne'] <;>ring
  rwa [eq] at Q
#print axioms binary_checks
#print axioms global_even_floor
end LQG.Continuum.HanBulk

