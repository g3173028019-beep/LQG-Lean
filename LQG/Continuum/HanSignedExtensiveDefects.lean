import LQG.Continuum.HanSignedEvenBulkPressure
import LQG.Continuum.HanUniformAbsoluteBulk
/-! Intensive defects of the actual signed Lorentzian integral remain
exponentially unlikely in total variation after normalization by its
signed partition function. No smallness of a single bad face, or of
the total-variation distance between signed and absolute laws, follows. -/
noncomputable section
open Real MeasureTheory Finset Set Filter
open scoped Topology ENNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem even_total_variation {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){q:ℝ}(q1:1<q):
 ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,let δ:=generators a b c d;let V:=vbox a b c d
 (absMass δ t g m).toReal ≤ q^(m*V)*rectangle a b c d m t g:=by
  have qp:0<q:=lt_trans zero_lt_one q1
  have half:0<log q/2:=half_pos (log_pos q1)
  filter_upwards [uniform_absolute_bulk.{0} ht g half,uniform_even_signed_bulk ht nt g half,eventually_ge_atTop (1:ℕ)] with m A S hm
  intro a b c d δ V
  have aa:=A (Four a b c d) δ;rw [four_card] at aa
  have sz:=S a b c d
  apply (log_le_log_iff (absMass_real_pos ht δ g hm) (mul_pos (pow_pos qp _) sz.1)).mp
  rw [log_mul (pow_pos qp _).ne' sz.1.ne',log_pow,Nat.cast_mul]
  dsimp only [V]
  linarith only [(abs_le.mp aa).2,(abs_le.mp sz.2).1]
theorem signed_extensive_defects {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){c:ℝ}(c1:c<1)(k:ℕ):
 ∃r:ℝ,0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,∀a b d e:ℕ,let δ:=generators a b d e;let V:=vbox a b d e
 let W:=rectangle a b d e m t g;let E:=populated δ g c k
 (tailMass δ t g m E).toReal ≤ r^(m*V)*W:=by
  obtain ⟨ρ,rp,r1,P⟩:=uniform_extensive_defects.{0} ht g c1 k
  obtain ⟨r,rr,r1'⟩:=exists_between r1
  have q1:1<r/ρ:=(one_lt_div rp).mpr rr
  refine ⟨r,rp.trans rr,r1',?_⟩
  filter_upwards [P,even_total_variation ht nt g q1,eventually_ge_atTop (1:ℕ)] with m rare bound hm
  intro a b d e δ V W E
  have I:=rare (Four a b d e) δ
  rw [absProbability,four_card] at I
  have s:= (div_le_iff₀ (absMass_real_pos ht δ g hm)).mp I
  have zz:=mul_le_mul_of_nonneg_left (bound a b d e) (pow_nonneg rp.le (m*V))
  have id:ρ*(r/ρ)=r:=by field_simp
  calc _ ≤ ρ^(m*V)*(absMass δ t g m).toReal:=s
       _ ≤ ρ^(m*V)*((r/ρ)^(m*V)*W):=zz
       _ = r^(m*V)*W:=by rw [←mul_assoc,←mul_pow,id]
theorem signed_rare_insertions {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){c:ℝ}(c1:c<1)(k:ℕ):
 ∃r:ℝ,0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,∀a b d e:ℕ,let X:=Four a b d e;let δ:=generators a b d e
 let W:=rectangle a b d e m t g;let E:=populated δ g c k
 ∀B:CubeStar.Field X→ℂ,Measurable B→(∀x,‖B x‖ ≤ 1)→
 ‖∫x in E,B x*fullModel δ (3*m+1) (t^3/4) g x ∂siteMeasure X‖/W ≤ r^(m*vbox a b d e):=by
  obtain ⟨r,rp,r1,H⟩:=signed_extensive_defects ht nt g c1 k
  refine ⟨r,rp,r1,?_⟩
  filter_upwards [H,uniform_even_signed_bulk ht nt g (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m R Z hm
  intro a b d e X δ W E B _hb hB
  let f:=fullModel δ (3*m+1) (t^3/4) g
  have fi:=full_L1 δ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g
  have A:Integrable f ((siteMeasure X).restrict E):=fi.restrict
  apply (div_le_iff₀ (Z a b d e).1).mpr
  apply le_trans _ (R a b d e)
  calc _ ≤ ∫x in E,‖B x*f x‖ ∂siteMeasure X:=norm_integral_le_integral_norm _
       _ ≤ ∫x in E,‖f x‖ ∂siteMeasure X:=integral_mono_of_nonneg (Eventually.of_forall (fun x=>norm_nonneg _)) A.norm
         (Eventually.of_forall (fun x=>by simpa only [norm_mul] using mul_le_of_le_one_left (norm_nonneg (f x)) (hB x)))
       _ = _:=integral_norm_eq_lintegral_eNorm A.aestronglyMeasurable
#print axioms even_total_variation
#print axioms signed_rare_insertions
end LQG.Continuum.HanBulk
