import LQG.Continuum.HanUniformCellPocket
/-! In contrast to a finite-lattice open neighborhood of unspecified
size, this common product set costs only a fixed factor per site.
The lower rate can be chosen arbitrarily close to one BEFORE choosing
a finite four-direction translation lattice. -/
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket Angular CenterResidue
theorem common_face_set {t:ℝ}(ht:t∈band)(g:ℝ){x:ℝ}(xp:0<x)(x1:x<1):
 ∃B:Set CubeStar.Config,IsOpen B ∧ (1:CubeStar.Config)∈B ∧
 ∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(X:CubeStar.Field V),
 (∀v,X v∈B)→∀m:ℕ,1 ≤ m→∀(v:V)(d:Plane),
 x^m/4≤‖microFace δ (3*m+1) (t^3/4) g v d (pinned X) 1‖:=by
  obtain ⟨L,b,hb,b1,hp,K⟩:=physical_rows
  let a:=max b (max (100/101:ℝ) x)
  have a1:a<1:=max_lt b1 (max_lt (by norm_num) x1)
  obtain ⟨B,op,e0,T⟩:=common_cell g L a1
  refine ⟨B,op,e0,?_⟩;intro V _ _ δ X Xb m hm v d
  have loc(i:ℕ)(h:i≤3*L+1):a≤rows δ g v d X i:=by
    rw [←cell_physical]
    exact (T (fun k=>X (v+siteStep δ d k)) (fun k=>Xb _) d i h).le
  have h:=loc 0 (by omega)
  have n:100/101≤rows δ g v d X 0:=(le_max_left _ _).trans ((le_max_right _ _).trans h)
  have y:x≤rows δ g v d X 0:=(le_max_right _ _).trans ((le_max_right _ _).trans h)
  have e:=averaged_lower ht hm K (z:=rows δ g v d X) (rows_bound δ g v d X) n hb b1.le (fun i h=>(le_max_left _ _).trans (loc i h)) hp
  rw [rows_average,Complex.norm_real,Real.norm_eq_abs]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ xp.le y m) (by norm_num)).trans (e.trans (le_abs_self _))
theorem uniform_vacuum {t:ℝ}(ht:t∈band)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃D:ℝ,0<D ∧ ∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(m:ℕ),1 ≤ m→
 ENNReal.ofReal ((D*s^m)^Fintype.card V)≤absMass δ t g m:=by
  obtain ⟨x,xp,x1,sx⟩:=near_unit_rate sp s1 6
  obtain ⟨B,op,e0,P⟩:=common_face_set.{u} ht g xp x1
  letI : Measure.IsOpenPosMeasure starHaar:=by unfold starHaar;infer_instance
  let e:=min 1 (starHaar B)
  have ep:0<e:=lt_min (by norm_num) (op.measure_pos _ ⟨1,e0⟩)
  have ef:e≠⊤:=(lt_of_le_of_lt (min_le_left ..) ENNReal.one_lt_top).ne
  let D:=e.toReal/(4:ℝ)^6
  have dp:0<D:=div_pos (ENNReal.toReal_pos ep.ne' ef) (by positivity)
  refine ⟨D,dp,?_⟩;intro V _ _ δ m hm
  let v:=Fintype.card V
  let f:=x^m/4;have fp:0<f:=div_pos (pow_pos xp _) (by norm_num)
  let C:=Set.univ.pi (fun _:V=>B)
  have meas:MeasurableSet C:=MeasurableSet.pi Set.countable_univ (fun _ _=>op.measurableSet)
  have size:siteMeasure V C=(starHaar B)^v:=by unfold siteMeasure C;rw [Measure.pi_pi];simp only [Finset.prod_const,Finset.card_univ,v]
  have low (X:CubeStar.Field V)(inC:X∈C):f^(6*v)≤‖fullModel δ (3*m+1) (t^3/4) g X‖:=by
    unfold fullModel microModel;rw [norm_prod];simp_rw [norm_prod]
    calc f^(6*v)=∏_:V,∏_:Plane,f:=by simp [v,←pow_mul]
         _≤_:=Finset.prod_le_prod₀ (fun _ _=>Finset.prod_nonneg (fun _ _=>fp.le))
          (fun v _=>Finset.prod_le_prod₀ (fun _ _=>fp.le) (fun d _=>P V δ X (fun k=>inC k (Set.mem_univ _)) m hm v d))
  have J:ENNReal.ofReal (f^(6*v))*(starHaar B)^v≤absMass δ t g m:=by
    rw [←size,←setLIntegral_const]
    calc _≤∫⁻X in C,‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ ∂siteMeasure V:=by
           apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (μ:=siteMeasure V) meas] with X h;rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (low X h)
         _≤_:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
  have r:D*s^m≤ f^6*e.toReal:=by
    have z:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le sx.le m) dp.le
    apply z.trans_eq;unfold D f;rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm 6 m];ring
  calc ENNReal.ofReal ((D*s^m)^v)≤ENNReal.ofReal ((f^6*e.toReal)^v):=ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg dp.le (pow_nonneg sp.le _)) r v)
       _=ENNReal.ofReal (f^(6*v))*e^v:=by rw [mul_pow,←pow_mul,ENNReal.ofReal_mul (pow_nonneg fp.le _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ef]
       _≤_:=by apply le_trans _ J;gcongr;exact min_le_right ..
#print axioms uniform_vacuum
end LQG.Continuum.HanBulk
