import LQG.Continuum.HanUniformPocket
/-! A cutoff-independent *open* subset of the original pinned SL₂(C)
field space. This gives a subexponential lower bound on the full absolute
partition function without postulating a Gaussian saddle or sign behavior.
The constants here need not hold uniformly in the number of sites. -/
noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
def nfaces(V:Type*)[Fintype V]:ℕ:=6*Fintype.card V
theorem full_open_pocket {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){x:ℝ}(xx:0<x)(x1:x<1):
 ∃W:Set (CubeStar.Field V),IsOpen W ∧ (1:CubeStar.Field V)∈W ∧ ∀X∈W,∀m:ℕ,1 ≤ m→
  (x^m/4)^nfaces V ≤ ‖fullModel δ (3*m+1) (t^3/4) g X‖:=by
  obtain ⟨L,b,hb,b1,hp,K⟩:=physical_rows
  let a:=max b (max (100/101:ℝ) x)
  have a1:a<1:=max_lt b1 (max_lt (by norm_num) x1)
  let W:Set (CubeStar.Field V):=⋂p:V×Plane×Fin (3*L+2),{X|a<rows δ g p.1 p.2.1 X p.2.2.val}
  have op:IsOpen W:=isOpen_iInter_of_finite (fun p=>isOpen_lt continuous_const (rows_cont δ g p.1 p.2.1 _))
  have mem:(1:CubeStar.Field V)∈W:=by apply Set.mem_iInter.mpr;intro p;change a<rows δ g p.1 p.2.1 1 _;rw [rows_unit];exact a1
  refine ⟨W,op,mem,?_⟩;intro X hX m hm
  have low(v:V)(d:Plane)(i:ℕ)(hi:i ≤ 3*L+1):a ≤ rows δ g v d X i:=
    (show a<rows δ g v d X i from Set.mem_iInter.mp hX (v,d,⟨i,by omega⟩)).le
  have face(v:V)(d:Plane):x^m/4 ≤ ‖microFace δ (3*m+1) (t^3/4) g v d (pinned X) 1‖:=by
    have hx:=low v d 0 (by omega)
    have px:x ≤ rows δ g v d X 0:=(le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have n:100/101 ≤ rows δ g v d X 0:=(le_max_left _ _).trans ((le_max_right _ _).trans hx)
    let R:=rows δ g v d X
    have B:=averaged_lower ht hm K (z:=R) (rows_bound δ g v d X) n hb b1.le (fun i h=> (le_max_left _ _).trans (low v d i h)) hp
    rw [rows_average,Complex.norm_real,Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ xx.le px m) (by norm_num)).trans (B.trans (le_abs_self _))
  unfold fullModel microModel;rw [norm_prod];simp_rw [norm_prod]
  calc _=∏v:V,∏d:Plane,x^m/4:=by simp only [Finset.prod_const,Finset.card_univ,Plane,Fintype.card_fin,←pow_mul,nfaces]
       _ ≤ _:=by
         apply Finset.prod_le_prod₀ (fun v _=>Finset.prod_nonneg (fun d _=>by positivity))
         intro v _
         apply Finset.prod_le_prod₀ (fun d _=>by positivity)
         intro d _
         exact face v d
theorem near_unit_rate {s:ℝ}(p:0<s)(u:s<1)(D:ℕ):∃x:ℝ,0<x ∧ x<1 ∧ s<x^D:=by
  let e:ℝ:=(1-s)/(2*((D:ℝ)+1))
  have epos:0<e:=by unfold e;positivity
  have h:(2*((D:ℝ)+1))*e=1-s:=by unfold e;field_simp
  have de:0 ≤ (D:ℝ)*e:=by positivity
  have el:e<1:=by nlinarith only [h,p,de]
  refine ⟨1-e,by linarith,by linarith,?_⟩
  have q:=one_add_mul_le_pow (a:= -e) (by linarith) D
  rw [sub_eq_add_neg];nlinarith only [q,h,epos]
def absMass (δ:Axis→V)(t g:ℝ)(m:ℕ):ℝ≥0∞:=∫⁻X,‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ ∂siteMeasure V
theorem vacuum_subexponential {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){s:ℝ}(ps:0<s)(s1:s<1):
 ∃C:ℝ,0<C ∧ ∀m:ℕ,1 ≤ m→ENNReal.ofReal (C*s^m) ≤ absMass δ t g m:=by
  obtain ⟨x,px,x1,sx⟩:=near_unit_rate ps s1 (nfaces V)
  obtain ⟨W,op,one,P⟩:=full_open_pocket ht δ g px x1
  let μ:=siteMeasure V
  letI : Measure.IsOpenPosMeasure starHaar:=by unfold starHaar;infer_instance
  letI : Measure.IsOpenPosMeasure μ:=by unfold μ siteMeasure;infer_instance
  have w:0<μ W:=op.measure_pos μ ⟨1,one⟩
  let e:=min 1 (μ W)
  have ep:0<e:=lt_min (by norm_num) w
  have ef:e≠⊤:=(lt_of_le_of_lt (min_le_left ..) ENNReal.one_lt_top).ne
  let D:=nfaces V
  refine ⟨e.toReal/(4:ℝ)^D,by exact div_pos (ENNReal.toReal_pos ep.ne' ef) (by positivity),?_⟩
  intro m hm
  have G:ENNReal.ofReal ((x^m/4)^D)*μ W ≤ absMass δ t g m:=by
    calc _=∫⁻X in W, ENNReal.ofReal ((x^m/4)^D) ∂μ:=by rw [setLIntegral_const]
         _ ≤ ∫⁻X in W,‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ ∂μ:=by
           apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (μ:=μ) op.measurableSet] with X hX
           rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (P X hX m hm)
         _ ≤ _:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
  apply le_trans _ G
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_toReal ef]
  have E:ENNReal.ofReal (s^m) ≤ ENNReal.ofReal ((x^D)^m):=ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ps.le sx.le m)
  calc e/ENNReal.ofReal ((4:ℝ)^D)*ENNReal.ofReal (s^m)  ≤  e/ENNReal.ofReal ((4:ℝ)^D)*ENNReal.ofReal ((x^D)^m):=by gcongr
       _=ENNReal.ofReal ((x^m/4)^D)*e:=by
         rw [div_pow,ENNReal.ofReal_div_of_pos (by positivity),←pow_mul,←pow_mul,Nat.mul_comm,div_eq_mul_inv,div_eq_mul_inv];ac_rfl
       _ ≤ _:=by gcongr;exact min_le_right ..
#print axioms full_open_pocket
#print axioms vacuum_subexponential
end LQG.Continuum.Pocket

