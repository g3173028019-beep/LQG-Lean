import LQG.Phenomenology.ThiemannRiggingShear

/-! # Normalized near-threshold preparation distinguishes the two constraints
For one and the same normalized triangular kinematic Fourier packet, the
quadratic spectral density diverges logarithmically, while the linear
positive-frequency density has a finite limit.  This is a statement
about the *same undressed kinematic input*, not about inequivalence of
the physical Hilbert spaces after their appropriate shell factors. -/
namespace LQG.Phenomenology.ThiemannRigging.Vertex
open Real Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

def quad(B t:ℝ):Set (ℝ×ℝ):={z| z∈triangle B ∧ |z.2^2-z.1^2|≤t}
def lin(B t:ℝ):Set (ℝ×ℝ):={z| z∈triangle B ∧ |z.2-z.1|≤t}

theorem quadratic_tube (B t:ℝ):quad B t=tube B id t:=by
  ext z;by_cases H:z∈triangle B
  · have p:0<z.1+z.2:=H.1
    simp only [quad,tube,mem_setOf_eq,H,true_and,id_eq]
    rw [show z.2^2-z.1^2=(z.2-z.1)*(z.1+z.2) by ring,abs_mul,abs_of_pos p]
  · simp [quad,tube,H]
theorem linear_tube (B t:ℝ):lin B t=tube B (fun _=>1) t:=by ext z;simp [lin,tube]

theorem radius_int {a b t:ℝ}(ha:0≤a)(hab:a≤b)(ht:0≤t){f:ℝ→ℝ}
    (H:∀v:ℝ,0<v→0<f v)(F:Measurable f):IntervalIntegrable (radius f t) volume a b:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply (integrableOn_const (C:=b) (s:=Ioc a b) (by simp)).mono'
    ((measurable_id.min (measurable_const.div F)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
  have p:0<v:=lt_of_le_of_lt ha hv.1
  have R:0≤radius f t v:=le_min p.le (div_nonneg ht (H _ p).le)
  rw [Real.norm_of_nonneg R];exact (min_le_left _ _).trans hv.2

theorem quadratic_area {B t:ℝ}(hB:0<B)(ht:0<t)(h:t≤B^2):
    plane.real (quad B t)=t/2+t*log (B/√t):=by
  have S:0<√t:=sqrt_pos.mpr ht
  have E:(√t)^2=t:=sq_sqrt ht.le
  have U:√t≤B:=(sqrt_le_iff.mpr ⟨hB.le,h⟩)
  have Z:=fun {a b:ℝ}(A:0≤a)(D:a≤b)=>radius_int A D ht.le (f:=id) (fun _ h=>h) measurable_id
  rw [quadratic_tube,actual_area B t id (fun _ h=>h) measurable_id hB.le ht.le,
      ←intervalIntegral.integral_add_adjacent_intervals (Z (le_refl 0) S.le) (Z S.le U)]
  have L:(∫v in (0:ℝ)..√t,radius id t v)=∫v in (0:ℝ)..√t,v:=by
    apply intervalIntegral.integral_congr_Ioo_of_le S.le;intro v hv
    change min v (t/v)=v
    apply min_eq_left;rw [le_div_iff₀ hv.1];nlinarith [sq_lt_sq' (by linarith [hv.1]: -√t<v) hv.2]
  have R:(∫v in √t..B,radius id t v)=∫v in √t..B,t*v⁻¹:=by
    apply intervalIntegral.integral_congr_Ioo_of_le U;intro v hv
    change min v (t/v)=t*v⁻¹
    rw [min_eq_right,div_eq_mul_inv]
    exact (div_le_iff₀ (S.trans hv.1)).mpr (by nlinarith [sq_lt_sq' (by linarith [hv.1]: -v<√t) hv.1])
  rw [L,R,integral_id,intervalIntegral.integral_const_mul,integral_inv_of_pos S hB,E]
  ring

theorem linear_area {B t:ℝ}(hB:0<B)(ht:0<t)(h:t≤B):
    plane.real (lin B t)=t*B-t^2/2:=by
  have Z:=fun {a b:ℝ}(A:0≤a)(D:a≤b)=>radius_int A D ht.le (f:=fun _=>1) (fun _ _=>zero_lt_one) measurable_const
  rw [linear_tube,actual_area B t (fun _=>1) (fun _ _=>zero_lt_one) measurable_const hB.le ht.le,
      ←intervalIntegral.integral_add_adjacent_intervals (Z (le_refl 0) ht.le) (Z ht.le h)]
  have L:(∫v in (0:ℝ)..t,radius (fun _=>1) t v)=∫v in (0:ℝ)..t,v:=by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le;intro v hv;simp [radius,min_eq_left hv.2.le]
  have R:(∫v in t..B,radius (fun _=>1) t v)=∫_ in t..B,t:=by
    apply intervalIntegral.integral_congr_Ioo_of_le h;intro v hv;simp [radius,min_eq_right hv.1.le]
  rw [L,R,integral_id,intervalIntegral.integral_const];simp only [smul_eq_mul];ring

theorem triangle_area {B:ℝ}(hB:0<B):plane.real (triangle B)=B^2/2:=by
  have E:lin B B=triangle B:=by
    ext z;constructor
    · exact And.left
    · intro h
      obtain ⟨_,cap,x,p⟩:=h
      exact ⟨h,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [←E,linear_area hB hB (le_refl B)];ring

/-- Spectral bucket divided by the squared norm of the kinematic packet;
the latter is the area of its momentum-space support. -/
def unitBucket(B t:ℝ)(s:Set (ℝ×ℝ)):ℝ:=plane.real s/(2*t*plane.real (triangle B))

theorem measured_contrast {B t:ℝ}(hB:0<B)(ht:0<t)(hq:t≤B^2)(hl:t≤B):
    unitBucket B t (quad B t)=((1/2:ℝ)+log (B/√t))/B^2 ∧
    unitBucket B t (lin B t)=(B-t/2)/B^2:=by
  simp only [unitBucket,quadratic_area hB ht hq,linear_area hB ht hl,triangle_area hB]
  constructor <;> field_simp <;> ring

end
end LQG.Phenomenology.ThiemannRigging.Vertex
#print axioms LQG.Phenomenology.ThiemannRigging.Vertex.measured_contrast
