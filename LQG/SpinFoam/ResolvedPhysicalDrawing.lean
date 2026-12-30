import LQG.SpinFoam.ResolvedAngularCompactness
import LQG.SpinFoam.NoncompactSaturatedGradient

/-! Embed the physical two noncompact SL₂(C) frames and one unit
projective representative into the compact resolved space. Radial coordinates
are genuine transported lengths divided by the separate frame norms.
No independent drawn sphere coordinates are postulated. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Metric
open scoped ComplexConjugate
noncomputable section
def mag(w:Spinor):ℝ:=Real.sqrt (sizeSq w)
theorem mag_pos{w:Spinor}(nw:w≠(0,0)):0 < mag w:=Real.sqrt_pos.mpr (sizeSq_pos nw)
theorem scale_mag{w:Spinor}(nw:w≠(0,0)):scale (mag w) (unitRay w)=w:=by
  have hn:((Real.sqrt (sizeSq w):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sizeSq_pos nw)).ne'
  apply Prod.ext <;>simp [unitRay,scale,←mul_assoc,hn,mag]
theorem pull_N(X:Frame)(w:Spinor):pull (N X) w=scale (‖entries X‖:ℂ)⁻¹ (transport X w):=by apply Prod.ext <;>simp [N,normalized,entries,pull,transport,scale] <;>ring
def rlen(X:Frame)(z:Spinor):ℝ:=mag (transport X z)/‖entries X‖
theorem rlen_pos(X:Frame){z:Spinor}(nz:z≠(0,0)):0<rlen X z:=div_pos (mag_pos (transport_ne_zero X nz)) (norm_pos_iff.mpr (entries_nz X))
theorem rlen_le(X:Frame){z:Spinor}(uz:sizeSq z=1):rlen X z≤2:=by
  rw [rlen,div_le_iff₀ (norm_pos_iff.mpr (entries_nz X))]
  apply (Real.sqrt_le_iff).mpr;constructor
  · positivity
  · have e:=transported_bound X uz;nlinarith
theorem norm_unit{z:Spinor}(uz:sizeSq z=1):‖z‖≤1:=by
  rw [Prod.norm_def,max_le_iff]
  simp only [sizeSq,normSq_eq_norm_sq] at uz;constructor <;>nlinarith [norm_nonneg z.1,norm_nonneg z.2,sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
theorem pull_real(X:Frame){z:Spinor}(nz:z≠(0,0)):pull (N X) z=scale (rlen X z) (unitRay (transport X z)):=by
  rw [pull_N];conv_lhs=>rw [←scale_mag (transport_ne_zero X nz)]
  apply Prod.ext <;>simp [rlen,scale] <;>ring
def make(X Y:Frame)(z:Spinor):V:=
  (![(normalized X),(normalized Y)],![z,unitRay (transport X z),unitRay (transport Y z)],![rlen X z,rlen Y z])
theorem make_good(X Y:Frame){z:Spinor}(uz:sizeSq z=1):make X Y z∈good:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  exact ⟨⟨uz,unitRay_norm (transport_ne_zero X nz),unitRay_norm (transport_ne_zero Y nz)⟩,pull_real X nz,pull_real Y nz⟩
theorem make_box(X Y:Frame){z:Spinor}(uz:sizeSq z=1):make X Y z∈box:=by
  have nz:z≠(0,0):=by rintro rfl;simp [sizeSq] at uz
  constructor
  · intro i _;fin_cases i <;>simp [make,Metric.mem_closedBall,normalized_unit]
  constructor
  · intro i _;fin_cases i
    · exact (Metric.mem_closedBall.mpr (by simpa [make] using norm_unit uz))
    · exact (Metric.mem_closedBall.mpr (by simpa [make] using norm_unit (unitRay_norm (transport_ne_zero X nz))))
    · exact (Metric.mem_closedBall.mpr (by simpa [make] using norm_unit (unitRay_norm (transport_ne_zero Y nz))))
  · intro i _;fin_cases i
    · exact ⟨(rlen_pos X nz).le,rlen_le X uz⟩
    · exact ⟨(rlen_pos Y nz).le,rlen_le Y uz⟩
#print axioms make_good
#print axioms make_box
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
