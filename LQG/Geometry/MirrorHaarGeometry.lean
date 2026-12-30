import LQG.Geometry.HaarFrameCoercivity
/-! True single-site SU(2) integral kernel for the overlap with the
mirror (complex conjugate) of a spinor. For arbitrary weighted nodes
its loss has an explicit positive frame bound whenever three labelled
normals span space. No mysterious assumed damping coefficient. -/
namespace LQG.Geometry.MirrorHaarGeometry
open Std Lean.Grind
open LQG.Geometry.HaarTangentGeometry LQG.Geometry.HaarFrameCoercivity
open LQG.Geometry.CoherentGaussSupport (CSpin)
variable {R:Type} [CommRing R]
def mirror (u:CSpin R):CSpin R:=fun s=>conj (u s)
def axis (a:R) (b:V R):V R:=⟨b.z,a,-b.x⟩
theorem cross_overlap (u:CSpin R) (a:R) (b:V R):
 qnorm (inner u (haarAction a b (mirror u))) = (spinNorm u)^2*norm (axis a b) - (dot (bloch u) (axis a b))^2 := by
 simp [inner,haarAction,mirror,pauli,cadd,cscale,cmul,conj,bloch,qnorm,spinNorm,axis,norm,dot]
 grind
theorem sphere (a:R) (b:V R) (h:a^2+norm b=1):
 b.y^2+norm (axis a b)=1:=by unfold axis norm dot at *;grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem schwarz (u v:V R):(dot u v)^2≤norm u*norm v := by
 have e:norm (cross u v)=norm u*norm v-(dot u v)^2:=by unfold norm cross dot;grind
 have h:=norm_nn (cross u v);grind
theorem dual_frame (t u v w:V R):
 (skew u v w)^2*norm t≤((dot t u)^2+(dot t v)^2+(dot t w)^2)*
    (norm (cross v w)+norm (cross w u)+norm (cross u v)) := by
 let a:V R:=⟨dot t u,dot t v,dot t w⟩
 let h:V R:=⟨(cross v w).x,(cross w u).x,(cross u v).x⟩
 let j:V R:=⟨(cross v w).y,(cross w u).y,(cross u v).y⟩
 let l:V R:=⟨(cross v w).z,(cross w u).z,(cross u v).z⟩
 have hx:dot a h=skew u v w*t.x:=by unfold a h skew cross dot;grind
 have hy:dot a j=skew u v w*t.y:=by unfold a j skew cross dot;grind
 have hz:dot a l=skew u v w*t.z:=by unfold a l skew cross dot;grind
 have x:=schwarz a h; have y:=schwarz a j; have z:=schwarz a l
 rw [hx] at x;rw [hy] at y;rw [hz] at z
 have sc:norm h+norm j+norm l=norm (cross v w)+norm (cross w u)+norm (cross u v):=by
   unfold h j l norm dot;grind
 have an:norm a=(dot t u)^2+(dot t v)^2+(dot t w)^2:=by unfold a norm dot;grind
 have tn:norm t=t.x^2+t.y^2+t.z^2:=by unfold norm dot;grind
 calc _=(skew u v w*t.x)^2+(skew u v w*t.y)^2+(skew u v w*t.z)^2:=by rw [tn];grind
      _≤norm a*norm h+norm a*norm j+norm a*norm l:=by grind
      _=norm a*(norm h+norm j+norm l):=by grind
      _=_:=by rw [an,sc]

theorem bilinear_bound (v w:V R) (hv:norm v=1) (hw:norm w=1):norm (cross v w)≤1:=by
 have h:=cross_loss v w hw
 have e:=OrderedRing.sq_nonneg (a:=dot v w)
 change norm (cross v w)=norm v-dot v w*dot v w at h
 grind
theorem three_axes (t u v w:V R) (hu:norm u=1) (hv:norm v=1) (hw:norm w=1):
 (skew u v w)^2*norm t≤3*((dot t u)^2+(dot t v)^2+(dot t w)^2) := by
 have b1:=bilinear_bound v w hv hw;have b2:=bilinear_bound w u hw hu;have b3:=bilinear_bound u v hu hv
 have z1:=OrderedRing.sq_nonneg (a:=dot t u);have z2:=OrderedRing.sq_nonneg (a:=dot t v)
 have z3:=OrderedRing.sq_nonneg (a:=dot t w)
 have b:=OrderedRing.mul_nonneg
   (show 0≤(dot t u)^2+(dot t v)^2+(dot t w)^2 by grind)
   (show 0≤3-(norm (cross v w)+norm (cross w u)+norm (cross u v)) by grind)
 have e:=dual_frame t u v w;grind
#print axioms cross_overlap
#print axioms three_axes
end LQG.Geometry.MirrorHaarGeometry
