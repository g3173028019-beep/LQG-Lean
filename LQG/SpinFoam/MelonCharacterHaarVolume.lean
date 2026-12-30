import LQG.SpinFoam.MelonCayleyOrbitVolume

/-! Density of the relative node triple in regular trace/Cayley coordinates.
On a local branch (s,t,u nonzero diagonal entries of the triangular Pauli
frame), the three-node Bruhat Haar product becomes
  |det G|⁻¹ |1+α²+β²+δ²|⁻⁴ d²a d²b d²c d²p d²q d²r d²α d²β d²δ.
G is the Pauli dot Gram, not the doubled matrix trace Gram. The scalar Haar
normalization used is the project's d²B d²C d²D/|D|². This leaf checks
all algebraic factors, the first-order equations giving the diagonal blocks,
their determinants and cancellation. The analytic change of variables and
integral of the physical 2-vertex graph are separate. Work in a sheet with
nonzero scalar traces and Bruhat pivots for this local calculation. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

/-- B=y+i z,C=y-i z,D=h-x for a Pauli frame with scalar h=a/2.
On h²−x²−y²−z²=1, dh=(x dx+y dy+z dz)/h. -/
def pauliBruhatRows (ι h x y z : K) : TraceMat3 K :=
  ⟨0,1,ι, 0,1,-ι, x/h-1,y/h,z/h⟩

theorem pauli_bruhat_velocity (ι h x y z dh dx dy dz : K) (hn:h≠0)
    (tangent : h*dh=x*dx+y*dy+z*dz) :
    volumeApply (pauliBruhatRows ι h x y z) dx dy dz =
      ⟨dy+ι*dz,dy-ι*dz,dh-dx⟩ := by
  cases T:volumeApply (pauliBruhatRows ι h x y z) dx dy dz with
  | mk X Y Z =>
    have A:=congrArg TraceVec.x T
    have B:=congrArg TraceVec.y T
    have C:=congrArg TraceVec.z T
    simp only [pauliBruhatRows,volumeApply] at A B C
    congr 1 <;> grind

theorem pauli_bruhat_form (ι h x y z : K) (hn:h≠0) (hd:h-x≠0) :
    mat3Det (pauliBruhatRows ι h x y z)/(h-x)=2*ι/h := by
  simp only [mat3Det,pauliBruhatRows];grind

/-- dX=O(ΩT+dT), T=(s x y;0 t z;0 0 u). Extract the three below-diagonal
entries at frozen T in the body frame. The remaining six upper slots have
identity coefficient in dT. -/
def belowCoordinates (X : TraceMat3 K) : TraceVec K := ⟨X.d,X.g,X.h⟩
def lowerOrbitRows (s x t : K) : TraceMat3 K := ⟨-s,0,0,0,-s,0,0,-x,-t⟩

theorem frame_tangent_below
    (s x t y z u ds dx dt dy dz du α β δ : K) :
    belowCoordinates (mat3Add (mat3Mul (skewFromThree α β δ) (upperFrame s x t y z u))
      (upperFrame ds dx dt dy dz du)) =
      volumeApply (lowerOrbitRows s x t) α β δ := by
  unfold belowCoordinates mat3Add mat3Mul skewFromThree upperFrame volumeApply lowerOrbitRows
  congr 1 <;> grind

theorem frame_orbit_pivot (s x t : K) :
    mat3Det (lowerOrbitRows s x t)= -(s^2*t) := by
  unfold mat3Det lowerOrbitRows;grind

/-- Tangent of X↦XᵀX. Only the triangular velocity enters by
orthogonality/skewness. -/
def gramVelocity (T V : TraceMat3 K) : TraceMat3 K :=
  mat3Add (mat3Mul (mat3Transpose V) T) (mat3Mul (mat3Transpose T) V)

theorem frame_angular_gram_zero (T H : TraceMat3 K) (hs:skew3 H) :
    gramVelocity T (mat3Mul H T)=mat3Zero := by
  unfold gramVelocity
  rw [mat3_transpose_product,hs,mat3_mul_neg,mat3_neg_mul,mat3_mul_assoc,
    mat3_add_comm,mat3_add_neg]

/-- The three fiber blocks of the upper-triangular frame's Gram
differential in successive column order (s);(x,t);(y,z,u). -/
def midGram (s x t : K) : Mat K := ⟨s,0,2*x,2*t⟩
def lastGram (s x t y z u : K) : TraceMat3 K := ⟨s,0,0, x,t,0, 2*y,2*z,2*u⟩

theorem first_gram_block (s x t y z u ds dx dt dy dz du : K) :
    (gramVelocity (upperFrame s x t y z u) (upperFrame ds dx dt dy dz du)).a=2*s*ds := by
  unfold gramVelocity upperFrame mat3Add mat3Transpose mat3Mul;grind

theorem mid_gram_block (s x t y z u dx dt dy dz du : K) :
    let D:=gramVelocity (upperFrame s x t y z u) (upperFrame 0 dx dt dy dz du)
    (D.b,D.e)=applyMat (midGram s x t) (dx,dt) := by
  simp only [gramVelocity,upperFrame,mat3Add,mat3Transpose,mat3Mul,midGram,applyMat]
  apply Prod.ext <;> grind

theorem last_gram_block (s x t y z u dy dz du : K) :
    let D:=gramVelocity (upperFrame s x t y z u) (upperFrame 0 0 0 dy dz du)
    (⟨D.c,D.f,D.i⟩:TraceVec K)=volumeApply (lastGram s x t y z u) dy dz du := by
  simp only [gramVelocity,upperFrame,mat3Add,mat3Transpose,mat3Mul,lastGram,volumeApply]
  congr 1 <;> grind

theorem gram_triangle_pivot (s x t y z u : K) :
    (2*s)*det (midGram s x t)*mat3Det (lastGram s x t y z u)=8*s^3*t^2*u := by
  simp only [det,mat3Det,midGram,lastGram];grind

/-- Derivative blocks for (a,b,c;p,q,r) ↦
(g11,g22,g33;g12,g31,g23). The off-diagonal derivative in a,b,c
does not affect its determinant. -/
def traceDiagRows (a b c : K) : TraceMat3 K := ⟨a/2,0,0,0,b/2,0,0,0,c/2⟩
def traceOffRows : TraceMat3 K := mat3Scale (-(1/2:K)) mat3One

theorem trace_six_pivot (a b c : K) (h2:(2:K)≠0) :
    mat3Det (traceDiagRows a b c)*mat3Det (traceOffRows:TraceMat3 K) = -(a*b*c/64) := by
  simp only [traceDiagRows,traceOffRows,mat3Det,mat3Scale,mat3One];grind

theorem gram_frame_discriminant (s x t y z u : K) :
    mat3Det (mat3Gram (upperFrame s x t y z u))=(s*t*u)^2 := by
  unfold mat3Gram
  rw [mat3_det_product,mat3_det_transpose,upper_frame_det];grind

private theorem volume_ratio_reduce (w k j d : K) (kk:k≠0) (ee:(8:K)≠0) :
    w*(-k)/(8*k*j)*(8/d)= -w/(j*d) := by
  simp only [Field.div_eq_mul_inv,Field.inv_mul]
  calc
    _ = ((8:K)*(8:K)⁻¹)*(k*k⁻¹)*(-w*(j⁻¹*d⁻¹)) := by grind only
    _ = _ := by rw [Field.mul_inv_cancel kk,Field.mul_inv_cancel ee];grind only

/-- Wedge signs depend on whether triangle/trace coordinates are
interleaved. The squared coefficient is independent of those signs.
On ℂ its modulus is precisely the real Jacobian after division by
the Bruhat d factors. -/
theorem character_volume_cancellation
    (ι a b c s x t y z u α β δ : K) (hi:ι^2= -1)
    (h2:(2:K)≠0) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hs:s≠0) (ht:t≠0) (hu:u≠0)
    (hn:1+α^2+β^2+δ^2≠0) :
    let N:=(2*ι/(a/2))*(2*ι/(b/2))*(2*ι/(c/2))
    let T:=mat3Det (traceDiagRows a b c)*mat3Det (traceOffRows:TraceMat3 K)
    let G:=(2*s)*det (midGram s x t)*mat3Det (lastGram s x t y z u)
    let O:=mat3Det (lowerOrbitRows s x t)
    let C:=mat3Det (cayleyVolumeRows (skewFromThree α β δ))
    (N*T*O/G*C)^2= -1/(mat3Det (mat3Gram (upperFrame s x t y z u))*(1+α^2+β^2+δ^2)^4) := by
  dsimp only
  rw [trace_six_pivot a b c h2,gram_triangle_pivot,frame_orbit_pivot,
    cayley_orbit_volume _ _ _ hn,gram_frame_discriminant]
  generalize he:1+α^2+β^2+δ^2=d at *
  have d0 : d≠0 := hn
  have n : (2*ι/(a/2))*(2*ι/(b/2))*(2*ι/(c/2))*(-(a*b*c/64))=ι := by
    have a0:a/2≠0 := by grind
    have b0:b/2≠0 := by grind
    have c0:c/2≠0 := by grind
    have a1:(2*ι/(a/2))*a=4*ι := by grind
    have b1:(2*ι/(b/2))*b=4*ι := by grind
    have c1:(2*ι/(c/2))*c=4*ι := by grind
    have hh:(2:K)^6≠0 := fun h=>h2 (Field.of_pow_eq_zero 2 6 h)
    have h64:(64:K)≠0 := by intro e;apply hh;grind only
    calc
      _ = -(((2*ι/(a/2))*a)*((2*ι/(b/2))*b)*((2*ι/(c/2))*c))/64 := by grind
      _ = _ := by
        rw [a1,b1,c1,show (4*ι)*(4*ι)*(4*ι)=64*(ι^2)*ι from by grind,hi]
        grind
  rw [n]
  have sn:s*t*u≠0 := by grind
  have dn:d^2≠0 := by grind
  have gn:8*s^3*t^2*u≠0 := by grind
  have B:8*s^3*t^2*u=8*(s^2*t)*(s*t*u) := by grind
  have kk:s^2*t≠0 := by grind
  have ee:(8:K)≠0 := by
    intro e;apply h2;apply Field.of_pow_eq_zero 2 3;grind only
  have ratio:ι* -(s^2*t)/(8*s^3*t^2*u)*(8/d^2)= -ι/((s*t*u)*d^2) := by
    rw [B];exact volume_ratio_reduce ι (s^2*t) (s*t*u) (d^2) kk ee
  rw [ratio]
  grind

#print axioms pauli_bruhat_form
#print axioms frame_angular_gram_zero
#print axioms gram_triangle_pivot
#print axioms character_volume_cancellation
end LQG.SpinFoam.ClosedTransport
