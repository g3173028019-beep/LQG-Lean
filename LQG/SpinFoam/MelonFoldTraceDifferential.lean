import LQG.SpinFoam.MelonCharacterHaarVolume

/-! Exact rank-five tangent and branch normal of the six-complex-trace
map of three normalized relative Lorentz nodes when the third Pauli
vector lies in the nonisotropic span of the first two. The normal
is determined by the actual linear identity C=hI+α A+β B; it does
not consist of six independent or undetermined coefficients. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K:Type} [Field K]

def planeGramModel (P Q R α β : K) : TraceMat3 K :=
  ⟨P,Q,α*P+β*Q,Q,R,α*Q+β*R,α*P+β*Q,α*Q+β*R,α^2*P+2*α*β*Q+β^2*R⟩

def planeNormalMatrix (α β : K) : TraceMat3 K :=
  ⟨α^2,α*β,-α,α*β,β^2,-β,-α,-β,1⟩

def detVelocity (G H : TraceMat3 K) : K :=
  let J:=mat3Adj G
  (mat3Mul J H).a+(mat3Mul J H).e+(mat3Mul J H).i

/-- Exact cubic Taylor identity; the coefficient of h is the
actual first derivative without assuming its cofactor formula. -/
theorem det_velocity_exact (G H : TraceMat3 K) (h:K) :
    mat3Det (mat3Add G (mat3Scale h H))=
      mat3Det G+h*detVelocity G H+h^2*detVelocity H G+h^3*mat3Det H := by
  simp only [mat3Det,mat3Add,mat3Scale,detVelocity,mat3Adj,mat3Mul];grind

theorem plane_cofactor (P Q R α β : K) :
    mat3Adj (planeGramModel P Q R α β)=mat3Scale (P*R-Q^2) (planeNormalMatrix α β) := by
  apply mat3_ext <;> simp only [mat3Adj,mat3Scale,planeNormalMatrix,planeGramModel] <;> grind

def traceGramVelocity (a b c da db dc dp dq dr : K) : TraceMat3 K :=
  let A:=a*da/2;let B:=b*db/2;let C:=c*dc/2
  let U:=(da*b+a*db)/4-dp/2;let V:=(dc*a+c*da)/4-dq/2
  let W:=(db*c+b*dc)/4-dr/2
  ⟨A,U,V,U,B,W,V,W,C⟩

def planeNormalTrace (h α β da db dc dp dq dr:K) : K :=
  h*(dc-α*da-β*db)-α*β*dp+α*dq+β*dr

theorem physical_fold_normal (P Q R a b c α β da db dc dp dq dr:K) (h2:(2:K)≠0) :
    detVelocity (planeGramModel P Q R α β) (traceGramVelocity a b c da db dc dp dq dr)=
      (P*R-Q^2)*planeNormalTrace ((c-α*a-β*b)/2) α β da db dc dp dq dr := by
  have four:(4:K)≠0 := by
    intro e;apply h2;apply Field.of_pow_eq_zero 2 2;grind only
  have I2:=Field.mul_inv_cancel h2
  have I4:=Field.mul_inv_cancel four
  have red:(4:K)⁻¹=(2:K)⁻¹*(2:K)⁻¹ := by rw [show (4:K)=(2:K)*2 from by grind only,Field.inv_mul]
  unfold detVelocity
  dsimp only
  rw [plane_cofactor]
  simp only [mat3Mul,mat3Scale,planeNormalMatrix,traceGramVelocity,planeNormalTrace]
  simp only [Field.div_eq_mul_inv,red]
  grind

/-- The trace derivative of the Gram map recovers any symmetric Gram
variation on nonzero single-trace sheets. This permits passing between
the physical six traces and the Gram tangent without unstated surjectivity. -/
theorem gram_trace_tangent_onto (a b c A B C U V W:K) (h2:(2:K)≠0)
    (ha:a≠0) (hb:b≠0) (hc:c≠0) :
    ∃da db dc dp dq dr:K,
      traceGramVelocity a b c da db dc dp dq dr=⟨A,U,V,U,B,W,V,W,C⟩ := by
  have four:(4:K)≠0 := by
    intro e;apply h2;apply Field.of_pow_eq_zero 2 2;grind only
  have I2:=Field.mul_inv_cancel h2
  have I4:=Field.mul_inv_cancel four
  have red:(4:K)⁻¹=(2:K)⁻¹*(2:K)⁻¹ := by rw [show (4:K)=(2:K)*2 from by grind only,Field.inv_mul]
  have I1:=Field.mul_inv_cancel ha
  have I3:=Field.mul_inv_cancel hb
  have I5:=Field.mul_inv_cancel hc
  let da:=2*A/a;let db:=2*B/b;let dc:=2*C/c
  refine ⟨da,db,dc,(da*b+a*db)/2-2*U,(dc*a+c*da)/2-2*V,(db*c+b*dc)/2-2*W,?_⟩
  apply mat3_ext <;> simp only [traceGramVelocity,da,db,dc,Field.div_eq_mul_inv,red] <;> grind

/-- Removing the third signed pivot u produces a simple fold:
at u=0 the first five Gram coordinates are arbitrary and the
remaining entry follows from coplanarity. -/
theorem plane_upper_lift (s x t y z α β A B U V W:K) (hs:s≠0) (ht:t≠0) (h2:(2:K)≠0)
    (hy:y=α*s+β*x) (hz:z=β*t) :
    let C:K:= 2*α*V+2*β*W-α^2*A-2*α*β*U-β^2*B
    ∃ds dx dt dy dz : K,∀du:K,
      gramVelocity (upperFrame s x t y z 0) (upperFrame ds dx dt dy dz du)=
        ⟨A,U,V,U,B,W,V,W,C⟩ := by
  dsimp only
  let ds:=A/(2*s)
  let dx:=(U-x*ds)/s
  let dt:=(B/2-x*dx)/t
  let dy:=(V-y*ds)/s
  let dz:=(W-y*dx-z*dt-x*dy)/t
  have H1:2*s*ds=A := by unfold ds;grind
  have H2:x*ds+s*dx=U := by unfold dx;grind
  have H3:2*(x*dx+t*dt)=B := by unfold dt;grind
  have H4:y*ds+s*dy=V := by unfold dy;grind
  have H5:y*dx+z*dt+x*dy+t*dz=W := by unfold dz;grind
  have H6:2*(y*dy+z*dz)=2*α*V+2*β*W-α^2*A-2*α*β*U-β^2*B := by
    rw [←H1,←H2,←H3,←H4,←H5,hy,hz]
    grind only
  refine ⟨ds,dx,dt,dy,dz,fun du=>?_⟩
  apply mat3_ext <;> simp only [gramVelocity,upperFrame,mat3Add,mat3Mul,mat3Transpose] <;> grind

theorem plane_upper_necessary (s x t α β ds dx dt dy dz du:K) :
    let y:=α*s+β*x
    let z:=β*t
    let H:=gramVelocity (upperFrame s x t y z 0) (upperFrame ds dx dt dy dz du)
    H.i=2*α*H.c+2*β*H.f-α^2*H.a-2*α*β*H.b-β^2*H.e := by
  simp only [gramVelocity,upperFrame,mat3Add,mat3Mul,mat3Transpose];grind

#print axioms det_velocity_exact
#print axioms physical_fold_normal
#print axioms gram_trace_tangent_onto
#print axioms plane_upper_lift
#print axioms plane_upper_necessary
end LQG.SpinFoam.ClosedTransport
