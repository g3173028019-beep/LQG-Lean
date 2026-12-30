import LQG.SpinFoam.MelonRelativeCharacterChart

/-! The three-node character discriminant det G=0 need not mean a
singularity of the Lorentz integral. If the first two Pauli vectors
span a non-isotropic plane, fix the third oriented frame column by
their cross product, NOT by dividing by the third Gram pivot. The
remaining coordinate u is signed. This is an actual physical-node
factorization valid through u=0, where the two six-trace sheets meet. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K:Type} [Field K]

def pvScale (k : K) (v : TraceVec K) : TraceVec K := ⟨k*v.x,k*v.y,k*v.z⟩
def pvAdd (v w : TraceVec K) : TraceVec K := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def pvCross (v w : TraceVec K) : TraceVec K :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩

theorem pv_cross_gram (v w : TraceVec K) :
    traceDot v (pvCross v w)=0 ∧ traceDot w (pvCross v w)=0 ∧
    traceDot (pvCross v w) (pvCross v w)=traceDot v v*traceDot w w-(traceDot v w)^2 := by
  simp only [pvCross,traceDot];constructor <;> (try constructor) <;> grind

theorem radialFrameSO (v w : TraceVec K)
    (hv:traceDot v v=1) (hw:traceDot w w=1) (hp:traceDot v w=0) :
    orthogonal3 (traceColumns v w (pvCross v w)) ∧ mat3Det (traceColumns v w (pvCross v w))=1 := by
  have J:=pv_cross_gram v w
  have V:=trace_dot_symmetric v w
  have W:=trace_dot_symmetric v (pvCross v w)
  have T:=trace_dot_symmetric w (pvCross v w)
  constructor
  · unfold orthogonal3
    rw [trace_column_gram]
    apply mat3_ext <;> dsimp only [mat3One] <;> grind
  · have E:mat3Det (traceColumns v w (pvCross v w))=
        traceDot (pvCross v w) (pvCross v w) := by
      simp only [mat3Det,traceColumns,pvCross,traceDot];grind
    rw [E];grind

def unitFirst (v : TraceVec K) (s : K) := pvScale s⁻¹ v
def unitSecond (v w : TraceVec K) (s x t : K) :=
  pvScale t⁻¹ (pvAdd w (pvScale (-x) (unitFirst v s)))

theorem plane_unit_gram (v w : TraceVec K) (s x t : K)
    (hs:s≠0) (ht:t≠0) (d1:traceDot v v=s^2) (d2:traceDot w w=x^2+t^2)
    (off:traceDot v w=s*x) :
    traceDot (unitFirst v s) (unitFirst v s)=1 ∧
    traceDot (unitSecond v w s x t) (unitSecond v w s x t)=1 ∧
    traceDot (unitFirst v s) (unitSecond v w s x t)=0 := by
  have I:=Field.mul_inv_cancel hs
  have J:=Field.mul_inv_cancel ht
  have dotS (k l:K) (v w:TraceVec K) :
      traceDot (pvScale k v) (pvScale l w)=(k*l)*traceDot v w := by
    simp only [pvScale,traceDot];grind
  have dotL (k:K) (v w:TraceVec K) :
      traceDot v (pvScale k w)=k*traceDot v w := by
    simp only [pvScale,traceDot];grind
  have dotA (u v w:TraceVec K) :
      traceDot u (pvAdd v w)=traceDot u v+traceDot u w := by
    simp only [pvAdd,traceDot];grind
  let e:=unitFirst v s
  have D:traceDot e e=1 := by unfold e unitFirst;rw [dotS,d1];grind
  have P:traceDot e w=x := by
    unfold e unitFirst
    rw [trace_dot_symmetric,dotL,trace_dot_symmetric w v,off];grind
  have P':traceDot w e=x := (trace_dot_symmetric w e).trans P
  have N:traceDot (pvAdd w (pvScale (-x) e)) (pvAdd w (pvScale (-x) e))=t^2 := by
    rw [dotA,trace_dot_symmetric _ w,dotA,dotL,P',d2,
      dotL,trace_dot_symmetric _ e,dotA,P,dotL,D]
    grind
  refine ⟨D,?_,?_⟩
  · change traceDot (pvScale t⁻¹ _) (pvScale t⁻¹ _)=1
    rw [dotS];change t⁻¹*t⁻¹*traceDot (pvAdd w (pvScale (-x) e)) (pvAdd w (pvScale (-x) e))=1
    rw [N];grind
  · change traceDot e (pvScale t⁻¹ (pvAdd w (pvScale (-x) e)))=0
    rw [dotL,dotA,P,dotL,D];grind

def planeFrame (v w:TraceVec K) (s x t:K) : TraceMat3 K :=
  let e:=unitFirst v s
  let f:=unitSecond v w s x t
  traceColumns e f (pvCross e f)

theorem plane_frame_oriented (v w : TraceVec K) (s x t : K)
    (hs:s≠0) (ht:t≠0) (d1:traceDot v v=s^2) (d2:traceDot w w=x^2+t^2)
    (off:traceDot v w=s*x) :
    orthogonal3 (planeFrame v w s x t) ∧ mat3Det (planeFrame v w s x t)=1 := by
  obtain ⟨E,F,P⟩:=plane_unit_gram v w s x t hs ht d1 d2 off
  exact radialFrameSO _ _ E F P

/-- F⁻¹(v,w,z) is upper triangular for any third physical Pauli
vector z, with no condition on its component normal to the plane. -/
theorem plane_frame_coordinates (v w z : TraceVec K) (s x t : K)
    (hs:s≠0) (ht:t≠0) (d1:traceDot v v=s^2) (d2:traceDot w w=x^2+t^2) (off:traceDot v w=s*x) :
    let e:=unitFirst v s
    let f:=unitSecond v w s x t
    let F:=planeFrame v w s x t
    mat3Mul (mat3Transpose F) (traceColumns v w z) =
      upperFrame s x t (traceDot e z) (traceDot f z) (traceDot (pvCross e f) z) := by
  dsimp only
  let e:=unitFirst v s
  let f:=unitSecond v w s x t
  let n:=pvCross e f
  obtain ⟨E,F,P⟩:=plane_unit_gram v w s x t hs ht d1 d2 off
  change traceDot e e=1 at E
  change traceDot f f=1 at F
  change traceDot e f=0 at P
  have Q:=trace_dot_symmetric f e
  have ⟨A,B,_⟩:=pv_cross_gram e f
  have An:traceDot n e=0 := (trace_dot_symmetric _ _).trans A
  have Bn:traceDot n f=0 := (trace_dot_symmetric _ _).trans B
  have I:=Field.mul_inv_cancel hs
  have J:=Field.mul_inv_cancel ht
  have vE:v=pvScale s e := by
    cases v
    simp only [e,unitFirst,pvScale]
    congr 1 <;> grind
  have wE:w=pvAdd (pvScale x e) (pvScale t f) := by
    cases w
    simp only [f,unitSecond,pvScale,pvAdd,e]
    congr 1 <;> grind
  have dotS (a:K) (u y:TraceVec K) : traceDot u (pvScale a y)=a*traceDot u y := by
    simp only [pvScale,traceDot];grind
  have dotA (u y z:TraceVec K) : traceDot u (pvAdd y z)=traceDot u y+traceDot u z := by
    simp only [pvAdd,traceDot];grind
  change mat3Mul (mat3Transpose (traceColumns e f n)) (traceColumns v w z)=_
  have H:mat3Mul (mat3Transpose (traceColumns e f n)) (traceColumns v w z)=
      ⟨traceDot e v,traceDot e w,traceDot e z,traceDot f v,traceDot f w,traceDot f z,
       traceDot n v,traceDot n w,traceDot n z⟩ := rfl
  rw [H]
  change _=upperFrame s x t (traceDot e z) (traceDot f z) (traceDot n z)
  apply mat3_ext <;> dsimp only [upperFrame]
  · rw [vE,dotS,E];grind
  · rw [wE,dotA,dotS,dotS,E,P];grind
  · rw [vE,dotS];grind
  · rw [wE,dotA,dotS,dotS,F];grind
  · rw [vE,dotS,An];grind
  · rw [wE,dotA,dotS,dotS,An,Bn];grind

/-- Signed chart valid at the complex fold. u=0 is regular on
the original frame space; accurately localizing divergence cannot
assume the 1/|det G| in quotient coordinates is a true pole. -/
theorem oriented_frame_reconstructs_without_third_pivot (v w z : TraceVec K) (s x t : K)
    (hs:s≠0) (ht:t≠0) (d1:traceDot v v=s^2) (d2:traceDot w w=x^2+t^2) (off:traceDot v w=s*x) :
    let e:=unitFirst v s
    let f:=unitSecond v w s x t
    traceColumns v w z=mat3Mul (planeFrame v w s x t)
      (upperFrame s x t (traceDot e z) (traceDot f z) (traceDot (pvCross e f) z)) := by
  dsimp only
  have F:=(plane_frame_oriented v w s x t hs ht d1 d2 off).1
  have J:=plane_frame_coordinates v w z s x t hs ht d1 d2 off
  dsimp only at J
  rw [←J,←mat3_mul_assoc,orthogonal_right_inverse _ F,mat3_one_left]

#print axioms radialFrameSO
#print axioms plane_frame_oriented
#print axioms oriented_frame_reconstructs_without_third_pivot
end LQG.SpinFoam.ClosedTransport
