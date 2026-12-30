import Std
/-! Bounded positive-volume POVMs at different scalar-clock times.
Distinct clock phases cannot turn two real spectral rows into collinear
rays on a positive interval. After positivity restricts each joint effect
to the intersection of its marginal ranges, the complete genuine labels
are mutually exclusive across clocks. This leaf checks the phase-direction
obstruction, erased count conservation, two-site Gram determinant and an
explicit vertical first-volume binary-incompatibility witness. -/
namespace LQG.Phenomenology.TRVolumeJointReadout
open Std Lean.Grind
variable {R:Type} [Field R]

/-- Two positive spectral sample frequencies. The (c,s) pairs are the two
relative clock phases on their unit circles, X,Y the real geometric rows,
and a+ib the supposed common complex proportionality constant. -/
theorem nonparallel (c₁ s₁ c₂ s₂ X₁ X₂ Y₁ Y₂ a b:R)
    (nz₁:X₁≠0)(nz₂:X₂≠0)(phases:c₁*s₂-s₁*c₂≠0)
    (h₁:c₁*X₁=a*Y₁)(k₁:s₁*X₁=b*Y₁)
    (h₂:c₂*X₂=a*Y₂)(k₂:s₂*X₂=b*Y₂):False:=by
  have j₁:=Field.mul_inv_cancel nz₁
  have j₂:=Field.mul_inv_cancel nz₂
  have e:(c₁*s₂-s₁*c₂)*(X₁*X₂)=0:=by
    calc _=(c₁*X₁)*(s₂*X₂)-(s₁*X₁)*(c₂*X₂):=by grind
         _=_:=by rw [h₁,k₂,k₁,h₂];grind
  grind

/-- The remaining diagonal deficit of I - Gram(E,F) for a pair of
nonparallel binary volume questions, z=a+ib their scalar product. -/
theorem binary_characteristic (p q a b t:R):
    (t-p)*(t-q)-(a*a+b*b)=t*t-(p+q)*t+p*q-(a*a+b*b) ∧
    (1-p)*(1-q)-(a*a+b*b)=1-(p+q)+p*q-(a*a+b*b):=by
  constructor <;> grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- After coarse-graining the entire joint outcome table to a single
clock index or failure, its probabilities are the state-independent
efficiencies and the remaining nonnegative deficit. -/
def total : List R→R
| []=>0
| a::s=>a+total s

theorem available_erasure (e:List R):
    (∃ q:R,0≤q ∧ total e+q=1) ↔ total e≤1:=by
  constructor
  · intro ⟨q,h,eq⟩;grind
  · intro h;exact ⟨1-total e,by grind,by grind⟩

/-- tau=2 asinh(1), gamma=1 vertical, |nu|=4: unnormalized overlap real
part 19/36, physical projected norm square 3/4. An efficiency above 18/23
cannot be compatible for the binary question (|overlap|≥real part). -/
theorem vertical_binary_witness (p real modulus η:R)
    (P:4*p=3)(A:36*real=19)(M:real≤modulus)(positive:0≤η)
    (efficient:18<23*η):1<η*(p+modulus):=by
  have h:=OrderedRing.mul_le_mul_of_nonneg_right M positive
  have w:36*(η*(p+real))=46*η:=by grind
  grind

theorem horizontal_binary_bound (p modulus:R)(P:4*p=1)(M:modulus≤p):
    p+modulus≤1:=by grind

end
end LQG.Phenomenology.TRVolumeJointReadout
#print axioms LQG.Phenomenology.TRVolumeJointReadout.nonparallel
#print axioms LQG.Phenomenology.TRVolumeJointReadout.available_erasure
#print axioms LQG.Phenomenology.TRVolumeJointReadout.vertical_binary_witness
