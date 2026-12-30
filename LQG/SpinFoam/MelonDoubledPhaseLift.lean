import LQG.SpinFoam.MelonMonodromyCounts

/-! Explicit doubled additive phase lift of a compatible seven-cycle
target winding vector. It solves all seven cycle equations with
factor two, and is unique. Its six residue bits are the central
node coboundary of the three square-root monodromy bits. This
algebra makes the proposed path lifts and component counts
independent of numerical matrix inversion or arbitrary branch cuts. -/
namespace LQG.SpinFoam.BulkParity

def doubledPhaseLift (k : CycleWindings) : SignedLabels :=
  let a:=k.t2+k.t3-k.q0
  let b:=k.t1+k.t3-k.q1
  let c:=k.t1+k.t2-k.q2
  ⟨a,b,c,2*k.t3-a-b,2*k.t2-a-c,2*k.t1-b-c⟩

def doubledTarget (k : CycleWindings) (n : SignedLabels) : Prop :=
  phaseTriangle0 n=2*k.t0 ∧ phaseTriangle1 n=2*k.t1 ∧
  phaseTriangle2 n=2*k.t2 ∧ phaseTriangle3 n=2*k.t3 ∧
  phaseSquare0 n=2*k.q0 ∧ phaseSquare1 n=2*k.q1 ∧ phaseSquare2 n=2*k.q2

theorem lift_target (k : CycleWindings) (h : windingRelation k) :
    doubledTarget k (doubledPhaseLift k) := by
  unfold windingRelation at h
  unfold doubledTarget doubledPhaseLift phaseTriangle0 phaseTriangle1 phaseTriangle2 phaseTriangle3
    phaseSquare0 phaseSquare1 phaseSquare2
  dsimp only
  omega

theorem lift_unique (k : CycleWindings) (n : SignedLabels) (h : doubledTarget k n) :
    n=doubledPhaseLift k := by
  have E0:=double_edge_01 n
  have E1:=double_edge_02 n
  have E2:=double_edge_03 n
  have E3:=double_edge_12 n
  have E4:=double_edge_13 n
  have E5:=double_edge_23 n
  obtain ⟨h0,h1,h2,h3,g0,g1,g2⟩:=h
  cases n
  unfold doubledPhaseLift
  dsimp only at *
  rw [h2,h3,g0] at E0
  rw [h1,h3,g1] at E1
  rw [h1,h2,g2] at E2
  rw [h0,h3,g2] at E3
  rw [h0,h2,g1] at E4
  rw [h0,h1,g0] at E5
  simp only [phaseTriangle0,phaseTriangle1,phaseTriangle2,phaseTriangle3] at h0 h1 h2 h3
  congr 1 <;> omega

def signedBits (n : SignedLabels) : InternalBits :=
  ⟨windingBit n.l01,windingBit n.l02,windingBit n.l03,
   windingBit n.l12,windingBit n.l13,windingBit n.l23⟩

private theorem mod_two_minus (a b c : Int) :
    windingBit (2*c-a-b) = (windingBit a ^^ windingBit b) := by
  have A : a%2=0 ∨ a%2=1 := by omega
  have B : b%2=0 ∨ b%2=1 := by omega
  rcases A with A|A <;> rcases B with B|B
  · have H : (2*c-a-b)%2=0 := by omega
    simp [windingBit,H,A,B]
  · have H : (2*c-a-b)%2=1 := by omega
    simp [windingBit,H,A,B]
  · have H : (2*c-a-b)%2=1 := by omega
    simp [windingBit,H,A,B]
  · have H : (2*c-a-b)%2=0 := by omega
    simp [windingBit,H,A,B]

def syndromeNodes (s : Syndrome) : CentralNodes := ⟨s.s1,s.s2,s.s3⟩

theorem winding_lift_central (k : CycleWindings) :
    signedBits (doubledPhaseLift k)=centralBoundary (syndromeNodes (rootMonodromy k)) := by
  unfold signedBits doubledPhaseLift centralBoundary syndromeNodes rootMonodromy
  dsimp only
  rw [mod_two_minus,mod_two_minus,mod_two_minus]

theorem lift_all_return_signs (k : CycleWindings) :
    triangleSigns (signedBits (doubledPhaseLift k)) ∧ squareSigns (signedBits (doubledPhaseLift k)) := by
  rw [winding_lift_central]
  exact ⟨central_triangle _,central_square _⟩

#print axioms lift_target
#print axioms lift_unique
#print axioms winding_lift_central
#print axioms lift_all_return_signs
end LQG.SpinFoam.BulkParity
