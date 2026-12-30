import LQG.SpinFoam.MelonCutMultipliers
import LQG.SpinFoam.MelonCentralPhasePattern

/-! Simultaneous poles of all seven cycle multipliers are exactly the
eight central node-sign configurations on the six original internal
returns. This does not assert that each such phase pattern is
realizable by critical Lorentzian frames, nor that all residues
survive. It identifies the full phase-lattice intersection, rather
than imposing six independent unsmeared flatness conditions. -/
namespace LQG.SpinFoam.Melon
open Complex Finset
noncomputable section

structure PhaseLabels where
  z01 : ℂ
  z02 : ℂ
  z03 : ℂ
  z12 : ℂ
  z13 : ℂ
  z23 : ℂ

def tri0 (z : PhaseLabels) := z.z12*z.z13*z.z23
def tri1 (z : PhaseLabels) := z.z02*z.z03*z.z23
def tri2 (z : PhaseLabels) := z.z01*z.z03*z.z13
def tri3 (z : PhaseLabels) := z.z01*z.z02*z.z12

def quad0 (z : PhaseLabels) := z.z02*z.z03*z.z12*z.z13
def quad1 (z : PhaseLabels) := z.z01*z.z03*z.z12*z.z23
def quad2 (z : PhaseLabels) := z.z01*z.z02*z.z13*z.z23

def allCycleResonance (z : PhaseLabels) : Prop :=
  tri0 z=1 ∧ tri1 z=1 ∧ tri2 z=1 ∧ tri3 z=1 ∧ quad0 z=1 ∧ quad1 z=1 ∧ quad2 z=1

def centralPhase (a b c : ℂ) : PhaseLabels := ⟨a,b,c,a*b,a*c,b*c⟩

lemma edge_square_01 (z : PhaseLabels) : z.z01^2*quad0 z=tri2 z*tri3 z := by unfold quad0 tri2 tri3;ring
lemma edge_square_02 (z : PhaseLabels) : z.z02^2*quad1 z=tri1 z*tri3 z := by unfold quad1 tri1 tri3;ring
lemma edge_square_03 (z : PhaseLabels) : z.z03^2*quad2 z=tri1 z*tri2 z := by unfold quad2 tri1 tri2;ring
lemma edge_square_12 (z : PhaseLabels) : z.z12^2*quad2 z=tri0 z*tri3 z := by unfold quad2 tri0 tri3;ring
lemma edge_square_13 (z : PhaseLabels) : z.z13^2*quad1 z=tri0 z*tri2 z := by unfold quad1 tri0 tri2;ring
lemma edge_square_23 (z : PhaseLabels) : z.z23^2*quad0 z=tri0 z*tri1 z := by unfold quad0 tri0 tri1;ring

lemma cycle_edge_squares (z : PhaseLabels) (h : allCycleResonance z) :
    z.z01^2=1 ∧ z.z02^2=1 ∧ z.z03^2=1 ∧ z.z12^2=1 ∧ z.z13^2=1 ∧ z.z23^2=1 := by
  rcases h with ⟨h0,h1,h2,h3,k0,k1,k2⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [k0,h2,h3] using edge_square_01 z
  · simpa [k1,h1,h3] using edge_square_02 z
  · simpa [k2,h1,h2] using edge_square_03 z
  · simpa [k2,h0,h3] using edge_square_12 z
  · simpa [k1,h0,h2] using edge_square_13 z
  · simpa [k0,h0,h1] using edge_square_23 z

lemma central_from_triangle (a b c : ℂ) (ha : a^2=1) (hb : b^2=1)
    (h : a*b*c=1) : c=a*b := by
  calc c=(a^2*b^2)*c:=by rw [ha,hb,one_mul,one_mul]
       _=(a*b)*(a*b*c):=by ring
       _=a*b:=by rw [h,mul_one]

theorem all_cycle_classification (z : PhaseLabels) :
    allCycleResonance z ↔ ∃ a b c : ℂ,a^2=1 ∧ b^2=1 ∧ c^2=1 ∧ z=centralPhase a b c := by
  constructor
  · intro h
    obtain ⟨ha,hb,hc,_,_,_⟩:=cycle_edge_squares z h
    obtain ⟨h0,h1,h2,h3,k0,k1,k2⟩:=h
    refine ⟨z.z01,z.z02,z.z03,ha,hb,hc,?_⟩
    have u:=central_from_triangle _ _ _ ha hb h3
    have v:=central_from_triangle _ _ _ ha hc h2
    have w:=central_from_triangle _ _ _ hb hc h1
    cases z
    simp only [centralPhase] at *
    congr 1
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    unfold allCycleResonance centralPhase tri0 tri1 tri2 tri3 quad0 quad1 quad2
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      first
      | calc _=a^2*b^2*c^2:=by ring
             _=1:=by rw [ha,hb,hc];ring
      | calc _=a^2*b^2:=by ring
             _=1:=by rw [ha,hb];ring
      | calc _=a^2*c^2:=by ring
             _=1:=by rw [ha,hc];ring
      | calc _=b^2*c^2:=by ring
             _=1:=by rw [hb,hc];ring

lemma square_one_sign (x : ℂ) (h : x^2=1) : x=1 ∨ x= -1 := by
  have H : (x-1)*(x+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp H with hp|hm
  · exact Or.inl (sub_eq_zero.mp hp)
  · exact Or.inr (by linear_combination hm)

def signValue (b : Bool) : ℂ := if b then -1 else 1

lemma signValue_xor (a b : Bool) : signValue (a ^^ b)=signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

def phaseFromBits (n : BulkParity.InternalBits) : PhaseLabels :=
  ⟨signValue n.n01,signValue n.n02,signValue n.n03,
   signValue n.n12,signValue n.n13,signValue n.n23⟩

lemma signValue_injective : Function.Injective signValue := by
  intro a b h
  cases a <;> cases b <;> simp [signValue] at *

theorem complex_resonance_exact_eight (z : PhaseLabels) :
    allCycleResonance z ↔
      ∃ t : BulkParity.CentralNodes,z=phaseFromBits (BulkParity.centralBoundary t) := by
  rw [all_cycle_classification]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    obtain hA|hA:=square_one_sign a ha <;>
      obtain hB|hB:=square_one_sign b hb <;>
      obtain hC|hC:=square_one_sign c hc <;>
      subst a <;> subst b <;> subst c
    · exact ⟨⟨false,false,false⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨false,false,true⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨false,true,false⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨false,true,true⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨true,false,false⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨true,false,true⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨true,true,false⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
    · exact ⟨⟨true,true,true⟩,by simp [phaseFromBits,BulkParity.centralBoundary,centralPhase,signValue]⟩
  · rintro ⟨t,rfl⟩
    refine ⟨signValue t.t1,signValue t.t2,signValue t.t3,?_,?_,?_,?_⟩
    · cases t.t1 <;> norm_num [signValue]
    · cases t.t2 <;> norm_num [signValue]
    · cases t.t3 <;> norm_num [signValue]
    · simp [phaseFromBits,centralPhase,BulkParity.centralBoundary,signValue_xor]

lemma central_complex_injective : Function.Injective (fun t : BulkParity.CentralNodes=>
    phaseFromBits (BulkParity.centralBoundary t)) := by
  intro t u h
  have h1:=signValue_injective (congrArg PhaseLabels.z01 h)
  have h2:=signValue_injective (congrArg PhaseLabels.z02 h)
  have h3:=signValue_injective (congrArg PhaseLabels.z03 h)
  cases t;cases u;simp only [phaseFromBits,BulkParity.centralBoundary] at *
  congr

#print axioms all_cycle_classification
#print axioms complex_resonance_exact_eight
end
end LQG.SpinFoam.Melon
