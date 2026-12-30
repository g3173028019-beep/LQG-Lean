import LQG.Geometry.CubicHalfGauss

/-! On the six cubic legs e=(+x,-x,+y,-y,+z,-z), the **unnormalized
ordered signed grasp** is Q=ε_abc (J₀-J₁)^a (J₂-J₃)^b (J₄-J₅)^c.
Here J=σ/2. Its magnetic matrix has purely imaginary entries, so K=8Q/i
has integer entries. The determinant signs of all eight noncoplanar triples
are retained. This is not the unsigned Rovelli–Smolin prescription. -/
namespace LQG.Geometry.CubicHalfVolume
open LQG.Geometry.CubicHalfGauss
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def toggle (p i:Nat) := p ^^^ (1 <<< i)
def deltaSign (p i:Nat) : Int := if bit p i==0 then 1 else -1
/-- Coefficient of σ_x^(i) σ_y^(j) σ_z^(k)/i on a vector.
Both x and y flip their input bit; y contributes i(-1)^b, z contributes
(-1)^b. The order of tensor legs is fixed, so distinct axes commute. -/
def word (v:Nat→Int) (i j k p:Nat) : Int :=
  let q:=toggle (toggle p i) j
  deltaSign q j * deltaSign q k * v q
def alternating (v:Nat→Int) (i j k p:Nat) : Int :=
  word v i j k p + word v k i j p + word v j k i p -
  word v i k j p - word v k j i p - word v j i k p
def K (v:Nat→Int) (p:Nat) : Int :=
  alternating v 0 2 4 p - alternating v 0 2 5 p -
  alternating v 0 3 4 p + alternating v 0 3 5 p -
  alternating v 1 2 4 p + alternating v 1 2 5 p +
  alternating v 1 3 4 p - alternating v 1 3 5 p
def physicalAction (a p:Nat) : Int :=
  match a with
  | 0 => 8*channel 4 p
  | 4 => -48*channel 0 p
  | _ => 0

/-- Full output magnetic words, not just projection onto the trial basis. -/
theorem true_action_certificate :
    (List.range 5).all (fun a=>(List.range 64).all
      (fun p=>K (channel a) p == physicalAction a p))=true := by decide

theorem true_action (a p:Nat) (ha:a<5) (hp:p<64) :
    K (channel a) p=physicalAction a p := by
  have h:=List.all_eq_true.mp true_action_certificate a (List.mem_range.mpr ha)
  exact beq_iff_eq.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp))

/-- Real coordinate action of 8Q/i. Together with the explicit complete
orthogonal basis, this determines the entire finite-volume spectrum. -/
def block (v:Fin 5→Int) : Fin 5→Int :=
  fun i=>if i=0 then -48*v 4 else if i=4 then 8*v 0 else 0
def active (v:Fin 5→Int) : Fin 5→Int :=
  fun i=>if i=0 ∨ i=4 then v i else 0
theorem block_square (v:Fin 5→Int) (i:Fin 5) :
    block (block v) i= -384*active v i := by
  by_cases h0:i=0
  · subst i;simp [block,active];omega
  · by_cases h4:i=4
    · subst i;simp [block,active];omega
    · simp [block,active,h0,h4]

/-- The 3-dimensional null block is precisely the span of the channels
with two pair triplets and one pair singlet. The other 2-dimensional block
has Q²=6I since Q=iK/8. -/
theorem null_block_iff (v:Fin 5→Int) :
    (∀i,block v i=0) ↔ v 0=0 ∧ v 4=0 := by
  constructor
  · intro h
    have h₀:=h 0
    have h₄:=h 4
    simp [block] at h₀ h₄
    omega
  · rintro ⟨h₀,h₄⟩ i;simp [block,h₀,h₄]

#print axioms true_action
#print axioms block_square
#print axioms null_block_iff
end LQG.Geometry.CubicHalfVolume
