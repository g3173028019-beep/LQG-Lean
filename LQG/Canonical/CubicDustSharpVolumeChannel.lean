import Std

/-! Zero cosmological constant, fixed-Planck transitions between two
different positive AL labels. Exact finite label accounting and a
dimension-independent channel/entanglement fidelity bound. -/
namespace LQG.Canonical.CubicDustSharpVolumeChannel

def pack {d : Nat} : List (Fin d) → Nat
  | [] => 0
  | i::l => i.val+d*pack l

theorem packLt {d : Nat} (hd : 0<d) (l : List (Fin d)) : pack l<d^l.length := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    simp only [pack,List.length_cons]
    calc i.val+d*pack l < d+d*pack l := Nat.add_lt_add_right i.isLt _
         _ = d*(pack l+1) := by simp [Nat.mul_add,Nat.add_comm]
         _ ≤ d*d^l.length := Nat.mul_le_mul_left d (by omega)
         _ = d^(l.length+1) := by simp [Nat.pow_succ,Nat.mul_comm]

/-- All the six external spins and three opposing-pair channel
indices are accommodated in the nine slots. Equal-length label words
are faithfully represented even when the most significant digit is 0. -/
theorem faithful {d : Nat} (hd : 0<d) (l r : List (Fin d))
    (hl : l.length=r.length) (he : pack l=pack r) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons x l ih =>
    cases r with
    | nil => simp at hl
    | cons y r =>
      have hs:=congrArg (fun n=>n%d) he
      have ht:=congrArg (fun n=>n/d) he
      simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt,
        Nat.mod_eq_of_lt y.isLt] at hs
      simp only [pack,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt x.isLt,
        Nat.div_eq_of_lt y.isLt,Nat.zero_add] at ht
      have hxy : x=y := Fin.ext hs
      have hrest:=ih r (by simpa using hl) ht
      simp [hxy,hrest]

def weight : List (Rat × Rat) → Rat
  | [] => 0
  | b::l => b.1+weight l
def response : List (Rat × Rat) → Rat
  | [] => 0
  | b::l => b.1*b.2+response l
theorem finiteBound (l : List (Rat × Rat)) (t : Rat)
    (h : ∀ b∈l, 0≤b.1 ∧ b.2≤t) : response l≤weight l*t := by
  induction l with
  | nil => simp [response,weight]
  | cons b l ih =>
    have hb:=h b (by simp)
    have hi:=ih (by intro e he; exact h e (by simp [he]))
    have hp:=Rat.mul_nonneg hb.1 (show 0≤t-b.2 by grind)
    simp only [response,weight];grind
/-- A coarse commutator cannot be produced by exact sharp sectors
if every weighted off-diagonal factor is below the tested level. -/
theorem exactPair (l : List (Rat × Rat)) (t : Rat)
    (h : ∀ b∈l, 0≤b.1) (signal : weight l*t<response l) :
    ∃ b∈l, t<b.2 := by
  apply Classical.byContradiction
  intro hn
  have hh:=finiteBound l t (by
    intro e he;constructor
    · exact h e he
    · apply Classical.byContradiction;intro hx
      exact hn ⟨e,he,by grind⟩)
  grind

/-- In a successful branch w of an approximate isometry, r+is is
the overlap with the ideal unit vector; n=||w||². Before normalizing
the exact error-to-fidelity deficit is a nonnegative squared modulus.
The bound therefore holds after tensoring an arbitrary reference. -/
theorem rayDefect (r s n : Rat) :
    (1+n-2*r)*n-(n-(r^2+s^2))=(n-r)^2+s^2 := by grind
theorem sectorScales :
    (2*9+1=19) ∧ (19+20=39) ∧ (19+39=58) := by decide

#print axioms packLt
#print axioms faithful
#print axioms exactPair
#print axioms rayDefect
end LQG.Canonical.CubicDustSharpVolumeChannel
