import LQG.Canonical.ChangingSpinConePencil
import LQG.Canonical.ChangingSpinShellRates
/-! Faithfulness of the finite cone used in the exact Green calculation:
its indices are in bijection with the original full Dirichlet ball of
ordered graph words. Equal terminal spins do not identify different
indices. The label inherited by a child is exactly the physical
doubled-spin recursion, including the exceptional 1/2↔wall rule. -/
namespace LQG.Canonical.ConePencil
def outward : V n→List Bool
  | .root=>[]
  | .child b p=>b::outward p
theorem reversed (p:V n) : word p=(outward p).reverse := by
  induction p with
  | root=>rfl
  | child b p ih=>simp [word,outward,ih]
theorem length_le (p:V n) : (outward p).length≤n := by
  induction p with
  | root=>simp [outward]
  | child b p ih=>simp [outward];omega
def pack : (u:List Bool)→(n:Nat)→u.length≤n→V n
  | [],_,_=>.root
  | _::_,0,h=>False.elim (by simp at h)
  | b::u,n+1,h=>.child b (pack u n (by simpa using h))

theorem decode (u:List Bool) (n:Nat) (h:u.length≤n) : outward (pack u n h)=u := by
  induction u generalizing n with
  | nil=>rfl
  | cons b u ih=>cases n with
    | zero=>simp at h
    | succ n=>simp [pack,outward,ih]
theorem encode (p:V n) : pack (outward p) n (length_le p)=p := by
  induction p with
  | root=>rfl
  | child b p ih=>simp [pack,outward,ih]

theorem word_unique (n:Nat) (w:List Bool) (h:w.length≤n) :
    ∃ p:V n, word p=w ∧ ∀q:V n,word q=w→q=p := by
  let p:=pack w.reverse n (by simpa using h)
  have o:outward p=w.reverse:=decode _ _ _
  refine ⟨p,by rw [reversed,o,List.reverse_reverse],?_⟩
  intro q eq
  have oe:outward q=outward p:=by rw [o,←eq,reversed,List.reverse_reverse]
  calc
    q = pack (outward q) n (length_le q) := (encode q).symm
    _ = p := by simpa only [oe] using encode p

def terminal (s:Nat) : V n→Nat
  | .root=>s
  | .child b p=>terminal (ShellRates.next s b) p
theorem endpoint (baseWord:List Bool) (p:V n) :
    ChangingSpinHistory.twice (word p ++ baseWord)=terminal (ChangingSpinHistory.twice baseWord) p := by
  induction p generalizing baseWord with
  | root=>simp [word,terminal]
  | child b p ih=>
    simp only [word,List.append_assoc,List.cons_append,List.nil_append,terminal]
    rw [ih]
    exact congrArg (fun s=>terminal s p) (ShellRates.true_next baseWord b)
#print axioms word_unique
#print axioms endpoint
end LQG.Canonical.ConePencil
