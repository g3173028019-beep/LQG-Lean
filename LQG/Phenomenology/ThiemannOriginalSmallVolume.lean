import Std

/-! # Exact low-volume stencil before the large-volume simplification
Assanioussi et al., arXiv:1906.05315v1, Appendix A, integer lattice
coefficients F,g,G,G₀ with all absolute values still present. On the
positive 4n tape, the apparently offending G(4) only connects a nonzero
site to ν=0, annihilated by the two exterior square-root volume factors.
The 4→−4 transition has G(0)=0 even before densitization. The diagonal
coef at 4 must also be checked, since one of its primitive finite
differences is exceptional. No enumeration cutoff is used. -/
namespace LQG.Phenomenology.TRBareStencil

def mag (z:Int):Int:=if z<0 then -z else z
def F(z:Int):Int:= -mag z*(mag (z+1)-mag (z-1))
def F0(z:Int):Int:=F (z+2)+F (z-2)
def g(z:Int):Int:=F z*(mag (z-2)-mag (z+2))
def G(z:Int):Int:= -F z*(g (z-3)-g (z-1))*(g (z+1)-g (z+3))
def G0(z:Int):Int:= -F (z-4)*(g (z-3)-g (z-1))*(g (z-3)-g (z-1))-
                     F (z+4)*(g (z+1)-g (z+3))*(g (z+1)-g (z+3))

theorem mag_nn {z:Int}(h:0≤z):mag z=z:=by
  simp [mag,show ¬z<0 by omega]

theorem bareF {z:Int}(h:0≤z):F z= -2*z:=by
  by_cases a:z=0
  · subst z;decide
  · unfold F
    rw [mag_nn h,mag_nn (show 0≤z+1 by omega),mag_nn (show 0≤z-1 by omega)]
    grind

theorem bareg {z:Int}(h:2≤z):g z=8*z:=by
  unfold g
  rw [bareF (by omega),mag_nn (show 0≤z-2 by omega),mag_nn (show 0≤z+2 by omega)]
  grind

theorem bareG {z:Int}(h:5≤z):G z=512*z:=by
  unfold G
  rw [bareF (by omega),bareg (show 2≤z-3 by omega),bareg (show 2≤z-1 by omega),
      bareg (show 2≤z+1 by omega),bareg (show 2≤z+3 by omega)]
  grind

theorem bareG0 {z:Int}(h:5≤z):G0 z=1024*z:=by
  unfold G0
  rw [bareF (show 0≤z-4 by omega),bareF (show 0≤z+4 by omega),
      bareg (show 2≤z-3 by omega),bareg (show 2≤z-1 by omega),
      bareg (show 2≤z+1 by omega),bareg (show 2≤z+3 by omega)]
  grind

/-- In particular the *bare* G at 4 is NOT the bulk value; substituting
the large-volume simplification pointwise here would give a false claim. -/
theorem exceptional_inputs :
    g 1=4 ∧ G 0=0 ∧ G 4=2560 ∧ G 4≠512*4 ∧ G0 4=4096:=by decide

/-- Raw finite-difference coefficients for an arbitrary allowed input v,
before applying the outer √|v| factors. Only the link landing at zero
requires the disjunction in the last slot. -/
theorem original_column (n:Nat) :
    let v:Int:=4*(Int.ofNat n+1)
    F (v+2)= -2*(v+2) ∧ F (v-2)= -2*(v-2) ∧ F0 v= -4*v ∧
    G (v+4)=512*(v+4) ∧ G0 v=1024*v ∧
    (v-8=0 ∨ G (v-4)=512*(v-4)):=by
  let v:Int:=4*(Int.ofNat n+1)
  change F (v+2) = -2*(v+2) ∧ F (v-2) = -2*(v-2) ∧ F0 v = -4*v ∧
    G (v+4) = 512*(v+4) ∧ G0 v = 1024*v ∧ (v-8=0 ∨ G (v-4)=512*(v-4))
  have hn : 0 ≤ Int.ofNat n := Int.ofNat_zero_le n
  have classif:v=4 ∨ v=8 ∨ 12≤v:=by unfold v;omega
  have h4:4≤v:=by unfold v;omega
  have fu:=bareF (show 0≤v+2 by omega)
  have fd:=bareF (show 0≤v-2 by omega)
  have f0:F0 v= -4*v:=by unfold F0;rw [fu,fd];omega
  refine ⟨fu,fd,f0,bareG (by omega),?_,?_⟩
  · rcases classif with x|x|x
    · rw [x];decide
    · apply bareG0;omega
    · apply bareG0;omega
  · rcases classif with x|x|x
    · right;rw [x];decide
    · left;omega
    · exact Or.inr (bareG (by omega))

end LQG.Phenomenology.TRBareStencil
#print axioms LQG.Phenomenology.TRBareStencil.original_column
#print axioms LQG.Phenomenology.TRBareStencil.exceptional_inputs
