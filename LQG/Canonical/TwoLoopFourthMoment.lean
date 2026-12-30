import LQG.Canonical.OppositeMatrixNorm
import LQG.Canonical.ChildSecular
/-! Compare the original zero/one graph compression with its explicit
unmarked opposite-wedge two-loop enlargement. The first three vacuum
moments agree. The fourth differs by 60 κ₁(4)² κ₁(6)², independent of the
Lorentzian diagonal on the new layer. No arbitrary guess at its value
or at the effects of other two-loop geometries is necessary. -/
namespace LQG.Canonical.ChildOpen.TwoLoop
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
open LQG.Canonical.HalfArray (leg)
abbrev Old:=B⊕Rows
abbrev Extended:=Old⊕Duo
def upper(b:ℝ):Matrix Duo Old ℂ:=fromCols 0 (J b)
def enlarged(p:InputData)(b:ℝ)(Z:Mat Duo):Mat Extended:=fromBlocks p.matrix (upper b)ᴴ (upper b) Z
def embed(x:Old→ℂ):Extended→ℂ:=Sum.elim x 0
theorem herm (p:InputData)(b:ℝ)(Z:Mat Duo)(hz:Z.IsHermitian):(enlarged p b Z).IsHermitian:=by
  have h:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
  unfold enlarged Matrix.IsHermitian;rw [fromBlocks_conjTranspose,h.eq,hz.eq,conjTranspose_conjTranspose]
theorem act_embed (p:InputData)(b:ℝ)(Z:Mat Duo)(x:Old→ℂ):
    enlarged p b Z*ᵥembed x=Sum.elim (p.matrix*ᵥx) (upper b*ᵥx):=by
  simp [enlarged,embed,fromBlocks_mulVec]
theorem first_exact(p:InputData)(b:ℝ)(Z:Mat Duo)(w:B→ℂ):
    enlarged p b Z*ᵥembed (vacuum w)=embed (p.matrix*ᵥvacuum w):=by
  rw [act_embed];simp [embed,upper,vacuum,fromCols_mulVec_sumElim]
def step {α:Type} [Fintype α] (A:Mat α)(x:α→ℂ):ℕ→(α→ℂ)
  | 0 => x
  | k + 1 => A*ᵥstep A x k
theorem step_pow {α:Type} [Fintype α] [DecidableEq α] (A:Mat α)(x:α→ℂ)(n:ℕ):
    step A x n=A^n*ᵥx:=by
  induction n with
  | zero=>simp [step]
  | succ n ih=>rw [step,ih,pow_succ',←mulVec_mulVec]
theorem second_exact(p:InputData)(b:ℝ)(Z:Mat Duo)(w:B→ℂ)(hw:gauss leg w):
    step (enlarged p b Z) (embed (vacuum w)) 2=
      Sum.elim (step p.matrix (vacuum w) 2) (J b*ᵥbornVec p.κ₁ w):=by
  change enlarged p b Z*ᵥ(enlarged p b Z*ᵥembed (vacuum w))=_
  rw [first_exact,act_embed]
  have eq:upper b*ᵥ(p.matrix*ᵥvacuum w)=J b*ᵥbornVec p.κ₁ w:=by
    have first:=first_column p.β p.κ₁ p.κ₄ p.κ₆ p.c₄ p.c₆ w hw
    change p.matrix*ᵥvacuum w=_ at first
    rw [first,upper,fromCols_mulVec_sumElim,zero_mulVec,zero_add]
  rw [eq];rfl
private theorem move {α:Type} [Fintype α] (A:Mat α)(h:A.IsHermitian)(v w:α→ℂ):
    star v ⬝ᵥ(A*ᵥw)=star (A*ᵥv) ⬝ᵥw:=by
  simpa only [h.eq] using adjacent A v w
private theorem old_pair (u v:Old→ℂ)(z:Duo→ℂ):star (embed u) ⬝ᵥSum.elim v z=star u ⬝ᵥv:=by
  simp [embed,Function.star_sumElim,sumElim_dotProduct_sumElim]
theorem first_three(p:InputData)(b:ℝ)(Z:Mat Duo)(hz:Z.IsHermitian)(v w:B→ℂ)(hw:gauss leg w) (k:Fin 4):
    star (embed (vacuum v)) ⬝ᵥstep (enlarged p b Z) (embed (vacuum w)) k.val=
      star (vacuum v) ⬝ᵥstep p.matrix (vacuum w) k.val:=by
  have small:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
  have large:=herm p b Z hz
  fin_cases k
  · exact old_pair _ _ _
  · change star _ ⬝ᵥ(enlarged p b Z*ᵥembed (vacuum w))=_
    rw [first_exact];exact old_pair _ _ _
  · change star _ ⬝ᵥstep (enlarged p b Z) (embed (vacuum w)) 2=_
    rw [second_exact _ _ _ _ hw];exact old_pair _ _ _
  · change star _ ⬝ᵥ(enlarged p b Z*ᵥstep (enlarged p b Z) (embed (vacuum w)) 2)=
      star _ ⬝ᵥ(p.matrix*ᵥstep p.matrix (vacuum w) 2)
    rw [move _ large,move _ small,first_exact,second_exact _ _ _ _ hw];exact old_pair _ _ _
theorem fourth_excess(p:InputData)(b:ℝ)(Z:Mat Duo)(hz:Z.IsHermitian)(v w:B→ℂ)(hv:gauss leg v)(hw:gauss leg w):
    star (embed (vacuum v)) ⬝ᵥstep (enlarged p b Z) (embed (vacuum w)) 4=
      star (vacuum v) ⬝ᵥstep p.matrix (vacuum w) 4+((60*p.κ₁^2*b^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  have balance {α:Type} [Fintype α] (A:Mat α)(H:A.IsHermitian)(x y:α→ℂ):
      star x ⬝ᵥstep A y 4=star (step A x 2) ⬝ᵥstep A y 2:=by
    change star x ⬝ᵥ(A*ᵥ(A*ᵥstep A y 2))=_
    rw [move _ H,move _ H];rfl
  have small:p.matrix.IsHermitian:=symmetric _ _ _ _ _ _
  rw [balance _ (herm p b Z hz),balance p.matrix small,second_exact _ _ _ _ hv,
      second_exact _ _ _ _ hw,Function.star_sumElim,sumElim_dotProduct_sumElim,norm60 _ _ _ _ hw]
#print axioms second_exact
#print axioms first_three
#print axioms fourth_excess
end
end LQG.Canonical.ChildOpen.TwoLoop
