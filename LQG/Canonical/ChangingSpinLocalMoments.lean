import LQG.Canonical.ChangingSpinOrderedTrace
/-! The first and second raw spectral moments are diagonal entries of
the ACTUAL finite word Hamiltonian and its square. At an interior
word the variance is the sum of all three squared hoppings, not just
the rate summed over the two allowed creations. The coefficient
derivation uses powers of the full pencil, not a radial walk. -/
namespace LQG.Canonical.LocalMoments
open Lean.Grind Std ConePencil ConeHP AllWordGreen OrderedTrace SpinForm
variable {S K:Type}[CommRing K]
def oneStep(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(p:V n):K:=
  pencil next x a n s (unit n p) p
def twoStep(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(p:V n):K:=
  pencil next x a n s (pencil next x a n s (unit n p)) p

theorem inner_col(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(b:Bool)(p q:V n):
    pencil next x a (n+1) s (unit (n+1) (.child b p)) (.child b q)=
      pencil next x a n (next s b) (unit n p) q:=by
  rw [unit,put_pencil];simp only [put,spike,ite_true];grind

theorem moment_child1(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(b:Bool)(p:V n):
    oneStep next x a (n+1) s (.child b p)=oneStep next x a n (next s b) p:=
  inner_col next x a n s b p p
theorem moment_child2(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(b:Bool)(p:V n):
    twoStep next x a (n+1) s (.child b p)=twoStep next x a n (next s b) p+spike (a s b^2) p:=by
  unfold twoStep
  change pencil next x a n (next s b)
    (fun q=>pencil next x a (n+1) s (unit (n+1) (.child b p)) (.child b q)) p-
    spike (a s b*pencil next x a (n+1) s (unit (n+1) (.child b p)) .root) p=_
  have fn:=funext (inner_col next x a n s b p)
  rw [fn]
  rw [unit,put_pencil]
  cases p <;>simp only [unit,put,spike] <;>grind

theorem moment_root1(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S):
    oneStep next x a n s .root=x s:=by
  cases n <;>simp only [oneStep,pencil,unit,spike] <;>grind

private theorem zero_col (next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(p:V n):
    pencil next x a n s (fun _=>0) p=0:=by
  have id:(fun _:V n=>(0:K))=fun (_:V n)=>0*(0:K):=by funext;grind
  rw [id,pencil_scale];grind
private theorem first_neigh(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(b:Bool):
    pencil next x a (n+1) s (unit (n+1) .root) (.child b .root)= -a s b:=by
  simp only [pencil,unit,spike,zero_col];grind
theorem moment_root2(next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S):
    twoStep next x a (n+1) s .root=x s^2+(a s true)^2+(a s false)^2:=by
  change x s*oneStep next x a (n+1) s .root-
    (a s true*pencil next x a (n+1) s (unit (n+1) .root) (.child true .root)+
     a s false*pencil next x a (n+1) s (unit (n+1) .root) (.child false .root))=_
  rw [moment_root1,first_neigh,first_neigh];grind

/-- Exactly three neighbors for any non-root word with ≥1 spare
outgoing generation, with no restriction on the path before it. -/
theorem path_moments(x:Nat→K)(a:Nat→Bool→K)(σ:Nat→Bool)(spare j k:Nat):
    let n:=spare+1;let p:=path σ n j (k+1);let T:=tipAt σ (j+k+1);let parent:=tipAt σ (j+k)
    oneStep nextT x a (n+(k+1)) (tipAt σ j) p=x T ∧
    twoStep nextT x a (n+(k+1)) (tipAt σ j) p=x T^2+(a T true)^2+(a T false)^2+(a parent (σ (j+k)))^2:=by
  induction k generalizing j with
  | zero=>
    dsimp only [path,Nat.add_zero]
    rw [moment_child1,moment_root1,moment_child2,moment_root2]
    simp [spike,tipAt]
  | succ k ih=>
    have e:=ih (j+1)
    let n:=spare+1+(k+1);let p:=path σ (spare+1) (j+1) (k+1)
    let a₁:=moment_child1 nextT x a n (tipAt σ j) (σ j) p
    let a₂:=moment_child2 nextT x a n (tipAt σ j) (σ j) p
    have w:spike (a (tipAt σ j) (σ j)^2) p=0:=rfl
    dsimp only at e ⊢
    rw [show j+1+k=j+(k+1) by omega] at e
    exact ⟨a₁.trans e.1, a₂.trans (by rw [w,Semiring.add_zero];exact e.2)⟩
#print axioms path_moments
end LQG.Canonical.LocalMoments
