import Lean

/-! Finite spatial incidence needed to turn the actual one-plaquette
volume-production amplitude into a common-cylinder strong-generator test. -/
namespace LQG.Geometry.HLLActualRefinementVolumeBirth

def OldRow (p y : Nat) : Prop := ∃ k, y=p*k

/-- If both x-directed sides of a fine xy face belonged to the old
cubical 1-skeleton, their two successive y rows would both be old. -/
theorem noAdjacentOldRows (p y : Nat) (h : 2≤p) :
    ¬ (OldRow p y ∧ OldRow p (y+1)) := by
  rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  have hkl : k<l := by
    by_cases he : l≤k
    · have hm := Nat.mul_le_mul_left p he
      omega
    · omega
  have hg := Nat.mul_le_mul_left p (show k+1≤l by omega)
  rw [Nat.mul_succ] at hg
  omega

/-- Use a nonnegative lift of the final pre-periodic row. When the
next row is the seam, the same obstruction still applies. -/
theorem lastFineRowNotOld (p n : Nat) (hp : 2≤p) (hn : 0<n) :
    ¬ OldRow p (p*n-1) := by
  intro hl
  have hn' : 0<p*n := Nat.mul_pos (by omega) hn
  have hseam : p*n-1+1=p*n := by omega
  exact noAdjacentOldRows p (p*n-1) hp ⟨hl, ⟨n,hseam⟩⟩

def corners : Nat → List (Nat × Bool × Bool)
  | 0 => []
  | n+1 => corners n ++ [(n,false,false),(n,false,true),(n,true,false),(n,true,true)]

theorem actualSquareCount (n : Nat) : (corners n).length=n*4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [corners,ih,Nat.succ_mul]

/-- Four orthogonal supports at each physical vertex contribute equally
to the *inclusive one-plaquette* intensity, regardless of amplitude signs. -/
def inclusiveWeight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => inclusiveWeight n w+w+w+w+w

theorem inclusiveBorn (n w : Nat) : inclusiveWeight n w=4*n*w := by
  induction n with
  | zero => simp [inclusiveWeight]
  | succ n ih =>
    simp only [inclusiveWeight,ih,Nat.mul_succ,Nat.add_mul]
    omega

theorem fluxFactor : 4*3=12 ∧ 4*32=128 ∧ 8*(4*4^2*3)=3*8^3 := by decide

/-- Stated for an arbitrary test of two vectors being within one fixed
positive tolerance. A persistent fresh-shell gap contradicts the corresponding
necessary Cauchy tail condition; specialize to any Hilbert norm tolerance. -/
theorem positiveNewShellBlocksCauchy {A : Type} (v : Nat→A)
    (near : A→A→Prop) (gap : ∀ n, ¬ near (v (n+1)) (v n)) :
    ¬ (∃ m, ∀ i j, m≤i → m≤j → near (v i) (v j)) := by
  rintro ⟨m,h⟩
  exact gap m (h (m+1) m (by omega) (by omega))

end LQG.Geometry.HLLActualRefinementVolumeBirth
