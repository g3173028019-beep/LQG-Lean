import Std

/-! # Actual extensive-rotation exponential coefficient and phase noncancellation
The single complex exponential before extracting the imaginary part of
the source residue is exp((S+i d)t). An exact all-m finite coefficient
identity makes a *pre*-cancellation relative bound possible. Two true
numbers n,n+4 in the same permitted congruence class then cannot both
lose their sine factor at any fixed strictly subextremal rotation. -/
namespace LQG.Phenomenology.SelfDualExtensivePhase
open Lean.Grind Std
section Coefficient
variable {R:Type} [Field R]

def scalar : Nat → R
  | 0 => 0
  | n+1 => scalar n+1

def falling (m:Nat) : Nat → R
  | 0 => 1
  | j+1 => falling m j*scalar (m-j)

/-- E is the *actual* exponential sequence: E₀=1 and (j+1)E_(j+1)=U E_j.
Only the adjacent recurrence is needed (also valid when U is complex).
Avoiding factorial division makes coefficient transport exact. -/
theorem move (U:R) (E:Nat→R) (ode:∀j, U*E j=scalar (j+1)*E (j+1))
    (m j:Nat) (hj:j≤m) : E (m-j)*U^j=E m*falling m j := by
  induction j with
  | zero => simp only [Nat.sub_zero,Semiring.pow_zero,falling]
  | succ j ih =>
    have hc: m-(j+1)+1=m-j := by omega
    have t:=ode (m-(j+1)); rw [hc] at t
    have p:=ih (by omega); rw [Semiring.pow_succ,falling]; grind

def raw (E f:Nat→R) (m:Nat): Nat→R
  | 0=>0
  | j+1=>raw E f m j+f j*E (m-j)

def tilted (U:R) (f:Nat→R) (m:Nat):Nat→R
  | 0=>0
  | j+1=>tilted U f m j+f j*falling m j*U^(m-j)

theorem exact_residue_coefficient (U:R) (E f:Nat→R)
    (ode:∀j,U*E j=scalar (j+1)*E (j+1)) (m j:Nat) (last:j≤m+1) :
    raw E f m j*U^m=E m*tilted U f m j := by
  induction j with
  | zero => unfold raw tilted; grind
  | succ j ih =>
    have hj:j≤m := by omega
    have h:=move U E ode m j hj; have p:=ih (by omega)
    have r:U^m=U^j*U^(m-j) := by rw [←Semiring.pow_add]; congr 1; omega
    rw [raw,tilted]; grind
end Coefficient
section Oscillation
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def s4 (c s:R) := 4*s*c*(c^2-s^2)
def c4 (c s:R) := (c^2-s^2)^2-4*s^2*c^2

theorem genuine_rotation (c s a:R) (norm:c^2+s^2=1) (phys:s=a*c) :
    s4 c s*(1+a^2)^2=4*a*(1-a^2) ∧ (c4 c s)^2+(s4 c s)^2=1 := by
  unfold c4 s4; constructor <;> grind

theorem phase_gap (a c s:R) (ha:0<a) (hb:a<1) (norm:c^2+s^2=1) (phys:s=a*c) : 0<s4 c s := by
  have eq:=(genuine_rotation c s a norm phys).1
  have p:=OrderedRing.mul_pos (show 0<1-a by grind) (show 0<1+a by grind)
  have r:=OrderedRing.mul_pos ha (show 0<1-a^2 by grind)
  have c2:=OrderedRing.mul_nonneg (show 0≤a by grind) (show 0≤a by grind)
  have d:0<1+a^2 := by grind
  have e:=OrderedRing.mul_pos d d
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0<(1+a^2)^2 by grind)).mp
  grind

theorem bounded_product (x y B:R) (h₀:-1≤x) (h₁:x≤1) (l:-B≤y) (r:y≤B) :
    -B≤x*y ∧ x*y≤B := by
  have a:=OrderedRing.mul_nonneg (show 0≤1+x by grind) (show 0≤B+y by grind)
  have b:=OrderedRing.mul_nonneg (show 0≤1-x by grind) (show 0≤B-y by grind)
  have c:=OrderedRing.mul_nonneg (show 0≤1+x by grind) (show 0≤B-y by grind)
  have d:=OrderedRing.mul_nonneg (show 0≤1-x by grind) (show 0≤B+y by grind)
  grind

/-- x,y are the cosine and sine at n−2; X,Y at n+2, corresponding
precisely to the next allowed n+4 sector of the selected measure. -/
theorem two_true_puncture_numbers (x y X Y c s B:R) (norm:x*x+y*y=1)
    (x0:-1≤x) (x1:x≤1) (X0:-1≤X) (X1:X≤1)
    (rotX:X=x*c4 c s-y*s4 c s) (rotY:Y=y*c4 c s+x*s4 c s)
    (a:-B≤y) (b:y≤B) (A:-B≤Y) (b':Y≤B) : s4 c s≤2*B := by
  have d:x*Y-X*y=s4 c s := by grind
  have u:=bounded_product x Y B x0 x1 A b'
  have v:=bounded_product X y B X0 X1 a b
  grind
end Oscillation
end LQG.Phenomenology.SelfDualExtensivePhase
#print axioms LQG.Phenomenology.SelfDualExtensivePhase.exact_residue_coefficient
#print axioms LQG.Phenomenology.SelfDualExtensivePhase.phase_gap
#print axioms LQG.Phenomenology.SelfDualExtensivePhase.two_true_puncture_numbers
