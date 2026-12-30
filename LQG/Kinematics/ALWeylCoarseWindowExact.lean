import Std.Tactic

/-! The complete finite momentum-window isolation behind the
common-vertex test. No enumeration cutoff in the number of sites,
refinements, Fourier aliases or possible low momenta. -/
namespace LQG.Kinematics.WeylCoarseWindowExact
open Lean.Grind

def bit (b : Bool) : Int := if b then 1 else 0
def low (n r : Int) : Prop := -n < 2*r ∧ 2*r < n

/-- Coarse sites number N1=2n. A fine momentum r+n*m*b
restricts to the common character q+n*c precisely modulo 2n.
t is an unrestricted periodic lift. -/
def compatible (n m q r : Int) (b c : Bool) : Prop :=
  ∃ t : Int, r+n*m*bit b=q+n*bit c+2*n*t

def landing (m : Int) (b c : Bool) : Prop := (m*bit b)%2=bit c

theorem small_multiple {n d k : Int} (hn:0<n)
    (hlo: -n<d) (hhi:d<n) (eq:d=n*k) : k=0 := by
  by_cases hp : 0<k
  · have u := Int.mul_nonneg (show 0≤n by omega) (show 0≤k-1 by omega)
    have id : n*k=n*(k-1)+n := by grind
    omega
  · by_cases hzero : k=0
    · exact hzero
    · have u := Int.mul_nonneg (show 0≤n by omega) (show 0≤ -k-1 by omega)
      have id : n*k= -(n*(-k-1))-n := by grind
      omega

theorem exact_axis (n m q r : Int) (big:5≤n) (qpos:0≤q) (qsmall:q≤1)
    (b c : Bool) : low n r ∧ compatible n m q r b c ↔
      r=q ∧ landing m b c := by
  constructor
  · rintro ⟨⟨lo,hi⟩,t,ht⟩
    have e : r-q=n*(bit c-m*bit b+2*t) := by grind
    have z := small_multiple (show 0<n by omega) (show -n<r-q by omega)
      (show r-q<n by omega) e
    have rz : r=q := by rw [z] at e; omega
    have cc : 0≤bit c ∧ bit c<2 := by cases c <;> decide
    refine ⟨rz,?_⟩
    dsimp [landing]
    omega
  · rintro ⟨hr,h⟩
    subst r
    refine ⟨⟨by omega,by omega⟩,⟨(m*bit b)/2,?_⟩⟩
    have de : m*bit b = bit c + 2*((m*bit b)/2) := by
      dsimp [landing] at h
      omega
    calc q+n*m*bit b=q+n*(m*bit b) := by grind
         _=q+n*(bit c+2*((m*bit b)/2)) := by
            exact congrArg (fun x : Int => q+n*x) de
         _=q+n*bit c+2*n*((m*bit b)/2) := by grind

abbrev Vector := Fin 3 → Int
abbrev Node := Fin 3 → Bool

def live (n m : Int) (q r : Vector) (b c : Node) : Prop :=
  ∀ i, low n (r i) ∧ compatible n m (q i) (r i) (b i) (c i)

/-- For a three-dimensional measured common momentum, the entire
surviving fine residual is unique. Its full set of physical nodal
lifts is precisely the componentwise parity image, not a selection
of sample integer momenta. -/
theorem exact_full_window (n m : Int) (big:5≤n) (q r : Vector)
    (small:∀ i, 0≤q i ∧ q i≤1) (b c : Node) :
    live n m q r b c ↔ r=q ∧ ∀ i, landing m (b i) (c i) := by
  constructor
  · intro h
    have each := fun i => (exact_axis n m (q i) (r i) big
      (small i).1 (small i).2 (b i) (c i)).mp (h i)
    exact ⟨funext (fun i => (each i).1),fun i => (each i).2⟩
  · rintro ⟨hr,h⟩
    subst r
    intro i
    exact (exact_axis n m (q i) (q i) big (small i).1
      (small i).2 (b i) (c i)).mpr ⟨rfl,h i⟩

theorem even_image (k : Int) (b c : Bool) :
    landing (2*k) b c ↔ c=false := by
  cases b <;> cases c <;> simp [landing,bit] <;> omega

theorem odd_image (k : Int) (b c : Bool) :
    landing (2*k+1) b c ↔ b=c := by
  cases b <;> cases c <;> simp [landing,bit] <;> omega

end LQG.Kinematics.WeylCoarseWindowExact
