import Std.Tactic

/-! Finite arbitrary-volume-chain certificate for the true LQC link
resistance estimate. Two independent real components represent the
full complex scalar amplitude. No bound is proved from a fixed size
truncation and the proof requires no external library. -/
namespace LQG.Phenomenology.ExponentialVolumeLinkHardy
open Lean.Grind

structure Edge (R : Type) where
  w : R
  s : R
  x : R
  y : R

section Algebra
variable {R : Type} [CommRing R]

def norm2 (x y : R) := x^2+y^2

def dist (v : List (Edge R)) : R :=
  match v with | [] => 0 | l::ls => l.s+dist ls
def energy (v : List (Edge R)) : R :=
  match v with | [] => 0 | l::ls => l.w*norm2 l.x l.y+energy ls
def jumpX (v : List (Edge R)) : R :=
  match v with | [] => 0 | l::ls => l.x+jumpX ls
def jumpY (v : List (Edge R)) : R :=
  match v with | [] => 0 | l::ls => l.y+jumpY ls

/-- One exact squared difference between weighted slopes of genuinely
different volume links; no assumption about their relative weights. -/
def deviation (l m : Edge R) : R :=
  l.s*m.s*norm2 (m.w*m.x-l.w*l.x) (m.w*m.y-l.w*l.y)

def row (l : Edge R) (ls : List (Edge R)) : R :=
  match ls with | [] => 0 | m::ms => deviation l m+row l ms

def allPairs (ls : List (Edge R)) : R :=
  match ls with | [] => 0 | l::ms => row l ms+allPairs ms

private theorem component_deviation (s t w v x y : R)
    (hl : s*w=1) (hm : t*v=1) :
    s*t*(v*y-w*x)^2=s*v*y^2+t*w*x^2-2*x*y := by
  calc
    _ = (t*v)*(s*v*y^2)+(s*w)*(t*w*x^2)-2*(s*w)*(t*v)*x*y := by grind
    _ = _ := by rw [hl,hm]; grind

theorem one_pair (l m : Edge R) (hl : l.s*l.w=1) (hm : m.s*m.w=1) :
    deviation l m=
      l.s*m.w*norm2 m.x m.y + m.s*l.w*norm2 l.x l.y-
        2*(l.x*m.x+l.y*m.y) := by
  have hx := component_deviation l.s m.s l.w m.w l.x m.x hl hm
  have hy := component_deviation l.s m.s l.w m.w l.y m.y hl hm
  unfold deviation norm2
  grind

theorem row_identity (l : Edge R) (ls : List (Edge R))
    (hl : l.s*l.w=1) (hls : ∀ m∈ls, m.s*m.w=1) :
    row l ls=l.s*energy ls+dist ls*l.w*norm2 l.x l.y
            -2*(l.x*jumpX ls+l.y*jumpY ls) := by
  induction ls with
  | nil => simp [row,energy,dist,jumpX,jumpY] <;> grind
  | cons m ms ih =>
    have hm := hls m (by simp)
    have htail : ∀ z∈ms, z.s*z.w=1 := fun z hz => hls z (by simp [hz])
    simp only [row,energy,dist,jumpX,jumpY,one_pair l m hl hm,ih htail]
    grind

/-- Lagrange identity for *every* finite interval on the nonzero
volume half-lattice. Its discarded term is a constructive residual
rather than an assumed Cauchy bound. -/
theorem arbitrary_chain_deficit (ls : List (Edge R))
    (hs : ∀ m∈ls, m.s*m.w=1) :
    dist ls*energy ls-norm2 (jumpX ls) (jumpY ls)=allPairs ls := by
  induction ls with
  | nil => simp [dist,energy,jumpX,jumpY,norm2,allPairs] <;> grind
  | cons l ms ih =>
    have hl := hs l (by simp)
    have ht : ∀ z∈ms, z.s*z.w=1 := fun z hz => hs z (by simp [hz])
    have tail := ih ht
    have r := row_identity l ms hl ht
    simp only [dist,energy,jumpX,jumpY,allPairs]
    unfold norm2 at *
    grind

/-- Terminal and initial amplitudes telescope on actual integer
volumes, independently of the number of neighboring stencil links. -/
def chain (w s X Y : Nat → R) (n m : Nat) : List (Edge R) :=
  match m with
  | 0 => []
  | k+1 => ⟨w n,s n,X (n+1)-X n,Y (n+1)-Y n⟩::chain w s X Y (n+1) k

theorem chain_jumps (w s X Y : Nat → R) (n m : Nat) :
    jumpX (chain w s X Y n m)=X (n+m)-X n ∧
    jumpY (chain w s X Y n m)=Y (n+m)-Y n := by
  induction m generalizing n with
  | zero => simp [chain,jumpX,jumpY] <;> grind
  | succ k ih =>
    have step := ih (n+1)
    have ix : n+1+k=n+(k+1) := by omega
    simp only [chain,jumpX,jumpY]
    rw [step.1,step.2,ix]
    grind

theorem chain_pointwise {w s X Y : Nat → R} (n m : Nat)
    (h : ∀ k, s k*w k=1) : ∀l∈chain w s X Y n m, l.s*l.w=1 := by
  induction m generalizing n with
  | zero => simp [chain]
  | succ m ih =>
    intro l hl
    simp only [chain,List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact h n
    · exact ih (n+1) l hl

end Algebra

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

private theorem dev_nonneg (l m : Edge R) (hl : 0≤l.s) (hm : 0≤m.s) :
    0≤deviation l m := by
  have h₁ := OrderedRing.sq_nonneg (a:=m.w*m.x-l.w*l.x)
  have h₂ := OrderedRing.sq_nonneg (a:=m.w*m.y-l.w*l.y)
  have hn : 0≤norm2 (m.w*m.x-l.w*l.x) (m.w*m.y-l.w*l.y) := by
    unfold norm2; grind
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hl hm) hn

private theorem row_nonneg (l : Edge R) (ls : List (Edge R))
    (hl : 0≤l.s) (hls : ∀ m∈ls, 0≤m.s) : 0≤row l ls := by
  induction ls with
  | nil => simp [row]
  | cons m ms ih =>
    have hm := hls m (by simp)
    have ht : ∀z∈ms,0≤z.s := fun z hz => hls z (by simp [hz])
    have h1 := dev_nonneg l m hl hm
    have h2 := ih ht
    simp only [row]
    grind

private theorem allpairs_nonneg (ls : List (Edge R))
    (hls : ∀ m∈ls, 0≤m.s) : 0≤allPairs ls := by
  induction ls with
  | nil => simp [allPairs]
  | cons m ms ih =>
    have hm := hls m (by simp)
    have ht : ∀z∈ms,0≤z.s := fun z hz => hls z (by simp [hz])
    have h1 := row_nonneg m ms hm ht
    have h2 := ih ht
    simp only [allPairs]
    grind

theorem endpoint_bound (ls : List (Edge R))
    (hr : ∀e∈ls, e.s*e.w=1) (hp : ∀e∈ls, 0≤e.s) :
    norm2 (jumpX ls) (jumpY ls) ≤ dist ls*energy ls := by
  have eq := arbitrary_chain_deficit ls hr
  have hpos := allpairs_nonneg ls hp
  grind

private theorem chain_nonnegative {w s X Y : Nat → R} (n m : Nat)
    (h : ∀ k, 0≤s k) : ∀l∈chain w s X Y n m, 0≤l.s := by
  induction m generalizing n with
  | zero => simp [chain]
  | succ m ih =>
    intro l hl
    simp only [chain,List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact h n
    · exact ih (n+1) l hl

/-- The original physical complex amplitude satisfies this on every
actual window n,...,n+m: use w(k)=k+1/2, s(k)=1/(k+1/2).
The quadratic energy is the sum of the genuine adjacent Θ links. -/
theorem actual_window (w s X Y : Nat → R) (n m : Nat)
    (hw : ∀k, s k*w k=1) (hs : ∀k, 0≤s k) :
    norm2 (X (n+m)-X n) (Y (n+m)-Y n) ≤
      dist (chain w s X Y n m)*energy (chain w s X Y n m) := by
  have h := endpoint_bound (chain w s X Y n m)
    (chain_pointwise n m hw) (chain_nonnegative n m hs)
  have js := chain_jumps w s X Y n m
  rw [js.1,js.2] at h
  exact h

end Ordered
end LQG.Phenomenology.ExponentialVolumeLinkHardy
