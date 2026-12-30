import LQG.Geometry.TetraGrasp

namespace LQG.Geometry.PauliGrasp
noncomputable section
open LQG.Geometry.TetraGrasp
abbrev K2 := Bool → Bool → ℂ
abbrev K4 := Bool → Bool → Bool → Bool → ℂ

def signZ (a : Bool) : ℂ := if a then 1 else -1
def plus (v : K2) : K2 := fun a b => (if a then v false b else 0) + (if b then v a false else 0)
def minus (v : K2) : K2 := fun a b => (if a then 0 else v true b) + (if b then 0 else v a true)
def diagZ (v : K2) : K2 := fun a b => (signZ a + signZ b)/2*v a b
def cas (v : K2) : K2 := fun a b => diagZ (diagZ v) a b + (plus (minus v) a b + minus (plus v) a b)/2

theorem cas_as_swap (v : K2) (a b : Bool) : cas v a b = v a b + v b a := by
  cases a <;> cases b <;> simp [cas,diagZ,signZ,plus,minus] <;> ring

def C₁₂ (v : K4) : K4 := fun a b c d => cas (fun i j => v i j c d) a b
def C₂₃ (v : K4) : K4 := fun a b c d => cas (fun i j => v a i j d) b c
def fromCas (v : K4) : K4 := fun a b c d => Complex.I/4 * (C₁₂ (C₂₃ v) a b c d - C₂₃ (C₁₂ v) a b c d)
inductive Axis | x | y | z

def sigmaHalf (i : Axis) (b : Bool) : ℂ × Bool := match i with
  | .x => (1/2,!b)
  | .y => ((if b then -Complex.I else Complex.I)/2,!b)
  | .z => (signZ b/2,b)

def xyz (i j k : Axis) (v : K4) : K4 := fun a b c d =>
  (sigmaHalf i a).1*(sigmaHalf j b).1*(sigmaHalf k c).1*v (sigmaHalf i a).2 (sigmaHalf j b).2 (sigmaHalf k c).2 d

def triple (v : K4) : K4 := fun a b c d => xyz .x .y .z v a b c d + xyz .y .z .x v a b c d + xyz .z .x .y v a b c d - xyz .x .z .y v a b c d - xyz .z .y .x v a b c d - xyz .y .x .z v a b c d

theorem actual_triple (v : K4) : fromCas v = triple v := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> simp [fromCas,C₁₂,C₂₃,cas_as_swap,triple,xyz,sigmaHalf,signZ] <;> ring

def basis (b : Bool) : Spinor := if b then (1,0) else (0,1)
def sample (f : T) : K4 := fun a b c d => f (basis a) (basis b) (basis c) (basis d)
theorem eval_triple (F : T) : sample (Q F) = triple (sample F) := by
  rw [← actual_triple]
  funext a b c d
  simp [sample,Q,C12,C23,fromCas,C₁₂,C₂₃,cas_as_swap]

theorem pauli_orientation_eigen (t : ℂ) (ht : t^2=3) (a b c d : Bool) : triple (sample (oriented t)) a b c d = (t/4)*sample (oriented t) a b c d := by
  rw [← eval_triple]
  exact actual_eigenvector t ht _ _ _ _

#print axioms cas_as_swap
#print axioms actual_triple
#print axioms eval_triple
#print axioms pauli_orientation_eigen
end
end LQG.Geometry.PauliGrasp
