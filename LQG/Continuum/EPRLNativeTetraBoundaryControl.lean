import Init

/-! Original four-half-spin recoupling in the basis of two independent
normalized dimer states, with inner product G (not the identity).
The third dimer is minus the sum of the two chosen dimers. -/
namespace LQG.Continuum.EPRLNativeTetraBoundaryControl

abbrev Q := Rat
structure M where
  a : Q
  b : Q
  c : Q
  d : Q
  deriving DecidableEq

def add (x y : M) : M := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def smul (k : Q) (x : M) : M := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
def mm (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def trans (x : M) : M := ⟨x.a,x.c,x.b,x.d⟩
def trace (x : M) : Q := x.a+x.d
def I : M := ⟨1,0,0,1⟩
def Z : M := ⟨0,0,0,0⟩
def G : M := ⟨1,-1/2,-1/2,1⟩
def p₀ : M := ⟨1,-1/2,0,0⟩
def p₁ : M := ⟨0,0,-1/2,1⟩
def p₂ : M := ⟨1/2,1/2,1/2,1/2⟩

theorem actualMetricProjectors :
    mm p₀ p₀ = p₀ ∧ mm p₁ p₁ = p₁ ∧ mm p₂ p₂ = p₂ ∧
    mm G p₀ = mm (trans p₀) G ∧ mm G p₁ = mm (trans p₁) G ∧
    mm G p₂ = mm (trans p₂) G ∧ add (add p₀ p₁) p₂ = smul (3/2) I := by decide +kernel

/-- Four actual composed boundary histories span all four matrix units
over Q, and hence over C; repeated channels give p_i²=p_i. -/
def synth (a b c d : Q) : M :=
  add (add (smul ((4*a+2*b)/3) p₀) (smul ((4*d+2*c)/3) p₁))
      (add (smul (-(4*a+8*b)/3) (mm p₀ p₁)) (smul (-(4*d+8*c)/3) (mm p₁ p₀)))
theorem matrixUnits :
    synth 1 0 0 0 = ⟨1,0,0,0⟩ ∧ synth 0 1 0 0 = ⟨0,1,0,0⟩ ∧
    synth 0 0 1 0 = ⟨0,0,1,0⟩ ∧ synth 0 0 0 1 = ⟨0,0,0,1⟩ := by decide +kernel

def comm : M := add (mm p₀ p₁) (smul (-1) (mm p₁ p₀))
theorem signedGraspSquare :
    mm comm comm = smul (-3/16) I ∧ mm G comm = smul (-1) (mm (trans comm) G) := by decide +kernel

/-! Matrices over Q[u], u²=-3, u*=−u. Evaluate u=i√3, where
the two physical signed-grasp sectors are represented *exactly*. -/
structure E where
  re : M
  im : M
  deriving DecidableEq

def real (x : M) : E := ⟨x,Z⟩
def mulE (x y : E) : E :=
  ⟨add (mm x.re y.re) (smul (-3) (mm x.im y.im)), add (mm x.re y.im) (mm x.im y.re)⟩
def adjE (x : E) : E := ⟨trans x.re, smul (-1) (trans x.im)⟩
def plus : E := ⟨smul (1/2) I,smul (-2/3) comm⟩
def minus : E := ⟨smul (1/2) I,smul (2/3) comm⟩
def traceE (x : E) : Q × Q := (trace x.re,trace x.im)
theorem chiralProjectors :
    mulE plus plus = plus ∧ mulE minus minus = minus ∧ mulE plus minus = real Z ∧
    mulE (real G) plus = mulE (adjE plus) (real G) ∧
    mulE (real G) minus = mulE (adjE minus) (real G) ∧
    traceE plus = (1,0) ∧ traceE minus = (1,0) := by decide +kernel

def pairCos (p : M) : M := smul (1/3) (add I (smul (-4) p))
def mean (ρ : E) (x : M) := traceE (mulE ρ (real x))
theorem allPairLaws :
    ∀ p ∈ [p₀,p₁,p₂], ∀ ρ ∈ [plus,minus],
      mean ρ p = (1/2,0) ∧ mean ρ (pairCos p) = (-1/3,0) ∧
      mean ρ (mm (pairCos p) (pairCos p)) = (5/9,0) := by
  intro p h ρ k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h k
  rcases h with h|h|h <;> rcases k with k|k <;> subst p <;> subst ρ <;> decide +kernel

end LQG.Continuum.EPRLNativeTetraBoundaryControl
