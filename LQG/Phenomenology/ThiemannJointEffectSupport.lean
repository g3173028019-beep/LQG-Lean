import Std
/-! Algebraic support theorem for joint volume effects, without assuming a
Lüders instrument. The two sharp-coordinate margins are rank-one positive
forms on the physical space. Cauchy–Schwarz for a positive joint form and
two independently measured row functionals force that entire joint form
to vanish. Works with complex scalars C and a separate ordered real field
R for diagonal values. The physical proof obtains independent rows by
evaluating the real Bessel modes at two distinct clock phases. -/
namespace LQG.Phenomenology.TRJointEffectSupport
open Std Lean.Grind
variable {V C R:Type} [Field C]

/-- Coordinate removal means x−a y. A nonzero 2×2 minor of the two
volume functionals produces a test with v(t)=0 but u(t)≠0. -/
theorem separate_functionals (remove:V→C→V→V)(u v:V→C)
    (hu:∀x a y,u (remove x a y)=u x-a*u y)
    (hv:∀x a y,v (remove x a y)=v x-a*v y)
    (x y:V)(minor:u x*v y-u y*v x≠0):
    ∃t:V,v t=0 ∧ u t≠0:=by
  by_cases z:v y=0
  · exact ⟨y,z,by intro bad;grind⟩
  · let a:=v x/v y
    have cut:a*v y=v x:=Field.div_mul_cancel z
    refine ⟨remove x a y,?_,?_⟩
    · rw [hv,cut];grind
    · rw [hu];intro bad;grind

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A positive bounded joint-effect form G dominated by one physical
coordinate row kills that row's null tests in *both* matrix elements:
PSD gives Cauchy–Schwarz, rather than merely a zero diagonal entry. -/
theorem null_joint_row (abs2:C→R)(norm_zero:abs2 0=0)
    (definite:∀a:C,abs2 a≤0→a=0)
    (G:V→V→C)(diag:V→R)(u:V→C)(psd:∀x,0≤diag x)
    (cs:∀x y,abs2 (G x y)≤diag x*diag y)
    (dom:∀x,diag x≤abs2 (u x))(x:V)(null_u:u x=0)(y:V):
    G x y=0:=by
  have low:=psd x
  have high:=dom x
  rw [null_u,norm_zero] at high
  have z:diag x=0:=by grind
  have test:=cs x y
  rw [z] at test
  apply definite;grind

/-- Full joint effect vanishes. G is taken linear in its first slot
(conjugating the usual alternative convention gives exactly this G).
No dimension, completeness, finite rank of the ambient Hilbert space,
or output-state update premise is used. -/
theorem no_simultaneous_effect
    (remove:V→C→V→V)(u v:V→C)
    (hu:∀x a y,u (remove x a y)=u x-a*u y)
    (hv:∀x a y,v (remove x a y)=v x-a*v y)
    (x₀ y₀:V)(independent:u x₀*v y₀-u y₀*v x₀≠0)
    (abs2:C→R)(norm_zero:abs2 0=0)(definite:∀a:C,abs2 a≤0→a=0)
    (G:V→V→C)(diag:V→R)(psd:∀x,0≤diag x)
    (cs:∀x y,abs2 (G x y)≤diag x*diag y)
    (domu:∀x,diag x≤abs2 (u x))(domv:∀x,diag x≤abs2 (v x))
    (linear:∀x a y z,G (remove x a y) z=G x z-a*G y z):
    ∀x z,G x z=0:=by
  obtain ⟨y,zeroV,nonZeroU⟩:=separate_functionals remove u v hu hv x₀ y₀ independent
  intro x z
  let a:=u x/u y
  have cut:a*u y=u x:=Field.div_mul_cancel nonZeroU
  have kill:u (remove x a y)=0:=by rw [hu,cut];grind
  have one:=null_joint_row abs2 norm_zero definite G diag u psd cs domu _ kill z
  have two:=null_joint_row abs2 norm_zero definite G diag v psd cs domv _ zeroV z
  rw [linear,two] at one
  grind

end LQG.Phenomenology.TRJointEffectSupport
#print axioms LQG.Phenomenology.TRJointEffectSupport.separate_functionals
#print axioms LQG.Phenomenology.TRJointEffectSupport.no_simultaneous_effect
