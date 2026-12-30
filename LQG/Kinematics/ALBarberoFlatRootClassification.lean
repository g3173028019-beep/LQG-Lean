import Std.Tactic

/-! Root classification of the true magnetic curvature polynomial of
the real spatial Barbero connection. This is not a claim that two
different Immirzi values are simultaneously measured in one quantum
theory. Tensor rows assemble the ordinary ADM vacuum Weyl readout. -/
namespace LQG.Kinematics.BarberoFlatRootClassification
open Lean.Grind
variable {R : Type} [CommRing R]

/-- p=3D Einstein, b=Curl K, c=cofactor K for each magnetic row. -/
def magnetic (g p b c : R) := p+g*b+g^2*c

theorem two_distinct_roots (g h p b c inv : R)
    (sep:(g-h)*inv=1) (fg:magnetic g p b c=0) (fh:magnetic h p b c=0) :
    b= -(g+h)*c ∧ p=g*h*c := by
  unfold magnetic at *
  have d:(g-h)*(b+(g+h)*c)=0 := by grind
  have bc:b+(g+h)*c=0 := by grind
  constructor <;> grind

/-- True vacuum E = 3D Einstein−cofactor(K); the magnetic Weyl row
is Curl(K), in the orientation convention of this project. -/
theorem weyl_from_intrinsic (g h p b c inv : R)
    (sep:(g-h)*inv=1) (fg:magnetic g p b c=0) (fh:magnetic h p b c=0) :
    (g*h)*(p-c)=(g*h-1)*p ∧ (g*h)*b= -(g+h)*p := by
  obtain ⟨bc,pc⟩:=two_distinct_roots g h p b c inv sep fg fh
  constructor <;> grind

theorem opposite_roots (g p b c inv : R) (sep:(2*g)*inv=1)
    (pos:magnetic g p b c=0) (neg:magnetic (-g) p b c=0) :
    b=0 ∧ p= -g^2*c := by
  have d:(g-(-g))*inv=1 := by grind
  obtain ⟨bc,pc⟩:=two_distinct_roots g (-g) p b c inv d pos neg
  constructor <;> grind

/-- A third distinct root forces the full coefficient triple to zero,
not just coincident Wilson traces at a finite list of loop widths. -/
theorem three_distinct_roots (g h t p b c i j k : R)
    (gh:(g-h)*i=1) (tg:(t-g)*j=1) (thh:(t-h)*k=1)
    (fg:magnetic g p b c=0) (fh:magnetic h p b c=0) (ft:magnetic t p b c=0) :
    p=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨bc,pc⟩:=two_distinct_roots _ _ _ _ _ _ gh fg fh
  unfold magnetic at ft
  have d:(t-g)*(t-h)*c=0 := by grind
  have z:c=0 := by grind
  refine ⟨?_,?_,z⟩ <;> grind

/-- The scalar ADM constraint combined with F(g)=0 gives
(1+g²)sc(K)=0, not a dynamical restriction imposed separately. -/
theorem scalar_flat (g sig eintr inv : R) (ein:eintr=sig)
    (ft:eintr+g^2*sig=0) (hinv:(1+g^2)*inv=1) :
    sig=0 ∧ eintr=0 := by
  have d:(1+g^2)*sig=0 := by grind
  constructor <;> grind

#print axioms two_distinct_roots
#print axioms opposite_roots
#print axioms three_distinct_roots
end LQG.Kinematics.BarberoFlatRootClassification
