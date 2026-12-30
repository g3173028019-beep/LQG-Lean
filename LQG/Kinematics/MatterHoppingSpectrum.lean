import LQG.Kinematics.MatterOpenFermionHopping
import LQG.Kinematics.MatterTreeOpenSector
/-! Entire fixed-number two-site gauge-reduced spectrum for the derived
one-link fermion transport, with optional scalar site-pair energy u and
separated-pair energy v. Ordinary kinetic prefactor t is unrestricted;
only the spectral split assumes t≠0. This is a finite selected
gauge-covariant building block, not the LQG Hamiltonian constraint. -/
namespace LQG.Kinematics.Matter.Fock
open TwoPetal GraphReduction
universe u
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K)
def pairInner (c d:Coeff K):K:=s.bar c.left*d.left+2*s.bar c.separated*d.separated+s.bar c.right*d.right
def ham (t u v:K) (c:Coeff K):Coeff K:=
  let h:=effective c
  ⟨u*c.left+t*h.left,v*c.separated+t*h.separated,u*c.right+t*h.right⟩
theorem hermitian (t u v:K) (real:s.bar t=t ∧ s.bar u=u ∧ s.bar v=v) (c d:Coeff K):
    pairInner s (ham t u v c) d=pairInner s c (ham t u v d):=by
  have two:s.bar (2:K)=2:=by rw [show (2:K)=1+1 from by grind,s.add,s.one]
  dsimp [pairInner,ham,effective];simp only [s.add,s.mul,two,real.1,real.2.1,real.2.2];grind
def scale (a:K) (c:Coeff K):Coeff K:=⟨a*c.left,a*c.separated,a*c.right⟩
def nonzero (c:Coeff K):Prop:=¬(c.left=0 ∧ c.separated=0 ∧ c.right=0)
def Eigen (t u v E:K):Prop:=∃c:Coeff K,nonzero c ∧ ham t u v c=scale E c
def dark:Coeff K:=⟨1,0,-1⟩
def bright (E u t:K):Coeff K:=⟨2*t,E-u,2*t⟩
include s in
theorem spectrum (t u v E:K) (nt:t≠0):
    Eigen t u v E ↔ E=u ∨ (E-u)*(E-v)=4*t*t:=by
  constructor
  · rintro ⟨c,nz,eq⟩
    have a:=congrArg Coeff.left eq;have b:=congrArg Coeff.separated eq;have d:=congrArg Coeff.right eq
    dsimp [ham,effective,scale] at a b d
    by_cases e:E=u
    · exact Or.inl e
    · apply Or.inr
      have diff:E-u≠0:=by grind
      have inv:=Lean.Grind.Field.mul_inv_cancel diff
      have c0:c.separated≠0:=by intro z;apply nz;exact ⟨by grind,z,by grind⟩
      have j:=Lean.Grind.Field.mul_inv_cancel c0
      have same:c.left=c.right:=by grind
      have r:(E-u)*(E-v)*c.separated=4*t*t*c.separated:=by grind
      grind
  · rintro (rfl|eq)
    · refine ⟨dark,?_,?_⟩
      · intro z;have h:(1:K)=0:=z.1;apply nt;calc t=t*1:=by grind
                                                   _=0:=by rw [h];grind
      · apply Coeff.ext <;> dsimp [ham,effective,dark,scale] <;> grind
    · refine ⟨bright E u t,?_,?_⟩
      · intro z;have h:2*t=0:=z.1;exact nt (s.twice _ (by grind))
      · apply Coeff.ext <;> dsimp [ham,effective,bright,scale] <;> grind
include s in
theorem exchange_selection (t u v E:K) (nt:t≠0) (c:Coeff K) (nz:nonzero c) (eq:ham t u v c=scale E c):
    (E=u ∧ c.separated=0 ∧ c.right= -c.left ∧ swapCoeff c=scale (-1) c) ∨
    (E≠u ∧ c.left=c.right ∧ swapCoeff c=c):=by
  have a:=congrArg Coeff.left eq;have b:=congrArg Coeff.separated eq;have d:=congrArg Coeff.right eq
  dsimp [ham,effective,scale] at a b d
  by_cases e:E=u
  · have inv:=Lean.Grind.Field.mul_inv_cancel nt
    have z:c.separated=0:=s.twice _ (by grind)
    have lr:c.right= -c.left:=by grind
    refine Or.inl ⟨e,z,lr,?_⟩;apply Coeff.ext <;> dsimp [swapCoeff,scale] <;> grind
  · have diff:E-u≠0:=by grind
    have inv:=Lean.Grind.Field.mul_inv_cancel diff;have lr:c.left=c.right:=by grind
    refine Or.inr ⟨e,lr,?_⟩;apply Coeff.ext <;> dsimp [swapCoeff] <;> grind
def pulse (c:Coeff K):Coeff K:=⟨c.left,-c.separated,c.right⟩
theorem actual_pulse (a:U s) (c:Coeff K):field s c (negative s*a)=field s (pulse c) a:=by
  apply Sector.ext
  · rfl
  · change M.scale _ (line s (negative s*a))=M.scale _ (line s a);rw [negative_left]
    apply M.ext <;> dsimp [pulse,M.scale] <;> grind
  · rfl
theorem flips_hopping (c:Coeff K):pulse (effective c)=scale (-1) (effective (pulse c)):=by
  apply Coeff.ext <;> dsimp [pulse,effective,scale] <;> grind
#print axioms hermitian
#print axioms spectrum
#print axioms exchange_selection
#print axioms actual_pulse
#print axioms flips_hopping
end LQG.Kinematics.Matter.Fock
