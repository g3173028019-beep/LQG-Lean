import LQG.Canonical.ChangingSpinNegativeCertificate
/-! The lower-semiboundedness threshold 2 is NOT the positivity
threshold. In the entire interval 2≤g≤2.03 the signed graph-changing
operator is bounded below but has a genuinely negative expectation
in the original bare sector, including beyond the critical point.
The physical positive spectral projection is consequently not an
identity here. No claim about the exact positivity threshold. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def bareBlock {J:RatLift R}(Q:Roots J):V (24+5)→R:=place 5 (test Q U 24 6)
theorem certificate_energy {J:RatLift R}(Q:Roots J)(g:R)(h:g≤J.f gRat):
    eng Q g (24+5) 0 (bareBlock Q)≤J.f ((-717:Rat)/1024):=by
  have c:=energy_cert Q D U (upper_diag Q) (fun _ _=>Rat.le_refl) table_step 24 6 (by decide)
  have co:=W_nonnegative Q 24 6 (test Q U 24 6)
  have reg:=OrderedRing.mul_le_mul_of_nonneg_right h co
  have fi:U 24 6=(-717:Rat)/1024:=by decide +kernel
  dsimp only [eng,energy,bareBlock]
  rw [place_weight,place_hop,show reached nextT 5 0=6 by decide +kernel]
  rw [fi] at c;dsimp only [eng,energy] at c;grind
theorem actual_negative {J:RatLift R}(Q:Roots J)(g:R)(h:g≤J.f gRat):
    eng Q g 29 0 (bareBlock Q)<0:=by
  have e:=certificate_energy Q g h
  have c:=J_mul_pos J (717/1024) (by decide +kernel)
  have n:=J.plus ((-717:Rat)/1024) (717/1024)
  rw [show (-717:Rat)/1024+717/1024=0 by decide +kernel,J_zero] at n;grind
theorem bounded_but_negative {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R)(lo:2≤g)(hi:g≤J.f gRat):
    boundedBelow Q g ∧ ∃n,∃f:V n→R,eng Q g n 0 f<0:=
  ⟨(below_iff Q arch g).2 lo,29,bareBlock Q,actual_negative Q g hi⟩
theorem gRat_larger_than_critical (J:RatLift R):2<J.f gRat:=by
  have l:=J_mul_pos J (3/100) (by decide +kernel)
  have q:=J.plus 1 1;have p:=J.plus 2 (3/100)
  rw [J.one,show (1:Rat)+1=2 by decide +kernel] at q
  rw [show (2:Rat)+3/100=gRat by decide +kernel] at p;grind
#print axioms certificate_energy
#print axioms bounded_but_negative
#print axioms gRat_larger_than_critical
end LQG.Canonical.RiccatiTrial
