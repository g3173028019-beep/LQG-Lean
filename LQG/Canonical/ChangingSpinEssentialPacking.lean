import LQG.Canonical.ChangingSpinConeGraft
import LQG.Canonical.ChangingSpinLowBlock
namespace LQG.Canonical.EssentialPacking
open Lean.Grind Std ConeGraft WallTransfer
abbrev Wd:=ChangingSpinHistory.Word
theorem spin_label(w:Wd):WallTransfer.label 1 w=ChangingSpinHistory.twice w:=by
 induction w with
 | nil=>rfl
 | cons b w ih=>rw [WallTransfer.label,ih];exact (ShellRates.true_next w b).symm
/-- Equal-length terminal words index genuinely disjoint forward cones. -/
theorem suffix_unique(p r x y:Wd)(same:p.length=r.length)(e:x++p=y++r):p=r:=by
 induction x generalizing y with
 | nil=>cases y with
         | nil=>exact e
         | cons b y=>have t:=congrArg List.length e;simp only [List.length_append,List.length_cons,List.length_nil] at t;omega
 | cons b x ih=>cases y with
                | nil=>have t:=congrArg List.length e;simp only [List.length_append,List.length_cons,List.length_nil] at t;omega
                | cons c y=>exact ih y (List.cons.inj e).2
theorem disjoint(p r q:Wd)(same:p.length=r.length)(diff:p≠r):¬(lies p q ∧ lies r q):=by
 rintro ⟨⟨x,ex⟩,⟨y,ey⟩⟩;exact diff (suffix_unique p r x y same (ex.trans ey.symm))
variable {K:Type}[CommRing K]
theorem orthogonal_point(p r q:Wd)(same:p.length=r.length)(diff:p≠r)(f h:Wd→K):
 pad p f q*pad r h q=0:=by
 by_cases xp:lies p q
 · have xr:¬lies r q:=fun hr=>disjoint p r q same diff ⟨xp,hr⟩
   rw [outside r h q xr,Semiring.mul_zero]
 · rw [outside p f q xp,Semiring.zero_mul]
/-- Arbitrary graph packet, arbitrary real signed diagonal, all couplings;
if bare coefficient is zero, *all* residuals replicate with no boundary error. -/
theorem replicate(d:Nat→K)(a:Nat→Bool→K)(z:K)(f:Wd→K)(b:Bool)(p w:Wd)
 (low:ChangingSpinHistory.twice (b::p)=1)(zero:f []=0):
 pencil d a 1 z (pad (b::p) f) w=pad (b::p) (pencil d a 1 z f) w:=by
 by_cases h:lies (b::p) w
 · obtain ⟨u,rfl⟩:=h;rw [graft_inside,spin_label,low,inside]
 · rw [graft_outside d a 1 p w b z f h,outside (b::p) (pencil d a 1 z f) w h,zero];grind
/-- Number of eligible disjoint copies in one physical graph layer, not ray count. -/
theorem multiplicity(n:Nat):ChangingSpinHistory.countSpin (n+1) 1=ChangingSpinHistory.binom n (n/2):=ChangingSpinHistory.lowest n
#print axioms replicate
#print axioms orthogonal_point
#print axioms multiplicity
end LQG.Canonical.EssentialPacking
