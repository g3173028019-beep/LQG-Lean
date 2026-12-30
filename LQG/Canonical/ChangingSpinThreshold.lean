import LQG.Canonical.ChangingSpinTrialEmbed
/-! Sharp semiboundedness threshold of the real quadratic form on the
original finite-support changing-spin core, in normalization κ₁=2.
Lower-semibounded iff g≥2, upper-semibounded iff g≤−2. The endpoints
are included by a bound uniform over all balls; no spectral location
of the ground state at the threshold is claimed. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP ConePencil
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
abbrev archimedean(R:Type)[Field R][LT R]:Prop:=∀x:R,∃n:Nat,x<(n:R)

theorem choose_scales (arch:archimedean R)(g B:R)(sub:g<2):
    ∃S L:Nat,0<L ∧
    g*((L:R)+1)*((S:R)+(L:R)+2)-2*(L:R)*(S:R)< -B*((L:R)+1):=by
  let δ:=2-g
  have dp:0<δ:=by dsimp [δ];grind
  obtain ⟨k,hk⟩:=arch (g*δ⁻¹)
  let L:=k+1
  let Δ:=2*(L:R)-g*((L:R)+1)
  have d01:=Field.inv_mul_cancel (Preorder.ne_of_gt dp)
  have gain:=OrderedRing.mul_lt_mul_of_pos_right hk dp
  have oneK:=congrArg (fun t:R=>g*t) d01
  have ldef:(L:R)=(k:R)+1:=Semiring.natCast_succ k
  have big:0<Δ:=by dsimp only [Δ];rw [ldef];dsimp only [δ] at gain oneK dp;grind
  let T:=((L:R)+1)*(B+g*((L:R)+2))
  obtain ⟨S,s⟩:=arch (T*Δ⁻¹)
  have h:=OrderedRing.mul_lt_mul_of_pos_right s big
  have d02:=Field.inv_mul_cancel (Preorder.ne_of_gt big)
  have can:=congrArg (fun t:R=>T*t) d02
  have dominate:T<(S:R)*Δ:=by grind
  refine ⟨S,L,by dsimp [L];omega,?_⟩
  dsimp only [T,Δ] at dominate;grind

theorem low_packet {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g B:R)(hg:g<2):
    ∃S L:Nat,0<L ∧ eng Q g (L+(2*S+L)) 0 (implanted Q (-1) S L)<
      (-B)*mass nextT (L+(2*S+L)) 0 (implanted Q (-1) S L):=by
  classical
  let G:=if 0≤g then g else 0
  have G0:0≤G:=by dsimp [G];split <;>grind
  have gG:g≤G:=by dsimp [G];split <;>grind
  have G2:G<2:=by dsimp [G];split <;>grind
  obtain ⟨S,L,hl,gain⟩:=choose_scales arch G B G2
  refine ⟨S,L,hl,?_⟩
  rw [real_mass Q (-1) (by grind) S L hl,real_energy Q g (-1) S L hl]
  let t:=2*S+L+1;let f:=trial Q (-1) L t
  have mono:=OrderedRing.mul_le_mul_of_nonneg_right gG (W_nonnegative Q L t f)
  have lower:eng Q g L t f≤eng Q G L t f:=by dsimp only [eng,energy];grind
  exact Std.lt_of_le_of_lt (Std.le_trans lower (trial_low Q G G0 S L)) gain

theorem high_packet {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g B:R)(hg:-2<g):
    ∃S L:Nat,0<L ∧ B*mass nextT (L+(2*S+L)) 0 (implanted Q 1 S L)<
      eng Q g (L+(2*S+L)) 0 (implanted Q 1 S L):=by
  obtain ⟨S,L,hl,e⟩:=low_packet Q arch (-g) B (by grind)
  refine ⟨S,L,hl,?_⟩
  rw [real_mass Q (-1) (by grind) S L hl,real_energy Q (-g) (-1) S L hl] at e
  rw [real_mass Q 1 (by grind) S L hl,real_energy Q g 1 S L hl,signed_trial];grind

def boundedBelow {J:RatLift R}(Q:Roots J)(g:R):Prop:=
  ∃c:R,∀n (f:V n→R),c*mass nextT n 0 f≤eng Q g n 0 f
def boundedAbove {J:RatLift R}(Q:Roots J)(g:R):Prop:=
  ∃c:R,∀n (f:V n→R),eng Q g n 0 f≤c*mass nextT n 0 f

theorem below_iff {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R):
    boundedBelow Q g ↔ 2≤g:=by
  constructor
  · rintro ⟨c,h⟩;apply Classical.byContradiction;intro no
    obtain ⟨S,L,hl,e⟩:=low_packet Q arch g (-c) (by grind)
    have b:=h _ (implanted Q (-1) S L);grind
  · intro h;refine ⟨-1,?_⟩;intro n f;have t:=critical_lower Q g h n 0 f;grind

theorem above_iff {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R):
    boundedAbove Q g ↔ g≤ -2:=by
  constructor
  · rintro ⟨c,h⟩;apply Classical.byContradiction;intro no
    obtain ⟨S,L,hl,e⟩:=high_packet Q arch g c (by grind)
    have b:=h _ (implanted Q 1 S L);grind
  · intro h;refine ⟨1,?_⟩;intro n f
    have b:=coefficients Q
    have e:=form_bound nextT (onSite Q) (outgoing Q) (signed Q) b.1 b.2.1 b.2.2.1 b.2.2.2.1 n 0 f
    have neg:=OrderedRing.mul_le_mul_of_nonneg_right h (W_nonnegative Q n 0 f)
    dsimp only [eng,energy];dsimp only at e;grind

#print axioms low_packet
#print axioms high_packet
#print axioms below_iff
#print axioms above_iff
end LQG.Canonical.SpinForm
