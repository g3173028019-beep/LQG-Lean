import LQG.Canonical.ChangingSpinBareReconstruction
/-! Recover all infinite off-real cone Green values by convergence from
one (bare) principal-cut sequence. The sequential rules below are exactly
the algebra of convergent sequences in a Hausdorff normed field plus
preservation of *uniform separation from zero*. No limiting existence
at the other spin labels is assumed. -/
namespace LQG.Canonical.InverseSweep
open Lean.Grind Std ConeHP
variable {K R:Type} [Field K] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
structure SeqRules (K R:Type)[Field K][Field R][LE R] (N:Magnitude K R) where
  tends:(Nat→K)→K→Prop
  c:∀z,tends (fun _=>z) z
  plus:∀{f g u v},tends f u→tends g v→tends (fun n=>f n+g n) (u+v)
  minus:∀{f g u v},tends f u→tends g v→tends (fun n=>f n-g n) (u-v)
  times:∀{f g u v},tends f u→tends g v→tends (fun n=>f n*g n) (u*v)
  inv:∀{f u},u≠0→tends f u→tends (fun n=>(f n)⁻¹) u⁻¹
  later:∀{f u},tends f u→tends (fun n=>f (n+1)) u
  separates:∀{f u}(L:R),tends f u→(∀n,1≤L*N.norm (f n))→u≠0
/-- A table depending on a single, stationary bare scalar. -/
def stationary (w A B:Nat→K)(m:K):Nat→K
  | 0=>0
  | 1=>m
  | 2=>m*(16+(w 2-16*w 1)*m)⁻¹
  | s+3=>(w (s+2)-(stationary w A B m (s+2))⁻¹-B (s+2)*stationary w A B m (s+1))*(A (s+2))⁻¹

theorem all_limits (N:Magnitude K R)(C:SeqRules K R N)(J:RatLift R)(L:Lift R K)
    (sh:Nat→R)(y:R)(hy:0<y)
    (co:∀p,N.norm (value L p)^2=size p)(wr:∀s b,N.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (norm1:N.norm 1=1)(m:K)
    (root:C.tends (fun n=>scalar L ShellRates.next sh (physicalRates J) y n 1) m)
    (cap:∀n,N.norm (scalar L ShellRates.next sh (physicalRates J) y n 2)≤y⁻¹)(s:Nat)(hs:0<s):
    let w:=fun j=>upper L (sh j) y;let kwt:=kw L (physicalRates J)
    let T:=stationary w (fun j=>kwt j true) (fun j=>kwt j false) m s
    C.tends (fun n=>scalar L ShellRates.next sh (physicalRates J) y n s) T ∧ T≠0:=by
  let W:=fun j=>upper L (sh j) y
  let A:=fun j=>kw L (physicalRates J) j true;let B:=fun j=>kw L (physicalRates J) j false
  let T:=stationary W A B m
  let G:=scalar L ShellRates.next sh (physicalRates J) y
  let M:=fun t=>N.norm (W t)+(physicalRates J t true+physicalRates J t false)*y⁻¹
  have bound(n j:Nat):1≤M j*N.norm (G n j):=lower_modulus J L N sh y hy co wr norm1 n j
  have positive(j:Nat):0≤M j:=by
    have hp:=N.nn (W j)
    have a:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive j true))
    have b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive j false))
    have temp:0≤physicalRates J j true+physicalRates J j false:=by dsimp only [physicalRates] at *;grind
    have e:=OrderedRing.mul_nonneg temp (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hy))
    dsimp only [M];grind
  have rep(j n:Nat)(h:0<j):G n j=replay W A B (fun k=>G k 1) j n:=
    (all_positive_spins J L sh y hy j n h).symm
  change C.tends (fun n=>G n s) (T s) ∧ T s≠0
  induction s using Nat.strongRecOn with
  | ind s ih=>
    have finish(u:K)(v:C.tends (fun n=>G n s) u):C.tends (fun n=>G n s) u ∧ u≠0:=
      ⟨v,C.separates (M s) v (fun n=>bound n s)⟩
    match s with
    | 0=>omega
    | 1=>exact finish m root
    | 2=>
      let D:=fun v:K=>16+(W 2-16*W 1)*v
      have conv:C.tends (fun n=>D (G n 1)) (D m):=C.plus (C.c 16) (C.times (C.c _) root)
      have protect(n:Nat):1≤(M 1*y⁻¹)*N.norm (D (G n 1)):=by
        have rel:D (G n 1)*G n 2=G n 1:=WallTransfer.finite_relation J L sh y hy n
        have v:=bound n 1;rw [←rel,N.product] at v
        have x:=OrderedRing.mul_le_mul_of_nonneg_left (cap n) (N.nn (D (G n 1)))
        have z:=OrderedRing.mul_le_mul_of_nonneg_left x (positive 1)
        grind
      have nz:=C.separates (M 1*y⁻¹) conv protect
      have id2(n:Nat):G n 2=G n 1*(D (G n 1))⁻¹:=rep 2 n (by decide)
      apply finish
      rw [show (fun n=>G n 2)=fun n=>G n 1*(D (G n 1))⁻¹ from funext id2]
      exact C.times root (C.inv nz conv)
    | s+3=>
      obtain ⟨prev,pnz⟩:=ih (s+2) (by omega) (by omega)
      obtain ⟨last,_⟩:=ih (s+1) (by omega) (by omega)
      have eq(n:Nat):G n (s+3)=(W (s+2)-(G (n+1) (s+2))⁻¹-B (s+2)*G n (s+1))*(A (s+2))⁻¹:=by
        rw [rep (s+3) n (by omega),replay,←rep (s+2) (n+1) (by omega),←rep (s+1) n (by omega)]
      apply finish
      rw [show (fun n=>G n (s+3))=fun n=>(W (s+2)-(G (n+1) (s+2))⁻¹-B (s+2)*G n (s+1))*(A (s+2))⁻¹ from funext eq]
      exact C.times (C.minus (C.minus (C.c _) (C.inv pnz (C.later prev))) (C.times (C.c _) last)) (C.c _)
#print axioms all_limits
end LQG.Canonical.InverseSweep
