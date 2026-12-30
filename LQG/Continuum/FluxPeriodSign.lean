import LQG.Continuum.FluxTranslation
import LQG.Continuum.TwistRealization
/-! On an odd-sided four-torus the sign pairing with all plaquettes is
exactly the sum of the six based topological periods. Of the 36 allowed
orthogonal twists, 16 have even and 20 have odd total flux. These counts
are *not* relative ensemble masses. Even-sided tori instead pair to zero. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
theorem odd_plane {l:ℕ} (ho:Odd (l+1)) {U:Config l} (hu:U∉openSheet l) (i j:Dir):
    (∑x:Lattice l,measured U x i j)=flux (asLinks U) i j:=by
  let f:=fun x:Lattice l=>measured U x i j
  have shift (y:Lattice l):(∑x:Lattice l,f (x+y))=∑x:Lattice l,f x:=Equiv.sum_comp (Equiv.addRight y) f
  have r: (∑x:Lattice l,slice x i j f)=
      ∑y∈Finset.range (l+1),∑z∈Finset.range (l+1),∑x:Lattice l,f (x+grid l i j z y):=by
    unfold slice;rw [Finset.sum_comm];apply Finset.sum_congr rfl
    intro y _;rw [Finset.sum_comm]
  simp_rw [shift] at r
  have hs (x:Lattice l):slice x i j f=flux (asLinks U) i j:=slice_is_flux hu x i j
  simp_rw [hs] at r
  have hcard:Odd (Fintype.card (Lattice l)):=by
    simpa [Lattice,Cycle,Fintype.card_fun] using ho.pow (n:=4)
  have h1:((l+1:ℕ):F)=1:=ho.natCast_zmod_two
  have hv:((Fintype.card (Lattice l):ℕ):F)=1:=hcard.natCast_zmod_two
  simp only [Finset.sum_const,Finset.card_univ,Finset.card_range,nsmul_eq_mul,h1,hv,one_mul] at r
  exact r.symm

theorem odd_net {l:ℕ} (ho:Odd (l+1)) {U:Config l} (hu:U∉openSheet l):
    net (measured U)=∑p:Fin 6,flux (asLinks U) (planes p).1 (planes p).2:=by
  unfold net;rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _
  exact odd_plane ho hu (planes p).1 (planes p).2

theorem period_character {l:ℕ} {U:Config l} (hu:U∉openSheet l) (q:ℝ):
    sectorFactor q (measured U)=
      if Odd (l+1) ∧ (∑p:Fin 6,flux (asLinks U) (planes p).1 (planes p).2)≠0 then q else 1:=by
  rcases Nat.even_or_odd (l+1) with he|ho
  · have hnet:net (measured U)=0:=by
      unfold net;rw [Fintype.sum_prod_type,Finset.sum_comm];simp [even_plane (even_iff_two_dvd.mp he) hu]
    simp [sectorFactor,hnet,Nat.not_odd_iff_even.mpr he]
  · rw [sectorFactor,odd_net ho hu]
    by_cases hb:(∑p:Fin 6,flux (asLinks U) (planes p).1 (planes p).2)=0 <;> simp [ho,hb]

def parityCount (q:F):ℕ:=∑a:F,∑b:F,∑c:F,∑d:F,∑e:F,∑f:F,
  if pf a b c d e f=0 ∧ a+b+c+d+e+f=q then 1 else 0
theorem twisted_parities:parityCount 0=16 ∧ parityCount 1=20:=by decide
#print axioms period_character
#print axioms twisted_parities
end LQG.Continuum.Sheet.Twist
