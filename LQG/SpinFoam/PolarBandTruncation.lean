import LQG.SpinFoam.MagneticPolarLocalization
import LQG.SpinFoam.CompressedCartan

/-! A certified effective-rank approximation for fixed nonzero Lorentz
rapidity. Keep K magnetic weights at *both* poles of the minimal SU₂ block,
not K higher booster shells. The diagonal trace error is geometrically
small uniformly in n=2j and γ; the identity rapidity is explicitly excluded. -/
namespace LQG.SpinFoam.Magnetic
open Finset Matrix
noncomputable section

def middle (n K:ℕ):Finset (MagIx n):=univ.filter fun i=>K ≤ i.val ∧ K ≤ n-i.val
def tips (n K:ℕ):Finset (MagIx n):=univ.filter fun i=>i.val<K ∨ n-i.val<K

theorem tips_card (n K:ℕ):(tips n K).card  ≤  2*K:=by
  let A:Finset (MagIx n):=univ.filter fun i=>i.val<K
  let B:Finset (MagIx n):=univ.filter fun i=>n-i.val<K
  have Z:tips n K=A∪B:=by ext i;simp [A,B,tips]
  have a:A.card ≤ K:=by
    rw [←card_range K]
    apply card_le_card_of_injOn Fin.val
    · intro i hi;simpa [A] using hi
    · exact Fin.val_injective.injOn
  have b:B.card ≤ K:=by
    rw [←card_range K]
    apply card_le_card_of_injOn (fun i:MagIx n=>n-i.val)
    · intro i hi;simpa [B] using hi
    · intro i _ j _ eq;apply Fin.ext;have l:=i.isLt;have m:=j.isLt;dsimp at eq;omega
  rw [Z];have h:=card_union_le A B;omega

theorem finite_geotail {α:Type*}(S:Finset α)(v:α→ℕ){K:ℕ}(h:∀i∈S,K ≤ v i)
    (inj:Set.InjOn v (S:Set α)){q:ℝ}(hq:0 ≤ q)(h1:q<1):
    ∑i∈S,q^(v i+1)  ≤  q^(K+1)*(1-q)⁻¹:=by
  classical
  let f(i:α):=v i-K
  have fI:Set.InjOn f (S:Set α):=by
    intro x hx y hy e;apply inj hx hy;have X:=h x hx;have Y:=h y hy;dsimp [f] at e;omega
  have E(i:α)(hi:i∈S):q^(v i+1)=q^(K+1)*q^(f i):=by
    rw [←pow_add];congr 1;have X:=h i hi;dsimp [f];omega
  rw [sum_congr rfl E,←mul_sum,←sum_image fI]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  have H:=(summable_geometric_of_lt_one hq h1).sum_le_tsum (image f S) (fun i _=>pow_nonneg hq i)
  rwa [tsum_geometric_of_lt_one hq h1] at H

theorem magnetic_bulk_error (γ r:ℝ)(hr:0<separation r)(n K:ℕ):
    let q:ℝ:=(poleScale (separation r))⁻¹
    (∑i∈middle n K,‖boostMatrix γ r n i i‖) ≤ 2*q^(K+1)*(1-q)⁻¹:=by
  let q:ℝ:=(poleScale (separation r))⁻¹
  have B:=poleScale_gt hr
  have q0:0 ≤ q:=inv_nonneg.mpr (by linarith)
  have q1:q<1:=inv_lt_one_of_one_lt₀ B
  have forward(i:MagIx n)(h:i∈middle n K):K ≤ i.val:=((mem_filter.mp h).2).1
  have backward(i:MagIx n)(h:i∈middle n K):K ≤ n-i.val:=((mem_filter.mp h).2).2
  have I:Set.InjOn (fun i:MagIx n=>n-i.val) (middle n K:Set (MagIx n)):=by
    intro i _ j _ e;apply Fin.ext;have l:=i.isLt;have m:=j.isLt;dsimp at e;omega
  have A:=finite_geotail _ (fun i:MagIx n=>i.val) forward Fin.val_injective.injOn q0 q1
  have C:=finite_geotail _ (fun i:MagIx n=>n-i.val) backward I q0 q1
  change _  ≤  2*q^(K+1)*(1-q)⁻¹
  calc
    _  ≤  ∑i∈middle n K,(q^(i.val+1)+q^(n-i.val+1)):=by
      apply sum_le_sum;intro i _;simpa [boostMatrix,q] using transfer_polar_bound γ r (Nat.lt_succ_iff.mp i.isLt)
    _  ≤  _ :=by rw [sum_add_distrib];linarith

#print axioms tips_card
#print axioms magnetic_bulk_error
end
end LQG.SpinFoam.Magnetic
