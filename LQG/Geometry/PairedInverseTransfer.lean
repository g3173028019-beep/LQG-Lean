import LQG.Geometry.PairedGapFactors
/-! Squared entries of the inverse of the even-to-odd bidiagonal minor.
Although a long path is traversed, the envelope does not grow exponentially:
the monotone factors of the actual magnetic bond telescope in opposite
directions. These rational formulas have no untracked square root choices. -/
namespace LQG.Geometry.PairedInverseTransfer
open Lean.Grind
open LQG.Geometry.PairedGapFactors LQG.Geometry.PairedVolumeTrace
open LQG.Geometry.VolumeClassicalEnvelope (nn_sq)
open LQG.Geometry.FourFaceVolumeTrace (divide)
def index (j δ:Nat):Nat:=2*j+2*δ+1
def invSq (m p j:Nat):Nat→Rat
 | 0=>(ell m p (index j 0))⁻¹
 | δ+1=>invSq m p j δ*ell m p (index j δ+1)/ell m p (index j (δ+1))

theorem positive_phi (s:Rat) (h:1≤s):0<phi s := by
 have a:=phi_denom s h;have ss:=OrderedRing.mul_pos (show 0<s by grind) (show 0<s by grind);grind

theorem factor (m p s:Nat) (h:1≤s):
 ell m p s=phi (s:Rat)*gamma ((m:Rat)+1) ((m:Rat)+p+1) (s:Rat) := by
 cases s with
 | zero=>omega
 | succ k=>simpa only [Semiring.natCast_succ] using true_factor m p k

theorem positive_link (m p s:Nat) (h0:1≤s) (h:s≤m):0<ell m p s := by
 have le:=Rat.natCast_le_natCast.mpr h
 have lo:=Rat.natCast_le_natCast.mpr h0
 have pr:=OrderedRing.natCast_nonneg (R:=Rat) (a:=p)
 have sr:=OrderedRing.natCast_nonneg (R:=Rat) (a:=s)
 rw [factor _ _ _ h0]
 exact OrderedRing.mul_pos (positive_phi _ (by grind)) (edge_floor _ _ _ sr (by grind) (by grind)).2

theorem advance (f f₁ f₂ g₀ g₁ g₂ y z:Rat)
 (pf:0<f) (pf₁:0<f₁) (hf:f₁≤f₂) (pg₁:0<g₁) (hg:g₁≤g₀) (pg₂:0<g₂) (py:0<y)
 (start:y*f*g₀≤1) (eq:z*(f₂*g₂)=y*(f₁*g₁)):
 0<z ∧ z*f*g₂≤1 := by
 have pf₂:0<f₂:=by grind
 have denom:=OrderedRing.mul_pos pf₂ pg₂
 have num:=OrderedRing.mul_pos py (OrderedRing.mul_pos pf₁ pg₁)
 have pz:0<z:=by
  apply Classical.byContradiction;intro hn
  have nn:=OrderedRing.mul_nonneg (show 0≤ -z by grind) (show 0≤f₂*g₂ by grind);grind
 have a:=product_nn f₁ g₁ f₂ g₀ (by grind) (by grind) hf hg
 have b:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤y by grind) (show 0≤f by grind)) (show 0≤f₂*g₀-f₁*g₁ by grind)
 have c:=OrderedRing.mul_nonneg (show 0≤1-y*f*g₀ by grind) (show 0≤f₂ by grind)
 have E:=congrArg (fun t=>f*t) eq
 refine ⟨pz,?_⟩;apply Classical.byContradiction;intro no
 have p:=OrderedRing.mul_pos pf₂ (show 0<z*f*g₂-1 by grind);grind

theorem envelope (m p j δ:Nat) (hm:index j δ≤m):
 let a:Rat:=(m:Rat)+1;let b:Rat:=(m:Rat)+p+1
 0<invSq m p j δ ∧ invSq m p j δ*phi (index j 0:Rat)*gamma a b (index j δ:Rat)≤1 := by
 let a:Rat:=(m:Rat)+1;let b:Rat:=(m:Rat)+p+1
 have ab:a≤b:=by have pp:=OrderedRing.natCast_nonneg (R:=Rat) (a:=p);dsimp [a,b];grind
 have po (k:Nat):1≤(index j k:Rat):=by
   have hp:=Rat.natCast_le_natCast.mpr (show 1≤index j k by unfold index;omega)
   exact hp
 change 0<invSq m p j δ ∧ invSq m p j δ*phi (index j 0:Rat)*gamma a b (index j δ:Rat)≤1
 induction δ with
 | zero=>
   have l:=positive_link m p (index j 0) (by unfold index;omega) hm
   have I:=Field.mul_inv_cancel (show ell m p (index j 0)≠0 by grind)
   have f:=factor m p (index j 0) (by unfold index;omega)
   change ell m p (index j 0)=phi (index j 0:Rat)*gamma a b (index j 0:Rat) at f
   have n:0<(ell m p (index j 0))⁻¹:=by
    apply Classical.byContradiction;intro bad
    have q:=OrderedRing.mul_nonneg (show 0≤ell m p (index j 0) by grind) (show 0≤ -(ell m p (index j 0))⁻¹ by grind);grind
   simp only [invSq];refine ⟨n,?_⟩
   calc _ = (ell m p (index j 0))⁻¹*ell m p (index j 0) := by rw [f];grind
        _ ≤ 1 := by grind
 | succ d ih=>
   let s:=index j d;let e:=index j (d+1)
   have st:e=s+1+1:=by dsimp [e,s,index];omega
   have M:e≤m:=hm
   have old:=ih (by change s≤m;omega)
   have W:s+1≤m:=by omega
   have sz:1≤s:=by dsimp [s,index];omega
   have sl:1≤(s:Rat):=po _
   have sr:0≤(s:Rat):=by grind
   have next:(e:Rat)=(s:Rat)+1+1:=by rw [st];simp only [Semiring.natCast_succ]
   have cut:(e:Rat)<a:=by have z:=Rat.natCast_le_natCast.mpr M;dsimp [a];grind
   have factor₁:=factor m p (s+1) (by omega)
   have factor₂:=factor m p e (by omega)
   change ell m p (s+1)=phi ((s+1:Nat):Rat)*gamma a b ((s+1:Nat):Rat) at factor₁
   change ell m p e=phi (e:Rat)*gamma a b (e:Rat) at factor₂
   simp only [Semiring.natCast_succ] at factor₁
   have z:=divide (invSq m p j d*ell m p (s+1)) (ell m p e) (by have H:=positive_link m p e (by omega) M;grind)
   change ell m p e*invSq m p j (d+1)=_ at z
   rw [factor₁,factor₂] at z
   apply advance (phi (index j 0:Rat)) (phi ((s:Rat)+1)) (phi (e:Rat)) (gamma a b (s:Rat))
     (gamma a b ((s:Rat)+1)) (gamma a b (e:Rat)) (invSq m p j d) (invSq m p j (d+1))
   · exact positive_phi _ (po _)
   · apply positive_phi;grind
   · apply phi_increasing <;> grind
   · exact (edge_floor _ _ _ (by grind) (by grind) ab).2
   · exact (gamma_decreasing _ _ _ _ sr (by grind) (by grind) ab).2
   · exact (edge_floor _ _ _ (by grind) cut ab).2
   · exact old.1
   · exact old.2
   · grind

/-- I_ij squared times the two large/small denominators is ≤4.
This separates the left index and the distance to the far endpoint. -/
theorem separated_floor (m p j d:Nat) (hm:index j d≤m):
 let a:Rat:=(m:Rat)+1;let s:Rat:=index j 0;let t:Rat:=index j d
 invSq m p j d*s^2*a^2*(a-t)^2≤4 := by
 let a:Rat:=(m:Rat)+1;let b:Rat:=(m:Rat)+p+1;let s:Rat:=index j 0;let t:Rat:=index j d
 have P:=envelope m p j d hm
 change 0<invSq m p j d ∧ invSq m p j d*phi s*gamma a b t≤1 at P
 have s1:1≤s:=Rat.natCast_le_natCast.mpr (show 1≤index j 0 by unfold index;omega)
 have t0:0≤t:=OrderedRing.natCast_nonneg (R:=Rat) (a:=index j d)
 have lt:t<a:=by have z:=Rat.natCast_le_natCast.mpr hm;dsimp [t,a];grind
 have ab:a≤b:=by have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=p);dsimp [a,b];grind
 have ψ:=phi_denom s s1;have G:=edge_floor a b t t0 lt ab
 have a0:=OrderedRing.mul_nonneg (nn_sq a) (nn_sq (a-t))
 have e:=product_nn (s^2) (a^2*(a-t)^2) (4*phi s) (gamma a b t) (nn_sq _) a0 ψ.2.2 G.1
 have H:=OrderedRing.mul_nonneg (show 0≤invSq m p j d by grind) (show 0≤4*phi s*gamma a b t-s^2*(a^2*(a-t)^2) by grind)
 change invSq m p j d*s^2*a^2*(a-t)^2≤4
 grind

#print axioms envelope
#print axioms separated_floor
end LQG.Geometry.PairedInverseTransfer
