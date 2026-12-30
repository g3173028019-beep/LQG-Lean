import Std
/-! Local-to-extensive marked plaquette packing for the true four-axis
reflection argument. Even periodic lengths NEED NOT be powers of two,
nor integer multiples of the little patch size. A patch is reflected
into an adjacent, empty half of the torus only while it fits in one
half. The copied interval is then a contiguous double-length interval.
Stopping before the period overflows still packs >1/2 of each axis.
This is deterministic geometry, not spatial independence. -/
namespace LQG.Continuum.ChessPacking
open Lean.Grind Std
/-- Number of reflected copies along one direction. -/
def stages (period width:Nat):Nat:=(period/width).log2
def copies (period width:Nat):Nat:=2^(stages period width)
theorem pack_interval (L b:Nat)(bp:0<b)(fits:b≤L):
 0<copies L b ∧ copies L b*b≤L ∧ L<(2*copies L b)*b:=by
 have n:0<L/b:=(Nat.div_pos fits bp)
 have low:=Nat.log2_self_le (Nat.ne_of_gt n)
 have high:=Nat.lt_log2_self (n:=L/b)
 have l:2^(L/b).log2*b≤L:=Nat.le_trans (Nat.mul_le_mul_right b low) (Nat.div_mul_le_self L b)
 have h:L<(2*2^(L/b).log2)*b:=by
   have P:L/b<2*2^(L/b).log2:=by simpa [Nat.pow_succ,Nat.mul_comm] using high
   have M:=Nat.mul_le_mul_right b (show L/b+1≤2*2^(L/b).log2 from P)
   have r:=Nat.mod_lt L bp;have e:=Nat.mod_add_div L b
   rw [Nat.add_mul,Nat.one_mul] at M;rw [Nat.mul_comm b (L/b)] at e
   omega
 exact ⟨Nat.two_pow_pos _,l,h⟩
/-- Every copying step has its old block within the chosen half-torus,
so OS can be applied to a genuine half-lattice observable. -/
theorem os_fit (L b j:Nat)(bp:0<b)(fits:b≤L)(steps:j<stages L b):
 2*(2^j*b)≤L:=by
 have E:2^(j+1)≤copies L b:=by apply Nat.pow_le_pow_right (by decide:0<2);omega
 have C:2^(j+1)*b≤L:=Nat.le_trans (Nat.mul_le_mul_right _ E) (pack_interval L b bp fits).2.1
 simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using C
/-- For t in the interval of the old patch, reflect it across its
last bond to a point in the new patch. These points cannot collide
with any of the old marks, and the map is injective. -/
def reflectedSite (width t:Nat):Nat:=2*width-1-t
theorem genuine_bond_image (w t:Nat)(T:t<w):
 w≤reflectedSite w t ∧ reflectedSite w t<2*w ∧
 reflectedSite w (reflectedSite w t)=t:=by unfold reflectedSite;omega
theorem distinct_coordinate (w a b:Nat)(A:a<w)(B:b<w):
 reflectedSite w a=reflectedSite w b ↔ a=b:=by unfold reflectedSite;omega
/-- Reflection of BOTH endpoints of an oriented link, not just its
center: after reversing orientation the base moves by one. -/
theorem reflected_edge (w t:Nat)(T:t+1<w):
 reflectedSite w t=reflectedSite w (t+1)+1 ∧ w≤reflectedSite w (t+1):=by unfold reflectedSite;omega
structure Box where
 x:Nat
 y:Nat
 z:Nat
 t:Nat
def vol (a:Box):Nat:=a.x*a.y*a.z*a.t
def count (a b:Box):Nat:=copies a.x b.x*copies a.y b.y*copies a.z b.z*copies a.t b.t
def depth (a b:Box):Nat:=stages a.x b.x+stages a.y b.y+stages a.z b.z+stages a.t b.t
theorem multiplicity (a b:Box):count a b=2^(depth a b):=by
 simp only [count,copies,depth,Nat.pow_add]
private theorem pack4 (a b f:Box)(l₁:f.x*b.x≤a.x)(l₂:f.y*b.y≤a.y)
 (l₃:f.z*b.z≤a.z)(l₄:f.t*b.t≤a.t)
 (u₁:a.x≤2*f.x*b.x)(u₂:a.y≤2*f.y*b.y)
 (u₃:a.z≤2*f.z*b.z)(u₄:a.t≤2*f.t*b.t):
 vol f*vol b≤vol a ∧ vol a≤16*(vol f*vol b):=by
 have L:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l₁ l₂) l₃) l₄
 have U:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u₁ u₂) u₃) u₄
 simp only [vol];grind
theorem no_dyadic_assumption (a b:Box)(p:0<b.x ∧ 0<b.y ∧ 0<b.z ∧ 0<b.t)
 (fits:b.x≤a.x ∧ b.y≤a.y ∧ b.z≤a.z ∧ b.t≤a.t):
 count a b*vol b≤vol a ∧ vol a≤16*(count a b*vol b):=by
 obtain ⟨_,L₁,U₁⟩:=pack_interval a.x b.x p.1 fits.1
 obtain ⟨_,L₂,U₂⟩:=pack_interval a.y b.y p.2.1 fits.2.1
 obtain ⟨_,L₃,U₃⟩:=pack_interval a.z b.z p.2.2.1 fits.2.2.1
 obtain ⟨_,L₄,U₄⟩:=pack_interval a.t b.t p.2.2.2 fits.2.2.2
 exact pack4 a b ⟨_,_,_,_⟩ L₁ L₂ L₃ L₄ (Nat.le_of_lt U₁) (Nat.le_of_lt U₂) (Nat.le_of_lt U₃) (Nat.le_of_lt U₄)
#print axioms pack_interval
#print axioms os_fit
#print axioms genuine_bond_image
#print axioms no_dyadic_assumption
end LQG.Continuum.ChessPacking
