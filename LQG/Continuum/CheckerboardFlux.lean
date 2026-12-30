import LQG.Continuum.VortexProbability
import Mathlib.Algebra.CharP.Two
/-! Finite even-sided four-torus: every closed center two-cochain, including
nonexact ones, marks an even total number of plaquettes in each fixed plane.
A checkerboard Z₂ test in a transverse direction and discrete summation by
parts give the result. This assertion is false on general odd-sided tori. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet
open LQG.Continuum.Cube

def checker {l:ℕ} (h:2∣l+1) (k:Dir) (x:Lattice l):ZMod 2:=
  ZMod.castHom h (ZMod 2) (x k)
def tick (k i:Dir):ZMod 2:=if i=k then 1 else 0
theorem checker_next {l:ℕ} (h:2∣l+1) (k i:Dir) (x:Lattice l):
    checker h k (next x i)=checker h k x+tick k i:=by
  by_cases he:i=k
  · subst i;have he:next x k k=x k+1:=by simp [next]
    simp only [checker,he,tick,map_add,map_one,ite_true]
  · simp only [checker,next_other x he,tick,if_neg he,add_zero]

theorem shift_pair {l:ℕ} (h:2∣l+1) (k i:Dir) (f:Lattice l→ZMod 2):
    ∑ x:Lattice l,checker h k x*(f (next x i)+f x)=tick k i*∑ x:Lattice l,f x:=by
  have e (x:Lattice l):checker h k (next x i)+tick k i=checker h k x:=by
    rw [checker_next,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hx:(∑ x:Lattice l, (checker h k (next x i)+tick k i)*f (next x i))=
      ∑ x:Lattice l,(checker h k x+tick k i)*f x:=
    Equiv.sum_comp (Equiv.addRight (Pi.single i 1:Lattice l)) (fun x:Lattice l=>(checker h k x+tick k i)*f x)
  simp_rw [e] at hx
  simp_rw [mul_add,Finset.sum_add_distrib,hx,add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  let A:=∑ x:Lattice l,checker h k x*f x
  let B:=tick k i*∑x:Lattice l,f x
  change A+B+A=B
  rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem transverse (i j:Dir):∃k:Dir,i≠k ∧ j≠k:=by decide +revert
theorem even_plane {l:ℕ} (h:2∣l+1) {U:Config l} (hu:U∉openSheet l) (i j:Dir):
    ∑ x:Lattice l,measured U x i j=0:=by
  obtain ⟨k,hik,hjk⟩:=transverse i j
  have hc (x:Lattice l):charge U x i j k=0:=by by_contra hn;exact hu ⟨x,i,j,k,hn⟩
  have h0:(∑ x:Lattice l,checker h k x*charge U x i j k)=0:=by simp [hc]
  have hr (x:Lattice l):charge U x i j k=
      (measured U (next x i) j k+measured U x j k)+
      (measured U (next x j) i k+measured U x i k)+
      (measured U (next x k) i j+measured U x i j):=by unfold charge;abel
  simp_rw [hr] at h0
  let f:=fun x:Lattice l=>measured U x j k
  let g:=fun x:Lattice l=>measured U x i k
  let q:=fun x:Lattice l=>measured U x i j
  have he:(∑x:Lattice l,checker h k x*((f (next x i)+f x)+(g (next x j)+g x)+(q (next x k)+q x)))=
      (∑x:Lattice l,checker h k x*(f (next x i)+f x))+
      (∑x:Lattice l,checker h k x*(g (next x j)+g x))+
      (∑x:Lattice l,checker h k x*(q (next x k)+q x)):=by
    simp [mul_add,Finset.sum_add_distrib]
  change (∑x:Lattice l,checker h k x*((f (next x i)+f x)+(g (next x j)+g x)+(q (next x k)+q x)))=0 at h0
  rw [he,shift_pair,shift_pair,shift_pair] at h0
  simpa [tick,hik,hjk,f,g,q] using h0

theorem even_negative_faces {l:ℕ} (h:2∣l+1) {U:Config l} (hu:U∉openSheet l):
    Even (∑ p:FaceIdx l,faceCount U p.1 (planes p.2).1 (planes p.2).2):=by
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  change (∑ p:FaceIdx l,measured U p.1 (planes p.2).1 (planes p.2).2)=0
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [even_plane h hu]
#print axioms shift_pair
#print axioms even_negative_faces
end LQG.Continuum.Sheet
