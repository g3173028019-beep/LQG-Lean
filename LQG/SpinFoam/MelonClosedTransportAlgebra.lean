import Lean

/-! Field-generic checked algebraic backbone of the physical two-vertex
face transport. It applies to the four entries of the actual relative
SL₂ transport over ℂ when Mathlib is restored, rather than a finite
label surrogate. Separate the split distinct-root case from the
noncentral repeated-root Jordan case, with explicit bases in both.
All proofs use stock Lean's commutative ring/field solver. -/
namespace LQG.SpinFoam.ClosedTransport

open Lean.Grind

abbrev Vec (K : Type) := K×K
structure Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} [CommRing K]

def det (M : Mat K) : K := M.a*M.d-M.b*M.c
def tr (M : Mat K) : K := M.a+M.d
def applyMat (M : Mat K) (z : Vec K) : Vec K :=
  (M.a*z.1+M.b*z.2,M.c*z.1+M.d*z.2)
def wedge (z w : Vec K) : K := z.1*w.2-z.2*w.1
def smul (c : K) (z : Vec K) : Vec K := (c*z.1,c*z.2)
def vadd (z w : Vec K) : Vec K := (z.1+w.1,z.2+w.2)
def vsub (z w : Vec K) : Vec K := (z.1-w.1,z.2-w.2)
def shifted (M : Mat K) (r : K) : Mat K := ⟨M.a-r,M.b,M.c,M.d-r⟩
def scalarMat (r : K) : Mat K := ⟨r,0,0,r⟩

theorem determinant_transport (M : Mat K) (z w : Vec K) :
    wedge (applyMat M z) (applyMat M w)=det M*wedge z w := by
  simp only [wedge,applyMat,det]
  grind

theorem shifted_det (M : Mat K) (r : K) :
    det (shifted M r)=r^2-tr M*r+det M := by
  simp only [det,shifted,tr]
  grind

theorem transport_linear_scale (M : Mat K) (z : Vec K) (r : K) :
    applyMat M (smul r z)=smul r (applyMat M z) := by
  apply Prod.ext <;> simp only [smul,applyMat] <;> grind

theorem shifted_transport (M : Mat K) (r : K) (z : Vec K) :
    applyMat (shifted M r) z=vsub (applyMat M z) (smul r z) := by
  apply Prod.ext <;> simp only [shifted,applyMat,vsub,smul] <;> grind

theorem cayley_hamilton (M : Mat K) (z : Vec K) :
    applyMat M (applyMat M z)=
      vsub (smul (tr M) (applyMat M z)) (smul (det M) z) := by
  apply Prod.ext <;> simp only [applyMat,vsub,smul,tr,det] <;> grind

theorem shifted_nilpotent_of_repeated (M : Mat K) (r : K)
    (ht : tr M=r+r) (hd : det M=r*r) (z : Vec K) :
    applyMat (shifted M r) (applyMat (shifted M r) z)=(0,0) := by
  apply Prod.ext <;> simp only [shifted,applyMat] <;>
    simp only [tr] at ht <;> simp only [det] at hd <;> grind

end LQG.SpinFoam.ClosedTransport

namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem wedge_dep (z w : Vec K) (hz : z≠(0,0)) :
    wedge z w=0 ↔ ∃c:K,w=smul c z := by
  constructor
  · intro H
    by_cases hz0 : z.1=0
    · have hz1 : z.2≠0 := fun h=>hz (Prod.ext hz0 h)
      refine ⟨w.2/z.2,Prod.ext ?_ ?_⟩
      · simp only [smul,hz0]
        simp only [wedge,hz0] at H
        grind
      · simp only [smul]
        grind
    · refine ⟨w.1/z.1,Prod.ext ?_ ?_⟩
      · simp only [smul]
        grind
      · simp only [smul]
        simp only [wedge] at H
        grind
  · rintro ⟨c,rfl⟩
    simp only [wedge,smul]
    grind

theorem nonzero_kernel_of_singular (M : Mat K) (hM : det M=0) :
    ∃z:Vec K,z≠(0,0) ∧ applyMat M z=(0,0) := by
  by_cases ha : M.a=0
  · by_cases hb : M.b=0
    · by_cases hc : M.c=0
      · refine ⟨(1,0),?_,Prod.ext ?_ ?_⟩
        · intro E;exact Field.zero_ne_one (congrArg Prod.fst E).symm
        · simp only [applyMat,ha,hb];grind
        · simp only [applyMat,hc];grind
      · refine ⟨(-M.d,M.c),?_,Prod.ext ?_ ?_⟩
        · intro E;exact hc (congrArg Prod.snd E)
        · simp only [applyMat,ha,hb];grind
        · simp only [applyMat];grind
    · refine ⟨(-M.b,M.a),?_,Prod.ext ?_ ?_⟩
      · intro E;have H:=congrArg Prod.fst E;dsimp only at H;grind
      · simp only [applyMat];grind
      · simp only [applyMat,det] at hM ⊢;grind
  · refine ⟨(-M.b,M.a),?_,Prod.ext ?_ ?_⟩
    · intro E;exact ha (congrArg Prod.snd E)
    · simp only [applyMat];grind
    · simp only [applyMat,det] at hM ⊢;grind

theorem eigenvector_of_root (M : Mat K) (r : K)
    (hr : r^2-tr M*r+det M=0) :
    ∃z:Vec K,z≠(0,0) ∧ applyMat M z=smul r z := by
  obtain ⟨z,hz,H⟩ := nonzero_kernel_of_singular (shifted M r) ((shifted_det M r).trans hr)
  refine ⟨z,hz,Prod.ext ?_ ?_⟩
  · have E:=congrArg Prod.fst H
    simp only [applyMat,shifted] at E
    simp only [applyMat,smul]
    grind
  · have E:=congrArg Prod.snd H
    simp only [applyMat,shifted] at E
    simp only [applyMat,smul]
    grind

theorem independent_distinct_eigenvectors (M : Mat K) (r s : K) (z w : Vec K)
    (hz : z≠(0,0)) (hw : w≠(0,0)) (hrs : r≠s)
    (h : applyMat M z=smul r z) (H : applyMat M w=smul s w) :
    wedge z w≠0 := by
  intro E
  obtain ⟨c,W⟩ := (wedge_dep z w hz).mp E
  have hc : c≠0 := by
    intro hc
    apply hw
    rw [W,hc]
    apply Prod.ext <;> simp only [smul] <;> grind
  rw [W,transport_linear_scale,h] at H
  have H0:=congrArg Prod.fst H
  have H1:=congrArg Prod.snd H
  simp only [smul] at H0 H1
  have p : c*(r-s)≠0 := by
    intro e
    rcases Field.of_mul_eq_zero e with e|e
    · exact hc e
    · apply hrs;grind
  apply hz
  apply Prod.ext
  · have Z : (c*(r-s))*z.1=0 := by grind
    exact (Field.of_mul_eq_zero Z).resolve_left p
  · have Z : (c*(r-s))*z.2=0 := by grind
    exact (Field.of_mul_eq_zero Z).resolve_left p

theorem split_regular_basis (M : Mat K) (r s : K) (hrs : r≠s)
    (hr : r^2-tr M*r+det M=0) (hs : s^2-tr M*s+det M=0) :
    ∃z w:Vec K,wedge z w≠0 ∧ applyMat M z=smul r z ∧ applyMat M w=smul s w := by
  obtain ⟨z,hz,h⟩:=eigenvector_of_root M r hr
  obtain ⟨w,hw,H⟩:=eigenvector_of_root M s hs
  exact ⟨z,w,independent_distinct_eigenvectors M r s z w hz hw hrs h H,h,H⟩

theorem nonzero_image_of_nonzero_matrix (N : Mat K) (h : N≠⟨0,0,0,0⟩) :
    ∃w:Vec K,applyMat N w≠(0,0) := by
  by_cases H : applyMat N (1,0)≠(0,0)
  · exact ⟨(1,0),H⟩
  · by_cases J : applyMat N (0,1)≠(0,0)
    · exact ⟨(0,1),J⟩
    · have H0 : applyMat N (1,0)=(0,0) := by grind
      have H1 : applyMat N (0,1)=(0,0) := by grind
      have a:=congrArg Prod.fst H0
      have c:=congrArg Prod.snd H0
      have b:=congrArg Prod.fst H1
      have d:=congrArg Prod.snd H1
      simp only [applyMat] at a b c d
      exfalso
      apply h
      cases N with
      | mk aa bb cc dd =>
        have A : aa=0 := by grind
        have B : bb=0 := by grind
        have C : cc=0 := by grind
        have D : dd=0 := by grind
        simp only [A,B,C,D]

theorem shifted_nonzero_of_noncentral (M : Mat K) (r : K) (h : M≠scalarMat r) :
    shifted M r≠⟨0,0,0,0⟩ := by
  intro H
  apply h
  have a:=congrArg Mat.a H
  have b:=congrArg Mat.b H
  have c:=congrArg Mat.c H
  have d:=congrArg Mat.d H
  simp only [shifted] at a b c d
  cases M with
  | mk aa bb cc dd =>
    have A : aa=r := by grind
    have D : dd=r := by grind
    have B : bb=0 := b
    have C : cc=0 := c
    simp only [scalarMat,A,D,B,C]

/-- Noncentral repeated-root SL₂ transformation has a genuine
Jordan basis with unit superdiagonal, not an arbitrary independently
tunable nilpotent leg. -/
theorem parabolic_basis (M : Mat K) (r : K)
    (ht : tr M=r+r) (hd : det M=r*r) (hn : M≠scalarMat r) :
    ∃z w:Vec K,wedge z w≠0 ∧ applyMat M z=smul r z ∧
      applyMat M w=vadd z (smul r w) := by
  let N:=shifted M r
  obtain ⟨w,hw⟩ := nonzero_image_of_nonzero_matrix N (shifted_nonzero_of_noncentral M r hn)
  let z:=applyMat N w
  have hz:z≠(0,0) := hw
  have J : applyMat N z=(0,0) := shifted_nilpotent_of_repeated M r ht hd w
  refine ⟨z,w,?_,?_,?_⟩
  · intro E
    obtain ⟨p,P⟩ := (wedge_dep z w hz).mp E
    have A:=congrArg (applyMat N) P
    rw [transport_linear_scale,J] at A
    apply hz
    change z=smul p (0,0) at A
    rw [A]
    apply Prod.ext <;> simp only [smul] <;> grind
  · have E:=shifted_transport M r z
    change applyMat N z=_ at E
    rw [J] at E
    have A:=congrArg Prod.fst E
    have B:=congrArg Prod.snd E
    apply Prod.ext <;> simp only [vsub,smul] at A B ⊢ <;> grind
  · have E:=shifted_transport M r w
    change z=_ at E
    have A:=congrArg Prod.fst E
    have B:=congrArg Prod.snd E
    apply Prod.ext <;> simp only [vsub,vadd,smul] at A B ⊢ <;> grind

theorem repeated_SL2_root_sign (M : Mat K) (r : K) (h : det M=1)
    (hd : det M=r*r) :
    r=1 ∨ r= -1 := by
  have E : (r-1)*(r+1)=0 := by grind
  rcases Field.of_mul_eq_zero E with H|H
  · exact Or.inl (by grind)
  · exact Or.inr (by grind)

#print axioms determinant_transport
#print axioms shifted_nilpotent_of_repeated
#print axioms split_regular_basis
#print axioms parabolic_basis
#print axioms repeated_SL2_root_sign
end LQG.SpinFoam.ClosedTransport
