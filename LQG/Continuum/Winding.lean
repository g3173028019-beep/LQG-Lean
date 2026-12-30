import LQG.Continuum.LightlikeTwisted
import Mathlib.Tactic

/-! New use of the Lightlike twisted-face complex: a single oriented edge and one
face with boundary g^p. Its holonomy differential is a cyclic average; identify
the image exactly. No global state-sum/cohomology equivalence is assumed. -/
noncomputable section
open Lightlike.SpinFoam
open scoped BigOperators
namespace LQG.Continuum.Winding

def complex (p : ℕ) : Cell2 Unit Unit Unit where
  src := fun _ => ()
  tgt := fun _ => ()
  bdry := fun _ => List.replicate p ((),true)

theorem flat_iff {G : Type*} [Group G] (p : ℕ) (g : G) :
    Flat (complex p) (fun _ => g) ↔ g^p=1 := by
  have hw (n : ℕ) : hol (fun _ : Unit => g) (List.replicate n ((),true)) = g^n := by
    induction n with
    | zero => simp [hol]
    | succ n ih => simp [List.replicate_succ,hol,lh,ih,pow_succ']
  simp [Flat,complex,hw]

section Rep
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
def cyc (A : V →ₗ[ℝ] V) (x : V) : ℕ → V
  | 0 => 0
  | n+1 => x + A (cyc A x n)

theorem word_cyclic (ρ : Representation ℝ G V) (g : G) (p : ℕ) (Φ : Unit → V) :
    d1 ρ (complex p) (fun _ => g) Φ () = cyc (ρ g) (Φ ()) p := by
  change dword ρ (fun _ => g) Φ (List.replicate p ((),true)) = _
  induction p with
  | zero => simp [dword,cyc]
  | succ n ih => simp [List.replicate_succ,dword,lc,lh,cyc,ih]

theorem cyclic_difference (A : V →ₗ[ℝ] V) (x : V) (n : ℕ) :
    A (cyc A x n) - cyc A x n = (A^n) x - x := by
  induction n with
  | zero => simp [cyc]
  | succ n ih =>
    calc A (cyc A x (n+1)) - cyc A x (n+1) =
        (A x-x)+A (A (cyc A x n) - cyc A x n) := by simp only [cyc,map_add,map_sub]; abel
         _ = (A^(n+1)) x - x := by rw [ih,pow_succ']; simp only [map_sub,mul_apply_eq_comp]; abel

theorem cyclic_fixed (A : V →ₗ[ℝ] V) (x : V) (hx : A x=x) (p : ℕ) :
    cyc A x p = (p:ℝ) • x := by
  induction p with
  | zero => simp [cyc]
  | succ p ih => simp [cyc,ih,map_smul,hx,add_smul,add_comm]

/-- For a flat torsion holonomy the image of the face differential is exactly
Fix(ρ(g)); multiplying the cyclic average by 1/p gives its splitting. -/
theorem image_iff_fixed (ρ : Representation ℝ G V) (g : G) {p : ℕ}
    (hp : 0<p) (hg : g^p=1) (y : V) :
    (∃ Φ : Unit → V, d1 ρ (complex p) (fun _ => g) Φ () = y) ↔ ρ g y = y := by
  constructor
  · rintro ⟨Φ,h⟩
    rw [word_cyclic] at h
    have hh := cyclic_difference (ρ g) (Φ ()) p
    rw [← map_pow, hg, map_one] at hh
    apply sub_eq_zero.mp
    simpa [h] using hh
  · intro hy
    let x : V := (p:ℝ)⁻¹ • y
    have hx : ρ g x=x := by simp [x,hy]
    refine ⟨fun _ => x,?_⟩
    rw [word_cyclic,cyclic_fixed _ _ hx]
    simp [x,smul_smul,show (p:ℝ)≠0 by exact_mod_cast hp.ne']

theorem h2_trivial_iff (ρ : Representation ℝ G V) (g : G) {p : ℕ}
    (hp : 0<p) (hg : g^p=1) :
    Subsingleton (H2 ρ (complex p) (fun _ => g)) ↔ ∀ y : V, ρ g y = y := by
  rw [← d1_surjective_iff]
  constructor
  · intro hs y
    obtain ⟨Φ,h⟩ := hs (fun _ => y)
    exact (image_iff_fixed ρ g hp hg y).mp ⟨Φ,congrFun h ()⟩
  · intro hall Y
    obtain ⟨Φ,h⟩ := (image_iff_fixed ρ g hp hg (Y ())).mpr (hall _)
    exact ⟨Φ,funext (fun i => by cases i; exact h)⟩
end Rep
#print axioms image_iff_fixed
#print axioms h2_trivial_iff
end LQG.Continuum.Winding
