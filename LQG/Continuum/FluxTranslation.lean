import LQG.Continuum.PeriodicTwist
import LQG.Continuum.TopologicalSign
/-! A closed measured center flux is independent of the transverse
position of its two-dimensional periodic slice. This associates each
lattice center sheet with six genuine periods, not only one total bit. -/
noncomputable section
open Set
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
def slice {l:ℕ} (x:Lattice l) (i j:Dir) (f:Lattice l→F):F:=
  ∑ y∈Finset.range (l+1),∑ z∈Finset.range (l+1),f (x+grid l i j z y)
private theorem sum_period (s:ℕ) (f:ℕ→F) (h:f s=f 0):
    (∑n∈Finset.range s,f (n+1))=∑n∈Finset.range s,f n:=by
  have h':=(Finset.sum_range_succ' f s).symm.trans (Finset.sum_range_succ f s)
  rw [h] at h';exact add_right_cancel h'
private theorem xyshift {l:ℕ} (x:Lattice l) (i j:Dir) (z y:ℕ):
    next x i+grid l i j z y=x+grid l i j (z+1) y:=by rw [grid_x];unfold next;abel
private theorem yxshift {l:ℕ} (x:Lattice l) (i j:Dir) (z y:ℕ):
    next x j+grid l i j z y=x+grid l i j z (y+1):=by rw [grid_y];unfold next;abel
theorem slice_x {l:ℕ} (x:Lattice l) (i j:Dir) (f:Lattice l→F):
    slice (next x i) i j f=slice x i j f:=by
  unfold slice;simp_rw [xyshift]
  apply Finset.sum_congr rfl;intro y _
  exact sum_period _ (fun z=>f (x+grid l i j z y)) (by simp [grid])
theorem slice_y {l:ℕ} (x:Lattice l) (i j:Dir) (f:Lattice l→F):
    slice (next x j) i j f=slice x i j f:=by
  unfold slice;simp_rw [yxshift]
  exact sum_period _ (fun y=>∑z∈Finset.range (l+1),f (x+grid l i j z y)) (by simp [grid])
theorem slice_add {l:ℕ} (x:Lattice l) (i j:Dir) (f g:Lattice l→F):
    slice x i j (fun z=>f z+g z)=slice x i j f+slice x i j g:=by simp [slice,Finset.sum_add_distrib]
theorem slice_next {l:ℕ} (x:Lattice l) (i j k:Dir) (f:Lattice l→F):
    slice x i j (fun z=>f (next z k))=slice (next x k) i j f:=by
  have he (y:Lattice l):next (x+y) k=next x k+y:=by unfold next;abel
  simp [slice,he]
theorem local_period {l:ℕ} {U:Config l} (hu:U∉openSheet l) (x:Lattice l) (i j k:Dir):
    slice (next x k) i j (fun z=>measured U z i j)=slice x i j (fun z=>measured U z i j):=by
  let f:=fun z=>measured U z j k
  let g:=fun z=>measured U z i k
  let q:=fun z=>measured U z i j
  have he (z:Lattice l):(f (next z i)+f z)+(g (next z j)+g z)+(q (next z k)+q z)=0:=by
    have hh:charge U z i j k=0:=by by_contra h;exact hu ⟨z,i,j,k,h⟩
    dsimp [f,g,q];unfold charge at hh;linear_combination hh
  have ha:slice x i j (fun z=>(f (next z i)+f z)+(g (next z j)+g z)+(q (next z k)+q z))=0:=by
    simp [he,slice]
  simp only [slice_add,slice_next,slice_x,slice_y,CharTwo.add_self_eq_zero,zero_add] at ha
  change slice (next x k) i j q=slice x i j q
  calc _=slice (next x k) i j q+(slice x i j q+slice x i j q):=by rw [CharTwo.add_self_eq_zero,add_zero]
       _=_:=by rw [←add_assoc,ha,zero_add]

theorem steps_generate {l:ℕ} (f:Lattice l→F) (h:∀x k,f (next x k)=f x) (x y:Lattice l):f (x+y)=f x:=by
  have hnat (x:Lattice l) (k:Dir) (n:ℕ):f (x+ray l k n)=f x:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [ray_succ,←add_assoc];exact (h (x+ray l k n) k).trans ih
  have hstep (x:Lattice l) (k:Dir):f (x+Pi.single k (y k))=f x:=by
    simpa [ray] using hnat x k (y k).val
  have he (s:Finset Dir):f (x+∑k∈s,Pi.single k (y k))=f x:=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert k s hk ih=>rw [Finset.sum_insert hk,add_comm (Pi.single k (y k):Lattice l) _,←add_assoc,hstep];exact ih
  have ht:(∑k:Dir,Pi.single k (y k):Lattice l)=y:=by
    ext i;rw [Finset.sum_apply,Finset.sum_eq_single i];simp
    · intro j _ hji;simp [Pi.single_eq_of_ne hji.symm]
    · simp
  simpa [ht] using he Finset.univ

theorem slice_is_flux {l:ℕ} {U:Config l} (hu:U∉openSheet l) (x:Lattice l) (i j:Dir):
    slice x i j (fun z=>measured U z i j)=flux (asLinks U) i j:=by
  have h:=steps_generate (fun z=>slice z i j (fun w=>measured U w i j)) (fun z k=>local_period hu z i j k) 0 x
  simpa [slice,flux,rectangleFlux,rowFlux,measured,bitFace] using h
#print axioms slice_is_flux
end LQG.Continuum.Sheet.Twist
