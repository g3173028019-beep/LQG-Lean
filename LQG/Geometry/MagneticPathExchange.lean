import LQG.Geometry.PhysicalPauliPermutations
/-! Arbitrary spectator strings: generate each relabelling by adjacent
actual magnetic pair gates. No access to a hidden permutation oracle. -/
namespace LQG.Geometry.MagneticPathExchange
open Lean.Grind Std LQG.Geometry.PhysicalPauliPermutations
def swapAt {A:Type}:Nat→List A→List A
 | 0,x::y::s=>y::x::s
 | k+1,x::s=>x::swapAt k s
 | _,s=>s
def run {A:Type}:List Nat→List A→List A
 | [],s=>s | j::t,s=>run t (swapAt j s)
theorem swap_twice {A:Type} (j:Nat) (s:List A):swapAt j (swapAt j s)=s:=by
 induction j generalizing s with
 | zero=>cases s with
   | nil=>rfl
   | cons x t=>cases t <;> rfl
 | succ j ih=>cases s with
   | nil=>rfl
   | cons x s=>simp only [swapAt,ih]
theorem swap_len {A:Type} (j:Nat) (s:List A):(swapAt j s).length=s.length := by
 induction j generalizing s with
 | zero=>cases s with
   | nil=>rfl
   | cons x s=>cases s <;> rfl
 | succ j ih=>cases s with
   | nil=>rfl
   | cons x t=>simp [swapAt,ih]
theorem run_len {A:Type} (w:List Nat) (s:List A):(run w s).length=s.length := by
 induction w generalizing s with
 | nil=>rfl
 | cons x w ih=>simp only [run,ih,swap_len]
theorem append_run {A:Type} (w v:List Nat) (s:List A):run (w++v) s=run v (run w s) := by
 induction w generalizing s with
 | nil=>rfl
 | cons j w ih=>simp only [List.cons_append,run,ih]
theorem undo {A:Type} (w:List Nat) (s:List A):run w.reverse (run w s)=s := by
 induction w generalizing s with
 | nil=>rfl
 | cons j w ih=>simp only [List.reverse_cons,append_run,run,ih,swap_twice]
theorem map_up {A:Type} (w:List Nat) (x:A) (s:List A):
 run (w.map (fun j=>j+1)) (x::s)=x::run w s := by
 induction w generalizing s with
 | nil=>rfl
 | cons j w ih=>simp only [List.map_cons,run,swapAt,ih]

theorem reachable {A:Type} {s t:List A} (h:s.Perm t):∃w:List Nat,run w s=t := by
 induction h with
 | nil=>exact ⟨[],rfl⟩
 | cons x _ ih=>obtain ⟨w,hw⟩:=ih;exact ⟨w.map (fun j=>j+1),by rw [map_up,hw]⟩
 | swap x y t=>exact ⟨[0],rfl⟩
 | trans _ _ ih ik=>
   obtain ⟨v,hv⟩:=ih;obtain ⟨w,hw⟩:=ik;exact ⟨v++w,by rw [append_run,hv,hw]⟩

theorem at_prefix {A:Type} (p:List A) (a b:A) (t:List A):
 swapAt p.length (p++a::b::t)=p++b::a::t := by
 induction p with
 | nil=>rfl
 | cons x p ih=>simp only [List.length_cons,List.cons_append,swapAt,ih]

variable {R:Type} [CommRing R]
/-- For any spectator prefix/suffix, 4D=2 Swap−I on actual Cartesian
Pauli components (rather than defining the gate to be a swap). -/
theorem generator (i:R) (h:i*i= -1) (f:List Bool→R) (p t:List Bool) (a b:Bool):
 pair4 i (fun q=>f (p++q.1::q.2.1::t)) (a,b,false) =
 2*f (swapAt p.length (p++a::b::t))-f (p++a::b::t) := by
 rw [pair_physical i h,at_prefix];rfl
#print axioms reachable
#print axioms generator
end LQG.Geometry.MagneticPathExchange
