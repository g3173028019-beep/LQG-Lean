import LQG.Kinematics.PolymerAffinePhaseSpaceAvg
/-! Actual finite affine charge packets (not an uncountable trace-class
mixture). A positive finite momentum-space mesh of origins gives a
positive finite-rank density matrix after normalization. Its *same*
quadrature error controls any finite menu of noncommuting Weyl words. -/
namespace LQG.Kinematics.Polymer.Window.Weyl
open Lean.Grind Matter.Detours.Rig
variable {K C R:Type} [CommRing K] [CommRing C]
theorem fold_sub {T:Type} (l:List T)(f g:T→C):
 fold l (fun i=>f i-g i)=fold l f-fold l g:=by
 induction l with
 | nil=>dsimp [fold];grind
 | cons a l ih=>dsimp [fold];rw [ih];grind
variable (s:Matter.Scalars C)
def mesh (o:List K)(δ:C)(f:K→C):C:=δ*fold o f
/-- Exact difference equals the sum of the scalar quadrature errors,
one per intersecting grid site (each is a different translate). -/
theorem finite_mesh_error {d:Nat}(g:Lattice d K)(ψ v:K→C)(w:Nat)(h:List Int)(hd:h.length=d)
 (o:List K)(δ M:C):mesh o δ (sample s g ψ v w h)-val (choices w h)*M=
 fold (box w h) (fun x=>mesh o δ (fun t=>regular s ψ v (g.value h) (t+g.value x))-M):=by
 have paired (t:K):sample s g ψ v w h t=
   fold (box w h) (fun x=>regular s ψ v (g.value h) (t+g.value x)):=by
   apply congr_fold;intro x hx;dsimp [regular]
   rw [g.add x h ((same_dimension hx).trans hd) hd,show t+(g.value x+g.value h)=
     (t+g.value x)+g.value h from by grind]
 unfold mesh;rw [congr_fold o _ _ (fun a _=>paired a),exchange,←fold_mul,fold_sub,fold_const,box_count]
variable [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Size (C R:Type) [CommRing C] [CommRing R] [LE R] where
 mag:C→R
 zero:mag 0=0
 triangle:∀a b,mag (a+b)≤mag a+mag b
theorem sum_error {T:Type}(n:Size C R)(f:T→C)(l:List T)(err:R)
 (u:∀x∈l,n.mag (f x)≤err):n.mag (fold l f)≤val l.length*err:=by
 induction l with
 | nil=>dsimp [fold,val,Matter.Binary.countK];rw [n.zero];grind
 | cons x l ih=>change n.mag (f x+fold l f)≤(val l.length+1)*err
                have q:=n.triangle (f x) (fold l f);have qx:=u x (by simp)
                have r:=ih (fun y hy=>u y (by simp [hy]));grind
theorem uniform_mesh {d:Nat}(g:Lattice d K)(ψ v:K→C)(w:Nat)(h:List Int)(hd:h.length=d)
 (o:List K)(δ M:C)(n:Size C R)(ε:R)
 (local_error:∀x∈box w h,n.mag (mesh o δ (fun t=>regular s ψ v (g.value h) (t+g.value x))-M)≤ε):
 n.mag (mesh o δ (sample s g ψ v w h)-val (choices w h)*M)≤val (choices w h)*ε:=by
 rw [finite_mesh_error s g ψ v w h hd];rw [←box_count w h]
 exact sum_error n _ _ _ local_error
#print axioms finite_mesh_error
#print axioms uniform_mesh
end LQG.Kinematics.Polymer.Window.Weyl
