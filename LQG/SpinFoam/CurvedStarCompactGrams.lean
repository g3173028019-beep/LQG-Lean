import Std
namespace LQG.SpinFoam.CurvedStarCompactGrams
private structure V where
 t : Int
 x : Int
 y : Int
 z : Int
private def p (u : Nat) : V :=
 let z := fun i : Nat => let a:=Int.ofNat (((u%15+1)/2^i)%2); if u<15 then a else -a
 let a:=z 0; ⟨9*a,32*(z 1-3*a),32*(z 2-5*a),32*(z 3-7*a)⟩
private def sub (a b : V) : V := ⟨a.t-b.t,a.x-b.x,a.y-b.y,a.z-b.z⟩
private def dot (a b : V) : Int := a.x*b.x+a.y*b.y+a.z*b.z-a.t*b.t
private def block (u v a b c d : Nat) (q B D N : Int) : Bool :=
 let ss:=fun i=>sub (p i) (p u); let r:=ss v
 let g:=fun i j=>dot r r*dot (ss i) (ss j)-dot r (ss i)*dot r (ss j)
 let h:=g b b; let k:=g d d; let aa:=g a a; let cc:=g c c
 let x:=g a b; let y:=g b c; let z:=g a d; let w:=g d c
 let ub:=aa*h-x*x; let vb:=cc*h-y*y; let ud:=aa*k-z*z; let vd:=cc*k-w*w
 let gap:=Int.ofNat (x*y*k-z*w*h).natAbs-B*k-D*h
 decide (0<h ∧ 0<k ∧ 0<ub ∧ 0<vb ∧ 0<ud ∧ 0<vd ∧ ub*vb≤B*B ∧ ud*vd≤D*D ∧ aa*cc≤N*N ∧ q*N*h*k<10000*gap)
private def result : List Bool := [
 block 9 19 1 15 7 18 231 729693299935799 236215485857793 33722944,
 block 4 24 0 16 3 22 241 238634902132185 722295254514087 32295940,
 block 9 10 1 14 7 18 196 1904650676105509 350266194919425 52507000,
 block 24 25 3 16 29 22 212 533746846992193 1249908545089623 38901416,
 block 4 12 0 14 3 16 30 5488853939493 4267365310644 6107080,
 block 19 27 1 15 29 18 53 2177171411989 10758429385763 4680092,
 block 23 27 1 15 29 22 33 2177171411989 30609008284951 6625217,
 block 8 12 0 14 7 16 13 7690366521815 8665524276156 7980270,
 block 23 25 3 15 29 22 17 4387161404890 15073504612734 7555636,
 block 8 10 0 14 7 18 12 7690366521815 8599056688109 9015370]
theorem tenPhysicalIntervals : result.all id=true := by decide +kernel
#print axioms tenPhysicalIntervals
end LQG.SpinFoam.CurvedStarCompactGrams
