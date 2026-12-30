namespace LQG.Geometry.QSDExtendedCofactor
def cofDir (a b c d e f g h i A B C D E F G H I : Int) : Int :=
 A*(e*i-f*h)+B*(f*g-d*i)+C*(d*h-e*g)+D*(c*h-b*i)+E*(a*i-c*g)+F*(b*g-a*h)+G*(b*f-c*e)+H*(c*d-a*f)+I*(a*e-b*d)
-- M has been scaled by 4, D by 2. Therefore 2 cof(M):D = cof(4M):(2D)/16.
theorem regular_tetra :
 cofDir 0 0 0 (-1) 0 (-1) 0 (-1) (-1) 1 1 0 1 0 1 0 (-1) (-1) = -2 := by decide
theorem exact_quat_scalar (x p u v : Int) : (x*p)*u-(x*p)*v=x*p*(u-v) := by grind
#print axioms regular_tetra
end LQG.Geometry.QSDExtendedCofactor
