import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_14084_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,7),(1,4),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,7),(4,6),(4,8),(5,6),(5,8),(6,8)]; let x : List Int := [-2,2,1,3,-2,2,-2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (188 : Int) ∧ bh 3 = (596 : Int) := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_14084_aux

theorem PEqualNP.Outside.L_lib_14084 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,7),(1,4),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,7),(4,6),(4,8),(5,6),(5,8),(6,8)]; let x : List Int := [-2,2,1,3,-2,2,-2,-2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-32 : Int) ∧ d - a = (188 : Int) ∧ bh 3 = (596 : Int) :=
  PEqualNP.Outside.L_lib_14084_aux.main
