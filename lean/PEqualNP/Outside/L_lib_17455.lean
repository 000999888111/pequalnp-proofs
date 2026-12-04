import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17455_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,3),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,7),(3,4),(3,6),(5,6),(5,7),(6,7)]; let x : List Int := [3,-3,0,-3,0,3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (189 : Int) ∧ bh 4 = (918 : Int) := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_17455_aux

theorem PEqualNP.Outside.L_lib_17455 :
    let edges : List (Nat × Nat) := [(0,3),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,7),(3,4),(3,6),(5,6),(5,7),(6,7)]; let x : List Int := [3,-3,0,-3,0,3,3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-18 : Int) ∧ d - a = (189 : Int) ∧ bh 4 = (918 : Int) :=
  PEqualNP.Outside.L_lib_17455_aux.main
