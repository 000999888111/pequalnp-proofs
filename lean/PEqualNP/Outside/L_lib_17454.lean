import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17454_aux

set_option maxRecDepth 100000 in
theorem main :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(1,7),(2,4),(2,6),(3,7),(4,7),(5,6)]; let x : List Int := [-3,-1,-3,0,3,3,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (202 : Int) ∧ bh 2 = (393 : Int) := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_lib_17454_aux

theorem PEqualNP.Outside.L_lib_17454 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(1,7),(2,4),(2,6),(3,7),(4,7),(5,6)]; let x : List Int := [-3,-1,-3,0,3,3,1,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-50 : Int) ∧ d - a = (202 : Int) ∧ bh 2 = (393 : Int) :=
  PEqualNP.Outside.L_lib_17454_aux.main
