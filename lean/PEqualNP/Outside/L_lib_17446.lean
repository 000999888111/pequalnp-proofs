import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17446 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,6),(2,3),(2,7),(2,9),(3,6),(3,9),(4,5),(4,6),(4,9),(5,9),(6,7),(6,8)]; let x : List Int := [-2,1,-2,1,-3,0,1,3,2,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (14 : Int) ∧ d - a = (105 : Int) ∧ bh 4 = (618 : Int) := by
  decide +kernel
