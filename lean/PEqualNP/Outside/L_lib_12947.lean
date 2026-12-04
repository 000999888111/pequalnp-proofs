import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12947 :
    let edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,5),(4,7),(6,7)]; let x : List Int := [1,3,-2,3,3,2,-3,0]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (32 : Int) ∧ d - a = (99 : Int) ∧ bh 4 = (678 : Int) := by
  decide +kernel
