import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17573 :
    let edges : List (Nat × Nat) := [(0,1),(0,5),(0,8),(1,9),(2,3),(2,6),(2,9),(3,5),(4,5),(4,9),(5,6),(5,7),(5,8),(6,7),(6,9)]; let x : List Int := [0,3,2,-2,3,-2,-3,-1,2,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (0 : Int) ∧ d - a = (130 : Int) ∧ bh 4 = (805 : Int) := by
  decide +kernel
