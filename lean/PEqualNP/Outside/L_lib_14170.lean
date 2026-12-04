import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14170 :
    let edges : List (Nat × Nat) := [(0,1),(0,2),(0,4),(0,5),(0,7),(1,3),(1,8),(1,9),(2,5),(2,6),(2,9),(3,6),(3,8),(3,9),(4,6),(4,8),(5,6),(6,7),(6,8),(6,9),(7,8),(8,9)]; let x : List Int := [2,-2,2,-2,3,0,-3,3,0,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-14 : Int) ∧ d - a = (204 : Int) ∧ bh 3 = (584 : Int) := by
  decide +kernel
