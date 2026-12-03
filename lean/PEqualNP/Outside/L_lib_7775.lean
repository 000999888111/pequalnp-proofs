import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7775 : let ways := fun (a b : Fin 3) => ((List.range 27).filter (fun code => (5 : Nat).testBit b.val && (6 : Nat).testBit ((code / 1) % 3) && (6 : Nat).testBit ((code / 3) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (b.val != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 3) % 3)) && (((code / 1) % 3) != ((code / 9) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways a b = (([2, 0, 1, 1, 0, 1, 1, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  decide
