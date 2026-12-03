import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7799

end PEqualNP.Outside.L_lib_7799

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7799 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 81).filter (fun code => (3 : Nat).testBit a.val && (5 : Nat).testBit ((code / 1) % 3) && (5 : Nat).testBit ((code / 9) % 3) && (a.val != ((code / 1) % 3)) && (!keep || (a.val != ((code / 9) % 3))) && (b.val != ((code / 3) % 3)) && (b.val != ((code / 27) % 3)) && (((code / 1) % 3) != ((code / 27) % 3)) && (((code / 3) % 3) != ((code / 9) % 3)))).length; ∀ a b : Fin 3, ways true a b = (([1, 1, 4, 9, 4, 9, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([3, 2, 6, 9, 4, 9, 0, 0, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
