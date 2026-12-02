import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7393_aux

-- Orient each edge by a sign and accumulate the signs modulo three to color the cycle.
-- Each orientation uses seven opposite pairs, so the walk closes.
-- The two masks at a vertex encode colors one and two across the 32 walks.
def masks : List (Nat × Nat) := [(0, 0), (252645135, 4042322160), (2689618080, 168101130), (327978003, 3291624132), (2350080096, 851708169), (1103366550, 2351470176), (2351470176, 840130569), (545589504, 3309306102), (1075466835, 975219720), (985989384, 2233094820), (1160421972, 817892355), (310659105, 3425907660), (2774181210, 0), (0, 4294967295)]

def color (k : Fin 32) (i : ZMod 14) : Fin 3 :=
  let v := masks.getD i.val (0, 0)
  if v.1.testBit k.val then 1 else if v.2.testBit k.val then 2 else 0

end PEqualNP.Outside.L_lib_7393_aux

open PEqualNP.Outside.L_lib_7393_aux in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7393 :
  ∃ (n : ℕ) (cs : Fin n → ZMod 14 → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod 14, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod 14,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod 14, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0) := by
  refine ⟨32, color, by decide, ?_, ?_, ?_⟩ <;> decide +kernel
