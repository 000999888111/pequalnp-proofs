import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_77451_aux

def cover77451 : List (Finset (Fin 21) × Finset (Fin 21)) := [
  ({0, 1, 7, 12, 15, 19}, {2, 4, 9, 10, 13, 16}),
  ({0, 2, 3, 9, 14, 17}, {4, 6, 11, 12, 15, 18}),
  ({0, 2, 13, 16, 17, 19}, {4, 6, 8, 10, 11, 14}),
  ({0, 3, 4, 9, 11, 18}, {1, 6, 12, 13, 15, 19}),
  ({0, 4, 5, 7, 10, 15}, {2, 8, 13, 16, 18, 19}),
  ({0, 6, 8, 12, 16, 20}, {1, 3, 9, 10, 14, 18}),
  ({0, 7, 10, 13, 14, 19}, {1, 2, 4, 8, 11, 16}),
  ({1, 2, 3, 4, 11, 20}, {5, 12, 13, 14, 15, 17}),
  ({1, 2, 8, 10, 14, 18}, {3, 5, 11, 12, 16, 20}),
  ({1, 3, 6, 14, 15, 19}, {4, 7, 9, 12, 16, 17}),
  ({1, 3, 7, 11, 15, 16}, {4, 5, 9, 13, 17, 19}),
  ({2, 3, 11, 12, 13, 17}, {0, 4, 5, 6, 14, 15}),
  ({4, 9, 12, 16, 18, 19}, {1, 6, 7, 10, 13, 20}),
  ({5, 6, 7, 11, 17, 18}, {0, 8, 9, 15, 19, 20}),
  ({5, 8, 9, 11, 13, 15}, {0, 2, 3, 6, 17, 19}),
  ({5, 10, 13, 17, 19, 20}, {0, 2, 7, 8, 11, 14})
]

def zeros77451 (i j : Fin 21) : Prop :=
  (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false

lemma sizes77451 : ∀ k : Fin cover77451.length,
    (cover77451.get k).1.card = 6 ∧ (cover77451.get k).2.card = 6 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma pure77451 : ∀ k : Fin cover77451.length, ∀ i j : Fin 21,
    i ∈ (cover77451.get k).1 → j ∈ (cover77451.get k).2 → zeros77451 i j := by
  unfold zeros77451
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma hits77451 : ∀ i j : Fin 21, zeros77451 i j →
    ∃ k : Fin cover77451.length, i ∈ (cover77451.get k).1 ∧ j ∈ (cover77451.get k).2 := by
  unfold zeros77451
  decide +kernel

end PEqualNP.Outside.L_meta_77451_aux

open PEqualNP.Outside.L_meta_77451_aux

theorem PEqualNP.Outside.L_meta_77451 :
    ∃ L : List (Finset (Fin 21) × Finset (Fin 21)), L.length ≤ 16 ∧ (∀ r ∈ L, r.1.card = 6 ∧ r.2.card = 6 ∧ ∀ i ∈ r.1, ∀ j ∈ r.2, (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false) ∧ ∀ (i : Fin 21) (j : Fin 21), (([1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List ℕ).getD i.val 0).testBit j.val = false → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2 := by
  refine ⟨cover77451, by decide, ?_, ?_⟩
  · intro box h
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h
    rw [← hk]
    exact ⟨(sizes77451 k).1, (sizes77451 k).2, fun i hi j hj => pure77451 k i j hi hj⟩
  · intro i j hz
    obtain ⟨k, hi, hj⟩ := hits77451 i j hz
    exact ⟨cover77451.get k, List.get_mem cover77451 k, hi, hj⟩
