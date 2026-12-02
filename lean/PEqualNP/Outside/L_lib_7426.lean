import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7426_aux

def E12 : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
   (0, 3), (0, 6), (3, 6), (1, 4), (1, 7), (4, 7),
   (2, 5), (2, 8), (5, 8), (6, 7),
   (6, 9), (8, 9), (7, 10), (8, 10), (8, 11), (9, 11), (10, 11)}

abbrev adjacent (u v : Fin 12) : Prop := (u, v) ∈ E12 ∨ (v, u) ∈ E12

def colors : Fin 12 → Fin 12 → Bool :=
  ![![false, false, true, false, false, false, true, false, false, false, false, false],
    ![false, false, true, false, false, false, false, true, false, false, false, false],
    ![false, true, false, false, false, false, false, false, true, false, false, false],
    ![false, false, false, false, false, true, true, false, false, false, false, false],
    ![false, false, false, false, false, true, false, true, false, false, false, false],
    ![false, false, false, false, true, false, false, false, true, false, false, false],
    ![false, false, false, true, false, false, false, false, false, false, false, false],
    ![false, false, false, false, true, false, false, false, false, false, false, false],
    ![false, false, false, false, false, true, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, false, false, true, true, false]]

theorem three (a b c : ZMod 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    a + b + c = 0 := by
  revert a b c
  decide +kernel

theorem distinctOfZero (a b c : ZMod 3) (hab : a ≠ b) (h : a + b + c = 0) :
    a ≠ c ∧ b ≠ c := by
  revert a b c
  decide +kernel

end PEqualNP.Outside.L_lib_7426_aux

open PEqualNP.Outside.L_lib_7426_aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_7426 : (let E12 : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
   (0, 3), (0, 6), (3, 6), (1, 4), (1, 7), (4, 7),
   (2, 5), (2, 8), (5, 8), (6, 7),
   (6, 9), (8, 9), (7, 10), (8, 10), (8, 11), (9, 11), (10, 11)}
let adj : Fin 12 → Fin 12 → Prop := fun u v => (u, v) ∈ E12 ∨ (v, u) ∈ E12
(¬ ∃ c : Fin 12 → ZMod 3, ∀ u v : Fin 12, adj u v → c u ≠ c v) ∧
(∀ u v : Fin 12, adj u v →
  ∃ x : Fin 12 → ZMod 3,
    (∀ a b c : Fin 12, adj a b → adj b c → adj a c → x a + x b + x c = 0) ∧
    x u ≠ x v) ∧
(∀ v : Fin 12, ∃ b : Fin 12 → Bool,
  ∀ u w : Fin 12, adj v u → adj v w → adj u w → b u ≠ b w)) := by

  dsimp only
  constructor
  · intro ⟨c, hc⟩
    have t012 : c 0 + c 1 + c 2 = 0 := three _ _ _
      (hc 0 1 (by decide)) (hc 1 2 (by decide)) (hc 0 2 (by decide))
    have t345 : c 3 + c 4 + c 5 = 0 := three _ _ _
      (hc 3 4 (by decide)) (hc 4 5 (by decide)) (hc 3 5 (by decide))
    have t036 : c 0 + c 3 + c 6 = 0 := three _ _ _
      (hc 0 3 (by decide)) (hc 3 6 (by decide)) (hc 0 6 (by decide))
    have t147 : c 1 + c 4 + c 7 = 0 := three _ _ _
      (hc 1 4 (by decide)) (hc 4 7 (by decide)) (hc 1 7 (by decide))
    have t258 : c 2 + c 5 + c 8 = 0 := three _ _ _
      (hc 2 5 (by decide)) (hc 5 8 (by decide)) (hc 2 8 (by decide))
    have t678 : c 6 + c 7 + c 8 = 0 := by
      linear_combination t036 + t147 + t258 - t012 - t345
    have neq67 : c 6 ≠ c 7 := hc 6 7 (by decide)
    obtain ⟨neq68, neq78⟩ := distinctOfZero _ _ _ neq67 t678
    have t689 : c 6 + c 8 + c 9 = 0 := three _ _ _
      neq68 (hc 8 9 (by decide)) (hc 6 9 (by decide))
    have t7810 : c 7 + c 8 + c 10 = 0 := three _ _ _
      neq78 (hc 8 10 (by decide)) (hc 7 10 (by decide))
    have t8911 : c 8 + c 9 + c 11 = 0 := three _ _ _
      (hc 8 9 (by decide)) (hc 9 11 (by decide)) (hc 8 11 (by decide))
    have t81011 : c 8 + c 10 + c 11 = 0 := three _ _ _
      (hc 8 10 (by decide)) (hc 10 11 (by decide)) (hc 8 11 (by decide))
    apply neq67
    linear_combination t689 - t7810 - t8911 + t81011
  · constructor
    · let k0 : Fin 12 → ZMod 3 := ![0, 1, 2, 1, 2, 0, 2, 0, 1, 0, 0, 2]
      let k1 : Fin 12 → ZMod 3 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2]
      have h0 : ∀ a b c : Fin 12, adjacent a b → adjacent b c → adjacent a c →
          k0 a + k0 b + k0 c = 0 := by
        decide +kernel
      have h1 : ∀ a b c : Fin 12, adjacent a b → adjacent b c → adjacent a c →
          k1 a + k1 b + k1 c = 0 := by
        decide +kernel
      intro u v huv
      by_cases h : k0 u ≠ k0 v
      · exact ⟨k0, h0, h⟩
      · refine ⟨k1, h1, ?_⟩
        revert u v
        decide +kernel
    · intro v
      refine ⟨colors v, ?_⟩
      revert v
      decide +kernel
