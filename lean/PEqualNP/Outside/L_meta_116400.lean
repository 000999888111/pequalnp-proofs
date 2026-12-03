import Mathlib.Data.List.OfFn

theorem PEqualNP.Outside.L_meta_116400 :
(∀ t : Fin 27, (List.ofFn fun e : Fin 15 => Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val).count true = 9) ∧
(∀ t : Fin 27, ¬ ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      ∀ e : Fin 15, (e.val = b.val * (b.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + a.val ∨
        e.val = d.val * (d.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + b.val ∨
        e.val = d.val * (d.val - 1) / 2 + b.val ∨ e.val = d.val * (d.val - 1) / 2 + c.val) → Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val = true) ∧
(∀ t t' : Fin 27, t ≠ t' → ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
      ∀ e : Fin 15, (e.val = b.val * (b.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + a.val ∨
        e.val = d.val * (d.val - 1) / 2 + a.val ∨ e.val = c.val * (c.val - 1) / 2 + b.val ∨
        e.val = d.val * (d.val - 1) / 2 + b.val ∨ e.val = d.val * (d.val - 1) / 2 + c.val) → (Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t.val 0) e.val || Nat.testBit ([6583, 5559, 3511, 6519, 5495, 3447, 6391, 5367, 3319, 6575, 5551, 3503, 6511, 5487, 3439, 6383, 5359, 3311, 6559, 5535, 3487, 6495, 5471, 3423, 6367, 5343, 3295].getD t'.val 0) e.val) = true) := by
  decide +kernel
