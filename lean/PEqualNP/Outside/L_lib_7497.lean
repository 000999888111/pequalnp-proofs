import Mathlib

namespace PEqualNP.Outside.L_lib_7497

lemma countSigns (a b : ZMod 3) :
    (if 1 + (b - a) ≠ 0 then 1 else 0 : ℕ) +
      (if 1 - (b - a) ≠ 0 then 1 else 0 : ℕ) = 1 + (if a = b then 1 else 0) := by
  revert a b
  decide

end PEqualNP.Outside.L_lib_7497

open scoped BigOperators

theorem PEqualNP.Outside.L_lib_7497 :
    ∀ (n m : ℕ) (src tgt : Fin m → Fin n) (c : Fin n → ZMod 3),
      let d : Fin m × Bool → ZMod 3 :=
        fun p => if p.2 then 1 + (c (tgt p.1) - c (src p.1)) else 1 - (c (tgt p.1) - c (src p.1))
      (Matrix.diagonal d).rank = m + (Finset.univ.filter (fun e : Fin m => c (src e) = c (tgt e))).card := by
  intro n m src tgt c d
  have hcount : (∑ p : Fin m × Bool, if d p ≠ 0 then 1 else 0 : ℕ) =
      (Finset.univ.filter (fun p => d p ≠ 0)).card :=
    Finset.sum_boole (R := ℕ) (fun p => d p ≠ 0) Finset.univ
  rw [Matrix.rank_diagonal, Fintype.card_subtype, ← hcount, Fintype.sum_prod_type]
  calc
    (∑ e : Fin m, ∑ b : Bool, if d (e, b) ≠ 0 then 1 else 0) =
        ∑ e : Fin m, (1 + (if c (src e) = c (tgt e) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Fintype.sum_bool]
      exact PEqualNP.Outside.L_lib_7497.countSigns (c (src e)) (c (tgt e))
    _ = _ := by rw [Finset.sum_add_distrib]; simp
