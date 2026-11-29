import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_409

theorem main : ∀ n : ℕ,
  ∃ Y : Fin (n + 3) → Fin (n + 2) → Bool → Fin (n + 2),
    let edge := fun row => ∃ z, (Y row z true).val = 0
    let decoded := fun (lookup : Fin (n + 2) → Bool) r =>
      ∃ ctx, lookup (Y r ctx false) = true
    (¬ ∃ table : Fin (n + 2) → Bool, ∀ r, decoded table r ↔ edge r) ∧
    (∀ omitted : Fin (n + 3), ∃ lookup : Fin (n + 2) → Bool,
      ∀ row, row ≠ omitted → (decoded lookup row ↔ edge row)) := by
  intro n
  refine ⟨fun r z t => if t = true then (if r.val < n + 2 then 1 else 0)
    else (if h : r.val < n + 2 then ⟨r.val, h⟩ else z), ?_⟩
  intro edge decoded
  have hedge : ∀ r : Fin (n + 3), edge r ↔ ¬ (r.val < n + 2) := by
    intro r
    by_cases h : r.val < n + 2
    · simp [edge, h]
    · simp [edge, h]
      omega
  have hdec1 : ∀ (lookup : Fin (n + 2) → Bool) (r : Fin (n + 3)) (h : r.val < n + 2),
      decoded lookup r ↔ lookup ⟨r.val, h⟩ = true := by
    intro lookup r h
    simp [decoded, h]
  have hdec2 : ∀ (lookup : Fin (n + 2) → Bool) (r : Fin (n + 3)), ¬ (r.val < n + 2) →
      (decoded lookup r ↔ ∃ ctx, lookup ctx = true) := by
    intro lookup r h
    simp [decoded, h]
  clear_value edge decoded
  constructor
  · rintro ⟨table, ht⟩
    have hlast : ¬ ((Fin.last (n + 2)).val < n + 2) := by simp
    obtain ⟨ctx, hctx⟩ := (hdec2 table _ hlast).1 ((ht _).2 ((hedge _).2 hlast))
    have hlt : ctx.val < n + 3 := by
      have h := ctx.isLt
      omega
    have h1 := (hdec1 table ⟨ctx.val, hlt⟩ ctx.isLt).2 hctx
    exact (hedge _).1 ((ht _).1 h1) ctx.isLt
  · intro omitted
    by_cases ho : omitted.val < n + 2
    · refine ⟨fun c => decide (c.val = omitted.val), ?_⟩
      intro row hne
      by_cases hr : row.val < n + 2
      · refine Iff.trans (hdec1 _ row hr) (Iff.trans ?_ (hedge row).symm)
        have h : row.val ≠ omitted.val := fun h => hne (Fin.ext h)
        simp [h, hr]
      · refine Iff.trans (hdec2 _ row hr) (Iff.trans ?_ (hedge row).symm)
        simp only [hr, not_false_eq_true, iff_true]
        exact ⟨⟨omitted.val, ho⟩, by simp⟩
    · refine ⟨fun _ => false, ?_⟩
      intro row hne
      have hr : row.val < n + 2 := by
        by_contra hr
        have h1 := row.isLt
        have h2 := omitted.isLt
        exact hne (Fin.ext (by omega))
      refine Iff.trans (hdec1 _ row hr) (Iff.trans ?_ (hedge row).symm)
      simp [hr]

end PEqualNP.Outside.L_lib_409

theorem PEqualNP.Outside.L_lib_409 : ∀ n : ℕ,
  ∃ Y : Fin (n + 3) → Fin (n + 2) → Bool → Fin (n + 2),
    let edge := fun row => ∃ z, (Y row z true).val = 0
    let decoded := fun (lookup : Fin (n + 2) → Bool) r =>
      ∃ ctx, lookup (Y r ctx false) = true
    (¬ ∃ table : Fin (n + 2) → Bool, ∀ r, decoded table r ↔ edge r) ∧
    (∀ omitted : Fin (n + 3), ∃ lookup : Fin (n + 2) → Bool,
      ∀ row, row ≠ omitted → (decoded lookup row ↔ edge row)) :=
  PEqualNP.Outside.L_lib_409.main
