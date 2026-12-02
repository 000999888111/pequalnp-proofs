import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7433_aux

open PEqualNP.UniformTemplate

private abbrev template : List Rule :=
  [.lt 1 2, .lt 2 3, .E 1 3, .E 2 3, .and 2 3, .ex 3 5,
    .and 2 4, .ex 3 7, .and 1 6, .and 9 8, .not 10]

private theorem iterate_one (n m k : Nat) (prv : List Nat) :
    iter n 3 m template (k + 1) prv = round n 3 m template [] := by
  induction k generalizing prv with
  | zero => rfl
  | succ k ih =>
    exact ih _

private def oneRound (n m : Nat) : Bool :=
  getRel (round n 3 m template []) template.length == 2 ^ (n ^ 3) - 1

private theorem answer_eq (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m template = oneRound n m := by
  have h : 0 < template.length * n ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  have h' : template.length * n ^ 3 = k + 1 := by omega
  unfold answer oneRound
  rw [h', iterate_one]

private def widthOne (n m : Nat) : Prop :=
  ∀ u v : Fin n, u < v →
    ¬ ((∃ a : Fin n, v < a ∧ adj m u.val a.val = true) ∧
       (∃ b : Fin n, v < b ∧ adj m v.val b.val = true))

instance (n m : Nat) : Decidable (widthOne n m) := by
  unfold widthOne
  infer_instance

private theorem widthOne_iff (n m : Nat) : widthOne n m ↔
    ∀ u v : Nat, u < v → v < n →
      ¬ ((∃ a : Nat, v < a ∧ a < n ∧ adj m u a = true) ∧
         (∃ b : Nat, v < b ∧ b < n ∧ adj m v b = true)) := by
  constructor
  · intro h u v huv hvn ⟨⟨a, hva, han, ha⟩, ⟨b, hvb, hbn, hb⟩⟩
    exact h ⟨u, lt_trans huv hvn⟩ ⟨v, hvn⟩ huv ⟨⟨⟨a, han⟩, hva, ha⟩, ⟨⟨b, hbn⟩, hvb, hb⟩⟩
  · intro h u v huv ⟨⟨a, hva, ha⟩, ⟨b, hvb, hb⟩⟩
    exact h u.val v.val huv v.isLt ⟨⟨a.val, hva, a.isLt, ha⟩, ⟨b.val, hvb, b.isLt, hb⟩⟩

private def finiteRow (n : Nat) : Prop :=
  ∀ m : Fin (2 ^ (n * (n - 1) / 2)),
    (oneRound n m.val = true ↔ widthOne n m.val) ∧
    (oneRound n m.val = true → threeCol n m.val = true)

instance (n : Nat) : Decidable (finiteRow n) := by
  unfold finiteRow
  infer_instance

private theorem finite1 : finiteRow 1 := by decide +kernel
private theorem finite2 : finiteRow 2 := by decide +kernel
private theorem finite3 : finiteRow 3 := by decide +kernel
private theorem finite4 : finiteRow 4 := by decide +kernel

end PEqualNP.Outside.L_lib_7433_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_7433_aux

theorem PEqualNP.Outside.L_lib_7433 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.ex 3 5, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.ex 3 7, PEqualNP.UniformTemplate.Rule.and 1 6, PEqualNP.UniformTemplate.Rule.and 9 8, PEqualNP.UniformTemplate.Rule.not 10]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ m : ℕ, m < 2 ^ (n * (n - 1) / 2) →
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      ∀ u v : ℕ, u < v → v < n →
        ¬ ((∃ w₁ : ℕ, v < w₁ ∧ w₁ < n ∧ PEqualNP.UniformTemplate.adj m u w₁ = true) ∧
           (∃ w₂ : ℕ, v < w₂ ∧ w₂ < n ∧ PEqualNP.UniformTemplate.adj m v w₂ = true))) ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true →
      PEqualNP.UniformTemplate.threeCol n m = true)) ∧
  PEqualNP.UniformTemplate.answer 3 3 6 T = false ∧
  PEqualNP.UniformTemplate.threeCol 3 6 = true)) := by
  change WellFormed 3 true template = true ∧ _ ∧
    answer 3 3 6 template = false ∧ threeCol 3 6 = true
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro n hn hmax m hm
    change (answer n 3 m template = true ↔ _) ∧
      (answer n 3 m template = true → threeCol n m = true)
    rw [answer_eq n m hn, ← widthOne_iff]
    have h : finiteRow n := by
      interval_cases n
      · exact finite1
      · exact finite2
      · exact finite3
      · exact finite4
    exact h ⟨m, hm⟩
  · rw [answer_eq 3 6 (by decide)]
    decide +kernel
