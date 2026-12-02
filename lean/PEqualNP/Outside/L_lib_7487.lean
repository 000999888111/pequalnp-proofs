import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7487

theorem resW {α : Type} [DecidableEq α] (R : Finset (α × Bool) → Prop)
    (hweak : ∀ C D : Finset (α × Bool), R C → C ⊆ D → D.card ≤ 3 → R D)
    (hres : ∀ (C₁ C₂ : Finset (α × Bool)) (x : α), R C₁ → R C₂ → (x, true) ∈ C₁ →
      (x, false) ∈ C₂ → ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ 3 →
      R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
    {C₁ C₂ D : Finset (α × Bool)} (x : α) (h₁ : R C₁) (h₂ : R C₂)
    (s₁ : C₁ ⊆ insert (x, true) D) (s₂ : C₂ ⊆ insert (x, false) D) (hD : D.card ≤ 3) :
    R D := by
  by_cases m₁ : (x, true) ∈ C₁
  · by_cases m₂ : (x, false) ∈ C₂
    · have hsub : (C₁.erase (x, true)) ∪ (C₂.erase (x, false)) ⊆ D :=
        Finset.union_subset (Finset.subset_insert_iff.1 s₁) (Finset.subset_insert_iff.1 s₂)
      exact hweak _ _ (hres C₁ C₂ x h₁ h₂ m₁ m₂ ((Finset.card_le_card hsub).trans hD)) hsub hD
    · exact hweak _ _ h₂ ((Finset.subset_insert_iff_of_notMem m₂).1 s₂) hD
  · exact hweak _ _ h₁ ((Finset.subset_insert_iff_of_notMem m₁).1 s₁) hD

theorem col3 {n : ℕ} (F R : Finset ((Fin n × Fin 3) × Bool) → Prop)
    (hcol : ∀ v : Fin n, F {((v, (0 : Fin 3)), true), ((v, (1 : Fin 3)), true), ((v, (2 : Fin 3)), true)})
    (hax : ∀ C : Finset ((Fin n × Fin 3) × Bool), F C → C.card ≤ 3 → R C)
    (hweak : ∀ C D : Finset ((Fin n × Fin 3) × Bool), R C → C ⊆ D → D.card ≤ 3 → R D)
    (v : Fin n) (c d₁ d₂ : Fin 3) (hcov : ∀ k : Fin 3, k = c ∨ k = d₁ ∨ k = d₂) :
    R {((v, c), true), ((v, d₁), true), ((v, d₂), true)} := by
  refine hweak _ _ (hax _ (hcol v) Finset.card_le_three) ?_ Finset.card_le_three
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rcases hcov 0 with h | h | h <;> rw [h] <;> simp
  · rcases hcov 1 with h | h | h <;> rw [h] <;> simp
  · rcases hcov 2 with h | h | h <;> rw [h] <;> simp

theorem cover : ∀ c k : Fin 3, k = c ∨ k = c + 1 ∨ k = c + 2 := by decide

theorem half {n : ℕ} (F R : Finset ((Fin n × Fin 3) × Bool) → Prop) (z u y w : Fin n)
    (hcol : ∀ v : Fin n, F {((v, (0 : Fin 3)), true), ((v, (1 : Fin 3)), true), ((v, (2 : Fin 3)), true)})
    (hzu : ∀ k : Fin 3, F {((z, k), false), ((u, k), false)})
    (hzy : ∀ k : Fin 3, F {((z, k), false), ((y, k), false)})
    (hzw : ∀ k : Fin 3, F {((z, k), false), ((w, k), false)})
    (huy : ∀ k : Fin 3, F {((u, k), false), ((y, k), false)})
    (hyw : ∀ k : Fin 3, F {((y, k), false), ((w, k), false)})
    (hax : ∀ C : Finset ((Fin n × Fin 3) × Bool), F C → C.card ≤ 3 → R C)
    (hweak : ∀ C D : Finset ((Fin n × Fin 3) × Bool), R C → C ⊆ D → D.card ≤ 3 → R D)
    (hres : ∀ (C₁ C₂ : Finset ((Fin n × Fin 3) × Bool)) (x : Fin n × Fin 3), R C₁ → R C₂ →
      (x, true) ∈ C₁ → (x, false) ∈ C₂ → ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ 3 →
      R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
    (c d₁ d₂ : Fin 3) (hcov : ∀ k : Fin 3, k = c ∨ k = d₁ ∨ k = d₂) :
    R {((u, c), false), ((w, d₁), false)} := by
  have ax : ∀ C : Finset ((Fin n × Fin 3) × Bool), F C → C.card ≤ 2 → R C :=
    fun C hC h => hax C hC (h.trans (by norm_num))

  have Z1 : R {((u, c), false), ((z, d₁), true), ((z, d₂), true)} :=
    resW R hweak hres (z, c) (col3 F R hcol hax hweak z c d₁ d₂ hcov) (ax _ (hzu c) Finset.card_le_two)
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  have Y1 : R {((u, c), false), ((y, d₁), true), ((y, d₂), true)} :=
    resW R hweak hres (y, c) (col3 F R hcol hax hweak y c d₁ d₂ hcov) (ax _ (huy c) Finset.card_le_two)
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  have A : R {((u, c), false), ((w, d₁), false), ((y, d₂), true)} :=
    resW R hweak hres (y, d₁) Y1 (ax _ (hyw d₁) Finset.card_le_two)
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  have B : R {((u, c), false), ((w, d₁), false), ((z, d₂), true)} :=
    resW R hweak hres (z, d₁) Z1 (ax _ (hzw d₁) Finset.card_le_two)
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  have B' : R {((u, c), false), ((w, d₁), false), ((y, d₂), false)} :=
    resW R hweak hres (z, d₂) B (ax _ (hzy d₂) Finset.card_le_two)
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  exact resW R hweak hres (y, d₂) A B'
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (Finset.card_le_two.trans (by norm_num))

theorem main {n : ℕ} (F R : Finset ((Fin n × Fin 3) × Bool) → Prop) (z u y w : Fin n)
    (hcol : ∀ v : Fin n, F {((v, (0 : Fin 3)), true), ((v, (1 : Fin 3)), true), ((v, (2 : Fin 3)), true)})
    (hzu : ∀ k : Fin 3, F {((z, k), false), ((u, k), false)})
    (hzy : ∀ k : Fin 3, F {((z, k), false), ((y, k), false)})
    (hzw : ∀ k : Fin 3, F {((z, k), false), ((w, k), false)})
    (huy : ∀ k : Fin 3, F {((u, k), false), ((y, k), false)})
    (hyw : ∀ k : Fin 3, F {((y, k), false), ((w, k), false)})
    (hax : ∀ C : Finset ((Fin n × Fin 3) × Bool), F C → C.card ≤ 3 → R C)
    (hweak : ∀ C D : Finset ((Fin n × Fin 3) × Bool), R C → C ⊆ D → D.card ≤ 3 → R D)
    (hres : ∀ (C₁ C₂ : Finset ((Fin n × Fin 3) × Bool)) (x : Fin n × Fin 3), R C₁ → R C₂ →
      (x, true) ∈ C₁ → (x, false) ∈ C₂ → ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ 3 →
      R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
    (c c₁ c₂ : Fin 3) (hcov : ∀ k : Fin 3, k = c ∨ k = c₁ ∨ k = c₂) :
    R {((u, c), false), ((w, c), true)} := by
  have g₁ : R {((u, c), false), ((w, c₁), false)} :=
    half F R z u y w hcol hzu hzy hzw huy hyw hax hweak hres c c₁ c₂ hcov
  have g₂ : R {((u, c), false), ((w, c₂), false)} :=
    half F R z u y w hcol hzu hzy hzw huy hyw hax hweak hres c c₂ c₁
      (fun k => (hcov k).imp_right Or.symm)

  have H : R {((u, c), false), ((w, c), true), ((w, c₂), true)} :=
    resW R hweak hres (w, c₁) (col3 F R hcol hax hweak w c c₁ c₂ hcov) g₁
      (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff]) Finset.card_le_three

  exact resW R hweak hres (w, c₂) H g₂
    (by simp [Finset.insert_subset_iff]) (by simp [Finset.insert_subset_iff])
    (Finset.card_le_two.trans (by norm_num))

end PEqualNP.Outside.L_lib_7487

theorem PEqualNP.Outside.L_lib_7487 : (∀ (n : ℕ) (F : Finset ((Fin n × Fin 3) × Bool) → Prop) (z u y w : Fin n) (c : Fin 3),
  let Clause : Type := Finset ((Fin n × Fin 3) × Bool)
  (∀ v : Fin n, F ({((v, (0 : Fin 3)), true), ((v, (1 : Fin 3)), true), ((v, (2 : Fin 3)), true)} : Clause)) →
  (∀ k : Fin 3, F ({((z, k), false), ((u, k), false)} : Clause)) →
  (∀ k : Fin 3, F ({((z, k), false), ((y, k), false)} : Clause)) →
  (∀ k : Fin 3, F ({((z, k), false), ((w, k), false)} : Clause)) →
  (∀ k : Fin 3, F ({((u, k), false), ((y, k), false)} : Clause)) →
  (∀ k : Fin 3, F ({((y, k), false), ((w, k), false)} : Clause)) →
  let ResClosed3 : (Clause → Prop) → Prop :=
    fun R =>
      (∀ C : Clause, F C → C.card ≤ 3 → R C) ∧
      (∀ C D : Clause, R C → C ⊆ D → D.card ≤ 3 → R D) ∧
      (∀ (C₁ C₂ : Clause) (x : Fin n × Fin 3),
        R C₁ → R C₂ → (x, true) ∈ C₁ → (x, false) ∈ C₂ →
        ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ 3 →
        R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
  ∀ R : Clause → Prop, ResClosed3 R → R ({((u, c), false), ((w, c), true)} : Clause)) := by
  intro n F z u y w c
  dsimp only
  intro hcol hzu hzy hzw huy hyw R hR
  exact PEqualNP.Outside.L_lib_7487.main F R z u y w hcol hzu hzy hzw huy hyw hR.1 hR.2.1 hR.2.2
    c (c + 1) (c + 2) (PEqualNP.Outside.L_lib_7487.cover c)
