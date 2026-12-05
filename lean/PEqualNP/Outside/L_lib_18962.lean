import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18962 : (∀ (n d : ℕ) (adj : Fin n → Fin n → Prop)
  (P : (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3))),
  (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
    (∀ u v : Fin n, adj u v → c u ≠ c v) →
    (∀ v : Fin n, c v ∈ D v) →
    ∃ D2 : Fin n → Finset (Fin 3), P D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) →
  let fl : ((Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3))) →
      (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3)) :=
    fun Q D => Q (fun v => (D v).filter (fun a => (Q (Function.update D v {a})).isSome = true));
  ∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
    (∀ u v : Fin n, adj u v → c u ≠ c v) →
    (∀ v : Fin n, c v ∈ D v) →
    ∃ D2 : Fin n → Finset (Fin 3),
      Nat.iterate fl d P D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) := by
  intro n d adj P hP fl
  have step : ∀ Q : (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3)),
      (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
        (∀ u v : Fin n, adj u v → c u ≠ c v) →
        (∀ v : Fin n, c v ∈ D v) →
        ∃ D2 : Fin n → Finset (Fin 3), Q D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) →
      (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
        (∀ u v : Fin n, adj u v → c u ≠ c v) →
        (∀ v : Fin n, c v ∈ D v) →
        ∃ D2 : Fin n → Finset (Fin 3), fl Q D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) := by
    intro Q hQ D c hc hD
    refine hQ _ c hc ?_
    intro v
    refine Finset.mem_filter.mpr ⟨hD v, ?_⟩
    have hup : ∀ w : Fin n, c w ∈ Function.update D v {c v} w := by
      intro w
      by_cases h : w = v
      · subst h
        rw [Function.update_self]
        exact Finset.mem_singleton_self _
      · rw [Function.update_of_ne h]
        exact hD w
    obtain ⟨D2, h2, _⟩ := hQ _ c hc hup
    rw [h2]
    rfl
  have all : ∀ (k : ℕ) (Q : (Fin n → Finset (Fin 3)) → Option (Fin n → Finset (Fin 3))),
      (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
        (∀ u v : Fin n, adj u v → c u ≠ c v) →
        (∀ v : Fin n, c v ∈ D v) →
        ∃ D2 : Fin n → Finset (Fin 3), Q D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) →
      (∀ (D : Fin n → Finset (Fin 3)) (c : Fin n → Fin 3),
        (∀ u v : Fin n, adj u v → c u ≠ c v) →
        (∀ v : Fin n, c v ∈ D v) →
        ∃ D2 : Fin n → Finset (Fin 3), Nat.iterate fl k Q D = some D2 ∧ ∀ v : Fin n, c v ∈ D2 v) := by
    intro k
    induction k with
    | zero => intro Q hQ; exact hQ
    | succ k ih =>
      intro Q hQ
      rw [Function.iterate_succ_apply]
      exact ih (fl Q) (step Q hQ)
  exact all d P hP
