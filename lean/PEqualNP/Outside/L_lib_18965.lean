import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18965

open Finset

theorem card_le_two_subset {α : Type} [DecidableEq α] {s t : Finset α} (hs : s ⊆ t)
    (ht : t.card ≤ 2) : s.card ≤ 2 := by
  have h := Finset.card_mono hs
  omega

theorem col_unique (a b c1 c2 : Fin 3) (hab : a ≠ b) (h1 : c1 ≠ a) (h2 : c1 ≠ b)
    (h3 : c2 ≠ a) (h4 : c2 ≠ b) : c1 = c2 := by
  omega

theorem exists_third (a b : Fin 3) (hab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;>
    first
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩

end PEqualNP.Outside.L_lib_18965

theorem PEqualNP.Outside.L_lib_18965 :
  (∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
  (∀ u : Fin n, ¬adj u u) →
  (∀ u v : Fin n, adj u v → adj v u) →
  (∀ a b c d : Fin n, a ≠ c → b ≠ d → ¬(adj a b ∧ adj b c ∧ adj c d ∧ adj d a)) →
  let rel : (Fin n × Fin 3) → (Fin n × Fin 3) → Prop :=
    fun x y => (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (adj x.1 y.1 ∧ x.2 = y.2);
  ∀ (x y : Fin n × Fin 3), x ≠ y →
    ((Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel x z ∧ rel y z)).card ≤ 2) := by
  intro n adj _ hloop hsym hc4 rel x y hxy
  obtain ⟨u, a⟩ := x
  obtain ⟨v, b⟩ := y
  have hrelA : ∀ (p : Fin n) (p2 : Fin 3),
    rel (u, a) (p, p2) ↔ (u = p ∧ a ≠ p2) ∨ (adj u p ∧ a = p2) := by
      intro p p2
      exact Iff.rfl
  have hrelB : ∀ (p : Fin n) (p2 : Fin 3),
    rel (u, b) (p, p2) ↔ (u = p ∧ b ≠ p2) ∨ (adj u p ∧ b = p2) := by
      intro p p2
      exact Iff.rfl
  have hrelC : ∀ (p : Fin n) (p2 : Fin 3),
    rel (v, a) (p, p2) ↔ (v = p ∧ a ≠ p2) ∨ (adj v p ∧ a = p2) := by
      intro p p2
      exact Iff.rfl
  have hrelD : ∀ (p : Fin n) (p2 : Fin 3),
    rel (v, b) (p, p2) ↔ (v = p ∧ b ≠ p2) ∨ (adj v p ∧ b = p2) := by
      intro p p2
      exact Iff.rfl
  by_cases huv : u = v
  · subst huv
    have hab : a ≠ b := by
      intro h
      subst h
      exact hxy rfl
    obtain ⟨c, hac, hbc⟩ := PEqualNP.Outside.L_lib_18965.exists_third a b hab
    have ch : ∀ z : Fin n × Fin 3,
      z ∈ (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (u, b) z) →
      z = (u, c) := by
      intro z hz
      rcases z with ⟨z1, z2⟩
      have hc : rel (u, a) (z1, z2) ∧ rel (u, b) (z1, z2) := by simpa using hz
      rw [hrelA z1 z2, hrelB z1 z2] at hc
      rcases hc with ⟨h1, h2⟩
      rcases h1 with ⟨e, na⟩ | ⟨au, ea⟩
      · rcases h2 with ⟨_, nb⟩ | ⟨au2, eb⟩
        · exact Prod.ext e.symm
            (PEqualNP.Outside.L_lib_18965.col_unique a b c z2 hab hac hbc
              (ne_comm.mpr na) (ne_comm.mpr nb)).symm
        · exact (hloop z1 (e ▸ au2)).elim
      · rcases h2 with ⟨e2, _⟩ | ⟨_, eb⟩
        · exact (hloop z1 (e2 ▸ au)).elim
        · exact (hab (ea.trans eb.symm)).elim
    have hsub : (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (u, b) z)
      ⊆ {(u, c)} := by
      intro z hz
      exact Finset.mem_singleton.mpr (ch z hz)
    have ht : ({(u, c)} : Finset (Fin n × Fin 3)).card ≤ 2 := by
      rw [Finset.card_singleton]
      omega
    exact PEqualNP.Outside.L_lib_18965.card_le_two_subset hsub ht
  · by_cases hab : a = b
    · subst hab
      have ch : ∀ z : Fin n × Fin 3,
        z ∈ (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (v, a) z) →
        z.2 = a ∧ adj u z.1 ∧ adj v z.1 := by
        intro z hz
        rcases z with ⟨z1, z2⟩
        have hc : rel (u, a) (z1, z2) ∧ rel (v, a) (z1, z2) := by simpa using hz
        rw [hrelA z1 z2, hrelC z1 z2] at hc
        rcases hc with ⟨h1, h2⟩
        rcases h1 with ⟨e, na⟩ | ⟨au, ea⟩
        · rcases h2 with ⟨e', nb⟩ | ⟨av, eb⟩
          · exact (huv (e.trans e'.symm)).elim
          · exact (na eb).elim
        · rcases h2 with ⟨e', nb⟩ | ⟨av, eb⟩
          · exact (nb ea).elim
          · exact ⟨ea.symm, au, av⟩
      by_cases hw : ∃ w, adj u w ∧ adj v w
      · obtain ⟨w, huw, hvw⟩ := hw
        have hsub : (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (v, a) z)
          ⊆ {(w, a)} := by
          intro z hz
          obtain ⟨hz2, hau, hav⟩ := ch z hz
          have : z.1 = w := by
            by_contra hne
            exact hc4 u z.1 v w huv hne ⟨hau, hsym v z.1 hav, hvw, hsym u w huw⟩
          exact Finset.mem_singleton.mpr (Prod.ext this hz2)
        have ht : ({(w, a)} : Finset (Fin n × Fin 3)).card ≤ 2 := by
          rw [Finset.card_singleton]
          omega
        exact PEqualNP.Outside.L_lib_18965.card_le_two_subset hsub ht
      · have hsub : (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (v, a) z)
        ⊆ (∅ : Finset (Fin n × Fin 3)) := by
          intro z hz
          obtain ⟨_, hau, hav⟩ := ch z hz
          exact False.elim (hw ⟨z.1, hau, hav⟩)
        exact PEqualNP.Outside.L_lib_18965.card_le_two_subset hsub (by simp)
    · have ch : ∀ z : Fin n × Fin 3,
        z ∈ (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (v, b) z) →
        z = (u, b) ∨ z = (v, a) := by
        intro z hz
        rcases z with ⟨z1, z2⟩
        have hc : rel (u, a) (z1, z2) ∧ rel (v, b) (z1, z2) := by simpa using hz
        rw [hrelA z1 z2, hrelD z1 z2] at hc
        rcases hc with ⟨h1, h2⟩
        rcases h1 with ⟨e, na⟩ | ⟨au, ea⟩
        · rcases h2 with ⟨e', _⟩ | ⟨av, eb⟩
          · exact (huv (e.trans e'.symm)).elim
          · exact Or.inl (Prod.ext e.symm eb.symm)
        · rcases h2 with ⟨e', _⟩ | ⟨av, eb⟩
          · exact Or.inr (Prod.ext e'.symm ea.symm)
          · exact (hab (ea.trans eb.symm)).elim
      have hsub : (Finset.univ : Finset (Fin n × Fin 3)).filter (fun z => rel (u, a) z ∧ rel (v, b) z)
        ⊆ {(u, b), (v, a)} := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact ch z hz
      exact PEqualNP.Outside.L_lib_18965.card_le_two_subset hsub
        (by exact Finset.card_le_two)
