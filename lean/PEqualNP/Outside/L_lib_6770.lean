import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6770

def codes : List Nat := [61, 55, 52, 49, 47, 44, 38, 37, 35, 32, 30, 27, 24, 18, 13, 7]

def pt (k : Fin 16) (i : Fin 6) : Bool := Nat.testBit (codes.getD k.val 0) i.val

theorem on_pts : ∀ k : Fin 16, Nat.testBit ((1532246265 : Nat) + (4087273837 : Nat) * 4294967296) (∑ i : Fin 6, if pt k i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem fool : ∀ k l : Fin 16, k ≠ l → ∃ z : Fin 6 → Bool, Nat.testBit ((1532246265 : Nat) + (4087273837 : Nat) * 4294967296) (∑ i : Fin 6, if z i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i, pt k i = pt l i → z i = pt k i := by
  decide +kernel

theorem span_mem (c : Fin 6 → Fin 3) (p q z : Fin 6 → Bool)
    (hp : ∀ i, c i = 2 ∨ c i = (if p i then 1 else 0))
    (hq : ∀ i, c i = 2 ∨ c i = (if q i then 1 else 0))
    (hz : ∀ i, p i = q i → z i = p i) :
    ∀ i, c i = 2 ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases hp i with h1 | h1
  · exact Or.inl h1
  · rcases hq i with h2 | h2
    · exact Or.inl h2
    · by_cases hpq : p i = q i
      · exact Or.inr (by rw [hz i hpq]; exact h1)
      · exfalso
        cases hpi : p i <;> cases hqi : q i <;> simp_all

end PEqualNP.Outside.L_lib_6770

theorem PEqualNP.Outside.L_lib_6770 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1532246265 : Nat) + (4087273837 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hex : ∀ k : Fin 16, ∃ c ∈ cover, ∀ i, c i = 2 ∨ c i = (if PEqualNP.Outside.L_lib_6770.pt k i then 1 else 0) :=
    fun k => (hcov (PEqualNP.Outside.L_lib_6770.pt k)).1 (PEqualNP.Outside.L_lib_6770.on_pts k)
  choose g hg using hex
  have hlt : cover.card < (Finset.univ : Finset (Fin 16)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, -, l, -, hkl, hgkl⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun k _ => (hg k).1)
  obtain ⟨z, hz0, hzp⟩ := PEqualNP.Outside.L_lib_6770.fool k l hkl
  have hmem := PEqualNP.Outside.L_lib_6770.span_mem (g k) (PEqualNP.Outside.L_lib_6770.pt k) (PEqualNP.Outside.L_lib_6770.pt l) z (hg k).2 (hgkl ▸ (hg l).2) hzp
  have h1 := (hcov z).2 ⟨g k, (hg k).1, hmem⟩
  rw [hz0] at h1
  exact absurd h1 (by decide)
