import PEqualNP.MetaComplexity.L115530
import Mathlib

/-!
# L-lib-3472: the edge bits of a colouring `f` with `k - 1` colours

Bit `e` of the list is set exactly when the pair with edge index `e` has differently coloured
ends. Reading bit `i` gives whether the 2-element set with index `i` is injective under `f`;
and for `2 ≤ k` no `k` vertices are pairwise joined (pigeonhole).
-/

open PEqualNP.MetaComplexity.Star115530 in
theorem PEqualNP.Library.L3472 : ∀ (n k : ℕ) (f : Fin n → Fin (k - 1)),
  (∀ i : ℕ, i < n * (n - 1) / 2 →
    (List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a b : Fin n, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ) ∧ f a ≠ f b))).getD i false =
      decide (∃ Z ∈ Finset.univ.filter (fun W : Finset (Fin n) => W.card = 2 ∧ ∃ a ∈ W, ∃ b ∈ W, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = i), ∀ a ∈ Z, ∀ b ∈ Z, f a = f b → a = b)) ∧
  (2 ≤ k → ¬ ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    (List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a b : Fin n, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ) ∧ f a ≠ f b))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
 := by
  intro n k f
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [getD_ofFn _ i hi]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨a, b, hab, he, hf⟩
      refine ⟨{a, b}, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.card_pair ?_, a, by simp, b, by simp, hab, he⟩
        intro h
        rw [h] at hab
        exact lt_irrefl _ hab
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [hx, hy]
        · rw [hx, hy] at hxy
          exact absurd hxy hf
        · rw [hx, hy] at hxy
          exact absurd hxy.symm hf
        · rw [hx, hy]
    · rintro ⟨Z, hZ, hinj⟩
      rw [Finset.mem_filter] at hZ
      obtain ⟨-, -, a, ha, b, hb, hab, he⟩ := hZ
      refine ⟨a, b, hab, he, ?_⟩
      intro hf
      have := hinj a ha b hb hf
      rw [this] at hab
      exact lt_irrefl _ hab
  · rintro hk ⟨S, hS, hbits⟩
    have hne : ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → f i ≠ f j := by
      intro i hi j hj hij
      have h := hbits i hi j hj hij
      rw [getD_ofFn _ _ (e_lt hij j.isLt)] at h
      obtain ⟨a, b, hab, he, hf⟩ := of_decide_eq_true h
      obtain ⟨h1, h2⟩ := e_inj hab hij he
      rw [Fin.ext h1, Fin.ext h2] at hf
      exact hf
    have hcard : (Finset.univ : Finset (Fin (k - 1))).card < S.card := by
      rw [Finset.card_univ, Fintype.card_fin, hS]
      omega
    obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun a _ => Finset.mem_univ (f a))
    rcases Nat.lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · exact hne x hx y hy h hf
    · exact hne y hy x hx h hf.symm
