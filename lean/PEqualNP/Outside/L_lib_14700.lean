import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_14700 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (x y : Fin n) (c : Fin n → ZMod 3),
  (∀ a b : Fin n, adj a b = adj b a) →
  (∀ a : Fin n, adj a a = false) →
  adj x y = false →
  (∀ z : Fin n, adj x z = true → adj y z = true) →
  (∀ a b : Fin n, adj a b = true → c a ≠ c b) →
  let c2 : Fin n → ZMod 3 := fun v => if v = x then c y else c v;
  c2 x = c2 y ∧
  (∀ v : Fin n, v ≠ x → c2 v = c v) ∧
  (∀ a b : Fin n, adj a b = true → c2 a ≠ c2 b) := by
  intro n adj x y c sym refl xy dom proper
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · by_cases eq : y = x <;> simp [eq]
  · intro v h
    simp [h]
  · intro a b hab
    by_cases ha : a = x <;> by_cases hb : b = x
    · subst a
      subst b
      simp [refl] at hab
    · subst a
      simpa [hb] using proper y b (dom b hab)
    · subst b
      have hy : adj y a = true := dom a ((sym a x).symm.trans hab)
      simpa [ha] using proper a y ((sym a y).trans hy)
    · simpa [ha,hb] using proper a b hab
