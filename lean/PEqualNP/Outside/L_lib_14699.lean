import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_14699_aux

theorem three : ∀ a b c d : ZMod 3, a ≠ d → b ≠ d → c ≠ d → a ≠ b → b ≠ c → a = c := by decide

theorem step : ∀ a b d : ZMod 3, a ≠ d → b ≠ d → a ≠ b → b = -d - a := by decide

theorem close : ∀ a d : ZMod 3, a = -d - a → a ≠ d → False := by decide

theorem flip : ∀ a d : ZMod 3, -d - (-d - a) = a := by decide

theorem odd_free (N : ℕ) [NeZero N] (hN : N % 2 = 1)
    (col : Fin N → ZMod 3) (cu : ZMod 3)
    (hu : ∀ i, col i ≠ cu) (hs : ∀ i, col i ≠ col (i + 1)) : False := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let idx : ℕ → Fin N := fun k => ⟨k % N, Nat.mod_lt _ hpos⟩
  have hsucc : ∀ k, idx (k + 1) = idx k + 1 := by
    intro k
    apply Fin.ext
    simp only [idx, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod (k % N) (1 % N) N, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have key : ∀ k : ℕ, col (idx k) = if k % 2 = 0 then col (idx 0) else -cu - col (idx 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hsucc, step _ _ _ (hu _) (hu _) (hs _), ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have h2 : (k + 1) % 2 = 1 := by omega
        rw [if_pos hk, if_neg (by omega)]
      · have h2 : (k + 1) % 2 = 0 := by omega
        rw [if_neg (by omega), if_pos h2]
        exact flip _ _
  have hN0 : idx N = idx 0 := by
    apply Fin.ext
    simp [idx]
  have h := key N
  rw [hN0, if_neg (by omega)] at h
  exact close _ _ h (hu _)

end PEqualNP.Outside.L_lib_14699_aux

theorem PEqualNP.Outside.L_lib_14699 :
∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (u : Fin n),
  (∀ a b : Fin n, adj a b = true → c a ≠ c b) →
  (∀ x y z : Fin n, adj u x = true → adj u y = true → adj u z = true →
    adj x y = true → adj y z = true → c x = c z) ∧
  (∀ f : Fin (2 * m + 1) → Fin n,
    (∀ i : Fin (2 * m + 1), adj u (f i) = true ∧ adj (f i) (f (i + 1)) = true) → False) := by
  intro n m adj c u hp
  refine ⟨?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    exact PEqualNP.Outside.L_lib_14699_aux.three _ _ _ _ (hp u x hx).symm (hp u y hy).symm (hp u z hz).symm (hp x y hxy) (hp y z hyz)
  · intro f hf
    haveI : NeZero (2 * m + 1) := ⟨by omega⟩
    exact PEqualNP.Outside.L_lib_14699_aux.odd_free (2 * m + 1) (by omega) (fun i => c (f i)) (c u)
      (fun i => (hp u (f i) (hf i).1).symm) (fun i => hp (f i) (f (i + 1)) (hf i).2)
