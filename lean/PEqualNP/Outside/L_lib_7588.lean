import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7588 :
    (∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (γ : Fin n × Fin n → ZMod 3)
        (S : Finset (Fin n)) (u1 u2 v : Fin n),
      (∀ p ∈ E, p.1 ≠ p.2) →
      (∀ x : Fin n,
        E.sum (fun p => if p.2 = x then γ p else (0 : ZMod 3)) =
        E.sum (fun p => if p.1 = x then γ p else (0 : ZMod 3))) →
      (u1, v) ∈ E → (v, u2) ∈ E → u1 ∈ S → u2 ∈ S → v ∉ S →
      (∀ p ∈ E, p ≠ (u1, v) → p ≠ (v, u2) → (p.1 ∉ S ∨ p.2 ∉ S) → γ p = 0) →
      γ (u1, v) = γ (v, u2)) ∧
    (∀ c1 c2 w1 w2 : ZMod 3,
      let f1 : ZMod 3 := c1 + w1;
      let f2 : ZMod 3 := c2 - w2;
      let rem : ZMod 3 := c2 - c1 - w1 - w2;
      rem = f2 - f1 ∧ (rem ≠ 0 ↔ f1 ≠ f2) ∧
      (rem ≠ 0 →
        (-(f1 + f2) ≠ f1 ∧ -(f1 + f2) ≠ f2) ∧
        c1 + w1 - rem = -(f1 + f2) ∧
        c2 - w2 + rem = -(f1 + f2))) := by
  refine ⟨?_, by decide⟩
  intro n E γ S u1 u2 v hloop hbal h1 h2 _ _ hvS hzero
  have hb := hbal v
  have hlhs : E.sum (fun p => if p.2 = v then γ p else (0 : ZMod 3)) = γ (u1, v) := by
    rw [Finset.sum_eq_single (u1, v)]
    · simp
    · intro p hp hne
      split_ifs with hp2
      · have hne2 : p ≠ (v, u2) := fun he => hloop p hp (by rw [he] at hp2 ⊢; exact hp2.symm)
        exact hzero p hp hne hne2 (Or.inr (hp2.symm ▸ hvS))
      · rfl
    · intro hnot; exact absurd h1 hnot
  have hrhs : E.sum (fun p => if p.1 = v then γ p else (0 : ZMod 3)) = γ (v, u2) := by
    rw [Finset.sum_eq_single (v, u2)]
    · simp
    · intro p hp hne
      split_ifs with hp1
      · have hne1 : p ≠ (u1, v) := fun he => hloop p hp (by rw [he] at hp1 ⊢; exact hp1)
        exact hzero p hp hne1 hne (Or.inl (hp1.symm ▸ hvS))
      · rfl
    · intro hnot; exact absurd h2 hnot
  rw [hlhs, hrhs] at hb
  exact hb
