import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14290 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = true → c u ≠ c v) →
  (∀ u v : Fin n, c u = c v ∨
    (∀ x y : Fin n, (adj x y = true ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) → c x ≠ c y)) ∧
  (∀ a b u v : Fin n, adj a b = true → adj a u = true → adj b u = true →
    adj a v = true → adj b v = true → c u = c v ∧ adj u v = false) ∧
  (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ 2 →
    ∀ f : Fin n → ZMod 3, ∃ k : ZMod 3, ∀ v : Fin n, adj u v = true → k ≠ f v) := by
  classical
  intro n adj c _ _ proper
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    by_cases same : c u = c v
    · exact Or.inl same
    · right
      intro x y edge
      rcases edge with edge | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact proper x y edge
      · exact same
      · exact Ne.symm same
  · intro a b u v ab au bu av bv
    have remaining : ∀ p q x y : ZMod 3,
        p ≠ q → p ≠ x → q ≠ x → p ≠ y → q ≠ y → x = y := by
      decide +kernel
    have same := remaining (c a) (c b) (c u) (c v)
      (proper a b ab) (proper a u au) (proper b u bu) (proper a v av) (proper b v bv)
    refine ⟨same, ?_⟩
    cases edge : adj u v with
    | false => rfl
    | true => exact (proper u v edge same).elim
  · intro u degree f
    let neighbors := Finset.univ.filter (fun v : Fin n => adj u v = true)
    let used := neighbors.image f
    have usedBound : used.card ≤ 2 := Finset.card_image_le.trans degree
    have paletteSize : (Finset.univ : Finset (ZMod 3)).card = 3 := by
      decide +kernel
    have available : ∃ k : ZMod 3, k ∉ used := by
      by_contra! allUsed
      have contained : (Finset.univ : Finset (ZMod 3)) ⊆ used := fun k _ => allUsed k
      have tooMany := Finset.card_le_card contained
      omega
    obtain ⟨k, fresh⟩ := available
    refine ⟨k, ?_⟩
    intro v edge same
    apply fresh
    rw [same]
    exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ v, edge⟩)
