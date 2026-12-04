import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15916 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u0 v0 : Fin n),
  u0 < v0 → adj u0 v0 = true →
  let badEdges : (Fin n → ZMod 3) → ℕ := fun c =>
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2)).card;
  (¬ ∃ c : Fin n → ZMod 3, ∀ a b : Fin n, a < b → adj a b = true → c a ≠ c b) →
  (∀ c : Fin n → ZMod 3, 1 ≤ badEdges c) ∧
  (∀ c0 : Fin n → ZMod 3,
    (∀ a b : Fin n, a < b → adj a b = true → ¬ (a = u0 ∧ b = v0) → c0 a ≠ c0 b) →
    c0 u0 = c0 v0 ∧ badEdges c0 = 1 ∧ (∀ c : Fin n → ZMod 3, badEdges c0 ≤ badEdges c)) := by
  intro n adj u v huv hedge
  dsimp only
  intro impossible
  let conflicts (c : Fin n → ZMod 3) := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2)
  have lower (c : Fin n → ZMod 3) : 1 ≤ (conflicts c).card := by
    apply Finset.card_pos.mpr
    by_contra empty
    apply impossible
    refine ⟨c, ?_⟩
    intro a b hab edge same
    exact empty ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, edge, same⟩⟩
  refine ⟨lower, ?_⟩
  intro c proper
  have same : c u = c v := by
    by_contra diff
    apply impossible
    refine ⟨c, ?_⟩
    intro a b hab edge
    by_cases chosen : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := chosen
      exact diff
    · exact proper a b hab edge chosen
  have onlyEdge : conflicts c = {(u, v)} := by
    ext ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨_, hab, edge, eq⟩ := Finset.mem_filter.mp h
      by_contra different
      apply proper a b hab edge _ eq
      rintro ⟨rfl, rfl⟩
      exact different (Finset.mem_singleton_self _)
    · intro h
      rw [Finset.mem_singleton.mp h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hedge, same⟩
  change c u = c v ∧ (conflicts c).card = 1 ∧ ∀ d, (conflicts c).card ≤ (conflicts d).card
  rw [onlyEdge, Finset.card_singleton]
  exact ⟨same, rfl, lower⟩
