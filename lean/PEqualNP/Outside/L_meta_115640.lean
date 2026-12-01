import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_115640 :
∃ T : Finset (Fin 42), T.card = 21 ∧
  (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T ∨ y ∈ T) ∧
  ∀ T' ⊆ T, (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T' ∨ y ∈ T') → T ⊆ T' := by
  let G : SimpleGraph (Fin 42) := SimpleGraph.fromRel fun x y =>
    x.val < 21 ∧ 21 ≤ y.val ∧ (y.val + 21 - x.val) % 21 ∈ [0,5,7,17,20]
  let L : Finset (Fin 42) := Finset.univ.filter fun p => p.val < 21
  refine ⟨L, by decide, ?_, ?_⟩
  · intro u v h
    change G.Adj u v at h
    rcases h.2 with huv | hvu
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.1⟩)
  · intro S hSL hcover p hp
    have hplt : p.val < 21 := (Finset.mem_filter.mp hp).2
    let q : Fin 42 := ⟨p.val + 21, by omega⟩
    have hpq : G.Adj p q := by
      refine ⟨?_, Or.inl ⟨hplt, ?_, ?_⟩⟩
      · intro eq
        have he := congrArg Fin.val eq
        change p.val = p.val + 21 at he
        omega
      · change 21 ≤ p.val + 21
        omega
      · have hmod : (q.val + 21 - p.val) % 21 = 0 := by
          change (p.val + 21 + 21 - p.val) % 21 = 0
          omega
        simp [hmod]
    apply (hcover p q hpq).resolve_right
    intro hq
    have : q.val < 21 := (Finset.mem_filter.mp (hSL hq)).2
    change p.val + 21 < 21 at this
    omega
