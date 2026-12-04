import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_16327 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ x y : Fin n, adj x y = true → c x ≠ c y) →
  let cn : Fin n → Fin n → ℕ := fun u v =>
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card;
  let cnC : Fin n → Fin n → ZMod 3 → ℕ := fun u v a =>
    (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true ∧ c w = a)).card;
  (∀ u v : Fin n, c u ≠ c v →
    cnC u v (c u) = 0 ∧ cnC u v (c v) = 0 ∧ cn u v = cnC u v (-(c u + c v))) ∧
  (∀ u v : Fin n, c u = c v →
    cnC u v (c u) = 0 ∧
    cn u v = cnC u v (c u + 1) + cnC u v (c u + 2) ∧
    (cn u v : ℤ) * ((cn u v : ℤ) - 1) =
      (cnC u v (c u + 1) : ℤ) * ((cnC u v (c u + 1) : ℤ) - 1) +
      (cnC u v (c u + 2) : ℤ) * ((cnC u v (c u + 2) : ℤ) - 1) +
      2 * (cnC u v (c u + 1) : ℤ) * (cnC u v (c u + 2) : ℤ)) ∧
  (∀ m : ℕ, (∀ x y : Fin n, adj x y = decide (c x ≠ c y)) →
    (∀ a : ZMod 3, (Finset.univ.filter (fun w : Fin n => c w = a)).card = m) →
    ∀ u v : Fin n, (c u = c v → cn u v = 2 * m) ∧ (c u ≠ c v → cn u v = m))) ∧
(∀ t : ℤ, (2 * t) * (2 * t - 1) = 4 * (t * (t - 1)) + 2 * t) ∧
(∀ t : ℤ, 1 ≤ t → 4 * (t * (t - 1)) < (2 * t) * (2 * t - 1)) := by
  constructor
  · intro n adj c proper cn cnC
    let N (u v : Fin n) := Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)
    let A (u v : Fin n) (a : ZMod 3) := Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true ∧ c w = a)
    have remc : ∀ a b d : ZMod 3, a ≠ b → d ≠ a → d ≠ b → d = -(a+b) := by decide +kernel
    have ex : ∀ a d : ZMod 3, d ≠ a → d=a+1 ∨ d=a+2 := by decide +kernel
    have off : ∀ a : ZMod 3, a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by decide +kernel
    have off2 : ∀ a b : ZMod 3, a ≠ b → a ≠ -(a+b) ∧ b ≠ -(a+b) := by decide +kernel
    have zero (u v : Fin n) (a : ZMod 3) (e : c u=a ∨ c v=a) : cnC u v a = 0 := by
      change (A u v a).card = 0
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨uadj,vadj,cw⟩ := (Finset.mem_filter.mp hw).2
      rcases e with e | e
      · exact proper u w uadj (e.trans cw.symm)
      · exact proper v w vadj (e.trans cw.symm)
    have sameCount (u v : Fin n) : cn u v = cnC u v (c u+1) + cnC u v (c u+2) := by
      change (N u v).card = (A u v (c u+1)).card + (A u v (c u+2)).card
      have union : N u v = A u v (c u+1) ∪ A u v (c u+2) := by
        ext w
        simp only [N,A,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨au,av⟩
          rcases ex (c u) (c w) (proper u w au).symm with h|h
          · exact Or.inl ⟨au,av,h⟩
          · exact Or.inr ⟨au,av,h⟩
        · rintro (⟨au,av,_⟩ | ⟨au,av,_⟩) <;> exact ⟨au,av⟩
      rw [union,Finset.card_union_of_disjoint]
      apply Finset.disjoint_left.mpr
      intro w h1 h2
      exact (off (c u)).2.2 (((Finset.mem_filter.mp h1).2.2.2).symm.trans (Finset.mem_filter.mp h2).2.2.2)
    have diffCount (u v : Fin n) (hne : c u ≠ c v) : cn u v = cnC u v (-(c u+c v)) := by
      change (N u v).card = (A u v _).card
      apply congrArg Finset.card
      ext w
      simp only [N,A,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨au,av⟩
        exact ⟨au,av,remc _ _ _ hne (proper u w au).symm (proper v w av).symm⟩
      · rintro ⟨au,av,_⟩; exact ⟨au,av⟩
    refine ⟨fun u v h => ⟨zero u v _ (Or.inl rfl),zero u v _ (Or.inr rfl),diffCount u v h⟩,?_,?_⟩
    · intro u v _
      refine ⟨zero u v _ (Or.inl rfl),sameCount u v,?_⟩
      rw [sameCount u v]
      push_cast
      ring
    · intro m graph card u v
      have fiber (a : ZMod 3) (uoff : c u ≠ a) (voff : c v ≠ a) : cnC u v a = m := by
        rw [← card a]
        change (A u v a).card = _
        apply congrArg Finset.card
        ext w
        simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,graph,decide_eq_true_eq]
        constructor
        · exact fun h => h.2.2
        · intro e; exact ⟨fun h => uoff (h.trans e),fun h => voff (h.trans e),e⟩
      constructor
      · intro same
        rw [sameCount u v,fiber _ (off (c u)).1 (by rw [←same]; exact (off _).1),fiber _ (off (c u)).2.1 (by rw [←same]; exact (off _).2.1)]
        omega
      · intro diff
        rw [diffCount u v diff]
        exact fiber _ (off2 _ _ diff).1 (off2 _ _ diff).2
  constructor
  · intro t; ring
  · intro t h; nlinarith
