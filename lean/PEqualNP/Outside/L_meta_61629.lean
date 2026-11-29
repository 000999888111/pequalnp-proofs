import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61629

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_step (w : List Bool) (g : Gate) (i : Nat) :
    (step w g).getD i false =
      if i = w.length then g.op.eval (g.inputs.map fun j => w.getD j false)
      else w.getD i false := by
  unfold step
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rename_i h
    rw [if_neg (by omega), List.getD_eq_getElem?_getD]
  · rename_i h
    rw [List.getElem?_singleton]
    by_cases he : i = w.length
    · simp [he]
    · have hn : i - w.length ≠ 0 := by omega
      have hw : w[i]? = none := List.getElem?_eq_none (by omega)
      simp [he, hn, List.getD_eq_getElem?_getD, hw]

private theorem small_support (gs : List Gate) (o n : Nat)
    (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∃ S : Finset Nat, S.card ≤ gs.length + 1 ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        (gs.foldl step x).getD o false = (gs.foldl step y).getD o false := by
  induction gs generalizing n with
  | nil =>
    refine ⟨{o}, by simp, ?_⟩
    intro x y _ _ h
    exact h o (by simp)
  | cons g gs ih =>
    obtain ⟨S, hs, hS⟩ := ih (n + 1) (fun k hk => hfan k (List.mem_cons_of_mem _ hk))
    let T := if n ∈ S then S.erase n ∪ g.inputs.toFinset else S
    refine ⟨T, ?_, ?_⟩
    · dsimp [T]
      split
      · rename_i hn
        have hp := Finset.card_pos.mpr ⟨n, hn⟩
        have hf := hfan g (by simp)
        have hc := Finset.card_union_le (S.erase n) g.inputs.toFinset
        rw [Finset.card_erase_of_mem hn] at hc
        have hl := g.inputs.toFinset_card_le
        omega
      · omega
    · intro x y hx hy hT
      simp only [List.foldl_cons]
      apply hS (step x g) (step y g) (by simp [step, hx]) (by simp [step, hy])
      intro i hi
      simp only [read_step, hx, hy]
      by_cases he : i = n
      · subst i
        simp only [if_pos rfl]
        apply congrArg g.op.eval
        apply List.map_congr_left
        intro j hj
        exact hT j (by simp [T, hi, hj])
      · simp only [if_neg he]
        apply hT i
        by_cases hn : n ∈ S
        · simp [T, hn, he, hi]
        · simp [T, hn, hi]

private def table (u v : Fin 5) : Bool :=
  Nat.testBit 4260864 (5 * u.val + v.val)

private theorem read_inside : ∀ (u v : Fin 5) (i : Fin 10),
    (oneEach u v).getD i.val false = (decide (i.val = u.val) || decide (i.val = 5 + v.val)) := by
  decide +kernel

private theorem read_input (u v : Fin 5) (i : Nat) :
    (oneEach u v).getD i false = (decide (i = u.val) || decide (i = 5 + v.val)) := by
  by_cases hi : i < 10
  · exact read_inside u v ⟨i, hi⟩
  · have hlen : (oneEach u v).length = 10 := by simp [oneEach]
    have hu := u.isLt
    have hv := v.isLt
    have h₁ : i ≠ u.val := by omega
    have h₂ : i ≠ 5 + v.val := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp [h₁, h₂]

private theorem three (P : Fin 5 → Prop)
    (h : ∀ (i j : Fin 5), i.val < 3 → i ≠ j → P i ∨ P j) :
    ∃ A : Finset (Fin 5), A.card = 3 ∧ ∀ i ∈ A, P i := by
  classical
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · exact ⟨{0, 1, 2}, by decide, by simpa using And.intro h0 (And.intro h1 h2)⟩
      · have h3 := (h 2 3 (by decide) (by decide)).resolve_left h2
        exact ⟨{0, 1, 3}, by decide, by simpa using And.intro h0 (And.intro h1 h3)⟩
    · have h3 := (h 1 3 (by decide) (by decide)).resolve_left h1
      have h4 := (h 1 4 (by decide) (by decide)).resolve_left h1
      exact ⟨{0, 3, 4}, by decide, by simpa using And.intro h0 (And.intro h3 h4)⟩
  · have h1 := (h 0 1 (by decide) (by decide)).resolve_left h0
    have h2 := (h 0 2 (by decide) (by decide)).resolve_left h0
    have h3 := (h 0 3 (by decide) (by decide)).resolve_left h0
    exact ⟨{1, 2, 3}, by decide, by simpa using And.intro h1 (And.intro h2 h3)⟩

private def row : Fin 5 ↪ Nat where
  toFun i := (i.val + 2) % 5
  inj' := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change (i.val + 2) % 5 = (j.val + 2) % 5 at h
    omega

private def col : Fin 5 ↪ Nat where
  toFun i := 5 + i.val
  inj' := by
    intro i j h
    apply Fin.ext
    change 5 + i.val = 5 + j.val at h
    omega

private def matchedRow (i : Fin 5) : Fin 5 := ⟨row i, by change (i.val + 2) % 5 < 5; omega⟩

private theorem row_sep : ∀ i j : Fin 5, i.val < 3 → i ≠ j →
    table (matchedRow i) i ≠ table (matchedRow j) i := by
  decide +kernel

private theorem col_sep : ∀ i j : Fin 5, i.val < 3 → i ≠ j →
    table (matchedRow i) i ≠ table (matchedRow i) j := by
  decide +kernel

private theorem table_support (S : Finset Nat)
    (h : ∀ u v p q : Fin 5,
      (∀ i ∈ S, (oneEach u v).getD i false = (oneEach p q).getD i false) →
      table u v = table p q) : 6 ≤ S.card := by
  classical
  obtain ⟨A, hA, hrow⟩ := three (fun i => row i ∈ S) (by
    intro i j hi hj
    by_contra! hn
    apply row_sep i j hi hj
    apply h (matchedRow i) i (matchedRow j) i
    intro k hk
    have hki : k ≠ row i := fun e => hn.1 (e ▸ hk)
    have hkj : k ≠ row j := fun e => hn.2 (e ▸ hk)
    rw [read_input, read_input]
    simp [matchedRow, hki, hkj])
  obtain ⟨B, hB, hcol⟩ := three (fun i => col i ∈ S) (by
    intro i j hi hj
    by_contra! hn
    apply col_sep i j hi hj
    apply h (matchedRow i) i (matchedRow i) j
    intro k hk
    have hki : k ≠ 5 + i.val := fun e => hn.1 (show 5 + i.val ∈ S from e ▸ hk)
    have hkj : k ≠ 5 + j.val := fun e => hn.2 (show 5 + j.val ∈ S from e ▸ hk)
    rw [read_input, read_input]
    simp [hki, hkj])
  have hd : Disjoint (A.map row) (B.map col) := by
    apply Finset.disjoint_left.mpr
    intro k hk₁ hk₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk₁
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hk₂
    change 5 + j.val = (i.val + 2) % 5 at hj
    omega
  have hsub : A.map row ∪ B.map col ⊆ S := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      exact hrow i hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      exact hcol i hi
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hA, hB] at hc

end PEqualNP.Outside.L_meta_61629

theorem PEqualNP.Outside.L_meta_61629 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4260864 (5 * i.val + j.val)) C) := by
  intro ⟨C, hm, _, hs, hr⟩
  obtain ⟨S, hcard, hS⟩ := PEqualNP.Outside.L_meta_61629.small_support C.gates C.output 10
    (fun g hg => (hm g hg).2)
  have hlarge := PEqualNP.Outside.L_meta_61629.table_support S (by
    intro u v p q h
    have he := hS (PEqualNP.Represents.oneEach u v) (PEqualNP.Represents.oneEach p q)
      (by simp [PEqualNP.Represents.oneEach]) (by simp [PEqualNP.Represents.oneEach]) h
    change C.eval (PEqualNP.Represents.oneEach u v) = C.eval (PEqualNP.Represents.oneEach p q) at he
    exact (hr u v).symm.trans (he.trans (hr p q)))
  change C.gates.length ≤ 4 at hs
  omega
