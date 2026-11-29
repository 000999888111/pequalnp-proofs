import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18958_4
    (hFirstInter :
      have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true};
      have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true};
      ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))),
        x3.length ≤ (62 : ℕ) →
        x3.Nodup →
        (∀ x6 ∈ x3, x6 ∉ x1) →
        x2 ∉ x3 →
        (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ (Set.range fun (i : Fin (26 : ℕ)) => {f : Fin (26 : ℕ) → Bool | f i = Bool.true}) ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ (Set.range fun (i : Fin (26 : ℕ)) => {f : Fin (26 : ℕ) → Bool | f i = Bool.true}) ∨ x12 ∈ List.take x8 x3) ∧ x11 ≠ x12 ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) →
        (∃ (i j : Fin (26 : ℕ)), i < j ∧ x3[(0 : ℕ)]? = Option.some ({f : Fin (26 : ℕ) → Bool | f i = Bool.true} ∩ {f : Fin (26 : ℕ) → Bool | f j = Bool.true})) →
        ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → x9 ∩ x11 ≠ x2)
    (hFirstUnion :
      have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true};
      have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true};
      ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))),
        x3.length ≤ (62 : ℕ) →
        x3.Nodup →
        (∀ x6 ∈ x3, x6 ∉ x1) →
        x2 ∉ x3 →
        (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ (Set.range fun (i : Fin (26 : ℕ)) => {f : Fin (26 : ℕ) → Bool | f i = Bool.true}) ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ (Set.range fun (i : Fin (26 : ℕ)) => {f : Fin (26 : ℕ) → Bool | f i = Bool.true}) ∨ x12 ∈ List.take x8 x3) ∧ x11 ≠ x12 ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) →
        (∃ (i j : Fin (26 : ℕ)), i < j ∧ x3[(0 : ℕ)]? = Option.some ({f : Fin (26 : ℕ) → Bool | f i = Bool.true} ∪ {f : Fin (26 : ℕ) → Bool | f j = Bool.true})) →
        ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → x9 ∩ x11 ≠ x2) :
    have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true}; have x2 : Set (Fin (26 : ℕ) → Bool) := {x2 : Fin (26 : ℕ) → Bool | ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true}; ∀ (x3 : List (Set (Fin (26 : ℕ) → Bool))), x3.length ≤ (62 : ℕ) → x3.Nodup → (∀ x6 ∈ x3, x6 ∉ x1) → x2 ∉ x3 → (∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)), x3[x8]? = Option.some x9 → ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ x1 ∨ x11 ∈ List.take x8 x3) ∧ ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ x1 ∨ x12 ∈ List.take x8 x3) ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12)) → ∀ x9 ∈ x3, ∀ x11 ∈ x3, x9 ≠ x11 → x2 ⊆ x9 → x9 ≠ x2 → x2 ⊆ x11 → x11 ≠ x2 → x9 ∩ x11 ≠ x2 := by
  intro x1 x2 x3 hlen hnd hnotB hnotT hstep y1 hy1 y2 hy2 hne hsub1 hne1 hsub2 hne2
  let V : Set (Set (Fin (26 : ℕ) → Bool)) :=
    Set.range fun (i : Fin (26 : ℕ)) => {f : Fin (26 : ℕ) → Bool | f i = Bool.true}
  have hEmptyIn : (∅ : Set (Fin (26 : ℕ) → Bool)) ∈ x1 :=
    Set.mem_union_left _ (Set.mem_insert _ _)
  have hUnivIn : (Set.univ : Set (Fin (26 : ℕ) → Bool)) ∈ x1 :=
    Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hNotTake : ∀ (idx : ℕ) (s : Set (Fin (26 : ℕ) → Bool)),
      x3[idx]? = Option.some s → s ∉ List.take idx x3 := by
    intro idx s hs hsTake
    rcases List.getElem?_eq_some_iff.mp hs with ⟨hidxLt, hidxVal⟩
    rcases List.mem_iff_getElem?.mp hsTake with ⟨j, hjEq⟩
    rcases List.getElem?_eq_some_iff.mp hjEq with ⟨hjLtTake, hjVal⟩
    have hjLtMin : j < min idx x3.length := by
      rw [← List.length_take]
      exact hjLtTake
    have hjLt3 : j < x3.length := by omega
    have hjVal3 : x3[j]'hjLt3 = s := by
      rw [List.getElem_take] at hjVal
      exact hjVal
    have hEq : x3[j]'hjLt3 = x3[idx]'hidxLt := hjVal3.trans hidxVal.symm
    have hji : j = idx := (List.Nodup.getElem_inj_iff hnd).mp hEq
    omega
  have hMemV : ∀ (t : Set (Fin (26 : ℕ) → Bool)), t ∈ x1 → t ≠ ∅ → t ≠ Set.univ → t ∈ V := by
    intro t ht hne0 hneU
    rcases ht with h0U | hV
    · rcases h0U with h0 | hU
      · exact False.elim (hne0 h0)
      · exact False.elim (hneU hU)
    · exact hV
  have hNoBotTopLeft : ∀ (idx : ℕ) (s a b : Set (Fin (26 : ℕ) → Bool)),
      x3[idx]? = Option.some s →
      (b ∈ x1 ∨ b ∈ List.take idx x3) →
      (s = a ∩ b ∨ s = a ∪ b) →
      a ≠ ∅ ∧ a ≠ Set.univ := by
    intro idx s a b hs hb hcomb
    have hsMem : s ∈ x3 := List.mem_of_getElem? hs
    have hsNotB : s ∉ x1 := hnotB s hsMem
    have hsNotTk : s ∉ List.take idx x3 := hNotTake idx s hs
    refine ⟨?_, ?_⟩
    · intro ha0
      rw [ha0] at hcomb
      rcases hcomb with hInt | hUni
      · rw [Set.empty_inter] at hInt
        rw [hInt] at hsNotB
        exact hsNotB hEmptyIn
      · rw [Set.empty_union] at hUni
        rw [hUni] at hsNotB hsNotTk
        rcases hb with hbB | hbTk
        · exact hsNotB hbB
        · exact hsNotTk hbTk
    · intro haU
      rw [haU] at hcomb
      rcases hcomb with hInt | hUni
      · rw [Set.univ_inter] at hInt
        rw [hInt] at hsNotB hsNotTk
        rcases hb with hbB | hbTk
        · exact hsNotB hbB
        · exact hsNotTk hbTk
      · rw [Set.univ_union] at hUni
        rw [hUni] at hsNotB
        exact hsNotB hUnivIn
  have hCleanStep : ∀ (x8 : ℕ) (x9 : Set (Fin (26 : ℕ) → Bool)),
      x3[x8]? = Option.some x9 →
      ∃ (x11 : Set (Fin (26 : ℕ) → Bool)), (x11 ∈ V ∨ x11 ∈ List.take x8 x3) ∧
      ∃ (x12 : Set (Fin (26 : ℕ) → Bool)), (x12 ∈ V ∨ x12 ∈ List.take x8 x3) ∧
      x11 ≠ x12 ∧ (x9 = x11 ∩ x12 ∨ x9 = x11 ∪ x12) := by
    intro idx s hs
    rcases hstep idx s hs with ⟨a, ha, b, hb, hcomb⟩
    have haClean := hNoBotTopLeft idx s a b hs hb hcomb
    have hcombSym : s = b ∩ a ∨ s = b ∪ a := by
      rcases hcomb with hInt | hUni
      · exact Or.inl (hInt.trans (Set.inter_comm a b))
      · exact Or.inr (hUni.trans (Set.union_comm a b))
    have hbClean := hNoBotTopLeft idx s b a hs ha hcombSym
    have haV : a ∈ V ∨ a ∈ List.take idx x3 := by
      rcases ha with haB | haTk
      · exact Or.inl (hMemV a haB haClean.1 haClean.2)
      · exact Or.inr haTk
    have hbV : b ∈ V ∨ b ∈ List.take idx x3 := by
      rcases hb with hbB | hbTk
      · exact Or.inl (hMemV b hbB hbClean.1 hbClean.2)
      · exact Or.inr hbTk
    have hab : a ≠ b := by
      intro heq
      rw [heq] at hcomb
      have hsEq : s = b := by
        rcases hcomb with hInt | hUni
        · rw [Set.inter_self] at hInt; exact hInt
        · rw [Set.union_self] at hUni; exact hUni
      have hsNotB : s ∉ x1 := hnotB s (List.mem_of_getElem? hs)
      have hsNotTk : s ∉ List.take idx x3 := hNotTake idx s hs
      rw [hsEq] at hsNotB hsNotTk
      rcases hb with hbB | hbTk
      · exact hsNotB hbB
      · exact hsNotTk hbTk
    exact ⟨a, haV, b, hbV, hab, hcomb⟩
  rcases List.mem_iff_getElem?.mp hy1 with ⟨m, hm⟩
  rcases List.getElem?_eq_some_iff.mp hm with ⟨hmLt, _⟩
  have hPos : (0 : ℕ) < x3.length := by omega
  have hs0 : x3[(0 : ℕ)]? = Option.some (x3[(0 : ℕ)]'hPos) := List.getElem?_eq_getElem hPos
  rcases hCleanStep (0 : ℕ) (x3[(0 : ℕ)]'hPos) hs0 with ⟨a, haV, b, hbV, hab, hcomb0⟩
  have haInV : a ∈ V := by
    rcases haV with h | h
    · exact h
    · rw [List.take_zero] at h
      exact False.elim (List.not_mem_nil h)
  have hbInV : b ∈ V := by
    rcases hbV with h | h
    · exact h
    · rw [List.take_zero] at h
      exact False.elim (List.not_mem_nil h)
  rcases haInV with ⟨i, hi⟩
  rcases hbInV with ⟨j, hj⟩
  have hijNe : i ≠ j := by
    intro hij
    apply hab
    rw [← hi, ← hj, hij]
  rcases hcomb0 with hInt0 | hUni0
  · rw [← hi, ← hj] at hInt0
    rcases lt_or_gt_of_ne hijNe with hlt | hgt
    · exact hFirstInter x3 hlen hnd hnotB hnotT hCleanStep ⟨i, j, hlt, by rw [hs0, hInt0]⟩ y1 hy1 y2 hy2 hne hsub1 hne1 hsub2 hne2
    · exact hFirstInter x3 hlen hnd hnotB hnotT hCleanStep ⟨j, i, hgt, by rw [hs0, hInt0, Set.inter_comm]⟩ y1 hy1 y2 hy2 hne hsub1 hne1 hsub2 hne2
  · rw [← hi, ← hj] at hUni0
    rcases lt_or_gt_of_ne hijNe with hlt | hgt
    · exact hFirstUnion x3 hlen hnd hnotB hnotT hCleanStep ⟨i, j, hlt, by rw [hs0, hUni0]⟩ y1 hy1 y2 hy2 hne hsub1 hne1 hsub2 hne2
    · exact hFirstUnion x3 hlen hnd hnotB hnotT hCleanStep ⟨j, i, hgt, by rw [hs0, hUni0, Set.union_comm]⟩ y1 hy1 y2 hy2 hne hsub1 hne1 hsub2 hne2
