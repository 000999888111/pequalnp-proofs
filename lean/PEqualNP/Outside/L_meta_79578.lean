import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79578_aux

open PEqualNP.CircuitLowerBounds

private def f3937053354 (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 3937053354 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

private def witnessGates : List Gate :=
  [⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩]

private def stepReach (gates : List Gate) (S : Finset ℕ) : Finset ℕ :=
  S ∪ (S.filter (fun w => 5 ≤ w ∧ w - 5 < gates.length)).biUnion
    (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset)

private def reach (gates : List Gate) (o : ℕ) : Finset ℕ :=
  (stepReach gates)^[gates.length + 1] {o}

private lemma subset_stepReach (gates : List Gate) (S : Finset ℕ) : S ⊆ stepReach gates S :=
  Finset.subset_union_left

private lemma stepReach_mono (gates : List Gate) {S T : Finset ℕ} (h : S ⊆ T) :
    stepReach gates S ⊆ stepReach gates T := by
  intro x hx
  simp only [stepReach, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hx ⊢
  rcases hx with hx | ⟨w, ⟨hwS, hw1, hw2⟩, hxw⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨w, ⟨h hwS, hw1, hw2⟩, hxw⟩

private lemma stepReach_iter_mono (gates : List Gate) (S : Finset ℕ) :
    ∀ k, (stepReach gates)^[k] S ⊆ (stepReach gates)^[k + 1] S
  | 0 => subset_stepReach gates S
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepReach_mono gates (stepReach_iter_mono gates S k)

private lemma reach_step_closed_of_eq (gates : List Gate) (S : Finset ℕ) (k : ℕ)
    (heq : (stepReach gates)^[k + 1] S = (stepReach gates)^[k] S) :
    ∀ m, (stepReach gates)^[k + m] S = (stepReach gates)^[k] S
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', reach_step_closed_of_eq gates S k heq m]
    simpa [Function.iterate_succ_apply'] using heq

private lemma reach_closed (gates : List Gate) (o : ℕ) :
    stepReach gates (reach gates o) = reach gates o := by

  let G : ℕ → Finset ℕ := fun k =>
    ((stepReach gates)^[k] {o}).filter (fun w => 5 ≤ w ∧ w - 5 < gates.length)
  have hG_mono : ∀ k, G k ⊆ G (k + 1) := fun k =>
    Finset.filter_subset_filter _ (stepReach_iter_mono gates {o} k)
  have hG_sub : ∀ k, G k ⊆ (Finset.range gates.length).image (· + 5) := by
    intro k w hw
    simp only [G, Finset.mem_filter] at hw
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨w - 5, hw.2.2, by omega⟩
  have hG_card : ∀ k, (G k).card ≤ gates.length := fun k =>
    (Finset.card_le_card (hG_sub k)).trans (Finset.card_image_le.trans (by simp))

  have hex : ∃ k ≤ gates.length, G (k + 1) = G k := by
    by_contra hall
    push Not at hall
    have hlt : ∀ k ≤ gates.length + 1, k ≤ (G k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 : k ≤ (G k).card := ih (by omega)
        have hne : G k ≠ G (k + 1) := Ne.symm (hall k (by omega))
        have hss : G k ⊂ G (k + 1) := ssubset_iff_subset_ne.mpr ⟨hG_mono k, hne⟩
        have hlt' := Finset.card_lt_card hss
        omega
    have := hlt (gates.length + 1) (le_refl _)
    have := hG_card (gates.length + 1)
    omega
  obtain ⟨k, hk, hGk⟩ := hex
  have hfix : (stepReach gates)^[k + 2] {o} = (stepReach gates)^[k + 1] {o} := by
    rw [Function.iterate_succ_apply']
    have hGeq : G (k + 1) = G k := hGk

    have hstep_eq : stepReach gates ((stepReach gates)^[k + 1] {o}) =
        (stepReach gates)^[k + 1] {o} ∪ (G (k + 1)).biUnion
          (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset) := rfl
    rw [hstep_eq, hGeq]
    apply Finset.union_eq_left.mpr
    intro x hx
    have hmem : x ∈ stepReach gates ((stepReach gates)^[k] {o}) := Finset.mem_union_right _ hx
    simpa [Function.iterate_succ_apply'] using hmem
  have hreach_eq : reach gates o = (stepReach gates)^[k + 1] {o} := by
    unfold reach
    have : gates.length + 1 = (k + 1) + (gates.length - k) := by omega
    rw [this]
    exact reach_step_closed_of_eq gates {o} (k + 1) hfix (gates.length - k)
  rw [hreach_eq]
  simpa [Function.iterate_succ_apply'] using hfix

private lemma mem_reach_self (gates : List Gate) (o : ℕ) : o ∈ reach gates o := by
  have h : ∀ k, o ∈ (stepReach gates)^[k] {o} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact subset_stepReach gates _ ih
  exact h (gates.length + 1)

private lemma reach_input_mem {gates : List Gate} {o w i : ℕ}
    (hw : w ∈ reach gates o) (hw1 : 5 ≤ w) (hw2 : w - 5 < gates.length)
    (hi : i ∈ (gates.getD (w - 5) ⟨.and, []⟩).inputs) :
    i ∈ reach gates o := by
  rw [← reach_closed gates o]
  apply Finset.mem_union_right
  rw [Finset.mem_biUnion]
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, hw1, hw2⟩, List.mem_toFinset.mpr hi⟩

private lemma wires_len (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp only
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

private lemma wires_take_agree (gates : List Gate) (o : ℕ) (x y : Fin 5 → Bool)
    (hxy : ∀ i : Fin 5, i.val ∈ reach gates o → x i = y i) :
    ∀ k ≤ gates.length, ∀ w ∈ reach gates o, w < 5 + k →
      (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn x)).getD w false =
      (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn y)).getD w false := by
  intro k
  induction k with
  | zero =>
    intro _ w hw hlt
    simp only [List.take_zero, Circuit.wires, List.foldl_nil]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
    exact hxy ⟨w, hlt⟩ hw
  | succ k ih =>
    intro hk w hw hlt
    have hk_lt : k < gates.length := by omega
    have htake : gates.take (k + 1) = gates.take k ++ [gates[k]] := List.take_succ_eq_append_getElem hk_lt
    have hstep : ∀ z : List Bool,
        Circuit.wires ⟨gates.take (k + 1), 0⟩ z =
        Circuit.wires ⟨gates.take k, 0⟩ z ++
          [gates[k].op.eval (gates[k].inputs.map fun i => (Circuit.wires ⟨gates.take k, 0⟩ z).getD i false)] := by
      intro z
      simp only [Circuit.wires, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, hstep]
    have hlenx : (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn x)).length = 5 + k := by
      rw [wires_len, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
    have hleny : (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn y)).length = 5 + k := by
      rw [wires_len, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
    by_cases hw_lt : w < 5 + k
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenx ▸ hw_lt),
        List.getElem?_append_left (hleny ▸ hw_lt)]
      simpa only [List.getD_eq_getElem?_getD] using ih (by omega) w hw hw_lt
    · have hweq : w = 5 + k := by omega
      subst hweq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        hlenx, hleny, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      congr 1
      apply List.map_congr_left
      intro i hi
      by_cases hi_lt : i < 5 + k
      · have hi_reach : i ∈ reach gates o := by
          apply reach_input_mem hw (by omega) (by omega)
          have hgetD : gates.getD (5 + k - 5) ⟨.and, []⟩ = gates[k] := by
            rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
            rfl
          rw [hgetD]; exact hi
        exact ih (by omega) i hi_reach hi_lt
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn x)).length ≤ i by omega),
          List.getElem?_eq_none (show (Circuit.wires ⟨gates.take k, 0⟩ (List.ofFn y)).length ≤ i by omega)]

private lemma eval_agree_of_reach (gates : List Gate) (o : ℕ) (x y : Fin 5 → Bool)
    (hxy : ∀ i : Fin 5, i.val ∈ reach gates o → x i = y i) :
    Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Circuit.eval ⟨gates, o⟩ (List.ofFn y) := by
  unfold Circuit.eval
  by_cases ho : o < 5 + gates.length
  · have h := wires_take_agree gates o x y hxy gates.length (le_refl _) o (mem_reach_self gates o) ho
    simpa [Circuit.wires, List.take_length] using h
  · have hlenx : (Circuit.wires ⟨gates, o⟩ (List.ofFn x)).length = 5 + gates.length := by
      have := wires_len gates (List.ofFn x)
      simpa [Circuit.wires, List.length_ofFn] using this
    have hleny : (Circuit.wires ⟨gates, o⟩ (List.ofFn y)).length = 5 + gates.length := by
      have := wires_len gates (List.ofFn y)
      simpa [Circuit.wires, List.length_ofFn] using this
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (Circuit.wires ⟨gates, o⟩ (List.ofFn x)).length ≤ o by omega),
      List.getElem?_eq_none (show (Circuit.wires ⟨gates, o⟩ (List.ofFn y)).length ≤ o by omega)]

private lemma lower_bound_four (gates : List Gate) (o : ℕ)
    (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (hev : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f3937053354 x) :
    4 ≤ gates.length := by
  have hall_in : ∀ i : Fin 5, i.val ∈ reach gates o := by
    intro i
    by_contra hni

    have hex : ∃ x y : Fin 5 → Bool, (∀ j : Fin 5, j ≠ i → x j = y j) ∧ f3937053354 x ≠ f3937053354 y := by
      fin_cases i
      · exact ⟨fun _ => false, fun j => decide (j.val = 0), fun j hj => by fin_cases j <;> simp_all, by decide⟩
      · exact ⟨fun j => decide (j.val ≠ 0 ∧ j.val ≠ 1), fun j => decide (j.val ≠ 0), fun j hj => by fin_cases j <;> simp_all, by decide⟩
      · exact ⟨fun j => decide (j.val ≠ 0 ∧ j.val ≠ 2), fun j => decide (j.val ≠ 0), fun j hj => by fin_cases j <;> simp_all, by decide⟩
      · exact ⟨fun j => decide (j.val ≠ 0 ∧ j.val ≠ 3), fun j => decide (j.val ≠ 0), fun j hj => by fin_cases j <;> simp_all, by decide⟩
      · exact ⟨fun j => decide (j.val ≠ 0 ∧ j.val ≠ 4), fun j => decide (j.val ≠ 0), fun j hj => by fin_cases j <;> simp_all, by decide⟩
    obtain ⟨x, y, hdiff, hne⟩ := hex
    have hxy : ∀ j : Fin 5, j.val ∈ reach gates o → x j = y j := by
      intro j hj
      apply hdiff
      intro hji; subst hji; exact hni hj
    have heq := eval_agree_of_reach gates o x y hxy
    rw [hev x, hev y] at heq
    exact hne heq

  let G : Finset ℕ := (reach gates o).filter (fun w => 5 ≤ w ∧ w - 5 < gates.length)
  have hG_sub : G ⊆ (Finset.range gates.length).image (· + 5) := by
    intro w hw
    simp only [G, Finset.mem_filter] at hw
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨w - 5, hw.2.2, by omega⟩
  have hG_le : G.card ≤ gates.length :=
    (Finset.card_le_card hG_sub).trans (Finset.card_image_le.trans (by simp))

  let U : Finset ℕ := Finset.range 5 ∪ G
  have hdisj : Disjoint (Finset.range 5) G := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := Finset.mem_range.mp hw1
    have h2 := (Finset.mem_filter.mp hw2).2.1
    omega
  have hU_card : U.card = 5 + G.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range]

  have hreach_sub : reach gates o ⊆ {o} ∪ G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset) := by
    have hiter : ∀ k, (stepReach gates)^[k] {o} ⊆
        {o} ∪ G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset) := by
      intro k
      induction k with
      | zero => exact Finset.subset_union_left
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro x hx
        simp only [stepReach, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hx
        rcases hx with hx | ⟨w, ⟨hwk, hw1, hw2⟩, hxw⟩
        · exact ih hx
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]

          have hw_reach : w ∈ reach gates o := by
            have hle : ∀ m, (stepReach gates)^[k] {o} ⊆ (stepReach gates)^[k + m] {o} := by
              intro m
              induction m with
              | zero => exact Finset.Subset.refl _
              | succ m ihm =>
                exact ihm.trans (by
                  rw [← Nat.add_assoc]
                  exact stepReach_iter_mono gates {o} (k + m))
            by_cases hkm : k ≤ gates.length + 1
            · have := hle (gates.length + 1 - k)
              rw [Nat.add_sub_cancel' hkm] at this
              exact this hwk
            ·
              have hfix : ∀ m, (stepReach gates)^[gates.length + 1 + m] {o} = reach gates o := by
                intro m
                induction m with
                | zero => rfl
                | succ m ihm =>
                  rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm, reach_closed]
              have hk' : k = gates.length + 1 + (k - (gates.length + 1)) := by omega
              rw [hk', hfix] at hwk
              exact hwk
          exact ⟨w, Finset.mem_filter.mpr ⟨hw_reach, hw1, hw2⟩, hxw⟩
    exact hiter (gates.length + 1)
  have hU_sub_reach : U ⊆ reach gates o := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · exact hall_in ⟨w, Finset.mem_range.mp hw1⟩
    · exact (Finset.mem_filter.mp hw2).1
  have hcard1 : U.card ≤ 1 + (G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset)).card := by
    calc U.card ≤ ({o} ∪ G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset)).card :=
          Finset.card_le_card (hU_sub_reach.trans hreach_sub)
      _ ≤ ({o} : Finset ℕ).card + (G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset)).card :=
          Finset.card_union_le _ _
      _ = 1 + _ := by simp
  have hcard2 : (G.biUnion (fun w => ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset)).card ≤ 2 * G.card := by
    calc _ ≤ ∑ w ∈ G, ((gates.getD (w - 5) ⟨.and, []⟩).inputs).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ G, 2 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hw' := (Finset.mem_filter.mp hw).2
        have hget : gates.getD (w - 5) ⟨.and, []⟩ = gates[w - 5]'(hw'.2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw'.2]; rfl
        rw [hget]
        exact (List.toFinset_card_le _).trans (hfan _ (List.getElem_mem hw'.2))
      _ = 2 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end PEqualNP.Outside.L_meta_79578_aux

theorem PEqualNP.Outside.L_meta_79578 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3937053354 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3937053354 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates o hfan _ hev
  have hge : 4 ≤ gates.length :=
    PEqualNP.Outside.L_meta_79578_aux.lower_bound_four gates o (fun g hg => (hfan g hg).2) hev
  refine ⟨PEqualNP.Outside.L_meta_79578_aux.witnessGates, 8, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_79578_aux.witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · exact hge
  · decide
