import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18769_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        (26 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (26 : ℕ)) →
        (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) →
        (∃ (x5 : Fin x1.gates.length), (x1.gates.get x5).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (59 : ℕ) ≤ x1.size)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit),
        (26 : ℕ) ≤ x1.output ∧ x1.output + (1 : ℕ) = (26 : ℕ) + x1.size →
        PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (26 : ℕ)) →
        (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) →
        (∃ (x5 : Fin x1.gates.length), (x1.gates.get x5).op = PEqualNP.CircuitLowerBounds.GateOp.and) →
        (59 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), (26 : ℕ) ≤ x1.output → PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 → (∀ (x4 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true) → (∃ (x5 : Fin x1.gates.length), (x1.gates.get x5).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (59 : ℕ) ≤ x1.size := by
  intro C hOutGe hAO2 hSpec _
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rfl
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (26 : ℕ)) => true)) = true :=
    (hSpec (fun _ => true)).mpr ⟨(1 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), Or.inl rfl, by decide, rfl, rfl⟩
  have hOutLt : C.output < (26 : ℕ) + C.size := by
    by_contra hge
    have hge : (26 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).length = (26 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (26 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  let k : ℕ := C.output - (26 : ℕ) + (1 : ℕ)
  have hkLe : k ≤ C.gates.length := by
    change C.output < (26 : ℕ) + C.gates.length at hOutLt
    dsimp only [k]
    omega
  let C' : PEqualNP.CircuitLowerBounds.Circuit := { gates := C.gates.take k, output := C.output }
  have hC'Len : C'.gates.length = k := by
    change (C.gates.take k).length = k
    rw [List.length_take]
    exact Nat.min_eq_left hkLe
  have hC'SzLe : C'.size ≤ C.size := by
    change C'.gates.length ≤ C.gates.length
    rw [hC'Len]
    exact hkLe
  have hC'AO2 : PEqualNP.TopForm.IsAO2 (26 : ℕ) C' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact hAO2.1 g (List.mem_of_mem_take hg)
    · intro j hj i hi
      have hjk : j < k := by rw [hC'Len] at hj; exact hj
      have hjC : j < C.gates.length := Nat.lt_of_lt_of_le hjk hkLe
      have hgaEq : PEqualNP.MetaComplexity.NestedCover.gateAt C' j = PEqualNP.MetaComplexity.NestedCover.gateAt C j := by
        change (C.gates.take k).getD j _ = C.gates.getD j _
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hjC, List.getElem_take]
      rw [hgaEq] at hi
      exact hAO2.2.1 j hjC i hi
    · intro g hg
      exact hAO2.2.2 g (List.mem_of_mem_take hg)
  have hC'Eval : ∀ (f : Fin (26 : ℕ) → Bool), C'.eval (List.ofFn f) = C.eval (List.ofFn f) := by
    intro f
    change ((C.gates.take k).foldl step (List.ofFn f)).getD C.output false =
      (C.gates.foldl step (List.ofFn f)).getD C.output false
    have hl : ((C.gates.take k).foldl step (List.ofFn f)).length = (26 : ℕ) + k := by
      rw [hLen, List.length_ofFn, List.length_take, Nat.min_eq_left hkLe]
    have hR : C.gates.foldl step (List.ofFn f) =
        (C.gates.drop k).foldl step ((C.gates.take k).foldl step (List.ofFn f)) := by
      rw [← List.foldl_append, List.take_append_drop]
    rw [hR]
    exact (hPref (C.gates.drop k) ((C.gates.take k).foldl step (List.ofFn f)) C.output (by rw [hl]; dsimp only [k]; omega)).symm
  have hC'Spec : ∀ (x4 : Fin (26 : ℕ) → Bool), C'.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 (Fin.castAdd (13 : ℕ) x5) = Bool.true ∧ x4 (Fin.natAdd (13 : ℕ) x6) = Bool.true := by
    intro f
    rw [hC'Eval f]
    exact hSpec f
  have hOrInv : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (∀ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
      ∀ (s0 s1 s2 : List Bool),
        s0.length = s1.length →
        s0.length = s2.length →
        (∀ i : ℕ, s0.getD i false = true → s1.getD i false = true ∨ s2.getD i false = true) →
        ∀ i : ℕ, (gs.foldl step s0).getD i false = true →
          (gs.foldl step s1).getD i false = true ∨ (gs.foldl step s2).getD i false = true := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ s0 s1 s2 _ _ hInit i hi
      exact hInit i hi
    | append_singleton gs g ih =>
      intro hAllOr s0 s1 s2 hl01 hl02 hInit i hi
      have hgsOr : ∀ g' ∈ gs, g'.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
        fun g' hg' => hAllOr g' (List.mem_append_left [g] hg')
      have hgOr : g.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
        hAllOr g (List.mem_append_right gs (List.mem_singleton_self g))
      have hPrev := ih hgsOr s0 s1 s2 hl01 hl02 hInit
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hi ⊢
      let w0 := gs.foldl step s0
      let w1 := gs.foldl step s1
      let w2 := gs.foldl step s2
      have hLw0 : w0.length = s0.length + gs.length := hLen gs s0
      have hLw1 : w1.length = s1.length + gs.length := hLen gs s1
      have hLw2 : w2.length = s2.length + gs.length := hLen gs s2
      by_cases hlt : i < w0.length
      · change (w0 ++ [_]).getD i false = true at hi
        rw [List.getD_append _ _ _ _ hlt] at hi
        rcases hPrev i hi with h1 | h2
        · left
          change (w1 ++ [_]).getD i false = true
          rw [List.getD_append _ _ _ _ (by omega)]
          exact h1
        · right
          change (w2 ++ [_]).getD i false = true
          rw [List.getD_append _ _ _ _ (by omega)]
          exact h2
      · by_cases heq : i = w0.length
        · change (w0 ++ [g.op.eval (g.inputs.map fun j => w0.getD j false)]).getD i false = true at hi
          rw [List.getD_append_right _ _ _ _ (by omega), heq, Nat.sub_self] at hi
          change g.op.eval (g.inputs.map fun j => w0.getD j false) = true at hi
          rw [hgOr] at hi
          change (g.inputs.map fun j => w0.getD j false).any id = true at hi
          rcases List.any_eq_true.mp hi with ⟨b, hbMem, hbId⟩
          rcases List.mem_map.mp hbMem with ⟨j, hjIn, hjEq⟩
          have hjTrue : w0.getD j false = true := hjEq.trans hbId
          rcases hPrev j hjTrue with h1 | h2
          · left
            change (w1 ++ [g.op.eval (g.inputs.map fun j => w1.getD j false)]).getD i false = true
            rw [List.getD_append_right _ _ _ _ (by omega)]
            have hsub1 : i - w1.length = 0 := by omega
            rw [hsub1]
            change g.op.eval (g.inputs.map fun j => w1.getD j false) = true
            rw [hgOr]
            change (g.inputs.map fun j => w1.getD j false).any id = true
            exact List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨j, hjIn, h1⟩, rfl⟩
          · right
            change (w2 ++ [g.op.eval (g.inputs.map fun j => w2.getD j false)]).getD i false = true
            rw [List.getD_append_right _ _ _ _ (by omega)]
            have hsub2 : i - w2.length = 0 := by omega
            rw [hsub2]
            change g.op.eval (g.inputs.map fun j => w2.getD j false) = true
            rw [hgOr]
            change (g.inputs.map fun j => w2.getD j false).any id = true
            exact List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨j, hjIn, h2⟩, rfl⟩
        · change (w0 ++ [_]).getD i false = true at hi
          have hOutRng : (w0 ++ [g.op.eval (g.inputs.map fun j => w0.getD j false)]).length ≤ i := by
            rw [List.length_append, List.length_singleton]
            omega
          rw [List.getD_eq_default _ _ hOutRng] at hi
          exact Bool.noConfusion hi
  have hC'HasAnd : ∃ (x5 : Fin C'.gates.length), (C'.gates.get x5).op = PEqualNP.CircuitLowerBounds.GateOp.and := by
    by_contra hNoAnd
    have hAllOr : ∀ g ∈ C'.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
      intro g hg
      rcases hC'AO2.1 g hg with hAnd | hOr
      · rcases List.mem_iff_get.mp hg with ⟨idx, hidx⟩
        rw [← hidx] at hAnd
        exact False.elim (hNoAnd ⟨idx, hAnd⟩)
      · exact hOr
    let f14 : Fin (26 : ℕ) → Bool := fun i => decide (i.val = (1 : ℕ) ∨ i.val = (14 : ℕ))
    let e1 : Fin (26 : ℕ) → Bool := fun i => decide (i.val = (1 : ℕ))
    let e14 : Fin (26 : ℕ) → Bool := fun i => decide (i.val = (14 : ℕ))
    have hInit : ∀ i : ℕ, (List.ofFn f14).getD i false = true →
        (List.ofFn e1).getD i false = true ∨ (List.ofFn e14).getD i false = true := by
      intro i hi
      by_cases hlt : i < (26 : ℕ)
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some] at hi ⊢
        rcases of_decide_eq_true hi with h1 | h14
        · exact Or.inl (decide_eq_true h1)
        · exact Or.inr (decide_eq_true h14)
      · rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)] at hi
        exact Bool.noConfusion hi
    have hf14True : C'.eval (List.ofFn f14) = true :=
      (hC'Spec f14).mpr ⟨(1 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), Or.inl rfl, by decide, by decide, by decide⟩
    have hOrRes := hOrInv C'.gates hAllOr (List.ofFn f14) (List.ofFn e1) (List.ofFn e14)
      (by rw [List.length_ofFn, List.length_ofFn]) (by rw [List.length_ofFn, List.length_ofFn]) hInit C'.output hf14True
    rcases hOrRes with he1 | he14
    · rcases (hC'Spec e1).mp he1 with ⟨_, x6, _, _, _, hx6⟩
      have hval : (13 : ℕ) + x6.val = (1 : ℕ) := of_decide_eq_true hx6
      omega
    · rcases (hC'Spec e14).mp he14 with ⟨x5, _, _, _, hx5, _⟩
      have hval : x5.val = (14 : ℕ) := of_decide_eq_true hx5
      have hx5lt : x5.val < (13 : ℕ) := x5.isLt
      omega
  have hC'OutEq : C'.output + (1 : ℕ) = (26 : ℕ) + C'.size := by
    change C.output + (1 : ℕ) = (26 : ℕ) + C'.gates.length
    rw [hC'Len]
    dsimp only [k]
    omega
  have hkLt' : C'.output - (26 : ℕ) < C'.gates.length := by
    rw [hC'Len]
    dsimp only [C', k]
    omega
  have hgaOut' : PEqualNP.MetaComplexity.NestedCover.gateAt C' (C'.output - (26 : ℕ)) = C'.gates[C'.output - (26 : ℕ)]'hkLt' :=
    List.getD_eq_getElem _ _ hkLt'
  have h59' : (59 : ℕ) ≤ C'.size := by
    rcases hC'AO2.1 (C'.gates[C'.output - (26 : ℕ)]'hkLt') (List.getElem_mem hkLt') with hAnd | hOr
    · exact hOutAnd C' ⟨hOutGe, hC'OutEq⟩ hC'AO2 ⟨hkLt', by rw [hgaOut']; exact hAnd⟩ hC'Spec hC'HasAnd
    · exact hOutOr C' ⟨hOutGe, hC'OutEq⟩ hC'AO2 ⟨hkLt', by rw [hgaOut']; exact hOr⟩ hC'Spec hC'HasAnd
  exact Nat.le_trans h59' hC'SzLe
