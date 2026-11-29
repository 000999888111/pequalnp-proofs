import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17653_3
    (hGate7And :
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : PEqualNP.CircuitLowerBounds.Gate) (a7 b7 : ℕ) (p l : Fin (13 : ℕ)),
        x5.size ≤ (60 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →
        (x6.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x6.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        x6.inputs.length ≤ (2 : ℕ) →
        a7 < (26 : ℕ) + x5.size →
        b7 < (26 : ℕ) + x5.size →
        (13 : ℕ) * ↑p + ↑l ∈ [(4 : ℕ), (13 : ℕ), (14 : ℕ), (27 : ℕ)] →
        have wv : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool :=
          fun (X Y : Finset (Fin (13 : ℕ))) (w : ℕ) => (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD w Bool.false;
        have g6 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → Bool :=
          fun (X Y : Finset (Fin (13 : ℕ))) => x6.op.eval (List.map (wv X Y) x6.inputs);
        (∀ (u v : Fin (13 : ℕ)), u ∈ PEqualNP.HeptadCover.singerLines3 v → g6 {u} {v} = Bool.true ∨ (wv {u} {v} a7 = Bool.true ∧ wv {u} {v} b7 = Bool.true)) →
        (∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q → g6 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) = Bool.false ∧ (wv Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) a7 = Bool.false ∨ wv Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) b7 = Bool.false)) →
        g6 {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} = Bool.true →
        wv {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} a7 = Bool.false →
        g6 {p} {l} = Bool.false →
        wv {p} {l} a7 = Bool.true →
        wv {p} {l} b7 = Bool.true →
        False)
    (hGate7Or :
      ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : PEqualNP.CircuitLowerBounds.Gate) (a7 b7 : ℕ) (p l : Fin (13 : ℕ)),
        x5.size ≤ (60 : ℕ) →
        PEqualNP.MetaComplexity.Monotone2 x5 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →
        (x6.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x6.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
        x6.inputs.length ≤ (2 : ℕ) →
        (26 : ℕ) ≤ a7 →
        a7 < (26 : ℕ) + x5.size →
        (26 : ℕ) ≤ b7 →
        (13 : ℕ) * ↑p + ↑l ∈ [(4 : ℕ), (13 : ℕ), (14 : ℕ), (27 : ℕ)] →
        have wv : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → ℕ → Bool :=
          fun (X Y : Finset (Fin (13 : ℕ))) (w : ℕ) => (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD w Bool.false;
        have g6 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → Bool :=
          fun (X Y : Finset (Fin (13 : ℕ))) => x6.op.eval (List.map (wv X Y) x6.inputs);
        (∀ (u v : Fin (13 : ℕ)), u ∈ PEqualNP.HeptadCover.singerLines3 v → g6 {u} {v} = Bool.true ∨ wv {u} {v} a7 = Bool.true ∨ wv {u} {v} b7 = Bool.true) →
        (∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q → g6 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) = Bool.false ∧ wv Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) a7 = Bool.false ∧ wv Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q) b7 = Bool.false) →
        g6 {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} = Bool.true →
        wv {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} a7 = Bool.false →
        wv {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))} b7 = Bool.false →
        g6 {p} {l} = Bool.false →
        wv {p} {l} a7 = Bool.true →
        False) :
    have x1 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → Fin ((13 : ℕ) + (13 : ℕ)) → Bool := fun (x1 x2 : Finset (Fin (13 : ℕ))) => Fin.append (fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ x1)) fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ x2); have x2 : ((Fin (26 : ℕ) → Bool) → Bool × Bool) → Prop := fun (x2 : (Fin (26 : ℕ) → Bool) → Bool × Bool) => (∀ (x3 x4 : Fin (13 : ℕ)), x3 ∈ PEqualNP.HeptadCover.singerLines3 x4 → x2 (x1 {x3} {x4}) ≠ (Bool.false, Bool.false)) ∧ ∀ (x3 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x3 → x2 (x1 x3 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x3)) = (Bool.false, Bool.false); have x3 : ((Fin (26 : ℕ) → Bool) → Bool × Bool) → Prop := fun (x3 : (Fin (26 : ℕ) → Bool) → Bool × Bool) => x3 (x1 {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = (Bool.true, Bool.false) ∧ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), (13 : ℕ) * ↑x4 + ↑x5 ∈ [(4 : ℕ), (13 : ℕ), (14 : ℕ), (27 : ℕ)] ∧ x3 (x1 {x4} {x5}) = (Bool.false, Bool.true); have x4 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Gate → (Fin (26 : ℕ) → Bool) → Bool := fun (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : PEqualNP.CircuitLowerBounds.Gate) (x6 : Fin (26 : ℕ) → Bool) => x5.op.eval (List.map (fun (x7 : ℕ) => (x4.wires (List.ofFn x6)).getD x7 Bool.false) x5.inputs); ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : PEqualNP.CircuitLowerBounds.Gate),   x5.size ≤ (60 : ℕ) →     PEqualNP.MetaComplexity.Monotone2 x5 →       PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x5 →         PEqualNP.MetaComplexity.Monotone2 { gates := [x6, x7], output := (0 : ℕ) : PEqualNP.CircuitLowerBounds.Circuit } →           have x12 : (Fin (26 : ℕ) → Bool) → Bool × Bool := fun (x12 : Fin (26 : ℕ) → Bool) => (x4 x5 x6 x12, x4 x5 x7 x12);           x2 x12 → ¬x3 x12 := by
  intro x1 x2 x3 x4 x5 x6 x7 hSz hM5 hRB5 hM67 x12 hx2 hx3
  have h6M : (x6.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x6.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ x6.inputs.length ≤ (2 : ℕ) :=
    hM67 x6 (List.mem_cons.mpr (Or.inl rfl))
  have h7M : (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x7.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ x7.inputs.length ≤ (2 : ℕ) :=
    hM67 x7 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  rcases hx2 with ⟨hPos, hQuad⟩
  rcases hx3 with ⟨h00, p, l, hplMem, hplVal⟩
  have hOfFn : ∀ (X Y : Finset (Fin (13 : ℕ))), List.ofFn (x1 X Y) = PEqualNP.GenericRejection.incidenceInput X Y := by
    intro X Y
    apply List.ext_getElem
    · change (List.ofFn (x1 X Y)).length = (List.ofFn (fun a : Fin (13 : ℕ) => decide (a ∈ X)) ++ List.ofFn (fun b : Fin (13 : ℕ) => decide (b ∈ Y))).length
      rw [List.length_ofFn, List.length_append, List.length_ofFn, List.length_ofFn]
    · intro i hi1 hi2
      have hi26 : i < (13 : ℕ) + (13 : ℕ) := by rw [List.length_ofFn] at hi1; exact hi1
      have hLHS : (List.ofFn (x1 X Y))[i]'hi1 = Fin.append (fun a : Fin (13 : ℕ) => decide (a ∈ X)) (fun b : Fin (13 : ℕ) => decide (b ∈ Y)) ⟨i, hi26⟩ :=
        List.getElem_ofFn hi1
      have hi2' : i < (List.ofFn (fun a : Fin (13 : ℕ) => decide (a ∈ X)) ++ List.ofFn (fun b : Fin (13 : ℕ) => decide (b ∈ Y))).length := hi2
      have hRHS : (PEqualNP.GenericRejection.incidenceInput X Y)[i]'hi2 =
          (List.ofFn (fun a : Fin (13 : ℕ) => decide (a ∈ X)) ++ List.ofFn (fun b : Fin (13 : ℕ) => decide (b ∈ Y)))[i]'hi2' := rfl
      rw [hLHS, hRHS, List.getElem_append]
      split_ifs with hi
      · rw [List.getElem_ofFn]
        have hi13 : i < (13 : ℕ) := by rw [List.length_ofFn] at hi; exact hi
        have hCast : (⟨i, hi26⟩ : Fin ((13 : ℕ) + (13 : ℕ))) = Fin.castAdd (13 : ℕ) ⟨i, hi13⟩ := rfl
        rw [hCast, Fin.append_left]
      · rw [List.getElem_ofFn]
        have hLenX : (List.ofFn (fun a : Fin (13 : ℕ) => decide (a ∈ X))).length = (13 : ℕ) := List.length_ofFn
        have hiGe : (13 : ℕ) ≤ i := by omega
        have hCast : (⟨i, hi26⟩ : Fin ((13 : ℕ) + (13 : ℕ))) = Fin.natAdd (13 : ℕ) ⟨i - (13 : ℕ), by omega⟩ := by
          apply Fin.ext
          change i = (13 : ℕ) + (i - (13 : ℕ))
          omega
        rw [hCast, Fin.append_right]
        simp only [hLenX]
  have hWiresInfo : ∀ (inp : List Bool) (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]) inp).length = inp.length + gs.length ∧
      ∀ (k : ℕ), k < inp.length →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]) inp).getD k Bool.false = inp.getD k Bool.false := by
    intro inp gs
    induction gs using List.reverseRecOn with
    | nil =>
      refine ⟨by rw [List.foldl_nil, List.length_nil, Nat.add_zero], fun k _ => by rw [List.foldl_nil]⟩
    | append_singleton gs g ih =>
      rcases ih with ⟨ihLen, ihGet⟩
      have hStep : (gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]) inp =
          (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]) inp) ++
          [g.op.eval (g.inputs.map fun i => (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]) inp).getD i Bool.false)] := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      refine ⟨by rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, ihLen]; omega, ?_⟩
      intro k hk
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ihGet k hk
  have hIncLen : ∀ (X Y : Finset (Fin (13 : ℕ))), (PEqualNP.GenericRejection.incidenceInput X Y).length = (26 : ℕ) := by
    intro X Y
    change (List.ofFn (fun a : Fin (13 : ℕ) => decide (a ∈ X)) ++ List.ofFn (fun b : Fin (13 : ℕ) => decide (b ∈ Y))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hWireLt : ∀ (X Y : Finset (Fin (13 : ℕ))) (w : ℕ),
      (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD w Bool.false = Bool.true → w < (26 : ℕ) + x5.size := by
    intro X Y w hw
    by_contra hGe
    have hLen : (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).length = (26 : ℕ) + x5.size := by
      have := (hWiresInfo (PEqualNP.GenericRejection.incidenceInput X Y) x5.gates).1
      rw [hIncLen X Y] at this
      exact this
    have hDef : (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD w Bool.false = Bool.false :=
      List.getD_eq_default _ _ (by omega)
    rw [hDef] at hw
    exact Bool.noConfusion hw
  have hQuadGe26 : ∀ (w : ℕ),
      (∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q →
        (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD w Bool.false = Bool.false) →
      (26 : ℕ) ≤ w := by
    intro w hQF
    by_contra hLt
    have hQp : ∀ (a : Fin (13 : ℕ)),
        PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 {a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))} ∧
        a ∈ ({a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))} : Finset (Fin (13 : ℕ))) := by decide
    have hQl : ∀ (b : Fin (13 : ℕ)),
        PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))} ∧
        b ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))} := by decide
    by_cases hw13 : w < (13 : ℕ)
    · let a : Fin (13 : ℕ) := ⟨w, hw13⟩
      let Q : Finset (Fin (13 : ℕ)) := {a, a + (1 : Fin (13 : ℕ)), a + (2 : Fin (13 : ℕ)), a + (5 : Fin (13 : ℕ))}
      have hQ := hQp a
      have h0 := hQF Q hQ.1
      have hPref := (hWiresInfo (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)) x5.gates).2 w (by rw [hIncLen]; omega)
      have hGet : (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).getD w Bool.false = Bool.true := by
        change (List.ofFn (fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn (fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD w Bool.false = Bool.true
        rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hw13), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hw13), List.getElem_ofFn]
        exact decide_eq_true hQ.2
      change (x5.gates.foldl (fun wr g => wr ++ [g.op.eval (g.inputs.map fun i => wr.getD i Bool.false)]) (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD w Bool.false = Bool.false at h0
      rw [hPref, hGet] at h0
      exact Bool.noConfusion h0
    · let b : Fin (13 : ℕ) := ⟨w - (13 : ℕ), by omega⟩
      let Q : Finset (Fin (13 : ℕ)) := {b + (10 : Fin (13 : ℕ)), b + (11 : Fin (13 : ℕ)), b + (12 : Fin (13 : ℕ)), b + (2 : Fin (13 : ℕ))}
      have hQ := hQl b
      have h0 := hQF Q hQ.1
      have hPref := (hWiresInfo (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)) x5.gates).2 w (by rw [hIncLen]; omega)
      have hGet : (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)).getD w Bool.false = Bool.true := by
        change (List.ofFn (fun c : Fin (13 : ℕ) => decide (c ∈ Q)) ++ List.ofFn (fun d : Fin (13 : ℕ) => decide (d ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD w Bool.false = Bool.true
        rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
        exact decide_eq_true hQ.2
      change (x5.gates.foldl (fun wr g => wr ++ [g.op.eval (g.inputs.map fun i => wr.getD i Bool.false)]) (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD w Bool.false = Bool.false at h0
      rw [hPref, hGet] at h0
      exact Bool.noConfusion h0
  have h6Eval : ∀ (X Y : Finset (Fin (13 : ℕ))),
      x4 x5 x6 (x1 X Y) = x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD k Bool.false) x6.inputs) := by
    intro X Y
    change x6.op.eval (List.map (fun k => (x5.wires (List.ofFn (x1 X Y))).getD k Bool.false) x6.inputs) = _
    rw [hOfFn X Y]
  rcases hx7in : x7.inputs with _ | ⟨u7, _ | ⟨v7, _ | ⟨w7, rest⟩⟩⟩
  · have h00_7 : x4 x5 x7 (x1 {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))}) = Bool.false := congrArg Prod.snd h00
    have hpl_7 : x4 x5 x7 (x1 {p} {l}) = Bool.true := congrArg Prod.snd hplVal
    change x7.op.eval (List.map _ x7.inputs) = Bool.false at h00_7
    change x7.op.eval (List.map _ x7.inputs) = Bool.true at hpl_7
    rw [hx7in] at h00_7 hpl_7
    exact Bool.noConfusion (h00_7.symm.trans hpl_7)
  · have h7Eval1 : ∀ (X Y : Finset (Fin (13 : ℕ))),
        x4 x5 x7 (x1 X Y) = (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false := by
      intro X Y
      change x7.op.eval (List.map (fun k => (x5.wires (List.ofFn (x1 X Y))).getD k Bool.false) x7.inputs) = _
      rw [hx7in, hOfFn X Y]
      rcases h7M.1 with hA | hO
      · rw [hA]
        change ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false && Bool.true) = _
        rw [Bool.and_true]
      · rw [hO]
        change ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false || Bool.false) = _
        rw [Bool.or_false]
    have h00_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD k Bool.false) x6.inputs) = Bool.true := by
      rw [← h6Eval]; exact congrArg Prod.fst h00
    have h00_u : (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD u7 Bool.false = Bool.false := by
      rw [← h7Eval1]; exact congrArg Prod.snd h00
    have hpl_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD k Bool.false) x6.inputs) = Bool.false := by
      rw [← h6Eval]; exact congrArg Prod.fst hplVal
    have hpl_u : (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD u7 Bool.false = Bool.true := by
      rw [← h7Eval1]; exact congrArg Prod.snd hplVal
    have hPos1 : ∀ (u v : Fin (13 : ℕ)), u ∈ PEqualNP.HeptadCover.singerLines3 v →
        x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs) = Bool.true ∨
        (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false = Bool.true ∨
        (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false = Bool.true := by
      intro u v huv
      have hNe := hPos u v huv
      change (x4 x5 x6 (x1 {u} {v}), x4 x5 x7 (x1 {u} {v})) ≠ (Bool.false, Bool.false) at hNe
      rw [h6Eval, h7Eval1] at hNe
      cases h6b : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs)
      · right; left
        cases h7b : (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false
        · rw [h6b, h7b] at hNe; exact absurd rfl hNe
        · rfl
      · left; rfl
    have hQuad1 : ∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q →
        x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD k Bool.false) x6.inputs) = Bool.false ∧
        (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD u7 Bool.false = Bool.false ∧
        (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD u7 Bool.false = Bool.false := by
      intro Q hQ
      have hEq := hQuad Q hQ
      change (x4 x5 x6 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)), x4 x5 x7 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))) = (Bool.false, Bool.false) at hEq
      rw [h6Eval, h7Eval1] at hEq
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq, congrArg Prod.snd hEq⟩
    have huGe : (26 : ℕ) ≤ u7 := hQuadGe26 u7 (fun Q hQ => (hQuad1 Q hQ).2.1)
    exact hGate7Or x5 x6 u7 u7 p l hSz hM5 hRB5 h6M.1 h6M.2 huGe (hWireLt {p} {l} u7 hpl_u) huGe hplMem hPos1 hQuad1 h00_6 h00_u h00_u hpl_6 hpl_u
  · rcases h7M.1 with h7And | h7Or
    · have h7Eval : ∀ (X Y : Finset (Fin (13 : ℕ))),
          x4 x5 x7 (x1 X Y) = ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false && (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD v7 Bool.false) := by
        intro X Y
        change x7.op.eval (List.map (fun k => (x5.wires (List.ofFn (x1 X Y))).getD k Bool.false) x7.inputs) = _
        rw [h7And, hx7in, hOfFn X Y]
        change ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false && ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD v7 Bool.false && Bool.true)) = _
        rw [Bool.and_true]
      have h00_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD k Bool.false) x6.inputs) = Bool.true := by
        rw [← h6Eval]; exact congrArg Prod.fst h00
      have h00_7 : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD u7 Bool.false && (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD v7 Bool.false) = Bool.false := by
        rw [← h7Eval]; exact congrArg Prod.snd h00
      have hpl_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD k Bool.false) x6.inputs) = Bool.false := by
        rw [← h6Eval]; exact congrArg Prod.fst hplVal
      have hpl_7 : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD u7 Bool.false && (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD v7 Bool.false) = Bool.true := by
        rw [← h7Eval]; exact congrArg Prod.snd hplVal
      have hpl_u : (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD u7 Bool.false = Bool.true := (Bool.and_eq_true_iff.mp hpl_7).1
      have hpl_v : (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD v7 Bool.false = Bool.true := (Bool.and_eq_true_iff.mp hpl_7).2
      have huLt : u7 < (26 : ℕ) + x5.size := hWireLt {p} {l} u7 hpl_u
      have hvLt : v7 < (26 : ℕ) + x5.size := hWireLt {p} {l} v7 hpl_v
      have hPosA : ∀ (u v : Fin (13 : ℕ)), u ∈ PEqualNP.HeptadCover.singerLines3 v →
          x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs) = Bool.true ∨
          ((x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false = Bool.true ∧ (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false = Bool.true) := by
        intro u v huv
        have hNe := hPos u v huv
        change (x4 x5 x6 (x1 {u} {v}), x4 x5 x7 (x1 {u} {v})) ≠ (Bool.false, Bool.false) at hNe
        rw [h6Eval, h7Eval] at hNe
        cases h6b : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs)
        · right
          have h7t : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false && (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false) = Bool.true := by
            cases h7b : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false && (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false)
            · rw [h6b, h7b] at hNe; exact absurd rfl hNe
            · rfl
          exact Bool.and_eq_true_iff.mp h7t
        · left; rfl
      have hQuadA : ∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q →
          x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD k Bool.false) x6.inputs) = Bool.false ∧
          ((x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD u7 Bool.false = Bool.false ∨
           (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD v7 Bool.false = Bool.false) := by
        intro Q hQ
        have hEq := hQuad Q hQ
        change (x4 x5 x6 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)), x4 x5 x7 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))) = (Bool.false, Bool.false) at hEq
        rw [h6Eval, h7Eval] at hEq
        exact ⟨congrArg Prod.fst hEq, Bool.and_eq_false_iff.mp (congrArg Prod.snd hEq)⟩
      rcases Bool.and_eq_false_iff.mp h00_7 with h00_u | h00_v
      · exact hGate7And x5 x6 u7 v7 p l hSz hM5 hRB5 h6M.1 h6M.2 huLt hvLt hplMem hPosA hQuadA h00_6 h00_u hpl_6 hpl_u hpl_v
      · exact hGate7And x5 x6 v7 u7 p l hSz hM5 hRB5 h6M.1 h6M.2 hvLt huLt hplMem
          (fun u v huv => Or.elim (hPosA u v huv) Or.inl (fun h => Or.inr ⟨h.2, h.1⟩))
          (fun Q hQ => ⟨(hQuadA Q hQ).1, Or.elim (hQuadA Q hQ).2 Or.inr Or.inl⟩)
          h00_6 h00_v hpl_6 hpl_v hpl_u
    · have h7Eval : ∀ (X Y : Finset (Fin (13 : ℕ))),
          x4 x5 x7 (x1 X Y) = ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false || (x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD v7 Bool.false) := by
        intro X Y
        change x7.op.eval (List.map (fun k => (x5.wires (List.ofFn (x1 X Y))).getD k Bool.false) x7.inputs) = _
        rw [h7Or, hx7in, hOfFn X Y]
        change ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD u7 Bool.false || ((x5.wires (PEqualNP.GenericRejection.incidenceInput X Y)).getD v7 Bool.false || Bool.false)) = _
        rw [Bool.or_false]
      have h00_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD k Bool.false) x6.inputs) = Bool.true := by
        rw [← h6Eval]; exact congrArg Prod.fst h00
      have h00_7 : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD u7 Bool.false || (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD v7 Bool.false) = Bool.false := by
        rw [← h7Eval]; exact congrArg Prod.snd h00
      have h00_u : (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD u7 Bool.false = Bool.false := (Bool.or_eq_false_iff.mp h00_7).1
      have h00_v : (x5.wires (PEqualNP.GenericRejection.incidenceInput {(0 : Fin (13 : ℕ))} {(0 : Fin (13 : ℕ))})).getD v7 Bool.false = Bool.false := (Bool.or_eq_false_iff.mp h00_7).2
      have hpl_6 : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD k Bool.false) x6.inputs) = Bool.false := by
        rw [← h6Eval]; exact congrArg Prod.fst hplVal
      have hpl_7 : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD u7 Bool.false || (x5.wires (PEqualNP.GenericRejection.incidenceInput {p} {l})).getD v7 Bool.false) = Bool.true := by
        rw [← h7Eval]; exact congrArg Prod.snd hplVal
      have hPosO : ∀ (u v : Fin (13 : ℕ)), u ∈ PEqualNP.HeptadCover.singerLines3 v →
          x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs) = Bool.true ∨
          (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false = Bool.true ∨
          (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false = Bool.true := by
        intro u v huv
        have hNe := hPos u v huv
        change (x4 x5 x6 (x1 {u} {v}), x4 x5 x7 (x1 {u} {v})) ≠ (Bool.false, Bool.false) at hNe
        rw [h6Eval, h7Eval] at hNe
        cases h6b : x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD k Bool.false) x6.inputs)
        · right
          have h7t : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false || (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false) = Bool.true := by
            cases h7b : ((x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD u7 Bool.false || (x5.wires (PEqualNP.GenericRejection.incidenceInput {u} {v})).getD v7 Bool.false)
            · rw [h6b, h7b] at hNe; exact absurd rfl hNe
            · rfl
          exact Bool.or_eq_true_iff.mp h7t
        · left; rfl
      have hQuadO : ∀ (Q : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 Q →
          x6.op.eval (List.map (fun k => (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD k Bool.false) x6.inputs) = Bool.false ∧
          (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD u7 Bool.false = Bool.false ∧
          (x5.wires (PEqualNP.GenericRejection.incidenceInput Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))).getD v7 Bool.false = Bool.false := by
        intro Q hQ
        have hEq := hQuad Q hQ
        change (x4 x5 x6 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)), x4 x5 x7 (x1 Q (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q))) = (Bool.false, Bool.false) at hEq
        rw [h6Eval, h7Eval] at hEq
        have h7f := Bool.or_eq_false_iff.mp (congrArg Prod.snd hEq)
        exact ⟨congrArg Prod.fst hEq, h7f.1, h7f.2⟩
      have huGe : (26 : ℕ) ≤ u7 := hQuadGe26 u7 (fun Q hQ => (hQuadO Q hQ).2.1)
      have hvGe : (26 : ℕ) ≤ v7 := hQuadGe26 v7 (fun Q hQ => (hQuadO Q hQ).2.2)
      rcases Bool.or_eq_true_iff.mp hpl_7 with hpl_u | hpl_v
      · exact hGate7Or x5 x6 u7 v7 p l hSz hM5 hRB5 h6M.1 h6M.2 huGe (hWireLt {p} {l} u7 hpl_u) hvGe hplMem hPosO hQuadO h00_6 h00_u h00_v hpl_6 hpl_u
      · exact hGate7Or x5 x6 v7 u7 p l hSz hM5 hRB5 h6M.1 h6M.2 hvGe (hWireLt {p} {l} v7 hpl_v) huGe hplMem
          (fun u v huv => Or.elim (hPosO u v huv) Or.inl (fun h => Or.elim h (fun h1 => Or.inr (Or.inr h1)) (fun h2 => Or.inr (Or.inl h2))))
          (fun Q hQ => ⟨(hQuadO Q hQ).1, (hQuadO Q hQ).2.2, (hQuadO Q hQ).2.1⟩)
          h00_6 h00_v h00_u hpl_6 hpl_v
  · have hLenLe := h7M.2
    rw [hx7in] at hLenLe
    simp only [List.length_cons] at hLenLe
    omega
