import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17162_477
    (hForest : ∀ (n k s : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsAcyclic → (∃ i j : Fin n, G.Adj i j) →
      (∀ T : Finset (Fin n), (∀ i j : Fin n, G.Adj i j → i ∈ T ∨ j ∈ T) → k ≤ T.card) →
      PEqualNP.MetaComplexity.HasCircuitSize n
        (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) s →
      G.edgeFinset.card + k ≤ s + 1)
    (hCycle : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),
      ¬(SimpleGraph.fromRel fun (u v : Fin (x1 + x2)) =>
          ∃ e ∈ x3, u = Fin.castAdd x2 e.1 ∧ v = Fin.natAdd x1 e.2).IsAcyclic →
      have x5 : Finset (Fin x1 × Fin x2) → Finset (Fin (x1 + x2)) := fun (x5 : Finset (Fin x1 × Fin x2)) => x5.biUnion fun (x6 : Fin x1 × Fin x2) => {Fin.castAdd x2 x6.1, Fin.natAdd x1 x6.2};   ¬(x1 = (3 : ℕ) ∧ ∀ (x6 : Fin x1), ∃ (x7 : Fin x2), ∀ (x8 : Fin x1), (x8, x7) ∈ x3 ↔ x8 ≠ x6) → (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x9 = Decidable.decide (∃ x10 ∈ x3, x9 (Fin.castAdd x2 x10.1) = Bool.true ∧ x9 (Fin.natAdd x1 x10.2) = Bool.true)) → (¬∃ (x10 : Finset (Fin x1 × Fin x2)) (x11 : Finset (Fin x1 × Fin x2)) (x12 : Fin (x1 + x2)), x10.Nonempty ∧ x10 ∪ x11 = x3 ∧ Disjoint (x5 x10) (x5 x11) ∧ ∀ x13 ∈ x10, Fin.castAdd x2 x13.1 = x12 ∨ Fin.natAdd x1 x13.2 = x12) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)), (∀ x13 ∈ x3, x13.1 ∈ x11 ∨ x13.2 ∈ x12) ∧ x3.card + x11.card + x12.card ≤ x4.size + (1 : ℕ)) :
    ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   have x5 : Finset (Fin x1 × Fin x2) → Finset (Fin (x1 + x2)) := fun (x5 : Finset (Fin x1 × Fin x2)) => x5.biUnion fun (x6 : Fin x1 × Fin x2) => {Fin.castAdd x2 x6.1, Fin.natAdd x1 x6.2};   ¬(x1 = (3 : ℕ) ∧ ∀ (x6 : Fin x1), ∃ (x7 : Fin x2), ∀ (x8 : Fin x1), (x8, x7) ∈ x3 ↔ x8 ≠ x6) → (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x9 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x9 = Decidable.decide (∃ x10 ∈ x3, x9 (Fin.castAdd x2 x10.1) = Bool.true ∧ x9 (Fin.natAdd x1 x10.2) = Bool.true)) → (¬∃ (x10 : Finset (Fin x1 × Fin x2)) (x11 : Finset (Fin x1 × Fin x2)) (x12 : Fin (x1 + x2)), x10.Nonempty ∧ x10 ∪ x11 = x3 ∧ Disjoint (x5 x10) (x5 x11) ∧ ∀ x13 ∈ x10, Fin.castAdd x2 x13.1 = x12 ∨ Fin.natAdd x1 x13.2 = x12) → ∃ (x11 : Finset (Fin x1)) (x12 : Finset (Fin x2)), (∀ x13 ∈ x3, x13.1 ∈ x11 ∨ x13.2 ∈ x12) ∧ x3.card + x11.card + x12.card ≤ x4.size + (1 : ℕ) := by
  classical
  intro n m E C verts hNot3 hc4 hAO hfun hsep
  let G : SimpleGraph (Fin (n + m)) := SimpleGraph.fromRel fun (u v : Fin (n + m)) =>
    ∃ e ∈ E, u = Fin.castAdd m e.1 ∧ v = Fin.natAdd n e.2
  by_cases hac : G.IsAcyclic
  swap
  · exact hCycle n m E C hac hNot3 hc4 hAO hfun hsep
  by_cases hemp : E = ∅
  · subst hemp
    exact ⟨∅, ∅, by simp, by simp⟩
  have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
  let left : Fin n → Fin (n + m) := Fin.castAdd m
  let right : Fin m → Fin (n + m) := Fin.natAdd n
  have hsepLR : ∀ (a : Fin n) (b : Fin m), left a ≠ right b := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [left, right, Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hleftInj : Function.Injective left := by
    intro a b h
    exact Fin.ext (by simpa [left] using congrArg Fin.val h)
  have hrightInj : Function.Injective right := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [right, Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  have hsplit : ∀ u : Fin (n + m), (∃ a : Fin n, u = left a) ∨ (∃ b : Fin m, u = right b) :=
    fun u => Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) u
  have hadj : ∀ u v : Fin (n + m), G.Adj u v ↔
      ((∃ e ∈ E, u = left e.1 ∧ v = right e.2) ∨ (∃ e ∈ E, v = left e.1 ∧ u = right e.2)) := by
    intro u v
    rw [SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rcases h with ⟨e, _, h1, h2⟩ | ⟨e, _, h1, h2⟩
      · exact hsepLR e.1 e.2 (h1.symm.trans h2)
      · exact hsepLR e.1 e.2 (h1.symm.trans h2)
  have hlr : ∀ (a : Fin n) (b : Fin m), G.Adj (left a) (right b) ↔ (a, b) ∈ E := by
    intro a b
    rw [hadj]
    constructor
    · rintro (⟨⟨u, v⟩, he, h1, h2⟩ | ⟨⟨u, v⟩, _, h1, _⟩)
      · have ha : a = u := hleftInj h1
        have hb : b = v := hrightInj h2
        subst ha
        subst hb
        exact he
      · exact False.elim (hsepLR u b h1.symm)
    · intro he
      exact Or.inl ⟨(a, b), he, rfl, rfl⟩
  let enc : Fin n × Fin m → Sym2 (Fin (n + m)) := fun e => s(left e.1, right e.2)
  have hencInj : Function.Injective enc := by
    intro e1 e2 h
    change s(left e1.1, right e1.2) = s(left e2.1, right e2.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨hbad, _⟩
    · exact Prod.ext (hleftInj h1) (hrightInj h2)
    · exact False.elim (hsepLR e1.1 e2.2 hbad)
  have hedges : G.edgeFinset = E.image enc := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      constructor
      · intro hs
        have huv : G.Adj u v := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hs
        rcases (hadj u v).mp huv with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
        · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
        · exact Finset.mem_image.mpr ⟨e, he, Sym2.eq_swap⟩
      · intro hs
        rcases Finset.mem_image.mp hs with ⟨e, he, hsym⟩
        rw [← hsym]
        simpa only [enc, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
          (hlr e.1 e.2).mpr he
  have hedgeCard : G.edgeFinset.card = E.card := by
    rw [hedges, Finset.card_image_of_injective _ hencInj]
  obtain ⟨e0, he0⟩ := hEne
  have hEdge : ∃ i j : Fin (n + m), G.Adj i j := ⟨left e0.1, right e0.2, (hlr e0.1 e0.2).mpr he0⟩
  obtain ⟨S, hScov, hSmin⟩ : ∃ S : Finset (Fin (n + m)),
      (∀ i j : Fin (n + m), G.Adj i j → i ∈ S ∨ j ∈ S) ∧
        ∀ T : Finset (Fin (n + m)), (∀ i j : Fin (n + m), G.Adj i j → i ∈ T ∨ j ∈ T) →
          S.card ≤ T.card := by
    let cs := Finset.univ.filter fun T : Finset (Fin (n + m)) =>
      ∀ i j : Fin (n + m), G.Adj i j → i ∈ T ∨ j ∈ T
    have hn : cs.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ _ _ => Or.inl (Finset.mem_univ _)⟩⟩
    obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image cs Finset.card hn
    exact ⟨S, (Finset.mem_filter.mp hs).2,
      fun T hT => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
  have hb : G.edgeFinset.card + S.card ≤ C.size + 1 := by
    apply hForest (n + m) S.card C.size G hac hEdge hSmin
    refine ⟨C, ?_, le_refl _, fun x => ?_⟩
    · intro g hg
      rcases hAO.1 g hg with h | h
      · exact ⟨by simp [h], by rw [hAO.2.2 g hg]⟩
      · exact ⟨by simp [h], by rw [hAO.2.2 g hg]⟩
    · change PEqualNP.MetaComplexity.circuitFun (n + m) C x = _
      rw [hfun x]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨e, he, ha, hb⟩
        exact ⟨left e.1, right e.2, (hlr e.1 e.2).mpr he, ha, hb⟩
      · rintro ⟨u, v, huv, hu, hv⟩
        rcases (hadj u v).mp huv with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
        · exact ⟨e, he, hu, hv⟩
        · exact ⟨e, he, hv, hu⟩
  let U : Finset (Fin n) := Finset.univ.filter fun a => left a ∈ S
  let V : Finset (Fin m) := Finset.univ.filter fun b => right b ∈ S
  have hUcov : ∀ e ∈ E, e.1 ∈ U ∨ e.2 ∈ V := by
    intro e he
    rcases hScov (left e.1) (right e.2) ((hlr e.1 e.2).mpr he) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hUVeq : U.image left ∪ V.image right = S := by
    ext z
    simp only [U, V, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · intro hz
      rcases hsplit z with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, hz, rfl⟩
      · exact Or.inr ⟨b, hz, rfl⟩
  have hUVdisj : Disjoint (U.image left) (V.image right) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
    exact hsepLR a b hab.symm
  have hUVcard : U.card + V.card = S.card := by
    rw [← Finset.card_image_of_injective U hleftInj,
        ← Finset.card_image_of_injective V hrightInj,
        ← Finset.card_union_of_disjoint hUVdisj, hUVeq]
  refine ⟨U, V, hUcov, ?_⟩
  omega
