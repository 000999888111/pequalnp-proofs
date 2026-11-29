import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1600

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

/-- One variable: two cells already certify that no value works. -/
lemma one_dim {E β : Type} [DecidableEq E] (D : Finset E) (AY : Option β → Prop)
    (Q : E → Option β → Prop) (name : E → β)
    (hdep : ∀ e y, y ≠ some (name e) → (Q e y ↔ Q e none))
    (hnone : AY none) (hbad : ∀ y, AY y → ∃ e ∈ D, ¬ Q e y) :
    ∃ W ⊆ D, W.card ≤ 2 ∧ ∀ y, AY y → ∃ e ∈ W, ¬ Q e y := by
  obtain ⟨e1, he1, h1⟩ := hbad none hnone
  by_cases hy : AY (some (name e1))
  · obtain ⟨e2, he2, h2⟩ := hbad _ hy
    refine ⟨{e1, e2}, ?_, Finset.card_le_two, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · intro y _
      by_cases h : y = some (name e1)
      · exact ⟨e2, by simp, h ▸ h2⟩
      · exact ⟨e1, by simp, fun q => h1 ((hdep e1 y h).1 q)⟩
  · refine ⟨{e1}, by simpa using he1, by simp, ?_⟩
    intro y hAy
    have h : y ≠ some (name e1) := fun h => hy (h ▸ hAy)
    exact ⟨e1, by simp, fun q => h1 ((hdep e1 y h).1 q)⟩

/-- Two variables with monotone cells: four cells certify that no pair works. -/
lemma two_dim {α β : Type} [DecidableEq α] [DecidableEq β]
    (D : Finset (α × β)) (AX : Option α → Prop) (AY : Option β → Prop)
    (C : α × β → Option α → Option β → Prop) (pos : α × β → Prop)
    (hx0 : AX none) (hy0 : AY none)
    (depX : ∀ e x y, x ≠ some e.1 → (C e x y ↔ C e none y))
    (depY : ∀ e x y, y ≠ some e.2 → (C e x y ↔ C e x none))
    (negX : ∀ e, ¬ pos e → ∀ x y, C e x y → C e none y)
    (negY : ∀ e, ¬ pos e → ∀ x y, C e x y → C e x none)
    (posX : ∀ e, pos e → ∀ y, C e none y → C e (some e.1) y)
    (posY : ∀ e, pos e → ∀ x, C e x none → C e x (some e.2))
    (hbad : ∀ x y, AX x → AY y → ∃ e ∈ D, ¬ C e x y) :
    ∃ W ⊆ D, W.card ≤ 4 ∧ ∀ x y, AX x → AY y → ∃ e ∈ W, ¬ C e x y := by
  classical
  by_cases hun : ∃ e ∈ D, ∀ x y, AX x → AY y → ¬ C e x y
  · obtain ⟨e, he, h⟩ := hun
    exact ⟨{e}, by simpa using he, by simp, fun x y hx hy => ⟨e, by simp, h x y hx hy⟩⟩
  have sat : ∀ e ∈ D, ∃ x y, AX x ∧ AY y ∧ C e x y := by
    intro e he
    by_contra h
    exact hun ⟨e, he, fun x y hx hy c => h ⟨x, y, hx, hy, c⟩⟩
  -- a cell that forces the first variable
  have forceX : ∀ (S : Finset (α × β)) (x0 : Option α), S ⊆ D → S.card ≤ 2 → AX x0 →
      (∀ x y, AX x → AY y → (∀ e ∈ S, C e x y) → x = x0) →
      ∃ W ⊆ D, W.card ≤ 4 ∧ ∀ x y, AX x → AY y → ∃ e ∈ W, ¬ C e x y := by
    intro S x0 hS hc hx0' hf
    obtain ⟨W, hW, hWc, hWb⟩ := one_dim D AY (fun e y => C e x0 y) Prod.snd
      (fun e y h => depY e x0 y h) hy0 (fun y hy => hbad x0 y hx0' hy)
    refine ⟨S ∪ W, Finset.union_subset hS hW,
      (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro x y hx hy
    by_cases h : ∀ e ∈ S, C e x y
    · obtain rfl := hf x y hx hy h
      obtain ⟨e, he, hn⟩ := hWb y hy
      exact ⟨e, Finset.mem_union_right _ he, hn⟩
    · simp only [not_forall] at h
      obtain ⟨e, he, hn⟩ := h
      exact ⟨e, Finset.mem_union_left _ he, hn⟩
  have forceY : ∀ (S : Finset (α × β)) (y0 : Option β), S ⊆ D → S.card ≤ 2 → AY y0 →
      (∀ x y, AX x → AY y → (∀ e ∈ S, C e x y) → y = y0) →
      ∃ W ⊆ D, W.card ≤ 4 ∧ ∀ x y, AX x → AY y → ∃ e ∈ W, ¬ C e x y := by
    intro S y0 hS hc hy0' hf
    obtain ⟨W, hW, hWc, hWb⟩ := one_dim D AX (fun e x => C e x y0) Prod.fst
      (fun e x h => depX e x y0 h) hx0 (fun x hx => hbad x y0 hx hy0')
    refine ⟨S ∪ W, Finset.union_subset hS hW,
      (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro x y hx hy
    by_cases h : ∀ e ∈ S, C e x y
    · obtain rfl := hf x y hx hy h
      obtain ⟨e, he, hn⟩ := hWb x hx
      exact ⟨e, Finset.mem_union_right _ he, hn⟩
    · simp only [not_forall] at h
      obtain ⟨e, he, hn⟩ := h
      exact ⟨e, Finset.mem_union_left _ he, hn⟩
  by_cases hFX : ∃ e ∈ D, ∃ x0, AX x0 ∧ ∀ x y, AX x → AY y → C e x y → x = x0
  · obtain ⟨e, he, x0, hx0', hf⟩ := hFX
    exact forceX {e} x0 (by simpa using he) (by simp) hx0'
      (fun x y hx hy h => hf x y hx hy (h e (by simp)))
  by_cases hFY : ∃ e ∈ D, ∃ y0, AY y0 ∧ ∀ x y, AX x → AY y → C e x y → y = y0
  · obtain ⟨e, he, y0, hy0', hf⟩ := hFY
    exact forceY {e} y0 (by simpa using he) (by simp) hy0'
      (fun x y hx hy h => hf x y hx hy (h e (by simp)))
  -- every cell failing at the empty choice is a positive edge
  have edge : ∀ e ∈ D, ¬ C e none none →
      pos e ∧ AX (some e.1) ∧ AY (some e.2) ∧
        ∀ x y, (C e x y ↔ x = some e.1 ∨ y = some e.2) := by
    intro e he h00
    have hp : pos e := by
      by_contra hp
      obtain ⟨x, y, _, _, c⟩ := sat e he
      exact h00 (negY e hp _ _ (negX e hp _ _ c))
    have hX : AX (some e.1) ∧ C e (some e.1) none := by
      by_contra h
      obtain ⟨x1, y1, hx1, hy1, c1⟩ := sat e he
      refine hFY ⟨e, he, some e.2, ?_, ?_⟩
      · by_cases hy : y1 = some e.2
        · exact hy ▸ hy1
        · have c2 := (depY e x1 y1 hy).1 c1
          by_cases hx : x1 = some e.1
          · exact absurd ⟨hx ▸ hx1, hx ▸ c2⟩ h
          · exact absurd ((depX e x1 none hx).1 c2) h00
      · intro x y hx _ c
        by_contra hy
        have c2 := (depY e x y hy).1 c
        by_cases hx' : x = some e.1
        · exact h ⟨hx' ▸ hx, hx' ▸ c2⟩
        · exact h00 ((depX e x none hx').1 c2)
    have hY : AY (some e.2) ∧ C e none (some e.2) := by
      by_contra h
      obtain ⟨x1, y1, hx1, hy1, c1⟩ := sat e he
      refine hFX ⟨e, he, some e.1, hX.1, ?_⟩
      intro x y _ hy c
      by_contra hx
      have c2 := (depX e x y hx).1 c
      by_cases hy' : y = some e.2
      · exact h ⟨hy' ▸ hy, hy' ▸ c2⟩
      · exact h00 ((depY e none y hy').1 c2)
    refine ⟨hp, hX.1, hY.1, fun x y => ⟨?_, ?_⟩⟩
    · intro c
      by_contra h
      rw [not_or] at h
      exact h00 ((depY e none y h.2).1 ((depX e x y h.1).1 c))
    · rintro (rfl | rfl)
      · by_cases hy : y = some e.2
        · subst hy
          exact posY e hp _ hX.2
        · exact (depY e _ y hy).2 hX.2
      · by_cases hx : x = some e.1
        · subst hx
          exact posX e hp _ hY.2
        · exact (depX e x _ hx).2 hY.2
  obtain ⟨e0, he0, h0⟩ := hbad none none hx0 hy0
  obtain ⟨_, hA0, hB0, hI0⟩ := edge e0 he0 h0
  by_cases hdis : ∃ e1 ∈ D, ∃ e2 ∈ D, ¬ C e1 none none ∧ ¬ C e2 none none ∧
      e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2
  · obtain ⟨e1, he1, e2, he2, h1, h2, n1, n2⟩ := hdis
    obtain ⟨_, hA1, hB1, hI1⟩ := edge e1 he1 h1
    obtain ⟨_, hA2, hB2, hI2⟩ := edge e2 he2 h2
    obtain ⟨f, hf, nf⟩ := hbad _ _ hA1 hB2
    obtain ⟨g, hg, ng⟩ := hbad _ _ hA2 hB1
    refine ⟨{e1, e2, f, g}, ?_, Finset.card_le_four, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · intro x y _ _
      by_cases c1 : C e1 x y
      swap
      · exact ⟨e1, by simp, c1⟩
      by_cases c2 : C e2 x y
      swap
      · exact ⟨e2, by simp, c2⟩
      rcases (hI1 x y).1 c1 with hx | hy
      · rcases (hI2 x y).1 c2 with hx' | hy'
        · exact absurd (Option.some.inj (hx.symm.trans hx')) n1
        · subst hx hy'
          exact ⟨f, by simp, nf⟩
      · rcases (hI2 x y).1 c2 with hx' | hy'
        · subst hy hx'
          exact ⟨g, by simp, ng⟩
        · exact absurd (Option.some.inj (hy.symm.trans hy')) n2
  by_cases hsx : ∃ e1 ∈ D, ¬ C e1 none none ∧ e1.1 = e0.1 ∧ e1.2 ≠ e0.2
  · obtain ⟨e1, he1, h1, s1, n1⟩ := hsx
    obtain ⟨_, _, _, hI1⟩ := edge e1 he1 h1
    refine forceX {e0, e1} (some e0.1) ?_ Finset.card_le_two hA0 ?_
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · intro x y _ _ h
      rcases (hI0 x y).1 (h e0 (by simp)) with hx | hy
      · exact hx
      rcases (hI1 x y).1 (h e1 (by simp)) with hx' | hy'
      · rw [hx', s1]
      · exact absurd (Option.some.inj (hy'.symm.trans hy)) n1
  by_cases hsy : ∃ e1 ∈ D, ¬ C e1 none none ∧ e1.2 = e0.2 ∧ e1.1 ≠ e0.1
  · obtain ⟨e1, he1, h1, s1, n1⟩ := hsy
    obtain ⟨_, _, _, hI1⟩ := edge e1 he1 h1
    refine forceY {e0, e1} (some e0.2) ?_ Finset.card_le_two hB0 ?_
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · intro x y _ _ h
      rcases (hI0 x y).1 (h e0 (by simp)) with hx | hy
      swap
      · exact hy
      rcases (hI1 x y).1 (h e1 (by simp)) with hx' | hy'
      · exact absurd (Option.some.inj (hx'.symm.trans hx)) n1
      · rw [hy', s1]
  have same : ∀ e ∈ D, ¬ C e none none → e.1 = e0.1 ∧ e.2 = e0.2 := by
    intro e he h
    by_cases a : e.1 = e0.1
    · refine ⟨a, ?_⟩
      by_contra b
      exact hsx ⟨e, he, h, a, b⟩
    · by_cases b : e.2 = e0.2
      · exact absurd ⟨e, he, h, b, a⟩ hsy
      · exact absurd ⟨e, he, e0, he0, h, h0, a, b⟩ hdis
  obtain ⟨f, hf, nf⟩ := hbad _ _ hA0 hy0
  obtain ⟨g, hg, ng⟩ := hbad _ _ hx0 hB0
  refine ⟨{e0, f, g}, ?_, Finset.card_le_three.trans (by omega), ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x y _ _
    by_cases c0 : C e0 x y
    swap
    · exact ⟨e0, by simp, c0⟩
    rcases (hI0 x y).1 c0 with rfl | rfl
    · refine ⟨f, by simp, fun c => nf ?_⟩
      by_cases hp : pos f
      · by_cases h00 : C f none none
        · by_cases a : some e0.1 = some f.1
          · rw [a]
            exact posX f hp _ h00
          · exact (depX f _ _ a).2 h00
        · obtain ⟨_, _, _, hI⟩ := edge f hf h00
          exact (hI _ _).2 (Or.inl (by rw [(same f hf h00).1]))
      · exact negY f hp _ _ c
    · refine ⟨g, by simp, fun c => ng ?_⟩
      by_cases hp : pos g
      · by_cases h00 : C g none none
        · by_cases b : some e0.2 = some g.2
          · rw [b]
            exact posY g hp _ h00
          · exact (depY g _ _ b).2 h00
        · obtain ⟨_, _, _, hI⟩ := edge g hg h00
          exact (hI _ _).2 (Or.inr (by rw [(same g hg h00).2]))
      · exact negX g hp _ _ c

/-- The set named by a choice: the anchor alone, or the anchor and one more name. -/
def pick {k : ℕ} (r : Fin k) : Option (Fin k) → Finset (Fin k)
  | none => {r}
  | some a => {r, a}

def bit {k : ℕ} (r i : Fin k) (x : Option (Fin k)) : Bool :=
  decide (i = r) || decide (x = some i)

lemma decide_mem_pick {k : ℕ} (r i : Fin k) (x : Option (Fin k)) :
    decide (i ∈ pick r x) = bit r i x := by
  cases x with
  | none => simp [pick, bit]
  | some a =>
    rw [Bool.eq_iff_iff]
    simp only [pick, bit, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton,
      Bool.or_eq_true, Option.some.injEq]
    exact or_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩

lemma bit_ne {k : ℕ} (r i : Fin k) (x : Option (Fin k)) (h : x ≠ some i) :
    bit r i x = bit r i none := by
  simp [bit, h]

lemma bit_mono {k : ℕ} (r i : Fin k) (x : Option (Fin k)) : bit r i none ≤ bit r i x := by
  unfold bit
  by_cases h : i = r <;> simp [h]

lemma bit_top {k : ℕ} (r i : Fin k) (x : Option (Fin k)) : bit r i x ≤ bit r i (some i) := by
  have : bit r i (some i) = true := by simp [bit]
  rw [this]
  exact Bool.le_true _

lemma eval_nil {k : ℕ} (F : Finset (Finset (Fin k))) (P : Circuit) (hP : P.gates = [])
    (i : Fin k) (hlt : P.output < F.toList.length) :
    P.eval (F.toList.map (fun A => decide (i ∈ A))) = decide (i ∈ F.toList[P.output]) := by
  unfold Circuit.eval Circuit.wires
  rw [hP, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt]
  rfl

lemma legal_nil (p o : ℕ) (h : o < p) :
    (∀ g ∈ (⟨[], o⟩ : Circuit).gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ReadsBack p ⟨[], o⟩ ∧ (⟨[], o⟩ : Circuit).output < p + (⟨[], o⟩ : Circuit).size := by
  refine ⟨by simp, ?_, by simpa [Circuit.size] using h⟩
  intro j hj
  simp at hj

lemma wire_of {k : ℕ} (F : Finset (Finset (Fin k))) (A : Finset (Fin k)) (hA : A ∈ F) :
    ∃ o, ∃ h : o < F.toList.length, F.toList[o] = A := by
  exact List.getElem_of_mem (Finset.mem_toList.2 hA)

end PEqualNP.Outside.L_lib_1600

theorem PEqualNP.Outside.L_lib_1600 :
    let inputs := fun {k : Nat} (F : Finset (Finset (Fin k))) (i : Fin k) =>
  F.toList.map (fun A => decide (i ∈ A))
let legal := fun (p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack p C ∧ C.output < p + C.size
let mono := fun {m n : Nat} (h : Fin m × Fin n → Bool → Bool → Bool) =>
  ∀ (e : Fin m × Fin n) (a a' b b' : Bool),
    a ≤ a' → b ≤ b' → h e a b ≤ h e a' b'
let fits := fun {m n : Nat} (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)) (s : Nat) =>
  ∃ P Q : PEqualNP.CircuitLowerBounds.Circuit,
    legal F.card P ∧ legal G.card Q ∧ P.size + Q.size ≤ s ∧
    P.eval (inputs F r) = true ∧ Q.eval (inputs G c) = true ∧
    ∀ e ∈ D, h e (P.eval (inputs F e.1)) (Q.eval (inputs G e.2)) = t e
let small := fun {k : Nat} (F : Finset (Finset (Fin k))) =>
  (∀ i : Fin k, {i} ∈ F) ∧ ∀ A ∈ F, A.Nonempty ∧ A.card ≤ 2
(∀ (m n : Nat) (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
    (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)),
  small F → small G → mono h → ¬ fits F G r c h t D 0 →
    ∃ W ⊆ D, W.card ≤ 4 ∧ ¬ fits F G r c h t W 0) ∧
(∀ (m n : Nat), 3 ≤ m → 3 ≤ n → ∀ (r : Fin m) (c : Fin n),
  ∃ (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
    (h : Fin m × Fin n → Bool → Bool → Bool) (t : Fin m × Fin n → Bool)
    (D : Finset (Fin m × Fin n)), small F ∧ small G ∧ mono h ∧
    D.card = 4 ∧ fits F G r c h t D 1 ∧ ¬ fits F G r c h t D 0 ∧
    ∀ e ∈ D, fits F G r c h t (D.erase e) 0) := by
  intro inputs legal mono fits small
  have key : ∀ (m n : ℕ) (F : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n)))
      (r : Fin m) (c : Fin n) (h : Fin m × Fin n → Bool → Bool → Bool)
      (t : Fin m × Fin n → Bool) (D : Finset (Fin m × Fin n)), small F → small G →
      (fits F G r c h t D 0 ↔ ∃ x y,
        PEqualNP.Outside.L_lib_1600.pick r x ∈ F ∧
        PEqualNP.Outside.L_lib_1600.pick c y ∈ G ∧
        ∀ e ∈ D, h e (PEqualNP.Outside.L_lib_1600.bit r e.1 x)
          (PEqualNP.Outside.L_lib_1600.bit c e.2 y) = t e) := by
    intro m n F G r c h t D hF hG
    have shape : ∀ (k : ℕ) (H : Finset (Finset (Fin k))), small H → ∀ (a : Fin k),
        ∀ A ∈ H, a ∈ A → ∃ x, PEqualNP.Outside.L_lib_1600.pick a x = A := by
      intro k H hH a A hA ha
      have h2 := (hH.2 A hA).2
      by_cases h1 : ∃ b ∈ A, b ≠ a
      · obtain ⟨b, hb, hne⟩ := h1
        refine ⟨some b, ?_⟩
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [PEqualNP.Outside.L_lib_1600.pick, Finset.mem_insert,
            Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · simp only [PEqualNP.Outside.L_lib_1600.pick]
          rw [Finset.card_pair hne.symm]
          exact h2
      · refine ⟨none, ?_⟩
        ext z
        simp only [PEqualNP.Outside.L_lib_1600.pick, Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ha
        · intro hz
          by_contra hne
          exact h1 ⟨z, hz, hne⟩
    have anchor : ∀ (k : ℕ) (a : Fin k) (x : Option (Fin k)),
        a ∈ PEqualNP.Outside.L_lib_1600.pick a x := by
      intro k a x
      cases x <;> simp [PEqualNP.Outside.L_lib_1600.pick]
    constructor
    · rintro ⟨P, Q, hP, hQ, hs, hr, hc, hD⟩
      have hPg : P.gates = [] := by
        apply List.eq_nil_of_length_eq_zero
        unfold PEqualNP.CircuitLowerBounds.Circuit.size at hs
        omega
      have hQg : Q.gates = [] := by
        apply List.eq_nil_of_length_eq_zero
        unfold PEqualNP.CircuitLowerBounds.Circuit.size at hs
        omega
      have hPo : P.output < F.toList.length := by
        have := hP.2.2
        simp [PEqualNP.CircuitLowerBounds.Circuit.size, hPg] at this
        simpa using this
      have hQo : Q.output < G.toList.length := by
        have := hQ.2.2
        simp [PEqualNP.CircuitLowerBounds.Circuit.size, hQg] at this
        simpa using this
      have eP : ∀ i, P.eval (inputs F i) = decide (i ∈ F.toList[P.output]) :=
        fun i => PEqualNP.Outside.L_lib_1600.eval_nil F P hPg i hPo
      have eQ : ∀ i, Q.eval (inputs G i) = decide (i ∈ G.toList[Q.output]) :=
        fun i => PEqualNP.Outside.L_lib_1600.eval_nil G Q hQg i hQo
      have mP : F.toList[P.output] ∈ F := Finset.mem_toList.1 (List.getElem_mem hPo)
      have mQ : G.toList[Q.output] ∈ G := Finset.mem_toList.1 (List.getElem_mem hQo)
      rw [eP] at hr
      rw [eQ] at hc
      obtain ⟨x, hx⟩ := shape m F hF r _ mP (of_decide_eq_true hr)
      obtain ⟨y, hy⟩ := shape n G hG c _ mQ (of_decide_eq_true hc)
      refine ⟨x, y, hx ▸ mP, hy ▸ mQ, fun e he => ?_⟩
      have := hD e he
      rw [eP, eQ, ← hx, ← hy, PEqualNP.Outside.L_lib_1600.decide_mem_pick,
        PEqualNP.Outside.L_lib_1600.decide_mem_pick] at this
      exact this
    · rintro ⟨x, y, hx, hy, hD⟩
      obtain ⟨o, ho, eo⟩ := PEqualNP.Outside.L_lib_1600.wire_of F _ hx
      obtain ⟨q, hq, eq⟩ := PEqualNP.Outside.L_lib_1600.wire_of G _ hy
      have eP : ∀ i, (⟨[], o⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (inputs F i)
          = PEqualNP.Outside.L_lib_1600.bit r i x := by
        intro i
        refine (PEqualNP.Outside.L_lib_1600.eval_nil F ⟨[], o⟩ rfl i ho).trans ?_
        simp only [eo]
        exact PEqualNP.Outside.L_lib_1600.decide_mem_pick r i x
      have eQ : ∀ i, (⟨[], q⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (inputs G i)
          = PEqualNP.Outside.L_lib_1600.bit c i y := by
        intro i
        refine (PEqualNP.Outside.L_lib_1600.eval_nil G ⟨[], q⟩ rfl i hq).trans ?_
        simp only [eq]
        exact PEqualNP.Outside.L_lib_1600.decide_mem_pick c i y
      refine ⟨⟨[], o⟩, ⟨[], q⟩,
        PEqualNP.Outside.L_lib_1600.legal_nil _ _ (by simpa using ho),
        PEqualNP.Outside.L_lib_1600.legal_nil _ _ (by simpa using hq),
        by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
      · rw [eP]
        simp [PEqualNP.Outside.L_lib_1600.bit]
      · rw [eQ]
        simp [PEqualNP.Outside.L_lib_1600.bit]
      · intro e he
        rw [eP, eQ]
        exact hD e he
  constructor
  · intro m n F G r c h t D hF hG hm hnf
    have bad : ∀ (x : Option (Fin m)) (y : Option (Fin n)),
        PEqualNP.Outside.L_lib_1600.pick r x ∈ F →
        PEqualNP.Outside.L_lib_1600.pick c y ∈ G →
        ∃ e ∈ D, ¬ h e (PEqualNP.Outside.L_lib_1600.bit r e.1 x)
          (PEqualNP.Outside.L_lib_1600.bit c e.2 y) = t e := by
      intro x y hx hy
      by_contra hcon
      apply hnf
      rw [key m n F G r c h t D hF hG]
      refine ⟨x, y, hx, hy, fun e he => ?_⟩
      by_contra hne
      exact hcon ⟨e, he, hne⟩
    have down : ∀ (e) (a a' b b' : Bool), a ≤ a' → b ≤ b' → t e = false →
        h e a' b' = t e → h e a b = t e := by
      intro e a a' b b' ha hb ht heq
      have := hm e a a' b b' ha hb
      rw [heq, ht] at this
      rw [ht]
      revert this
      cases h e a b <;> decide
    have up : ∀ (e) (a a' b b' : Bool), a ≤ a' → b ≤ b' → t e = true →
        h e a b = t e → h e a' b' = t e := by
      intro e a a' b b' ha hb ht heq
      have := hm e a a' b b' ha hb
      rw [heq, ht] at this
      rw [ht]
      revert this
      cases h e a' b' <;> decide
    have hneg : ∀ e, ¬ t e = true → t e = false := fun e he => by simpa using he
    obtain ⟨W, hW, hWc, hWb⟩ := PEqualNP.Outside.L_lib_1600.two_dim D
      (fun x => PEqualNP.Outside.L_lib_1600.pick r x ∈ F)
      (fun y => PEqualNP.Outside.L_lib_1600.pick c y ∈ G)
      (fun e x y => h e (PEqualNP.Outside.L_lib_1600.bit r e.1 x)
          (PEqualNP.Outside.L_lib_1600.bit c e.2 y) = t e)
      (fun e => t e = true) (hF.1 r) (hG.1 c)
      (fun e x y hx => by
        simp only [PEqualNP.Outside.L_lib_1600.bit_ne r e.1 x hx])
      (fun e x y hy => by
        simp only [PEqualNP.Outside.L_lib_1600.bit_ne c e.2 y hy])
      (fun e he x y => down e _ _ _ _
        (PEqualNP.Outside.L_lib_1600.bit_mono r e.1 x) le_rfl (hneg e he))
      (fun e he x y => down e _ _ _ _ le_rfl
        (PEqualNP.Outside.L_lib_1600.bit_mono c e.2 y) (hneg e he))
      (fun e he y => up e _ _ _ _
        (PEqualNP.Outside.L_lib_1600.bit_top r e.1 none) le_rfl he)
      (fun e he x => up e _ _ _ _ le_rfl
        (PEqualNP.Outside.L_lib_1600.bit_top c e.2 none) he)
      bad
    refine ⟨W, hW, hWc, fun hfit => ?_⟩
    rw [key m n F G r c h t W hF hG] at hfit
    obtain ⟨x, y, hx, hy, hall⟩ := hfit
    obtain ⟨e, he, hne⟩ := hWb x y hx hy
    exact hne (hall e he)
  · intro m n hm hn r c
    have two : ∀ (k : ℕ), 3 ≤ k → ∀ a : Fin k, ∃ a1 a2 : Fin k,
        a1 ≠ a ∧ a2 ≠ a ∧ a1 ≠ a2 := by
      intro k hk a
      have : 1 < (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a1, h1, a2, h2, h12⟩ := Finset.one_lt_card.1 this
      exact ⟨a1, a2, (Finset.mem_erase.1 h1).1, (Finset.mem_erase.1 h2).1, h12⟩
    obtain ⟨a1, a2, a1r, a2r, a12⟩ := two m hm r
    obtain ⟨b1, b2, b1c, b2c, b12⟩ := two n hn c
    let bank : (k : ℕ) → Fin k → Fin k → Fin k → Finset (Finset (Fin k)) :=
      fun k a x z => Finset.univ.image (fun i => ({i} : Finset (Fin k))) ∪ {{a, x}, {a, z}}
    have bank_small : ∀ (k : ℕ) (a x z : Fin k), x ≠ a → z ≠ a → small (bank k a x z) := by
      intro k a x z hx hz
      refine ⟨fun i => ?_, fun A hA => ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · simp only [bank, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with ⟨i, rfl⟩ | rfl | rfl
        · simp
        · exact ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩
        · exact ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩
    have bank_pick : ∀ (k : ℕ) (a x z : Fin k) (o : Option (Fin k)),
        PEqualNP.Outside.L_lib_1600.pick a o ∈ bank k a x z →
        o = none ∨ o = some a ∨ o = some x ∨ o = some z := by
      intro k a x z o ho
      cases o with
      | none => exact Or.inl rfl
      | some w =>
        right
        have hw : w ∈ PEqualNP.Outside.L_lib_1600.pick a (some w) := by
          simp [PEqualNP.Outside.L_lib_1600.pick]
        have ha : a ∈ PEqualNP.Outside.L_lib_1600.pick a (some w) := by
          simp [PEqualNP.Outside.L_lib_1600.pick]
        simp only [bank, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at ho
        rcases ho with ⟨i, hi⟩ | hi | hi
        · rw [← hi, Finset.mem_singleton] at hw ha
          exact Or.inl (by rw [hw, ha])
        · rw [hi, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [hi, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
    have m1 : ∀ (k : ℕ) (a x z : Fin k),
        PEqualNP.Outside.L_lib_1600.pick a (some x) ∈ bank k a x z := by
      intro k a x z
      simp [bank, PEqualNP.Outside.L_lib_1600.pick]
    have m2 : ∀ (k : ℕ) (a x z : Fin k),
        PEqualNP.Outside.L_lib_1600.pick a (some z) ∈ bank k a x z := by
      intro k a x z
      simp [bank, PEqualNP.Outside.L_lib_1600.pick]
    let diag : Fin m × Fin n → Prop := fun e => e = (a1, b1) ∨ e = (a2, b2)
    let h : Fin m × Fin n → Bool → Bool → Bool :=
      fun e u v => if diag e then u || v else u && v
    let t : Fin m × Fin n → Bool := fun e => decide (diag e)
    let D : Finset (Fin m × Fin n) := {(a1, b1), (a2, b2), (a1, b2), (a2, b1)}
    have hF := bank_small m r a1 a2 a1r a2r
    have hG := bank_small n c b1 b2 b1c b2c
    have d11 : diag (a1, b1) := Or.inl rfl
    have d22 : diag (a2, b2) := Or.inr rfl
    have d12 : ¬ diag (a1, b2) := by
      simp [diag, a12, b12.symm]
    have d21 : ¬ diag (a2, b1) := by
      simp [diag, a12.symm, b12]
    refine ⟨bank m r a1 a2, bank n c b1 b2, h, t, D, hF, hG, ?_, ?_, ?_, ?_, ?_⟩
    · intro e a a' b b' ha hb
      simp only [h]
      split
      · revert ha hb
        cases a <;> cases a' <;> cases b <;> cases b' <;> decide
      · revert ha hb
        cases a <;> cases a' <;> cases b <;> cases b' <;> decide
    · simp only [D]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [a12]
      · simp [a12.symm, b12.symm]
      · simp [a12, b12]
    · obtain ⟨i, hi, ei⟩ := PEqualNP.Outside.L_lib_1600.wire_of (bank m r a1 a2) _
        (m1 m r a1 a2)
      obtain ⟨j, hj, ej⟩ := PEqualNP.Outside.L_lib_1600.wire_of (bank m r a1 a2) _
        (m2 m r a1 a2)
      obtain ⟨q, hq, eq⟩ := PEqualNP.Outside.L_lib_1600.wire_of (bank n c b1 b2)
        (PEqualNP.Outside.L_lib_1600.pick c none) (hG.1 c)
      let P : PEqualNP.CircuitLowerBounds.Circuit :=
        ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [i, j]⟩], (bank m r a1 a2).card⟩
      have hlen : (bank m r a1 a2).toList.length = (bank m r a1 a2).card :=
        Finset.length_toList _
      have eP : ∀ w : Fin m, P.eval (inputs (bank m r a1 a2) w)
          = (decide (w ∈ PEqualNP.Outside.L_lib_1600.pick r (some a1)) ||
              decide (w ∈ PEqualNP.Outside.L_lib_1600.pick r (some a2))) := by
        intro w
        have g : ∀ (o : ℕ) (ho : o < (bank m r a1 a2).toList.length),
            (inputs (bank m r a1 a2) w).getD o false
              = decide (w ∈ (bank m r a1 a2).toList[o]) := by
          intro o ho
          simp only [inputs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ho]
          rfl
        have l : (inputs (bank m r a1 a2) w).length = (bank m r a1 a2).card := by
          simp only [inputs, List.length_map, hlen]
        simp only [P, PEqualNP.CircuitLowerBounds.Circuit.eval,
          PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_cons, List.foldl_nil]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
          PEqualNP.CircuitLowerBounds.GateOp.eval, List.any_cons, List.any_nil, id,
          Bool.or_false]
        rw [g i hi, g j hj, ei, ej]
      have eQ : ∀ w : Fin n, (⟨[], q⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval
          (inputs (bank n c b1 b2) w) = decide (w = c) := by
        intro w
        refine (PEqualNP.Outside.L_lib_1600.eval_nil (bank n c b1 b2) ⟨[], q⟩ rfl w hq).trans ?_
        simp only [eq]
        simp [PEqualNP.Outside.L_lib_1600.pick]
      have lP : legal (bank m r a1 a2).card P := by
        refine ⟨?_, ?_, ?_⟩
        · intro g hg
          simp only [P, List.mem_singleton] at hg
          subst hg
          exact ⟨rfl, le_rfl⟩
        · intro k hk w hw
          have hk0 : k = 0 := by
            simp only [P, List.length_singleton] at hk
            omega
          subst hk0
          change w ∈ [i, j] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · simp [P, PEqualNP.CircuitLowerBounds.Circuit.size]
      refine ⟨P, ⟨[], q⟩, lP,
        PEqualNP.Outside.L_lib_1600.legal_nil _ _ (by simpa using hq),
        by simp [P, PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
      · rw [eP]
        simp [PEqualNP.Outside.L_lib_1600.pick]
      · rw [eQ]
        simp
      · intro e he
        rw [eP, eQ]
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          simp [h, t, d11, d22, d12, d21, PEqualNP.Outside.L_lib_1600.pick, b1c, b2c]
    · intro hfit
      rw [key m n _ _ r c h t D hF hG] at hfit
      obtain ⟨x, y, hx, hy, hall⟩ := hfit
      have h11 := hall (a1, b1) (by simp [D])
      have h22 := hall (a2, b2) (by simp [D])
      have h12 := hall (a1, b2) (by simp [D])
      have h21 := hall (a2, b1) (by simp [D])
      simp only [h, t, if_pos d11, if_pos d22, if_neg d12, if_neg d21,
        decide_eq_true d11, decide_eq_true d22, decide_eq_false d12, decide_eq_false d21,
        PEqualNP.Outside.L_lib_1600.bit, decide_eq_false a1r, decide_eq_false a2r,
        decide_eq_false b1c, decide_eq_false b2c, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not] at h11 h22 h12 h21
      rcases h11 with rfl | rfl
      · rcases h22 with h' | rfl
        · exact a12 (Option.some.inj h')
        · exact h12 rfl rfl
      · rcases h22 with rfl | h'
        · exact h21 rfl rfl
        · exact b12 (Option.some.inj h')
    · intro e he
      rw [key m n _ _ r c h t _ hF hG]
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
      have fin : ∀ (x : Fin m) (y : Fin n),
          PEqualNP.Outside.L_lib_1600.pick r (some x) ∈ bank m r a1 a2 →
          PEqualNP.Outside.L_lib_1600.pick c (some y) ∈ bank n c b1 b2 →
          (∀ f ∈ D, f ≠ e → h f (PEqualNP.Outside.L_lib_1600.bit r f.1 (some x))
            (PEqualNP.Outside.L_lib_1600.bit c f.2 (some y)) = t f) →
          ∃ x y, PEqualNP.Outside.L_lib_1600.pick r x ∈ bank m r a1 a2 ∧
            PEqualNP.Outside.L_lib_1600.pick c y ∈ bank n c b1 b2 ∧
            ∀ f ∈ D.erase e, h f (PEqualNP.Outside.L_lib_1600.bit r f.1 x)
              (PEqualNP.Outside.L_lib_1600.bit c f.2 y) = t f := by
        intro x y hx hy H
        exact ⟨some x, some y, hx, hy, fun f hf =>
          H f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf)⟩
      rcases he with rfl | rfl | rfl | rfl
      · refine fin a2 b2 (m2 _ _ _ _) (m2 _ _ _ _) (fun f hf hne => ?_)
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        all_goals
          simp [h, t, d11, d22, d12, d21, PEqualNP.Outside.L_lib_1600.bit, a1r, a2r, b1c, b2c,
            a12, a12.symm, b12, b12.symm]
      · refine fin a1 b1 (m1 _ _ _ _) (m1 _ _ _ _) (fun f hf hne => ?_)
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        rotate_left
        · exact absurd rfl hne
        all_goals
          simp [h, t, d11, d22, d12, d21, PEqualNP.Outside.L_lib_1600.bit, a1r, a2r, b1c, b2c,
            a12, a12.symm, b12, b12.symm]
      · refine fin a1 b2 (m1 _ _ _ _) (m2 _ _ _ _) (fun f hf hne => ?_)
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        rotate_left 2
        · exact absurd rfl hne
        all_goals
          simp [h, t, d11, d22, d12, d21, PEqualNP.Outside.L_lib_1600.bit, a1r, a2r, b1c, b2c,
            a12, a12.symm, b12, b12.symm]
      · refine fin a2 b1 (m2 _ _ _ _) (m1 _ _ _ _) (fun f hf hne => ?_)
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        rotate_left 3
        · exact absurd rfl hne
        all_goals
          simp [h, t, d11, d22, d12, d21, PEqualNP.Outside.L_lib_1600.bit, a1r, a2r, b1c, b2c,
            a12, a12.symm, b12, b12.symm]
