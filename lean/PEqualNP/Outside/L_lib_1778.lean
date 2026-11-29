import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1778_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

noncomputable section
open Classical

lemma foldl_wires_spec (gs : List Gate) :
    ∀ (w : List Bool),
      let res := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]) w
      res.length = w.length + gs.length ∧
      (∀ i < w.length, res.getD i false = w.getD i false) ∧
      (∀ (r : Nat) (hr : r < gs.length) (a b : Nat),
        gs[r]'hr = ⟨GateOp.or, [a, b]⟩ → a < w.length → b < w.length →
        res.getD (w.length + r) false = (w.getD a false || w.getD b false)) := by
  induction gs with
  | nil =>
    intro w
    refine ⟨by simp, fun i _ => rfl, fun r hr => by simp at hr⟩
  | cons g gs ih =>
    intro w
    dsimp only [List.foldl]
    set w' := w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]
    have hw'_len : w'.length = w.length + 1 := by simp [w']
    have hw'_lt : ∀ i < w.length, w'.getD i false = w.getD i false := by
      intro i hi
      simp only [w', List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi]
    have hw'_last : w'.getD w.length false = g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
      simp only [w', List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (le_refl _)]
      simp
    rcases ih w' with ⟨hlen, hpref, hgate⟩
    refine ⟨by simp only [List.length_cons, hlen, hw'_len]; omega, ?_, ?_⟩
    · intro i hi
      rw [hpref i (by omega), hw'_lt i hi]
    · intro r hr a b hgr ha hb
      cases r with
      | zero =>
        simp only [List.getElem_cons_zero] at hgr
        simp only [Nat.add_zero]
        rw [hpref w.length (by omega), hw'_last, hgr]
        simp [GateOp.eval]
      | succ r' =>
        have hr' : r' < gs.length := by simp only [List.length_cons] at hr; omega
        simp only [List.getElem_cons_succ] at hgr
        have hidx : w.length + (r' + 1) = w'.length + r' := by omega
        rw [hidx, hgate r' hr' a b hgr (by omega) (by omega), hw'_lt a ha, hw'_lt b hb]

lemma wires_getD_input (C : Circuit) (inp : List Bool) (i : Nat) (hi : i < inp.length) :
    (C.wires inp).getD i false = inp.getD i false :=
  (foldl_wires_spec C.gates inp).2.1 i hi

lemma wires_getD_gate_or (C : Circuit) (inp : List Bool) (r : Nat) (hr : r < C.gates.length)
    (a b : Nat) (hgr : C.gates[r]'hr = ⟨GateOp.or, [a, b]⟩)
    (ha : a < inp.length) (hb : b < inp.length) :
    (C.wires inp).getD (inp.length + r) false = (inp.getD a false || inp.getD b false) :=
  (foldl_wires_spec C.gates inp).2.2 r hr a b hgr ha hb

lemma hall_matching {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β] :
    ∀ (n : Nat) (A : Finset α) (adj : α → Finset β),
      A.card = n →
      (∀ S : Finset α, S ⊆ A → S.card ≤ (S.biUnion adj).card) →
      ∃ f : α → β, (∀ a ∈ A, f a ∈ adj a) ∧ Set.InjOn f A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A adj hcard hHall
    by_cases hA : A = ∅
    · subst hA
      exact ⟨fun _ => default, by simp, by simp⟩
    · by_cases hcrit : ∃ T : Finset α, T ⊆ A ∧ T.Nonempty ∧ T.card < A.card ∧
          (T.biUnion adj).card = T.card
      · rcases hcrit with ⟨T, hTA, hTne, hTlt, hTeq⟩
        have hHallT : ∀ S : Finset α, S ⊆ T → S.card ≤ (S.biUnion adj).card :=
          fun S hST => hHall S (Finset.Subset.trans hST hTA)
        rcases ih T.card (by omega) T adj rfl hHallT with ⟨f1, hf1_mem, hf1_inj⟩
        let B1 := T.biUnion adj
        let A' := A \ T
        let adj' : α → Finset β := fun a => adj a \ B1
        have hA'_lt : A'.card < n := by
          have h1 : A'.card + T.card = A.card := by
            rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset hTA]
          have h2 : 0 < T.card := Finset.Nonempty.card_pos hTne
          omega
        have hHall' : ∀ S : Finset α, S ⊆ A' → S.card ≤ (S.biUnion adj').card := by
          intro S hSA'
          have hST_disj : Disjoint S T :=
            Finset.disjoint_of_subset_left hSA' Finset.sdiff_disjoint
          have hSUT : S ∪ T ⊆ A :=
            Finset.union_subset (Finset.Subset.trans hSA' Finset.sdiff_subset) hTA
          have hHall_U := hHall (S ∪ T) hSUT
          have hcard_U : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
          have hbi_eq : (S ∪ T).biUnion adj = B1 ∪ S.biUnion adj' := by
            ext b
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, B1, adj']
            constructor
            · rintro ⟨a, haS | haT, hba⟩
              · by_cases hb1 : ∃ a' ∈ T, b ∈ adj a'
                · exact Or.inl hb1
                · exact Or.inr ⟨a, haS, hba, hb1⟩
              · exact Or.inl ⟨a, haT, hba⟩
            · rintro (⟨a, haT, hba⟩ | ⟨a, haS, hba, _⟩)
              · exact ⟨a, Or.inr haT, hba⟩
              · exact ⟨a, Or.inl haS, hba⟩
          have hcard_bi : ((S ∪ T).biUnion adj).card ≤ B1.card + (S.biUnion adj').card := by
            rw [hbi_eq]
            exact Finset.card_union_le B1 (S.biUnion adj')
          have hB1 : B1.card = T.card := hTeq
          omega
        rcases ih A'.card hA'_lt A' adj' rfl hHall' with ⟨f2, hf2_mem, hf2_inj⟩
        refine ⟨fun a => if a ∈ T then f1 a else f2 a, ?_, ?_⟩
        · intro a ha
          by_cases haT : a ∈ T
          · simp only [haT, ↓reduceIte]
            exact hf1_mem a haT
          · simp only [haT, ↓reduceIte]
            have ha' : a ∈ A' := Finset.mem_sdiff.mpr ⟨ha, haT⟩
            exact (Finset.mem_sdiff.mp (hf2_mem a ha')).1
        · intro a1 ha1 a2 ha2 heq
          dsimp only at heq
          by_cases h1T : a1 ∈ T <;> by_cases h2T : a2 ∈ T
          · simp only [h1T, h2T, ↓reduceIte] at heq
            exact hf1_inj h1T h2T heq
          · simp only [h1T, h2T, ↓reduceIte] at heq
            have ha2' : a2 ∈ A' := Finset.mem_sdiff.mpr ⟨ha2, h2T⟩
            have hnot : f2 a2 ∉ B1 := (Finset.mem_sdiff.mp (hf2_mem a2 ha2')).2
            have hin : f1 a1 ∈ B1 := Finset.mem_biUnion.mpr ⟨a1, h1T, hf1_mem a1 h1T⟩
            rw [heq] at hin
            exact absurd hin hnot
          · simp only [h1T, h2T, ↓reduceIte] at heq
            have ha1' : a1 ∈ A' := Finset.mem_sdiff.mpr ⟨ha1, h1T⟩
            have hnot : f2 a1 ∉ B1 := (Finset.mem_sdiff.mp (hf2_mem a1 ha1')).2
            have hin : f1 a2 ∈ B1 := Finset.mem_biUnion.mpr ⟨a2, h2T, hf1_mem a2 h2T⟩
            rw [← heq] at hin
            exact absurd hin hnot
          · simp only [h1T, h2T, ↓reduceIte] at heq
            exact hf2_inj (Finset.mem_sdiff.mpr ⟨ha1, h1T⟩) (Finset.mem_sdiff.mpr ⟨ha2, h2T⟩) heq
      · rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨a0, ha0⟩
        have hsing : 1 ≤ (adj a0).card := by
          have h1 := hHall {a0} (Finset.singleton_subset_iff.mpr ha0)
          simpa using h1
        rcases Finset.card_pos.mp (by omega : 0 < (adj a0).card) with ⟨b0, hb0⟩
        let A' := A.erase a0
        let adj' : α → Finset β := fun a => (adj a).erase b0
        have hA'_lt : A'.card < n := by
          have h1 : A'.card = A.card - 1 := Finset.card_erase_of_mem ha0
          have h2 : 0 < A.card := Finset.Nonempty.card_pos ⟨a0, ha0⟩
          omega
        have hHall' : ∀ S : Finset α, S ⊆ A' → S.card ≤ (S.biUnion adj').card := by
          intro S hSA'
          by_cases hSe : S = ∅
          · subst hSe; simp
          · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
            have hSA : S ⊆ A := Finset.Subset.trans hSA' (Finset.erase_subset a0 A)
            have hnot_a0 : a0 ∉ S := fun h => (Finset.mem_erase.mp (hSA' h)).1 rfl
            have hSlt : S.card < A.card := by
              have hle : S.card ≤ A'.card := Finset.card_le_card hSA'
              omega
            have hstrict : S.card + 1 ≤ (S.biUnion adj).card := by
              have hge := hHall S hSA
              by_contra hlt
              have heq : (S.biUnion adj).card = S.card := by omega
              exact hcrit ⟨S, hSA, hSne, hSlt, heq⟩
            have hbi_eq : S.biUnion adj' = (S.biUnion adj).erase b0 := by
              ext b
              simp only [Finset.mem_biUnion, Finset.mem_erase, adj']
              constructor
              · rintro ⟨a, haS, hne, hba⟩
                exact ⟨hne, a, haS, hba⟩
              · rintro ⟨hne, a, haS, hba⟩
                exact ⟨a, haS, hne, hba⟩
            rw [hbi_eq]
            have her : (S.biUnion adj).card - 1 ≤ ((S.biUnion adj).erase b0).card :=
              Finset.pred_card_le_card_erase
            omega
        rcases ih A'.card hA'_lt A' adj' rfl hHall' with ⟨f', hf'_mem, hf'_inj⟩
        refine ⟨fun a => if a = a0 then b0 else f' a, ?_, ?_⟩
        · intro a ha
          by_cases hae : a = a0
          · subst hae; simp [hb0]
          · simp only [hae, ↓reduceIte]
            exact (Finset.mem_erase.mp (hf'_mem a (Finset.mem_erase.mpr ⟨hae, ha⟩))).2
        · intro a1 ha1 a2 ha2 heq
          dsimp only at heq
          by_cases h1 : a1 = a0 <;> by_cases h2 : a2 = a0
          · exact h1.trans h2.symm
          · simp only [h1, h2, ↓reduceIte] at heq
            have hne : f' a2 ≠ b0 :=
              (Finset.mem_erase.mp (hf'_mem a2 (Finset.mem_erase.mpr ⟨h2, ha2⟩))).1
            exact absurd heq.symm hne
          · simp only [h1, h2, ↓reduceIte] at heq
            have hne : f' a1 ≠ b0 :=
              (Finset.mem_erase.mp (hf'_mem a1 (Finset.mem_erase.mpr ⟨h1, ha1⟩))).1
            exact absurd heq hne
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hf'_inj (Finset.mem_erase.mpr ⟨h1, ha1⟩) (Finset.mem_erase.mpr ⟨h2, ha2⟩) heq

def holeDef {k : Nat} (E : Finset (Finset (Fin k))) (tri : Bool → Finset (Fin k) → Finset (Fin k))
    (x : Finset (Fin k)) : Prop :=
  x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E,
    x = tri false e ∨ x = tri true e ∨ x = tri false e ∪ tri true e

def fitsDef {k : Nat} (E : Finset (Finset (Fin k))) (tri : Bool → Finset (Fin k) → Finset (Fin k))
    (m : Finset (Fin k) → Finset (Fin k)) : Prop :=
  ∀ x y : Finset (Fin k), ¬ holeDef E tri x → ¬ holeDef E tri y → x ≠ y →
    ∃ j ∈ m x, j ∈ m y ∧ (j ∈ x ↔ j ∉ y)

def wordDef {k : Nat} (x M : Finset (Fin k)) : Finset (Fin k × Bool) :=
  Finset.univ.filter (fun l : Fin k × Bool => l.1 ∈ M ∧ l.2 = decide (l.1 ∈ x))

def downMask {k : Nat} (e : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ \ e

def upMask {k : Nat} (tri : Bool → Finset (Fin k) → Finset (Fin k)) (e : Finset (Fin k)) :
    Finset (Fin k) :=
  Finset.univ \ ((tri false e ∪ tri true e) \ e)

def suppliedDef {k : Nat} (E : Finset (Finset (Fin k)))
    (tri : Bool → Finset (Fin k) → Finset (Fin k)) (T : Finset (Fin k × Bool)) : Prop :=
  (∃ l : Fin k × Bool, T = {l}) ∨
  (∃ x : Finset (Fin k), ¬ holeDef E tri x ∧ x ∉ E ∧ T = wordDef x Finset.univ) ∨
  ∃ e ∈ E, T = wordDef e (downMask e) ∨ T = wordDef e (upMask tri e)

lemma mem_wordDef {k : Nat} (x M : Finset (Fin k)) (l : Fin k × Bool) :
    l ∈ wordDef x M ↔ l.1 ∈ M ∧ l.2 = decide (l.1 ∈ x) := by
  simp [wordDef]

lemma wordDef_eq_iff {k : Nat} (x y M1 M2 : Finset (Fin k)) :
    wordDef x M1 = wordDef y M2 ↔ M1 = M2 ∧ ∀ j ∈ M1, (j ∈ x ↔ j ∈ y) := by
  constructor
  · intro h
    have hM : M1 = M2 := by
      ext j
      constructor
      · intro hj
        have hm : (j, decide (j ∈ x)) ∈ wordDef x M1 := (mem_wordDef x M1 _).mpr ⟨hj, rfl⟩
        rw [h, mem_wordDef] at hm
        exact hm.1
      · intro hj
        have hm : (j, decide (j ∈ y)) ∈ wordDef y M2 := (mem_wordDef y M2 _).mpr ⟨hj, rfl⟩
        rw [← h, mem_wordDef] at hm
        exact hm.1
    refine ⟨hM, fun j hj => ?_⟩
    have hm : (j, decide (j ∈ x)) ∈ wordDef x M1 := (mem_wordDef x M1 _).mpr ⟨hj, rfl⟩
    rw [h, mem_wordDef] at hm
    have hdec : decide (j ∈ x) = decide (j ∈ y) := hm.2
    exact decide_eq_decide.mp hdec
  · rintro ⟨rfl, hxy⟩
    ext ⟨j, b⟩
    simp only [mem_wordDef]
    constructor
    · rintro ⟨hj, hb⟩
      exact ⟨hj, hb.trans (decide_eq_decide.mpr (hxy j hj))⟩
    · rintro ⟨hj, hb⟩
      exact ⟨hj, hb.trans (decide_eq_decide.mpr (hxy j hj).symm)⟩

lemma wordDef_union {k : Nat} (x M1 M2 : Finset (Fin k)) :
    wordDef x M1 ∪ wordDef x M2 = wordDef x (M1 ∪ M2) := by
  ext ⟨j, b⟩
  simp only [Finset.mem_union, mem_wordDef]
  tauto

lemma downMask_union_upMask {k : Nat} (tri : Bool → Finset (Fin k) → Finset (Fin k))
    (e : Finset (Fin k)) :
    downMask e ∪ upMask tri e = Finset.univ := by
  ext j
  simp only [Finset.mem_union, downMask, upMask, Finset.mem_sdiff, Finset.mem_univ, true_and,
    iff_true]
  by_cases hj : j ∈ e
  · right; intro h; exact h.2 hj
  · left; exact hj

lemma wordDef_down_union_up {k : Nat} (tri : Bool → Finset (Fin k) → Finset (Fin k))
    (e : Finset (Fin k)) :
    wordDef e (downMask e) ∪ wordDef e (upMask tri e) = wordDef e Finset.univ := by
  rw [wordDef_union, downMask_union_upMask]

section TriStruct

variable {k : Nat} {E : Finset (Finset (Fin k))}
  {tri : Bool → Finset (Fin k) → Finset (Fin k)}

lemma tri_fiber (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (b : Bool) (t : Finset (Fin k)) (ht : t ∈ E.image (tri b)) :
    E.filter (fun e => tri b e = t) = t.powersetCard 2 ∧
    (E.filter (fun e => tri b e = t)).card = 3 := by
  rcases Finset.mem_image.mp ht with ⟨e0, he0, rfl⟩
  rcases htri b e0 he0 with ⟨htcard, _, hsub⟩
  have heq : E.filter (fun e => tri b e = tri b e0) = (tri b e0).powersetCard 2 := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hfE, htf⟩
      refine ⟨?_, hE_card f hfE⟩
      rw [← htf]
      exact (htri b f hfE).2.1
    · rintro ⟨hfsub, hfcard⟩
      exact hsub f hfcard hfsub
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_powersetCard, htcard]
  decide

lemma card_E_eq_three_mul (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (b : Bool) :
    E.card = 3 * (E.image (tri b)).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := tri b) (s := E) (t := E.image (tri b))
    (fun e he => Finset.mem_image_of_mem (tri b) he)
  rw [hsum]
  have hconst : ∀ t ∈ E.image (tri b), (E.filter (fun e => tri b e = t)).card = 3 :=
    fun t ht => (tri_fiber hE_card htri b t ht).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

lemma tri_sdiff_singleton (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (b : Bool) {e : Finset (Fin k)} (he : e ∈ E) :
    ∃ u : Fin k, tri b e \ e = {u} ∧ u ∉ e ∧ tri b e = insert u e := by
  rcases htri b e he with ⟨htcard, hsub, _⟩
  have hsdiff : (tri b e \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, htcard, hE_card e he]
  rcases Finset.card_eq_one.mp hsdiff with ⟨u, hu⟩
  have hu_mem : u ∈ tri b e \ e := by rw [hu]; simp
  rcases Finset.mem_sdiff.mp hu_mem with ⟨hu_tri, hu_not⟩
  refine ⟨u, hu, hu_not, ?_⟩
  ext v
  simp only [Finset.mem_insert]
  constructor
  · intro hv
    by_cases hve : v ∈ e
    · exact Or.inr hve
    · left
      have : v ∈ tri b e \ e := Finset.mem_sdiff.mpr ⟨hv, hve⟩
      rw [hu, Finset.mem_singleton] at this
      exact this
  · rintro (rfl | hve)
    · exact hu_tri
    · exact hsub hve

lemma tri_union_and_diff (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    {e : Finset (Fin k)} (he : e ∈ E) :
    ∃ u0 u1 : Fin k, u0 ≠ u1 ∧ u0 ∉ e ∧ u1 ∉ e ∧
      tri false e = insert u0 e ∧ tri true e = insert u1 e ∧
      (tri false e ∪ tri true e) \ e = {u0, u1} ∧
      (tri false e ∪ tri true e).card = 4 ∧
      ((tri false e ∪ tri true e) \ e).card = 2 := by
  rcases tri_sdiff_singleton hE_card htri false he with ⟨u0, h0s, h0n, h0eq⟩
  rcases tri_sdiff_singleton hE_card htri true he with ⟨u1, h1s, h1n, h1eq⟩
  have hne : u0 ≠ u1 := by
    intro h
    subst h
    exact hdiff e he (h0eq.trans h1eq.symm)
  have hdiff_eq : (tri false e ∪ tri true e) \ e = {u0, u1} := by
    rw [Finset.union_sdiff_distrib, h0s, h1s]
    ext v; simp
  have hunion_eq : tri false e ∪ tri true e = insert u0 (insert u1 e) := by
    rw [h0eq, h1eq]
    ext v; simp; tauto
  have hcard_u : (tri false e ∪ tri true e).card = 4 := by
    rw [hunion_eq, Finset.card_insert_of_notMem (by simp [hne, h0n]),
      Finset.card_insert_of_notMem h1n, hE_card e he]
  have hcard_d : ((tri false e ∪ tri true e) \ e).card = 2 := by
    rw [hdiff_eq, Finset.card_pair hne]
  exact ⟨u0, u1, hne, h0n, h1n, h0eq, h1eq, hdiff_eq, hcard_u, hcard_d⟩

lemma not_hole_of_mem_E (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    {e : Finset (Fin k)} (he : e ∈ E) : ¬ holeDef E tri e := by
  have hec : e.card = 2 := hE_card e he
  rintro (rfl | h1 | ⟨e', he', h3 | h3 | h4⟩)
  · simp at hec
  · omega
  · have := (htri false e' he').1; rw [← h3] at this; omega
  · have := (htri true e' he').1; rw [← h3] at this; omega
  · rcases tri_union_and_diff hE_card htri hdiff he' with ⟨_, _, _, _, _, _, _, _, huc, _⟩
    rw [← h4] at huc; omega

lemma exists_matching (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e) :
    ∃ M : Finset (Finset (Fin k)), M ⊆ E ∧ M.card = E.card / 3 ∧
      ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → tri false e1 ≠ tri false e2 ∧ tri true e1 ≠ tri true e2 := by
  let A := E.image (tri false)
  let adj : Finset (Fin k) → Finset (Finset (Fin k)) :=
    fun t0 => (E.filter (fun e => tri false e = t0)).image (tri true)
  have hHall : ∀ S : Finset (Finset (Fin k)), S ⊆ A → S.card ≤ (S.biUnion adj).card := by
    intro S hSA
    let ES := E.filter (fun e => tri false e ∈ S)
    have hES_left : ES.card = 3 * S.card := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := tri false) (s := ES) (t := S)
        (fun e he => (Finset.mem_filter.mp he).2)
      rw [hsum]
      have hfib : ∀ t0 ∈ S, (ES.filter (fun e => tri false e = t0)).card = 3 := by
        intro t0 ht0
        have heq : ES.filter (fun e => tri false e = t0) = E.filter (fun e => tri false e = t0) := by
          ext e
          simp only [ES, Finset.mem_filter]
          constructor
          · rintro ⟨⟨heE, _⟩, hte⟩; exact ⟨heE, hte⟩
          · rintro ⟨heE, hte⟩; exact ⟨⟨heE, hte ▸ ht0⟩, hte⟩
        rw [heq]
        exact (tri_fiber hE_card htri false t0 (hSA ht0)).2
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbi_eq : S.biUnion adj = ES.image (tri true) := by
      ext t1
      simp only [Finset.mem_biUnion, adj, Finset.mem_image, Finset.mem_filter, ES]
      constructor
      · rintro ⟨t0, ht0, e, ⟨heE, hte0⟩, hte1⟩
        exact ⟨e, ⟨heE, hte0 ▸ ht0⟩, hte1⟩
      · rintro ⟨e, ⟨heE, hteS⟩, hte1⟩
        exact ⟨tri false e, hteS, e, ⟨heE, rfl⟩, hte1⟩
    have hES_right : ES.card ≤ 3 * (S.biUnion adj).card := by
      rw [hbi_eq]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := tri true) (s := ES) (t := ES.image (tri true))
        (fun e he => Finset.mem_image_of_mem (tri true) he)
      rw [hsum]
      have hle : ∀ t1 ∈ ES.image (tri true), (ES.filter (fun e => tri true e = t1)).card ≤ 3 := by
        intro t1 ht1
        have ht1' : t1 ∈ E.image (tri true) :=
          Finset.image_subset_image (Finset.filter_subset _ E) ht1
        have hsub : ES.filter (fun e => tri true e = t1) ⊆ E.filter (fun e => tri true e = t1) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ E)
        calc (ES.filter (fun e => tri true e = t1)).card
            ≤ (E.filter (fun e => tri true e = t1)).card := Finset.card_le_card hsub
          _ = 3 := (tri_fiber hE_card htri true t1 ht1').2
      calc ∑ t1 ∈ ES.image (tri true), (ES.filter (fun e => tri true e = t1)).card
          ≤ ∑ _t1 ∈ ES.image (tri true), 3 := Finset.sum_le_sum hle
        _ = (ES.image (tri true)).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * (ES.image (tri true)).card := mul_comm _ _
    omega
  rcases hall_matching A.card A adj rfl hHall with ⟨φ, hφ_mem, hφ_inj⟩
  have hex : ∀ t0, t0 ∈ A → ∃ e ∈ E, tri false e = t0 ∧ tri true e = φ t0 := by
    intro t0 ht0
    rcases Finset.mem_image.mp (hφ_mem t0 ht0) with ⟨e, heF, hte1⟩
    rcases Finset.mem_filter.mp heF with ⟨heE, hte0⟩
    exact ⟨e, heE, hte0, hte1⟩
  let pick : Finset (Fin k) → Finset (Fin k) := fun t0 =>
    if h : t0 ∈ A then Classical.choose (hex t0 h) else ∅
  have hpick_spec : ∀ t0 (h : t0 ∈ A),
      pick t0 ∈ E ∧ tri false (pick t0) = t0 ∧ tri true (pick t0) = φ t0 := by
    intro t0 h
    simp only [pick, h, ↓reduceDIte]
    exact Classical.choose_spec (hex t0 h)
  let M := A.image pick
  have hpick_inj : Set.InjOn pick A := by
    intro t1 ht1 t2 ht2 heq
    have h1 := (hpick_spec t1 ht1).2.1
    have h2 := (hpick_spec t2 ht2).2.1
    rw [← h1, heq, h2]
  have hA_card : A.card = E.card / 3 := by
    have h3 : E.card = 3 * A.card := card_E_eq_three_mul hE_card htri false
    omega
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨t0, ht0, rfl⟩
    exact (hpick_spec t0 ht0).1
  · rw [Finset.card_image_of_injOn hpick_inj, hA_card]
  · intro e1 he1 e2 he2 hne
    rcases Finset.mem_image.mp he1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨t2, ht2, rfl⟩
    have htne : t1 ≠ t2 := fun h => hne (by rw [h])
    have hs1 := hpick_spec t1 ht1
    have hs2 := hpick_spec t2 ht2
    refine ⟨by rw [hs1.2.1, hs2.2.1]; exact htne, ?_⟩
    rw [hs1.2.2, hs2.2.2]
    intro hφeq
    exact htne (hφ_inj ht1 ht2 hφeq)

lemma fits_full_down (hE_card : ∀ e ∈ E, e.card = 2)
    {e y : Finset (Fin k)} (he : e ∈ E) (hy : ¬ holeDef E tri y) (hne : e ≠ y) :
    ∃ j ∈ downMask e, j ∈ (Finset.univ : Finset (Fin k)) ∧ (j ∈ e ↔ j ∉ y) := by
  by_contra h
  push Not at h
  have hsub : y ⊆ e := by
    intro v hv
    by_contra hve
    have hvm : v ∈ downMask e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hve⟩
    have hbad := h v hvm (Finset.mem_univ v)
    tauto
  have hssub : y ⊂ e := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
  have hcard : y.card < e.card := Finset.card_lt_card hssub
  have hec : e.card = 2 := hE_card e he
  have h01 : y.card = 0 ∨ y.card = 1 := by omega
  rcases h01 with h0 | h1
  · exact hy (Or.inl (Finset.card_eq_zero.mp h0))
  · exact hy (Or.inr (Or.inl h1))

lemma fits_full_up (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    {e y : Finset (Fin k)} (he : e ∈ E) (hy : ¬ holeDef E tri y) (hne : e ≠ y) :
    ∃ j ∈ upMask tri e, j ∈ (Finset.univ : Finset (Fin k)) ∧ (j ∈ e ↔ j ∉ y) := by
  by_contra h
  push Not at h
  rcases tri_union_and_diff hE_card htri hdiff he with
    ⟨u0, u1, hu_ne, hu0n, hu1n, h0eq, h1eq, hdeq, _, _⟩
  have he_sub_y : e ⊆ y := by
    intro v hve
    have hvm : v ∈ upMask tri e := by
      simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
      intro _; exact hve
    have hbad := h v hvm (Finset.mem_univ v)
    tauto
  have hy_sub_u : y ⊆ tri false e ∪ tri true e := by
    intro v hvy
    by_contra hvu
    have hvm : v ∈ upMask tri e := by
      simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and]
      intro hmem; exact absurd hmem hvu
    have hbad := h v hvm (Finset.mem_univ v)
    have hve : v ∈ e := by tauto
    exact hvu (Finset.mem_union_left _ ((htri false e he).2.1 hve))
  have hdiff_sub : y \ e ⊆ {u0, u1} := by
    rw [← hdeq]
    exact Finset.sdiff_subset_sdiff hy_sub_u (Finset.Subset.refl e)
  have hdiff_ne : (y \ e).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm he_sub_y hemp)
  have hcases : (u0 ∈ y \ e ∧ u1 ∉ y \ e) ∨ (u0 ∉ y \ e ∧ u1 ∈ y \ e) ∨ (u0 ∈ y \ e ∧ u1 ∈ y \ e) := by
    by_cases h0 : u0 ∈ y \ e <;> by_cases h1 : u1 ∈ y \ e
    · exact Or.inr (Or.inr ⟨h0, h1⟩)
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · rcases hdiff_ne with ⟨v, hv⟩
      have hv' := hdiff_sub hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · exact absurd hv h0
      · exact absurd hv h1
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hy_eq : y = tri false e := by
      rw [h0eq]
      ext v
      simp only [Finset.mem_insert]
      constructor
      · intro hv
        by_cases hve : v ∈ e
        · exact Or.inr hve
        · have hv' := hdiff_sub (Finset.mem_sdiff.mpr ⟨hv, hve⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_sdiff.mpr ⟨hv, hve⟩) h1
      · rintro (rfl | hve)
        · exact (Finset.mem_sdiff.mp h0).1
        · exact he_sub_y hve
    exact hy (Or.inr (Or.inr ⟨e, he, Or.inl hy_eq⟩))
  · have hy_eq : y = tri true e := by
      rw [h1eq]
      ext v
      simp only [Finset.mem_insert]
      constructor
      · intro hv
        by_cases hve : v ∈ e
        · exact Or.inr hve
        · have hv' := hdiff_sub (Finset.mem_sdiff.mpr ⟨hv, hve⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
          rcases hv' with rfl | rfl
          · exact absurd (Finset.mem_sdiff.mpr ⟨hv, hve⟩) h0
          · exact Or.inl rfl
      · rintro (rfl | hve)
        · exact (Finset.mem_sdiff.mp h1).1
        · exact he_sub_y hve
    exact hy (Or.inr (Or.inr ⟨e, he, Or.inr (Or.inl hy_eq)⟩))
  · have hy_eq : y = tri false e ∪ tri true e := by
      apply Finset.Subset.antisymm hy_sub_u
      intro v hv
      by_cases hve : v ∈ e
      · exact he_sub_y hve
      · have hv' : v ∈ (tri false e ∪ tri true e) \ e := Finset.mem_sdiff.mpr ⟨hv, hve⟩
        rw [hdeq, Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact (Finset.mem_sdiff.mp h0).1
        · exact (Finset.mem_sdiff.mp h1).1
    exact hy (Or.inr (Or.inr ⟨e, he, Or.inr (Or.inr hy_eq)⟩))

lemma fits_up_down (hE_card : ∀ e ∈ E, e.card = 2)
    {e1 e2 : Finset (Fin k)} (he1 : e1 ∈ E) (he2 : e2 ∈ E) (hne : e1 ≠ e2) :
    ∃ j ∈ upMask tri e1, j ∈ downMask e2 ∧ (j ∈ e1 ↔ j ∉ e2) := by
  have hne_sdiff : (e1 \ e2).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (by rw [hE_card e1 he1, hE_card e2 he2]))
  rcases hne_sdiff with ⟨j, hj⟩
  rcases Finset.mem_sdiff.mp hj with ⟨hj1, hj2⟩
  refine ⟨j, ?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj2⟩, by simp [hj1, hj2]⟩
  simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
  intro _; exact hj1

lemma fits_up_up (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    {e1 e2 : Finset (Fin k)} (he1 : e1 ∈ E) (he2 : e2 ∈ E) (hne : e1 ≠ e2)
    (ht0 : tri false e1 ≠ tri false e2) (ht1 : tri true e1 ≠ tri true e2) :
    ∃ j ∈ upMask tri e1, j ∈ upMask tri e2 ∧ (j ∈ e1 ↔ j ∉ e2) := by
  by_contra h
  push Not at h
  have h12 : e1 \ e2 ⊆ (tri false e2 ∪ tri true e2) \ e2 := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
    have hv_up1 : v ∈ upMask tri e1 := by
      simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
      intro _; exact hv1
    by_contra hnot
    have hv_up2 : v ∈ upMask tri e2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
    have hbad := h v hv_up1 hv_up2
    tauto
  have h21 : e2 \ e1 ⊆ (tri false e1 ∪ tri true e1) \ e1 := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv2, hv1⟩
    have hv_up2 : v ∈ upMask tri e2 := by
      simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
      intro _; exact hv2
    by_contra hnot
    have hv_up1 : v ∈ upMask tri e1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
    have hbad := h v hv_up1 hv_up2
    tauto
  by_cases hinter : (e1 ∩ e2).Nonempty
  · rcases hinter with ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
    have h21_ne : (e2 \ e1).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne.symm (Finset.eq_of_subset_of_card_le hemp (by rw [hE_card e1 he1, hE_card e2 he2]))
    rcases h21_ne with ⟨c, hc⟩
    have hc_in := h21 hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc2, hc1⟩
    have hac : a ≠ c := fun heq => hc1 (heq ▸ ha1)
    have he2_eq : e2 = {a, c} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ha2
        · exact hc2
      · rw [hE_card e2 he2, Finset.card_pair hac]
    have hc_u : c ∈ tri false e1 ∪ tri true e1 := (Finset.mem_sdiff.mp hc_in).1
    rcases Finset.mem_union.mp hc_u with hc_f | hc_t
    · have hsub : e2 ⊆ tri false e1 := by
        rw [he2_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (htri false e1 he1).2.1 ha1
        · exact hc_f
      exact ht0 ((htri false e1 he1).2.2 e2 (hE_card e2 he2) hsub).2.symm
    · have hsub : e2 ⊆ tri true e1 := by
        rw [he2_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (htri true e1 he1).2.1 ha1
        · exact hc_t
      exact ht1 ((htri true e1 he1).2.2 e2 (hE_card e2 he2) hsub).2.symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint e1 e2 := Finset.disjoint_iff_inter_eq_empty.mpr hinter
    have hs1 : e1 \ e2 = e1 := Finset.sdiff_eq_self_of_disjoint hdisj
    have hs2 : e2 \ e1 = e2 := Finset.sdiff_eq_self_of_disjoint hdisj.symm
    rw [hs1] at h12
    rw [hs2] at h21
    rcases tri_union_and_diff hE_card htri hdiff he1 with ⟨u0, _, _, _, _, _, _, _, _, hd1c⟩
    rcases tri_union_and_diff hE_card htri hdiff he2 with ⟨v0, _, _, _, _, _, _, _, _, hd2c⟩
    have he2_eq_d1 : e2 = (tri false e1 ∪ tri true e1) \ e1 :=
      Finset.eq_of_subset_of_card_le h21 (by rw [hd1c, hE_card e2 he2])
    have he1_eq_d2 : e1 = (tri false e2 ∪ tri true e2) \ e2 :=
      Finset.eq_of_subset_of_card_le h12 (by rw [hd2c, hE_card e1 he1])
    rcases tri_sdiff_singleton hE_card htri false he1 with ⟨w1, hw1s, hw1n, hw1eq⟩
    rcases tri_sdiff_singleton hE_card htri false he2 with ⟨w2, hw2s, hw2n, hw2eq⟩
    have hw1_in_e2 : w1 ∈ e2 := by
      rw [he2_eq_d1]
      have hw1_m : w1 ∈ tri false e1 \ e1 := by rw [hw1s]; simp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hw1_m).1, hw1n⟩
    have hw2_in_e1 : w2 ∈ e1 := by
      rw [he1_eq_d2]
      have hw2_m : w2 ∈ tri false e2 \ e2 := by rw [hw2s]; simp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hw2_m).1, hw2n⟩
    have hwne : w2 ≠ w1 := fun h => Finset.disjoint_left.mp hdisj hw2_in_e1 (h ▸ hw1_in_e2)
    let f : Finset (Fin k) := {w2, w1}
    have hfc : f.card = 2 := Finset.card_pair hwne
    have hf_sub1 : f ⊆ tri false e1 := by
      rw [hw1eq]
      intro v hv
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Or.inr hw2_in_e1
      · exact Or.inl rfl
    have hf_sub2 : f ⊆ tri false e2 := by
      rw [hw2eq]
      intro v hv
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hw1_in_e2
    have htf1 := ((htri false e1 he1).2.2 f hfc hf_sub1).2
    have htf2 := ((htri false e2 he2).2.2 f hfc hf_sub2).2
    exact ht0 (htf1.symm.trans htf2)

lemma exists_edge_same_mem (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    {e : Finset (Fin k)} (he : e ∈ E) (v : Fin k) :
    ∃ e' ∈ E, e' ≠ e ∧ (v ∈ e ↔ v ∈ e') := by
  by_cases hve : v ∈ e
  · rcases tri_sdiff_singleton hE_card htri false he with ⟨u, _, hun, hueq⟩
    have hvu : v ≠ u := fun h => hun (h ▸ hve)
    let e' : Finset (Fin k) := {v, u}
    have he'c : e'.card = 2 := Finset.card_pair hvu
    have he'sub : e' ⊆ tri false e := by
      rw [hueq]
      intro x hx
      simp only [e', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr hve
      · exact Or.inl rfl
    have he'E : e' ∈ E := ((htri false e he).2.2 e' he'c he'sub).1
    have he'ne : e' ≠ e := fun h => hun (h ▸ (by simp [e'] : u ∈ e'))
    exact ⟨e', he'E, he'ne, by simp [e', hve]⟩
  · rcases tri_union_and_diff hE_card htri hdiff he with
      ⟨u0, u1, hune, hu0n, hu1n, h0eq, h1eq, _, _, _⟩
    rcases Finset.card_pos.mp (by rw [hE_card e he]; omega : 0 < e.card) with ⟨a, hae⟩
    by_cases hv0 : v = u0
    · have hv1 : v ≠ u1 := by rw [hv0]; exact hune
      have hau1 : a ≠ u1 := fun h => hu1n (h ▸ hae)
      let e' : Finset (Fin k) := {a, u1}
      have he'c : e'.card = 2 := Finset.card_pair hau1
      have he'sub : e' ⊆ tri true e := by
        rw [h1eq]
        intro x hx
        simp only [e', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr hae
        · exact Or.inl rfl
      have he'E : e' ∈ E := ((htri true e he).2.2 e' he'c he'sub).1
      have he'ne : e' ≠ e := fun h => hu1n (h ▸ (by simp [e'] : u1 ∈ e'))
      have hva : v ≠ a := fun h => hve (h ▸ hae)
      exact ⟨e', he'E, he'ne, by simp [e', hve, hva, hv1]⟩
    · have hau0 : a ≠ u0 := fun h => hu0n (h ▸ hae)
      let e' : Finset (Fin k) := {a, u0}
      have he'c : e'.card = 2 := Finset.card_pair hau0
      have he'sub : e' ⊆ tri false e := by
        rw [h0eq]
        intro x hx
        simp only [e', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr hae
        · exact Or.inl rfl
      have he'E : e' ∈ E := ((htri false e he).2.2 e' he'c he'sub).1
      have he'ne : e' ≠ e := fun h => hu0n (h ▸ (by simp [e'] : u0 ∈ e'))
      have hva : v ≠ a := fun h => hve (h ▸ hae)
      exact ⟨e', he'E, he'ne, by simp [e', hve, hva, hv0]⟩

lemma upper_bound (hE_ne : E.Nonempty) (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    (stock : List (Finset (Fin k × Bool)))
    (hstock : ∀ T, T ∈ stock ↔ suppliedDef E tri T)
    (d : Nat) (hd : E.card - (E.card / 3 + 1) ≤ d) :
    ∃ (m : Finset (Fin k) → Finset (Fin k)) (C : Circuit),
      fitsDef E tri m ∧ C.size ≤ d ∧ ReadsBack stock.length C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ x : Finset (Fin k), ¬ holeDef E tri x → ∃ w < stock.length + C.size,
        ∀ l : Fin k × Bool,
          (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false =
            decide (l ∈ wordDef x (m x)) := by
  rcases exists_matching hE_card htri with ⟨M, hME, hMcard, hMinj⟩
  have hE_ge3 : 3 ≤ E.card := by
    have h3 := card_E_eq_three_mul hE_card htri false
    rcases hE_ne with ⟨e0, he0⟩
    have hpos : 0 < (E.image (tri false)).card :=
      Finset.Nonempty.card_pos ⟨tri false e0, Finset.mem_image_of_mem _ he0⟩
    omega
  have hEM_ne : (E \ M).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hME, hMcard]
    omega
  rcases hEM_ne with ⟨eStar, heStar_mem⟩
  rcases Finset.mem_sdiff.mp heStar_mem with ⟨heStarE, heStarM⟩
  let m : Finset (Fin k) → Finset (Fin k) := fun x =>
    if x ∈ M then upMask tri x
    else if x = eStar then downMask x
    else Finset.univ
  have hfits : fitsDef E tri m := by
    intro x y hx hy hxy
    have hswap : ∀ (a b : Finset (Fin k)),
        (∃ j ∈ m b, j ∈ m a ∧ (j ∈ b ↔ j ∉ a)) →
        (∃ j ∈ m a, j ∈ m b ∧ (j ∈ a ↔ j ∉ b)) := by
      rintro a b ⟨j, hjb, hja, hiff⟩
      exact ⟨j, hja, hjb, by tauto⟩
    by_cases hxM : x ∈ M
    · by_cases hyM : y ∈ M
      · simp only [m, hxM, hyM, ↓reduceIte]
        rcases hMinj x hxM y hyM hxy with ⟨ht0, ht1⟩
        exact fits_up_up hE_card htri hdiff (hME hxM) (hME hyM) hxy ht0 ht1
      · by_cases hyS : y = eStar
        · simp only [m, hxM, hyS, heStarM, ↓reduceIte]
          exact fits_up_down hE_card (hME hxM) heStarE (by rwa [← hyS])
        · simp only [m, hxM, hyM, hyS, ↓reduceIte]
          exact fits_full_up hE_card htri hdiff (hME hxM) hy hxy
    · by_cases hxS : x = eStar
      · by_cases hyM : y ∈ M
        · apply hswap
          simp only [m, hyM, hxS, heStarM, ↓reduceIte]
          exact fits_up_down hE_card (hME hyM) heStarE (by rw [← hxS]; exact hxy.symm)
        · have hyS : y ≠ eStar := fun h => hxy (hxS.trans h.symm)
          simp only [m, hxS, heStarM, hyM, hyS, ↓reduceIte]
          exact fits_full_down hE_card heStarE hy (by rwa [← hxS])
      · by_cases hyM : y ∈ M
        · apply hswap
          simp only [m, hyM, hxM, hxS, ↓reduceIte]
          exact fits_full_up hE_card htri hdiff (hME hyM) hx hxy.symm
        · by_cases hyS : y = eStar
          · apply hswap
            simp only [m, hyS, heStarM, hxM, hxS, ↓reduceIte]
            exact fits_full_down hE_card heStarE hx (by rw [← hyS]; exact hxy.symm)
          · simp only [m, hxM, hxS, hyM, hyS, ↓reduceIte]
            have hne_symm : ∃ j : Fin k, ¬ (j ∈ x ↔ j ∈ y) := by
              by_contra hall
              push Not at hall
              exact hxy (Finset.ext hall)
            rcases hne_symm with ⟨j, hj⟩
            exact ⟨j, Finset.mem_univ j, Finset.mem_univ j, by tauto⟩
  have hidx_ex : ∀ T : Finset (Fin k × Bool), suppliedDef E tri T →
      ∃ i < stock.length, stock[i]? = some T := by
    intro T hT
    have hmem : T ∈ stock := (hstock T).mpr hT
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    exact ⟨i, hi, List.getElem?_eq_getElem hi⟩
  let idxOf : (T : Finset (Fin k × Bool)) → suppliedDef E tri T → Nat :=
    fun T hT => Classical.choose (hidx_ex T hT)
  have hidx_lt : ∀ T hT, idxOf T hT < stock.length :=
    fun T hT => (Classical.choose_spec (hidx_ex T hT)).1
  have hidx_get : ∀ T hT, stock[idxOf T hT]? = some T :=
    fun T hT => (Classical.choose_spec (hidx_ex T hT)).2
  let R : Finset (Finset (Fin k)) := E \ (insert eStar M)
  have hR_card : R.card = E.card - (E.card / 3 + 1) := by
    have hsub : insert eStar M ⊆ E := Finset.insert_subset heStarE hME
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem heStarM, hMcard]
  let remList : List (Finset (Fin k)) := R.toList
  have hrem_len : remList.length = R.card := Finset.length_toList R
  let mkGate : Finset (Fin k) → Gate := fun e =>
    if he : e ∈ E then
      ⟨GateOp.or, [idxOf (wordDef e (downMask e)) (Or.inr (Or.inr ⟨e, he, Or.inl rfl⟩)),
                   idxOf (wordDef e (upMask tri e)) (Or.inr (Or.inr ⟨e, he, Or.inr rfl⟩))]⟩
    else
      ⟨GateOp.or, [0, 0]⟩
  have hstock_pos : 0 < stock.length := by
    have hsup : suppliedDef E tri (wordDef eStar (downMask eStar)) :=
      Or.inr (Or.inr ⟨eStar, heStarE, Or.inl rfl⟩)
    have hlt := hidx_lt _ hsup
    omega
  let C : Circuit := ⟨remList.map mkGate, 0⟩
  have hC_size : C.size = remList.length := by simp [C, Circuit.size]
  have hC_le : C.size ≤ d := by rw [hC_size, hrem_len, hR_card]; exact hd
  have hC_or : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    simp only [C, List.mem_map] at hg
    rcases hg with ⟨e, _, rfl⟩
    dsimp only [mkGate]
    split_ifs <;> simp
  have hC_rb : ReadsBack stock.length C := by
    intro j hj i hi
    simp only [C, gateAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_map] at hi
    dsimp only [mkGate] at hi
    split_ifs at hi with he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact lt_of_lt_of_le (hidx_lt _ (Or.inr (Or.inr ⟨_, he, Or.inl rfl⟩))) (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (hidx_lt _ (Or.inr (Or.inr ⟨_, he, Or.inr rfl⟩))) (Nat.le_add_right _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  refine ⟨m, C, hfits, hC_le, hC_rb, hC_or, ?_⟩
  intro x hx
  have hinp_get : ∀ (T : Finset (Fin k × Bool)) (hT : suppliedDef E tri T) (l : Fin k × Bool),
      (C.wires (stock.map (fun S => decide (l ∈ S)))).getD (idxOf T hT) false = decide (l ∈ T) := by
    intro T hT l
    have hi : idxOf T hT < (stock.map (fun S => decide (l ∈ S))).length := by
      simp only [List.length_map]
      exact hidx_lt T hT
    rw [wires_getD_input C _ _ hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hidx_get T hT, Option.map_some,
      Option.getD_some]
  by_cases hxM : x ∈ M
  · have hm_eq : m x = upMask tri x := by simp [m, hxM]
    have hsup : suppliedDef E tri (wordDef x (upMask tri x)) :=
      Or.inr (Or.inr ⟨x, hME hxM, Or.inr rfl⟩)
    refine ⟨idxOf _ hsup, lt_of_lt_of_le (hidx_lt _ hsup) (Nat.le_add_right _ _), fun l => ?_⟩
    rw [hm_eq, hinp_get _ hsup l]
  · by_cases hxS : x = eStar
    · have hm_eq : m x = downMask x := by simp [m, hxS, heStarM]
      have hsup : suppliedDef E tri (wordDef x (downMask x)) :=
        Or.inr (Or.inr ⟨x, hxS ▸ heStarE, Or.inl rfl⟩)
      refine ⟨idxOf _ hsup, lt_of_lt_of_le (hidx_lt _ hsup) (Nat.le_add_right _ _), fun l => ?_⟩
      rw [hm_eq, hinp_get _ hsup l]
    · have hm_eq : m x = Finset.univ := by simp [m, hxM, hxS]
      by_cases hxE : x ∈ E
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxE, by simp [hxS, hxM]⟩
        have hxL : x ∈ remList := (Finset.mem_toList (s := R)).mpr hxR
        rcases List.mem_iff_getElem.mp hxL with ⟨r, hr, hrx⟩
        have hr_gates : r < C.gates.length := by simp [C, hr]
        refine ⟨stock.length + r, by rw [hC_size]; omega, fun l => ?_⟩
        let a := idxOf (wordDef x (downMask x)) (Or.inr (Or.inr ⟨x, hxE, Or.inl rfl⟩))
        let b := idxOf (wordDef x (upMask tri x)) (Or.inr (Or.inr ⟨x, hxE, Or.inr rfl⟩))
        have hgr : C.gates[r]'hr_gates = ⟨GateOp.or, [a, b]⟩ := by
          simp only [C, List.getElem_map, hrx, mkGate, hxE, ↓reduceDIte, a, b]
        have ha_lt : a < (stock.map (fun S => decide (l ∈ S))).length := by
          simp only [List.length_map]; exact hidx_lt _ (Or.inr (Or.inr ⟨x, hxE, Or.inl rfl⟩))
        have hb_lt : b < (stock.map (fun S => decide (l ∈ S))).length := by
          simp only [List.length_map]; exact hidx_lt _ (Or.inr (Or.inr ⟨x, hxE, Or.inr rfl⟩))
        have hlen_inp : (stock.map (fun S => decide (l ∈ S))).length = stock.length :=
          List.length_map _
        rw [← hlen_inp, wires_getD_gate_or C _ r hr_gates a b hgr ha_lt hb_lt]
        have hgetA : (stock.map (fun S => decide (l ∈ S))).getD a false =
            decide (l ∈ wordDef x (downMask x)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            hidx_get _ (Or.inr (Or.inr ⟨x, hxE, Or.inl rfl⟩))]
          rfl
        have hgetB : (stock.map (fun S => decide (l ∈ S))).getD b false =
            decide (l ∈ wordDef x (upMask tri x)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            hidx_get _ (Or.inr (Or.inr ⟨x, hxE, Or.inr rfl⟩))]
          rfl
        rw [hgetA, hgetB, hm_eq, ← wordDef_down_union_up tri x, Bool.eq_iff_iff]
        simp [Finset.mem_union]
      · have hsup : suppliedDef E tri (wordDef x Finset.univ) :=
          Or.inr (Or.inl ⟨x, hx, hxE, rfl⟩)
        refine ⟨idxOf _ hsup, lt_of_lt_of_le (hidx_lt _ hsup) (Nat.le_add_right _ _), fun l => ?_⟩
        rw [hm_eq, hinp_get _ hsup l]

lemma lower_bound (hE_card : ∀ e ∈ E, e.card = 2)
    (htri : ∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : Finset (Fin k), f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e)
    (hdiff : ∀ e ∈ E, tri false e ≠ tri true e)
    (stock : List (Finset (Fin k × Bool)))
    (hstock : ∀ T, T ∈ stock ↔ suppliedDef E tri T)
    (d : Nat) (m : Finset (Fin k) → Finset (Fin k)) (C : Circuit)
    (hfits : fitsDef E tri m) (hsz : C.size ≤ d)
    (hw : ∀ x : Finset (Fin k), ¬ holeDef E tri x → ∃ w < stock.length + C.size,
      ∀ l : Fin k × Bool,
        (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false =
          decide (l ∈ wordDef x (m x))) :
    E.card - (E.card / 3 + 1) ≤ d := by
  have hwE : ∀ e : Finset (Fin k), e ∈ E → ∃ w < stock.length + C.size,
      ∀ l : Fin k × Bool,
        (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false =
          decide (l ∈ wordDef e (m e)) :=
    fun e he => hw e (not_hole_of_mem_E hE_card htri hdiff he)
  let wireOf : Finset (Fin k) → Nat := fun e =>
    if h : e ∈ E then Classical.choose (hwE e h) else 0
  have hwire_lt : ∀ e (he : e ∈ E), wireOf e < stock.length + C.size := by
    intro e he; simp only [wireOf, he, ↓reduceDIte]; exact (Classical.choose_spec (hwE e he)).1
  have hwire_ev : ∀ e (he : e ∈ E) (l : Fin k × Bool),
      (C.wires (stock.map (fun T => decide (l ∈ T)))).getD (wireOf e) false =
        decide (l ∈ wordDef e (m e)) := by
    intro e he; simp only [wireOf, he, ↓reduceDIte]; exact (Classical.choose_spec (hwE e he)).2
  have hwire_inj : Set.InjOn wireOf E := by
    intro e1 he1 e2 he2 heq
    by_contra hne
    rcases hfits e1 e2 (not_hole_of_mem_E hE_card htri hdiff he1)
      (not_hole_of_mem_E hE_card htri hdiff he2) hne with ⟨j, hj1, hj2, hjiff⟩
    let l : Fin k × Bool := (j, decide (j ∈ e1))
    have h1 := hwire_ev e1 he1 l
    have h2 := hwire_ev e2 he2 l
    rw [heq] at h1
    have hdec : decide (l ∈ wordDef e1 (m e1)) = decide (l ∈ wordDef e2 (m e2)) :=
      h1.symm.trans h2
    have hmem1 : l ∈ wordDef e1 (m e1) := (mem_wordDef e1 (m e1) l).mpr ⟨hj1, rfl⟩
    have hmem2 : l ∈ wordDef e2 (m e2) := (decide_eq_decide.mp hdec).mp hmem1
    have heq_b : decide (j ∈ e1) = decide (j ∈ e2) := ((mem_wordDef e2 (m e2) l).mp hmem2).2
    have hiff' : j ∈ e1 ↔ j ∈ e2 := decide_eq_decide.mp heq_b
    tauto
  let Ein := E.filter (fun e => wireOf e < stock.length)
  let Egate := E.filter (fun e => stock.length ≤ wireOf e)
  have hE_split : Ein.card + Egate.card = E.card := by
    have hdisj : Disjoint Ein Egate := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      omega
    have hunion : Ein ∪ Egate = E := by
      ext e
      simp only [Ein, Egate, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : wireOf e < stock.length
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hEgate_le : Egate.card ≤ C.size := by
    have hinj : Set.InjOn wireOf Egate :=
      hwire_inj.mono (Finset.filter_subset _ E)
    have hsub : Egate.image wireOf ⊆ Finset.Ico stock.length (stock.length + C.size) := by
      intro w hw'
      rcases Finset.mem_image.mp hw' with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heE, hge⟩
      exact Finset.mem_Ico.mpr ⟨hge, hwire_lt e heE⟩
    calc Egate.card = (Egate.image wireOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico stock.length (stock.length + C.size)).card := Finset.card_le_card hsub
      _ = C.size := by simp [Nat.card_Ico]
  have hEin_class : ∀ e ∈ Ein, m e = downMask e ∨ m e = upMask tri e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hlt⟩
    let T := stock[wireOf e]'hlt
    have hT_sup : suppliedDef E tri T := (hstock T).mp (List.getElem_mem hlt)
    have hword_eq : wordDef e (m e) = T := by
      ext l
      have h1 := hwire_ev e heE l
      have hi : wireOf e < (stock.map (fun S => decide (l ∈ S))).length := by
        simp only [List.length_map]; exact hlt
      rw [wires_getD_input C _ _ hi] at h1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some] at h1
      exact decide_eq_decide.mp h1.symm
    rcases hT_sup with ⟨⟨v, b⟩, hT⟩ | ⟨x, _, hxnotE, hT⟩ | ⟨e', he'E, hT | hT⟩
    · rw [hT] at hword_eq
      have hme_sub : ∀ j ∈ m e, j = v := by
        intro j hj
        have hm : (j, decide (j ∈ e)) ∈ wordDef e (m e) := (mem_wordDef e (m e) _).mpr ⟨hj, rfl⟩
        rw [hword_eq, Finset.mem_singleton] at hm
        exact congrArg Prod.fst hm
      rcases exists_edge_same_mem hE_card htri hdiff heE v with ⟨e', he'E, hne, hsame⟩
      rcases hfits e e' (not_hole_of_mem_E hE_card htri hdiff heE)
        (not_hole_of_mem_E hE_card htri hdiff he'E) hne.symm with ⟨j, hj1, _, hjiff⟩
      have hjv : j = v := hme_sub j hj1
      subst hjv
      tauto
    · rw [hT] at hword_eq
      rcases (wordDef_eq_iff e x (m e) Finset.univ).mp hword_eq with ⟨hme_u, hiff⟩
      have hex : e = x := Finset.ext (fun j => hiff j (by rw [hme_u]; exact Finset.mem_univ j))
      exact absurd (hex ▸ heE) hxnotE
    · rw [hT] at hword_eq
      rcases (wordDef_eq_iff e e' (m e) (downMask e')).mp hword_eq with ⟨hme_eq, hiff⟩
      have hsub : e ⊆ e' := by
        intro v hve
        by_contra hve'
        have hvm : v ∈ m e := by
          rw [hme_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hve'⟩
        exact hve' ((hiff v hvm).mp hve)
      have hee' : e = e' :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hE_card e heE, hE_card e' he'E])
      left; rw [hme_eq, hee']
    · rw [hT] at hword_eq
      rcases (wordDef_eq_iff e e' (m e) (upMask tri e')).mp hword_eq with ⟨hme_eq, hiff⟩
      have hsub : e' ⊆ e := by
        intro v hve'
        have hvm : v ∈ m e := by
          rw [hme_eq]
          simp only [upMask, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
          intro _; exact hve'
        exact (hiff v hvm).mpr hve'
      have hee' : e' = e :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hE_card e heE, hE_card e' he'E])
      right; rw [hme_eq, hee']
  let Edown := Ein.filter (fun e => m e = downMask e)
  let Eup := Ein.filter (fun e => m e = upMask tri e)
  have hEin_sub : Ein ⊆ Edown ∪ Eup := by
    intro e he
    rcases hEin_class e he with hd' | hu'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hd'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hu'⟩)
  have hEdown_le : Edown.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e1 he1 e2 he2
    by_contra hne
    rcases Finset.mem_filter.mp he1 with ⟨he1in, hm1⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2in, hm2⟩
    have he1E : e1 ∈ E := (Finset.mem_filter.mp he1in).1
    have he2E : e2 ∈ E := (Finset.mem_filter.mp he2in).1
    rcases hfits e1 e2 (not_hole_of_mem_E hE_card htri hdiff he1E)
      (not_hole_of_mem_E hE_card htri hdiff he2E) hne with ⟨j, hj1, hj2, hjiff⟩
    rw [hm1] at hj1
    rw [hm2] at hj2
    have hnot1 : j ∉ e1 := (Finset.mem_sdiff.mp hj1).2
    have hnot2 : j ∉ e2 := (Finset.mem_sdiff.mp hj2).2
    tauto
  have hEup_inj : Set.InjOn (tri false) Eup := by
    intro e1 he1 e2 he2 hteq
    by_contra hne
    rcases Finset.mem_filter.mp he1 with ⟨he1in, hm1⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2in, hm2⟩
    have he1E : e1 ∈ E := (Finset.mem_filter.mp he1in).1
    have he2E : e2 ∈ E := (Finset.mem_filter.mp he2in).1
    rcases hfits e1 e2 (not_hole_of_mem_E hE_card htri hdiff he1E)
      (not_hole_of_mem_E hE_card htri hdiff he2E) hne with ⟨j, hj1, hj2, hjiff⟩
    rw [hm1] at hj1
    rw [hm2] at hj2
    by_cases hj_e1 : j ∈ e1
    · have hj_not2 : j ∉ e2 := hjiff.mp hj_e1
      have hj_t2 : j ∈ tri false e2 := hteq ▸ (htri false e1 he1E).2.1 hj_e1
      have hbad : j ∈ (tri false e2 ∪ tri true e2) \ e2 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hj_t2, hj_not2⟩
      exact (Finset.mem_sdiff.mp hj2).2 hbad
    · have hj_e2 : j ∈ e2 := by tauto
      have hj_t1 : j ∈ tri false e1 := hteq.symm ▸ (htri false e2 he2E).2.1 hj_e2
      have hbad : j ∈ (tri false e1 ∪ tri true e1) \ e1 :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hj_t1, hj_e1⟩
      exact (Finset.mem_sdiff.mp hj1).2 hbad
  have hEup_le : Eup.card ≤ E.card / 3 := by
    have hsub : Eup ⊆ E := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h3 := card_E_eq_three_mul hE_card htri false
    calc Eup.card = (Eup.image (tri false)).card := (Finset.card_image_of_injOn hEup_inj).symm
      _ ≤ (E.image (tri false)).card := Finset.card_le_card (Finset.image_subset_image hsub)
      _ = E.card / 3 := by omega
  have hEin_le : Ein.card ≤ E.card / 3 + 1 := by
    calc Ein.card ≤ (Edown ∪ Eup).card := Finset.card_le_card hEin_sub
      _ ≤ Edown.card + Eup.card := Finset.card_union_le Edown Eup
      _ ≤ E.card / 3 + 1 := by omega
  omega

end TriStruct

end

end PEqualNP.Outside.L_lib_1778_aux

theorem PEqualNP.Outside.L_lib_1778 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, let V := Fin k
  let W := Finset V
  ∀ (E : Finset W) (tri : Bool → W → W),
    E.Nonempty → (∀ e ∈ E, e.card = 2) →
    (∀ b e, e ∈ E → (tri b e).card = 3 ∧ e ⊆ tri b e ∧
      ∀ f : W, f.card = 2 → f ⊆ tri b e → f ∈ E ∧ tri b f = tri b e) →
    (∀ e ∈ E, tri false e ≠ tri true e) →
    let hole := fun (x : W) => x = ∅ ∨ x.card = 1 ∨ ∃ e ∈ E,
      x = tri false e ∨ x = tri true e ∨ x = tri false e ∪ tri true e
    let fits := fun (keep : Bool → W → W) => ∀ x y : W, ¬ hole x → ¬ hole y → x ≠ y →
      ∃ j ∈ keep false x, j ∈ keep true y ∧ (j ∈ x ↔ j ∉ y)
    let L := V × Bool
    let word := fun (x M : W) => Finset.univ.filter (fun l : L => l.1 ∈ M ∧ l.2 = decide (l.1 ∈ x))
    let full := (Finset.univ : W)
    let supplied := fun (T : Finset L) =>
      (∃ l : L, T = {l}) ∨ (∃ x : W, ¬ hole x ∧ x ∉ E ∧ T = word x full) ∨
      ∃ e ∈ E, T = word e (full \ e) ∨
        T = word e (full \ ((tri false e ∪ tri true e) \ e))
    ∀ (stock : List (Finset L)), (∀ T, T ∈ stock ↔ supplied T) →
    ∀ d : Nat, (∃ (m : W → W) (C : PEqualNP.CircuitLowerBounds.Circuit),
      fits (fun _ => m) ∧ C.size ≤ d ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack stock.length C ∧
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ x : W, ¬ hole x → ∃ w < stock.length + C.size, ∀ l : L,
        (C.wires (stock.map (fun T => decide (l ∈ T)))).getD w false = decide (l ∈ word x (m x))) ↔
      E.card - (E.card/3 + 1) ≤ d := by
  intro k V W E tri hE_ne hE_card htri hdiff hole fits L word full supplied stock hstock d
  have hword_eq : ∀ x M : W, word x M = PEqualNP.Outside.L_lib_1778_aux.wordDef x M := by
    intro x M
    ext ⟨j, b⟩
    simp only [word, PEqualNP.Outside.L_lib_1778_aux.wordDef, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hj, hb⟩
      exact ⟨hj, hb.trans (decide_eq_decide.mpr Iff.rfl)⟩
    · rintro ⟨hj, hb⟩
      exact ⟨hj, hb.trans (decide_eq_decide.mpr Iff.rfl)⟩
  have hhole_iff : ∀ x : W, hole x ↔ PEqualNP.Outside.L_lib_1778_aux.holeDef E tri x := by
    intro x
    dsimp only [hole, PEqualNP.Outside.L_lib_1778_aux.holeDef]
    convert Iff.rfl
  have hfits_iff : ∀ m : W → W, fits (fun _ => m) ↔ PEqualNP.Outside.L_lib_1778_aux.fitsDef E tri m := by
    intro m
    dsimp only [fits, PEqualNP.Outside.L_lib_1778_aux.fitsDef]
    simp only [hhole_iff]
    exact Iff.rfl
  have hsup_iff : ∀ T, supplied T ↔ PEqualNP.Outside.L_lib_1778_aux.suppliedDef E tri T := by
    intro T
    dsimp only [supplied, PEqualNP.Outside.L_lib_1778_aux.suppliedDef,
      PEqualNP.Outside.L_lib_1778_aux.downMask, PEqualNP.Outside.L_lib_1778_aux.upMask, full]
    simp only [hhole_iff, hword_eq]
    convert Iff.rfl
  have hstock' : ∀ T, T ∈ stock ↔ PEqualNP.Outside.L_lib_1778_aux.suppliedDef E tri T :=
    fun T => (hstock T).trans (hsup_iff T)
  constructor
  · rintro ⟨m, C, hfits, hsz, _, _, hw⟩
    apply PEqualNP.Outside.L_lib_1778_aux.lower_bound hE_card htri hdiff stock hstock' d m C
      ((hfits_iff m).mp hfits) hsz
    intro x hx
    rcases hw x (mt (hhole_iff x).mp hx) with ⟨w, hwlt, hwev⟩
    refine ⟨w, hwlt, fun l => ?_⟩
    have h1 := hwev l
    rw [hword_eq] at h1
    convert h1 using 1
    · congr 1
      apply congrArg C.wires
      apply List.map_congr_left
      intro T _
      exact decide_eq_decide.mpr Iff.rfl
    · exact decide_eq_decide.mpr Iff.rfl
  · intro hd
    rcases PEqualNP.Outside.L_lib_1778_aux.upper_bound hE_ne hE_card htri hdiff stock hstock' d hd with
      ⟨m, C, hfits, hsz, hrb, hor, hw⟩
    refine ⟨m, C, (hfits_iff m).mpr hfits, hsz, hrb, hor, fun x hx => ?_⟩
    rcases hw x (mt (hhole_iff x).mpr hx) with ⟨w, hwlt, hwev⟩
    refine ⟨w, hwlt, fun l => ?_⟩
    have h1 := hwev l
    rw [← hword_eq] at h1
    convert h1 using 1
    · congr 1
      apply congrArg C.wires
      apply List.map_congr_left
      intro T _
      exact decide_eq_decide.mpr Iff.rfl
    · exact decide_eq_decide.mpr Iff.rfl
