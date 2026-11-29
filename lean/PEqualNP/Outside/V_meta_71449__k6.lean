import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_71449__k6_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetFn (x : Fin 6 → Bool) : Bool :=
  (17215835175425592512 : ℕ).testBit (tableIndex x)

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.and, [0, 5]⟩,
      ⟨GateOp.or, [6, 1]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.and, [4, 0]⟩,
      ⟨GateOp.and, [8, 7]⟩,
      ⟨GateOp.or, [10, 9]⟩
    ]
    output := 11 }

theorem upper_ok : HasCircuitSize 6 targetFn 6 := by
  refine ⟨C0, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def wiresFrom (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresFrom (gs₁ ++ gs₂) x = wiresFrom gs₂ (wiresFrom gs₁ x) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x =
      wiresFrom gs x ++ [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem length_wiresFrom (gs : List Gate) (x : List Bool) :
    (wiresFrom gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wiresFrom]
  | append_singleton gs g ih =>
    rw [wiresFrom_snoc, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    omega

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def usedInputs (g : Gate) : List ℕ :=
  if isNotOp g.op then g.inputs.take 1 else g.inputs

theorem gate_eval_eq_of_used (g : Gate) (V₁ V₂ : List Bool)
    (h : ∀ a ∈ usedInputs g, V₁.getD a false = V₂.getD a false) :
    g.op.eval (g.inputs.map fun i => V₁.getD i false) =
      g.op.eval (g.inputs.map fun i => V₂.getD i false) := by
  cases hop : g.op with
  | not =>
    cases hgi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons a t =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      have ha : a ∈ usedInputs g := by simp [usedInputs, isNotOp, hop, hgi]
      rw [h a ha]
  | and =>
    have hmap : (g.inputs.map fun i => V₁.getD i false) = (g.inputs.map fun i => V₂.getD i false) :=
      List.map_congr_left (fun a ha => h a (by simp [usedInputs, isNotOp, hop, ha]))
    rw [hmap]
  | or =>
    have hmap : (g.inputs.map fun i => V₁.getD i false) = (g.inputs.map fun i => V₂.getD i false) :=
      List.map_congr_left (fun a ha => h a (by simp [usedInputs, isNotOp, hop, ha]))
    rw [hmap]
  | mod m =>
    have hmap : (g.inputs.map fun i => V₁.getD i false) = (g.inputs.map fun i => V₂.getD i false) :=
      List.map_congr_left (fun a ha => h a (by simp [usedInputs, isNotOp, hop, ha]))
    rw [hmap]
  | maj =>
    have hmap : (g.inputs.map fun i => V₁.getD i false) = (g.inputs.map fun i => V₂.getD i false) :=
      List.map_congr_left (fun a ha => h a (by simp [usedInputs, isNotOp, hop, ha]))
    rw [hmap]

def nonNotCount (gs : List Gate) : ℕ :=
  (gs.filter fun g => !isNotOp g.op).length

theorem nonNotCount_append (gs₁ gs₂ : List Gate) :
    nonNotCount (gs₁ ++ gs₂) = nonNotCount gs₁ + nonNotCount gs₂ := by
  simp [nonNotCount, List.filter_append]

theorem nonNotCount_le_length (gs : List Gate) : nonNotCount gs ≤ gs.length :=
  List.length_filter_le _ _

theorem all_nonNot_of_eq (gs : List Gate) (heq : nonNotCount gs = gs.length) :
    ∀ g ∈ gs, isNotOp g.op = false := by
  simp [nonNotCount] at heq
  exact heq

def needAt (n : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], S => S
  | g :: gs, S =>
    let S' := needAt (n + 1) gs S
    if n ∈ S' then S'.erase n ∪ (usedInputs g).toFinset else S'

theorem needAt_snoc (n : ℕ) (gs : List Gate) (g : Gate) (S : Finset ℕ) :
    needAt n (gs ++ [g]) S =
      if n + gs.length ∈ S then needAt n gs (S.erase (n + gs.length) ∪ (usedInputs g).toFinset)
      else needAt n gs S := by
  induction gs generalizing n with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, needAt]; rfl
  | cons h t ih =>
    simp only [List.cons_append, List.length_cons, needAt]
    have heq : n + (t.length + 1) = (n + 1) + t.length := by omega
    rw [heq, ih (n + 1)]
    split_ifs <;> rfl

theorem needAt_union (n : ℕ) (gs : List Gate) (A B : Finset ℕ) :
    needAt n gs (A ∪ B) = needAt n gs A ∪ needAt n gs B := by
  induction gs using List.reverseRecOn generalizing A B with
  | nil => simp [needAt]
  | append_singleton gs g ih =>
    rw [needAt_snoc, needAt_snoc, needAt_snoc]
    by_cases ha : n + gs.length ∈ A <;> by_cases hb : n + gs.length ∈ B
    · have hab : n + gs.length ∈ A ∪ B := Finset.mem_union_left _ ha
      simp only [ha, hb, hab, ↓reduceIte]
      have hset : (A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset =
          (A.erase (n + gs.length) ∪ (usedInputs g).toFinset) ∪ (B.erase (n + gs.length) ∪ (usedInputs g).toFinset) := by
        ext x; simp [Finset.mem_erase, Finset.mem_union]; tauto
      rw [hset, ih]
    · have hab : n + gs.length ∈ A ∪ B := Finset.mem_union_left _ ha
      simp only [ha, hb, hab, ↓reduceIte]
      have hset : (A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset =
          (A.erase (n + gs.length) ∪ (usedInputs g).toFinset) ∪ B := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨hne, hx | hx⟩ | hx)
          · exact Or.inl (Or.inl ⟨hne, hx⟩)
          · exact Or.inr hx
          · exact Or.inl (Or.inr hx)
        · rintro ((⟨hne, hx⟩ | hx) | hx)
          · exact Or.inl ⟨hne, Or.inl hx⟩
          · exact Or.inr hx
          · exact Or.inl ⟨fun h => hb (h ▸ hx), Or.inr hx⟩
      rw [hset, ih]
    · have hab : n + gs.length ∈ A ∪ B := Finset.mem_union_right _ hb
      simp only [ha, hb, hab, ↓reduceIte]
      have hset : (A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset =
          A ∪ (B.erase (n + gs.length) ∪ (usedInputs g).toFinset) := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨hne, hx | hx⟩ | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inl ⟨hne, hx⟩)
          · exact Or.inr (Or.inr hx)
        · rintro (hx | (⟨hne, hx⟩ | hx))
          · exact Or.inl ⟨fun h => ha (h ▸ hx), Or.inl hx⟩
          · exact Or.inl ⟨hne, Or.inr hx⟩
          · exact Or.inr hx
      rw [hset, ih]
    · have hab : n + gs.length ∉ A ∪ B := by simp [ha, hb]
      simp only [ha, hb, hab, ↓reduceIte]
      exact ih A B

theorem needAt_card_le (n : ℕ) (gs : List Gate)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (S : Finset ℕ) :
    (needAt n gs S).card ≤ S.card + nonNotCount gs := by
  induction gs using List.reverseRecOn generalizing S with
  | nil => simp [needAt, nonNotCount]
  | append_singleton gs g ih =>
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' h => hf g' (List.mem_append_left _ h)
    have hgm := hf g (by simp)
    rw [needAt_snoc, nonNotCount_append]
    split_ifs with hmem
    · have hih := ih hgs (S.erase (n + gs.length) ∪ (usedInputs g).toFinset)
      have h1 := Finset.card_union_le (S.erase (n + gs.length)) (usedInputs g).toFinset
      have h2 := Finset.card_erase_of_mem hmem
      have h3 := List.toFinset_card_le (usedInputs g)
      have h4 : 0 < S.card := Finset.card_pos.2 ⟨_, hmem⟩
      cases hop : g.op with
      | not =>
        have hlen : (usedInputs g).length ≤ 1 := by simp [usedInputs, isNotOp, hop]
        have hnn : nonNotCount [g] = 0 := by simp [nonNotCount, isNotOp, hop]
        omega
      | and =>
        have hlen : (usedInputs g).length ≤ 2 := by simp [usedInputs, isNotOp, hop]; exact hgm.2
        have hnn : nonNotCount [g] = 1 := by simp [nonNotCount, isNotOp, hop]
        omega
      | or =>
        have hlen : (usedInputs g).length ≤ 2 := by simp [usedInputs, isNotOp, hop]; exact hgm.2
        have hnn : nonNotCount [g] = 1 := by simp [nonNotCount, isNotOp, hop]
        omega
      | mod m => have hbad := hgm.1; simp [hop] at hbad
      | maj => have hbad := hgm.1; simp [hop] at hbad
    · have hih := ih hgs S
      omega

theorem needAt_sound (n : ℕ) (gs : List Gate) (S : Finset ℕ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (hxy : ∀ i ∈ needAt n gs S, x.getD i false = y.getD i false) :
    ∀ i ∈ S, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn generalizing S with
  | nil =>
    simp only [needAt, wiresFrom, List.foldl_nil] at hxy ⊢
    exact hxy
  | append_singleton gs g ih =>
    rw [needAt_snoc] at hxy
    intro i hi
    rw [wiresFrom_snoc, getD_snoc, length_wiresFrom, hx]
    rw [wiresFrom_snoc, getD_snoc, length_wiresFrom, hy]
    split_ifs at hxy with hmem
    · have H := ih (S.erase (n + gs.length) ∪ (usedInputs g).toFinset) hxy
      split_ifs with hk
      · exact gate_eval_eq_of_used g _ _ (fun a ha => H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha)))
      · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · have hk : i ≠ n + gs.length := fun h => hmem (h ▸ hi)
      simp only [hk, ↓reduceIte]
      exact ih S hxy i hi

theorem tight_disjoint (n : ℕ) (gs : List Gate)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ A B : Finset ℕ, (needAt n gs (A ∪ B)).card = A.card + B.card + gs.length →
      Disjoint (needAt n gs A) (needAt n gs B) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro A B hcard
    simp only [needAt, List.length_nil, Nat.add_zero] at hcard ⊢
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hu := Finset.card_union_add_card_inter A B
    have h0 : (A ∩ B).card = 0 := by omega
    exact Finset.card_eq_zero.1 h0
  | append_singleton gs g ih =>
    intro A B hcard
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' h => hf g' (List.mem_append_left _ h)
    have hgsf : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' h => ⟨by rcases (hgs g' h).1 with h1 | h1; exact Or.inl h1; exact Or.inr (Or.inl h1), (hgs g' h).2⟩
    have hgm := hf g (by simp)
    have hnot : isNotOp g.op = false := by
      have hg1 := hgm.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1
      rcases hg1 with h1 | h1 <;> simp [isNotOp, h1]
    have hule : (usedInputs g).toFinset.card ≤ 2 := by
      simp only [usedInputs, hnot, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (List.toFinset_card_le g.inputs) hgm.2
    have hnn_gs : nonNotCount gs ≤ gs.length := nonNotCount_le_length gs
    have hAB_le := Finset.card_union_le A B
    have hk_in : (n + gs.length) ∈ A ∪ B := by
      by_contra hnotmem
      rw [needAt_snoc] at hcard
      simp only [hnotmem, ↓reduceIte, List.length_append, List.length_singleton] at hcard
      have h1 := needAt_card_le n gs hgsf (A ∪ B)
      omega
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hpos : 0 < (A ∩ B).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      have hu := Finset.card_union_add_card_inter A B
      rw [needAt_snoc] at hcard
      simp only [hk_in, ↓reduceIte, List.length_append, List.length_singleton] at hcard
      have h1 := needAt_card_le n gs hgsf ((A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset)
      have h2 := Finset.card_union_le ((A ∪ B).erase (n + gs.length)) (usedInputs g).toFinset
      have h3 := Finset.card_erase_of_mem hk_in
      have h4 : 0 < (A ∪ B).card := Finset.card_pos.2 ⟨_, hk_in⟩
      omega
    rw [needAt_snoc, needAt_snoc]
    rcases Finset.mem_union.1 hk_in with hkA | hkB
    · have hkB : (n + gs.length) ∉ B := Finset.disjoint_left.1 hdisjAB hkA
      simp only [hkA, hkB, ↓reduceIte]
      have hset : (A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset = (A.erase (n + gs.length) ∪ (usedInputs g).toFinset) ∪ B := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨hne, hx | hx⟩ | hx)
          · exact Or.inl (Or.inl ⟨hne, hx⟩)
          · exact Or.inr hx
          · exact Or.inl (Or.inr hx)
        · rintro ((⟨hne, hx⟩ | hx) | hx)
          · exact Or.inl ⟨hne, Or.inl hx⟩
          · exact Or.inr hx
          · exact Or.inl ⟨fun h => hkB (h ▸ hx), Or.inr hx⟩
      rw [needAt_snoc] at hcard
      simp only [hk_in, ↓reduceIte, List.length_append, List.length_singleton, hset] at hcard
      have h1 := needAt_card_le n gs hgsf ((A.erase (n + gs.length) ∪ (usedInputs g).toFinset) ∪ B)
      have h2 := Finset.card_union_le (A.erase (n + gs.length) ∪ (usedInputs g).toFinset) B
      have h3 := Finset.card_union_le (A.erase (n + gs.length)) (usedInputs g).toFinset
      have h4 := Finset.card_erase_of_mem hkA
      have h5 : 0 < A.card := Finset.card_pos.2 ⟨_, hkA⟩
      have heq : (needAt n gs ((A.erase (n + gs.length) ∪ (usedInputs g).toFinset) ∪ B)).card =
          (A.erase (n + gs.length) ∪ (usedInputs g).toFinset).card + B.card + gs.length := by omega
      exact ih hgs (A.erase (n + gs.length) ∪ (usedInputs g).toFinset) B heq
    · have hkA : (n + gs.length) ∉ A := Finset.disjoint_right.1 hdisjAB hkB
      simp only [hkA, hkB, ↓reduceIte]
      have hset : (A ∪ B).erase (n + gs.length) ∪ (usedInputs g).toFinset = A ∪ (B.erase (n + gs.length) ∪ (usedInputs g).toFinset) := by
        ext x; simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨hne, hx | hx⟩ | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inl ⟨hne, hx⟩)
          · exact Or.inr (Or.inr hx)
        · rintro (hx | (⟨hne, hx⟩ | hx))
          · exact Or.inl ⟨fun h => hkA (h ▸ hx), Or.inl hx⟩
          · exact Or.inl ⟨hne, Or.inr hx⟩
          · exact Or.inr hx
      rw [needAt_snoc] at hcard
      simp only [hk_in, ↓reduceIte, List.length_append, List.length_singleton, hset] at hcard
      have h1 := needAt_card_le n gs hgsf (A ∪ (B.erase (n + gs.length) ∪ (usedInputs g).toFinset))
      have h2 := Finset.card_union_le A (B.erase (n + gs.length) ∪ (usedInputs g).toFinset)
      have h3 := Finset.card_union_le (B.erase (n + gs.length)) (usedInputs g).toFinset
      have h4 := Finset.card_erase_of_mem hkB
      have h5 : 0 < B.card := Finset.card_pos.2 ⟨_, hkB⟩
      have heq : (needAt n gs (A ∪ (B.erase (n + gs.length) ∪ (usedInputs g).toFinset))).card =
          A.card + (B.erase (n + gs.length) ∪ (usedInputs g).toFinset).card + gs.length := by omega
      exact ih hgs A (B.erase (n + gs.length) ∪ (usedInputs g).toFinset) heq

theorem tight_top_split (n : ℕ) (gs : List Gate) (g : Gate) (o : ℕ)
    (hf : ∀ g' ∈ gs ++ [g], g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2)
    (hcard : (needAt n (gs ++ [g]) {o}).card = 1 + (gs ++ [g]).length) :
    o = n + gs.length ∧
    ∃ a b : ℕ, a ≠ b ∧ g.inputs.toFinset = {a, b} ∧
      Disjoint (needAt n gs {a}) (needAt n gs {b}) ∧
      needAt n gs {a} ∪ needAt n gs {b} = needAt n (gs ++ [g]) {o} ∧
      (needAt n gs {a}).Nonempty ∧ (needAt n gs {b}).Nonempty := by
  have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
    fun g' h => hf g' (List.mem_append_left _ h)
  have hgsf : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
    fun g' h => ⟨by have h1 := (hgs g' h).1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢; rcases h1 with h1 | h1; exact Or.inl h1; exact Or.inr (Or.inl h1), (hgs g' h).2⟩
  have hgm := hf g (by simp)
  have hnot : isNotOp g.op = false := by
    have h1 := hgm.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h1 | h1 <;> simp [isNotOp, h1]
  have hused : (usedInputs g).toFinset = g.inputs.toFinset := by simp [usedInputs, hnot]
  have hnn : nonNotCount gs ≤ gs.length := nonNotCount_le_length gs
  have ho : o = n + gs.length := by
    by_contra hne
    have hnm : n + gs.length ∉ ({o} : Finset ℕ) := by simp [Ne.symm hne]
    rw [needAt_snoc] at hcard
    simp only [hnm, ↓reduceIte, List.length_append, List.length_singleton] at hcard
    have h1 := needAt_card_le n gs hgsf {o}
    simp only [Finset.card_singleton] at h1; omega
  have hstep : needAt n (gs ++ [g]) {o} = needAt n gs g.inputs.toFinset := by
    rw [needAt_snoc, ho]; simp [hused]
  have hUcard : g.inputs.toFinset.card = 2 := by
    have hle : g.inputs.toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hgm.2
    have h1 := needAt_card_le n gs hgsf g.inputs.toFinset
    rw [hstep, List.length_append, List.length_singleton] at hcard
    omega
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.1 hUcard
  have hneed_eq : needAt n gs {a} ∪ needAt n gs {b} = needAt n (gs ++ [g]) {o} := by
    rw [hstep, hpair, ← needAt_union]; rfl
  have hdisj : Disjoint (needAt n gs {a}) (needAt n gs {b}) := by
    apply tight_disjoint n gs hgs {a} {b}
    have hpair' : ({a} : Finset ℕ) ∪ {b} = g.inputs.toFinset := by rw [hpair]; rfl
    rw [hpair', ← hstep, hcard, Finset.card_singleton, Finset.card_singleton, List.length_append, List.length_singleton]
    omega
  have hsum_card : (needAt n gs {a}).card + (needAt n gs {b}).card = 2 + gs.length := by
    rw [← Finset.card_union_of_disjoint hdisj, hneed_eq, hcard, List.length_append, List.length_singleton]; omega
  have ha_ne : (needAt n gs {a}).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := needAt_card_le n gs hgsf {b}
    simp only [h, Finset.card_empty, Finset.card_singleton] at hsum_card h1
    omega
  have hb_ne : (needAt n gs {b}).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := needAt_card_le n gs hgsf {a}
    simp only [h, Finset.card_empty, Finset.card_singleton] at hsum_card h1
    omega
  exact ⟨ho, a, b, hab, hpair, hdisj, hneed_eq, ha_ne, hb_ne⟩

theorem gate_eval_pair (g : Gate) (a b : ℕ) (hpair : g.inputs.toFinset = {a, b}) (V : List Bool) :
    (g.op = GateOp.and → g.op.eval (g.inputs.map fun i => V.getD i false) = (V.getD a false && V.getD b false)) ∧
    (g.op = GateOp.or → g.op.eval (g.inputs.map fun i => V.getD i false) = (V.getD a false || V.getD b false)) := by
  constructor
  · intro hand
    rw [hand]; simp only [GateOp.eval]
    apply Bool.eq_iff_iff.2
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, id_eq, Bool.and_eq_true]
    constructor
    · intro hall
      exact ⟨hall a (List.mem_toFinset.1 (by rw [hpair]; simp)),
             hall b (List.mem_toFinset.1 (by rw [hpair]; simp))⟩
    · rintro ⟨ha, hb⟩ x hx
      have hx' : x ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; exact List.mem_toFinset.2 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> assumption
  · intro hor
    rw [hor]; simp only [GateOp.eval]
    apply Bool.eq_iff_iff.2
    simp only [List.any_map, List.any_eq_true, Function.comp_apply, id_eq, Bool.or_eq_true]
    constructor
    · rintro ⟨x, hx, hxv⟩
      have hx' : x ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; exact List.mem_toFinset.2 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl; exact Or.inl hxv; exact Or.inr hxv
    · rintro (ha | hb)
      · exact ⟨a, List.mem_toFinset.1 (by rw [hpair]; simp), ha⟩
      · exact ⟨b, List.mem_toFinset.1 (by rw [hpair]; simp), hb⟩

def vec (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i.val

theorem ofFn_getD_eq (x : Fin 6 → Bool) (k : ℕ) :
    (List.ofFn x).getD k false = if h : k < 6 then x ⟨k, h⟩ else false := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem mem_needAt_of_diff (C : Circuit) (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = targetFn x)
    (idx m₁ m₂ : ℕ)
    (hdiff : targetFn (vec m₁) ≠ targetFn (vec m₂))
    (hagree : ∀ k : Fin 6, k.val ≠ idx → (vec m₁) k = (vec m₂) k) :
    idx ∈ needAt 6 C.gates {C.output} := by
  by_contra hnot
  have hxy : ∀ i ∈ needAt 6 C.gates {C.output},
      (List.ofFn (vec m₁)).getD i false = (List.ofFn (vec m₂)).getD i false := by
    intro i hi
    rw [ofFn_getD_eq, ofFn_getD_eq]
    split_ifs with hlt
    · exact hagree ⟨i, hlt⟩ (fun h => hnot (h ▸ hi))
    · rfl
  have hs := needAt_sound 6 C.gates {C.output} (List.ofFn (vec m₁)) (List.ofFn (vec m₂))
    (by simp) (by simp) hxy C.output (by simp)
  have he1 : (wiresFrom C.gates (List.ofFn (vec m₁))).getD C.output false = targetFn (vec m₁) := heval (vec m₁)
  have he2 : (wiresFrom C.gates (List.ofFn (vec m₂))).getD C.output false = targetFn (vec m₂) := heval (vec m₂)
  rw [he1, he2] at hs
  exact hdiff hs

theorem no_split_71449 (U V : Finset ℕ) (hdisj : Disjoint U V)
    (hun : U ∪ V = {0, 1, 2, 3, 4, 5}) (hUne : U.Nonempty) (hVne : V.Nonempty)
    (fa fb : (Fin 6 → Bool) → Bool)
    (hfa : ∀ x y : Fin 6 → Bool, (∀ i ∈ U, (List.ofFn x).getD i false = (List.ofFn y).getD i false) → fa x = fa y)
    (hfb : ∀ x y : Fin 6 → Bool, (∀ i ∈ V, (List.ofFn x).getD i false = (List.ofFn y).getD i false) → fb x = fb y)
    (hrel : (∀ x, (fa x && fb x) = targetFn x) ∨ (∀ x, (fa x || fb x) = targetFn x)) : False := by
  have hmem6 : ∀ k : ℕ, k ∈ U ∨ k ∈ V ↔ k ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := fun k => by
    rw [← hun, Finset.mem_union]
  have hmix_fa : ∀ x y : Fin 6 → Bool, fa (fun k => if k.val ∈ U then x k else y k) = fa x := by
    intro x y
    apply hfa
    intro i hi
    rw [ofFn_getD_eq, ofFn_getD_eq]
    by_cases hlt : i < 6
    · simp only [hlt, ↓reduceDIte, hi, ↓reduceIte]
    · simp only [hlt, ↓reduceDIte]
  have hmix_fb : ∀ x y : Fin 6 → Bool, fb (fun k => if k.val ∈ U then x k else y k) = fb y := by
    intro x y
    apply hfb
    intro i hi
    rw [ofFn_getD_eq, ofFn_getD_eq]
    by_cases hlt : i < 6
    · have hni : i ∉ U := Finset.disjoint_right.1 hdisj hi
      simp only [hlt, ↓reduceDIte, hni, ↓reduceIte]
    · simp only [hlt, ↓reduceDIte]
  have hdone : ∀ (h01 : (0 ∈ U ↔ 1 ∈ U)) (h02 : (0 ∈ U ↔ 2 ∈ U)) (h03 : (0 ∈ U ↔ 3 ∈ U))
      (h04 : (0 ∈ U ↔ 4 ∈ U)) (h05 : (0 ∈ U ↔ 5 ∈ U)), False := by
    intro h01 h02 h03 h04 h05
    by_cases h0 : 0 ∈ U
    · obtain ⟨v, hv⟩ := hVne
      have hv6 : v ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := (hmem6 v).1 (Or.inr hv)
      have hvnU : v ∉ U := Finset.disjoint_right.1 hdisj hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv6
      rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hvnU h0
      · exact hvnU (h01.1 h0)
      · exact hvnU (h02.1 h0)
      · exact hvnU (h03.1 h0)
      · exact hvnU (h04.1 h0)
      · exact hvnU (h05.1 h0)
    · obtain ⟨u, hu⟩ := hUne
      have hu6 : u ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := (hmem6 u).1 (Or.inl hu)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu6
      rcases hu6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 hu
      · exact h0 (h01.2 hu)
      · exact h0 (h02.2 hu)
      · exact h0 (h03.2 hu)
      · exact h0 (h04.2 hu)
      · exact h0 (h05.2 hu)
  rcases hrel with hand | hor
  · have hpair_and : ∀ (i j m mi mj : ℕ),
        targetFn (vec m) = false → targetFn (vec mi) = true → targetFn (vec mj) = true →
        (∀ k : Fin 6, k.val ≠ i → (vec mi) k = (vec m) k) →
        (∀ k : Fin 6, k.val ≠ j → (vec mj) k = (vec m) k) →
        (i ∈ U ↔ j ∈ U) := by
      intro i j m mi mj hm hmi hmj hagi hagj
      have hclose : ∀ x y : Fin 6 → Bool, targetFn x = true → targetFn y = true →
          targetFn (fun k => if k.val ∈ U then x k else y k) = true := by
        intro x y hx hy
        have hfx := hand x; rw [hx] at hfx
        have hfy := hand y; rw [hy] at hfy
        have hax : fa x = true := by cases h1 : fa x with | true => rfl | false => rw [h1] at hfx; simp at hfx
        have hby : fb y = true := by cases h1 : fb y with | true => rfl | false => rw [h1] at hfy; simp at hfy
        rw [← hand, hmix_fa, hmix_fb, hax, hby]; rfl
      constructor
      · intro hiU
        by_contra hjU
        have hmix_eq : (fun k : Fin 6 => if k.val ∈ U then vec mj k else vec mi k) = vec m := by
          funext k
          split_ifs with hkU
          · exact hagj k (fun h => hjU (h ▸ hkU))
          · exact hagi k (fun h => hkU (h ▸ hiU))
        have ht := hclose (vec mj) (vec mi) hmj hmi
        rw [hmix_eq, hm] at ht
        cases ht
      · intro hjU
        by_contra hiU
        have hmix_eq : (fun k : Fin 6 => if k.val ∈ U then vec mi k else vec mj k) = vec m := by
          funext k
          split_ifs with hkU
          · exact hagi k (fun h => hiU (h ▸ hkU))
          · exact hagj k (fun h => hkU (h ▸ hjU))
        have ht := hclose (vec mi) (vec mj) hmi hmj
        rw [hmix_eq, hm] at ht
        cases ht
    have h01 : 0 ∈ U ↔ 1 ∈ U := hpair_and 0 1 60 61 62 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 : 0 ∈ U ↔ 2 ∈ U := hpair_and 0 2 50 51 54 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h03 : 0 ∈ U ↔ 3 ∈ U := hpair_and 0 3 50 51 58 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h24 : 2 ∈ U ↔ 4 ∈ U := hpair_and 2 4 35 39 51 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h15 : 1 ∈ U ↔ 5 ∈ U := hpair_and 1 5 13 15 45 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hdone h01 h02 h03 (h02.trans h24) (h01.trans h15)
  · have hpair_or : ∀ (i j m mi mj : ℕ),
        targetFn (vec m) = true → targetFn (vec mi) = false → targetFn (vec mj) = false →
        (∀ k : Fin 6, k.val ≠ i → (vec mi) k = (vec m) k) →
        (∀ k : Fin 6, k.val ≠ j → (vec mj) k = (vec m) k) →
        (i ∈ U ↔ j ∈ U) := by
      intro i j m mi mj hm hmi hmj hagi hagj
      have hclose : ∀ x y : Fin 6 → Bool, targetFn x = false → targetFn y = false →
          targetFn (fun k => if k.val ∈ U then x k else y k) = false := by
        intro x y hx hy
        have hfx := hor x; rw [hx] at hfx
        have hfy := hor y; rw [hy] at hfy
        have hax : fa x = false := by cases h1 : fa x with | false => rfl | true => rw [h1] at hfx; simp at hfx
        have hby : fb y = false := by cases h1 : fb y with | false => rfl | true => rw [h1] at hfy; simp at hfy
        rw [← hor, hmix_fa, hmix_fb, hax, hby]; rfl
      constructor
      · intro hiU
        by_contra hjU
        have hmix_eq : (fun k : Fin 6 => if k.val ∈ U then vec mj k else vec mi k) = vec m := by
          funext k
          split_ifs with hkU
          · exact hagj k (fun h => hjU (h ▸ hkU))
          · exact hagi k (fun h => hkU (h ▸ hiU))
        have ht := hclose (vec mj) (vec mi) hmj hmi
        rw [hmix_eq, hm] at ht
        cases ht
      · intro hjU
        by_contra hiU
        have hmix_eq : (fun k : Fin 6 => if k.val ∈ U then vec mi k else vec mj k) = vec m := by
          funext k
          split_ifs with hkU
          · exact hagi k (fun h => hiU (h ▸ hkU))
          · exact hagj k (fun h => hkU (h ▸ hjU))
        have ht := hclose (vec mi) (vec mj) hmi hmj
        rw [hmix_eq, hm] at ht
        cases ht
    have h12 : 1 ∈ U ↔ 2 ∈ U := hpair_or 1 2 6 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 : 1 ∈ U ↔ 3 ∈ U := hpair_or 1 3 10 8 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04 : 0 ∈ U ↔ 4 ∈ U := hpair_or 0 4 17 16 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 : 0 ∈ U ↔ 2 ∈ U := hpair_or 0 2 37 36 33 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h05 : 0 ∈ U ↔ 5 ∈ U := hpair_or 0 5 37 36 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hdone (h02.trans h12.symm) h02 ((h02.trans h12.symm).trans h13) h04 h05

theorem lower_ok : ∀ t : ℕ, HasCircuitSize 6 targetFn t → 6 ≤ t := by
  intro t ⟨C, hf, hsz, heval⟩
  by_contra hlt
  have hle5 : C.gates.length ≤ 5 := by
    have hsz' : C.gates.length ≤ t := hsz
    omega
  have h0 : 0 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 0 16 17 (by decide) (by decide)
  have h1 : 1 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 1 4 6 (by decide) (by decide)
  have h2 : 2 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 2 2 6 (by decide) (by decide)
  have h3 : 3 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 3 2 10 (by decide) (by decide)
  have h4 : 4 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 4 1 17 (by decide) (by decide)
  have h5 : 5 ∈ needAt 6 C.gates {C.output} := mem_needAt_of_diff C heval 5 5 37 (by decide) (by decide)
  have hsub6 : ({0, 1, 2, 3, 4, 5} : Finset ℕ) ⊆ needAt 6 C.gates {C.output} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard_ge : 6 ≤ (needAt 6 C.gates {C.output}).card := by
    have := Finset.card_le_card hsub6
    have h6 : ({0, 1, 2, 3, 4, 5} : Finset ℕ).card = 6 := by decide
    omega
  have hcard_le := needAt_card_le 6 C.gates hf {C.output}
  simp only [Finset.card_singleton] at hcard_le
  have hnn_le := nonNotCount_le_length C.gates
  have hlen5 : C.gates.length = 5 := by omega
  have hnn5 : nonNotCount C.gates = C.gates.length := by omega
  have hcard6 : (needAt 6 C.gates {C.output}).card = 1 + C.gates.length := by omega
  have heq6 : needAt 6 C.gates {C.output} = {0, 1, 2, 3, 4, 5} := by
    have h6 : ({0, 1, 2, 3, 4, 5} : Finset ℕ).card = 6 := by decide
    exact (Finset.eq_of_subset_of_card_le hsub6 (by omega)).symm
  have hnoNot : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have hgm := hf g hg
    have hnf := all_nonNot_of_eq C.gates hnn5 g hg
    refine ⟨?_, hgm.2⟩
    have hop := hgm.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp [isNotOp, h] at hnf
  cases hgs : C.gates using List.reverseRecOn with
  | nil => simp [hgs] at hlen5
  | append_singleton gs g =>
    rw [hgs] at hnoNot hcard6 heq6
    obtain ⟨ho, a, b, _, hpair, hdisj, hneed_eq, ha_ne, hb_ne⟩ :=
      tight_top_split 6 gs g C.output hnoNot hcard6
    rw [heq6] at hneed_eq
    let fa : (Fin 6 → Bool) → Bool := fun x => (wiresFrom gs (List.ofFn x)).getD a false
    let fb : (Fin 6 → Bool) → Bool := fun x => (wiresFrom gs (List.ofFn x)).getD b false
    have hfa : ∀ x y : Fin 6 → Bool,
        (∀ i ∈ needAt 6 gs {a}, (List.ofFn x).getD i false = (List.ofFn y).getD i false) → fa x = fa y :=
      fun x y hxy => needAt_sound 6 gs {a} (List.ofFn x) (List.ofFn y) (by simp) (by simp) hxy a (by simp)
    have hfb : ∀ x y : Fin 6 → Bool,
        (∀ i ∈ needAt 6 gs {b}, (List.ofFn x).getD i false = (List.ofFn y).getD i false) → fb x = fb y :=
      fun x y hxy => needAt_sound 6 gs {b} (List.ofFn x) (List.ofFn y) (by simp) (by simp) hxy b (by simp)
    have htop : ∀ x : Fin 6 → Bool,
        g.op.eval (g.inputs.map fun i => (wiresFrom gs (List.ofFn x)).getD i false) = targetFn x := by
      intro x
      have hx := heval x
      change (wiresFrom C.gates (List.ofFn x)).getD C.output false = targetFn x at hx
      rw [hgs, ho, wiresFrom_snoc, getD_snoc, length_wiresFrom] at hx
      simpa using hx
    have hgm := (hnoNot g (by simp)).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm
    have hrel : (∀ x, (fa x && fb x) = targetFn x) ∨ (∀ x, (fa x || fb x) = targetFn x) := by
      rcases hgm with hand | hor
      · left
        intro x
        rw [← (gate_eval_pair g a b hpair (wiresFrom gs (List.ofFn x))).1 hand]
        exact htop x
      · right
        intro x
        rw [← (gate_eval_pair g a b hpair (wiresFrom gs (List.ofFn x))).2 hor]
        exact htop x
    exact no_split_71449 (needAt 6 gs {a}) (needAt 6 gs {b}) hdisj hneed_eq ha_ne hb_ne fa fb hfa hfb hrel

end PEqualNP.Outside.V_meta_71449__k6_aux

theorem PEqualNP.Outside.V_meta_71449__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835175425592512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835175425592512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_71449__k6_aux.upper_ok, PEqualNP.Outside.V_meta_71449__k6_aux.lower_ok⟩
