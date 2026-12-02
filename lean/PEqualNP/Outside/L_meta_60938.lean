import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60938

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ k = u.val ∨ k = n + v.val := by
  unfold PEqualNP.Represents.oneEach
  by_cases hk : k < n
  · rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
    constructor
    · intro h; left; rw [← h]
    · rintro (h | h)
      · subst h; rfl
      · omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
    simp only [List.length_ofFn]
    have hu := u.isLt
    have hv := v.isLt
    by_cases h2 : k - n < m
    · simp [List.getD_eq_getElem?_getD, h2, Fin.ext_iff]
      omega
    · simp [List.getD_eq_getElem?_getD, h2]
      omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_inputs_only (x : List Bool) : ∀ pre : List Gate, (∀ g ∈ pre, ∀ a ∈ g.inputs, a < x.length) →
    W pre x = x ++ pre.map (fun g => g.op.eval (g.inputs.map fun a => x.getD a false)) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _; simp [W_nil]
  | append_singleton gs g ih =>
    intro h
    have ih' := ih (fun g' hg' => h g' (by simp [hg']))
    have emap : (g.inputs.map fun i => (x ++ gs.map (fun g => g.op.eval (g.inputs.map fun a => x.getD a false))).getD i false) =
        g.inputs.map fun a => x.getD a false := by
      refine List.map_congr_left ?_
      intro a ha
      exact List.getD_append _ _ _ _ (h g (by simp) a ha)
    rw [W_snoc, ih', emap, List.map_append, List.map_singleton, List.append_assoc]

def Pin {n m : ℕ} (F E : Finset (Fin n × Fin m)) (t : ℕ) (i : Fin n) (j : Fin m) : Prop :=
  t = i.val ∨ t = n + j.val ∨
  (∃ r, ∃ hr : r < F.toList.length, t = n + m + r ∧ F.toList[r] = (i, j)) ∨
  (∃ r, ∃ hr : r < E.toList.length, t = n + m + F.card + r ∧ (i = E.toList[r].1 ∨ j = E.toList[r].2))

theorem k1 {n m : ℕ} (G F E : Finset (Fin n × Fin m)) (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (Q : Finset ℕ) (hsub : ∀ i j, (∀ t ∈ Q, Pin F E t i j) → (i, j) ∈ G)
    (c1 c2 : Fin n × Fin m) (h1 : ∀ t ∈ Q, Pin F E t c1.1 c1.2) (h2 : ∀ t ∈ Q, Pin F E t c2.1 c2.2)
    (hne : c1 ≠ c2) :
    c1.1 ≠ c2.1 ∧ c1.2 ≠ c2.2 ∧
      (∃ t ∈ Q, ∃ r, ∃ hr : r < E.toList.length, t = n + m + F.card + r ∧ E.toList[r] = (c1.1, c2.2)) ∧
      (∃ t ∈ Q, ∃ r, ∃ hr : r < E.toList.length, t = n + m + F.card + r ∧ E.toList[r] = (c2.1, c1.2)) := by
  have hFl : F.toList.length = F.card := Finset.length_toList F
  have i1 := c1.1.isLt
  have i2 := c2.1.isLt
  have j1 := c1.2.isLt
  have j2 := c2.2.isLt
  have hr : c1.1 ≠ c2.1 := by
    intro e
    have hj : c1.2 ≠ c2.2 := fun e2 => hne (Prod.ext e e2)
    obtain ⟨y, hy⟩ := hrow c1.1
    apply hy
    apply hsub
    intro t ht
    have p1 := h1 t ht
    have p2 := h2 t ht
    rw [← e] at p2
    rcases p1 with a | a | ⟨r, hr, a, b⟩ | ⟨r, hr, a, b⟩
    · exact Or.inl a
    · rcases p2 with a' | a' | ⟨r', hr', a', b'⟩ | ⟨r', hr', a', b'⟩
      · omega
      · exact absurd (Fin.ext (by omega)) hj
      · omega
      · omega
    · rcases p2 with a' | a' | ⟨r', hr', a', b'⟩ | ⟨r', hr', a', b'⟩
      · omega
      · omega
      · have er : r' = r := by omega
        subst er
        rw [b] at b'
        exact absurd (Prod.mk.inj b').2 hj
      · omega
    · rcases b with b | b
      · exact Or.inr (Or.inr (Or.inr ⟨r, hr, a, Or.inl b⟩))
      · rcases p2 with a' | a' | ⟨r', hr', a', b'⟩ | ⟨r', hr', a', b'⟩
        · omega
        · omega
        · omega
        · have er : r' = r := by omega
          subst er
          rcases b' with b' | b'
          · exact Or.inr (Or.inr (Or.inr ⟨r', hr, a, Or.inl b'⟩))
          · exact absurd (b.trans b'.symm) hj
  have hc : c1.2 ≠ c2.2 := by
    intro e
    obtain ⟨x, hx⟩ := hcol c1.2
    apply hx
    apply hsub
    intro t ht
    have p1 := h1 t ht
    have p2 := h2 t ht
    rw [← e] at p2
    rcases p1 with a | a | ⟨r, hr', a, b⟩ | ⟨r, hr', a, b⟩
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · exact absurd (Fin.ext (by omega)) hr
      · omega
      · omega
      · omega
    · exact Or.inr (Or.inl a)
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · omega
      · omega
      · have er : r' = r := by omega
        subst er
        rw [b] at b'
        exact absurd (Prod.mk.inj b').1 hr
      · omega
    · rcases b with b | b
      · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
        · omega
        · omega
        · omega
        · have er : r' = r := by omega
          subst er
          rcases b' with b' | b'
          · exact absurd (b.trans b'.symm) hr
          · exact Or.inr (Or.inr (Or.inr ⟨r', hr', a, Or.inr b'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, hr', a, Or.inr b⟩))
  have hX : ∀ t ∈ Q, ∃ r, ∃ hr : r < E.toList.length, t = n + m + F.card + r ∧
      (E.toList[r] = (c1.1, c2.2) ∨ E.toList[r] = (c2.1, c1.2)) := by
    intro t ht
    have p1 := h1 t ht
    have p2 := h2 t ht
    rcases p1 with a | a | ⟨r, hr', a, b⟩ | ⟨r, hr', a, b⟩
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · exact absurd (Fin.ext (by omega)) hr
      · omega
      · omega
      · omega
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · omega
      · exact absurd (Fin.ext (by omega)) hc
      · omega
      · omega
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · omega
      · omega
      · have er : r' = r := by omega
        subst er
        rw [b] at b'
        exact absurd b' hne
      · omega
    · rcases p2 with a' | a' | ⟨r', hr'', a', b'⟩ | ⟨r', hr'', a', b'⟩
      · omega
      · omega
      · omega
      · have er : r' = r := by omega
        subst er
        refine ⟨r', hr', a, ?_⟩
        rcases b with b | b <;> rcases b' with b' | b'
        · exact absurd (b.trans b'.symm) hr
        · exact Or.inl (Prod.ext b.symm b'.symm)
        · exact Or.inr (Prod.ext b'.symm b.symm)
        · exact absurd (b.trans b'.symm) hc
  refine ⟨hr, hc, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨y, hy⟩ := hrow c2.1
    apply hy
    apply hsub
    intro t ht
    obtain ⟨r, hr', a, b⟩ := hX t ht
    rcases b with b | b
    · exact absurd ⟨t, ht, r, hr', a, b⟩ hcon
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr', a, Or.inl (by rw [b])⟩))
  · by_contra hcon
    obtain ⟨y, hy⟩ := hrow c1.1
    apply hy
    apply hsub
    intro t ht
    obtain ⟨r, hr', a, b⟩ := hX t ht
    rcases b with b | b
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr', a, Or.inl (by rw [b])⟩))
    · exact absurd ⟨t, ht, r, hr', a, b⟩ hcon

theorem k1three {n m : ℕ} (G F E : Finset (Fin n × Fin m)) (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (Q : Finset ℕ) (hsub : ∀ i j, (∀ t ∈ Q, Pin F E t i j) → (i, j) ∈ G)
    (c1 c2 c3 : Fin n × Fin m) (h1 : ∀ t ∈ Q, Pin F E t c1.1 c1.2) (h2 : ∀ t ∈ Q, Pin F E t c2.1 c2.2)
    (h3 : ∀ t ∈ Q, Pin F E t c3.1 c3.2) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) : False := by
  have hFl : F.toList.length = F.card := Finset.length_toList F
  obtain ⟨_, _, ⟨t, ht, r, hr, e, hE⟩, _⟩ := k1 G F E hrow hcol Q hsub c1 c2 h1 h2 h12
  obtain ⟨r13, _, _, _⟩ := k1 G F E hrow hcol Q hsub c1 c3 h1 h3 h13
  obtain ⟨_, c23, _, _⟩ := k1 G F E hrow hcol Q hsub c2 c3 h2 h3 h23
  have i3 := c3.1.isLt
  have j3 := c3.2.isLt
  rcases h3 t ht with a | a | ⟨r', hr', a, b⟩ | ⟨r', hr', a, b⟩
  · omega
  · omega
  · omega
  · have er : r' = r := by omega
    subst er
    rw [hE] at b
    rcases b with b | b
    · exact r13 b.symm
    · exact c23 b.symm

theorem pinleaf {n m : ℕ} (G F E : Finset (Fin n × Fin m)) (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (w : ℕ) (hsub : ∀ i j, Pin F E w i j → (i, j) ∈ G) (i : Fin n) (j : Fin m) (h : Pin F E w i j) :
    (i, j) ∈ F ∧ ∀ i' j', Pin F E w i' j' → (i', j') = (i, j) := by
  have hFl : F.toList.length = F.card := Finset.length_toList F
  rcases h with a | a | ⟨r, hr, a, b⟩ | ⟨r, hr, a, b⟩
  · exfalso
    obtain ⟨y, hy⟩ := hrow i
    exact hy (hsub i y (Or.inl a))
  · exfalso
    obtain ⟨x, hx⟩ := hcol j
    exact hx (hsub x j (Or.inr (Or.inl a)))
  · refine ⟨?_, ?_⟩
    · rw [← b]
      exact Finset.mem_toList.mp (List.getElem_mem hr)
    · intro i' j' h'
      have := i'.isLt
      have := j'.isLt
      rcases h' with a' | a' | ⟨r', hr', a', b'⟩ | ⟨r', hr', a', b'⟩
      · omega
      · omega
      · have er : r' = r := by omega
        subst er
        exact b'.symm.trans b
      · omega
  · exfalso
    obtain ⟨y, hy⟩ := hrow (E.toList[r]).1
    exact hy (hsub _ y (Or.inr (Or.inr (Or.inr ⟨r, hr, a, Or.inl rfl⟩))))

theorem greedy {n m : ℕ} (G F E : Finset (Fin n × Fin m)) (N : ℕ) (cells : ℕ → Finset (Fin n × Fin m)) :
    ∀ L : Finset ℕ,
    (∀ ℓ ∈ L, (cells ℓ).card ≤ 2) →
    (∀ ℓ ∈ L, cells ℓ ⊆ G) →
    (∀ ℓ ∈ L, ∀ c1 ∈ cells ℓ, ∀ c2 ∈ cells ℓ, c1 ≠ c2 →
      c1.1 ≠ c2.1 ∧ c1.2 ≠ c2.2 ∧ (c1.1, c2.2) ∈ E ∧ (c2.1, c1.2) ∈ E) →
    (∀ ℓ ∈ L, ℓ < N → (cells ℓ).card ≤ 1 ∧ cells ℓ ⊆ F) →
    ∃ M : Finset ((Fin n × Fin m) × (Fin n × Fin m)),
      (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card ∧
      (∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ (e.1.1, e.2.2) ∈ E ∧ (e.2.1, e.1.2) ∈ E) ∧
      2 * M.card + (L.biUnion cells \ (M.image Prod.fst ∪ M.image Prod.snd)).card +
        ((L.biUnion cells \ (M.image Prod.fst ∪ M.image Prod.snd)) \ F).card ≤
          L.card + (L.filter (fun ℓ => N ≤ ℓ)).card := by
  classical
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    exact ⟨∅, by simp, by simp, by simp⟩
  | insert ℓ L hℓ ih =>
    intro h2 hsub hpair hpin
    obtain ⟨M, hc, hv, hb⟩ := ih (fun x hx => h2 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hsub x (Finset.mem_insert_of_mem hx)) (fun x hx => hpair x (Finset.mem_insert_of_mem hx))
      (fun x hx => hpin x (Finset.mem_insert_of_mem hx))
    obtain ⟨used, hused⟩ : ∃ used, used = M.image Prod.fst ∪ M.image Prod.snd := ⟨_, rfl⟩
    rw [← hused] at hc hb
    have hmem := Finset.mem_insert_self ℓ L
    have hcardL : (insert ℓ L).card = L.card + 1 := Finset.card_insert_of_notMem hℓ
    have hfil : ((insert ℓ L).filter (fun x => N ≤ x)).card =
        (L.filter (fun x => N ≤ x)).card + (if N ≤ ℓ then 1 else 0) := by
      rw [Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [hℓ])]
      · simp
    have hU : (insert ℓ L).biUnion cells = cells ℓ ∪ L.biUnion cells := Finset.biUnion_insert
    have hsd : (cells ℓ \ used).card ≤ (cells ℓ).card := Finset.card_le_card Finset.sdiff_subset
    by_cases hC : 2 ≤ (cells ℓ \ used).card
    · have hN : N ≤ ℓ := by
        by_contra h
        have := (hpin ℓ hmem (by omega)).1
        omega
      have h2' := h2 ℓ hmem
      have heq : cells ℓ \ used = cells ℓ := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
      obtain ⟨c1, c2, hne, hcc⟩ := Finset.card_eq_two.mp (show (cells ℓ \ used).card = 2 by omega)
      have hc1 : c1 ∈ cells ℓ \ used := by rw [hcc]; simp
      have hc2 : c2 ∈ cells ℓ \ used := by rw [hcc]; simp
      have hc1c := (Finset.mem_sdiff.mp hc1).1
      have hc1u := (Finset.mem_sdiff.mp hc1).2
      have hc2c := (Finset.mem_sdiff.mp hc2).1
      have hc2u := (Finset.mem_sdiff.mp hc2).2
      have hnotM : (c1, c2) ∉ M := by
        intro h
        apply hc1u
        rw [hused]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(c1, c2), h, rfl⟩)
      have hused' : (insert (c1, c2) M).image Prod.fst ∪ (insert (c1, c2) M).image Prod.snd =
          insert c1 (insert c2 used) := by
        rw [Finset.image_insert, Finset.image_insert, hused]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      have hcard' : (insert c1 (insert c2 used)).card = used.card + 2 := by
        rw [Finset.card_insert_of_notMem (by
          rw [Finset.mem_insert]
          rintro (h | h)
          · exact hne h
          · exact hc1u h), Finset.card_insert_of_notMem hc2u]
      refine ⟨insert (c1, c2) M, ?_, ?_, ?_⟩
      · rw [hused', hcard', Finset.card_insert_of_notMem hnotM]
        omega
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · obtain ⟨p1, p2, p3, p4⟩ := hpair ℓ hmem c1 hc1c c2 hc2c hne
          exact ⟨hsub ℓ hmem hc1c, hsub ℓ hmem hc2c, p1, p2, p3, p4⟩
        · exact hv e he
      · rw [hused', hU, Finset.card_insert_of_notMem hnotM, hcardL, hfil]
        simp only [hN, ↓reduceIte]
        have hs1 : (cells ℓ ∪ L.biUnion cells) \ insert c1 (insert c2 used) ⊆ L.biUnion cells \ used := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          rw [Finset.mem_sdiff]
          obtain ⟨hx1, hx2⟩ := hx
          have hxu : x ∉ used := fun h => hx2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          refine ⟨?_, hxu⟩
          rcases hx1 with h | h
          · exfalso
            have : x ∈ cells ℓ \ used := Finset.mem_sdiff.mpr ⟨h, hxu⟩
            rw [hcc] at this
            rcases Finset.mem_insert.mp this with e | e
            · exact hx2 (e ▸ Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton] at e
              exact hx2 (e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact h
        have k1' := Finset.card_le_card hs1
        have k2' := Finset.card_le_card (Finset.sdiff_subset_sdiff hs1 (Finset.Subset.refl F))
        omega
    · refine ⟨M, by rw [← hused]; exact hc, hv, ?_⟩
      rw [← hused, hU, hcardL, hfil, Finset.union_sdiff_distrib]
      have k1' := Finset.card_union_le (cells ℓ \ used) (L.biUnion cells \ used)
      have k2' : ((cells ℓ \ used ∪ L.biUnion cells \ used) \ F).card ≤
          ((cells ℓ \ used) \ F).card + ((L.biUnion cells \ used) \ F).card := by
        rw [Finset.union_sdiff_distrib]
        exact Finset.card_union_le _ _
      have k3' : ((cells ℓ \ used) \ F).card ≤ (cells ℓ \ used).card := Finset.card_le_card Finset.sdiff_subset
      by_cases hN : N ≤ ℓ
      · simp only [hN, ↓reduceIte]
        omega
      · simp only [hN, ↓reduceIte]
        have hF := (hpin ℓ hmem (by omega)).2
        have k4' : (cells ℓ \ used) \ F = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          exact Finset.sdiff_subset.trans hF
        rw [k4', Finset.card_empty] at k2'
        omega

theorem inp_len {n m : ℕ} (F E : Finset (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    (PEqualNP.Represents.oneEach i j ++ F.toList.map (fun p => decide (i = p.1 ∧ j = p.2)) ++
      E.toList.map (fun p => decide (i = p.1 ∨ j = p.2))).length = n + m + F.card + E.card := by
  simp only [List.length_append, List.length_map, oneEach_len, Finset.length_toList]

theorem inp_getD {n m : ℕ} (F E : Finset (Fin n × Fin m)) (i : Fin n) (j : Fin m) (t : ℕ) :
    (PEqualNP.Represents.oneEach i j ++ F.toList.map (fun p => decide (i = p.1 ∧ j = p.2)) ++
      E.toList.map (fun p => decide (i = p.1 ∨ j = p.2))).getD t false = true ↔ Pin F E t i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hFl : F.toList.length = F.card := Finset.length_toList F
  have hEl : E.toList.length = E.card := Finset.length_toList E
  have hl1 : (PEqualNP.Represents.oneEach i j ++ F.toList.map (fun p => decide (i = p.1 ∧ j = p.2))).length =
      n + m + F.card := by simp only [List.length_append, List.length_map, oneEach_len, Finset.length_toList]
  unfold Pin
  by_cases h1 : t < n + m
  · rw [List.getD_append _ _ _ _ (by rw [hl1]; omega),
      List.getD_append _ _ _ _ (by rw [oneEach_len]; exact h1), oneEach_getD]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨r, hr, h, _⟩ | ⟨r, hr, h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega
      · omega
  · by_cases h2 : t < n + m + F.card
    · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact h2),
        List.getD_append_right _ _ _ _ (by rw [oneEach_len]; omega), oneEach_len,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show t - (n + m) < F.toList.length by omega)]
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
      constructor
      · rintro ⟨e1, e2⟩
        exact Or.inr (Or.inr (Or.inl ⟨t - (n + m), by omega, by omega, Prod.ext e1.symm e2.symm⟩))
      · rintro (h | h | ⟨r, hr, h, e⟩ | ⟨r, hr, h, _⟩)
        · omega
        · omega
        · have er : r = t - (n + m) := by omega
          subst er
          rw [e]
          exact ⟨rfl, rfl⟩
        · omega
    · rw [List.getD_append_right _ _ _ _ (by rw [hl1]; omega), hl1, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      by_cases h3 : t - (n + m + F.card) < E.toList.length
      · rw [List.getElem?_eq_getElem h3]
        simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
        constructor
        · intro e
          exact Or.inr (Or.inr (Or.inr ⟨t - (n + m + F.card), h3, by omega, e⟩))
        · rintro (h | h | ⟨r, hr, h, _⟩ | ⟨r, hr, h, e⟩)
          · omega
          · omega
          · omega
          · have er : r = t - (n + m + F.card) := by omega
            subst er
            exact e
      · rw [List.getElem?_eq_none (by omega)]
        simp only [Option.map_none, Option.getD_none]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro (h | h | ⟨r, hr, h, _⟩ | ⟨r, hr, h, _⟩)
          · omega
          · omega
          · omega
          · omega

theorem andrep (N : ℕ) : ∀ pre : List Gate, (∀ g ∈ pre, g.op = GateOp.and ∧ g.inputs.length ≤ 2) →
    ∀ w, w < N + pre.length →
      (∀ x : List Bool, x.length = N → (W pre x).getD w false = false) ∨
      ∃ Q : Finset ℕ, (∀ t ∈ Q, t < N) ∧ ∀ x : List Bool, x.length = N →
        ((W pre x).getD w false = true ↔ ∀ t ∈ Q, x.getD t false = true) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro _ w hw
    right
    refine ⟨{w}, by simpa using hw, ?_⟩
    intro x _
    simp [W_nil]
  | append_singleton gs g ih =>
    intro hm w hw
    have ih' := ih (fun g' h' => hm g' (by simp [h']))
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    rw [hlen1] at hw
    have hst : ∀ x : List Bool, x.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) x).getD i false = (W gs x).getD i false :=
      fun x hx i hi => W_stable gs [g] x i (by rw [hx]; exact hi)
    by_cases hlt : w < N + gs.length
    · rcases ih' w hlt with h | ⟨Q, hQ, h⟩
      · left
        intro x hx
        rw [hst x hx w hlt]
        exact h x hx
      · right
        refine ⟨Q, hQ, ?_⟩
        intro x hx
        rw [hst x hx w hlt]
        exact h x hx
    · have hw' : w = N + gs.length := by omega
      have htop : ∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD w false =
          (g.inputs.map fun i => (W gs x).getD i false).all id := by
        intro x hx
        have := top_val gs g x
        rw [hx] at this
        rw [hw', this, hop]
        rfl
      have hbeyond : ∀ a, ¬ a < N + gs.length → ∀ x : List Bool, x.length = N → (W gs x).getD a false = false := by
        intro a ha x hx
        exact List.getD_eq_default _ _ (by rw [W_length, hx]; omega)
      have one : ∀ a, (∀ x : List Bool, x.length = N → (W gs x).getD a false = false) ∨
          ∃ Q : Finset ℕ, (∀ t ∈ Q, t < N) ∧ ∀ x : List Bool, x.length = N →
            ((W gs x).getD a false = true ↔ ∀ t ∈ Q, x.getD t false = true) := by
        intro a
        by_cases ha : a < N + gs.length
        · exact ih' a ha
        · exact Or.inl (hbeyond a ha)
      match hg : g.inputs, hlen with
      | [], _ =>
        right
        refine ⟨∅, by simp, ?_⟩
        intro x hx
        rw [htop x hx, hg]
        simp
      | [a], _ =>
        rcases one a with h | ⟨Q, hQ, h⟩
        · left
          intro x hx
          rw [htop x hx, hg]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h x hx]
        · right
          refine ⟨Q, hQ, ?_⟩
          intro x hx
          rw [htop x hx, hg, ← h x hx]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      | [a, b], _ =>
        rcases one a with h | ⟨Q, hQ, h⟩
        · left
          intro x hx
          rw [htop x hx, hg]
          simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h x hx, Bool.false_and]
        · rcases one b with h' | ⟨Q', hQ', h'⟩
          · left
            intro x hx
            rw [htop x hx, hg]
            simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true, h' x hx, Bool.and_false]
          · right
            classical
            refine ⟨Q ∪ Q', ?_, ?_⟩
            · intro t ht
              rcases Finset.mem_union.mp ht with ht | ht
              · exact hQ t ht
              · exact hQ' t ht
            · intro x hx
              rw [htop x hx, hg]
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true,
                Bool.and_eq_true, h x hx, h' x hx, Finset.mem_union]
              constructor
              · rintro ⟨p1, p2⟩ t (ht | ht)
                · exact p1 t ht
                · exact p2 t ht
              · intro p
                exact ⟨fun t ht => p t (Or.inl ht), fun t ht => p t (Or.inr ht)⟩
      | _ :: _ :: _ :: _, hl => simp at hl

theorem ortrace (N : ℕ) : ∀ suf : List Gate, (∀ g ∈ suf, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
    ∀ F0 : Finset ℕ, (∀ f ∈ F0, f < N + suf.length) →
    ∃ L : Finset ℕ, (∀ l ∈ L, l < N) ∧ L.card ≤ F0.card + suf.length ∧
      ∀ y : List Bool, y.length = N →
        ((∃ f ∈ F0, (W suf y).getD f false = true) ↔ ∃ l ∈ L, y.getD l false = true) := by
  intro suf
  induction suf using List.reverseRecOn with
  | nil =>
    intro _ F0 hF
    refine ⟨F0, fun l hl => by simpa using hF l hl, by simp, ?_⟩
    intro y _
    simp [W_nil]
  | append_singleton gs g ih =>
    intro hm F0 hF
    classical
    have hm' : ∀ g' ∈ gs, g'.op = GateOp.or ∧ g'.inputs.length ≤ 2 := fun g' h' => hm g' (by simp [h'])
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    have hF1 : ∀ f ∈ F0, f < N + gs.length + 1 := by
      intro f hf
      have := hF f hf
      rw [hlen1] at this
      omega
    have hst : ∀ y : List Bool, y.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) y).getD i false = (W gs y).getD i false :=
      fun y hy i hi => W_stable gs [g] y i (by rw [hy]; exact hi)
    have htop : ∀ y : List Bool, y.length = N → ((W (gs ++ [g]) y).getD (N + gs.length) false = true ↔
        ∃ a ∈ g.inputs, (W gs y).getD a false = true) := by
      intro y hy
      have := top_val gs g y
      rw [hy] at this
      rw [this, hop]
      simp [GateOp.eval]
    have hbeyond : ∀ y : List Bool, y.length = N → ∀ a, (W gs y).getD a false = true → a < N + gs.length := by
      intro y hy a ha
      by_contra hge
      rw [List.getD_eq_default _ _ (by rw [W_length, hy]; omega)] at ha
      exact absurd ha (by simp)
    by_cases htF : N + gs.length ∈ F0
    · obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = g.inputs.toFinset.filter (fun i => i < N + gs.length) := ⟨_, rfl⟩
      have hIc : I.card ≤ 2 := by
        rw [hI]
        exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen)
      obtain ⟨L, hL, hcard, hval⟩ := ih hm' (F0.erase (N + gs.length) ∪ I) (by
        intro f hf
        rcases Finset.mem_union.mp hf with hf | hf
        · have h1 := hF1 f (Finset.mem_of_mem_erase hf)
          have h2 := Finset.ne_of_mem_erase hf
          omega
        · rw [hI] at hf
          exact (Finset.mem_filter.mp hf).2)
      refine ⟨L, hL, ?_, ?_⟩
      · have h1 := Finset.card_union_le (F0.erase (N + gs.length)) I
        have h2 := Finset.card_erase_of_mem htF
        have h3 := Finset.card_pos.mpr ⟨_, htF⟩
        rw [hlen1]
        omega
      · intro y hy
        rw [← hval y hy]
        constructor
        · rintro ⟨f, hf, hv⟩
          by_cases e : f = N + gs.length
          · rw [e, htop y hy] at hv
            obtain ⟨a, ha, hva⟩ := hv
            refine ⟨a, Finset.mem_union_right _ ?_, hva⟩
            rw [hI, Finset.mem_filter, List.mem_toFinset]
            exact ⟨ha, hbeyond y hy a hva⟩
          · have hfl : f < N + gs.length := by have := hF1 f hf; omega
            rw [hst y hy f hfl] at hv
            exact ⟨f, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hf⟩), hv⟩
        · rintro ⟨f, hf, hv⟩
          rcases Finset.mem_union.mp hf with hf | hf
          · have h1 := hF1 f (Finset.mem_of_mem_erase hf)
            have h2 := Finset.ne_of_mem_erase hf
            refine ⟨f, Finset.mem_of_mem_erase hf, ?_⟩
            rw [hst y hy f (by omega)]
            exact hv
          · rw [hI, Finset.mem_filter, List.mem_toFinset] at hf
            exact ⟨N + gs.length, htF, (htop y hy).mpr ⟨f, hf.1, hv⟩⟩
    · obtain ⟨L, hL, hcard, hval⟩ := ih hm' F0 (by
        intro f hf
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        omega)
      refine ⟨L, hL, by rw [hlen1]; omega, ?_⟩
      intro y hy
      rw [← hval y hy]
      constructor
      · rintro ⟨f, hf, hv⟩
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        rw [hst y hy f (by omega)] at hv
        exact ⟨f, hf, hv⟩
      · rintro ⟨f, hf, hv⟩
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        refine ⟨f, hf, ?_⟩
        rw [hst y hy f (by omega)]
        exact hv

theorem floor37 {n m : ℕ} (G F E : Finset (Fin n × Fin m))
    (hrow : ∀ i, ∃ j, (i, j) ∉ G) (hcol : ∀ j, ∃ i, (i, j) ∉ G)
    (gs : List Gate) (cut : ℕ) (hcut : cut ≤ gs.length)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hop : ∀ t : Fin gs.length, (gs.get t).op = if t.val < cut then GateOp.and else GateOp.or)
    (o : ℕ) (ho : o < n + m + F.card + E.card + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j ++ F.toList.map (fun p => decide (i = p.1 ∧ j = p.2)) ++
      E.toList.map (fun p => decide (i = p.1 ∨ j = p.2)))).getD o false = decide ((i, j) ∈ G)) :
    ∃ M : Finset ((Fin n × Fin m) × (Fin n × Fin m)),
      (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card ∧
      (∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ (e.1.1, e.2.2) ∈ E ∧ (e.2.1, e.1.2) ∈ E) ∧
      2 * M.card + (G \ (M.image Prod.fst ∪ M.image Prod.snd)).card +
        ((G \ (M.image Prod.fst ∪ M.image Prod.snd)) \ F).card ≤ gs.length + 1 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + F.card + E.card := ⟨_, rfl⟩
  rw [← hN] at ho
  obtain ⟨pre, hpre0⟩ : ∃ pre, pre = gs.take cut := ⟨_, rfl⟩
  obtain ⟨suf, hsuf0⟩ : ∃ suf, suf = gs.drop cut := ⟨_, rfl⟩
  have hsplit : gs = pre ++ suf := by rw [hpre0, hsuf0, List.take_append_drop]
  have hprelen : pre.length = cut := by rw [hpre0, List.length_take]; omega
  have hsuflen : suf.length = gs.length - cut := by rw [hsuf0, List.length_drop]
  have hpre : ∀ g ∈ pre, g.op = GateOp.and ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨r, hr, hgr⟩ := List.mem_iff_getElem.mp hg
    have hr' : r < cut := by omega
    have hrg : r < gs.length := by omega
    have e1 : pre[r] = gs[r] := by
      simp only [hpre0, List.getElem_take]
    have h1 := hop ⟨r, hrg⟩
    simp only [hr', ↓reduceIte, List.get_eq_getElem] at h1
    rw [← hgr, e1]
    exact ⟨h1, (hm _ (List.getElem_mem hrg)).2⟩
  have hsuf : ∀ g ∈ suf, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨r, hr, hgr⟩ := List.mem_iff_getElem.mp hg
    have hrg : cut + r < gs.length := by omega
    have e1 : suf[r] = gs[cut + r] := by
      simp only [hsuf0, List.getElem_drop]
    have h1 := hop ⟨cut + r, hrg⟩
    simp only [show ¬ cut + r < cut from by omega, ↓reduceIte, List.get_eq_getElem] at h1
    rw [← hgr, e1]
    exact ⟨h1, (hm _ (List.getElem_mem hrg)).2⟩
  obtain ⟨L, hL, hLc, hval⟩ := ortrace (N + cut) suf hsuf {o} (by
    intro f hf
    rw [Finset.mem_singleton] at hf
    rw [hf, hsuflen]
    omega)
  rw [Finset.card_singleton] at hLc
  obtain ⟨cells, hcells⟩ : ∃ cells : ℕ → Finset (Fin n × Fin m), cells = fun l =>
      Finset.univ.filter (fun c : Fin n × Fin m => (W pre (PEqualNP.Represents.oneEach c.1 c.2 ++ F.toList.map (fun p => decide (c.1 = p.1 ∧ c.2 = p.2)) ++
      E.toList.map (fun p => decide (c.1 = p.1 ∨ c.2 = p.2)))).getD l false = true) := ⟨_, rfl⟩
  have hmc : ∀ l c, c ∈ cells l ↔ (W pre (PEqualNP.Represents.oneEach c.1 c.2 ++ F.toList.map (fun p => decide (c.1 = p.1 ∧ c.2 = p.2)) ++
      E.toList.map (fun p => decide (c.1 = p.1 ∨ c.2 = p.2)))).getD l false = true := by
    intro l c
    rw [hcells]
    simp
  have hstar : ∀ c : Fin n × Fin m, c ∈ G ↔ ∃ l ∈ L, c ∈ cells l := by
    intro c
    have h1 := hval (W pre (PEqualNP.Represents.oneEach c.1 c.2 ++ F.toList.map (fun p => decide (c.1 = p.1 ∧ c.2 = p.2)) ++
      E.toList.map (fun p => decide (c.1 = p.1 ∨ c.2 = p.2)))) (by rw [W_length, inp_len, hprelen, hN])
    have h2 := vo c.1 c.2
    rw [hsplit, W_append] at h2
    constructor
    · intro hc
      obtain ⟨l, hl, hv⟩ := h1.mp ⟨o, Finset.mem_singleton_self o, by rw [h2]; simpa using hc⟩
      exact ⟨l, hl, (hmc l c).mpr hv⟩
    · rintro ⟨l, hl, hc⟩
      obtain ⟨f, hf, hv⟩ := h1.mpr ⟨l, hl, (hmc l c).mp hc⟩
      rw [Finset.mem_singleton] at hf
      rw [hf, h2] at hv
      simpa using hv
  have hsubL : ∀ l ∈ L, cells l ⊆ G := fun l hl c hc => (hstar c).mpr ⟨l, hl, hc⟩
  have rep : ∀ l ∈ L, cells l = ∅ ∨ ∃ Q : Finset ℕ, ∀ c : Fin n × Fin m,
      c ∈ cells l ↔ ∀ t ∈ Q, Pin F E t c.1 c.2 := by
    intro l hl
    rcases andrep N pre hpre l (by rw [hprelen]; exact hL l hl) with h | ⟨Q, hQ, h⟩
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have := (hmc l c).mp hc
      rw [h _ (by rw [inp_len, hN])] at this
      exact absurd this (by simp)
    · right
      refine ⟨Q, ?_⟩
      intro c
      rw [hmc, h _ (by rw [inp_len, hN])]
      constructor
      · intro hh t ht
        exact (inp_getD F E c.1 c.2 t).mp (hh t ht)
      · intro hh t ht
        exact (inp_getD F E c.1 c.2 t).mpr (hh t ht)
  have h2 : ∀ l ∈ L, (cells l).card ≤ 2 := by
    intro l hl
    rcases rep l hl with h | ⟨Q, h⟩
    · rw [h]; simp
    · by_contra hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (show 2 < (cells l).card by omega)
      exact k1three G F E hrow hcol Q (fun i j hh => hsubL l hl ((h (i, j)).mpr hh)) a b c
        ((h a).mp ha) ((h b).mp hb) ((h c).mp hc) hab hac hbc
  have hpair : ∀ l ∈ L, ∀ c1 ∈ cells l, ∀ c2 ∈ cells l, c1 ≠ c2 →
      c1.1 ≠ c2.1 ∧ c1.2 ≠ c2.2 ∧ (c1.1, c2.2) ∈ E ∧ (c2.1, c1.2) ∈ E := by
    intro l hl c1 hc1 c2 hc2 hne
    rcases rep l hl with h | ⟨Q, h⟩
    · rw [h] at hc1
      exact absurd hc1 (Finset.notMem_empty _)
    · obtain ⟨p1, p2, ⟨t, _, r, hr, _, e⟩, ⟨t', _, r', hr', _, e'⟩⟩ :=
        k1 G F E hrow hcol Q (fun i j hh => hsubL l hl ((h (i, j)).mpr hh)) c1 c2 ((h c1).mp hc1) ((h c2).mp hc2) hne
      refine ⟨p1, p2, ?_, ?_⟩
      · rw [← e]
        exact Finset.mem_toList.mp (List.getElem_mem hr)
      · rw [← e']
        exact Finset.mem_toList.mp (List.getElem_mem hr')
  have hpin : ∀ l ∈ L, l < N → (cells l).card ≤ 1 ∧ cells l ⊆ F := by
    intro l hl hlN
    have hp : ∀ c : Fin n × Fin m, c ∈ cells l ↔ Pin F E l c.1 c.2 := by
      intro c
      rw [hmc, W_input pre _ l (by rw [inp_len, ← hN]; exact hlN), inp_getD]
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      have h1 := pinleaf G F E hrow hcol l (fun i j hh => hsubL l hl ((hp (i, j)).mpr hh)) b.1 b.2 ((hp b).mp hb)
      exact h1.2 a.1 a.2 ((hp a).mp ha)
    · intro c hc
      exact (pinleaf G F E hrow hcol l (fun i j hh => hsubL l hl ((hp (i, j)).mpr hh)) c.1 c.2 ((hp c).mp hc)).1
  obtain ⟨M, hc, hv, hb⟩ := greedy G F E N cells L h2 hsubL hpair hpin
  have hU : L.biUnion cells = G := by
    ext c
    rw [Finset.mem_biUnion, hstar]
  rw [hU] at hb
  have hfil : (L.filter (fun l => N ≤ l)).card ≤ cut := by
    have hs : L.filter (fun l => N ≤ l) ⊆ Finset.Ico N (N + cut) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_Ico]
      exact ⟨hl.2, hL l hl.1⟩
    have := Finset.card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  exact ⟨M, hc, hv, by omega⟩

theorem orchain (N : ℕ) : ∀ (l : List ℕ), l ≠ [] → (∀ t ∈ l, t < N) →
    ∃ ex : List Gate, ex.length + 1 = l.length ∧ (∀ g ∈ ex, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ∃ w, w < N + ex.length ∧ ∀ x : List Bool, x.length = N →
        ((W ex x).getD w false = true ↔ ∃ t ∈ l, x.getD t false = true) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons t l ih =>
    intro _ hl
    by_cases hnil : l = []
    · subst hnil
      refine ⟨[], rfl, by simp, t, by simpa using hl t (by simp), ?_⟩
      intro x _
      simp [W_nil]
    · obtain ⟨ex, hlen, hm, w, hw, hv⟩ := ih hnil (fun t' ht' => hl t' (by simp [ht']))
      refine ⟨ex ++ [⟨GateOp.or, [w, t]⟩], by simp; omega, ?_, N + ex.length, by simp, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hm g h
        · rw [List.mem_singleton] at h
          subst h
          simp
      · intro x hx
        have htop := top_val ex ⟨GateOp.or, [w, t]⟩ x
        rw [hx] at htop
        rw [htop]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false,
          Bool.or_eq_true]
        rw [hv x hx, W_input ex x t (by rw [hx]; exact hl t (by simp))]
        constructor
        · rintro (⟨t', ht', h⟩ | h)
          · exact ⟨t', List.mem_cons_of_mem _ ht', h⟩
          · exact ⟨t, List.mem_cons_self, h⟩
        · rintro ⟨t', ht', h⟩
          rcases List.mem_cons.mp ht' with e | e
          · exact Or.inr (e ▸ h)
          · exact Or.inl ⟨t', e, h⟩

theorem build37 {n m : ℕ} (G F E : Finset (Fin n × Fin m)) (hG : G.Nonempty)
    (M : Finset ((Fin n × Fin m) × (Fin n × Fin m)))
    (hv : ∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ (e.1.1, e.2.2) ∈ E ∧ (e.2.1, e.1.2) ∈ E) :
    ∃ (gs : List Gate) (cut : ℕ), cut ≤ gs.length ∧
      gs.length + 1 = 2 * M.card + (G \ (M.image Prod.fst ∪ M.image Prod.snd)).card +
        ((G \ (M.image Prod.fst ∪ M.image Prod.snd)) \ F).card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ t : Fin gs.length, (gs.get t).op = if t.val < cut then GateOp.and else GateOp.or) ∧
      ∃ o, o < n + m + F.card + E.card + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j ++ F.toList.map (fun p => decide (i = p.1 ∧ j = p.2)) ++
          E.toList.map (fun p => decide (i = p.1 ∨ j = p.2)))).getD o false = decide ((i, j) ∈ G) := by
  classical
  have hFl : F.toList.length = F.card := Finset.length_toList F
  have hEl : E.toList.length = E.card := Finset.length_toList E
  obtain ⟨used, hused⟩ : ∃ used, used = M.image Prod.fst ∪ M.image Prod.snd := ⟨_, rfl⟩
  rw [← hused]
  obtain ⟨N, hN⟩ : ∃ N, N = n + m + F.card + E.card := ⟨_, rfl⟩
  rw [← hN]
  have hexE : ∀ c : Fin n × Fin m, ∃ r, c ∈ E → ∃ hr : r < E.toList.length, E.toList[r] = c := by
    intro c
    by_cases hc : c ∈ E
    · obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
      exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose rE hrE using hexE
  have hexF : ∀ c : Fin n × Fin m, ∃ r, c ∈ F → ∃ hr : r < F.toList.length, F.toList[r] = c := by
    intro c
    by_cases hc : c ∈ F
    · obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
      exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose rF hrF using hexF
  obtain ⟨gM, hgM⟩ : ∃ gM : (Fin n × Fin m) × (Fin n × Fin m) → Gate, gM = fun e =>
      ⟨GateOp.and, [n + m + F.card + rE (e.1.1, e.2.2), n + m + F.card + rE (e.2.1, e.1.2)]⟩ := ⟨_, rfl⟩
  obtain ⟨gS, hgS⟩ : ∃ gS : Fin n × Fin m → Gate, gS = fun c => ⟨GateOp.and, [c.1.val, n + c.2.val]⟩ := ⟨_, rfl⟩
  obtain ⟨pre, hpre⟩ : ∃ pre : List Gate, pre = M.toList.map gM ++ ((G \ used) \ F).toList.map gS := ⟨_, rfl⟩
  have hprelen : pre.length = M.card + ((G \ used) \ F).card := by
    rw [hpre, List.length_append, List.length_map, List.length_map, Finset.length_toList, Finset.length_toList]
  have hpremem : ∀ g, g ∈ pre ↔ (∃ e ∈ M, gM e = g) ∨ (∃ c ∈ (G \ used) \ F, gS c = g) := by
    intro g
    rw [hpre, List.mem_append, List.mem_map, List.mem_map]
    simp only [Finset.mem_toList]
  have hpreop : ∀ g ∈ pre, g.op = GateOp.and ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rcases (hpremem g).mp hg with ⟨e, _, rfl⟩ | ⟨c, _, rfl⟩
    · rw [hgM]; simp
    · rw [hgS]; simp
  have hprein : ∀ g ∈ pre, ∀ a ∈ g.inputs, a < N := by
    intro g hg a ha
    rcases (hpremem g).mp hg with ⟨e, he, rfl⟩ | ⟨c, _, rfl⟩
    · rw [hgM] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨_, _, _, _, e1, e2⟩ := hv e he
      obtain ⟨h1, _⟩ := hrE _ e1
      obtain ⟨h2, _⟩ := hrE _ e2
      rcases ha with ha | ha <;> omega
    · rw [hgS] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      have := c.1.isLt
      have := c.2.isLt
      rcases ha with ha | ha <;> omega
  obtain ⟨terms, hterms⟩ : ∃ terms : List ℕ, terms = (List.range pre.length).map (fun r => N + r) ++
      ((G \ used) ∩ F).toList.map (fun c => n + m + rF c) := ⟨_, rfl⟩
  have htlen : terms.length = pre.length + ((G \ used) ∩ F).card := by
    rw [hterms, List.length_append, List.length_map, List.length_map, List.length_range, Finset.length_toList]
  have hsplitS : ((G \ used) \ F).card + ((G \ used) ∩ F).card = (G \ used).card :=
    Finset.card_sdiff_add_card_inter _ _
  have htne : terms ≠ [] := by
    intro h
    have h0 : terms.length = 0 := by rw [h]; rfl
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
    have hu0 : used = ∅ := by rw [hused, hM0]; simp
    have hG0 : G.card = 0 := by
      have := hsplitS
      rw [hu0, Finset.sdiff_empty] at this
      rw [hu0, Finset.sdiff_empty] at htlen
      rw [hu0, Finset.sdiff_empty] at hprelen
      omega
    exact (Finset.card_pos.mpr hG).ne' hG0
  have htlt : ∀ t ∈ terms, t < N + pre.length := by
    intro t ht
    rw [hterms] at ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hr
      omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, _⟩ := hrF c (Finset.mem_inter.mp (Finset.mem_toList.mp hc)).2
      omega
  obtain ⟨ex, hexlen, hmex, w, hw, hval⟩ := orchain (N + pre.length) terms htne htlt
  refine ⟨pre ++ ex, pre.length, by simp, ?_, ?_, ?_, w, by rw [List.length_append]; omega, ?_⟩
  · rw [List.length_append]
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ⟨Or.inl (hpreop g h).1, (hpreop g h).2⟩
    · exact ⟨Or.inr (hmex g h).1, (hmex g h).2⟩
  · intro t
    rw [List.get_eq_getElem]
    by_cases h : t.val < pre.length
    · rw [List.getElem_append_left h]
      simp only [h, ↓reduceIte]
      exact (hpreop _ (List.getElem_mem h)).1
    · rw [List.getElem_append_right (by omega)]
      simp only [h, ↓reduceIte]
      exact (hmex _ (List.getElem_mem _)).1
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    obtain ⟨x, hx⟩ : ∃ x : List Bool, x = PEqualNP.Represents.oneEach i j ++
        F.toList.map (fun p => decide (i = p.1 ∧ j = p.2)) ++ E.toList.map (fun p => decide (i = p.1 ∨ j = p.2)) :=
      ⟨_, rfl⟩
    rw [← hx]
    have hxlen : x.length = N := by rw [hx, inp_len, hN]
    have hxpin : ∀ t, x.getD t false = true ↔ Pin F E t i j := by
      intro t
      rw [hx]
      exact inp_getD F E i j t
    have crosspin : ∀ c ∈ E, (x.getD (n + m + F.card + rE c) false = true ↔ (i = c.1 ∨ j = c.2)) := by
      intro c hc
      obtain ⟨hr, e⟩ := hrE c hc
      rw [hxpin]
      unfold Pin
      constructor
      · rintro (h | h | ⟨r, hr', h, _⟩ | ⟨r, hr', h, b⟩)
        · omega
        · omega
        · omega
        · have er : r = rE c := by omega
          subst er
          rw [e] at b
          exact b
      · intro h
        exact Or.inr (Or.inr (Or.inr ⟨rE c, hr, rfl, by rw [e]; exact h⟩))
    have cellpin : ∀ c ∈ F, (x.getD (n + m + rF c) false = true ↔ (i, j) = c) := by
      intro c hc
      obtain ⟨hr, e⟩ := hrF c hc
      rw [hxpin]
      unfold Pin
      constructor
      · rintro (h | h | ⟨r, hr', h, b⟩ | ⟨r, hr', h, _⟩)
        · omega
        · omega
        · have er : r = rF c := by omega
          subst er
          rw [e] at b
          exact b.symm
        · omega
      · intro h
        exact Or.inr (Or.inr (Or.inl ⟨rF c, hr, rfl, by rw [e]; exact h.symm⟩))
    have rowpin : ∀ a : Fin n, (x.getD a.val false = true ↔ i = a) := by
      intro a
      have := a.isLt
      rw [hxpin]
      unfold Pin
      constructor
      · rintro (h | h | ⟨r, hr', h, _⟩ | ⟨r, hr', h, _⟩)
        · exact (Fin.ext h).symm
        · omega
        · omega
        · omega
      · intro h
        exact Or.inl (by rw [h])
    have colpin : ∀ b : Fin m, (x.getD (n + b.val) false = true ↔ j = b) := by
      intro b
      have := b.isLt
      rw [hxpin]
      unfold Pin
      constructor
      · rintro (h | h | ⟨r, hr', h, _⟩ | ⟨r, hr', h, _⟩)
        · omega
        · exact (Fin.ext (by omega)).symm
        · omega
        · omega
      · intro h
        exact Or.inr (Or.inl (by rw [h]))
    obtain ⟨ev, hev⟩ : ∃ ev : Gate → Bool, ev = fun g => g.op.eval (g.inputs.map fun a => x.getD a false) := ⟨_, rfl⟩
    have hWpre : W pre x = x ++ pre.map ev := by
      rw [W_inputs_only x pre (by
        intro g hg a ha
        rw [hxlen]
        exact hprein g hg a ha), hev]
    have evM : ∀ e ∈ M, (ev (gM e) = true ↔ ((i, j) = e.1 ∨ (i, j) = e.2)) := by
      intro e he
      obtain ⟨_, _, d1, d2, e1, e2⟩ := hv e he
      rw [hev, hgM]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true,
        Bool.and_eq_true]
      rw [crosspin _ e1, crosspin _ e2]
      constructor
      · rintro ⟨a | a, b | b⟩
        · exact absurd (a.symm.trans b) d1
        · exact Or.inl (Prod.ext a b)
        · exact Or.inr (Prod.ext b a)
        · exact absurd (b.symm.trans a) d2
      · rintro (h | h)
        · exact ⟨Or.inl (congrArg Prod.fst h), Or.inr (congrArg Prod.snd h)⟩
        · exact ⟨Or.inr (congrArg Prod.snd h), Or.inl (congrArg Prod.fst h)⟩
    have evS : ∀ c : Fin n × Fin m, (ev (gS c) = true ↔ (i, j) = c) := by
      intro c
      rw [hev, hgS]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true,
        Bool.and_eq_true]
      rw [rowpin, colpin]
      constructor
      · rintro ⟨a, b⟩
        exact Prod.ext a b
      · intro h
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hmemused : ∀ c, c ∈ used ↔ ∃ e ∈ M, c = e.1 ∨ c = e.2 := by
      intro c
      rw [hused, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
        · exact ⟨e, he, Or.inl h.symm⟩
        · exact ⟨e, he, Or.inr h.symm⟩
      · rintro ⟨e, he, h | h⟩
        · exact Or.inl ⟨e, he, h.symm⟩
        · exact Or.inr ⟨e, he, h.symm⟩
    rw [W_append, Bool.eq_iff_iff, hval _ (by rw [W_length, hxlen]), decide_eq_true_iff, hWpre]
    constructor
    · rintro ⟨t, ht, hvt⟩
      rw [hterms] at ht
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        have hr' := List.mem_range.mp hr
        rw [List.getD_append_right _ _ _ _ (by rw [hxlen]; omega), hxlen, Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr'] at hvt
        simp only [Option.map_some, Option.getD_some] at hvt
        rcases (hpremem _).mp (List.getElem_mem hr') with ⟨e, he, hg⟩ | ⟨c, hc, hg⟩
        · rw [← hg, evM e he] at hvt
          rcases hvt with h1 | h1
          · rw [h1]; exact (hv e he).1
          · rw [h1]; exact (hv e he).2.1
        · rw [← hg, evS c] at hvt
          rw [hvt]
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).1
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        have hc' := Finset.mem_inter.mp (Finset.mem_toList.mp hc)
        obtain ⟨h1, _⟩ := hrF c hc'.2
        rw [List.getD_append _ _ _ _ (by rw [hxlen]; omega), cellpin c hc'.2] at hvt
        rw [hvt]
        exact (Finset.mem_sdiff.mp hc'.1).1
    · intro hg
      have fromgate : ∀ g ∈ pre, ev g = true → ∃ t ∈ terms, (x ++ pre.map ev).getD t false = true := by
        intro g hgp hvg
        obtain ⟨r, hr, hgr⟩ := List.mem_iff_getElem.mp hgp
        refine ⟨N + r, ?_, ?_⟩
        · rw [hterms]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
        · rw [List.getD_append_right _ _ _ _ (by rw [hxlen]; omega), hxlen, Nat.add_sub_cancel_left,
            List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
          simp only [Option.map_some, Option.getD_some]
          rw [hgr]
          exact hvg
      by_cases hu : (i, j) ∈ used
      · obtain ⟨e, he, h⟩ := (hmemused _).mp hu
        exact fromgate (gM e) ((hpremem _).mpr (Or.inl ⟨e, he, rfl⟩)) ((evM e he).mpr h)
      · by_cases hf : (i, j) ∈ F
        · have hc : (i, j) ∈ (G \ used) ∩ F := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg, hu⟩, hf⟩
          obtain ⟨h1, _⟩ := hrF (i, j) hf
          refine ⟨n + m + rF (i, j), ?_, ?_⟩
          · rw [hterms]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr hc, rfl⟩)
          · rw [List.getD_append _ _ _ _ (by rw [hxlen]; omega), cellpin (i, j) hf]
        · have hc : (i, j) ∈ (G \ used) \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hg, hu⟩, hf⟩
          exact fromgate (gS (i, j)) ((hpremem _).mpr (Or.inr ⟨(i, j), hc, rfl⟩)) ((evS (i, j)).mpr rfl)

theorem pair_inj {α : Type} [DecidableEq α] (M : Finset (α × α))
    (hc : (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card) :
    Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
  have ha : (M.image Prod.fst).card ≤ M.card := Finset.card_image_le
  have hb : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
  have hu := Finset.card_union_add_card_inter (M.image Prod.fst) (M.image Prod.snd)
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

theorem bound1 {n : ℕ} (G E : Finset (Fin n × Fin n)) (M : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (hc : (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card)
    (hv : ∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ (e.1.1, e.2.2) ∈ E ∧ (e.2.1, e.1.2) ∈ E) :
    2 * M.card ≤ E.card * E.card - E.card := by
  classical
  have hdis := pair_inj M hc
  obtain ⟨f1, hf1⟩ : ∃ f1 : (Fin n × Fin n) × (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n),
      f1 = fun e => ((e.1.1, e.2.2), (e.2.1, e.1.2)) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : (Fin n × Fin n) × (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n),
      f2 = fun e => ((e.2.1, e.1.2), (e.1.1, e.2.2)) := ⟨_, rfl⟩
  have i1 : Function.Injective f1 := by
    intro e e' h
    rw [hf1] at h
    have h1 := (Prod.mk.inj (Prod.mk.inj h).1)
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2)
    exact Prod.ext (Prod.ext h1.1 h2.2) (Prod.ext h2.1 h1.2)
  have i2 : Function.Injective f2 := by
    intro e e' h
    rw [hf2] at h
    have h1 := (Prod.mk.inj (Prod.mk.inj h).1)
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2)
    exact Prod.ext (Prod.ext h2.1 h1.2) (Prod.ext h1.1 h2.2)
  have c1 : (M.image f1).card = M.card := Finset.card_image_of_injective _ i1
  have c2 : (M.image f2).card = M.card := Finset.card_image_of_injective _ i2
  have hd : Disjoint (M.image f1) (M.image f2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨e', he', h⟩ := Finset.mem_image.mp hx2
    rw [hf1, hf2] at h
    have h1 := (Prod.mk.inj (Prod.mk.inj h).1)
    have h2 := (Prod.mk.inj (Prod.mk.inj h).2)
    have e1 : e.1 = e'.2 := Prod.ext h1.1.symm h2.2.symm
    exact Finset.disjoint_left.mp hdis (Finset.mem_image.mpr ⟨e, he, rfl⟩) (Finset.mem_image.mpr ⟨e', he', e1.symm⟩)
  have hsub : M.image f1 ∪ M.image f2 ⊆ E.offDiag := by
    intro x hx
    rw [Finset.mem_offDiag]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, d1, _, e1, e2⟩ := hv e he
      rw [hf1]
      exact ⟨e1, e2, fun h => d1 (Prod.mk.inj h).1⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, _, d1, _, e1, e2⟩ := hv e he
      rw [hf2]
      exact ⟨e2, e1, fun h => d1 (Prod.mk.inj h).1.symm⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, c1, c2, Finset.offDiag_card] at h3
  omega

theorem bound2 (n : ℕ) (hn : 2 ≤ n) (E : Finset (Fin (n + 1) × Fin (n + 1)))
    (M : Finset ((Fin (n + 1) × Fin (n + 1)) × (Fin (n + 1) × Fin (n + 1))))
    (G : Finset (Fin (n + 1) × Fin (n + 1))) (hG : ∀ c, c ∈ G ↔ (c.1.val < n ∧ c.2.val < n))
    (hc : (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card)
    (hv : ∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ (e.1.1, e.2.2) ∈ E ∧ (e.2.1, e.1.2) ∈ E) :
    G.card = n * n ∧ 2 * M.card ≤ n * n ∧ 2 * M.card + 2 * n ≤ n * n + E.card := by
  classical
  obtain ⟨used, hused⟩ : ∃ used, used = M.image Prod.fst ∪ M.image Prod.snd := ⟨_, rfl⟩
  rw [← hused] at hc
  obtain ⟨rows, hrows⟩ : ∃ rows : Finset (Fin (n + 1)), rows = Finset.univ.filter (fun i => i.val < n) := ⟨_, rfl⟩
  have hrm : ∀ i, i ∈ rows ↔ i.val < n := by intro i; rw [hrows]; simp
  have hrc : rows.card = n := by
    have e : rows = Finset.univ.erase (Fin.last n) := by
      ext i
      rw [hrm, Finset.mem_erase]
      have := i.isLt
      constructor
      · intro h
        exact ⟨fun e => by rw [e] at h; simp at h, Finset.mem_univ _⟩
      · rintro ⟨h, _⟩
        by_contra h2
        exact h (Fin.ext (by simp; omega))
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hGc : G.card = n * n := by
    have e : G = rows ×ˢ rows := by
      ext c
      rw [hG, Finset.mem_product, hrm, hrm]
    rw [e, Finset.card_product, hrc]
  have husub : used ⊆ G := by
    intro c hc'
    rw [hused] at hc'
    rcases Finset.mem_union.mp hc' with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).2.1
  have hle := Finset.card_le_card husub
  have hsd := Finset.card_sdiff_add_card_eq_card husub
  have K : ∀ i j, (i, j) ∈ used → ∃ b, (i, b) ∈ E ∧ b ≠ j ∧ b.val < n := by
    intro i j h
    rw [hused] at h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e, he, h1⟩ := Finset.mem_image.mp h
      obtain ⟨_, g2, _, d2, e1, _⟩ := hv e he
      have a1 : e.1.1 = i := congrArg Prod.fst h1
      have a2 : e.1.2 = j := congrArg Prod.snd h1
      exact ⟨e.2.2, a1 ▸ e1, fun hh => d2 (a2.trans hh.symm), ((hG _).mp g2).2⟩
    · obtain ⟨e, he, h1⟩ := Finset.mem_image.mp h
      obtain ⟨g1, _, _, d2, _, e2⟩ := hv e he
      have a1 : e.2.1 = i := congrArg Prod.fst h1
      have a2 : e.2.2 = j := congrArg Prod.snd h1
      exact ⟨e.1.2, a1 ▸ e2, fun hh => d2 (hh.trans a2.symm), ((hG _).mp g1).2⟩
  have hper : ∀ i ∈ rows, 2 ≤ ((G \ used).filter (fun c => c.1 = i)).card + (E.filter (fun c => c.1 = i)).card := by
    intro i hi
    have hi' := (hrm i).mp hi
    have j0lt : (0 : ℕ) < n + 1 := by omega
    have j1lt : (1 : ℕ) < n + 1 := by omega
    by_cases h2 : 2 ≤ (E.filter (fun c => c.1 = i)).card
    · omega
    · by_cases h0 : (E.filter (fun c => c.1 = i)).card = 0
      · have hno : ∀ b, (i, b) ∉ E := by
          intro b hb
          have : (i, b) ∈ E.filter (fun c => c.1 = i) := Finset.mem_filter.mpr ⟨hb, rfl⟩
          rw [Finset.card_eq_zero.mp h0] at this
          exact absurd this (Finset.notMem_empty _)
        have hin : ∀ j : Fin (n + 1), j.val < n → (i, j) ∈ (G \ used).filter (fun c => c.1 = i) := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(hG _).mpr ⟨hi', hj⟩, ?_⟩, rfl⟩
          intro hu
          obtain ⟨b, hb, _, _⟩ := K i j hu
          exact hno b hb
        have h1 : 1 < ((G \ used).filter (fun c => c.1 = i)).card := by
          rw [Finset.one_lt_card]
          refine ⟨(i, ⟨0, j0lt⟩), hin ⟨0, j0lt⟩ (by simp; omega), (i, ⟨1, j1lt⟩), hin ⟨1, j1lt⟩ (by simp; omega), ?_⟩
          intro h
          have := congrArg (fun c : Fin (n + 1) × Fin (n + 1) => c.2.val) h
          simp at this
        omega
      · have h1 : (E.filter (fun c => c.1 = i)).card = 1 := by omega
        obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp h1
        have hc0m : c0 ∈ E.filter (fun c => c.1 = i) := by rw [hc0]; simp
        have hc0i : c0.1 = i := (Finset.mem_filter.mp hc0m).2
        have honly : ∀ b, (i, b) ∈ E → b = c0.2 := by
          intro b hb
          have : (i, b) ∈ E.filter (fun c => c.1 = i) := Finset.mem_filter.mpr ⟨hb, rfl⟩
          rw [hc0, Finset.mem_singleton] at this
          rw [← this]
        have hex : ∃ j : Fin (n + 1), j.val < n ∧ (i, j) ∉ used := by
          by_cases hb0 : c0.2.val < n
          · refine ⟨c0.2, hb0, ?_⟩
            intro hu
            obtain ⟨b, hb, hne, _⟩ := K i c0.2 hu
            exact hne (honly b hb)
          · refine ⟨⟨0, j0lt⟩, by simp; omega, ?_⟩
            intro hu
            obtain ⟨b, hb, _, hlt⟩ := K i _ hu
            rw [honly b hb] at hlt
            exact hb0 hlt
        obtain ⟨j, hj, hju⟩ := hex
        have hpos : 0 < ((G \ used).filter (fun c => c.1 = i)).card :=
          Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(hG _).mpr ⟨hi', hj⟩, hju⟩, rfl⟩⟩
        omega
  have hsumU : (G \ used).card = ∑ i ∈ rows, ((G \ used).filter (fun c => c.1 = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun c hc' => (hrm _).mpr ((hG c).mp (Finset.mem_sdiff.mp hc').1).1)
  have hsumE : ∑ i ∈ rows, (E.filter (fun c => c.1 = i)).card ≤ E.card := by
    rw [← Finset.card_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    refine Finset.card_le_card ?_
    intro c hc'
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hc'
    exact (Finset.mem_filter.mp h).1
  have hsum2 := Finset.card_nsmul_le_sum rows
    (fun i => ((G \ used).filter (fun c => c.1 = i)).card + (E.filter (fun c => c.1 = i)).card) 2 hper
  rw [Finset.sum_add_distrib, ← hsumU, hrc, smul_eq_mul] at hsum2
  refine ⟨hGc, by omega, by omega⟩

theorem lower38 (n k : ℕ) (hn : 2 ≤ n) (E : Finset (Fin (n + 1) × Fin (n + 1))) (hE : E.card ≤ k)
    (gs : List Gate) (cut : ℕ) (hcut : cut ≤ gs.length)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hop : ∀ t : Fin gs.length, (gs.get t).op = if t.val < cut then GateOp.and else GateOp.or)
    (o : ℕ) (ho : o < 2 * (n + 1) + E.card + gs.length)
    (vo : ∀ i j : Fin (n + 1), (W gs (PEqualNP.Represents.oneEach i j ++
      E.toList.map (fun p => decide (i = p.1 ∨ j = p.2)))).getD o false = decide (i.val < n ∧ j.val < n)) :
    (if k ≤ n then 2 * n * n - 1 - k * (k - 1) else n * n + n - 1 - 2 * (min n (k - n) / 2)) ≤ gs.length := by
  classical
  obtain ⟨G, hGd⟩ : ∃ G : Finset (Fin (n + 1) × Fin (n + 1)),
      G = Finset.univ.filter (fun c => c.1.val < n ∧ c.2.val < n) := ⟨_, rfl⟩
  have hG : ∀ c, c ∈ G ↔ (c.1.val < n ∧ c.2.val < n) := by intro c; rw [hGd]; simp
  have hrow : ∀ i, ∃ j, (i, j) ∉ G := fun i => ⟨Fin.last n, fun h => by have := ((hG _).mp h).2; simp at this⟩
  have hcol : ∀ j, ∃ i, (i, j) ∉ G := fun j => ⟨Fin.last n, fun h => by have := ((hG _).mp h).1; simp at this⟩
  obtain ⟨M, hc, hv, hb⟩ := floor37 G ∅ E hrow hcol gs cut hcut hm hop o (by rw [Finset.card_empty]; omega) (by
    intro i j
    rw [Finset.toList_empty, List.map_nil, List.append_nil, vo i j]
    exact decide_eq_decide.mpr (hG (i, j)).symm)
  rw [Finset.sdiff_empty] at hb
  obtain ⟨hGc, h2M, hB2⟩ := bound2 n hn E M G hG hc hv
  have hB1 := bound1 G E M hc hv
  have husub : (M.image Prod.fst ∪ M.image Prod.snd) ⊆ G := by
    intro c hc'
    rcases Finset.mem_union.mp hc' with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).2.1
  have hsd := Finset.card_sdiff_add_card_eq_card husub
  rw [hc, hGc] at hsd
  split_ifs with hk
  · have e1 : E.card * E.card - E.card ≤ k * (k - 1) := by
      rw [← Nat.mul_sub_one]
      exact Nat.mul_le_mul hE (Nat.sub_le_sub_right hE 1)
    have e2 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
    omega
  · obtain ⟨r, hr⟩ : ∃ r, n * n = n + 2 * r := by
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self n
      refine ⟨r, ?_⟩
      have h1 := Nat.mul_sub_one n n
      have h2 := Nat.le_mul_self n
      omega
    omega

theorem upper38 (n k : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Finset (Fin (n + 1) × Fin (n + 1))) (gs : List Gate) (cut : ℕ), E.card ≤ k ∧ cut ≤ gs.length ∧
      gs.length ≤ (if k ≤ n then 2 * n * n - 1 - k * (k - 1) else n * n + n - 1 - 2 * (min n (k - n) / 2)) ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ t : Fin gs.length, (gs.get t).op = if t.val < cut then GateOp.and else GateOp.or) ∧
      ∃ o, o < 2 * (n + 1) + E.card + gs.length ∧ ∀ i j : Fin (n + 1),
        (W gs (PEqualNP.Represents.oneEach i j ++ E.toList.map (fun p => decide (i = p.1 ∨ j = p.2)))).getD o false =
          decide (i.val < n ∧ j.val < n) := by
  classical
  obtain ⟨G, hGd⟩ : ∃ G : Finset (Fin (n + 1) × Fin (n + 1)),
      G = Finset.univ.filter (fun c => c.1.val < n ∧ c.2.val < n) := ⟨_, rfl⟩
  have hG : ∀ c, c ∈ G ↔ (c.1.val < n ∧ c.2.val < n) := by intro c; rw [hGd]; simp
  obtain ⟨k', hk'⟩ : ∃ k', k' = min k n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = min n (k - n) / 2 := ⟨_, rfl⟩
  have hk'n : k' ≤ n := by omega
  have hq2 : 2 * q ≤ n := by omega
  obtain ⟨ι, hιd⟩ : ∃ ι : ℕ → Fin (n + 1), ι = fun a => ⟨a % (n + 1), Nat.mod_lt _ (by omega)⟩ := ⟨_, rfl⟩
  have hι : ∀ a, a < n + 1 → (ι a).val = a := by
    intro a ha
    rw [hιd]
    exact Nat.mod_eq_of_lt ha
  have hιinj : ∀ a b, a < n + 1 → b < n + 1 → ι a = ι b → a = b := by
    intro a b ha hb h
    have := congrArg Fin.val h
    rw [hι a ha, hι b hb] at this
    exact this
  obtain ⟨D, hD⟩ : ∃ D, D = (Finset.range k').image (fun t => (ι t, ι t)) := ⟨_, rfl⟩
  obtain ⟨E2a, hE2a⟩ : ∃ E2a, E2a = (Finset.range q).image (fun p => (ι (2 * p), ι (2 * p + 1))) := ⟨_, rfl⟩
  obtain ⟨E2b, hE2b⟩ : ∃ E2b, E2b = (Finset.range q).image (fun p => (ι (2 * p + 1), ι (2 * p))) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = ((Finset.range k') ×ˢ (Finset.range k')).filter (fun ab : ℕ × ℕ => ab.1 < ab.2) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = P1.image (fun ab : ℕ × ℕ => ((ι ab.1, ι ab.2), (ι ab.2, ι ab.1))) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = (Finset.range q).image
      (fun p => ((ι (2 * p), ι (2 * p)), (ι (2 * p + 1), ι (2 * p + 1)))) := ⟨_, rfl⟩
  have hP1m : ∀ ab : ℕ × ℕ, ab ∈ P1 ↔ (ab.1 < k' ∧ ab.2 < k' ∧ ab.1 < ab.2) := by
    intro ab
    rw [hP1, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    tauto
  have hEc : (D ∪ (E2a ∪ E2b)).card ≤ k := by
    have h1 : D.card ≤ k' := by rw [hD]; exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h2 : E2a.card ≤ q := by rw [hE2a]; exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h3 : E2b.card ≤ q := by rw [hE2b]; exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h4 := Finset.card_union_le D (E2a ∪ E2b)
    have h5 := Finset.card_union_le E2a E2b
    omega
  have hv : ∀ e ∈ M1 ∪ M2, e.1 ∈ G ∧ e.2 ∈ G ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
      (e.1.1, e.2.2) ∈ D ∪ (E2a ∪ E2b) ∧ (e.2.1, e.1.2) ∈ D ∪ (E2a ∪ E2b) := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · rw [hM1] at h
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a1, a2, a3⟩ := (hP1m ab).mp hab
      have ne1 : ι ab.1 ≠ ι ab.2 := fun hh => by have := hιinj _ _ (by omega) (by omega) hh; omega
      refine ⟨(hG _).mpr ⟨by rw [hι _ (by omega)]; omega, by rw [hι _ (by omega)]; omega⟩,
        (hG _).mpr ⟨by rw [hι _ (by omega)]; omega, by rw [hι _ (by omega)]; omega⟩, ne1, fun hh => ne1 hh.symm, ?_, ?_⟩
      · exact Finset.mem_union_left _ (by rw [hD]; exact Finset.mem_image.mpr ⟨ab.1, Finset.mem_range.mpr a1, rfl⟩)
      · exact Finset.mem_union_left _ (by rw [hD]; exact Finset.mem_image.mpr ⟨ab.2, Finset.mem_range.mpr a2, rfl⟩)
    · rw [hM2] at h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      have hp' := Finset.mem_range.mp hp
      have ne1 : ι (2 * p) ≠ ι (2 * p + 1) := fun hh => by have := hιinj _ _ (by omega) (by omega) hh; omega
      refine ⟨(hG _).mpr ⟨by rw [hι _ (by omega)]; omega, by rw [hι _ (by omega)]; omega⟩,
        (hG _).mpr ⟨by rw [hι _ (by omega)]; omega, by rw [hι _ (by omega)]; omega⟩, ne1, ne1, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by rw [hE2a]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by rw [hE2b]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩))
  have hMc : 2 * (M1 ∪ M2).card ≤ k' * k' - k' + 2 * q := by
    have h1 : M1.card ≤ P1.card := by rw [hM1]; exact Finset.card_image_le
    have h2 : M2.card ≤ q := by rw [hM2]; exact Finset.card_image_le.trans (by rw [Finset.card_range])
    have h3 := Finset.card_union_le M1 M2
    have h4 : 2 * P1.card ≤ k' * k' - k' := by
      have hsub : P1 ∪ P1.image Prod.swap ⊆ (Finset.range k').offDiag := by
        intro x hx
        rw [Finset.mem_offDiag, Finset.mem_range, Finset.mem_range]
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨a1, a2, a3⟩ := (hP1m x).mp h
          exact ⟨a1, a2, by omega⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨a1, a2, a3⟩ := (hP1m y).mp hy
          exact ⟨a2, a1, by simp; omega⟩
      have hd : Disjoint P1 (P1.image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        obtain ⟨_, _, a3⟩ := (hP1m y).mp hy
        obtain ⟨_, _, b3⟩ := (hP1m _).mp hx1
        simp at b3
        omega
      have h5 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Prod.swap_injective,
        Finset.offDiag_card, Finset.card_range] at h5
      omega
    omega
  obtain ⟨used, hused⟩ : ∃ used, used = (M1 ∪ M2).image Prod.fst ∪ (M1 ∪ M2).image Prod.snd := ⟨_, rfl⟩
  have husub : used ⊆ G := by
    intro c hc'
    rw [hused] at hc'
    rcases Finset.mem_union.mp hc' with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hv e he).2.1
  have huc : k' * k' - k' + 2 * q ≤ used.card := by
    obtain ⟨U1, hU1⟩ : ∃ U1, U1 = (Finset.range k').offDiag.image (fun ab : ℕ × ℕ => (ι ab.1, ι ab.2)) := ⟨_, rfl⟩
    obtain ⟨U2, hU2⟩ : ∃ U2, U2 = (Finset.range (2 * q)).image (fun t => (ι t, ι t)) := ⟨_, rfl⟩
    have c1 : U1.card = k' * k' - k' := by
      rw [hU1, Finset.card_image_of_injOn, Finset.offDiag_card, Finset.card_range]
      intro x hx y hy h
      have hx' := Finset.mem_offDiag.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_offDiag.mp (Finset.mem_coe.mp hy)
      have x1 := Finset.mem_range.mp hx'.1
      have x2 := Finset.mem_range.mp hx'.2.1
      have y1 := Finset.mem_range.mp hy'.1
      have y2 := Finset.mem_range.mp hy'.2.1
      have h' := Prod.mk.inj h
      exact Prod.ext (hιinj _ _ (by omega) (by omega) h'.1) (hιinj _ _ (by omega) (by omega) h'.2)
    have c2 : U2.card = 2 * q := by
      rw [hU2, Finset.card_image_of_injOn, Finset.card_range]
      intro x hx y hy h
      have x1 := Finset.mem_range.mp (Finset.mem_coe.mp hx)
      have y1 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      exact hιinj _ _ (by omega) (by omega) (Prod.mk.inj h).1
    have hd : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [hU1] at hx1
      rw [hU2] at hx2
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨t, ht, h⟩ := Finset.mem_image.mp hx2
      have hab' := Finset.mem_offDiag.mp hab
      have a1 := Finset.mem_range.mp hab'.1
      have a2 := Finset.mem_range.mp hab'.2.1
      have h' := Prod.mk.inj h
      exact hab'.2.2 (hιinj _ _ (by omega) (by omega) (h'.1.symm.trans h'.2))
    have hsub : U1 ∪ U2 ⊆ used := by
      intro x hx
      rw [hused]
      rcases Finset.mem_union.mp hx with h | h
      · rw [hU1] at h
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp h
        have hab' := Finset.mem_offDiag.mp hab
        have a1 := Finset.mem_range.mp hab'.1
        have a2 := Finset.mem_range.mp hab'.2.1
        by_cases hlt : ab.1 < ab.2
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((ι ab.1, ι ab.2), (ι ab.2, ι ab.1)), ?_, rfl⟩)
          exact Finset.mem_union_left _ (by
            rw [hM1]
            exact Finset.mem_image.mpr ⟨ab, (hP1m ab).mpr ⟨a1, a2, hlt⟩, rfl⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((ι ab.2, ι ab.1), (ι ab.1, ι ab.2)), ?_, rfl⟩)
          exact Finset.mem_union_left _ (by
            rw [hM1]
            exact Finset.mem_image.mpr ⟨(ab.2, ab.1), (hP1m _).mpr ⟨a2, a1, by
              have := hab'.2.2
              simp only
              omega⟩, rfl⟩)
      · rw [hU2] at h
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        have ht' := Finset.mem_range.mp ht
        have hp : t / 2 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · have et : t = 2 * (t / 2) := by omega
          refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨((ι (2 * (t / 2)), ι (2 * (t / 2))), (ι (2 * (t / 2) + 1), ι (2 * (t / 2) + 1))), ?_, by rw [← et]⟩)
          exact Finset.mem_union_right _ (by
            rw [hM2]
            exact Finset.mem_image.mpr ⟨t / 2, hp, rfl⟩)
        · have et : t = 2 * (t / 2) + 1 := by omega
          refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨((ι (2 * (t / 2)), ι (2 * (t / 2))), (ι (2 * (t / 2) + 1), ι (2 * (t / 2) + 1))), ?_, by rw [← et]⟩)
          exact Finset.mem_union_right _ (by
            rw [hM2]
            exact Finset.mem_image.mpr ⟨t / 2, hp, rfl⟩)
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, c1, c2] at h5
    exact h5
  have hGne : G.Nonempty := ⟨(ι 0, ι 0), (hG _).mpr ⟨by rw [hι 0 (by omega)]; omega, by rw [hι 0 (by omega)]; omega⟩⟩
  obtain ⟨hGc, _, _⟩ : G.card = n * n ∧ True ∧ True := by
    obtain ⟨rows, hrows⟩ : ∃ rows : Finset (Fin (n + 1)), rows = Finset.univ.filter (fun i => i.val < n) := ⟨_, rfl⟩
    have hrm : ∀ i, i ∈ rows ↔ i.val < n := by intro i; rw [hrows]; simp
    have hrc : rows.card = n := by
      have e : rows = Finset.univ.erase (Fin.last n) := by
        ext i
        rw [hrm, Finset.mem_erase]
        have := i.isLt
        constructor
        · intro h
          exact ⟨fun e => by rw [e] at h; simp at h, Finset.mem_univ _⟩
        · rintro ⟨h, _⟩
          by_contra h2
          exact h (Fin.ext (by simp; omega))
      rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have e : G = rows ×ˢ rows := by
      ext c
      rw [hG, Finset.mem_product, hrm, hrm]
    exact ⟨by rw [e, Finset.card_product, hrc], trivial, trivial⟩
  obtain ⟨gs, cut, hcut, hlen, hmo, hop, o, ho, hvo⟩ := build37 G ∅ (D ∪ (E2a ∪ E2b)) hGne (M1 ∪ M2) hv
  rw [← hused, Finset.sdiff_empty] at hlen
  have hsd := Finset.card_sdiff_add_card_eq_card husub
  rw [hGc] at hsd
  refine ⟨D ∪ (E2a ∪ E2b), gs, cut, hEc, hcut, ?_, hmo, hop, o, ?_, ?_⟩
  · split_ifs with hk
    · have e1 : k' = k := by omega
      have e2 : q = 0 := by omega
      have e3 : k * k - k = k * (k - 1) := (Nat.mul_sub_one k k).symm
      have e4 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
      rw [e1, e2] at hMc huc
      omega
    · have e1 : k' = n := by omega
      have e2 := Nat.le_mul_self n
      rw [e1] at hMc huc
      omega
  · rw [Finset.card_empty] at ho
    omega
  · intro i j
    have := hvo i j
    rw [Finset.toList_empty, List.map_nil, List.append_nil] at this
    rw [this]
    exact decide_eq_decide.mpr (hG (i, j))

end PEqualNP.Outside.L_meta_60938

theorem PEqualNP.Outside.L_meta_60938 :
∀ (n k s : ℕ) (_ : 2 ≤ n),
  (∃ (E : Finset (Fin (n+1) × Fin (n+1))) (C : PEqualNP.CircuitLowerBounds.Circuit) (cut : ℕ),
    E.card ≤ k ∧ PEqualNP.MetaComplexity.Monotone2 C ∧ cut ≤ C.size ∧ C.size ≤ s ∧
    (∀ t : Fin C.gates.length, (C.gates.get t).op = if t.val < cut then .and else .or) ∧
    C.output < 2 * (n+1) + E.card + C.size ∧
    ∀ i j : Fin (n+1),
      C.eval (PEqualNP.Represents.oneEach i j ++
        E.toList.map (fun p => decide (i = p.1 ∨ j = p.2))) =
        decide (i.val < n ∧ j.val < n)) ↔
    (if k ≤ n then 2*n*n - 1 - k*(k-1)
     else n*n + n - 1 - 2*(min n (k-n) / 2)) ≤ s := by
  intro n k s hn
  constructor
  · rintro ⟨E, C, cut, hE, hM, hcut, hsz, hop, ho, hv⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have h := PEqualNP.Outside.L_meta_60938.lower38 n k hn E hE C.gates cut hcut hmono hop C.output ho
      (fun i j => hv i j)
    have hsz' : C.gates.length ≤ s := hsz
    exact h.trans hsz'
  · intro hs
    obtain ⟨E, gs, cut, hE, hcut, hlen, hmo, hop, o, ho, hvo⟩ := PEqualNP.Outside.L_meta_60938.upper38 n k hn
    refine ⟨E, ⟨gs, o⟩, cut, hE, ?_, hcut, ?_, hop, ho, hvo⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      exact hlen.trans hs
