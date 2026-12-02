import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60935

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

theorem LR (N : ℕ) : ∀ (k : ℕ) (G : Finset ℕ), G.card = k + 1 → ∀ (LL : Finset (Finset ℕ)),
    (∀ F ∈ LL, F.Nonempty ∧ F ⊆ G) → (∀ F ∈ LL, ∀ H ∈ LL, Disjoint F H ∨ F ⊆ H ∨ H ⊆ F) →
    (∀ i ∈ G, i < N) → ∀ gs : List Gate, ∃ ex : List Gate, ex.length = k ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∀ F, (F = G ∨ F ∈ LL) → ∃ w, w < N + gs.length + ex.length ∧
        ∀ x : List Bool, x.length = N →
          (W (gs ++ ex) x).getD w false = decide (∃ i ∈ F, x.getD i false = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG LL hLL hlam hGN gs
    cases k with
    | zero =>
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hG
      refine ⟨[], rfl, by intro g' h'; simp at h', ?_⟩
      intro F hF
      have hFG : F = {g} := by
        rcases hF with h | h
        · rw [h, hg]
        · obtain ⟨hne, hsub⟩ := hLL F h
          rw [hg] at hsub
          exact (Finset.subset_singleton_iff.mp hsub).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
      refine ⟨g, by have := hGN g (by rw [hg]; simp); omega, ?_⟩
      intro x hx
      rw [List.append_nil, W_input gs x g (by rw [hx]; exact hGN g (by rw [hg]; simp)), hFG]
      simp
    | succ k =>
      classical
      have hex : ∃ F0 : Finset ℕ, F0.Nonempty ∧ F0 ⊆ G ∧ F0 ≠ G ∧
          ∀ F ∈ LL, F ≠ G → F ⊆ F0 ∨ Disjoint F F0 := by
        by_cases hP : (LL.filter (fun F => F ≠ G)).Nonempty
        · obtain ⟨F0, hF0, hmax⟩ := Finset.exists_max_image _ Finset.card hP
          have hF0' := Finset.mem_filter.mp hF0
          refine ⟨F0, (hLL F0 hF0'.1).1, (hLL F0 hF0'.1).2, hF0'.2, ?_⟩
          intro F hF hFG
          rcases hlam F hF F0 hF0'.1 with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · have hc := hmax F (Finset.mem_filter.mpr ⟨hF, hFG⟩)
            have := Finset.eq_of_subset_of_card_le h hc
            exact Or.inl (this ▸ Finset.Subset.refl _)
        · obtain ⟨g, hg⟩ : G.Nonempty := Finset.card_pos.mp (by omega)
          refine ⟨{g}, Finset.singleton_nonempty g, Finset.singleton_subset_iff.mpr hg, ?_, ?_⟩
          · intro h
            rw [← h, Finset.card_singleton] at hG
            omega
          · intro F hF hFG
            exact absurd ⟨F, Finset.mem_filter.mpr ⟨hF, hFG⟩⟩ hP
      obtain ⟨F0, hF0ne, hF0G, hF0neG, hstar⟩ := hex
      have hc1 : 0 < F0.card := Finset.card_pos.mpr hF0ne
      have hcs : F0.card < G.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF0G, hF0neG⟩)
      have hc2 : (G \ F0).card = G.card - F0.card := Finset.card_sdiff_of_subset hF0G
      obtain ⟨ex1, hl1, hm1, hw1⟩ := ih (F0.card - 1) (by omega) F0 (by omega) (LL.filter (fun F => F ⊆ F0))
        (fun F hF => ⟨(hLL F (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩)
        (fun F hF H hH => hlam F (Finset.mem_filter.mp hF).1 H (Finset.mem_filter.mp hH).1)
        (fun i hi => hGN i (hF0G hi)) gs
      obtain ⟨ex2, hl2, hm2, hw2⟩ := ih ((G \ F0).card - 1) (by omega) (G \ F0) (by omega)
        (LL.filter (fun F => F ⊆ G \ F0))
        (fun F hF => ⟨(hLL F (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩)
        (fun F hF H hH => hlam F (Finset.mem_filter.mp hF).1 H (Finset.mem_filter.mp hH).1)
        (fun i hi => hGN i (Finset.sdiff_subset hi)) (gs ++ ex1)
      obtain ⟨wa, hwa, hva⟩ := hw1 F0 (Or.inl rfl)
      obtain ⟨wb, hwb, hvb⟩ := hw2 (G \ F0) (Or.inl rfl)
      refine ⟨ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩], by simp [hl1, hl2]; omega, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (h | h) | h
        · exact hm1 g h
        · exact hm2 g h
        · subst h; simp
      · have hstab1 : ∀ w, w < N + gs.length + ex1.length → ∀ x : List Bool, x.length = N →
            (W (gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩])) x).getD w false
              = (W (gs ++ ex1) x).getD w false := by
          intro w hw x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1) ++ (ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) := by
            simp
          rw [e]
          exact W_stable _ _ x w (by rw [hx, List.length_append]; omega)
        have hstab2 : ∀ w, w < N + (gs ++ ex1).length + ex2.length → ∀ x : List Bool, x.length = N →
            (W (gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩])) x).getD w false
              = (W (gs ++ ex1 ++ ex2) x).getD w false := by
          intro w hw x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1 ++ ex2) ++ [⟨GateOp.or, [wa, wb]⟩] := by
            simp
          rw [e]
          exact W_stable _ _ x w (by rw [hx]; simp only [List.length_append] at hw ⊢; omega)
        intro F hF
        by_cases hFG : F = G
        · refine ⟨N + gs.length + ex1.length + ex2.length, by simp; omega, ?_⟩
          intro x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1 ++ ex2) ++ [⟨GateOp.or, [wa, wb]⟩] := by
            simp
          rw [e, W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx]; simp; omega)]
          have e0 : N + gs.length + ex1.length + ex2.length - (W (gs ++ ex1 ++ ex2) x).length = 0 := by
            rw [W_length, hx]; simp; omega
          rw [e0, List.getD_cons_zero]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
          have e1 : (W (gs ++ ex1 ++ ex2) x).getD wa false = decide (∃ i ∈ F0, x.getD i false = true) := by
            rw [W_stable (gs ++ ex1) ex2 x wa (by rw [hx, List.length_append]; omega)]
            exact hva x hx
          have e2 : (W (gs ++ ex1 ++ ex2) x).getD wb false = decide (∃ i ∈ G \ F0, x.getD i false = true) :=
            hvb x hx
          rw [e1, e2, hFG]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
            · exact ⟨i, hF0G hi, h⟩
            · exact ⟨i, Finset.sdiff_subset hi, h⟩
          · rintro ⟨i, hi, h⟩
            by_cases hiF : i ∈ F0
            · exact Or.inl ⟨i, hiF, h⟩
            · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiF⟩, h⟩
        · have hFL : F ∈ LL := hF.resolve_left hFG
          rcases hstar F hFL hFG with h | h
          · obtain ⟨w, hw, hv⟩ := hw1 F (Or.inr (Finset.mem_filter.mpr ⟨hFL, h⟩))
            refine ⟨w, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
            intro x hx
            rw [hstab1 w hw x hx]
            exact hv x hx
          · obtain ⟨w, hw, hv⟩ := hw2 F (Or.inr (Finset.mem_filter.mpr
              ⟨hFL, Finset.subset_sdiff.mpr ⟨(hLL F hFL).2, h⟩⟩))
            refine ⟨w, by simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢; omega, ?_⟩
            intro x hx
            rw [hstab2 w hw x hx]
            exact hv x hx

theorem ortree (N : ℕ) (G : Finset ℕ) (hG : G.Nonempty) (hGN : ∀ i ∈ G, i < N) (gs : List Gate) :
    ∃ ex : List Gate, ex.length + 1 = G.card ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ w, w < N + gs.length + ex.length ∧ ∀ x : List Bool, x.length = N →
        (W (gs ++ ex) x).getD w false = decide (∃ i ∈ G, x.getD i false = true) := by
  have hpos := Finset.card_pos.mpr hG
  obtain ⟨ex, hl, hm, hw⟩ := LR N (G.card - 1) G (by omega) ∅ (by simp) (by simp) hGN gs
  exact ⟨ex, by omega, hm, hw G (Or.inl rfl)⟩

theorem andor (N : ℕ) (G1 G2 : Finset ℕ) (h1 : G1.Nonempty) (h2 : G2.Nonempty)
    (hN1 : ∀ i ∈ G1, i < N) (hN2 : ∀ i ∈ G2, i < N) :
    ∃ gs : List Gate, gs.length + 1 = G1.card + G2.card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ o, o < N + gs.length ∧ ∀ x : List Bool, x.length = N →
        (W gs x).getD o false =
          (decide (∃ i ∈ G1, x.getD i false = true) && decide (∃ i ∈ G2, x.getD i false = true)) := by
  obtain ⟨ex1, hl1, hm1, wa, hwa, hva⟩ := ortree N G1 h1 hN1 []
  obtain ⟨ex2, hl2, hm2, wb, hwb, hvb⟩ := ortree N G2 h2 hN2 ex1
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hwa hva
  refine ⟨ex1 ++ ex2 ++ [⟨GateOp.and, [wa, wb]⟩], by simp; omega, ?_, N + ex1.length + ex2.length, by simp; omega, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (h | h) | h
    · exact hm1 g h
    · exact hm2 g h
    · subst h; simp
  · intro x hx
    rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx]; simp; omega)]
    have e0 : N + ex1.length + ex2.length - (W (ex1 ++ ex2) x).length = 0 := by
      rw [W_length, hx]; simp; omega
    rw [e0, List.getD_cons_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
    rw [W_stable ex1 ex2 x wa (by rw [hx]; exact hwa), hva x hx, hvb x hx]

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem gate_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (vx vy : ℕ → Bool)
    (h : ∀ a ∈ g.inputs, vx a = true → vy a = true) :
    g.op.eval (g.inputs.map vx) = true → g.op.eval (g.inputs.map vy) = true := by
  rcases hop with ho | ho
  · rw [ho]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro hx b ⟨a, ha, rfl⟩
    exact h a ha (hx _ ⟨a, ha, rfl⟩)
  · rw [ho]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
    exact ⟨_, ⟨a, ha, rfl⟩, h a ha hb⟩

theorem mtrace (N : ℕ) (Z : Finset ℕ) : ∀ gs : List Gate,
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ F : Finset ℕ, (∀ f ∈ F, f < N + gs.length) →
    ∃ S : Finset ℕ, (∀ i ∈ S, i < N ∨ (i ∈ Z ∧ N ≤ i ∧ i < N + gs.length)) ∧
      S.card + (Z.filter (fun z => N ≤ z ∧ z < N + gs.length)).card ≤ F.card + gs.length ∧
      ∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ S, (W gs x).getD i false = true → (W gs y).getD i false = true) →
        ∀ f ∈ F, (W gs x).getD f false = true → (W gs y).getD f false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ F hF
    refine ⟨F, fun i hi => Or.inl (by simpa using hF i hi), ?_, ?_⟩
    · have e : (Z.filter (fun z => N ≤ z ∧ z < N + ([] : List Gate).length)) = ∅ := by
        ext z
        simp only [Finset.mem_filter, List.length_nil, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩
        omega
      rw [e]
      simp
    · intro x y _ _ h f hf
      exact h f hf
  | append_singleton gs g ih =>
    intro hm F hF
    classical
    have hm' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 :=
      fun g' h' => hm g' (by simp [h'])
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hlen1 : (gs ++ [g]).length = gs.length + 1 := by simp
    have hF1 : ∀ f ∈ F, f < N + gs.length + 1 := by
      intro f hf
      have := hF f hf
      rw [hlen1] at this
      omega
    have hz1 : (Z.filter (fun z => N ≤ z ∧ z < N + (gs.length + 1))).card ≤
        (Z.filter (fun z => N ≤ z ∧ z < N + gs.length)).card + 1 := by
      refine (Finset.card_le_card (t := insert (N + gs.length) (Z.filter (fun z => N ≤ z ∧ z < N + gs.length))) ?_).trans
        (Finset.card_insert_le _ _)
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases e : z = N + gs.length
      · exact Or.inl e
      · exact Or.inr ⟨hz.1, hz.2.1, by omega⟩
    have hz0 : N + gs.length ∉ Z → (Z.filter (fun z => N ≤ z ∧ z < N + (gs.length + 1))).card ≤
        (Z.filter (fun z => N ≤ z ∧ z < N + gs.length)).card := by
      intro hnot
      refine Finset.card_le_card ?_
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_filter]
      have e : z ≠ N + gs.length := fun e => hnot (e ▸ hz.1)
      exact ⟨hz.1, hz.2.1, by omega⟩
    have hst : ∀ x : List Bool, x.length = N → ∀ i, i < N + gs.length →
        (W (gs ++ [g]) x).getD i false = (W gs x).getD i false :=
      fun x hx i hi => W_stable gs [g] x i (by rw [hx]; exact hi)
    have htop : ∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD (N + gs.length) false =
        g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
      intro x hx
      have := top_val gs g x
      rw [hx] at this
      exact this
    have hbeyond : ∀ x : List Bool, x.length = N → ∀ a, (W gs x).getD a false = true → a < N + gs.length := by
      intro x hx a ha
      by_contra hge
      rw [List.getD_eq_default _ _ (by rw [W_length, hx]; omega)] at ha
      exact absurd ha (by simp)
    by_cases htF : N + gs.length ∈ F
    · by_cases htZ : N + gs.length ∈ Z
      · obtain ⟨S0, hS0, hc0, hp0⟩ := ih hm' (F.erase (N + gs.length)) (by
          intro f hf
          have h1 := hF1 f (Finset.mem_of_mem_erase hf)
          have h2 := Finset.ne_of_mem_erase hf
          omega)
        refine ⟨insert (N + gs.length) S0, ?_, ?_, ?_⟩
        · intro i hi
          rw [hlen1]
          rcases Finset.mem_insert.mp hi with e | h
          · exact Or.inr ⟨e ▸ htZ, by omega, by omega⟩
          · rcases hS0 i h with h | ⟨h1, h2, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2, by omega⟩
        · have h1 := Finset.card_insert_le (N + gs.length) S0
          have h2 := Finset.card_erase_of_mem htF
          have h3 := Finset.card_pos.mpr ⟨_, htF⟩
          rw [hlen1]
          omega
        · intro x y hx hy h f hf
          by_cases e : f = N + gs.length
          · rw [e]
            exact h _ (Finset.mem_insert_self _ _)
          · have hfl : f < N + gs.length := by have := hF1 f hf; omega
            rw [hst x hx f hfl, hst y hy f hfl]
            refine hp0 x y hx hy ?_ f (Finset.mem_erase.mpr ⟨e, hf⟩)
            intro i hi
            have hil : i < N + gs.length := by
              rcases hS0 i hi with h' | ⟨_, _, h'⟩ <;> omega
            have := h i (Finset.mem_insert_of_mem hi)
            rwa [hst x hx i hil, hst y hy i hil] at this
      · obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = g.inputs.toFinset.filter (fun i => i < N + gs.length) := ⟨_, rfl⟩
        have hIc : I.card ≤ 2 := by
          rw [hI]
          exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen)
        obtain ⟨S0, hS0, hc0, hp0⟩ := ih hm' (F.erase (N + gs.length) ∪ I) (by
          intro f hf
          rcases Finset.mem_union.mp hf with hf | hf
          · have h1 := hF1 f (Finset.mem_of_mem_erase hf)
            have h2 := Finset.ne_of_mem_erase hf
            omega
          · rw [hI] at hf
            exact (Finset.mem_filter.mp hf).2)
        refine ⟨S0, ?_, ?_, ?_⟩
        · intro i hi
          rw [hlen1]
          rcases hS0 i hi with h | ⟨h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2, by omega⟩
        · have h1 := Finset.card_union_le (F.erase (N + gs.length)) I
          have h2 := Finset.card_erase_of_mem htF
          have h3 := Finset.card_pos.mpr ⟨_, htF⟩
          have h4 := hz0 htZ
          rw [hlen1]
          omega
        · intro x y hx hy h f hf
          have hS' : ∀ i ∈ S0, (W gs x).getD i false = true → (W gs y).getD i false = true := by
            intro i hi
            have hil : i < N + gs.length := by
              rcases hS0 i hi with h' | ⟨_, _, h'⟩ <;> omega
            have := h i hi
            rwa [hst x hx i hil, hst y hy i hil] at this
          by_cases e : f = N + gs.length
          · rw [e, htop x hx, htop y hy]
            refine gate_mono g hop _ _ ?_
            intro a ha hva
            refine hp0 x y hx hy hS' a (Finset.mem_union_right _ ?_) hva
            rw [hI, Finset.mem_filter, List.mem_toFinset]
            exact ⟨ha, hbeyond x hx a hva⟩
          · have hfl : f < N + gs.length := by have := hF1 f hf; omega
            rw [hst x hx f hfl, hst y hy f hfl]
            exact hp0 x y hx hy hS' f (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hf⟩))
    · obtain ⟨S0, hS0, hc0, hp0⟩ := ih hm' F (by
        intro f hf
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        omega)
      refine ⟨S0, ?_, ?_, ?_⟩
      · intro i hi
        rw [hlen1]
        rcases hS0 i hi with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, by omega⟩
      · rw [hlen1]
        omega
      · intro x y hx hy h f hf
        have hfl : f < N + gs.length := by
          have h1 := hF1 f hf
          have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
          omega
        rw [hst x hx f hfl, hst y hy f hfl]
        refine hp0 x y hx hy ?_ f hf
        intro i hi
        have hil : i < N + gs.length := by
          rcases hS0 i hi with h' | ⟨_, _, h'⟩ <;> omega
        have := h i hi
        rwa [hst x hx i hil, hst y hy i hil] at this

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

theorem ofFn_getD {k : ℕ} (f : Fin k → Bool) (t : ℕ) (ht : t < k) :
    (List.ofFn f).getD t false = f ⟨t, ht⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [ht, ↓reduceDIte, Option.getD_some]

theorem rowlike {n m k : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (Wt : Fin k → Fin n → Fin m → Bool)
    (hk : ∀ h, (∃ a ∈ S, Wt h = fun i _ => decide (i = a)) ∨
      (∃ b ∈ T, Wt h = fun _ j => decide (j = b)) ∨
      (∃ a ∈ S, ∃ b ∈ T,
        Wt h = (fun i j => decide (i = a ∧ j = b)) ∨
        Wt h = (fun i j => decide (i = a ∨ j = b))))
    (h : Fin k) (i u : Fin n) (j : Fin m) (h1 : Wt h i j = true) (h2 : Wt h u j = false) :
    ∀ x y, Wt h x y = true → x = i ∨ (∃ b ∈ T, b ≠ j ∧ y = b) := by
  rcases hk h with ⟨a, _, e⟩ | ⟨b, _, e⟩ | ⟨a, _, b, hb, e | e⟩
  · have h1' : i = a := by simpa [e] using h1
    intro x y hx
    have hx' : x = a := by simpa [e] using hx
    exact Or.inl (hx'.trans h1'.symm)
  · have h1' : j = b := by simpa [e] using h1
    have h2' : ¬ j = b := by simpa [e] using h2
    exact absurd h1' h2'
  · have h1' : i = a ∧ j = b := by simpa [e] using h1
    intro x y hx
    have hx' : x = a ∧ y = b := by simpa [e] using hx
    exact Or.inl (hx'.1.trans h1'.1.symm)
  · have h1' : i = a ∨ j = b := by simpa [e] using h1
    have h2' : ¬ (u = a ∨ j = b) := by simpa [e] using h2
    have hjb : ¬ j = b := fun hh => h2' (Or.inr hh)
    have hia : i = a := by
      rcases h1' with hh | hh
      · exact hh
      · exact absurd hh hjb
    intro x y hx
    have hx' : x = a ∨ y = b := by simpa [e] using hx
    rcases hx' with hh | hh
    · exact Or.inl (hh.trans hia.symm)
    · exact Or.inr ⟨b, hb, fun hh2 => hjb hh2.symm, hh⟩

theorem collike {n m k : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (Wt : Fin k → Fin n → Fin m → Bool)
    (hk : ∀ h, (∃ a ∈ S, Wt h = fun i _ => decide (i = a)) ∨
      (∃ b ∈ T, Wt h = fun _ j => decide (j = b)) ∨
      (∃ a ∈ S, ∃ b ∈ T,
        Wt h = (fun i j => decide (i = a ∧ j = b)) ∨
        Wt h = (fun i j => decide (i = a ∨ j = b))))
    (h : Fin k) (i : Fin n) (j v : Fin m) (h1 : Wt h i j = true) (h2 : Wt h i v = false) :
    ∀ x y, Wt h x y = true → y = j ∨ (∃ a ∈ S, a ≠ i ∧ x = a) := by
  rcases hk h with ⟨a, _, e⟩ | ⟨b, _, e⟩ | ⟨a, ha, b, _, e | e⟩
  · have h1' : i = a := by simpa [e] using h1
    have h2' : ¬ i = a := by simpa [e] using h2
    exact absurd h1' h2'
  · have h1' : j = b := by simpa [e] using h1
    intro x y hx
    have hx' : y = b := by simpa [e] using hx
    exact Or.inl (hx'.trans h1'.symm)
  · have h1' : i = a ∧ j = b := by simpa [e] using h1
    intro x y hx
    have hx' : x = a ∧ y = b := by simpa [e] using hx
    exact Or.inl (hx'.2.trans h1'.2.symm)
  · have h1' : i = a ∨ j = b := by simpa [e] using h1
    have h2' : ¬ (i = a ∨ v = b) := by simpa [e] using h2
    have hia : ¬ i = a := fun hh => h2' (Or.inl hh)
    have hjb : j = b := by
      rcases h1' with hh | hh
      · exact absurd hh hia
      · exact hh
    intro x y hx
    have hx' : x = a ∨ y = b := by simpa [e] using hx
    rcases hx' with hh | hh
    · exact Or.inr ⟨a, ha, fun hh2 => hia hh2.symm, hh⟩
    · exact Or.inl (hh.trans hjb.symm)

theorem vis_of_fit {n m k : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (Wt : Fin k → Fin n → Fin m → Bool)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ho : o < k + gs.length)
    (vo : ∀ i j, (W gs (List.ofFn (fun h : Fin k => Wt h i j))).getD o false = decide (i ∈ S ∧ j ∈ T))
    (i i' : Fin n) (j j' : Fin m) (hin : i ∈ S ∧ j ∈ T) (hnot : ¬ (i' ∈ S ∧ j' ∈ T)) :
    ∃ h, Wt h i j = true ∧ Wt h i' j' = false := by
  obtain ⟨P, hP, _, hmono⟩ := mtrace k ∅ gs hm {o} (by simpa using ho)
  by_contra hcon
  have hall : ∀ h, Wt h i j = true → Wt h i' j' = true := by
    intro h h1
    by_contra h2
    exact hcon ⟨h, h1, by simpa using h2⟩
  have h1 := hmono (List.ofFn (fun h : Fin k => Wt h i j)) (List.ofFn (fun h : Fin k => Wt h i' j'))
    (List.length_ofFn) (List.length_ofFn) (by
      intro t ht hv
      have htk : t < k := by
        rcases hP t ht with h | ⟨h, _⟩
        · exact h
        · simp at h
      rw [W_input gs _ t (by rw [List.length_ofFn]; exact htk), ofFn_getD _ t htk] at hv ⊢
      exact hall _ hv) o (Finset.mem_singleton_self o) (by rw [vo]; simp [hin])
  rw [vo] at h1
  simp [hnot] at h1

theorem fit_of_pairs {n m k : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (Wt : Fin k → Fin n → Fin m → Bool)
    (hp : ∀ i ∈ S, ∀ j ∈ T, ∃ a b : Fin k, Wt a i j = true ∧ Wt b i j = true ∧
      ∀ x y, Wt a x y = true → Wt b x y = true → x ∈ S ∧ y ∈ T) :
    ∃ gs : List Gate, gs.length + 1 = 2 * S.card * T.card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ o, o < k + gs.length ∧ ∀ i j,
        (W gs (List.ofFn (fun h : Fin k => Wt h i j))).getD o false = decide (i ∈ S ∧ j ∈ T) := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  obtain ⟨j0, hj0⟩ := hT
  obtain ⟨a0, _⟩ := hp i0 hi0 j0 hj0
  have hex : ∀ q : Fin n × Fin m, ∃ ab : Fin k × Fin k, q ∈ S ×ˢ T →
      (Wt ab.1 q.1 q.2 = true ∧ Wt ab.2 q.1 q.2 = true ∧
        ∀ x y, Wt ab.1 x y = true → Wt ab.2 x y = true → x ∈ S ∧ y ∈ T) := by
    intro q
    by_cases hq : q ∈ S ×ˢ T
    · obtain ⟨a, b, h⟩ := hp q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
      exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(a0, a0), fun h => absurd h hq⟩
  choose ab hab using hex
  obtain ⟨L, hL⟩ : ∃ L : List (Fin n × Fin m), L = (S ×ˢ T).toList := ⟨_, rfl⟩
  have hLlen : L.length = S.card * T.card := by rw [hL, Finset.length_toList, Finset.card_product]
  have hLmem : ∀ q, q ∈ L ↔ q ∈ S ×ˢ T := by intro q; rw [hL, Finset.mem_toList]
  have hLpos : 0 < L.length := List.length_pos_of_mem ((hLmem (i0, j0)).mpr (Finset.mem_product.mpr ⟨hi0, hj0⟩))
  obtain ⟨pre, hpre⟩ : ∃ pre : List Gate, pre = L.map (fun q => (⟨GateOp.and, [(ab q).1.val, (ab q).2.val]⟩ : Gate)) := ⟨_, rfl⟩
  have hprelen : pre.length = L.length := by rw [hpre, List.length_map]
  have cG : ((Finset.range L.length).image (fun r => k + r)).card = L.length := by
    rw [Finset.card_image_of_injective _ (by intro a b h; have h' : k + a = k + b := h; omega), Finset.card_range]
  obtain ⟨ex, hl, hmex, w, hw, hv⟩ := ortree (k + L.length) ((Finset.range L.length).image (fun r => k + r))
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr hLpos⟩ _)
    (by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      have := Finset.mem_range.mp hr
      omega) []
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hw hv
  refine ⟨pre ++ ex, ?_, ?_, w, ?_, ?_⟩
  · rw [List.length_append, hprelen]
    have e : 2 * S.card * T.card = 2 * (S.card * T.card) := Nat.mul_assoc 2 _ _
    omega
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rw [hpre] at hg
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
      simp
    · exact hmex g hg
  · rw [List.length_append, hprelen]
    omega
  · intro i j
    obtain ⟨x, hx⟩ : ∃ x : List Bool, x = List.ofFn (fun h : Fin k => Wt h i j) := ⟨_, rfl⟩
    have hxlen : x.length = k := by rw [hx, List.length_ofFn]
    have hxv : ∀ h : Fin k, x.getD h.val false = Wt h i j := by
      intro h
      rw [hx, ofFn_getD _ h.val h.isLt]
    have hWpre : W pre x = x ++ L.map (fun q => (x.getD (ab q).1.val false && x.getD (ab q).2.val false)) := by
      rw [W_inputs_only x pre (by
        intro g hg a ha
        rw [hpre] at hg
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
        rw [hxlen]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha
        · rw [ha]; exact (ab q).1.isLt
        · rw [ha]; exact (ab q).2.isLt), hpre, List.map_map]
      congr 1
      refine List.map_congr_left ?_
      intro q _
      simp [GateOp.eval]
    rw [← hx, W_append, hv _ (by rw [W_length, hxlen, hprelen]), Bool.eq_iff_iff, decide_eq_true_iff,
      decide_eq_true_iff, hWpre]
    constructor
    · rintro ⟨t, ht, hlit⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      have hr' := Finset.mem_range.mp hr
      rw [List.getD_append_right _ _ _ _ (by rw [hxlen]; omega), hxlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr'] at hlit
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hlit
      have hq : L[r] ∈ S ×ˢ T := (hLmem _).mp (List.getElem_mem hr')
      rw [hxv, hxv] at hlit
      exact (hab L[r] hq).2.2 i j hlit.1 hlit.2
    · rintro ⟨hi, hj⟩
      have hq : (i, j) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hi, hj⟩
      obtain ⟨r, hr, hLr⟩ := List.mem_iff_getElem.mp ((hLmem _).mpr hq)
      refine ⟨k + r, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr), ?_⟩
      rw [List.getD_append_right _ _ _ _ (by rw [hxlen]; omega), hxlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true]
      rw [hLr, hxv, hxv]
      exact ⟨(hab (i, j) hq).1, (hab (i, j) hq).2.1⟩

end PEqualNP.Outside.L_meta_60935

theorem PEqualNP.Outside.L_meta_60935 :
∀ (n m k : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (u : Fin n) (v : Fin m) (W : Fin k → Fin n → Fin m → Bool),
  S.Nonempty → T.Nonempty → u ∉ S → v ∉ T →
  (∀ h, (∃ a ∈ S, W h = fun i _ => decide (i = a)) ∨
    (∃ b ∈ T, W h = fun _ j => decide (j = b)) ∨
    (∃ a ∈ S, ∃ b ∈ T,
      W h = (fun i j => decide (i = a ∧ j = b)) ∨
      W h = (fun i j => decide (i = a ∨ j = b)))) →
  let fits := fun (s : ℕ) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ C.output < k + C.size ∧
    ∀ i j, C.eval (List.ofFn (fun h => W h i j)) = decide (i ∈ S ∧ j ∈ T)
  let visible := ∀ i ∈ S, ∀ j ∈ T,
    (∃ h, W h i j = true ∧ W h u j = false) ∧
    (∃ h, W h i j = true ∧ W h i v = false)
  let pairs := ∀ i ∈ S, ∀ j ∈ T, ∃ a b : Fin k,
    W a i j = true ∧ W b i j = true ∧
    ∀ x y, W a x y = true → W b x y = true → x ∈ S ∧ y ∈ T
  ((∃ s, fits s) ↔ visible) ∧ (visible ↔ pairs) ∧
    (visible → fits (2 * S.card * T.card - 1)) := by
  intro n m k S T u v W hS hT hu hv hk
  dsimp only
  have hvp : (∀ i ∈ S, ∀ j ∈ T, (∃ h, W h i j = true ∧ W h u j = false) ∧ (∃ h, W h i j = true ∧ W h i v = false)) →
      ∀ i ∈ S, ∀ j ∈ T, ∃ a b : Fin k, W a i j = true ∧ W b i j = true ∧
        ∀ x y, W a x y = true → W b x y = true → x ∈ S ∧ y ∈ T := by
    intro hvis i hi j hj
    obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩⟩ := hvis i hi j hj
    refine ⟨a, b, a1, b1, ?_⟩
    intro x y hx hy
    rcases PEqualNP.Outside.L_meta_60935.rowlike S T W hk a i u j a1 a2 x y hx with r1 | ⟨b', hb', hne, r1⟩
    · rcases PEqualNP.Outside.L_meta_60935.collike S T W hk b i j v b1 b2 x y hy with c1 | ⟨a', ha', hne', c1⟩
      · rw [r1, c1]; exact ⟨hi, hj⟩
      · exact absurd (c1.symm.trans r1) hne'
    · rcases PEqualNP.Outside.L_meta_60935.collike S T W hk b i j v b1 b2 x y hy with c1 | ⟨a', ha', hne', c1⟩
      · exact absurd (r1.symm.trans c1) hne
      · rw [r1, c1]; exact ⟨ha', hb'⟩
  have hpf : (∀ i ∈ S, ∀ j ∈ T, ∃ a b : Fin k, W a i j = true ∧ W b i j = true ∧
        ∀ x y, W a x y = true → W b x y = true → x ∈ S ∧ y ∈ T) →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 2 * S.card * T.card - 1 ∧ C.output < k + C.size ∧
        ∀ i j, C.eval (List.ofFn (fun h => W h i j)) = decide (i ∈ S ∧ j ∈ T) := by
    intro hp
    obtain ⟨gs, hl, hmo, o, ho, hvo⟩ := PEqualNP.Outside.L_meta_60935.fit_of_pairs S T hS hT W hp
    refine ⟨⟨gs, o⟩, ?_, ?_, ho, hvo⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ 2 * S.card * T.card - 1
      omega
  have hfv : (∃ s, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ C.output < k + C.size ∧
        ∀ i j, C.eval (List.ofFn (fun h => W h i j)) = decide (i ∈ S ∧ j ∈ T)) →
      ∀ i ∈ S, ∀ j ∈ T, (∃ h, W h i j = true ∧ W h u j = false) ∧ (∃ h, W h i j = true ∧ W h i v = false) := by
    rintro ⟨s, C, hM, _, ho, hv'⟩ i hi j hj
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    exact ⟨PEqualNP.Outside.L_meta_60935.vis_of_fit S T W C.gates hmono C.output ho (fun i j => hv' i j) i u j j
        ⟨hi, hj⟩ (fun h => hu h.1),
      PEqualNP.Outside.L_meta_60935.vis_of_fit S T W C.gates hmono C.output ho (fun i j => hv' i j) i i j v
        ⟨hi, hj⟩ (fun h => hv h.2)⟩
  refine ⟨⟨hfv, fun hvis => ⟨_, hpf (hvp hvis)⟩⟩, ⟨hvp, ?_⟩, fun hvis => hpf (hvp hvis)⟩
  intro hp i hi j hj
  obtain ⟨a, b, a1, b1, hab⟩ := hp i hi j hj
  constructor
  · by_cases ha : W a u j = true
    · refine ⟨b, b1, ?_⟩
      by_contra hb
      exact hu (hab u j ha (by simpa using hb)).1
    · exact ⟨a, a1, by simpa using ha⟩
  · by_cases ha : W a i v = true
    · refine ⟨b, b1, ?_⟩
      by_contra hb
      exact hv (hab i v ha (by simpa using hb)).2
    · exact ⟨a, a1, by simpa using ha⟩
