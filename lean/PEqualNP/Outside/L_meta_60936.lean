import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60936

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

def Lit {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j : Fin m) : Prop :=
  t = i.val ∨ t = n + j.val ∨ ∃ h : Fin k, t = n + m + h.val ∧
    (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨ ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2)))

def RF {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j : Fin m) : Prop :=
  t = i.val ∨ ∃ h : Fin k, t = n + m + h.val ∧ (p h).1.1 = i ∧
    (((p h).2 = true ∧ (p h).1.2 = j) ∨ ((p h).2 = false ∧ (p h).1.2 ≠ j))

def CF {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j : Fin m) : Prop :=
  t = n + j.val ∨ ∃ h : Fin k, t = n + m + h.val ∧ (p h).1.2 = j ∧
    (((p h).2 = true ∧ (p h).1.1 = i) ∨ ((p h).2 = false ∧ (p h).1.1 ≠ i))

def RI {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) : Prop :=
  t = i.val ∨ ∃ h : Fin k, t = n + m + h.val ∧ (p h).1.1 = i

def CI {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (j : Fin m) : Prop :=
  t = n + j.val ∨ ∃ h : Fin k, t = n + m + h.val ∧ (p h).1.2 = j

theorem rf_of {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i u : Fin n) (j : Fin m)
    (h1 : Lit p t i j) (h2 : ¬ Lit p t u j) : RF p t i j := by
  rcases h1 with h | h | ⟨h, ht, hc⟩
  · exact Or.inl h
  · exact absurd (Or.inr (Or.inl h)) h2
  · right
    refine ⟨h, ht, ?_⟩
    rcases hc with ⟨hf, hi, hj⟩ | ⟨hf, hi | hj⟩
    · exact ⟨hi.symm, Or.inl ⟨hf, hj.symm⟩⟩
    · refine ⟨hi.symm, Or.inr ⟨hf, ?_⟩⟩
      intro e
      exact h2 (Or.inr (Or.inr ⟨h, ht, Or.inr ⟨hf, Or.inr e.symm⟩⟩))
    · exact absurd (Or.inr (Or.inr ⟨h, ht, Or.inr ⟨hf, Or.inr hj⟩⟩)) h2

theorem cf_of {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j v : Fin m)
    (h1 : Lit p t i j) (h2 : ¬ Lit p t i v) : CF p t i j := by
  rcases h1 with h | h | ⟨h, ht, hc⟩
  · exact absurd (Or.inl h) h2
  · exact Or.inl h
  · right
    refine ⟨h, ht, ?_⟩
    rcases hc with ⟨hf, hi, hj⟩ | ⟨hf, hi | hj⟩
    · exact ⟨hj.symm, Or.inl ⟨hf, hi.symm⟩⟩
    · exact absurd (Or.inr (Or.inr ⟨h, ht, Or.inr ⟨hf, Or.inl hi⟩⟩)) h2
    · refine ⟨hj.symm, Or.inr ⟨hf, ?_⟩⟩
      intro e
      exact h2 (Or.inr (Or.inr ⟨h, ht, Or.inr ⟨hf, Or.inl e.symm⟩⟩))

theorem ri_unique {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i i' : Fin n)
    (h : RI p t i) (h' : RI p t i') : i = i' := by
  rcases h with h | ⟨a, ha, hia⟩ <;> rcases h' with h' | ⟨b, hb, hib⟩
  · exact Fin.ext (by omega)
  · have := i.isLt; omega
  · have := i'.isLt; omega
  · have e : a = b := Fin.ext (by omega)
    rw [← hia, ← hib, e]

theorem ci_unique {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (j j' : Fin m)
    (h : CI p t j) (h' : CI p t j') : j = j' := by
  rcases h with h | ⟨a, ha, hia⟩ <;> rcases h' with h' | ⟨b, hb, hib⟩
  · exact Fin.ext (by omega)
  · have := j.isLt; omega
  · have := j'.isLt; omega
  · have e : a = b := Fin.ext (by omega)
    rw [← hia, ← hib, e]

theorem rf_ri {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j : Fin m)
    (h : RF p t i j) : RI p t i := by
  rcases h with h | ⟨a, ha, hia, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, ha, hia⟩

theorem cf_ci {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (t : ℕ) (i : Fin n) (j : Fin m)
    (h : CF p t i j) : CI p t j := by
  rcases h with h | ⟨a, ha, hia, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, ha, hia⟩

theorem sum_ge_two (P : Finset ℕ) (w : ℕ → ℕ)
    (h : (∃ t ∈ P, 2 ≤ w t) ∨ (∃ t1 ∈ P, ∃ t2 ∈ P, t1 ≠ t2 ∧ 1 ≤ w t1 ∧ 1 ≤ w t2)) :
    2 ≤ ∑ t ∈ P, w t := by
  rcases h with ⟨t, ht, h2⟩ | ⟨t1, h1, t2, h2, hne, w1, w2⟩
  · exact h2.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht)
  · have hsub : ({t1, t2} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with e | e
      · exact e ▸ h1
      · exact (Finset.mem_singleton.mp e) ▸ h2
    have := Finset.sum_le_sum_of_subset (f := w) hsub
    rw [Finset.sum_pair hne] at this
    omega

theorem row_two {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (T : Finset (Fin m)) (hT2 : 2 ≤ T.card)
    (i : Fin n) (hRF : ∀ j ∈ T, ∃ t ∈ P, RF p t i j) (w : ℕ → ℕ)
    (hw1 : ∀ t, RI p t i → 1 ≤ w t) (hw2 : ∀ t, RI p t i → (¬ ∃ j ∈ T, CI p t j) → 2 ≤ w t) :
    2 ≤ ∑ t ∈ P, w t := by
  obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp hT2
  obtain ⟨t1, ht1, hf1⟩ := hRF j1 hj1
  have key : (2 ≤ w t1) ∨ ∃ j' ∈ T, ¬ RF p t1 i j' := by
    rcases hf1 with h | ⟨a, ha, hia, hc⟩
    · left
      refine hw2 t1 (Or.inl h) ?_
      rintro ⟨j, _, hj | ⟨b, hb, _⟩⟩
      · have := i.isLt; omega
      · have := i.isLt; omega
    · rcases hc with ⟨hf, hcol⟩ | ⟨hf, hcol⟩
      · right
        refine ⟨j2, hj2, ?_⟩
        rintro (h | ⟨b, hb, _, hc'⟩)
        · have := i.isLt; omega
        · have e : b = a := Fin.ext (by omega)
          rw [e] at hc'
          rcases hc' with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact hne (hcol.symm.trans h2)
          · rw [hf] at h2; exact absurd h2 (by simp)
      · by_cases hb : (p a).1.2 ∈ T
        · right
          refine ⟨(p a).1.2, hb, ?_⟩
          rintro (h | ⟨b, hb', _, hc'⟩)
          · have := i.isLt; omega
          · have e : b = a := Fin.ext (by omega)
            rw [e] at hc'
            rcases hc' with ⟨h2, _⟩ | ⟨_, h2⟩
            · rw [hf] at h2; exact absurd h2 (by simp)
            · exact h2 rfl
        · left
          refine hw2 t1 (Or.inr ⟨a, ha, hia⟩) ?_
          rintro ⟨j, hj, hj' | ⟨b, hb', hcb⟩⟩
          · have := j.isLt; omega
          · have e : b = a := Fin.ext (by omega)
            rw [e] at hcb
            exact hb (hcb ▸ hj)
  rcases key with h | ⟨j', hj', hnot⟩
  · exact sum_ge_two P w (Or.inl ⟨t1, ht1, h⟩)
  · obtain ⟨t2, ht2, hf2⟩ := hRF j' hj'
    have hne' : t1 ≠ t2 := fun e => hnot (e ▸ hf2)
    exact sum_ge_two P w (Or.inr ⟨t1, ht1, t2, ht2, hne', hw1 t1 (rf_ri p t1 i j1 hf1), hw1 t2 (rf_ri p t2 i j' hf2)⟩)

theorem col_two {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (S : Finset (Fin n)) (hS2 : 2 ≤ S.card)
    (j : Fin m) (hCF : ∀ i ∈ S, ∃ t ∈ P, CF p t i j) (w : ℕ → ℕ)
    (hw1 : ∀ t, CI p t j → 1 ≤ w t) (hw2 : ∀ t, CI p t j → (¬ ∃ i ∈ S, RI p t i) → 2 ≤ w t) :
    2 ≤ ∑ t ∈ P, w t := by
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hS2
  obtain ⟨t1, ht1, hf1⟩ := hCF i1 hi1
  have key : (2 ≤ w t1) ∨ ∃ i' ∈ S, ¬ CF p t1 i' j := by
    rcases hf1 with h | ⟨a, ha, hia, hc⟩
    · left
      refine hw2 t1 (Or.inl h) ?_
      rintro ⟨i, _, hi | ⟨b, hb, _⟩⟩
      · have := i.isLt; omega
      · have := j.isLt; omega
    · rcases hc with ⟨hf, hrow⟩ | ⟨hf, hrow⟩
      · right
        refine ⟨i2, hi2, ?_⟩
        rintro (h | ⟨b, hb, _, hc'⟩)
        · have := j.isLt; omega
        · have e : b = a := Fin.ext (by omega)
          rw [e] at hc'
          rcases hc' with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact hne (hrow.symm.trans h2)
          · rw [hf] at h2; exact absurd h2 (by simp)
      · by_cases hb : (p a).1.1 ∈ S
        · right
          refine ⟨(p a).1.1, hb, ?_⟩
          rintro (h | ⟨b, hb', _, hc'⟩)
          · have := j.isLt; omega
          · have e : b = a := Fin.ext (by omega)
            rw [e] at hc'
            rcases hc' with ⟨h2, _⟩ | ⟨_, h2⟩
            · rw [hf] at h2; exact absurd h2 (by simp)
            · exact h2 rfl
        · left
          refine hw2 t1 (Or.inr ⟨a, ha, hia⟩) ?_
          rintro ⟨i, hi, hi' | ⟨b, hb', hcb⟩⟩
          · have := i.isLt; omega
          · have e : b = a := Fin.ext (by omega)
            rw [e] at hcb
            exact hb (hcb ▸ hi)
  rcases key with h | ⟨i', hi', hnot⟩
  · exact sum_ge_two P w (Or.inl ⟨t1, ht1, h⟩)
  · obtain ⟨t2, ht2, hf2⟩ := hCF i' hi'
    have hne' : t1 ≠ t2 := fun e => hnot (e ▸ hf2)
    exact sum_ge_two P w (Or.inr ⟨t1, ht1, t2, ht2, hne', hw1 t1 (cf_ci p t1 i1 j hf1), hw1 t2 (cf_ci p t2 i' j hf2)⟩)

theorem big {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS2 : 2 ≤ S.card) (hT2 : 2 ≤ T.card)
    (hRF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, RF p t i j) (hCF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, CF p t i j) :
    S.card + T.card ≤ P.card := by
  classical
  obtain ⟨wr, hwr⟩ : ∃ wr : Fin n → ℕ → ℕ, wr = fun i t =>
      if RI p t i then (if ∃ j ∈ T, CI p t j then 1 else 2) else 0 := ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ wc : Fin m → ℕ → ℕ, wc = fun j t =>
      if CI p t j then (if ∃ i ∈ S, RI p t i then 1 else 2) else 0 := ⟨_, rfl⟩
  have hr : ∀ i ∈ S, 2 ≤ ∑ t ∈ P, wr i t := by
    intro i hi
    refine row_two p P T hT2 i (hRF i hi) (wr i) ?_ ?_
    · intro t h
      rw [hwr]
      simp only [h, ite_true]
      split <;> omega
    · intro t h hn
      rw [hwr]
      simp only [h, ite_true, hn, ite_false]
      exact Nat.le_refl 2
  have hc : ∀ j ∈ T, 2 ≤ ∑ t ∈ P, wc j t := by
    intro j hj
    refine col_two p P S hS2 j (fun i hi => hCF i hi j hj) (wc j) ?_ ?_
    · intro t h
      rw [hwc]
      simp only [h, ite_true]
      split <;> omega
    · intro t h hn
      rw [hwc]
      simp only [h, ite_true, hn, ite_false]
      exact Nat.le_refl 2
  have hper : ∀ t, ∑ i ∈ S, wr i t + ∑ j ∈ T, wc j t ≤ 2 := by
    intro t
    have h1 : ∑ i ∈ S, wr i t ≤ if ∃ i ∈ S, RI p t i then (if ∃ j ∈ T, CI p t j then 1 else 2) else 0 := by
      by_cases hex : ∃ i ∈ S, RI p t i
      · obtain ⟨i0, hi0, hri⟩ := hex
        rw [Finset.sum_eq_single_of_mem i0 hi0 (by
          intro i' _ hne
          rw [hwr]
          have : ¬ RI p t i' := fun h => hne (ri_unique p t i' i0 h hri)
          simp [this])]
        have hex' : ∃ i ∈ S, RI p t i := ⟨i0, hi0, hri⟩
        rw [hwr]
        simp [hri, hex']
      · rw [Finset.sum_eq_zero (by
          intro i hi
          rw [hwr]
          have : ¬ RI p t i := fun h => hex ⟨i, hi, h⟩
          simp [this])]
        exact Nat.zero_le _
    have h2 : ∑ j ∈ T, wc j t ≤ if ∃ j ∈ T, CI p t j then (if ∃ i ∈ S, RI p t i then 1 else 2) else 0 := by
      by_cases hex : ∃ j ∈ T, CI p t j
      · obtain ⟨j0, hj0, hci⟩ := hex
        rw [Finset.sum_eq_single_of_mem j0 hj0 (by
          intro j' _ hne
          rw [hwc]
          have : ¬ CI p t j' := fun h => hne (ci_unique p t j' j0 h hci)
          simp [this])]
        have hex' : ∃ j ∈ T, CI p t j := ⟨j0, hj0, hci⟩
        rw [hwc]
        simp [hci, hex']
      · rw [Finset.sum_eq_zero (by
          intro j hj
          rw [hwc]
          have : ¬ CI p t j := fun h => hex ⟨j, hj, h⟩
          simp [this])]
        exact Nat.zero_le _
    by_cases ha : ∃ i ∈ S, RI p t i <;> by_cases hb : ∃ j ∈ T, CI p t j <;>
      simp only [ha, hb, ite_true, ite_false] at h1 h2 <;> omega
  have e1 : ∑ i ∈ S, ∑ t ∈ P, wr i t + ∑ j ∈ T, ∑ t ∈ P, wc j t =
      ∑ t ∈ P, (∑ i ∈ S, wr i t + ∑ j ∈ T, wc j t) := by
    rw [Finset.sum_comm (s := S) (t := P), Finset.sum_comm (s := T) (t := P), ← Finset.sum_add_distrib]
  have l1 : S.card * 2 ≤ ∑ i ∈ S, ∑ t ∈ P, wr i t := by
    have := Finset.card_nsmul_le_sum S (fun i => ∑ t ∈ P, wr i t) 2 hr
    simpa using this
  have l2 : T.card * 2 ≤ ∑ j ∈ T, ∑ t ∈ P, wc j t := by
    have := Finset.card_nsmul_le_sum T (fun j => ∑ t ∈ P, wc j t) 2 hc
    simpa using this
  have l3 : ∑ t ∈ P, (∑ i ∈ S, wr i t + ∑ j ∈ T, wc j t) ≤ P.card * 2 := by
    have := Finset.sum_le_card_nsmul P (fun t => ∑ i ∈ S, wr i t + ∑ j ∈ T, wc j t) 2 (fun t _ => hper t)
    simpa using this
  omega

theorem rowside {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (S : Finset (Fin n)) (j0 : Fin m) (hRF : ∀ i ∈ S, ∃ t ∈ P, RF p t i j0) :
    S.card ≤ P.card ∧ (∀ i t, i ∈ S → t ∈ P → CF p t i j0 → (∀ h, p h ≠ ((i, j0), true)) →
      S.card + 1 ≤ P.card) := by
  classical
  have hex : ∀ i : Fin n, ∃ t, i ∈ S → (t ∈ P ∧ RF p t i j0) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨t, ht, hf⟩ := hRF i hi
      exact ⟨t, fun _ => ⟨ht, hf⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hex
  have hinj : Set.InjOn f (S : Set (Fin n)) := by
    intro i hi i' hi' e
    have h1 := rf_ri p _ _ _ (hf i (Finset.mem_coe.mp hi)).2
    have h2 := rf_ri p _ _ _ (hf i' (Finset.mem_coe.mp hi')).2
    rw [e] at h1
    exact ri_unique p _ _ _ h1 h2
  refine ⟨Finset.card_le_card_of_injOn f (fun i hi => (hf i (by simpa using hi)).1) hinj, ?_⟩
  intro i g hi hg hcf hno
  have hgn : ∀ i' ∈ S, f i' ≠ g := by
    intro i' hi' e
    have hrf := (hf i' hi').2
    rw [e] at hrf
    rcases hcf with h | ⟨a, ha, hcol, hc⟩
    · rcases hrf with h' | ⟨b, hb, _⟩
      · have := i'.isLt; omega
      · have := j0.isLt; omega
    · rcases hrf with h' | ⟨b, hb, hrow, hc'⟩
      · have := i'.isLt; omega
      · have e2 : b = a := Fin.ext (by omega)
        rw [e2] at hc' hrow
        rcases hc with ⟨hfl, hr⟩ | ⟨hfl, hr⟩
        · exact hno a (Prod.ext (Prod.ext hr hcol) hfl)
        · rcases hc' with ⟨h2, _⟩ | ⟨_, h2⟩
          · rw [hfl] at h2; exact absurd h2 (by simp)
          · exact h2 hcol
  have hle : S.card ≤ (P.erase g).card :=
    Finset.card_le_card_of_injOn f
      (fun i' hi' => Finset.mem_erase.mpr ⟨hgn i' (by simpa using hi'), (hf i' (by simpa using hi')).1⟩) hinj
  rw [Finset.card_erase_of_mem hg] at hle
  have := Finset.card_pos.mpr ⟨g, hg⟩
  omega

theorem colside {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (T : Finset (Fin m)) (i0 : Fin n) (hCF : ∀ j ∈ T, ∃ t ∈ P, CF p t i0 j) :
    T.card ≤ P.card ∧ (∀ j t, j ∈ T → t ∈ P → RF p t i0 j → (∀ h, p h ≠ ((i0, j), true)) →
      T.card + 1 ≤ P.card) := by
  classical
  have hex : ∀ j : Fin m, ∃ t, j ∈ T → (t ∈ P ∧ CF p t i0 j) := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨t, ht, hf⟩ := hCF j hj
      exact ⟨t, fun _ => ⟨ht, hf⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using hex
  have hinj : Set.InjOn f (T : Set (Fin m)) := by
    intro j hj j' hj' e
    have h1 := cf_ci p _ _ _ (hf j (Finset.mem_coe.mp hj)).2
    have h2 := cf_ci p _ _ _ (hf j' (Finset.mem_coe.mp hj')).2
    rw [e] at h1
    exact ci_unique p _ _ _ h1 h2
  refine ⟨Finset.card_le_card_of_injOn f (fun j hj => (hf j (by simpa using hj)).1) hinj, ?_⟩
  intro j g hj hg hrf hno
  have hgn : ∀ j' ∈ T, f j' ≠ g := by
    intro j' hj' e
    have hcf := (hf j' hj').2
    rw [e] at hcf
    rcases hrf with h | ⟨a, ha, hrow, hc⟩
    · rcases hcf with h' | ⟨b, hb, _⟩
      · have := i0.isLt; omega
      · have := i0.isLt; omega
    · rcases hcf with h' | ⟨b, hb, hcol, hc'⟩
      · have := j'.isLt; omega
      · have e2 : b = a := Fin.ext (by omega)
        rw [e2] at hc' hcol
        rcases hc with ⟨hfl, hcj⟩ | ⟨hfl, _⟩
        · exact hno a (Prod.ext (Prod.ext hrow hcj) hfl)
        · rcases hc' with ⟨h2, _⟩ | ⟨_, h2⟩
          · rw [hfl] at h2; exact absurd h2 (by simp)
          · exact h2 hrow
  have hle : T.card ≤ (P.erase g).card :=
    Finset.card_le_card_of_injOn f
      (fun j' hj' => Finset.mem_erase.mpr ⟨hgn j' (by simpa using hj'), (hf j' (by simpa using hj')).1⟩) hinj
  rw [Finset.card_erase_of_mem hg] at hle
  have := Finset.card_pos.mpr ⟨g, hg⟩
  omega

theorem comb {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (P : Finset ℕ)
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hRF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, RF p t i j) (hCF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, CF p t i j) :
    S.card + T.card ≤ P.card + 1 ∧
      (¬ ((S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) →
        S.card + T.card ≤ P.card) := by
  by_cases hT1 : T.card = 1
  · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hT1
    have hj0T : j0 ∈ T := by rw [hj0]; simp
    obtain ⟨h1, h2⟩ := rowside p P S j0 (fun i hi => hRF i hi j0 hj0T)
    refine ⟨by omega, ?_⟩
    intro hnd
    have hex : ∃ i ∈ S, ∀ h, p h ≠ ((i, j0), true) := by
      by_contra hcon
      apply hnd
      refine ⟨Or.inr hT1, ?_⟩
      intro i hi j hj
      have ej : j = j0 := by rw [hj0] at hj; simpa using hj
      rw [ej]
      by_contra hne
      exact hcon ⟨i, hi, fun h e => hne ⟨h, e⟩⟩
    obtain ⟨i, hi, hno⟩ := hex
    obtain ⟨g, hg, hcf⟩ := hCF i hi j0 hj0T
    have := h2 i g hi hg hcf hno
    omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hS1
      have hi0S : i0 ∈ S := by rw [hi0]; simp
      obtain ⟨h1, h2⟩ := colside p P T i0 (fun j hj => hCF i0 hi0S j hj)
      refine ⟨by omega, ?_⟩
      intro hnd
      have hex : ∃ j ∈ T, ∀ h, p h ≠ ((i0, j), true) := by
        by_contra hcon
        apply hnd
        refine ⟨Or.inl hS1, ?_⟩
        intro i hi j hj
        have ei : i = i0 := by rw [hi0] at hi; simpa using hi
        rw [ei]
        by_contra hne
        exact hcon ⟨j, hj, fun h e => hne ⟨h, e⟩⟩
      obtain ⟨j, hj, hno⟩ := hex
      obtain ⟨g, hg, hrf⟩ := hRF i0 hi0S j hj
      have := h2 j g hj hg hrf hno
      omega
    · have c1 := Finset.card_pos.mpr hS
      have c2 := Finset.card_pos.mpr hT
      have h := big p P S T (by omega) (by omega) hRF hCF
      exact ⟨by omega, fun _ => h⟩

theorem inp_len {n m k : ℕ} (Wt : Fin k → Fin n → Fin m → Bool) (i : Fin n) (j : Fin m) :
    (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j)).length = n + m + k := by
  rw [List.length_append, oneEach_len, List.length_ofFn]

theorem inp_getD {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (i : Fin n) (j : Fin m) (t : ℕ) :
    (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j)).getD t false = true ↔
      Lit p t i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold Lit
  by_cases hk : t < n + m
  · rw [List.getD_append _ _ _ _ (by rw [oneEach_len]; exact hk), oneEach_getD]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨h, hh, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega
  · rw [List.getD_append_right _ _ _ _ (by rw [oneEach_len]; omega), oneEach_len,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases h2 : t - (n + m) < k
    · simp only [h2, ↓reduceDIte, Option.getD_some]
      rw [hW]
      constructor
      · intro hh
        exact Or.inr (Or.inr ⟨⟨t - (n + m), h2⟩, by simp; omega, hh⟩)
      · rintro (h | h | ⟨h, hh, hlit⟩)
        · omega
        · omega
        · have e : h = ⟨t - (n + m), h2⟩ := Fin.ext (by simp; omega)
          rw [← e]; exact hlit
    · simp only [h2, ↓reduceDIte]
      constructor
      · intro hh; simp at hh
      · rintro (h | h | ⟨h, hh, _⟩)
        · omega
        · omega
        · have := h.isLt; omega

theorem seedfloor {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (u : Fin n) (hu : u ∉ S) (v : Fin m) (hv : v ∉ T) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ho : o < n + m + k + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j))).getD o false
      = decide (i ∈ S ∧ j ∈ T)) :
    S.card + T.card ≤ gs.length + 2 ∧
      (¬ ((S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) →
        S.card + T.card ≤ gs.length + 1) := by
  obtain ⟨P, hP, hcard, hmono⟩ := mtrace (n + m + k) ∅ gs hm {o} (by simpa using ho)
  have hPN : ∀ t ∈ P, t < n + m + k := by
    intro t ht
    rcases hP t ht with h | ⟨h, _⟩
    · exact h
    · simp at h
  have sepr : ∀ (i i' : Fin n) (j j' : Fin m), (i ∈ S ∧ j ∈ T) → ¬ (i' ∈ S ∧ j' ∈ T) →
      ∃ t ∈ P, Lit p t i j ∧ ¬ Lit p t i' j' := by
    intro i i' j j' hin hout
    by_contra hcon0
    have hcon : ∀ t ∈ P, Lit p t i j → Lit p t i' j' := by
      intro t ht hl
      by_contra hn
      exact hcon0 ⟨t, ht, hl, hn⟩
    have h1 := hmono _ _ (inp_len Wt i j) (inp_len Wt i' j') (by
      intro t ht h
      rw [W_input gs _ t (by rw [inp_len]; exact hPN t ht)] at h ⊢
      exact (inp_getD p Wt hW i' j' t).mpr (hcon t ht ((inp_getD p Wt hW i j t).mp h))) o
      (Finset.mem_singleton_self o) (by rw [vo]; simp [hin])
    rw [vo] at h1
    simp [hout] at h1
  have hRF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, RF p t i j := by
    intro i hi j hj
    obtain ⟨t, ht, h1, h2⟩ := sepr i u j j ⟨hi, hj⟩ (fun h => hu h.1)
    exact ⟨t, ht, rf_of p t i u j h1 h2⟩
  have hCF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P, CF p t i j := by
    intro i hi j hj
    obtain ⟨t, ht, h1, h2⟩ := sepr i i j v ⟨hi, hj⟩ (fun h => hv h.2)
    exact ⟨t, ht, cf_of p t i j v h1 h2⟩
  obtain ⟨c1, c2⟩ := comb p P S T hS hT hRF hCF
  have hc : P.card ≤ 1 + gs.length := by simpa using hcard
  exact ⟨by omega, fun hd => by have := c2 hd; omega⟩

theorem not_pin {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (hrow2 : ∀ a : Fin n, ∃ a', a' ≠ a) (hcol2 : ∀ b : Fin m, ∃ b', b' ≠ b) (h : Fin k) (t : ℕ)
    (e : ∀ i j, Wt h i j = true ↔ (t = i.val ∨ t = n + j.val)) : False := by
  obtain ⟨a', ha'⟩ := hrow2 (p h).1.1
  obtain ⟨b', hb'⟩ := hcol2 (p h).1.2
  have ha := (p h).1.1.isLt
  cases hf : (p h).2
  · have e1 : Wt h (p h).1.1 b' = true := (hW h _ _).mpr (Or.inr ⟨hf, Or.inl rfl⟩)
    have e2 : Wt h a' (p h).1.2 = true := (hW h _ _).mpr (Or.inr ⟨hf, Or.inr rfl⟩)
    have e3 : ¬ Wt h a' b' = true := by
      rw [hW]
      rintro (⟨h1, _⟩ | ⟨_, h1 | h1⟩)
      · rw [hf] at h1; exact absurd h1 (by simp)
      · exact ha' h1
      · exact hb' h1
    rw [e] at e1 e2 e3
    have := a'.isLt
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact e3 (Or.inl e2)
    · omega
    · exact e3 (Or.inr e1)
    · exact e3 (Or.inr e1)
  · have e1 : Wt h (p h).1.1 (p h).1.2 = true := (hW h _ _).mpr (Or.inl ⟨hf, rfl, rfl⟩)
    have e2 : ¬ Wt h (p h).1.1 b' = true := by
      rw [hW]
      rintro (⟨_, _, h1⟩ | ⟨h1, _⟩)
      · exact hb' h1
      · rw [hf] at h1; exact absurd h1 (by simp)
    have e3 : ¬ Wt h a' (p h).1.2 = true := by
      rw [hW]
      rintro (⟨_, h1, _⟩ | ⟨h1, _⟩)
      · exact ha' h1
      · rw [hf] at h1; exact absurd h1 (by simp)
    rw [e] at e1 e2 e3
    rcases e1 with e1 | e1
    · exact e2 (Or.inl e1)
    · exact e3 (Or.inr e1)

theorem tab_inj {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (hrow2 : ∀ a : Fin n, ∃ a', a' ≠ a) (hcol2 : ∀ b : Fin m, ∃ b', b' ≠ b) (h h' : Fin k)
    (e : ∀ i j, Wt h i j = Wt h' i j) : p h = p h' := by
  have hcell : ∀ h, (p h).2 = true → ∀ i j, Wt h i j = true ↔ (i = (p h).1.1 ∧ j = (p h).1.2) := by
    intro h hf i j
    rw [hW]
    simp [hf]
  have hcross : ∀ h, (p h).2 = false → ∀ i j, Wt h i j = true ↔ (i = (p h).1.1 ∨ j = (p h).1.2) := by
    intro h hf i j
    rw [hW]
    simp [hf]
  cases hf : (p h).2 <;> cases hf' : (p h').2
  · have ea : (p h).1.1 = (p h').1.1 := by
      by_contra hne
      obtain ⟨y, hy⟩ := hcol2 (p h').1.2
      have h1 : Wt h (p h).1.1 y = true := (hcross h hf _ _).mpr (Or.inl rfl)
      rw [e, hcross h' hf'] at h1
      rcases h1 with h1 | h1
      · exact hne h1
      · exact hy h1
    have eb : (p h).1.2 = (p h').1.2 := by
      by_contra hne
      obtain ⟨x, hx⟩ := hrow2 (p h').1.1
      have h1 : Wt h x (p h).1.2 = true := (hcross h hf _ _).mpr (Or.inr rfl)
      rw [e, hcross h' hf'] at h1
      rcases h1 with h1 | h1
      · exact hx h1
      · exact hne h1
    exact Prod.ext (Prod.ext ea eb) (hf.trans hf'.symm)
  · exfalso
    obtain ⟨y, hy⟩ := hcol2 (p h').1.2
    have h1 : Wt h (p h).1.1 y = true := (hcross h hf _ _).mpr (Or.inl rfl)
    rw [e, hcell h' hf'] at h1
    exact hy h1.2
  · exfalso
    obtain ⟨y, hy⟩ := hcol2 (p h).1.2
    have h1 : Wt h' (p h').1.1 y = true := (hcross h' hf' _ _).mpr (Or.inl rfl)
    rw [← e, hcell h hf] at h1
    exact hy h1.2
  · have h1 : Wt h (p h).1.1 (p h).1.2 = true := (hcell h hf _ _).mpr ⟨rfl, rfl⟩
    rw [e, hcell h' hf'] at h1
    exact Prod.ext (Prod.ext h1.1 h1.2) (hf.trans hf'.symm)

theorem jointfloor {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (hp : Function.Injective p)
    (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (u : Fin n) (hu : u ∉ S) (v : Fin m) (hv : v ∉ T) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (o : ℕ) (ho : o < n + m + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = decide (i ∈ S ∧ j ∈ T))
    (out : Fin k → ℕ) (hout : ∀ h, out h < n + m + gs.length)
    (vout : ∀ h i j, (W gs (PEqualNP.Represents.oneEach i j)).getD (out h) false = Wt h i j) :
    k + (S.card + T.card) ≤ gs.length + 2 ∧
      (¬ ((S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) →
        k + (S.card + T.card) ≤ gs.length + 1) := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  obtain ⟨j0, hj0⟩ := hT
  have hrow2 : ∀ a : Fin n, ∃ a', a' ≠ a := by
    intro a
    by_cases h : a = u
    · exact ⟨i0, fun e => hu (by rw [← h, ← e]; exact hi0)⟩
    · exact ⟨u, fun e => h e.symm⟩
  have hcol2 : ∀ b : Fin m, ∃ b', b' ≠ b := by
    intro b
    by_cases h : b = v
    · exact ⟨j0, fun e => hv (by rw [← h, ← e]; exact hj0)⟩
    · exact ⟨v, fun e => h e.symm⟩
  have hge : ∀ h, n + m ≤ out h := by
    intro h
    by_contra hlt
    refine not_pin p Wt hW hrow2 hcol2 h (out h) ?_
    intro i j
    rw [← vout h i j, W_input gs _ _ (by rw [oneEach_len]; omega), oneEach_getD]
  have hinj : Function.Injective out := by
    intro h h' e
    refine hp (tab_inj p Wt hW hrow2 hcol2 h h' ?_)
    intro i j
    rw [← vout h i j, ← vout h' i j, e]
  obtain ⟨P0, hP0, hcard, hmono⟩ := mtrace (n + m) (Finset.univ.image out) gs hm {o} (by simpa using ho)
  have hzc : ((Finset.univ.image out).filter (fun z => n + m ≤ z ∧ z < n + m + gs.length)).card = k := by
    rw [Finset.filter_true_of_mem (by
      intro z hz
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hge h, hout h⟩), Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hzc, Finset.card_singleton] at hcard
  obtain ⟨φ, hφd⟩ : ∃ φ : ℕ → ℕ, φ = fun w => if w < n + m then w else
      if hz : ∃ h, out h = w then n + m + (Classical.choose hz).val else 0 := ⟨_, rfl⟩
  have hφ : ∀ w ∈ P0, ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD w false = true ↔
      Lit p (φ w) i j := by
    intro w hw i j
    have hi := i.isLt
    have hj := j.isLt
    rcases hP0 w hw with hlt | ⟨hz, hge', _⟩
    · have e : φ w = w := by rw [hφd]; simp [hlt]
      rw [e, W_input gs _ _ (by rw [oneEach_len]; exact hlt), oneEach_getD]
      unfold Lit
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | ⟨h, hh, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · omega
    · have hex : ∃ h, out h = w := by
        obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hz
        exact ⟨h, hh⟩
      obtain ⟨h1, hh1⟩ : ∃ h1, h1 = Classical.choose hex := ⟨_, rfl⟩
      have e : φ w = n + m + h1.val := by
        rw [hφd, hh1]
        simp only [show ¬ w < n + m from by omega, ite_false, hex, dite_true]
      have hsp : out h1 = w := by rw [hh1]; exact Classical.choose_spec hex
      have hval := vout h1 i j
      rw [hsp] at hval
      rw [e, hval, hW]
      unfold Lit
      constructor
      · intro c
        exact Or.inr (Or.inr ⟨_, rfl, c⟩)
      · rintro (h | h | ⟨h, hh, c⟩)
        · omega
        · omega
        · have e2 : h = h1 := Fin.ext (by omega)
          rw [← e2]
          exact c
  have sepr : ∀ (i i' : Fin n) (j j' : Fin m), (i ∈ S ∧ j ∈ T) → ¬ (i' ∈ S ∧ j' ∈ T) →
      ∃ t ∈ P0.image φ, Lit p t i j ∧ ¬ Lit p t i' j' := by
    intro i i' j j' hin hnot
    by_contra hcon0
    have hcon : ∀ t ∈ P0.image φ, Lit p t i j → Lit p t i' j' := by
      intro t ht hl
      by_contra hn
      exact hcon0 ⟨t, ht, hl, hn⟩
    have h1 := hmono _ _ (oneEach_len i j) (oneEach_len i' j') (by
      intro w hw h
      exact (hφ w hw i' j').mpr (hcon (φ w) (Finset.mem_image_of_mem φ hw) ((hφ w hw i j).mp h))) o
      (Finset.mem_singleton_self o) (by rw [vo]; simp [hin])
    rw [vo] at h1
    simp [hnot] at h1
  have hRF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P0.image φ, RF p t i j := by
    intro i hi j hj
    obtain ⟨t, ht, h1, h2⟩ := sepr i u j j ⟨hi, hj⟩ (fun h => hu h.1)
    exact ⟨t, ht, rf_of p t i u j h1 h2⟩
  have hCF : ∀ i ∈ S, ∀ j ∈ T, ∃ t ∈ P0.image φ, CF p t i j := by
    intro i hi j hj
    obtain ⟨t, ht, h1, h2⟩ := sepr i i j v ⟨hi, hj⟩ (fun h => hv h.2)
    exact ⟨t, ht, cf_of p t i j v h1 h2⟩
  obtain ⟨c1, c2⟩ := comb p (P0.image φ) S T ⟨i0, hi0⟩ ⟨j0, hj0⟩ hRF hCF
  have hc : (P0.image φ).card ≤ P0.card := Finset.card_image_le
  exact ⟨by omega, fun hd => by have := c2 hd; omega⟩

theorem ub_plain {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ gs : List Gate, gs.length + 1 = S.card + T.card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ o, o < n + m + k + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j))).getD o false =
          decide (i ∈ S ∧ j ∈ T) := by
  classical
  have c1 : (S.image (fun i : Fin n => i.val)).card = S.card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have c2 : (T.image (fun j : Fin m => n + j.val)).card = T.card :=
    Finset.card_image_of_injective _ (by
      intro a b h
      have h' : n + a.val = n + b.val := h
      exact Fin.ext (by omega))
  obtain ⟨gs, hl, hm, o, ho, hv⟩ := andor (n + m + k) (S.image (fun i : Fin n => i.val))
    (T.image (fun j : Fin m => n + j.val)) (hS.image _) (hT.image _)
    (by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      have := i.isLt
      omega)
    (by
      intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      have := j.isLt
      omega)
  refine ⟨gs, by omega, hm, o, ho, ?_⟩
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have e1 : (∃ t ∈ S.image (fun i : Fin n => i.val),
      (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j)).getD t false = true) ↔ i ∈ S := by
    constructor
    · rintro ⟨t, ht, hl⟩
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ht
      have := i'.isLt
      rcases (inp_getD p Wt hW i j _).mp hl with h | h | ⟨h, hh, _⟩
      · have e : i' = i := Fin.ext h
        rw [← e]; exact hi'
      · omega
      · omega
    · intro hi'
      exact ⟨i.val, Finset.mem_image_of_mem _ hi', (inp_getD p Wt hW i j _).mpr (Or.inl rfl)⟩
  have e2 : (∃ t ∈ T.image (fun j : Fin m => n + j.val),
      (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j)).getD t false = true) ↔ j ∈ T := by
    constructor
    · rintro ⟨t, ht, hl⟩
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp ht
      have := j'.isLt
      rcases (inp_getD p Wt hW i j _).mp hl with h | h | ⟨h, hh, _⟩
      · omega
      · have e : j' = j := Fin.ext (by omega)
        rw [← e]; exact hj'
      · omega
    · intro hj'
      exact ⟨n + j.val, Finset.mem_image_of_mem _ hj', (inp_getD p Wt hW i j _).mpr (Or.inr (Or.inl rfl))⟩
  rw [hv _ (inp_len Wt i j), Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, e1, e2]

theorem ub_disc {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hall : ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) :
    ∃ gs : List Gate, gs.length + 1 = S.card * T.card ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ o, o < n + m + k + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j))).getD o false =
          decide (i ∈ S ∧ j ∈ T) := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  obtain ⟨j0, hj0⟩ := hT
  obtain ⟨h0, _⟩ := hall i0 hi0 j0 hj0
  have hex : ∀ q : Fin n × Fin m, ∃ h : Fin k, q ∈ S ×ˢ T → p h = (q, true) := by
    intro q
    by_cases hq : q ∈ S ×ˢ T
    · obtain ⟨h, hh⟩ := hall q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
      exact ⟨h, fun _ => hh⟩
    · exact ⟨h0, fun h => absurd h hq⟩
  choose hh hhs using hex
  have hinj : Set.InjOn (fun q : Fin n × Fin m => n + m + (hh q).val) ((S ×ˢ T : Finset (Fin n × Fin m)) : Set (Fin n × Fin m)) := by
    intro q hq q' hq' e
    have e' : n + m + (hh q).val = n + m + (hh q').val := e
    have e2 : hh q = hh q' := Fin.ext (by omega)
    have h1 := hhs q (Finset.mem_coe.mp hq)
    have h2 := hhs q' (Finset.mem_coe.mp hq')
    rw [e2, h2] at h1
    exact (Prod.mk.inj h1).1.symm
  have cG : ((S ×ˢ T).image (fun q : Fin n × Fin m => n + m + (hh q).val)).card = S.card * T.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  obtain ⟨ex, hl, hm, w, hw, hv⟩ := ortree (n + m + k) ((S ×ˢ T).image (fun q : Fin n × Fin m => n + m + (hh q).val))
    (Finset.Nonempty.image ⟨(i0, j0), Finset.mem_product.mpr ⟨hi0, hj0⟩⟩ _)
    (by
      intro t ht
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
      have := (hh q).isLt
      omega) []
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hw hv
  refine ⟨ex, by omega, hm, w, hw, ?_⟩
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  rw [hv _ (inp_len Wt i j), Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hlit⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rcases (inp_getD p Wt hW i j _).mp hlit with h | h | ⟨h, hh', c⟩
    · omega
    · omega
    · have e : h = hh q := Fin.ext (by omega)
      rw [e, hhs q hq] at c
      rcases c with ⟨_, c1, c2⟩ | ⟨c1, _⟩
      · have hq' := Finset.mem_product.mp hq
        exact ⟨c1 ▸ hq'.1, c2 ▸ hq'.2⟩
      · exact absurd c1 (by simp)
  · rintro ⟨hi', hj'⟩
    have hq : (i, j) ∈ S ×ˢ T := Finset.mem_product.mpr ⟨hi', hj'⟩
    refine ⟨n + m + (hh (i, j)).val, Finset.mem_image_of_mem _ hq, (inp_getD p Wt hW i j _).mpr ?_⟩
    refine Or.inr (Or.inr ⟨hh (i, j), rfl, Or.inl ?_⟩)
    rw [hhs (i, j) hq]
    exact ⟨rfl, rfl, rfl⟩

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

theorem joint_of_seeded {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (A : Fin n → Fin m → Bool) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (o : ℕ)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j))).getD o false = A i j) :
    ∃ gs2 : List Gate, gs2.length = k + gs.length ∧
      (∀ g ∈ gs2, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ i j, (W gs2 (PEqualNP.Represents.oneEach i j)).getD o false = A i j) ∧
      ∀ (h : Fin k) i j, (W gs2 (PEqualNP.Represents.oneEach i j)).getD (n + m + h.val) false = Wt h i j := by
  obtain ⟨G, hG⟩ : ∃ G : Fin k → Gate, G = fun h =>
      ⟨if (p h).2 then GateOp.and else GateOp.or, [(p h).1.1.val, n + (p h).1.2.val]⟩ := ⟨_, rfl⟩
  have hpre : ∀ i j, W (List.ofFn G) (PEqualNP.Represents.oneEach i j) =
      PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [W_inputs_only _ _ (by
      intro g hg a ha
      obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hg
      rw [hG] at ha
      have h1 := (p h).1.1.isLt
      have h2 := (p h).1.2.isLt
      rw [oneEach_len]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha <;> omega), List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun h => ?_)
    have ha : ((PEqualNP.Represents.oneEach i j).getD (p h).1.1.val false = true) ↔ i = (p h).1.1 := by
      have h1 := (p h).1.1.isLt
      rw [oneEach_getD]
      constructor
      · rintro (e | e)
        · exact (Fin.ext e).symm
        · omega
      · intro e
        exact Or.inl (by rw [e])
    have hb : ((PEqualNP.Represents.oneEach i j).getD (n + (p h).1.2.val) false = true) ↔ j = (p h).1.2 := by
      rw [oneEach_getD]
      constructor
      · rintro (e | e)
        · omega
        · exact (Fin.ext (by omega)).symm
      · intro e
        exact Or.inr (by rw [e])
    rw [Bool.eq_iff_iff, hW, hG]
    cases hf : (p h).2
    · simp only [hf, Function.comp, Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id, Bool.or_false, Bool.or_eq_true, ha, hb, false_and, false_or, true_and]
    · simp only [hf, Function.comp, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, id, Bool.and_true, Bool.and_eq_true, ha, hb, true_and, Bool.true_eq_false, false_and, or_false]
  refine ⟨List.ofFn G ++ gs, by simp, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hg
      rw [hG]
      cases (p h).2 <;> simp
    · exact hm g hg
  · intro i j
    rw [W_append, hpre, vo]
  · intro h i j
    have hi := i.isLt
    have hj := j.isLt
    rw [W_append, hpre, W_input gs _ _ (by rw [inp_len]; have := h.isLt; omega), Bool.eq_iff_iff,
      inp_getD p Wt hW, hW]
    unfold Lit
    constructor
    · rintro (h1 | h1 | ⟨h', e, c⟩)
      · omega
      · omega
      · have e2 : h' = h := Fin.ext (by omega)
        rw [← e2]
        exact c
    · intro c
      exact Or.inr (Or.inr ⟨h, rfl, c⟩)

theorem seeded_ub {n m k : ℕ} (p : Fin k → (Fin n × Fin m) × Bool) (Wt : Fin k → Fin n → Fin m → Bool)
    (hW : ∀ h i j, Wt h i j = true ↔ (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨
      ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))))
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ gs : List Gate,
      (((S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) → gs.length + 2 = S.card + T.card) ∧
      (¬ ((S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)) → gs.length + 1 = S.card + T.card) ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∃ o, o < n + m + k + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin k => Wt h i j))).getD o false =
          decide (i ∈ S ∧ j ∈ T) := by
  by_cases hd : (S.card = 1 ∨ T.card = 1) ∧ ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i, j), true)
  · obtain ⟨gs, hl, hmo, o, ho, hvo⟩ := ub_disc p Wt hW S T hS hT hd.2
    refine ⟨gs, fun _ => ?_, fun h => absurd hd h, hmo, o, ho, hvo⟩
    rcases hd.1 with h1 | h1
    · rw [h1, Nat.one_mul] at hl
      omega
    · rw [h1, Nat.mul_one] at hl
      omega
  · obtain ⟨gs, hl, hmo, o, ho, hvo⟩ := ub_plain p Wt hW S T hS hT
    exact ⟨gs, fun h => absurd h hd, fun _ => hl, hmo, o, ho, hvo⟩

end PEqualNP.Outside.L_meta_60936

theorem PEqualNP.Outside.L_meta_60936 :
∀ (n m k s : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (p : Fin k → (Fin n × Fin m) × Bool),
  S.Nonempty → Sᶜ.Nonempty → T.Nonempty → Tᶜ.Nonempty → Function.Injective p →
  let W := fun (h : Fin k) (i : Fin n) (j : Fin m) =>
    if (p h).2 then decide (i = (p h).1.1 ∧ j = (p h).1.2)
    else decide (i = (p h).1.1 ∨ j = (p h).1.2)
  let A := fun (i : Fin n) (j : Fin m) => decide (i ∈ S ∧ j ∈ T)
  let discount := (S.card = 1 ∨ T.card = 1) ∧
    ∀ i ∈ S, ∀ j ∈ T, ∃ h, p h = ((i,j),true)
  let price := S.card + T.card - 1 - (if discount then 1 else 0)
  let seeded := ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ C.output < n + m + k + C.size ∧
    ∀ i j, C.eval (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h => W h i j)) = A i j
  let joint := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin k → ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ C.output < n + m + C.size ∧
    PEqualNP.Represents.Represents A C ∧ ∀ h, out h < n + m + C.size ∧
      PEqualNP.Represents.Represents (W h) ⟨C.gates, out h⟩
  (seeded ↔ price ≤ s) ∧ (joint ↔ k + price ≤ s) := by
  intro n m k s S T p hS hSc hT hTc hp
  dsimp only
  obtain ⟨u, hu0⟩ := hSc
  obtain ⟨v, hv0⟩ := hTc
  have hu : u ∉ S := Finset.mem_compl.mp hu0
  have hv : v ∉ T := Finset.mem_compl.mp hv0
  have hW : ∀ (h : Fin k) (i : Fin n) (j : Fin m),
      (if (p h).2 then decide (i = (p h).1.1 ∧ j = (p h).1.2) else decide (i = (p h).1.1 ∨ j = (p h).1.2)) = true ↔
        (((p h).2 = true ∧ i = (p h).1.1 ∧ j = (p h).1.2) ∨ ((p h).2 = false ∧ (i = (p h).1.1 ∨ j = (p h).1.2))) := by
    intro h i j
    cases hf : (p h).2 <;> simp
  have c1 := Finset.card_pos.mpr hS
  have c2 := Finset.card_pos.mpr hT
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hM, hsz, ho, hv'⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have hfl := PEqualNP.Outside.L_meta_60936.seedfloor p _ hW S T hS hT u hu v hv C.gates hmono C.output ho
      (fun i j => hv' i j)
    have hsz' : C.gates.length ≤ s := hsz
    split_ifs with hd
    · have := hfl.1
      omega
    · have := hfl.2 hd
      omega
  · intro hs
    obtain ⟨gs, hl1, hl2, hmo, o, ho, hvo⟩ := PEqualNP.Outside.L_meta_60936.seeded_ub p _ hW S T hS hT
    refine ⟨⟨gs, o⟩, ?_, ?_, ho, hvo⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      split_ifs at hs with hd
      · have := hl1 hd
        omega
      · have := hl2 hd
        omega
  · rintro ⟨C, out, hM, hsz, ho, hA, hout⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have hfl := PEqualNP.Outside.L_meta_60936.jointfloor p hp _ hW S T hS hT u hu v hv C.gates hmono C.output ho
      (fun i j => hA i j) out (fun h => (hout h).1) (fun h i j => (hout h).2 i j)
    have hsz' : C.gates.length ≤ s := hsz
    split_ifs with hd
    · have := hfl.1
      omega
    · have := hfl.2 hd
      omega
  · intro hs
    obtain ⟨gs, hl1, hl2, hmo, o, ho, hvo⟩ := PEqualNP.Outside.L_meta_60936.seeded_ub p _ hW S T hS hT
    obtain ⟨gs2, hlen2, hm2, hA2, hout2⟩ := PEqualNP.Outside.L_meta_60936.joint_of_seeded p _ hW
      (fun i j => decide (i ∈ S ∧ j ∈ T)) gs hmo o hvo
    refine ⟨⟨gs2, o⟩, fun h => n + m + h.val, ?_, ?_, ?_, fun i j => hA2 i j, fun h => ⟨?_, fun i j => hout2 h i j⟩⟩
    · intro g hg
      have := hm2 g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs2.length ≤ s
      split_ifs at hs with hd
      · have := hl1 hd
        omega
      · have := hl2 hd
        omega
    · show o < n + m + gs2.length
      omega
    · show n + m + h.val < n + m + gs2.length
      have := h.isLt
      omega
