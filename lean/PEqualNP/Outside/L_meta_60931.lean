import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60931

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

theorem mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (x y : List Bool)
    (hl : x.length = y.length) (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ j, (W gs x).getD j false = true → (W gs y).getD j false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro j; simpa [W_nil] using h j
  | append_singleton gs g ih =>
    have ih' := ih (fun g' h' => hm g' (by simp [h']))
    have hlx : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hl]
    intro j
    rw [W_snoc, W_snoc]
    rcases Nat.lt_trichotomy j (W gs x).length with hlt | heq | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact ih' j
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have e1 : j - (W gs x).length = 0 := by omega
      have e2 : j - (W gs y).length = 0 := by omega
      rw [e1, e2]
      simp only [List.getD_cons_zero]
      rcases hm g (by simp) with ho | ho
      · rw [ho]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
        rintro hx b ⟨a, ha, rfl⟩
        exact ih' a (hx _ ⟨a, ha, rfl⟩)
      · rw [ho]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
        rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
        exact ⟨_, ⟨a, ha, rfl⟩, ih' a hb⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      intro hf; exact absurd hf (by simp)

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

def stripeT {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) : Fin n → Fin m → Bool :=
  fun i j => decide (Sum.inl i ∈ F ∨ Sum.inr j ∈ F)

def rectT {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) : Fin n → Fin m → Bool :=
  fun i j => decide (i ∈ S ∧ j ∈ T)

def pinIdx {n m : ℕ} (z : Fin n ⊕ Fin m) : ℕ :=
  match z with
  | Sum.inl i => i.val
  | Sum.inr j => n + j.val

theorem pinIdx_inj {n m : ℕ} (z z' : Fin n ⊕ Fin m) (h : pinIdx z = pinIdx z') : z = z' := by
  cases z with
  | inl i =>
    cases z' with
    | inl i' => exact congrArg Sum.inl (Fin.ext h)
    | inr j' => simp only [pinIdx] at h; have := i.isLt; omega
  | inr j =>
    cases z' with
    | inl i' => simp only [pinIdx] at h; have := i'.isLt; omega
    | inr j' => exact congrArg Sum.inr (Fin.ext (by simp only [pinIdx] at h; omega))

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

theorem pinIdx_lt {n m : ℕ} (z : Fin n ⊕ Fin m) : pinIdx z < n + m := by
  cases z with
  | inl i => simp only [pinIdx]; have := i.isLt; omega
  | inr j => simp only [pinIdx]; have := j.isLt; omega

theorem stripe_val {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) (u : Fin n) (v : Fin m) :
    decide (∃ i ∈ F.image pinIdx, (PEqualNP.Represents.oneEach u v).getD i false = true) = stripeT F u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [stripeT, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hlit⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    rcases (oneEach_getD u v _).mp hlit with h | h
    · left
      have : z = Sum.inl u := pinIdx_inj z (Sum.inl u) h
      rw [← this]; exact hz
    · right
      have : z = Sum.inr v := pinIdx_inj z (Sum.inr v) h
      rw [← this]; exact hz
  · rintro (h | h)
    · exact ⟨_, Finset.mem_image_of_mem _ h, (oneEach_getD u v _).mpr (Or.inl rfl)⟩
    · exact ⟨_, Finset.mem_image_of_mem _ h, (oneEach_getD u v _).mpr (Or.inr rfl)⟩

def Has (N : ℕ) (gs : List Gate) (F : Finset ℕ) : Prop :=
  ∃ w, w < N + gs.length ∧ ∀ x : List Bool, x.length = N →
    (W gs x).getD w false = decide (∃ i ∈ F, x.getD i false = true)

theorem Has_ext (N : ℕ) (gs ex : List Gate) (F : Finset ℕ) : Has N gs F → Has N (gs ++ ex) F := by
  rintro ⟨w, hw, hv⟩
  refine ⟨w, by rw [List.length_append]; omega, ?_⟩
  intro x hx
  rw [W_stable gs ex x w (by rw [hx]; exact hw)]
  exact hv x hx

theorem region_tree {n m : ℕ} (Q : Finset (Fin n ⊕ Fin m)) (hQ : Q.Nonempty)
    (L' : Finset (Finset (Fin n ⊕ Fin m))) (hne : ∀ F ∈ L', F.Nonempty)
    (hlam : ∀ F ∈ L', ∀ G ∈ L', Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) (gs : List Gate) :
    ∃ ex : List Gate, ex.length + 1 = Q.card ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      Has (n + m) (gs ++ ex) (Q.image pinIdx) ∧
      ∀ F ∈ L', F ⊆ Q → Has (n + m) (gs ++ ex) (F.image pinIdx) := by
  classical
  have hinj : Function.Injective (pinIdx : Fin n ⊕ Fin m → ℕ) := fun a b h => pinIdx_inj a b h
  have hcard : (Q.image pinIdx).card = (Q.card - 1) + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    have := Finset.card_pos.mpr hQ
    omega
  obtain ⟨ex, hl, hm, hw⟩ := LR (n + m) (Q.card - 1) (Q.image pinIdx) hcard
    ((L'.filter (fun F => F ⊆ Q)).image (fun F => F.image pinIdx))
    (by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      obtain ⟨hFL, hFQ⟩ := Finset.mem_filter.mp hF
      exact ⟨(hne F hFL).image _, Finset.image_subset_image hFQ⟩)
    (by
      intro F' hF' G' hG'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
      rcases hlam F (Finset.mem_filter.mp hF).1 G (Finset.mem_filter.mp hG).1 with h | h | h
      · exact Or.inl ((Finset.disjoint_image hinj).mpr h)
      · exact Or.inr (Or.inl (Finset.image_subset_image h))
      · exact Or.inr (Or.inr (Finset.image_subset_image h)))
    (by
      intro i hi
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
      exact pinIdx_lt z)
    gs
  have hpos := Finset.card_pos.mpr hQ
  refine ⟨ex, by omega, hm, ?_, ?_⟩
  · obtain ⟨w, hw', hv⟩ := hw _ (Or.inl rfl)
    exact ⟨w, by rw [List.length_append]; omega, hv⟩
  · intro F hF hFQ
    obtain ⟨w, hw', hv⟩ := hw (F.image pinIdx)
      (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, hFQ⟩)))
    exact ⟨w, by rw [List.length_append]; omega, hv⟩

theorem two_of (top : ℕ) (l : List ℕ) (hl : l.length ≤ 2)
    (hc : 2 ≤ (l.toFinset.filter (fun i => i < top)).card) :
    ∃ p q, l = [p, q] ∧ p < top ∧ q < top ∧ p ≠ q := by
  match l, hl, hc with
  | [], _, hc => simp at hc
  | [p], _, hc =>
    have h1 : (([p] : List ℕ).toFinset.filter (fun i => i < top)).card ≤ 1 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    omega
  | [p, q], _, hc =>
    refine ⟨p, q, rfl, ?_, ?_, ?_⟩
    · by_contra hp
      have hsub : (([p, q] : List ℕ).toFinset.filter (fun i => i < top)) ⊆ {q} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h2 : i = p ∨ i = q := by simpa using hi.1
        rcases h2 with h2 | h2
        · exact absurd (h2 ▸ hi.2) hp
        · simp [h2]
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h3
      omega
    · by_contra hq
      have hsub : (([p, q] : List ℕ).toFinset.filter (fun i => i < top)) ⊆ {p} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h2 : i = p ∨ i = q := by simpa using hi.1
        rcases h2 with h2 | h2
        · simp [h2]
        · exact absurd (h2 ▸ hi.2) hq
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h3
      omega
    · intro e
      have hsub : (([p, q] : List ℕ).toFinset.filter (fun i => i < top)) ⊆ {p} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h2 : i = p ∨ i = q := by simpa using hi.1
        rcases h2 with h2 | h2
        · simp [h2]
        · simp [h2, e]
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_singleton] at h3
      omega
  | _ :: _ :: _ :: _, hl, _ => simp at hl

def Str (N : ℕ) (gs : List Gate) (F S : Finset ℕ) (D : ℕ → Finset ℕ) : Prop :=
  (∀ i, i < N → D i = {i}) ∧
  (∀ w, w < N + gs.length → (D w).Nonempty) ∧
  (∀ f ∈ F, D f ⊆ S) ∧
  (∀ w, w < N + gs.length → ∃ f ∈ F, D w ⊆ D f) ∧
  (∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → Disjoint (D f) (D f')) ∧
  (∀ w w', w < N + gs.length → w' < N + gs.length →
    Disjoint (D w) (D w') ∨ D w ⊆ D w' ∨ D w' ⊆ D w) ∧
  (∀ w, w < N + gs.length → ∀ x y : List Bool, x.length = N → y.length = N →
    (∀ i ∈ D w, x.getD i false = y.getD i false) →
    (W gs x).getD w false = (W gs y).getD w false) ∧
  (∀ w, w < N + gs.length → ∀ x : List Bool, x.length = N →
    (∀ i ∈ D w, x.getD i false = false) → (W gs x).getD w false = false) ∧
  (∀ Pr : ℕ → Prop,
    (∀ w a b, w < N + gs.length → a < w → b < w → Disjoint (D a) (D b) → D w = D a ∪ D b →
      ((∀ x : List Bool, x.length = N →
          (W gs x).getD w false = ((W gs x).getD a false && (W gs x).getD b false)) ∨
        (∀ x : List Bool, x.length = N →
          (W gs x).getD w false = ((W gs x).getD a false || (W gs x).getD b false))) →
      Pr w → Pr a ∧ Pr b) →
    (∀ f ∈ F, Pr f) → ∀ w, w < N + gs.length → Pr w)

theorem trace (N : ℕ) : ∀ gs : List Gate,
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ F : Finset ℕ, (∀ f ∈ F, f < N + gs.length) →
    ∃ S : Finset ℕ, (∀ i ∈ S, i < N) ∧ S.card ≤ F.card + gs.length ∧
      (∀ f ∈ F, ∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        (W gs x).getD f false = (W gs y).getD f false) ∧
      (S.card = F.card + gs.length → (∀ i, i < N → i ∈ S) → ∃ D, Str N gs F S D) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ F hF
    refine ⟨F, fun i hi => by simpa using hF i hi, by simp, ?_, ?_⟩
    · intro f hf x y hx hy h
      simpa [W_nil] using h f hf
    · intro _ hall
      refine ⟨fun i => {i}, fun i _ => rfl, fun w _ => Finset.singleton_nonempty w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f hf
        simpa using hf
      · intro w hw
        exact ⟨w, hall w (by simpa using hw), subset_rfl⟩
      · intro f _ f' _ hne
        simpa using hne
      · intro w w' _ _
        by_cases h : w = w'
        · subst h; exact Or.inr (Or.inl subset_rfl)
        · exact Or.inl (by simpa using h)
      · intro w hw x y _ _ h
        simpa [W_nil] using h w (by simp)
      · intro w hw x _ h
        simpa [W_nil] using h w (by simp)
      · intro Pr _ hF' w hw
        exact hF' w (hall w (by simpa using hw))
  | append_singleton gs g ih =>
    intro hm F hF
    classical
    have hm' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 :=
      fun g' h' => hm g' (by simp [h'])
    obtain ⟨hop, hlen⟩ := hm g (by simp)
    have hF1 : ∀ f ∈ F, f < N + gs.length + 1 := by
      intro f hf
      have := hF f hf
      simp only [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = g.inputs.toFinset.filter (fun i => i < N + gs.length) := ⟨_, rfl⟩
    have hIc : I.card ≤ 2 := by
      rw [hI]
      exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans hlen)
    have hval : ∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD (N + gs.length) false
        = g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
      intro x hx
      rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx])]
      have e0 : N + gs.length - (W gs x).length = 0 := by rw [W_length, hx]; omega
      rw [e0, List.getD_cons_zero]
    have hst : ∀ x : List Bool, x.length = N → ∀ j, j < N + gs.length →
        (W (gs ++ [g]) x).getD j false = (W gs x).getD j false :=
      fun x hx j hj => W_stable gs [g] x j (by rw [hx]; exact hj)
    by_cases htF : N + gs.length ∈ F
    · have hF' : ∀ f ∈ F.erase (N + gs.length) ∪ I, f < N + gs.length := by
        intro f hf
        rcases Finset.mem_union.mp hf with h | h
        · have h1 := hF1 f (Finset.mem_of_mem_erase h)
          have h2 := Finset.ne_of_mem_erase h
          omega
        · rw [hI] at h
          exact (Finset.mem_filter.mp h).2
      obtain ⟨S, hSN, hSc, hdep, hstr⟩ := ih hm' (F.erase (N + gs.length) ∪ I) hF'
      have hce : (F.erase (N + gs.length)).card + 1 = F.card := Finset.card_erase_add_one htF
      have hcu : (F.erase (N + gs.length) ∪ I).card ≤ (F.erase (N + gs.length)).card + I.card :=
        Finset.card_union_le _ _
      refine ⟨S, hSN, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · intro f hf x y hx hy h
        by_cases hft : f = N + gs.length
        · rw [hft, hval x hx, hval y hy]
          congr 1
          apply List.map_congr_left
          intro i hi
          by_cases hit : i < N + gs.length
          · exact hdep i (Finset.mem_union_right _ (by rw [hI]; exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hit⟩)) x y hx hy h
          · rw [List.getD_eq_default _ _ (by rw [W_length, hx]; omega),
              List.getD_eq_default _ _ (by rw [W_length, hy]; omega)]
        · have hlt : f < N + gs.length := by have := hF1 f hf; omega
          rw [hst x hx f hlt, hst y hy f hlt]
          exact hdep f (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hft, hf⟩)) x y hx hy h
      · intro htight hall
        simp only [List.length_append, List.length_singleton] at htight
        have hI2 : 2 ≤ I.card := by omega
        have hdisj : Disjoint (F.erase (N + gs.length)) I := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
          have := Finset.card_union_add_card_inter (F.erase (N + gs.length)) I
          omega
        obtain ⟨p, q, hpq, hp, hq, hne⟩ := two_of (N + gs.length) g.inputs hlen (by rw [← hI]; exact hI2)
        have hpI : p ∈ I := by rw [hI, hpq]; simp [hp]
        have hqI : q ∈ I := by rw [hI, hpq]; simp [hq]
        have hIeq : ∀ i ∈ I, i = p ∨ i = q := by
          intro i hi
          rw [hI, hpq] at hi
          simpa using (Finset.mem_filter.mp hi).1
        have hpF : p ∉ F.erase (N + gs.length) := Finset.disjoint_right.mp hdisj hpI
        have hqF : q ∉ F.erase (N + gs.length) := Finset.disjoint_right.mp hdisj hqI
        have hpF' : p ∈ F.erase (N + gs.length) ∪ I := Finset.mem_union_right _ hpI
        have hqF' : q ∈ F.erase (N + gs.length) ∪ I := Finset.mem_union_right _ hqI
        obtain ⟨D', d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hstr (by omega) hall
        have hdpq : Disjoint (D' p) (D' q) := d5 p hpF' q hqF' hne
        have hvt : ∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD (N + gs.length) false
            = g.op.eval [(W gs x).getD p false, (W gs x).getD q false] := by
          intro x hx
          rw [hval x hx, hpq]
          rfl
        have hroot : ∀ f ∈ F.erase (N + gs.length), Disjoint (D' f) (D' p ∪ D' q) := by
          intro f h
          have hfp : f ≠ p := fun e => hpF (e ▸ h)
          have hfq : f ≠ q := fun e => hqF (e ▸ h)
          exact Finset.disjoint_union_right.mpr
            ⟨d5 f (Finset.mem_union_left _ h) p hpF' hfp, d5 f (Finset.mem_union_left _ h) q hqF' hfq⟩
        have key : ∀ w, w < N + gs.length →
            Disjoint (D' w) (D' p ∪ D' q) ∨ D' w ⊆ D' p ∪ D' q := by
          intro w hw
          obtain ⟨f, hf, hsub⟩ := d4 w hw
          rcases Finset.mem_union.mp hf with h | h
          · exact Or.inl (Finset.disjoint_of_subset_left hsub (hroot f h))
          · right
            rcases hIeq f h with e | e
            · rw [e] at hsub; exact hsub.trans Finset.subset_union_left
            · rw [e] at hsub; exact hsub.trans Finset.subset_union_right
        obtain ⟨D, hD⟩ : ∃ D : ℕ → Finset ℕ,
            D = fun w => if w = N + gs.length then D' p ∪ D' q else D' w := ⟨_, rfl⟩
        have hDt : D (N + gs.length) = D' p ∪ D' q := by rw [hD]; simp
        have hDlt : ∀ w, w < N + gs.length → D w = D' w := by
          intro w hw
          have hne' : w ≠ N + gs.length := by omega
          rw [hD]
          simp [hne']
        have hcase : ∀ w, w < N + (gs ++ [g]).length → w < N + gs.length ∨ w = N + gs.length := by
          intro w hw
          simp only [List.length_append, List.length_singleton] at hw
          omega
        refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [hDlt i (by omega), d1 i hi]
        · intro w hw
          rcases hcase w hw with h | h
          · rw [hDlt w h]; exact d2 w h
          · rw [h, hDt]; exact (d2 p hp).mono Finset.subset_union_left
        · intro f hf
          by_cases hft : f = N + gs.length
          · rw [hft, hDt]
            exact Finset.union_subset (d3 p hpF') (d3 q hqF')
          · have hlt : f < N + gs.length := by have := hF1 f hf; omega
            rw [hDlt f hlt]
            exact d3 f (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hft, hf⟩))
        · intro w hw
          rcases hcase w hw with h | h
          · obtain ⟨f, hf, hsub⟩ := d4 w h
            rcases Finset.mem_union.mp hf with h2 | h2
            · have hlt : f < N + gs.length := hF' f hf
              exact ⟨f, Finset.mem_of_mem_erase h2, by rw [hDlt w h, hDlt f hlt]; exact hsub⟩
            · refine ⟨N + gs.length, htF, ?_⟩
              rw [hDlt w h, hDt]
              rcases hIeq f h2 with e | e
              · rw [e] at hsub; exact hsub.trans Finset.subset_union_left
              · rw [e] at hsub; exact hsub.trans Finset.subset_union_right
          · exact ⟨N + gs.length, htF, by rw [h]⟩
        · intro f hf f' hf' hff
          by_cases hft : f = N + gs.length
          · have hf't : f' ≠ N + gs.length := fun e => hff (hft.trans e.symm)
            have hlt : f' < N + gs.length := by have := hF1 f' hf'; omega
            rw [hft, hDt, hDlt f' hlt]
            exact (hroot f' (Finset.mem_erase.mpr ⟨hf't, hf'⟩)).symm
          · have hlt : f < N + gs.length := by have := hF1 f hf; omega
            by_cases hf't : f' = N + gs.length
            · rw [hf't, hDt, hDlt f hlt]
              exact hroot f (Finset.mem_erase.mpr ⟨hft, hf⟩)
            · have hlt' : f' < N + gs.length := by have := hF1 f' hf'; omega
              rw [hDlt f hlt, hDlt f' hlt']
              exact d5 f (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hft, hf⟩)) f'
                (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hf't, hf'⟩)) hff
        · intro w w' hw hw'
          rcases hcase w hw with h | h
          · rcases hcase w' hw' with h' | h'
            · rw [hDlt w h, hDlt w' h']; exact d6 w w' h h'
            · rw [hDlt w h, h', hDt]
              rcases key w h with k | k
              · exact Or.inl k
              · exact Or.inr (Or.inl k)
          · rcases hcase w' hw' with h' | h'
            · rw [hDlt w' h', h, hDt]
              rcases key w' h' with k | k
              · exact Or.inl k.symm
              · exact Or.inr (Or.inr k)
            · rw [h, h']; exact Or.inr (Or.inl subset_rfl)
        · intro w hw x y hx hy h
          rcases hcase w hw with hl | hl
          · rw [hst x hx w hl, hst y hy w hl]
            rw [hDlt w hl] at h
            exact d7 w hl x y hx hy h
          · rw [hl, hvt x hx, hvt y hy]
            rw [hl, hDt] at h
            rw [d7 p hp x y hx hy (fun i hi => h i (Finset.mem_union_left _ hi)),
              d7 q hq x y hx hy (fun i hi => h i (Finset.mem_union_right _ hi))]
        · intro w hw x hx h
          rcases hcase w hw with hl | hl
          · rw [hst x hx w hl]
            rw [hDlt w hl] at h
            exact d8 w hl x hx h
          · rw [hl, hvt x hx]
            rw [hl, hDt] at h
            rw [d8 p hp x hx (fun i hi => h i (Finset.mem_union_left _ hi)),
              d8 q hq x hx (fun i hi => h i (Finset.mem_union_right _ hi))]
            rcases hop with ho | ho <;> rw [ho] <;> rfl
        · intro Pr hher hPF w hw
          have hPt : Pr (N + gs.length) := hPF _ htF
          have hval2 : (∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD (N + gs.length) false
                = ((W (gs ++ [g]) x).getD p false && (W (gs ++ [g]) x).getD q false)) ∨
              (∀ x : List Bool, x.length = N → (W (gs ++ [g]) x).getD (N + gs.length) false
                = ((W (gs ++ [g]) x).getD p false || (W (gs ++ [g]) x).getD q false)) := by
            rcases hop with ho | ho
            · left
              intro x hx
              rw [hvt x hx, hst x hx p hp, hst x hx q hq, ho]
              simp [GateOp.eval]
            · right
              intro x hx
              rw [hvt x hx, hst x hx p hp, hst x hx q hq, ho]
              simp [GateOp.eval]
          obtain ⟨hPp, hPq⟩ := hher (N + gs.length) p q
            (by simp only [List.length_append, List.length_singleton]; omega) hp hq
            (by rw [hDlt p hp, hDlt q hq]; exact hdpq) (by rw [hDt, hDlt p hp, hDlt q hq]) hval2 hPt
          have hall' : ∀ w, w < N + gs.length → Pr w := d9 Pr (by
            intro w a b hw ha hb hdis hDw hv hPw
            refine hher w a b (by simp only [List.length_append, List.length_singleton]; omega) ha hb
              (by rw [hDlt a (by omega), hDlt b (by omega)]; exact hdis)
              (by rw [hDlt w hw, hDlt a (by omega), hDlt b (by omega)]; exact hDw) ?_ hPw
            rcases hv with hv | hv
            · left
              intro x hx
              rw [hst x hx w hw, hst x hx a (by omega), hst x hx b (by omega)]
              exact hv x hx
            · right
              intro x hx
              rw [hst x hx w hw, hst x hx a (by omega), hst x hx b (by omega)]
              exact hv x hx) (by
            intro f hf
            rcases Finset.mem_union.mp hf with h | h
            · exact hPF f (Finset.mem_of_mem_erase h)
            · rcases hIeq f h with e | e
              · rw [e]; exact hPp
              · rw [e]; exact hPq)
          rcases hcase w hw with h | h
          · exact hall' w h
          · rw [h]; exact hPt
    · have hlt : ∀ f ∈ F, f < N + gs.length := by
        intro f hf
        have h1 := hF1 f hf
        have h2 : f ≠ N + gs.length := fun e => htF (e ▸ hf)
        omega
      obtain ⟨S, hSN, hSc, hdep, _⟩ := ih hm' F hlt
      refine ⟨S, hSN, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · intro f hf x y hx hy h
        rw [hst x hx f (hlt f hf), hst y hy f (hlt f hf)]
        exact hdep f hf x y hx hy h
      · intro htight
        simp only [List.length_append, List.length_singleton] at htight
        omega

def tab {Q : Type} (D : Q → Bool) (val : Q → ℕ → Bool) (w : ℕ) : Q → Bool := fun q => D q && val q w

def res {Q : Type} (D : Q → Bool) (f : Q → Bool) : Q → Bool := fun q => D q && f q

def Bad {Q : Type} (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) : Prop :=
  f = D ∨ f = (fun _ => false) ∨ ∃ z, z < N ∧ f = tab D val z

def badB {Q : Type} [DecidableEq (Q → Bool)] (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) : Bool :=
  decide (f = D) || (decide (f = fun _ => false) || (List.range N).any (fun z => decide (f = tab D val z)))

theorem badB_iff {Q : Type} [DecidableEq (Q → Bool)] (N : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) :
    badB N val D f = true ↔ Bad N val D f := by
  simp [badB, Bad]

def Tset {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool) :
    Finset (Q → Bool) :=
  ((Finset.range s).image (fun k => tab D val (N + k))).filter (fun f => badB N val D f = false)

theorem mem_Tset {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D f : Q → Bool) :
    f ∈ Tset N s val D ↔ (∃ k, k < s ∧ tab D val (N + k) = f) ∧ ¬ Bad N val D f := by
  unfold Tset
  rw [Finset.mem_filter, Finset.mem_image, ← badB_iff]
  simp

theorem Tset_card {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D : Q → Bool) :
    (Tset N s val D).card ≤ s := by
  unfold Tset
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem res_tab {Q : Type} (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (w : ℕ) : res D'' (tab D' val w) = tab D'' val w := by
  funext q
  simp only [res, tab]
  cases h : D'' q
  · simp
  · simp [hs q h]

theorem bad_res {Q : Type} (N : ℕ) (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (f : Q → Bool) (h : Bad N val D' f) :
    Bad N val D'' (res D'' f) := by
  rcases h with h | h | ⟨z, hz, h⟩
  · left
    funext q
    simp only [res, h]
    cases h2 : D'' q
    · simp
    · simp [hs q h2]
  · right; left
    funext q
    simp [res, h]
  · right; right
    exact ⟨z, hz, by rw [h, res_tab val D' D'' hs]⟩

theorem count {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool) (D' D'' : Q → Bool)
    (hs : ∀ q, D'' q = true → D' q = true) (K : Finset (Q → Bool)) (hK : K ⊆ Tset N s val D')
    (h : ∀ t ∈ K, Bad N val D'' (res D'' t) ∨ ∃ e ∈ Tset N s val D', e ∉ K ∧ res D'' e = res D'' t) :
    (Tset N s val D'').card + K.card ≤ (Tset N s val D').card := by
  have hsub : Tset N s val D'' ⊆ (Tset N s val D' \ K).image (res D'') := by
    intro f hf
    obtain ⟨⟨k, hk, rfl⟩, hg⟩ := (mem_Tset N s val D'' f).mp hf
    have h0 : tab D' val (N + k) ∈ Tset N s val D' :=
      (mem_Tset N s val D' _).mpr ⟨⟨k, hk, rfl⟩, fun hb => hg (by
        have := bad_res N val D' D'' hs _ hb
        rwa [res_tab val D' D'' hs] at this)⟩
    by_cases hin : tab D' val (N + k) ∈ K
    · rcases h _ hin with hb | ⟨e, he, heK, hee⟩
      · rw [res_tab val D' D'' hs] at hb
        exact absurd hb hg
      · exact Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, heK⟩, by rw [hee, res_tab val D' D'' hs]⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr ⟨h0, hin⟩, res_tab val D' D'' hs _⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Tset N s val D' \ K).image (res D'')).card ≤ (Tset N s val D' \ K).card := Finset.card_image_le
  have h3 := Finset.card_sdiff_of_subset hK
  have h4 := Finset.card_le_card hK
  omega

theorem tab_eq {Q : Type} (val : Q → ℕ → Bool) (D : Q → Bool) (c z : ℕ)
    (h : tab D val c = tab D val z) (q : Q) (hq : D q = true) : val q c = val q z := by
  have := congrFun h q
  simpa [tab, hq] using this

theorem lemA {Q : Type} (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z) :
    ∃ w, N ≤ w ∧ w < N + s ∧ ¬ Bad N val D' (tab D' val w) ∧ val a w = true ∧ val b w = false ∧
      (Bad N val D'' (tab D'' val w) ∨ ∃ d, N ≤ d ∧ d < N + s ∧ ¬ Bad N val D' (tab D' val d) ∧
        (val a d = true → val b d = true) ∧ tab D'' val d = tab D'' val w ∧
        ∀ q, D' q = true → val q w = (val q z || val q d)) := by
  classical
  have hex : ∃ w, val a w = true ∧ val b w = false ∧ tab D' val w ≠ tab D' val z := ⟨nu, hnua, hnub, hnuz⟩
  obtain ⟨hwa, hwb, hwz⟩ := Nat.find_spec hex
  have hmin : ∀ c, c < Nat.find hex → val a c = true → val b c = false → tab D' val c = tab D' val z := by
    intro c hc h1 h2
    by_contra h3
    exact Nat.find_min hex hc ⟨h1, h2, h3⟩
  have hle : Nat.find hex ≤ nu := Nat.find_min' hex ⟨hnua, hnub, hnuz⟩
  generalize Nat.find hex = w at hwa hwb hwz hmin hle
  have hwN : N ≤ w := by
    by_contra hlt
    have hne : w ≠ z := fun e => hwz (by rw [e])
    have := hpin w (by omega) hne hwa
    rw [hwb] at this
    exact absurd this (by simp)
  have hgood : ¬ Bad N val D' (tab D' val w) := by
    rintro (h | h | ⟨y, hy, h⟩)
    · have := congrFun h b
      simp [tab, hb, hwb] at this
    · have := congrFun h a
      simp [tab, ha, hwa] at this
    · by_cases hyz : y = z
      · exact hwz (by rw [h, hyz])
      · have h1 := tab_eq val D' w y h a ha
        have h2 := tab_eq val D' w y h b hb
        have := hpin y hy hyz (by rw [← h1]; exact hwa)
        rw [← h2, hwb] at this
        exact absurd this (by simp)
  refine ⟨w, hwN, by omega, hgood, hwa, hwb, ?_⟩
  have keyA : ∀ c d, c < w → (∀ q, val q w = (val q c && val q d)) → val b c = false →
      Bad N val D'' (tab D'' val w) := by
    intro c d hc hv hbc
    have hac : val a c = true := by
      have := hv a
      rw [hwa] at this
      cases h : val a c
      · rw [h] at this; simp at this
      · rfl
    have hcz := hmin c hc hac hbc
    right; left
    funext q
    simp only [tab]
    cases hq : D'' q
    · simp
    · have h1 := tab_eq val D' c z hcz q (hs q hq)
      rw [hv q, h1, hdead q hq]
      simp
  have keyO : ∀ c d, c < w → d < w → (∀ q, val q w = (val q c || val q d)) → val a c = true →
      (Bad N val D'' (tab D'' val w) ∨ ∃ d, N ≤ d ∧ d < N + s ∧ ¬ Bad N val D' (tab D' val d) ∧
        (val a d = true → val b d = true) ∧ tab D'' val d = tab D'' val w ∧
        ∀ q, D' q = true → val q w = (val q z || val q d)) := by
    intro c d hc hd hv hac
    have hb2 := hv b
    rw [hwb] at hb2
    have hbc : val b c = false := by
      cases h : val b c
      · rfl
      · rw [h] at hb2; simp at hb2
    have hbd : val b d = false := by
      cases h : val b d
      · rfl
      · rw [h] at hb2; simp at hb2
    have hcz := hmin c hc hac hbc
    have hform2 : ∀ q, D' q = true → val q w = (val q z || val q d) := by
      intro q hq
      rw [hv q, tab_eq val D' c z hcz q hq]
    have heq : tab D'' val d = tab D'' val w := by
      funext q
      simp only [tab]
      cases hq : D'' q
      · simp
      · rw [hform2 q (hs q hq), hdead q hq]
        simp
    by_cases hdN : d < N
    · left; right; right
      exact ⟨d, hdN, heq.symm⟩
    · by_cases hbad : Bad N val D' (tab D' val d)
      · left
        have := bad_res N val D' D'' hs _ hbad
        rwa [res_tab val D' D'' hs, heq] at this
      · right
        refine ⟨d, by omega, by omega, hbad, ?_, heq, hform2⟩
        intro had
        exfalso
        have hdz := hmin d hd had hbd
        apply hwz
        funext q
        simp only [tab]
        cases hq : D' q
        · simp
        · rw [hform2 q hq, tab_eq val D' d z hdz q hq]
          simp
  rcases hform w hwN (by omega) with h | h | ⟨c, d, hc, hd, hv⟩ | ⟨c, d, hc, hd, hv⟩
  · rw [h b] at hwb
    exact absurd hwb (by simp)
  · rw [h a] at hwa
    exact absurd hwa (by simp)
  · left
    have hb2 := hv b
    rw [hwb] at hb2
    cases hbc : val b c
    · exact keyA c d hc hv hbc
    · have hbd : val b d = false := by
        rw [hbc] at hb2
        simpa using hb2.symm
      exact keyA d c hd (fun q => by rw [hv q, Bool.and_comm]) hbd
  · have ha2 := hv a
    rw [hwa] at ha2
    cases hac : val a c
    · have had : val a d = true := by
        rw [hac] at ha2
        simpa using ha2.symm
      rcases keyO d c hd hc (fun q => by rw [hv q, Bool.or_comm]) had with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact keyO c d hc hd hv hac

theorem lemA1 {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z) :
    (Tset N s val D'').card + 1 ≤ (Tset N s val D').card := by
  obtain ⟨w, hwN, hws, hgood, hwa, hwb, hrest⟩ :=
    lemA N s val hform D' D'' hs a b ha hb z hdead hpin nu hnu hnua hnub hnuz
  have hmem : tab D' val w ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨w - N, by omega, by rw [Nat.add_sub_cancel' hwN]⟩, hgood⟩
  have := count N s val D' D'' hs {tab D' val w} (Finset.singleton_subset_iff.mpr hmem) (by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    rcases hrest with h | ⟨d, hdN, hds, hdg, hdab, hdeq, _⟩
    · left; rwa [res_tab val D' D'' hs]
    · right
      refine ⟨tab D' val d, (mem_Tset N s val D' _).mpr ⟨⟨d - N, by omega, by rw [Nat.add_sub_cancel' hdN]⟩, hdg⟩, ?_, ?_⟩
      · rw [Finset.mem_singleton]
        intro e
        have h1 := tab_eq val D' d w e a ha
        have h2 := tab_eq val D' d w e b hb
        have := hdab (by rw [h1]; exact hwa)
        rw [h2, hwb] at this
        exact absurd this (by simp)
      · rw [res_tab val D' D'' hs, res_tab val D' D'' hs, hdeq])
  simpa using this

theorem lemB {Q : Type} [DecidableEq (Q → Bool)] (N s : ℕ) (val : Q → ℕ → Bool)
    (hform : ∀ w, N ≤ w → w < N + s → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)))
    (D' D'' : Q → Bool) (hs : ∀ q, D'' q = true → D' q = true) (a b : Q)
    (ha : D' a = true) (hb : D' b = true) (z : ℕ)
    (hdead : ∀ q, D'' q = true → val q z = false)
    (hpin : ∀ y, y < N → y ≠ z → val a y = true → val b y = true)
    (nu : ℕ) (hnu : nu < N + s) (hnua : val a nu = true) (hnub : val b nu = false)
    (hnuz : tab D' val nu ≠ tab D' val z)
    (pi : ℕ) (hpis : pi < N + s) (hpig : ¬ Bad N val D' (tab D' val pi))
    (hpiab : val a pi = true → val b pi = true)
    (hpibad : Bad N val D'' (tab D'' val pi))
    (hpiz : ∀ q, D' q = true → val q z = true → val q pi = true) :
    (Tset N s val D'').card + 2 ≤ (Tset N s val D').card := by
  obtain ⟨w, hwN, hws, hgood, hwa, hwb, hrest⟩ :=
    lemA N s val hform D' D'' hs a b ha hb z hdead hpin nu hnu hnua hnub hnuz
  have hpiN : N ≤ pi := by
    by_contra hlt
    exact hpig (Or.inr (Or.inr ⟨pi, by omega, rfl⟩))
  have hmem : tab D' val w ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨w - N, by omega, by rw [Nat.add_sub_cancel' hwN]⟩, hgood⟩
  have hmemp : tab D' val pi ∈ Tset N s val D' :=
    (mem_Tset N s val D' _).mpr ⟨⟨pi - N, by omega, by rw [Nat.add_sub_cancel' hpiN]⟩, hpig⟩
  have hne : tab D' val pi ≠ tab D' val w := by
    intro e
    have h1 := tab_eq val D' pi w e a ha
    have h2 := tab_eq val D' pi w e b hb
    have := hpiab (by rw [h1]; exact hwa)
    rw [h2, hwb] at this
    exact absurd this (by simp)
  have := count N s val D' D'' hs {tab D' val pi, tab D' val w} (by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hmemp
      · exact hmem) (by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · left; rwa [res_tab val D' D'' hs]
    · rcases hrest with h | ⟨d, hdN, hds, hdg, hdab, hdeq, hdf⟩
      · left; rwa [res_tab val D' D'' hs]
      · right
        refine ⟨tab D' val d, (mem_Tset N s val D' _).mpr ⟨⟨d - N, by omega, by rw [Nat.add_sub_cancel' hdN]⟩, hdg⟩, ?_, ?_⟩
        · rw [Finset.mem_insert, Finset.mem_singleton]
          rintro (e | e)
          · apply hne
            funext q
            simp only [tab]
            cases hq : D' q
            · simp
            · rw [hdf q hq, tab_eq val D' d pi e q hq]
              cases hz : val q z
              · simp
              · simp [hpiz q hq hz]
          · have h1 := tab_eq val D' d w e a ha
            have h2 := tab_eq val D' d w e b hb
            have := hdab (by rw [h1]; exact hwa)
            rw [h2, hwb] at this
            exact absurd this (by simp)
        · rw [res_tab val D' D'' hs, res_tab val D' D'' hs, hdeq])
  rw [Finset.card_pair hne] at this
  exact this

theorem W_block (gs l : List Gate) (x : List Bool) (k : ℕ) (hk : k < l.length) :
    (W (gs ++ l) x).getD (x.length + gs.length + k) false =
      (l[k]).op.eval ((l[k]).inputs.map fun i => (W (gs ++ l.take k) x).getD i false) := by
  have e1 : l.take k ++ ([l[k]] ++ l.drop (k + 1)) = l := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hk]
    exact List.take_append_drop k l
  have e : gs ++ l = (gs ++ l.take k ++ [l[k]]) ++ l.drop (k + 1) := by
    conv_lhs => rw [← e1]
    simp [List.append_assoc]
  have hlen : (gs ++ l.take k).length = gs.length + k := by
    rw [List.length_append, List.length_take]; omega
  rw [e, W_stable _ _ x _ (by rw [List.length_append, hlen]; simp; omega), W_snoc,
    List.getD_append_right _ _ _ _ (by rw [W_length, hlen]; omega)]
  have e0 : x.length + gs.length + k - (W (gs ++ l.take k) x).length = 0 := by
    rw [W_length, hlen]; omega
  rw [e0, List.getD_cons_zero]

theorem gate_form (N : ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) (k : ℕ) (hk : k < gs.length) :
    (∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false = true) ∨
    (∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false = false) ∨
    (∃ a b, a < N + k ∧ b < N + k ∧ ∀ x : List Bool, x.length = N →
      (W gs x).getD (N + k) false = ((W gs x).getD a false && (W gs x).getD b false)) ∨
    (∃ a b, a < N + k ∧ b < N + k ∧ ∀ x : List Bool, x.length = N →
      (W gs x).getD (N + k) false = ((W gs x).getD a false || (W gs x).getD b false)) := by
  have hval : ∀ x : List Bool, x.length = N → (W gs x).getD (N + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i => (W (gs.take k) x).getD i false) := by
    intro x hx
    have := W_block [] gs x k hk
    simpa [hx] using this
  have hlt : ∀ x : List Bool, x.length = N → ∀ i, i < N + k →
      (W (gs.take k) x)[i]?.getD false = (W gs x)[i]?.getD false := by
    intro x hx i hi
    have := W_stable (gs.take k) (gs.drop k) x i (by rw [hx, List.length_take]; omega)
    rw [List.take_append_drop] at this
    simpa [List.getD_eq_getElem?_getD] using this.symm
  have hge : ∀ x : List Bool, x.length = N → ∀ i, N + k ≤ i → (W (gs.take k) x)[i]?.getD false = false := by
    intro x hx i hi
    have := List.getD_eq_default (W (gs.take k) x) false (by rw [W_length, hx, List.length_take]; omega : (W (gs.take k) x).length ≤ i)
    simpa [List.getD_eq_getElem?_getD] using this
  obtain ⟨hop, hlen⟩ := hm gs[k] (List.getElem_mem hk)
  rcases hin : (gs[k]).inputs with _ | ⟨i, _ | ⟨j, _ | ⟨j2, tl⟩⟩⟩
  · rcases hop with ho | ho
    · left; intro x hx; rw [hval x hx, hin, ho]; simp [GateOp.eval]
    · right; left; intro x hx; rw [hval x hx, hin, ho]; simp [GateOp.eval]
  · by_cases hi : i < N + k
    · rcases hop with ho | ho
      · right; right; left
        exact ⟨i, i, hi, hi, fun x hx => by rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi]⟩
      · right; right; right
        exact ⟨i, i, hi, hi, fun x hx => by rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi]⟩
    · right; left; intro x hx
      rcases hop with ho | ho
      · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
      · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
  · by_cases hi : i < N + k
    · by_cases hj : j < N + k
      · rcases hop with ho | ho
        · right; right; left
          exact ⟨i, j, hi, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hlt x hx j hj]⟩
        · right; right; right
          exact ⟨i, j, hi, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hlt x hx j hj]⟩
      · rcases hop with ho | ho
        · right; left; intro x hx
          rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx j (by omega)]
        · right; right; right
          exact ⟨i, i, hi, hi, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx i hi, hge x hx j (by omega)]⟩
    · by_cases hj : j < N + k
      · rcases hop with ho | ho
        · right; left; intro x hx
          rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
        · right; right; right
          exact ⟨j, j, hj, hj, fun x hx => by
            rw [hval x hx, hin, ho]; simp [GateOp.eval, hlt x hx j hj, hge x hx i (by omega)]⟩
      · right; left; intro x hx
        rcases hop with ho | ho
        · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega)]
        · rw [hval x hx, hin, ho]; simp [GateOp.eval, hge x hx i (by omega), hge x hx j (by omega)]
  · rw [hin] at hlen
    simp at hlen

def dom {n m : ℕ} (R : Finset (Fin n)) (C : Finset (Fin m)) : Fin n × Fin m → Bool :=
  fun q => decide (q.1 ∈ R ∧ q.2 ∈ C)

theorem dom_iff {n m : ℕ} (R : Finset (Fin n)) (C : Finset (Fin m)) (q : Fin n × Fin m) :
    dom R C q = true ↔ q.1 ∈ R ∧ q.2 ∈ C := by
  simp [dom]

theorem floor (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m)
    (hr : Function.Injective r) (hc : Function.Injective c) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (wN : ℕ) (hwN : wN < n + m + gs.length)
    (vN : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD wN false = !decide (i = r 0 ∨ j = c 0))
    (wP : Fin (p + 1) → ℕ) (hwP : ∀ h, wP h < n + m + gs.length)
    (vP : ∀ h i j, (W gs (PEqualNP.Represents.oneEach i j)).getD (wP h) false = decide (i = r h ∨ j = c h)) :
    n + m + p ≤ gs.length + 2 := by
  obtain ⟨val, hvaldef⟩ : ∃ val : Fin n × Fin m → ℕ → Bool,
      ∀ q w, val q w = (W gs (PEqualNP.Represents.oneEach q.1 q.2)).getD w false := ⟨_, fun _ _ => rfl⟩
  have hform : ∀ w, n + m ≤ w → w < n + m + gs.length → (∀ q, val q w = true) ∨ (∀ q, val q w = false) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a && val q b)) ∨
      (∃ a b, a < w ∧ b < w ∧ ∀ q, val q w = (val q a || val q b)) := by
    intro w h1 h2
    have := gate_form (n + m) gs hm (w - (n + m)) (by omega)
    rw [Nat.add_sub_cancel' h1] at this
    rcases this with h | h | ⟨a, b, ha, hb, h⟩ | ⟨a, b, ha, hb, h⟩
    · exact Or.inl (fun q => by rw [hvaldef]; exact h _ (oneEach_len _ _))
    · exact Or.inr (Or.inl (fun q => by rw [hvaldef]; exact h _ (oneEach_len _ _)))
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, ha, hb, fun q => by
        rw [hvaldef, hvaldef, hvaldef]; exact h _ (oneEach_len _ _)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, fun q => by
        rw [hvaldef, hvaldef, hvaldef]; exact h _ (oneEach_len _ _)⟩))
  have hpin : ∀ (q : Fin n × Fin m) (y : ℕ), y < n + m → (val q y = true ↔ y = q.1.val ∨ y = n + q.2.val) := by
    intro q y hy
    rw [hvaldef, W_input gs _ y (by rw [oneEach_len]; exact hy)]
    exact oneEach_getD _ _ _
  have hvN : ∀ q : Fin n × Fin m, val q wN = !decide (q.1 = r 0 ∨ q.2 = c 0) := fun q => by
    rw [hvaldef]; exact vN q.1 q.2
  have hvP : ∀ (h : Fin (p + 1)) (q : Fin n × Fin m), val q (wP h) = decide (q.1 = r h ∨ q.2 = c h) :=
    fun h q => by rw [hvaldef]; exact vP h q.1 q.2
  have hrne : ∀ h, h ≠ 0 → (r h).val ≠ (r 0).val := fun h h0 e => h0 (hr (Fin.ext e))
  have hcne : ∀ h, h ≠ 0 → (c h).val ≠ (c 0).val := fun h h0 e => h0 (hc (Fin.ext e))
  have hgoodP : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (h : Fin (p + 1)), h ≠ 0 → r 0 ∈ R → c 0 ∈ C →
      r h ∈ R → c h ∈ C → ¬ Bad (n + m) val (dom R C) (tab (dom R C) val (wP h)) := by
    intro R C h h0 hR0 hC0 hrR hcC
    have d1 : dom R C (r h, c 0) = true := (dom_iff R C _).mpr ⟨hrR, hC0⟩
    have d2 : dom R C (r 0, c h) = true := (dom_iff R C _).mpr ⟨hR0, hcC⟩
    have d3 : dom R C (r 0, c 0) = true := (dom_iff R C _).mpr ⟨hR0, hC0⟩
    have d4 : dom R C (r h, c h) = true := (dom_iff R C _).mpr ⟨hrR, hcC⟩
    have := hrne h h0
    have := hcne h h0
    rintro (e | e | ⟨y, hy, e⟩)
    · have h1 := congrFun e (r 0, c 0)
      simp only [tab, d3, hvP, Bool.true_and, decide_eq_true_eq] at h1
      rcases h1 with h1 | h1
      · exact h0 (hr h1).symm
      · exact h0 (hc h1).symm
    · have h1 := congrFun e (r h, c h)
      simp [tab, d4, hvP] at h1
    · have h1 := tab_eq val _ _ _ e (r h, c 0) d1
      have h2 := tab_eq val _ _ _ e (r 0, c h) d2
      rw [hvP] at h1 h2
      have h3 := (hpin (r h, c 0) y hy).mp (by rw [← h1]; simp)
      have h4 := (hpin (r 0, c h) y hy).mp (by rw [← h2]; simp)
      have := (r h).isLt
      have := (r 0).isLt
      simp only at h3 h4
      omega
  have hgoodP0 : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (u : Fin n) (v : Fin m), r 0 ∈ R → c 0 ∈ C →
      u ∈ R → v ∈ C → u ≠ r 0 → v ≠ c 0 → ¬ Bad (n + m) val (dom R C) (tab (dom R C) val (wP 0)) := by
    intro R C u v hR0 hC0 huR hvC hu0 hv0
    have d1 : dom R C (u, c 0) = true := (dom_iff R C _).mpr ⟨huR, hC0⟩
    have d2 : dom R C (r 0, v) = true := (dom_iff R C _).mpr ⟨hR0, hvC⟩
    have d3 : dom R C (r 0, c 0) = true := (dom_iff R C _).mpr ⟨hR0, hC0⟩
    have d4 : dom R C (u, v) = true := (dom_iff R C _).mpr ⟨huR, hvC⟩
    have : u.val ≠ (r 0).val := fun e => hu0 (Fin.ext e)
    have : v.val ≠ (c 0).val := fun e => hv0 (Fin.ext e)
    rintro (e | e | ⟨y, hy, e⟩)
    · have h1 := congrFun e (u, v)
      simp [tab, d4, hvP, hu0, hv0] at h1
    · have h1 := congrFun e (r 0, c 0)
      simp [tab, d3, hvP] at h1
    · have h1 := tab_eq val _ _ _ e (u, c 0) d1
      have h2 := tab_eq val _ _ _ e (r 0, v) d2
      rw [hvP] at h1 h2
      have h3 := (hpin (u, c 0) y hy).mp (by rw [← h1]; simp)
      have h4 := (hpin (r 0, v) y hy).mp (by rw [← h2]; simp)
      have := u.isLt
      have := (r 0).isLt
      simp only at h3 h4
      omega
  have hgoodN : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (u : Fin n) (v : Fin m), r 0 ∈ R → c 0 ∈ C →
      u ∈ R → v ∈ C → u ≠ r 0 → v ≠ c 0 → ¬ Bad (n + m) val (dom R C) (tab (dom R C) val wN) := by
    intro R C u v hR0 hC0 huR hvC hu0 hv0
    have d1 : dom R C (u, c 0) = true := (dom_iff R C _).mpr ⟨huR, hC0⟩
    have d2 : dom R C (r 0, v) = true := (dom_iff R C _).mpr ⟨hR0, hvC⟩
    have d3 : dom R C (r 0, c 0) = true := (dom_iff R C _).mpr ⟨hR0, hC0⟩
    have d4 : dom R C (u, v) = true := (dom_iff R C _).mpr ⟨huR, hvC⟩
    rintro (e | e | ⟨y, hy, e⟩)
    · have h1 := congrFun e (r 0, c 0)
      simp [tab, d3, hvN] at h1
    · have h1 := congrFun e (u, v)
      simp [tab, d4, hvN, hu0, hv0] at h1
    · have h1 := tab_eq val _ _ _ e (u, v) d4
      have h2 := tab_eq val _ _ _ e (u, c 0) d1
      have h3 := tab_eq val _ _ _ e (r 0, v) d2
      rw [hvN] at h1 h2 h3
      have h4 := (hpin (u, v) y hy).mp (by rw [← h1]; simp [hu0, hv0])
      have h5 : ¬ (y = u.val ∨ y = n + (c 0).val) := fun hh => by
        have := (hpin (u, c 0) y hy).mpr hh
        rw [← h2] at this
        simp at this
      have h6 : ¬ (y = (r 0).val ∨ y = n + v.val) := fun hh => by
        have := (hpin (r 0, v) y hy).mpr hh
        rw [← h3] at this
        simp at this
      simp only at h4
      omega
  have hmemT : ∀ (D : Fin n × Fin m → Bool) (w : ℕ), w < n + m + gs.length →
      ¬ Bad (n + m) val D (tab D val w) → tab D val w ∈ Tset (n + m) gs.length val D := by
    intro D w hw hg
    have hN : n + m ≤ w := by
      by_contra hlt
      exact hg (Or.inr (Or.inr ⟨w, by omega, rfl⟩))
    exact (mem_Tset _ _ val D _).mpr ⟨⟨w - (n + m), by omega, by rw [Nat.add_sub_cancel' hN]⟩, hg⟩
  have hbase : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (H : Finset (Fin (p + 1))) (u : Fin n) (v : Fin m),
      r 0 ∈ R → c 0 ∈ C → u ∈ R → v ∈ C → u ≠ r 0 → v ≠ c 0 → (∀ h ∈ H, h ≠ 0 ∧ r h ∈ R ∧ c h ∈ C) →
      H.card + 2 ≤ (Tset (n + m) gs.length val (dom R C)).card := by
    intro R C H u v hR0 hC0 huR hvC hu0 hv0 hH
    have hin : ∀ h ∈ insert 0 H, r h ∈ R ∧ c h ∈ C := by
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact ⟨hR0, hC0⟩
      · exact (hH h hh).2
    have hinj : Set.InjOn (fun h => tab (dom R C) val (wP h)) (insert 0 H : Finset (Fin (p + 1))) := by
      intro h1 hh1 h2 hh2 e
      have d := (dom_iff R C (r h1, c h1)).mpr (hin h1 hh1)
      have h3 := tab_eq val _ _ _ e (r h1, c h1) d
      rw [hvP, hvP] at h3
      have h4 : decide ((r h1, c h1).1 = r h2 ∨ (r h1, c h1).2 = c h2) = true := by rw [← h3]; simp
      rcases of_decide_eq_true h4 with h5 | h5
      · exact hr h5
      · exact hc h5
    have hnot : tab (dom R C) val wN ∉ (insert 0 H).image (fun h => tab (dom R C) val (wP h)) := by
      intro hmem
      obtain ⟨h, hh, e⟩ := Finset.mem_image.mp hmem
      have d := (dom_iff R C (r h, c 0)).mpr ⟨(hin h hh).1, hC0⟩
      have h3 := tab_eq val _ _ _ e (r h, c 0) d
      rw [hvP, hvN] at h3
      simp at h3
    have hsub : insert (tab (dom R C) val wN) ((insert 0 H).image (fun h => tab (dom R C) val (wP h)))
        ⊆ Tset (n + m) gs.length val (dom R C) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hmemT _ _ hwN (hgoodN R C u v hR0 hC0 huR hvC hu0 hv0)
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
        by_cases h0 : h = 0
        · rw [h0]
          exact hmemT _ _ (hwP 0) (hgoodP0 R C u v hR0 hC0 huR hvC hu0 hv0)
        · have hh' : h ∈ H := (Finset.mem_insert.mp hh).resolve_left h0
          exact hmemT _ _ (hwP h) (hgoodP R C h h0 hR0 hC0 (hH h hh').2.1 (hH h hh').2.2)
    have h0H : (0 : Fin (p + 1)) ∉ H := fun h => (hH 0 h).1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
      Finset.card_insert_of_notMem h0H] at hcard
    omega
  have hcolA : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (u : Fin n) (v : Fin m), r 0 ∈ R → c 0 ∈ C →
      u ∈ R → v ∈ C → u ≠ r 0 → v ≠ c 0 →
      (Tset (n + m) gs.length val (dom R (C.erase v))).card + 1 ≤ (Tset (n + m) gs.length val (dom R C)).card := by
    intro R C u v hR0 hC0 huR hvC hu0 hv0
    refine lemA1 (n + m) gs.length val hform (dom R C) (dom R (C.erase v)) ?_ (u, v) (u, c 0)
      ((dom_iff R C _).mpr ⟨huR, hvC⟩) ((dom_iff R C _).mpr ⟨huR, hC0⟩) (n + v.val) ?_ ?_ wN hwN ?_ ?_ ?_
    · intro q hq
      rw [dom_iff] at hq ⊢
      exact ⟨hq.1, (Finset.mem_erase.mp hq.2).2⟩
    · intro q hq
      rw [dom_iff] at hq
      have hne := (Finset.mem_erase.mp hq.2).1
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rcases (hpin q (n + v.val) (by have := v.isLt; omega)).mp hcon with h | h
      · have := q.1.isLt; omega
      · exact hne (Fin.ext (by omega))
    · intro y hy hyz hay
      rcases (hpin (u, v) y hy).mp hay with h | h
      · exact (hpin (u, c 0) y hy).mpr (Or.inl h)
      · exact absurd h hyz
    · rw [hvN]; simp [hu0, hv0]
    · rw [hvN]; simp
    · intro e
      have h1 := tab_eq val _ _ _ e (r 0, v) ((dom_iff R C _).mpr ⟨hR0, hvC⟩)
      rw [hvN] at h1
      have h2 := (hpin (r 0, v) (n + v.val) (by have := v.isLt; omega)).mpr (Or.inr rfl)
      rw [← h1] at h2
      simp at h2
  have hcolB : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (h : Fin (p + 1)), h ≠ 0 → r 0 ∈ R → c 0 ∈ C →
      r h ∈ R → c h ∈ C →
      (Tset (n + m) gs.length val (dom R (C.erase (c h)))).card + 2 ≤ (Tset (n + m) gs.length val (dom R C)).card := by
    intro R C h h0 hR0 hC0 hrR hcC
    have hu0 : r h ≠ r 0 := fun e => h0 (hr e)
    have hv0 : c h ≠ c 0 := fun e => h0 (hc e)
    refine lemB (n + m) gs.length val hform (dom R C) (dom R (C.erase (c h))) ?_ (r h, c h) (r h, c 0)
      ((dom_iff R C _).mpr ⟨hrR, hcC⟩) ((dom_iff R C _).mpr ⟨hrR, hC0⟩) (n + (c h).val) ?_ ?_ wN hwN ?_ ?_ ?_
      (wP h) (hwP h) (hgoodP R C h h0 hR0 hC0 hrR hcC) ?_ ?_ ?_
    · intro q hq
      rw [dom_iff] at hq ⊢
      exact ⟨hq.1, (Finset.mem_erase.mp hq.2).2⟩
    · intro q hq
      rw [dom_iff] at hq
      have hne := (Finset.mem_erase.mp hq.2).1
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rcases (hpin q (n + (c h).val) (by have := (c h).isLt; omega)).mp hcon with h1 | h1
      · have := q.1.isLt; omega
      · exact hne (Fin.ext (by omega))
    · intro y hy hyz hay
      rcases (hpin (r h, c h) y hy).mp hay with h1 | h1
      · exact (hpin (r h, c 0) y hy).mpr (Or.inl h1)
      · exact absurd h1 hyz
    · rw [hvN]; simp [hu0, hv0]
    · rw [hvN]; simp
    · intro e
      have h1 := tab_eq val _ _ _ e (r 0, c h) ((dom_iff R C _).mpr ⟨hR0, hcC⟩)
      rw [hvN] at h1
      have h2 := (hpin (r 0, c h) (n + (c h).val) (by have := (c h).isLt; omega)).mpr (Or.inr rfl)
      rw [← h1] at h2
      simp at h2
    · intro _
      rw [hvP]; simp
    · right; right
      refine ⟨(r h).val, by have := (r h).isLt; omega, ?_⟩
      funext q
      simp only [tab]
      cases hq : dom R (C.erase (c h)) q
      · simp
      · rw [dom_iff] at hq
        have hne := (Finset.mem_erase.mp hq.2).1
        simp only [Bool.true_and]
        rw [hvP]
        apply Bool.eq_iff_iff.mpr
        rw [hpin q _ (by have := (r h).isLt; omega), decide_eq_true_iff]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl (by rw [h1])
          · exact absurd h1 hne
        · rintro (h1 | h1)
          · exact Or.inl (Fin.ext h1.symm)
          · have := (r h).isLt; omega
    · intro q _ hz
      rw [hvP]
      rcases (hpin q (n + (c h).val) (by have := (c h).isLt; omega)).mp hz with h1 | h1
      · have := q.1.isLt; omega
      · exact decide_eq_true (Or.inr (Fin.ext (by omega)))
  have hrowA : ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (u : Fin n) (v : Fin m), r 0 ∈ R → c 0 ∈ C →
      u ∈ R → v ∈ C → u ≠ r 0 → v ≠ c 0 →
      (Tset (n + m) gs.length val (dom (R.erase u) C)).card + 1 ≤ (Tset (n + m) gs.length val (dom R C)).card := by
    intro R C u v hR0 hC0 huR hvC hu0 hv0
    refine lemA1 (n + m) gs.length val hform (dom R C) (dom (R.erase u) C) ?_ (u, v) (r 0, v)
      ((dom_iff R C _).mpr ⟨huR, hvC⟩) ((dom_iff R C _).mpr ⟨hR0, hvC⟩) u.val ?_ ?_ wN hwN ?_ ?_ ?_
    · intro q hq
      rw [dom_iff] at hq ⊢
      exact ⟨(Finset.mem_erase.mp hq.1).2, hq.2⟩
    · intro q hq
      rw [dom_iff] at hq
      have hne := (Finset.mem_erase.mp hq.1).1
      by_contra hcon
      rw [Bool.not_eq_false] at hcon
      rcases (hpin q u.val (by have := u.isLt; omega)).mp hcon with h | h
      · exact hne (Fin.ext h.symm)
      · have := u.isLt; omega
    · intro y hy hyz hay
      rcases (hpin (u, v) y hy).mp hay with h | h
      · exact absurd h hyz
      · exact (hpin (r 0, v) y hy).mpr (Or.inr h)
    · rw [hvN]; simp [hu0, hv0]
    · rw [hvN]; simp
    · intro e
      have h1 := tab_eq val _ _ _ e (u, c 0) ((dom_iff R C _).mpr ⟨huR, hC0⟩)
      rw [hvN] at h1
      have h2 := (hpin (u, c 0) u.val (by have := u.isLt; omega)).mpr (Or.inl rfl)
      rw [← h1] at h2
      simp at h2
  have main : ∀ k, ∀ (R : Finset (Fin n)) (C : Finset (Fin m)) (H : Finset (Fin (p + 1))),
      R.card + C.card = k → r 0 ∈ R → c 0 ∈ C → 2 ≤ R.card → 2 ≤ C.card →
      (∀ h ∈ H, h ≠ 0 ∧ r h ∈ R ∧ c h ∈ C) →
      R.card + C.card + H.card ≤ (Tset (n + m) gs.length val (dom R C)).card + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R C H hk hR0 hC0 hR2 hC2 hH
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hR0]; omega : 0 < (R.erase (r 0)).card)
      obtain ⟨hu0, huR⟩ := Finset.mem_erase.mp hu
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hC0]; omega : 0 < (C.erase (c 0)).card)
      obtain ⟨hv0, hvC⟩ := Finset.mem_erase.mp hv
      by_cases hC3 : 3 ≤ C.card
      · by_cases hmatch : ∃ h ∈ H, c h = v
        · obtain ⟨h, hh, rfl⟩ := hmatch
          obtain ⟨h0, hrR, hcC⟩ := hH h hh
          have step := hcolB R C h h0 hR0 hC0 hrR hcC
          have hce := Finset.card_erase_of_mem hcC
          have hHe := Finset.card_erase_of_mem hh
          have hHpos := Finset.card_pos.mpr ⟨h, hh⟩
          have := ih (k - 1) (by omega) R (C.erase (c h)) (H.erase h) (by omega) hR0
            (Finset.mem_erase.mpr ⟨fun e => hv0 e.symm, hC0⟩) hR2 (by omega)
            (fun h' hh' => by
              obtain ⟨hne, hh2⟩ := Finset.mem_erase.mp hh'
              exact ⟨(hH h' hh2).1, (hH h' hh2).2.1,
                Finset.mem_erase.mpr ⟨fun e => hne (hc e), (hH h' hh2).2.2⟩⟩)
          omega
        · have step := hcolA R C u v hR0 hC0 huR hvC hu0 hv0
          have hce := Finset.card_erase_of_mem hvC
          have := ih (k - 1) (by omega) R (C.erase v) H (by omega) hR0
            (Finset.mem_erase.mpr ⟨fun e => hv0 e.symm, hC0⟩) hR2 (by omega)
            (fun h' hh' => ⟨(hH h' hh').1, (hH h' hh').2.1,
              Finset.mem_erase.mpr ⟨fun e => hmatch ⟨h', hh', e⟩, (hH h' hh').2.2⟩⟩)
          omega
      · have hH1 : H.card ≤ 1 := by
          have hsub : H.image c ⊆ C.erase (c 0) := by
            intro x hx
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_erase.mpr ⟨fun e => (hH h hh).1 (hc e), (hH h hh).2.2⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hc, Finset.card_erase_of_mem hC0] at h1
          omega
        by_cases hR3 : 3 ≤ R.card
        · have hpos : 0 < ((R.erase (r 0)) \ H.image r).card := by
            have h1 := Finset.le_card_sdiff (H.image r) (R.erase (r 0))
            have h2 : (H.image r).card ≤ H.card := Finset.card_image_le
            rw [Finset.card_erase_of_mem hR0] at h1
            omega
          obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
          obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu'
          obtain ⟨hu'0, hu'R⟩ := Finset.mem_erase.mp hu1
          have step := hrowA R C u' v hR0 hC0 hu'R hvC hu'0 hv0
          have hre := Finset.card_erase_of_mem hu'R
          have := ih (k - 1) (by omega) (R.erase u') C H (by omega)
            (Finset.mem_erase.mpr ⟨fun e => hu'0 e.symm, hR0⟩) hC0 (by omega) hC2
            (fun h' hh' => ⟨(hH h' hh').1,
              Finset.mem_erase.mpr ⟨fun e => hu2 (Finset.mem_image.mpr ⟨h', hh', e⟩), (hH h' hh').2.1⟩,
              (hH h' hh').2.2⟩)
          omega
        · have := hbase R C H u v hR0 hC0 huR hvC hu0 hv0 hH
          omega
  have hfin := main _ Finset.univ Finset.univ (Finset.univ.erase 0) rfl (Finset.mem_univ _) (Finset.mem_univ _)
    (by simpa using hn2) (by simpa using hm2)
    (fun h hh => ⟨(Finset.mem_erase.mp hh).1, Finset.mem_univ _, Finset.mem_univ _⟩)
  have hT := Tset_card (n + m) gs.length val (dom (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin m)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hfin
  simp only [Finset.card_univ, Fintype.card_fin] at hfin
  omega

theorem other (n : ℕ) (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, b ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩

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

def orGates {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) : List Gate :=
  List.ofFn (fun h : Fin (p + 1) => (⟨GateOp.or, [(r h).val, n + (c h).val]⟩ : Gate))

theorem orGates_len {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) :
    (orGates r c).length = p + 1 := by
  simp [orGates]

theorem orGates_tap {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (gs0 : List Gate)
    (i : Fin n) (j : Fin m) (h : Fin (p + 1)) :
    (W (gs0 ++ orGates r c) (PEqualNP.Represents.oneEach i j)).getD (n + m + gs0.length + h.val) false =
      decide (i = r h ∨ j = c h) := by
  have hk : h.val < (orGates r c).length := by rw [orGates_len]; exact h.isLt
  have hb := W_block gs0 (orGates r c) (PEqualNP.Represents.oneEach i j) h.val hk
  have hg : (orGates r c)[h.val]'hk = (⟨GateOp.or, [(r h).val, n + (c h).val]⟩ : Gate) := by
    simp only [orGates, List.getElem_ofFn, Fin.eta]
  rw [oneEach_len, hg] at hb
  rw [hb]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id, Bool.or_false]
  have hi := i.isLt
  have hj := j.isLt
  have hrh := (r h).isLt
  have hch := (c h).isLt
  rw [W_input _ _ _ (by rw [oneEach_len]; omega), W_input _ _ _ (by rw [oneEach_len]; omega)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, oneEach_getD, oneEach_getD, decide_eq_true_iff]
  constructor
  · rintro ((h1 | h1) | (h1 | h1))
    · exact Or.inl (Fin.ext h1.symm)
    · omega
    · omega
    · exact Or.inr (Fin.ext (by omega))
  · rintro (h1 | h1)
    · exact Or.inl (Or.inl (by rw [h1]))
    · exact Or.inr (Or.inr (by rw [h1]))

theorem orGates_mem {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (g : Gate)
    (hg : g ∈ orGates r c) : g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hg
  simp

def G1 {n : ℕ} (a : Fin n) : Finset ℕ := (Finset.univ.erase a).image Fin.val

def G2 {m : ℕ} (n : ℕ) (b : Fin m) : Finset ℕ := (Finset.univ.erase b).image (fun j : Fin m => n + j.val)

theorem G1_card {n : ℕ} (a : Fin n) : (G1 a).card = n - 1 := by
  unfold G1
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem G2_card {m : ℕ} (n : ℕ) (b : Fin m) : (G2 n b).card = m - 1 := by
  unfold G2
  rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using h)),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem G1_mem {n : ℕ} (a : Fin n) (k : ℕ) : k ∈ G1 a ↔ ∃ i : Fin n, i ≠ a ∧ i.val = k := by
  simp [G1]

theorem G2_mem {m : ℕ} (n : ℕ) (b : Fin m) (k : ℕ) : k ∈ G2 n b ↔ ∃ j : Fin m, j ≠ b ∧ n + j.val = k := by
  simp [G2]

theorem ub1 (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (gs : List Gate) (o : ℕ) (out : Fin (p + 1) → ℕ), gs.length = n + m + p - 2 ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      o < n + m + gs.length ∧
      (∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = !decide (i = r 0 ∨ j = c 0)) ∧
      ∀ h, out h < n + m + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j)).getD (out h) false = decide (i = r h ∨ j = c h) := by
  have hc1 := G1_card (r 0)
  have hc2 := G2_card n (c 0)
  obtain ⟨gs0, hl0, hm0, o, ho, hvo⟩ := andor (n + m) (G1 (r 0)) (G2 n (c 0))
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (fun k hk => by obtain ⟨i, _, rfl⟩ := (G1_mem _ _).mp hk; have := i.isLt; omega)
    (fun k hk => by obtain ⟨j, _, rfl⟩ := (G2_mem _ _ _).mp hk; have := j.isLt; omega)
  refine ⟨gs0 ++ orGates r c, o, fun h => n + m + gs0.length + h.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, orGates_len]; omega
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hm0 g h
    · exact ⟨Or.inr (orGates_mem r c g h).1, (orGates_mem r c g h).2⟩
  · rw [List.length_append]; omega
  · intro i j
    rw [W_stable gs0 _ _ o (by rw [oneEach_len]; exact ho), hvo _ (oneEach_len i j)]
    have e1 : (∃ k ∈ G1 (r 0), (PEqualNP.Represents.oneEach i j).getD k false = true) ↔ i ≠ r 0 := by
      constructor
      · rintro ⟨k, hk, hl⟩
        obtain ⟨a, ha, rfl⟩ := (G1_mem _ _).mp hk
        rcases (oneEach_getD i j _).mp hl with h | h
        · rw [← Fin.ext h]; exact ha
        · have := a.isLt; omega
      · intro h
        exact ⟨i.val, (G1_mem _ _).mpr ⟨i, h, rfl⟩, (oneEach_getD i j _).mpr (Or.inl rfl)⟩
    have e2 : (∃ k ∈ G2 n (c 0), (PEqualNP.Represents.oneEach i j).getD k false = true) ↔ j ≠ c 0 := by
      constructor
      · rintro ⟨k, hk, hl⟩
        obtain ⟨a, ha, rfl⟩ := (G2_mem _ _ _).mp hk
        rcases (oneEach_getD i j _).mp hl with h | h
        · have := i.isLt; omega
        · rw [← Fin.ext (Nat.add_left_cancel h)]; exact ha
      · intro h
        exact ⟨n + j.val, (G2_mem _ _ _).mpr ⟨j, h, rfl⟩, (oneEach_getD i j _).mpr (Or.inr rfl)⟩
    simp only [e1, e2]
    by_cases hi : i = r 0 <;> by_cases hj : j = c 0 <;> simp [hi, hj]
  · intro h
    refine ⟨?_, fun i j => orGates_tap r c gs0 i j h⟩
    show n + m + gs0.length + h.val < n + m + (gs0 ++ orGates r c).length
    rw [List.length_append, orGates_len]; have := h.isLt; omega

theorem ub2 (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) :
    ∃ (gs : List Gate) (o : ℕ) (out : Fin (p + 1) → ℕ), gs.length = p + 2 ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) ∧
      o < n + m + gs.length ∧
      (∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD o false = !decide (i = r 0 ∨ j = c 0)) ∧
      ∀ h, out h < n + m + gs.length ∧ ∀ i j,
        (W gs (PEqualNP.Represents.oneEach i j)).getD (out h) false = decide (i = r h ∨ j = c h) := by
  have htap : ∀ (h : Fin (p + 1)) (i : Fin n) (j : Fin m),
      (W (orGates r c) (PEqualNP.Represents.oneEach i j)).getD (n + m + h.val) false = decide (i = r h ∨ j = c h) := by
    intro h i j
    have := orGates_tap r c [] i j h
    simpa using this
  refine ⟨orGates r c ++ [⟨GateOp.not, [n + m]⟩], n + m + (p + 1), fun h => n + m + h.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, orGates_len]; rfl
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact ⟨Or.inr (Or.inl (orGates_mem r c g h).1), (orGates_mem r c g h).2⟩
    · rw [List.mem_singleton] at h; subst h; simp
  · rw [List.length_append, orGates_len]
    simp
  · intro i j
    rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, oneEach_len, orGates_len])]
    have e0 : n + m + (p + 1) - (W (orGates r c) (PEqualNP.Represents.oneEach i j)).length = 0 := by
      rw [W_length, oneEach_len, orGates_len]; omega
    rw [e0, List.getD_cons_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
    have := htap 0 i j
    simp only [Fin.val_zero, Nat.add_zero] at this
    rw [this]
  · intro h
    refine ⟨?_, fun i j => ?_⟩
    · show n + m + h.val < n + m + (orGates r c ++ [(⟨GateOp.not, [n + m]⟩ : Gate)]).length
      rw [List.length_append, orGates_len]; have := h.isLt; simp only [List.length_singleton]; omega
    show (W (orGates r c ++ [(⟨GateOp.not, [n + m]⟩ : Gate)]) (PEqualNP.Represents.oneEach i j)).getD (n + m + h.val) false = _
    rw [W_stable _ _ _ _ (by rw [oneEach_len, orGates_len]; have := h.isLt; omega)]
    exact htap h i j

theorem notfloor (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m)
    (hr : Function.Injective r) (hc : Function.Injective c) (gs : List Gate)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (wN : ℕ) (hwN : wN < n + m + gs.length)
    (vN : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j)).getD wN false = !decide (i = r 0 ∨ j = c 0))
    (wP : Fin (p + 1) → ℕ) (hwP : ∀ h, wP h < n + m + gs.length)
    (vP : ∀ h i j, (W gs (PEqualNP.Represents.oneEach i j)).getD (wP h) false = decide (i = r h ∨ j = c h)) :
    p + 2 ≤ gs.length := by
  have hpin : ∀ (i : Fin n) (j : Fin m) (y : ℕ), y < n + m →
      ((W gs (PEqualNP.Represents.oneEach i j)).getD y false = true ↔ y = i.val ∨ y = n + j.val) := by
    intro i j y hy
    rw [W_input gs _ y (by rw [oneEach_len]; exact hy)]
    exact oneEach_getD _ _ _
  have hPge : ∀ h, n + m ≤ wP h := by
    intro h
    by_contra hlt
    obtain ⟨u, hu⟩ := other n hn2 (r h)
    obtain ⟨v, hv⟩ := other m hm2 (c h)
    have h1 := (hpin (r h) v (wP h) (by omega)).mp (by rw [vP]; simp)
    have h2 := (hpin u (c h) (wP h) (by omega)).mp (by rw [vP]; simp)
    have : u.val ≠ (r h).val := fun e => hu (Fin.ext e)
    have : v.val ≠ (c h).val := fun e => hv (Fin.ext e)
    have := (r h).isLt
    have := u.isLt
    omega
  have hNge : n + m ≤ wN := by
    by_contra hlt
    obtain ⟨u, hu⟩ := other n hn2 (r 0)
    obtain ⟨v, hv⟩ := other m hm2 (c 0)
    have h1 := (hpin u v wN (by omega)).mp (by rw [vN]; simp [hu, hv])
    have h2 : ¬ (wN = u.val ∨ wN = n + (c 0).val) := fun hh => by
      have := (hpin u (c 0) wN (by omega)).mpr hh
      rw [vN] at this
      simp at this
    have h3 : ¬ (wN = (r 0).val ∨ wN = n + v.val) := fun hh => by
      have := (hpin (r 0) v wN (by omega)).mpr hh
      rw [vN] at this
      simp at this
    omega
  have hinj : Function.Injective wP := by
    intro h1 h2 e
    have h3 := vP h2 (r h1) (c h1)
    rw [← e, vP] at h3
    have h4 : decide (r h1 = r h2 ∨ c h1 = c h2) = true := by rw [← h3]; simp
    rcases of_decide_eq_true h4 with h5 | h5
    · exact hr h5
    · exact hc h5
  have hnot : wN ∉ (Finset.univ : Finset (Fin (p + 1))).image wP := by
    intro hmem
    obtain ⟨h, _, e⟩ := Finset.mem_image.mp hmem
    have h3 := vN (r h) (c 0)
    rw [← e, vP] at h3
    simp at h3
  have hsub : insert wN ((Finset.univ : Finset (Fin (p + 1))).image wP) ⊆ Finset.Ico (n + m) (n + m + gs.length) := by
    intro w hw
    rw [Finset.mem_Ico]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hNge, hwN⟩
    · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨hPge h, hwP h⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Nat.card_Ico] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem seed_getD {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (i : Fin n) (j : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h))).getD k false = true ↔
      k = i.val ∨ k = n + j.val ∨ ∃ h : Fin (p + 1), k = n + m + h.val ∧ (i = r h ∨ j = c h) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hk : k < n + m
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
    by_cases h2 : k - (n + m) < p + 1
    · simp only [h2, ↓reduceDIte, Option.getD_some]
      rw [decide_eq_true_iff]
      constructor
      · intro hh
        exact Or.inr (Or.inr ⟨⟨k - (n + m), h2⟩, by simp; omega, hh⟩)
      · rintro (h | h | ⟨h, hh, hlit⟩)
        · omega
        · omega
        · have e : h = ⟨k - (n + m), h2⟩ := Fin.ext (by simp; omega)
          rw [← e]; exact hlit
    · simp only [h2, ↓reduceDIte]
      constructor
      · intro hh; simp at hh
      · rintro (h | h | ⟨h, hh, _⟩)
        · omega
        · omega
        · have := h.isLt; omega

theorem seed_len {p n m : ℕ} (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (i : Fin n) (j : Fin m) :
    (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h))).length =
      n + m + (p + 1) := by
  rw [List.length_append, oneEach_len, List.length_ofFn]

theorem ub3 (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m) (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) :
    ∃ (gs : List Gate) (o : ℕ), gs.length = n + m - 3 ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      o < n + m + (p + 1) + gs.length ∧
      ∀ i j, (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h)))).getD o false
        = !decide (i = r 0 ∨ j = c 0) := by
  have hc1 := G1_card (r 0)
  have hc2 := G2_card n (c 0)
  obtain ⟨gs0, hl0, hm0, o, ho, hvo⟩ := andor (n + m + (p + 1)) (G1 (r 0)) (G2 n (c 0))
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (fun k hk => by obtain ⟨i, _, rfl⟩ := (G1_mem _ _).mp hk; have := i.isLt; omega)
    (fun k hk => by obtain ⟨j, _, rfl⟩ := (G2_mem _ _ _).mp hk; have := j.isLt; omega)
  refine ⟨gs0, o, by omega, hm0, ho, ?_⟩
  intro i j
  rw [hvo _ (seed_len r c i j)]
  have e1 : (∃ k ∈ G1 (r 0), (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h))).getD k false = true) ↔ i ≠ r 0 := by
    constructor
    · rintro ⟨k, hk, hl⟩
      obtain ⟨a, ha, rfl⟩ := (G1_mem _ _).mp hk
      have := a.isLt
      rcases (seed_getD r c i j _).mp hl with h | h | ⟨h, hh, _⟩
      · rw [← Fin.ext h]; exact ha
      · omega
      · omega
    · intro h
      exact ⟨i.val, (G1_mem _ _).mpr ⟨i, h, rfl⟩, (seed_getD r c i j _).mpr (Or.inl rfl)⟩
  have e2 : (∃ k ∈ G2 n (c 0), (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h))).getD k false = true) ↔ j ≠ c 0 := by
    constructor
    · rintro ⟨k, hk, hl⟩
      obtain ⟨a, ha, rfl⟩ := (G2_mem _ _ _).mp hk
      have := a.isLt
      have := i.isLt
      rcases (seed_getD r c i j _).mp hl with h | h | ⟨h, hh, _⟩
      · omega
      · rw [← Fin.ext (Nat.add_left_cancel h)]; exact ha
      · omega
    · intro h
      exact ⟨n + j.val, (G2_mem _ _ _).mpr ⟨j, h, rfl⟩, (seed_getD r c i j _).mpr (Or.inr (Or.inl rfl))⟩
  simp only [e1, e2]
  by_cases hi : i = r 0 <;> by_cases hj : j = c 0 <;> simp [hi, hj]

theorem seedfloor (p n m : ℕ) (r : Fin (p + 1) → Fin n) (c : Fin (p + 1) → Fin m)
    (hr : Function.Injective r) (hc : Function.Injective c) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) (o : ℕ) (ho : o < n + m + (p + 1) + gs.length)
    (vo : ∀ i j, (W gs (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h)))).getD o false
        = !decide (i = r 0 ∨ j = c 0)) :
    n + m ≤ gs.length + 3 := by
  obtain ⟨S, hSN, hScard, hdep, _⟩ := trace (n + m + (p + 1)) gs hm {o} (by simpa using ho)
  have core : ∀ (i i' : Fin n) (j j' : Fin m) (z : ℕ), z ∉ S → i ≠ r 0 → j ≠ c 0 → (i' = r 0 ∨ j' = c 0) →
      (∀ k, k ≠ z →
        (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h))).getD k false = true →
        (PEqualNP.Represents.oneEach i' j' ++ List.ofFn (fun h : Fin (p + 1) => decide (i' = r h ∨ j' = c h))).getD k false = true) →
      False := by
    intro i i' j j' z hz hi hj hij hle
    obtain ⟨xa, hxa⟩ : ∃ xa, xa = PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h : Fin (p + 1) => decide (i = r h ∨ j = c h)) := ⟨_, rfl⟩
    obtain ⟨xb, hxb⟩ : ∃ xb, xb = PEqualNP.Represents.oneEach i' j' ++ List.ofFn (fun h : Fin (p + 1) => decide (i' = r h ∨ j' = c h)) := ⟨_, rfl⟩
    rw [← hxa, ← hxb] at hle
    have hla : xa.length = n + m + (p + 1) := by rw [hxa]; exact seed_len r c i j
    have hlb : xb.length = n + m + (p + 1) := by rw [hxb]; exact seed_len r c i' j'
    obtain ⟨y, hy⟩ : ∃ y, y = List.ofFn (fun k : Fin (n + m + (p + 1)) =>
        if k.val ∈ S then xa.getD k.val false else xb.getD k.val false) := ⟨_, rfl⟩
    have hly : y.length = n + m + (p + 1) := by rw [hy, List.length_ofFn]
    have hyv : ∀ k, y.getD k false = if k < n + m + (p + 1) then
        (if k ∈ S then xa.getD k false else xb.getD k false) else false := by
      intro k
      rw [hy, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      by_cases hk : k < n + m + (p + 1)
      · simp only [hk, ↓reduceDIte, ↓reduceIte, Option.getD_some]
      · simp only [hk, ↓reduceDIte, ↓reduceIte, Option.getD_none]
    have h1 : (W gs y).getD o false = (W gs xa).getD o false := by
      refine hdep o (Finset.mem_singleton_self o) y xa hly hla ?_
      intro k hk
      rw [hyv k]
      simp only [hSN k hk, hk, ↓reduceIte]
    have h2 : (W gs xa).getD o false = true := by
      rw [hxa, vo]; simp [hi, hj]
    have h3 : (W gs xb).getD o false = false := by
      rw [hxb, vo]
      rcases hij with h | h <;> simp [h]
    have h4 := mono gs (fun g hg => (hm g hg).1) y xb (by rw [hly, hlb]) (by
      intro k hk
      rw [hyv k] at hk
      by_cases hkN : k < n + m + (p + 1)
      · simp only [hkN, ↓reduceIte] at hk
        by_cases hkS : k ∈ S
        · simp only [hkS, ↓reduceIte] at hk
          exact hle k (fun e => hz (e ▸ hkS)) hk
        · simp only [hkS, ↓reduceIte] at hk
          exact hk
      · simp [hkN] at hk) o (by rw [h1, h2])
    rw [h3] at h4
    exact absurd h4 (by simp)
  have hrow : ∀ i : Fin n, i ≠ r 0 → i.val ∈ S := by
    intro i hi
    by_contra hnot
    have hex : ∃ j : Fin m, j ≠ c 0 ∧ ∀ h, r h = i → c h = j := by
      by_cases he : ∃ h, r h = i
      · obtain ⟨h, hh⟩ := he
        refine ⟨c h, fun e => hi (by rw [← hh, hc e]), fun h' hh' => by rw [hr (hh'.trans hh.symm)]⟩
      · obtain ⟨j, hj⟩ := other m hm2 (c 0)
        exact ⟨j, hj, fun h hh => absurd ⟨h, hh⟩ he⟩
    obtain ⟨j, hj, hjj⟩ := hex
    refine core i (r 0) j j i.val hnot hi hj (Or.inl rfl) ?_
    intro k hk hlit
    rcases (seed_getD r c i j k).mp hlit with h | h | ⟨h, hh, hl⟩
    · exact absurd h hk
    · exact (seed_getD r c (r 0) j k).mpr (Or.inr (Or.inl h))
    · refine (seed_getD r c (r 0) j k).mpr (Or.inr (Or.inr ⟨h, hh, Or.inr ?_⟩))
      rcases hl with hl | hl
      · exact (hjj h hl.symm).symm
      · exact hl
  have hcol : ∀ j : Fin m, j ≠ c 0 → n + j.val ∈ S := by
    intro j hj
    by_contra hnot
    have hex : ∃ i : Fin n, i ≠ r 0 ∧ ∀ h, c h = j → r h = i := by
      by_cases he : ∃ h, c h = j
      · obtain ⟨h, hh⟩ := he
        refine ⟨r h, fun e => hj (by rw [← hh, hr e]), fun h' hh' => by rw [hc (hh'.trans hh.symm)]⟩
      · obtain ⟨i, hi⟩ := other n hn2 (r 0)
        exact ⟨i, hi, fun h hh => absurd ⟨h, hh⟩ he⟩
    obtain ⟨i, hi, hii⟩ := hex
    refine core i i j (c 0) (n + j.val) hnot hi hj (Or.inr rfl) ?_
    intro k hk hlit
    rcases (seed_getD r c i j k).mp hlit with h | h | ⟨h, hh, hl⟩
    · exact (seed_getD r c i (c 0) k).mpr (Or.inl h)
    · exact absurd h hk
    · refine (seed_getD r c i (c 0) k).mpr (Or.inr (Or.inr ⟨h, hh, Or.inl ?_⟩))
      rcases hl with hl | hl
      · exact hl
      · exact (hii h hl.symm).symm
  have hsub : G1 (r 0) ∪ G2 n (c 0) ⊆ S := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · obtain ⟨i, hi, rfl⟩ := (G1_mem _ _).mp h
      exact hrow i hi
    · obtain ⟨j, hj, rfl⟩ := (G2_mem _ _ _).mp h
      exact hcol j hj
  have hdis : Disjoint (G1 (r 0)) (G2 n (c 0)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    obtain ⟨i, _, rfl⟩ := (G1_mem _ _).mp h1
    obtain ⟨j, _, hjk⟩ := (G2_mem _ _ _).mp h2
    have := i.isLt
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, G1_card, G2_card] at hcard
  rw [Finset.card_singleton] at hScard
  omega

end PEqualNP.Outside.L_meta_60931

theorem PEqualNP.Outside.L_meta_60931 :
∀ (p n m s : ℕ) (r : Fin (p+1) → Fin n) (c : Fin (p+1) → Fin m),
  2 ≤ n → 2 ≤ m → Function.Injective r → Function.Injective c →
  let P := fun (h : Fin (p+1)) (i : Fin n) (j : Fin m) => decide (i = r h ∨ j = c h)
  let fits := fun (basis : PEqualNP.CircuitLowerBounds.Circuit → Prop) =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (p+1) → ℕ),
      basis C ∧ C.size ≤ s ∧ C.output < n + m + C.size ∧
      PEqualNP.Represents.Represents (fun i j => !(P 0 i j)) C ∧
      ∀ h, out h < n + m + C.size ∧ PEqualNP.Represents.Represents (P h) ⟨C.gates, out h⟩
  let seeded := ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ C.output < n + m + (p+1) + C.size ∧
    ∀ i j, C.eval (PEqualNP.Represents.oneEach i j ++ List.ofFn (fun h => P h i j)) = !(P 0 i j)
  (fits PEqualNP.MetaComplexity.Monotone2 ↔ n + m + p - 2 ≤ s) ∧
  (fits PEqualNP.MetaComplexity.FanInTwo ↔ p + 2 ≤ s) ∧ (seeded ↔ n + m - 3 ≤ s) := by
  intro p n m s r c hn hm hr hc
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, out, hM, hsz, ho, hA, hout⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have hfl := PEqualNP.Outside.L_meta_60931.floor p n m r c hr hc C.gates hmono hn hm C.output ho
      (fun i j => hA i j) out (fun h => (hout h).1) (fun h i j => (hout h).2 i j)
    have hsz' : C.gates.length ≤ s := hsz
    omega
  · intro hs
    obtain ⟨gs, o, out, hl, hmo, ho, hvo, hout⟩ := PEqualNP.Outside.L_meta_60931.ub1 p n m r c hn hm
    refine ⟨⟨gs, o⟩, out, ?_, ?_, ho, hvo, fun h => ⟨(hout h).1, (hout h).2⟩⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      omega
  · rintro ⟨C, out, hM, hsz, ho, hA, hout⟩
    have hfl := PEqualNP.Outside.L_meta_60931.notfloor p n m r c hr hc C.gates hn hm C.output ho
      (fun i j => hA i j) out (fun h => (hout h).1) (fun h i j => (hout h).2 i j)
    have hsz' : C.gates.length ≤ s := hsz
    omega
  · intro hs
    obtain ⟨gs, o, out, hl, hmo, ho, hvo, hout⟩ := PEqualNP.Outside.L_meta_60931.ub2 p n m r c
    refine ⟨⟨gs, o⟩, out, ?_, ?_, ho, hvo, fun h => ⟨(hout h).1, (hout h).2⟩⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      omega
  · rintro ⟨C, hM, hsz, ho, hv⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have hfl := PEqualNP.Outside.L_meta_60931.seedfloor p n m r c hr hc C.gates hmono hn hm C.output ho
      (fun i j => hv i j)
    have hsz' : C.gates.length ≤ s := hsz
    omega
  · intro hs
    obtain ⟨gs, o, hl, hmo, ho, hvo⟩ := PEqualNP.Outside.L_meta_60931.ub3 p n m r c hn hm
    refine ⟨⟨gs, o⟩, ?_, ?_, ho, hvo⟩
    · intro g hg
      have := hmo g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      omega
