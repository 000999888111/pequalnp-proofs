import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60928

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

def lit (N : ℕ) (P : ℕ → Bool) : List Bool := (List.range N).map P

theorem lit_len (N : ℕ) (P : ℕ → Bool) : (lit N P).length = N := by simp [lit]

theorem lit_getD (N : ℕ) (P : ℕ → Bool) (i : ℕ) :
    (lit N P).getD i false = true ↔ i < N ∧ P i = true := by
  by_cases hi : i < N
  · simp [lit, List.getD_eq_getElem?_getD, hi]
  · simp [lit, List.getD_eq_getElem?_getD, hi]

theorem pin_surj {n m : ℕ} (i : ℕ) (hi : i < n + m) : ∃ z : Fin n ⊕ Fin m, pinIdx z = i := by
  by_cases h : i < n
  · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨i - n, by omega⟩, by simp only [pinIdx]; omega⟩

theorem only_if {n m k : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
    (Wt : Fin k → Fin n → Fin m → Bool) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hsz : gs.length ≤ n + m - 2) (o ng : ℕ) (out : Fin k → ℕ)
    (ho : o < n + m + gs.length) (hng : ng < n + m + gs.length)
    (hA : ∀ u v, (W gs (PEqualNP.Represents.oneEach u v)).getD o false = rectT S T u v)
    (hN : ∀ u v, (W gs (PEqualNP.Represents.oneEach u v)).getD ng false = !(rectT S T u v))
    (hout : ∀ h, out h < n + m + gs.length ∧
      ∀ u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false = Wt h u v) :
    ∃ L : Finset (Finset (Fin n ⊕ Fin m)),
      (∀ F ∈ L, F.Nonempty ∧ (F ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨
        F ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨
        F ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ))) ∧
      (∀ F ∈ L, ∀ G ∈ L, Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) ∧
      ∀ h, Wt h = rectT S T ∨ ∃ F ∈ L, Wt h = stripeT F := by
  classical
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨u0, hu0'⟩ := hSc
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨v0, hv0'⟩ := hTc
  have hu0 : u0 ∉ S := Finset.mem_compl.mp hu0'
  have hv0 : v0 ∉ T := Finset.mem_compl.mp hv0'
  have hmo : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := fun g hg => (hm g hg).1
  have hone : o ≠ ng := by
    intro e
    have h1 := hA s0 t0
    have h2 := hN s0 t0
    rw [← e, h1] at h2
    simp [rectT, hs0, ht0] at h2
  obtain ⟨Sp, hSpN, hSpc, hdep, hstr⟩ := trace (n + m) gs hm {o, ng} (by
    intro f hf
    rcases Finset.mem_insert.mp hf with e | e
    · rw [e]; exact ho
    · rw [Finset.mem_singleton.mp e]; exact hng)
  have hc2 : ({o, ng} : Finset ℕ).card = 2 := Finset.card_pair hone
  have hrS : ∀ u : Fin n, rectT S T u t0 = decide (u ∈ S) := by
    intro u; simp [rectT, ht0]
  have hcS : ∀ v : Fin m, rectT S T s0 v = decide (v ∈ T) := by
    intro v; simp [rectT, hs0]
  have push : ∀ a, a ∉ Sp → ∀ (u u' : Fin n) (v v' : Fin m), (u.val = a ∨ u = u') →
      (n + v.val = a ∨ v = v') → ∀ f ∈ ({o, ng} : Finset ℕ),
      (W gs (PEqualNP.Represents.oneEach u v)).getD f false = true →
      (W gs (PEqualNP.Represents.oneEach u' v')).getD f false = true := by
    intro a ha u u' v v' hu hv f hf hx
    have hz := mono gs hmo (PEqualNP.Represents.oneEach u v)
      (lit (n + m) (fun j => decide (j = a) || (PEqualNP.Represents.oneEach u' v').getD j false))
      (by rw [oneEach_len, lit_len]) (by
        intro i hi
        rw [lit_getD]
        have hin : i < n + m := by
          rcases (oneEach_getD u v i).mp hi with e | e
          · have := u.isLt; omega
          · have := v.isLt; omega
        refine ⟨hin, ?_⟩
        rw [Bool.or_eq_true, decide_eq_true_eq]
        rcases (oneEach_getD u v i).mp hi with e | e
        · rcases hu with h | h
          · left; omega
          · right; rw [oneEach_getD]; left; rw [e, h]
        · rcases hv with h | h
          · left; omega
          · right; rw [oneEach_getD]; right; rw [e, h]) f hx
    rw [← hdep f hf (lit (n + m) (fun j => decide (j = a) || (PEqualNP.Represents.oneEach u' v').getD j false))
      (PEqualNP.Represents.oneEach u' v') (lit_len _ _) (oneEach_len u' v') (by
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [lit_getD]
      have hia : i ≠ a := fun e => ha (e ▸ hi)
      constructor
      · rintro ⟨_, h⟩
        rw [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact absurd h hia
        · exact h
      · intro h
        exact ⟨hSpN i hi, by rw [h]; simp⟩)]
    exact hz
  have hcov : ∀ i, i < n + m → i ∈ Sp := by
    intro i hi
    by_contra hni
    by_cases hin : i < n
    · by_cases hu : (⟨i, hin⟩ : Fin n) ∈ S
      · have h1 := push i hni ⟨i, hin⟩ u0 t0 t0 (Or.inl rfl) (Or.inr rfl) o (by simp)
          (by rw [hA, hrS]; simpa using hu)
        rw [hA, hrS] at h1
        simp [hu0] at h1
      · have h1 := push i hni ⟨i, hin⟩ s0 t0 t0 (Or.inl rfl) (Or.inr rfl) ng (by simp)
          (by rw [hN, hrS]; simpa using hu)
        rw [hN, hrS] at h1
        simp [hs0] at h1
    · have hv' : i - n < m := by omega
      by_cases hv : (⟨i - n, hv'⟩ : Fin m) ∈ T
      · have h1 := push i hni s0 s0 ⟨i - n, hv'⟩ v0 (Or.inr rfl) (Or.inl (by simp; omega)) o (by simp)
          (by rw [hA, hcS]; simpa using hv)
        rw [hA, hcS] at h1
        simp [hv0] at h1
      · have h1 := push i hni s0 s0 ⟨i - n, hv'⟩ t0 (Or.inr rfl) (Or.inl (by simp; omega)) ng (by simp)
          (by rw [hN, hcS]; simpa using hv)
        rw [hN, hcS] at h1
        simp [ht0] at h1
  have hcard : n + m ≤ Sp.card := by
    have : Finset.range (n + m) ⊆ Sp := fun i hi => hcov i (Finset.mem_range.mp hi)
    simpa using Finset.card_le_card this
  have hn1 := s0.isLt
  have hm1 := t0.isLt
  obtain ⟨D, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hstr (by omega) hcov
  have hDN : ∀ w, w < n + m + gs.length → ∀ i ∈ D w, i < n + m := by
    intro w hw i hi
    obtain ⟨f, hf, hsub⟩ := d4 w hw
    exact hSpN i (d3 f hf (hsub hi))
  have hdis : Disjoint (D o) (D ng) := d5 o (by simp) ng (by simp) hone
  have hpart : ∀ i, i < n + m → i ∈ D o ∨ i ∈ D ng := by
    intro i hi
    obtain ⟨f, hf, hsub⟩ := d4 i (by omega)
    rw [d1 i hi] at hsub
    have hif : i ∈ D f := hsub (Finset.mem_singleton_self i)
    rcases Finset.mem_insert.mp hf with e | e
    · left; rw [← e]; exact hif
    · right; rw [← Finset.mem_singleton.mp e]; exact hif
  have agree : ∀ w, w < n + m + gs.length → ∀ (u u' : Fin n) (v v' : Fin m),
      (u = u' ∨ (u.val ∉ D w ∧ u'.val ∉ D w)) → (v = v' ∨ (n + v.val ∉ D w ∧ n + v'.val ∉ D w)) →
      (W gs (PEqualNP.Represents.oneEach u v)).getD w false
        = (W gs (PEqualNP.Represents.oneEach u' v')).getD w false := by
    intro w hw u u' v v' hu hv
    apply d7 w hw _ _ (oneEach_len u v) (oneEach_len u' v')
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [oneEach_getD, oneEach_getD]
    constructor
    · rintro (e | e)
      · rcases hu with h | h
        · left; rw [e, h]
        · exact absurd (e ▸ hi) h.1
      · rcases hv with h | h
        · right; rw [e, h]
        · exact absurd (e ▸ hi) h.1
    · rintro (e | e)
      · rcases hu with h | h
        · left; rw [e, h]
        · exact absurd (e ▸ hi) h.2
      · rcases hv with h | h
        · right; rw [e, h]
        · exact absurd (e ▸ hi) h.2
  have dead : ∀ w, w < n + m + gs.length → ∀ (u : Fin n) (v : Fin m), u.val ∉ D w → n + v.val ∉ D w →
      (W gs (PEqualNP.Represents.oneEach u v)).getD w false = false := by
    intro w hw u v hu hv
    apply d8 w hw _ (oneEach_len u v)
    intro i hi
    by_contra hne
    have ht : (PEqualNP.Represents.oneEach u v).getD i false = true := by simpa using hne
    rcases (oneEach_getD u v i).mp ht with e | e
    · exact hu (e ▸ hi)
    · exact hv (e ▸ hi)
  have hON : ∀ i, i ∈ D o → i ∉ D ng := fun i h => Finset.disjoint_left.mp hdis h
  have hNO : ∀ i, i ∈ D ng → i ∉ D o := fun i h h' => hON i h' h
  have bothO : ∀ (u : Fin n) (v : Fin m), u.val ∈ D o → n + v.val ∈ D o → rectT S T u v = true := by
    intro u v hu hv
    have h1 := dead ng hng u v (hON _ hu) (hON _ hv)
    rw [hN] at h1
    simpa using h1
  have bothN : ∀ (u : Fin n) (v : Fin m), u.val ∈ D ng → n + v.val ∈ D ng → rectT S T u v = false := by
    intro u v hu hv
    have h1 := dead o ho u v (hNO _ hu) (hNO _ hv)
    rw [hA] at h1
    exact h1
  have hrowlt : ∀ u : Fin n, u.val < n + m := fun u => by have := u.isLt; omega
  have hcollt : ∀ v : Fin m, n + v.val < n + m := fun v => by have := v.isLt; omega
  have rowsplit : ∀ s ∈ S, ∀ u, u ∉ S → ¬ (s.val ∈ D o ∧ u.val ∈ D o) ∧ ¬ (s.val ∈ D ng ∧ u.val ∈ D ng) := by
    intro s hs u hu
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := agree ng hng s u t0 t0 (Or.inr ⟨hON _ h1, hON _ h2⟩) (Or.inl rfl)
      rw [hN, hN, hrS, hrS] at h3
      simp [hs, hu] at h3
    · rintro ⟨h1, h2⟩
      have h3 := agree o ho s u t0 t0 (Or.inr ⟨hNO _ h1, hNO _ h2⟩) (Or.inl rfl)
      rw [hA, hA, hrS, hrS] at h3
      simp [hs, hu] at h3
  have colsplit : ∀ t ∈ T, ∀ v, v ∉ T → ¬ (n + t.val ∈ D o ∧ n + v.val ∈ D o) ∧ ¬ (n + t.val ∈ D ng ∧ n + v.val ∈ D ng) := by
    intro t ht v hv
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := agree ng hng s0 s0 t v (Or.inl rfl) (Or.inr ⟨hON _ h1, hON _ h2⟩)
      rw [hN, hN, hcS, hcS] at h3
      simp [ht, hv] at h3
    · rintro ⟨h1, h2⟩
      have h3 := agree o ho s0 s0 t v (Or.inl rfl) (Or.inr ⟨hNO _ h1, hNO _ h2⟩)
      rw [hA, hA, hcS, hcS] at h3
      simp [ht, hv] at h3
  have hSo : ∀ s ∈ S, s.val ∈ D o := by
    intro s hs
    by_contra hns
    have hsN : s.val ∈ D ng := (hpart _ (hrowlt s)).resolve_left hns
    have hu0o : u0.val ∈ D o := by
      rcases hpart _ (hrowlt u0) with h | h
      · exact h
      · exact absurd ⟨hsN, h⟩ (rowsplit s hs u0 hu0).2
    have ht0o : n + t0.val ∈ D o := by
      rcases hpart _ (hcollt t0) with h | h
      · exact h
      · have := bothN s t0 hsN h
        simp [rectT, hs, ht0] at this
    have := bothO u0 t0 hu0o ht0o
    simp [rectT, hu0] at this
  have hUo : ∀ u, u ∉ S → u.val ∉ D o := fun u hu h => (rowsplit s0 hs0 u hu).1 ⟨hSo s0 hs0, h⟩
  have hTo : ∀ t ∈ T, n + t.val ∈ D o := by
    intro t ht
    by_contra hnt
    have htN : n + t.val ∈ D ng := (hpart _ (hcollt t)).resolve_left hnt
    have hv0o : n + v0.val ∈ D o := by
      rcases hpart _ (hcollt v0) with h | h
      · exact h
      · exact absurd ⟨htN, h⟩ (colsplit t ht v0 hv0).2
    have := bothO s0 v0 (hSo s0 hs0) hv0o
    simp [rectT, hv0] at this
  have hVo : ∀ v, v ∉ T → n + v.val ∉ D o := fun v hv h => (colsplit t0 ht0 v hv).1 ⟨hTo t0 ht0, h⟩
  have hrow : ∀ u : Fin n, u.val ∈ D o ↔ u ∈ S := fun u =>
    ⟨fun h => by by_contra hu; exact hUo u hu h, hSo u⟩
  have hcol : ∀ v : Fin m, n + v.val ∈ D o ↔ v ∈ T := fun v =>
    ⟨fun h => by by_contra hv; exact hVo v hv h, hTo v⟩
  have qpt : ∀ w, w < n + m + gs.length → ∀ ℓ ∈ D w,
      (∃ (u : Fin n) (v : Fin m), (W gs (PEqualNP.Represents.oneEach u v)).getD w false = true ∧
        ((u.val = ℓ ∧ n + v.val ∉ D w) ∨ (n + v.val = ℓ ∧ u.val ∉ D w))) →
      ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD w false = true := by
    intro w hw ℓ hℓ ⟨u, v, hval, hcase⟩ x hx hxl
    have hℓN := hDN w hw ℓ hℓ
    have he : (W gs (lit (n + m) (fun j => decide (j = ℓ)))).getD w false = true := by
      rw [← hval]
      apply d7 w hw _ _ (lit_len _ _) (oneEach_len u v)
      intro i hi
      apply Bool.eq_iff_iff.mpr
      rw [lit_getD, oneEach_getD, decide_eq_true_eq]
      constructor
      · rintro ⟨_, e⟩
        rcases hcase with h | h
        · left; rw [e, h.1]
        · right; rw [e, h.1]
      · intro h
        refine ⟨hDN w hw i hi, ?_⟩
        rcases hcase with h' | h'
        · rcases h with e | e
          · rw [e, h'.1]
          · exact absurd (e ▸ hi) h'.2
        · rcases h with e | e
          · exact absurd (e ▸ hi) h'.2
          · rw [e, h'.1]
    exact mono gs hmo _ x (by rw [lit_len, hx]) (by
      intro i hi
      rw [lit_getD, decide_eq_true_eq] at hi
      rw [hi.2]; exact hxl) w he
  have childQ : ∀ w c c', w < n + m + gs.length → c < n + m + gs.length → c' < n + m + gs.length →
      Disjoint (D c) (D c') → D c ⊆ D w →
      (∀ x : List Bool, x.length = n + m → (W gs x).getD w false = true →
        (W gs x).getD c false = true ∨ (W gs x).getD c' false = true) →
      (∀ ℓ ∈ D w, ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD w false = true) →
      ∀ ℓ ∈ D c, ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD c false = true := by
    intro w c c' hw hc hc' hdcc hsub hor hQ ℓ hℓ x hx hxl
    have hℓN := hDN c hc ℓ hℓ
    have hew := hQ ℓ (hsub hℓ) (lit (n + m) (fun j => decide (j = ℓ))) (lit_len _ _)
      (by rw [lit_getD]; exact ⟨hℓN, by simp⟩)
    have hec' : (W gs (lit (n + m) (fun j => decide (j = ℓ)))).getD c' false = false := by
      apply d8 c' hc' _ (lit_len _ _)
      intro i hi
      by_contra hne
      have ht : (lit (n + m) (fun j => decide (j = ℓ))).getD i false = true := by simpa using hne
      rw [lit_getD, decide_eq_true_eq] at ht
      exact Finset.disjoint_left.mp hdcc hℓ (ht.2 ▸ hi)
    have hec : (W gs (lit (n + m) (fun j => decide (j = ℓ)))).getD c false = true := by
      rcases hor _ (lit_len _ _) hew with h | h
      · exact h
      · rw [hec'] at h; exact absurd h (by simp)
    exact mono gs hmo _ x (by rw [lit_len, hx]) (by
      intro i hi
      rw [lit_getD, decide_eq_true_eq] at hi
      rw [hi.2]; exact hxl) c hec
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Finset (Fin n ⊕ Fin m),
      G = fun w => Finset.univ.filter (fun z : Fin n ⊕ Fin m => pinIdx z ∈ D w) := ⟨_, rfl⟩
  have hGm : ∀ w z, z ∈ G w ↔ pinIdx z ∈ D w := by
    intro w z; rw [hG]; simp
  have hGsub : ∀ w w', D w ⊆ D w' → G w ⊆ G w' := by
    intro w w' h z hz
    rw [hGm] at hz ⊢
    exact h hz
  have andSplit : ∀ c c', c < n + m + gs.length → c' < n + m + gs.length →
      Disjoint (D c) (D c') → D o = D c ∪ D c' →
      (∀ x : List Bool, x.length = n + m →
        (W gs x).getD o false = ((W gs x).getD c false && (W gs x).getD c' false)) →
      s0.val ∈ D c →
      ((∀ ℓ ∈ D c, ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD c false = true) ∧
        G c ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m))) ∧
      ((∀ ℓ ∈ D c', ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD c' false = true) ∧
        G c' ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m))) := by
    intro c c' hc hc' hdcc hDo hand hs0c
    have hcc' : ∀ i, i ∈ D c → i ∉ D c' := fun i h => Finset.disjoint_left.mp hdcc h
    have hc'c : ∀ i, i ∈ D c' → i ∉ D c := fun i h h' => hcc' i h' h
    have hval : ∀ s ∈ S, ∀ t ∈ T, (W gs (PEqualNP.Represents.oneEach s t)).getD c false = true ∧
        (W gs (PEqualNP.Represents.oneEach s t)).getD c' false = true := by
      intro s hs t ht
      have h1 := hand _ (oneEach_len s t)
      rw [hA] at h1
      have h2 : rectT S T s t = true := by simp [rectT, hs, ht]
      rw [h2] at h1
      have h3 := h1.symm
      rw [Bool.and_eq_true] at h3
      exact h3
    have hnot : ∀ s ∈ S, ∀ t ∈ T, ¬ (s.val ∈ D c ∧ n + t.val ∈ D c) ∧ ¬ (s.val ∈ D c' ∧ n + t.val ∈ D c') := by
      intro s hs t ht
      constructor
      · rintro ⟨h1, h2⟩
        have := dead c' hc' s t (hcc' _ h1) (hcc' _ h2)
        rw [(hval s hs t ht).2] at this
        exact absurd this (by simp)
      · rintro ⟨h1, h2⟩
        have := dead c hc s t (hc'c _ h1) (hc'c _ h2)
        rw [(hval s hs t ht).1] at this
        exact absurd this (by simp)
    have hmemT : ∀ t ∈ T, n + t.val ∈ D c' := by
      intro t ht
      have h1 : n + t.val ∈ D c ∪ D c' := by rw [← hDo]; exact hTo t ht
      rcases Finset.mem_union.mp h1 with h | h
      · exact absurd ⟨hs0c, h⟩ (hnot s0 hs0 t ht).1
      · exact h
    have hmemS : ∀ s ∈ S, s.val ∈ D c := by
      intro s hs
      have h1 : s.val ∈ D c ∪ D c' := by rw [← hDo]; exact hSo s hs
      rcases Finset.mem_union.mp h1 with h | h
      · exact h
      · exact absurd ⟨h, hmemT t0 ht0⟩ (hnot s hs t0 ht0).2
    have hsubc : D c ⊆ D o := by rw [hDo]; exact Finset.subset_union_left
    have hsubc' : D c' ⊆ D o := by rw [hDo]; exact Finset.subset_union_right
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro ℓ hℓ
      apply qpt c hc ℓ hℓ
      have hℓN := hDN c hc ℓ hℓ
      by_cases hln : ℓ < n
      · have hu : (⟨ℓ, hln⟩ : Fin n) ∈ S := (hrow ⟨ℓ, hln⟩).mp (hsubc hℓ)
        exact ⟨⟨ℓ, hln⟩, t0, (hval _ hu t0 ht0).1, Or.inl ⟨rfl, hc'c _ (hmemT t0 ht0)⟩⟩
      · exfalso
        have hv' : ℓ - n < m := by omega
        have e : n + (⟨ℓ - n, hv'⟩ : Fin m).val = ℓ := by simp; omega
        have hv : (⟨ℓ - n, hv'⟩ : Fin m) ∈ T := (hcol _).mp (by rw [e]; exact hsubc hℓ)
        have := hmemT _ hv
        rw [e] at this
        exact hcc' ℓ hℓ this
    · intro z hz
      rw [hGm] at hz
      cases z with
      | inl u => exact Finset.mem_image_of_mem _ ((hrow u).mp (hsubc hz))
      | inr v =>
        exfalso
        have hv : v ∈ T := (hcol v).mp (hsubc hz)
        exact hcc' _ hz (hmemT v hv)
    · intro ℓ hℓ
      apply qpt c' hc' ℓ hℓ
      have hℓN := hDN c' hc' ℓ hℓ
      by_cases hln : ℓ < n
      · exfalso
        have hu : (⟨ℓ, hln⟩ : Fin n) ∈ S := (hrow ⟨ℓ, hln⟩).mp (hsubc' hℓ)
        exact hcc' ℓ (hmemS _ hu) hℓ
      · have hv' : ℓ - n < m := by omega
        have e : n + (⟨ℓ - n, hv'⟩ : Fin m).val = ℓ := by simp; omega
        have hv : (⟨ℓ - n, hv'⟩ : Fin m) ∈ T := (hcol _).mp (by rw [e]; exact hsubc' hℓ)
        exact ⟨s0, ⟨ℓ - n, hv'⟩, (hval s0 hs0 _ hv).2, Or.inr ⟨e, hcc' _ hs0c⟩⟩
    · intro z hz
      rw [hGm] at hz
      cases z with
      | inl u =>
        exfalso
        have hu : u ∈ S := (hrow u).mp (hsubc' hz)
        exact hcc' _ (hmemS u hu) hz
      | inr v => exact Finset.mem_image_of_mem _ ((hcol v).mp (hsubc' hz))
  have mixed : ∀ c c', c < n + m + gs.length → c' < n + m + gs.length →
      Disjoint (D c) (D c') → D o = D c ∪ D c' →
      (∀ x : List Bool, x.length = n + m →
        (W gs x).getD o false = ((W gs x).getD c false || (W gs x).getD c' false)) →
      ∀ s ∈ S, ∀ t ∈ T, s.val ∈ D c → n + t.val ∈ D c' → False := by
    intro c c' hc hc' hdcc hDo hor s hs t ht hsc htc
    have hcc' : ∀ i, i ∈ D c → i ∉ D c' := fun i h => Finset.disjoint_left.mp hdcc h
    have hc'c : ∀ i, i ∈ D c' → i ∉ D c := fun i h h' => hcc' i h' h
    have hsubc : D c ⊆ D o := by rw [hDo]; exact Finset.subset_union_left
    have hsubc' : D c' ⊆ D o := by rw [hDo]; exact Finset.subset_union_right
    have h1 := hor _ (oneEach_len s t)
    rw [hA] at h1
    have h2 : rectT S T s t = true := by simp [rectT, hs, ht]
    rw [h2] at h1
    have e1 := agree c hc s s t v0 (Or.inl rfl) (Or.inr ⟨hc'c _ htc, fun h => hVo v0 hv0 (hsubc h)⟩)
    have e2 := agree c' hc' s u0 t t (Or.inr ⟨hcc' _ hsc, fun h => hUo u0 hu0 (hsubc' h)⟩) (Or.inl rfl)
    have f1 := hor _ (oneEach_len s v0)
    rw [hA] at f1
    have f1' : rectT S T s v0 = false := by simp [rectT, hv0]
    rw [f1'] at f1
    have f2 := hor _ (oneEach_len u0 t)
    rw [hA] at f2
    have f2' : rectT S T u0 t = false := by simp [rectT, hu0]
    rw [f2'] at f2
    have g1 := (Bool.or_eq_false_iff.mp f1.symm).1
    have g2 := (Bool.or_eq_false_iff.mp f2.symm).2
    rw [e1, e2, g1, g2] at h1
    exact absurd h1 (by simp)
  have orSplit : ∀ c c', c < n + m + gs.length → c' < n + m + gs.length →
      Disjoint (D c) (D c') → D o = D c ∪ D c' →
      (∀ x : List Bool, x.length = n + m →
        (W gs x).getD o false = ((W gs x).getD c false || (W gs x).getD c' false)) →
      s0.val ∈ D c → False := by
    intro c c' hc hc' hdcc hDo hor hs0c
    have hDo' : D o = D c' ∪ D c := by rw [hDo, Finset.union_comm]
    have hor' : ∀ x : List Bool, x.length = n + m →
        (W gs x).getD o false = ((W gs x).getD c' false || (W gs x).getD c false) := by
      intro x hx; rw [hor x hx, Bool.or_comm]
    have hcc' : ∀ i, i ∈ D c → i ∉ D c' := fun i h => Finset.disjoint_left.mp hdcc h
    have hsubc' : D c' ⊆ D o := by rw [hDo]; exact Finset.subset_union_right
    have hmemT : ∀ t ∈ T, n + t.val ∈ D c := by
      intro t ht
      have h1 : n + t.val ∈ D c ∪ D c' := by rw [← hDo]; exact hTo t ht
      rcases Finset.mem_union.mp h1 with h | h
      · exact h
      · exact (mixed c c' hc hc' hdcc hDo hor s0 hs0 t ht hs0c h).elim
    have hmemS : ∀ s ∈ S, s.val ∈ D c := by
      intro s hs
      have h1 : s.val ∈ D c ∪ D c' := by rw [← hDo]; exact hSo s hs
      rcases Finset.mem_union.mp h1 with h | h
      · exact h
      · exact (mixed c' c hc' hc hdcc.symm hDo' hor' s hs t0 ht0 h (hmemT t0 ht0)).elim
    obtain ⟨ℓ, hℓ⟩ := d2 c' hc'
    have hℓN := hDN c' hc' ℓ hℓ
    by_cases hln : ℓ < n
    · have hu : (⟨ℓ, hln⟩ : Fin n) ∈ S := (hrow ⟨ℓ, hln⟩).mp (hsubc' hℓ)
      exact hcc' ℓ (hmemS _ hu) hℓ
    · have hv' : ℓ - n < m := by omega
      have e : n + (⟨ℓ - n, hv'⟩ : Fin m).val = ℓ := by simp; omega
      have hv : (⟨ℓ - n, hv'⟩ : Fin m) ∈ T := (hcol _).mp (by rw [e]; exact hsubc' hℓ)
      have := hmemT _ hv
      rw [e] at this
      exact hcc' ℓ this hℓ
  have hPr : ∀ w, w < n + m + gs.length → (w = o ∨
      ((∀ ℓ ∈ D w, ∀ x : List Bool, x.length = n + m → x.getD ℓ false = true → (W gs x).getD w false = true) ∧
        (G w ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨ G w ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨
          G w ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)))) := by
    apply d9
    · intro w a b hw ha hb hdab hDw hv hPw
      have hwa : a < n + m + gs.length := by omega
      have hwb : b < n + m + gs.length := by omega
      have hsa : D a ⊆ D w := by rw [hDw]; exact Finset.subset_union_left
      have hsb : D b ⊆ D w := by rw [hDw]; exact Finset.subset_union_right
      rcases hPw with hwo | ⟨hQ, hReg⟩
      · rw [hwo] at hDw hv
        rcases hv with hv | hv
        · have hv' : ∀ x : List Bool, x.length = n + m →
              (W gs x).getD o false = ((W gs x).getD b false && (W gs x).getD a false) := by
            intro x hx; rw [hv x hx, Bool.and_comm]
          have hs0 : s0.val ∈ D a ∪ D b := by rw [← hDw]; exact hSo s0 hs0
          rcases Finset.mem_union.mp hs0 with h | h
          · obtain ⟨⟨q1, r1⟩, ⟨q2, r2⟩⟩ := andSplit a b hwa hwb hdab hDw hv h
            exact ⟨Or.inr ⟨q1, Or.inl r1⟩, Or.inr ⟨q2, Or.inr (Or.inl r2)⟩⟩
          · obtain ⟨⟨q1, r1⟩, ⟨q2, r2⟩⟩ := andSplit b a hwb hwa hdab.symm
              (by rw [hDw, Finset.union_comm]) hv' h
            exact ⟨Or.inr ⟨q2, Or.inr (Or.inl r2)⟩, Or.inr ⟨q1, Or.inl r1⟩⟩
        · have hv' : ∀ x : List Bool, x.length = n + m →
              (W gs x).getD o false = ((W gs x).getD b false || (W gs x).getD a false) := by
            intro x hx; rw [hv x hx, Bool.or_comm]
          have hs0 : s0.val ∈ D a ∪ D b := by rw [← hDw]; exact hSo s0 hs0
          rcases Finset.mem_union.mp hs0 with h | h
          · exact (orSplit a b hwa hwb hdab hDw hv h).elim
          · exact (orSplit b a hwb hwa hdab.symm (by rw [hDw, Finset.union_comm]) hv' h).elim
      · have hor1 : ∀ x : List Bool, x.length = n + m → (W gs x).getD w false = true →
            (W gs x).getD a false = true ∨ (W gs x).getD b false = true := by
          intro x hx hxw
          rcases hv with hv | hv
          · rw [hv x hx, Bool.and_eq_true] at hxw; exact Or.inl hxw.1
          · rw [hv x hx, Bool.or_eq_true] at hxw; exact hxw
        have hreg : ∀ c, D c ⊆ D w → (G c ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨
            G c ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨
            G c ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)) := by
          intro c hc
          rcases hReg with h | h | h
          · exact Or.inl ((hGsub c w hc).trans h)
          · exact Or.inr (Or.inl ((hGsub c w hc).trans h))
          · exact Or.inr (Or.inr ((hGsub c w hc).trans h))
        exact ⟨Or.inr ⟨childQ w a b hw hwa hwb hdab hsa hor1 hQ, hreg a hsa⟩,
          Or.inr ⟨childQ w b a hw hwb hwa hdab.symm hsb (fun x hx h => (hor1 x hx h).symm) hQ, hreg b hsb⟩⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with e | e
      · exact Or.inl e
      · rw [Finset.mem_singleton.mp e]
        right
        constructor
        · intro ℓ hℓ
          apply qpt ng hng ℓ hℓ
          have hℓN := hDN ng hng ℓ hℓ
          by_cases hln : ℓ < n
          · have hu : (⟨ℓ, hln⟩ : Fin n) ∉ S := fun h => hNO ℓ hℓ ((hrow ⟨ℓ, hln⟩).mpr h)
            refine ⟨⟨ℓ, hln⟩, t0, ?_, Or.inl ⟨rfl, hON _ (hTo t0 ht0)⟩⟩
            rw [hN]; simp [rectT, hu]
          · have hv' : ℓ - n < m := by omega
            have e2 : n + (⟨ℓ - n, hv'⟩ : Fin m).val = ℓ := by simp; omega
            have hv : (⟨ℓ - n, hv'⟩ : Fin m) ∉ T := fun h => hNO ℓ hℓ (by rw [← e2]; exact (hcol _).mpr h)
            refine ⟨s0, ⟨ℓ - n, hv'⟩, ?_, Or.inr ⟨e2, hON _ (hSo s0 hs0)⟩⟩
            rw [hN]; simp [rectT, hv]
        · right; right
          intro z hz
          rw [hGm] at hz
          rw [Finset.mem_compl, Finset.mem_union, not_or]
          cases z with
          | inl u =>
            refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨i, hi, e2⟩ := Finset.mem_image.mp h
              have : i = u := Sum.inl_injective e2
              exact hNO _ hz ((hrow u).mpr (this ▸ hi))
            · obtain ⟨j, _, e2⟩ := Finset.mem_image.mp h
              cases e2
          | inr v =>
            refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨i, _, e2⟩ := Finset.mem_image.mp h
              cases e2
            · obtain ⟨j, hj, e2⟩ := Finset.mem_image.mp h
              have : j = v := Sum.inr_injective e2
              exact hNO _ hz ((hcol v).mpr (this ▸ hj))
  refine ⟨(Finset.univ.filter (fun h : Fin k => out h ≠ o)).image (fun h => G (out h)), ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hF
    have hne : out h ≠ o := (Finset.mem_filter.mp hh).2
    rcases hPr (out h) (hout h).1 with e | ⟨_, hReg⟩
    · exact absurd e hne
    · refine ⟨?_, hReg⟩
      obtain ⟨i, hi⟩ := d2 (out h) (hout h).1
      obtain ⟨z, hz⟩ := pin_surj (n := n) (m := m) i (hDN _ (hout h).1 i hi)
      exact ⟨z, (hGm _ z).mpr (hz ▸ hi)⟩
  · intro F hF F' hF'
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hF'
    rcases d6 (out h) (out h') (hout h).1 (hout h').1 with hd | hd | hd
    · left
      rw [Finset.disjoint_left]
      intro z hz hz'
      rw [hGm] at hz hz'
      exact Finset.disjoint_left.mp hd hz hz'
    · exact Or.inr (Or.inl (hGsub _ _ hd))
    · exact Or.inr (Or.inr (hGsub _ _ hd))
  · intro h
    by_cases he : out h = o
    · left
      funext u v
      rw [← (hout h).2 u v, he, hA]
    · right
      refine ⟨G (out h), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), ?_⟩
      rcases hPr (out h) (hout h).1 with e | ⟨hQ, _⟩
      · exact absurd e he
      · funext u v
        rw [← (hout h).2 u v]
        simp only [stripeT]
        by_cases hu : u.val ∈ D (out h)
        · rw [hQ _ hu _ (oneEach_len u v) ((oneEach_getD u v _).mpr (Or.inl rfl))]
          have : Sum.inl u ∈ G (out h) := (hGm _ _).mpr hu
          simp [this]
        · by_cases hv : n + v.val ∈ D (out h)
          · rw [hQ _ hv _ (oneEach_len u v) ((oneEach_getD u v _).mpr (Or.inr rfl))]
            have : Sum.inr v ∈ G (out h) := (hGm _ _).mpr hv
            simp [this]
          · rw [dead _ (hout h).1 u v hu hv]
            have h1 : Sum.inl u ∉ G (out h) := fun h' => hu ((hGm _ _).mp h')
            have h2 : Sum.inr v ∉ G (out h) := fun h' => hv ((hGm _ _).mp h')
            simp [h1, h2]

theorem ub2 {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty)
    (L : Finset (Finset (Fin n ⊕ Fin m)))
    (hL : ∀ F ∈ L, F.Nonempty ∧ (F ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)))
    (hlam : ∀ F ∈ L, ∀ G ∈ L, Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) :
    ∃ gs : List Gate, (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs.length + 2 = n + m ∧
      (∃ o, o < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD o false = rectT S T u v) ∧
      (∃ neg, neg < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD neg false = !(rectT S T u v)) ∧
      ∀ F ∈ L, ∃ w, w < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD w false = stripeT F u v := by
  classical
  have hne' : ∀ F ∈ L, F.Nonempty := fun F hF => (hL F hF).1
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨u0, hu0'⟩ := hSc
  obtain ⟨t0, ht0⟩ := hT
  have hu0 : u0 ∉ S := Finset.mem_compl.mp hu0'
  have hRne : (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).Nonempty := ⟨Sum.inl s0, Finset.mem_image_of_mem _ hs0⟩
  have hKne : (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).Nonempty := ⟨Sum.inr t0, Finset.mem_image_of_mem _ ht0⟩
  have hUne : ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ).Nonempty := ⟨Sum.inl u0, by
    rw [Finset.mem_compl, Finset.mem_union, not_or]
    constructor
    · intro h
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      exact hu0 (Sum.inl_injective e ▸ hi)
    · intro h
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
      cases e⟩
  obtain ⟨ex1, l1, m1, hR, t1⟩ := region_tree (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) hRne L hne' hlam []
  obtain ⟨ex2, l2, m2, hK, t2⟩ := region_tree (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) hKne L hne' hlam ([] ++ ex1)
  obtain ⟨ex3, l3, m3, hU, t3⟩ := region_tree ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ) hUne L hne' hlam ([] ++ ex1 ++ ex2)
  have hall3 : ∀ F ∈ L, Has (n + m) ([] ++ ex1 ++ ex2 ++ ex3) (F.image pinIdx) := by
    intro F hF
    rcases (hL F hF).2 with h | h | h
    · exact Has_ext _ _ ex3 _ (Has_ext _ _ ex2 _ (t1 F hF h))
    · exact Has_ext _ _ ex3 _ (t2 F hF h)
    · exact t3 F hF h
  obtain ⟨wR, hwR, vR⟩ := Has_ext _ _ ex3 _ (Has_ext _ _ ex2 _ hR)
  obtain ⟨wK, hwK, vK⟩ := Has_ext _ _ ex3 _ hK
  obtain ⟨wU, hwU, vU⟩ := hU
  have vA : ∀ x : List Bool, x.length = n + m →
      (W (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]) x).getD (n + m + ([] ++ ex1 ++ ex2 ++ ex3).length) false
        = (decide (∃ i ∈ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).image pinIdx, x.getD i false = true) &&
          decide (∃ i ∈ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).image pinIdx, x.getD i false = true)) := by
    intro x hx
    rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx])]
    have e0 : n + m + ([] ++ ex1 ++ ex2 ++ ex3).length - (W ([] ++ ex1 ++ ex2 ++ ex3) x).length = 0 := by rw [W_length, hx]; omega
    rw [e0, List.getD_cons_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
    rw [vR x hx, vK x hx]
  have hlen4 : (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]).length = ex1.length + ex2.length + ex3.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlen3 : ([] ++ ex1 ++ ex2 ++ ex3).length = ex1.length + ex2.length + ex3.length := by
    simp only [List.length_append, List.length_nil]; omega
  have hext4 : ∀ F : Finset ℕ, Has (n + m) ([] ++ ex1 ++ ex2 ++ ex3) F → Has (n + m) (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]) F :=
    fun F h => Has_ext _ _ _ _ h
  refine ⟨([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)], ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hg
    rcases hg with ((h | h) | h) | h
    · exact m1 g h
    · exact m2 g h
    · exact m3 g h
    · subst h; simp
  · rw [hlen4]
    have c1 : (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).card = S.card := Finset.card_image_of_injective _ Sum.inl_injective
    have c2 : (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).card = T.card := Finset.card_image_of_injective _ Sum.inr_injective
    have c3 : (S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m)).card = S.card + T.card := by
      rw [Finset.card_union_of_disjoint, c1, c2]
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h2
      cases e
    have c4 : ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ).card = n + m - (S.card + T.card) := by
      rw [Finset.card_compl, c3]; simp
    have b1 : S.card ≤ n := by have := Finset.card_le_univ S; simpa using this
    have b2 : T.card ≤ m := by have := Finset.card_le_univ T; simpa using this
    have p3 := Finset.card_pos.mpr hUne
    omega
  · refine ⟨n + m + ([] ++ ex1 ++ ex2 ++ ex3).length, by rw [hlen4, hlen3]; omega, ?_⟩
    intro u v
    rw [vA _ (oneEach_len u v), stripe_val, stripe_val]
    simp [stripeT, rectT]
  · obtain ⟨w, hw, hv⟩ := hext4 _ ⟨wU, hwU, vU⟩
    refine ⟨w, hw, ?_⟩
    intro u v
    rw [hv _ (oneEach_len u v), stripe_val]
    by_cases hu : u ∈ S <;> by_cases hv' : v ∈ T <;> simp [stripeT, rectT, hu, hv']
  · intro F hF
    obtain ⟨w, hw, hv⟩ := hext4 _ (hall3 F hF)
    refine ⟨w, hw, ?_⟩
    intro u v
    rw [hv _ (oneEach_len u v), stripe_val]

end PEqualNP.Outside.L_meta_60928

theorem PEqualNP.Outside.L_meta_60928 :
∀ (n m k : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (W : Fin k → Fin n → Fin m → Bool),
  S.Nonempty → Sᶜ.Nonempty → T.Nonempty → Tᶜ.Nonempty →
  let R : Finset (Fin n ⊕ Fin m) := S.image Sum.inl
  let K : Finset (Fin n ⊕ Fin m) := T.image Sum.inr
  let U := (R ∪ K)ᶜ
  let A := fun (i : Fin n) (j : Fin m) => decide (i ∈ S ∧ j ∈ T)
  let stripe := fun (F : Finset (Fin n ⊕ Fin m)) (i : Fin n) (j : Fin m) =>
    decide (Sum.inl i ∈ F ∨ Sum.inr j ∈ F)
  (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : ℕ) (out : Fin k → ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ n + m - 2 ∧
    C.output < n + m + C.size ∧ neg < n + m + C.size ∧
    PEqualNP.Represents.Represents A C ∧
    PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, neg⟩ ∧
    ∀ h, out h < n + m + C.size ∧
      PEqualNP.Represents.Represents (W h) ⟨C.gates, out h⟩) ↔
  ∃ L : Finset (Finset (Fin n ⊕ Fin m)),
    (∀ F ∈ L, F.Nonempty ∧ (F ⊆ R ∨ F ⊆ K ∨ F ⊆ U)) ∧
    (∀ F ∈ L, ∀ G ∈ L, Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) ∧
    ∀ h, W h = A ∨ ∃ F ∈ L, W h = stripe F := by
  intro n m k S T W hS hSc hT hTc R K U A stripe
  constructor
  · rintro ⟨C, neg, out, hM, hsz, ho, hng, hA, hN, hout⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    exact PEqualNP.Outside.L_meta_60928.only_if S T hS hSc hT hTc W C.gates hmono hsz C.output neg out
      ho hng hA hN hout
  · rintro ⟨L, hL, hlam, hW⟩
    obtain ⟨gs, hm, hlen, ⟨o, ho, vo⟩, ⟨ng, hng, vn⟩, hF⟩ :=
      PEqualNP.Outside.L_meta_60928.ub2 S T hS hSc hT L hL hlam
    classical
    have hpick : ∀ h, ∃ w, w < n + m + gs.length ∧ ∀ u v,
        (PEqualNP.Outside.L_meta_60928.W gs (PEqualNP.Represents.oneEach u v)).getD w false = W h u v := by
      intro h
      rcases hW h with e | ⟨F, hFL, e⟩
      · exact ⟨o, ho, fun u v => by rw [vo u v, e]; rfl⟩
      · obtain ⟨w, hw, hv⟩ := hF F hFL
        exact ⟨w, hw, fun u v => by rw [hv u v, e]; rfl⟩
    refine ⟨⟨gs, o⟩, ng, fun h => Classical.choose (hpick h), ?_, ?_, ho, hng, vo, vn, ?_⟩
    · intro g hg
      have := hm g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ n + m - 2
      omega
    · intro h
      exact Classical.choose_spec (hpick h)
