import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2950

open scoped BigOperators
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-! ### Part 1: Antichains and Unrestricted One-Way Message Bound -/

private def isAntichain {q : ℕ} (m : ℕ) (F : Finset (Finset (Fin q))) : Prop :=
  F.Nonempty ∧ F.card ≤ m ∧ (∀ a ∈ F, a.Nonempty) ∧
    ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b

private lemma antichain_sep {q m : ℕ} {F1 F2 : Finset (Finset (Fin q))}
    (h1 : isAntichain m F1) (h2 : isAntichain m F2) (hne : F1 ≠ F2) :
    (∃ a ∈ F1, ∀ b ∈ F2, ¬ (b ⊆ a)) ∨ (∃ b ∈ F2, ∀ a ∈ F1, ¬ (a ⊆ b)) := by
  by_contra h
  rw [not_or] at h
  have h12 : ∀ a ∈ F1, ∃ b ∈ F2, b ⊆ a := by
    intro a ha
    by_contra hno
    exact h.1 ⟨a, ha, fun b hb hba => hno ⟨b, hb, hba⟩⟩
  have h21 : ∀ b ∈ F2, ∃ a ∈ F1, a ⊆ b := by
    intro b hb
    by_contra hno
    exact h.2 ⟨b, hb, fun a ha hab => hno ⟨a, ha, hab⟩⟩
  apply hne
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hbx⟩ := h12 x hx
    obtain ⟨a, ha, hab⟩ := h21 b hb
    have hax : a = x := h1.2.2.2 a ha x hx (hab.trans hbx)
    have hbx' : b = x := Finset.Subset.antisymm hbx (hax ▸ hab)
    exact hbx' ▸ hb
  · intro hx
    obtain ⟨a, ha, hax⟩ := h21 x hx
    obtain ⟨b, hb, hba⟩ := h12 a ha
    have hbx : b = x := h2.2.2.2 b hb x hx (hba.trans hax)
    have hax' : a = x := Finset.Subset.antisymm hax (hbx ▸ hba)
    exact hax' ▸ ha

private noncomputable def minAntichain {q m : ℕ} (f : Fin m → Finset (Fin q)) :
    Finset (Finset (Fin q)) := by
  classical
  let img := Finset.univ.image f
  exact img.filter (fun a => ∀ b ∈ img, b ⊆ a → b = a)

private lemma minAntichain_spec {q m : ℕ} (hm : 0 < m) (f : Fin m → Finset (Fin q))
    (hf : ∀ i, (f i).Nonempty) :
    isAntichain m (minAntichain f) ∧
    (∀ i, ∃ a ∈ minAntichain f, a ⊆ f i) ∧
    (∀ a ∈ minAntichain f, ∃ i, f i = a) := by
  classical
  let img := Finset.univ.image f
  have himg_ne : img.Nonempty := ⟨f ⟨0, hm⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have hex_min : ∀ s ∈ img, ∃ a ∈ minAntichain f, a ⊆ s := by
    intro s hs
    let sub := img.filter (fun b => b ⊆ s)
    have hsub_ne : sub.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl _⟩⟩
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image sub Finset.card hsub_ne
    obtain ⟨ha_img, ha_sub⟩ := Finset.mem_filter.mp ha_mem
    refine ⟨a, Finset.mem_filter.mpr ⟨ha_img, fun b hb hba => ?_⟩, ha_sub⟩
    have hb_sub : b ∈ sub := Finset.mem_filter.mpr ⟨hb, hba.trans ha_sub⟩
    have hle := ha_min b hb_sub
    exact Finset.eq_of_subset_of_card_le hba hle
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := himg_ne
    obtain ⟨a, ha, _⟩ := hex_min s hs
    exact ⟨a, ha⟩
  · calc (minAntichain f).card ≤ img.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact hf i
  · intro a ha b hb hab
    exact (Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1 hab
  · intro i
    exact hex_min (f i) (Finset.mem_image_of_mem f (Finset.mem_univ _))
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact ⟨i, hi⟩

private lemma exists_rep_of_antichain {q m : ℕ} (hm : 0 < m)
    (F : Finset (Finset (Fin q))) (hF : isAntichain m F) :
    ∃ f : Fin m → Finset (Fin q), (∀ i, (f i).Nonempty) ∧ minAntichain f = F := by
  classical
  obtain ⟨a0, ha0⟩ := hF.1
  let l := F.toList
  have hlen : l.length = F.card := Finset.length_toList F
  let f : Fin m → Finset (Fin q) := fun i => l.getD i.val a0
  have hf_mem : ∀ i, f i ∈ F := by
    intro i
    dsimp only [f]
    by_cases hi : i.val < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact Finset.mem_toList.mp (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact ha0
  have hf_surj : ∀ a ∈ F, ∃ i : Fin m, f i = a := by
    intro a ha
    have ham : a ∈ l := Finset.mem_toList.mpr ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ham
    have hltm : idx < m := by have := hF.2.1; omega
    refine ⟨⟨idx, hltm⟩, ?_⟩
    dsimp only [f]
    rw [List.getD_eq_getElem _ _ hidx]
  refine ⟨f, fun i => hF.2.2.1 (f i) (hf_mem i), ?_⟩
  ext a
  simp only [minAntichain, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, _⟩
    exact hf_mem i
  · intro ha
    refine ⟨hf_surj a ha, ?_⟩
    rintro b ⟨i, rfl⟩ hba
    exact hF.2.2.2 (f i) (hf_mem i) a ha hba

private lemma part1 {q m n : ℕ} (hq : 0 < q) (hm : 0 < m)
    (Uset : Finset (Finset (Finset (Fin q))))
    (hUset : ∀ F, F ∈ Uset ↔ isAntichain m F) :
    let V := Fin n
    let X := V → Fin m → Finset (Fin q)
    let Y := V → Finset (Fin q)
    let good := fun A : X => ∀ v i, (A v i).Nonempty
    let answer := fun (A : X) (S : Y) => ∀ v i, ¬ Disjoint (A v i) (S v)
    let works := fun (p : ℕ) (e : X → Fin p → Bool) =>
      ∃ dec : (Fin p → Bool) → Y → Prop, ∀ A, good A → ∀ S, dec (e A) S ↔ answer A S
    ∀ p, (∃ e, works p e) ↔ Uset.card ^ n ≤ 2 ^ p := by
  classical
  intro V X Y good answer works p
  have hrep_ex : ∀ F : Uset, ∃ f : Fin m → Finset (Fin q),
      (∀ i, (f i).Nonempty) ∧ minAntichain f = F.1 :=
    fun F => exists_rep_of_antichain hm F.1 ((hUset F.1).mp F.2)
  choose repF hrepF_ne hrepF_min using hrep_ex
  constructor
  · rintro ⟨e, dec, hdec⟩
    let φ : (V → Uset) → (Fin p → Bool) := fun F => e (fun v => repF (F v))
    have hinj : Function.Injective φ := by
      intro F1 F2 hEq
      by_contra hne
      have hexv : ∃ v : V, F1 v ≠ F2 v := by
        by_contra hall
        apply hne; funext v
        by_contra hv; exact hall ⟨v, hv⟩
      obtain ⟨v0, hv0⟩ := hexv
      have hne1 : (F1 v0).1 ≠ (F2 v0).1 := fun h => hv0 (Subtype.ext h)
      have hsep := antichain_sep ((hUset _).mp (F1 v0).2) ((hUset _).mp (F2 v0).2) hne1
      let A1 : X := fun v => repF (F1 v)
      let A2 : X := fun v => repF (F2 v)
      have hg1 : good A1 := fun v i => hrepF_ne (F1 v) i
      have hg2 : good A2 := fun v i => hrepF_ne (F2 v) i
      have hiff : ∀ S : Y, answer A1 S ↔ answer A2 S := by
        intro S
        rw [← hdec A1 hg1 S, ← hdec A2 hg2 S]
        have heq_e : e A1 = e A2 := hEq
        rw [heq_e]
      have hmin1 : ∀ v, minAntichain (A1 v) = (F1 v).1 := fun v => hrepF_min (F1 v)
      have hmin2 : ∀ v, minAntichain (A2 v) = (F2 v).1 := fun v => hrepF_min (F2 v)
      rcases hsep with ⟨a, ha1, hno2⟩ | ⟨b, hb2, hno1⟩
      · let S : Y := fun v => if v = v0 then aᶜ else Finset.univ
        have hnot1 : ¬ answer A1 S := by
          intro hans
          have ha_min : a ∈ minAntichain (A1 v0) := by rw [hmin1 v0]; exact ha1
          obtain ⟨i, hi⟩ := (minAntichain_spec hm (A1 v0) (hg1 v0)).2.2 a ha_min
          have hnd := hans v0 i
          simp only [S, ↓reduceIte, hi] at hnd
          exact hnd disjoint_compl_right
        have hyes2 : answer A2 S := by
          intro v i
          dsimp only [S]
          by_cases hv : v = v0
          · subst hv; rw [if_pos rfl]
            obtain ⟨b, hb_min, hb_sub⟩ := (minAntichain_spec hm (A2 v) (hg2 v)).2.1 i
            rw [hmin2 v] at hb_min
            have hns : ¬ (b ⊆ a) := hno2 b hb_min
            rw [Finset.not_subset] at hns
            obtain ⟨c, hcb, hca⟩ := hns
            rw [Finset.not_disjoint_iff]
            exact ⟨c, hb_sub hcb, Finset.mem_compl.mpr hca⟩
          · rw [if_neg hv, Finset.not_disjoint_iff]
            obtain ⟨c, hc⟩ := hg2 v i
            exact ⟨c, hc, Finset.mem_univ c⟩
        exact hnot1 ((hiff S).mpr hyes2)
      · let S : Y := fun v => if v = v0 then bᶜ else Finset.univ
        have hnot2 : ¬ answer A2 S := by
          intro hans
          have hb_min : b ∈ minAntichain (A2 v0) := by rw [hmin2 v0]; exact hb2
          obtain ⟨i, hi⟩ := (minAntichain_spec hm (A2 v0) (hg2 v0)).2.2 b hb_min
          have hnd := hans v0 i
          simp only [S, ↓reduceIte, hi] at hnd
          exact hnd disjoint_compl_right
        have hyes1 : answer A1 S := by
          intro v i
          dsimp only [S]
          by_cases hv : v = v0
          · subst hv; rw [if_pos rfl]
            obtain ⟨a, ha_min, ha_sub⟩ := (minAntichain_spec hm (A1 v) (hg1 v)).2.1 i
            rw [hmin1 v] at ha_min
            have hns : ¬ (a ⊆ b) := hno1 a ha_min
            rw [Finset.not_subset] at hns
            obtain ⟨c, hca, hcb⟩ := hns
            rw [Finset.not_disjoint_iff]
            exact ⟨c, ha_sub hca, Finset.mem_compl.mpr hcb⟩
          · rw [if_neg hv, Finset.not_disjoint_iff]
            obtain ⟨c, hc⟩ := hg1 v i
            exact ⟨c, hc, Finset.mem_univ c⟩
        exact hnot2 ((hiff S).mp hyes1)
    have hcard := Fintype.card_le_of_injective φ hinj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool] at hcard
    exact hcard
  · intro hle
    have hcard_eq : Fintype.card (V → Uset) = Uset.card ^ n := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hcard_msg : Fintype.card (Fin p → Bool) = 2 ^ p := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    let eq1 : (V → Uset) ≃ Fin (Uset.card ^ n) := Fintype.equivFinOfCardEq hcard_eq
    let eq2 : (Fin p → Bool) ≃ Fin (2 ^ p) := Fintype.equivFinOfCardEq hcard_msg
    let encU : (V → Uset) → (Fin p → Bool) := fun F =>
      eq2.symm ⟨(eq1 F).val, lt_of_lt_of_le (eq1 F).isLt hle⟩
    have hencU_inj : Function.Injective encU := by
      intro F1 F2 h
      have h1 := eq2.symm.injective h
      exact eq1.injective (Fin.ext (congrArg (fun x : Fin (2 ^ p) => x.val) h1))
    let toU : X → (V → Uset) := fun A v =>
      if h : good A then ⟨minAntichain (A v), (hUset _).mpr (minAntichain_spec hm (A v) (h v)).1⟩
      else ⟨{Finset.univ}, (hUset _).mpr ⟨Finset.singleton_nonempty _, by simp; omega,
        fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨⟨0, hq⟩, Finset.mem_univ _⟩,
        fun a ha b hb _ => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩⟩
    let e : X → Fin p → Bool := fun A => encU (toU A)
    let dec : (Fin p → Bool) → Y → Prop := fun msg S =>
      ∃ F : V → Uset, encU F = msg ∧ ∀ v, ∀ a ∈ (F v).1, ¬ Disjoint a (S v)
    refine ⟨e, dec, fun A hA S => ?_⟩
    dsimp only [dec, e]
    constructor
    · rintro ⟨F, hF, hS⟩
      have hFeq : F = toU A := hencU_inj hF
      subst hFeq
      intro v i
      obtain ⟨a, ha_min, ha_sub⟩ := (minAntichain_spec hm (A v) (hA v)).2.1 i
      have ha_in : a ∈ (toU A v).1 := by simp only [toU, dif_pos hA]; exact ha_min
      have hnd := hS v a ha_in
      intro hd
      exact hnd (Finset.disjoint_of_subset_left ha_sub hd)
    · intro hans
      refine ⟨toU A, rfl, fun v a ha => ?_⟩
      simp only [toU, dif_pos hA] at ha
      obtain ⟨i, hi⟩ := (minAntichain_spec hm (A v) (hA v)).2.2 a ha
      rw [← hi]
      exact hans v i

/-! ### Part 2: Symmetric Chain Decomposition and Negation Lower Bound -/

private def IsSymChain {q : ℕ} (C : List (Finset (Fin q))) : Prop :=
  C ≠ [] ∧
  (∀ idx (h : idx + 1 < C.length),
    C[idx]'(by omega) ⊆ C[idx + 1]'h ∧ (C[idx + 1]'h).card = (C[idx]'(by omega)).card + 1) ∧
  ∀ hne : C ≠ [], (C.head hne).card + (C.getLast hne).card = q

private lemma symChain_card_eq {q : ℕ} {C : List (Finset (Fin q))}
    (hC : IsSymChain C) (idx : ℕ) (h : idx < C.length) :
    (C[idx]'h).card = (C.head hC.1).card + idx := by
  induction idx with
  | zero =>
    have h0 : C[0]'h = C.head hC.1 := (List.head_eq_getElem hC.1).symm
    rw [h0, Nat.add_zero]
  | succ idx ih =>
    have hstep := (hC.2.1 idx h).2
    rw [hstep, ih (by omega)]
    omega

private lemma symChain_nodup {q : ℕ} {C : List (Finset (Fin q))} (hC : IsSymChain C) :
    C.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hc := congrArg Finset.card hij
  rw [symChain_card_eq hC i.val i.isLt, symChain_card_eq hC j.val j.isLt] at hc
  exact Fin.ext (by omega)

private lemma symChain_length_eq {q : ℕ} {C : List (Finset (Fin q))} (hC : IsSymChain C) :
    2 * (C.head hC.1).card + C.length = q + 1 := by
  have hlast : C.getLast hC.1 = C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hC.1) (by decide)) :=
    List.getLast_eq_getElem hC.1
  have hcard := symChain_card_eq hC (C.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hC.1) (by decide))
  rw [← hlast] at hcard
  have hsym := hC.2.2 hC.1
  have hpos := List.length_pos_of_ne_nil hC.1
  omega

private lemma symChain_mem_card_iff {q : ℕ} {C : List (Finset (Fin q))} (hC : IsSymChain C) (j : ℕ) :
    (∃ s ∈ C, s.card = j) ↔ (C.head hC.1).card ≤ j ∧ j ≤ (C.getLast hC.1).card := by
  have hlen := symChain_length_eq hC
  have hsym := hC.2.2 hC.1
  have hpos := List.length_pos_of_ne_nil hC.1
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
    rw [symChain_card_eq hC idx hidx]
    omega
  · rintro ⟨hlo, hhi⟩
    let idx := j - (C.head hC.1).card
    have hidx : idx < C.length := by omega
    refine ⟨C[idx]'hidx, List.getElem_mem hidx, ?_⟩
    rw [symChain_card_eq hC idx hidx]
    omega

private lemma symChain_card_at_most_one {q : ℕ} {C : List (Finset (Fin q))} (hC : IsSymChain C)
    {s t : Finset (Fin q)} (hs : s ∈ C) (ht : t ∈ C) (heq : s.card = t.card) : s = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  rw [symChain_card_eq hC i hi, symChain_card_eq hC j hj] at heq
  have hij : i = j := by omega
  subst hij; rfl

private lemma exists_scd (q : ℕ) :
    ∃ 𝒞 : List (List (Finset (Fin q))),
      (∀ C ∈ 𝒞, IsSymChain C) ∧
      (∀ s : Finset (Fin q), (𝒞.flatten).count s = 1) := by
  induction q with
  | zero =>
    refine ⟨[[∅]], ?_, ?_⟩
    · intro C hC
      simp only [List.mem_singleton] at hC
      subst hC
      refine ⟨by simp, fun idx h => by simp at h, fun _ => by simp⟩
    · intro s
      have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
      subst hs; simp
  | succ q ih =>
    obtain ⟨𝒞, h𝒞_sym, h𝒞_cnt⟩ := ih
    let emb : Fin q ↪ Fin (q + 1) := Fin.castSuccEmb
    let lift0 : Finset (Fin q) → Finset (Fin (q + 1)) := Finset.map emb
    let lift1 : Finset (Fin q) → Finset (Fin (q + 1)) := fun s => insert (Fin.last q) (s.map emb)
    have hlast_not : ∀ s : Finset (Fin q), Fin.last q ∉ lift0 s := by
      intro s hm
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hm
      exact Fin.castSucc_ne_last x hx
    have hcard0 : ∀ s : Finset (Fin q), (lift0 s).card = s.card := fun s => Finset.card_map emb
    have hcard1 : ∀ s : Finset (Fin q), (lift1 s).card = s.card + 1 := fun s => by
      dsimp only [lift1]
      rw [Finset.card_insert_of_notMem (hlast_not s), Finset.card_map]
    have hsub0 : ∀ s t : Finset (Fin q), s ⊆ t → lift0 s ⊆ lift0 t := fun _ _ h => Finset.map_subset_map.mpr h
    have hsub1 : ∀ s t : Finset (Fin q), s ⊆ t → lift1 s ⊆ lift1 t := fun _ _ h =>
      Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h)
    let expand : List (Finset (Fin q)) → List (List (Finset (Fin (q + 1)))) := fun C =>
      if h : C = [] then []
      else
        let c1 := C.map lift0 ++ [lift1 (C.getLast h)]
        let c2 := C.dropLast.map lift1
        if c2 = [] then [c1] else [c1, c2]
    refine ⟨(𝒞.map expand).flatten, ?_, ?_⟩
    · intro C' hC'
      rw [List.mem_flatten] at hC'
      obtain ⟨grp, hgrp, hC'in⟩ := hC'
      rw [List.mem_map] at hgrp
      obtain ⟨C, hC_in, rfl⟩ := hgrp
      have hC := h𝒞_sym C hC_in
      dsimp only [expand] at hC'in
      rw [dif_neg hC.1] at hC'in
      let c1 := C.map lift0 ++ [lift1 (C.getLast hC.1)]
      let c2 := C.dropLast.map lift1
      have hmem : C' = c1 ∨ (c2 ≠ [] ∧ C' = c2) := by
        by_cases h2 : c2 = []
        · rw [if_pos h2] at hC'in; simp only [List.mem_singleton] at hC'in; exact Or.inl hC'in
        · rw [if_neg h2] at hC'in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC'in
          rcases hC'in with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, rfl⟩
      rcases hmem with rfl | ⟨hc2_ne, rfl⟩
      · have hc1_ne : c1 ≠ [] := by simp [c1]
        refine ⟨hc1_ne, ?_, ?_⟩
        · intro idx hidx
          have hlen1 : c1.length = C.length + 1 := by simp [c1]
          have hmlen : (C.map lift0).length = C.length := List.length_map _
          by_cases hlt : idx + 1 < C.length
          · have hg0 : c1[idx]'(by omega) = lift0 (C[idx]'(by omega)) := by
              dsimp only [c1]
              rw [List.getElem_append_left (by omega), List.getElem_map]
            have hg1 : c1[idx + 1]'hidx = lift0 (C[idx + 1]'hlt) := by
              dsimp only [c1]
              rw [List.getElem_append_left (by omega), List.getElem_map]
            rw [hg0, hg1, hcard0, hcard0]
            exact ⟨hsub0 _ _ (hC.2.1 idx hlt).1, (hC.2.1 idx hlt).2⟩
          · have hidx_eq : idx = C.length - 1 := by omega
            have hpos := List.length_pos_of_ne_nil hC.1
            have hg0 : c1[idx]'(by omega) = lift0 (C.getLast hC.1) := by
              rw [List.getLast_eq_getElem]
              dsimp only [c1]
              rw [List.getElem_append_left (by omega), List.getElem_map]
              congr 1; congr 1
            have hg1 : c1[idx + 1]'hidx = lift1 (C.getLast hC.1) := by
              have hge : (C.map lift0).length ≤ idx + 1 := by omega
              dsimp only [c1]
              rw [List.getElem_append_right hge]
              have hz : idx + 1 - (C.map lift0).length = 0 := by omega
              simp [hz]
            rw [hg0, hg1, hcard0, hcard1]
            exact ⟨Finset.subset_insert _ _, rfl⟩
        · intro _
          have hhead : c1.head hc1_ne = lift0 (C.head hC.1) := by
            cases C with
            | nil => exact (hC.1 rfl).elim
            | cons a as => simp [c1]
          have hlast : c1.getLast hc1_ne = lift1 (C.getLast hC.1) := by
            dsimp only [c1]; exact List.getLast_append_singleton (C.map lift0)
          rw [hhead, hlast, hcard0, hcard1]
          have := hC.2.2 hC.1; omega
      · have hdl_ne : C.dropLast ≠ [] := fun h => hc2_ne (by dsimp only [c2]; rw [h]; rfl)
        have hlenC : 2 ≤ C.length := by
          cases C with
          | nil => exact (hC.1 rfl).elim
          | cons a as =>
            cases as with
            | nil => simp at hdl_ne
            | cons b bs => simp
        refine ⟨hc2_ne, ?_, ?_⟩
        · intro idx hidx
          have hlen2 : c2.length = C.length - 1 := by simp [c2]
          have hg0 : c2[idx]'(by omega) = lift1 (C[idx]'(by omega)) := by
            simp [c2, List.getElem_dropLast]
          have hg1 : c2[idx + 1]'hidx = lift1 (C[idx + 1]'(by omega)) := by
            simp [c2, List.getElem_dropLast]
          rw [hg0, hg1, hcard1, hcard1]
          have hst := hC.2.1 idx (by omega)
          exact ⟨hsub1 _ _ hst.1, by omega⟩
        · intro _
          have hhead : c2.head hc2_ne = lift1 (C.head hC.1) := by
            cases C with
            | nil => exact (hC.1 rfl).elim
            | cons a as =>
              cases as with
              | nil => simp at hdl_ne
              | cons b bs => simp [c2]
          have hlast : c2.getLast hc2_ne = lift1 (C[C.length - 2]'(by omega)) := by
            rw [List.getLast_eq_getElem]
            have hdl_len : (C.dropLast.map lift1).length = C.length - 1 := by simp
            dsimp only [c2]
            rw [List.getElem_map, List.getElem_dropLast]
            congr 1; congr 1; omega
          rw [hhead, hlast, hcard1, hcard1]
          have hclast := symChain_card_eq hC (C.length - 2) (by omega)
          have hlen_eq := symChain_length_eq hC
          omega
    · intro S
      have hflat : ∀ (L : List (List (Finset (Fin q)))),
          ((L.map expand).flatten.flatten).count S =
          (L.flatten.map lift0).count S + (L.flatten.map lift1).count S := by
        intro L
        induction L with
        | nil => simp
        | cons C Cs ihL =>
          simp only [List.map_cons, List.flatten_cons, List.flatten_append, List.count_append, List.map_append]
          rw [ihL]
          by_cases hC0 : C = []
          · subst hC0; simp [expand]
          · have hsplit : (expand C).flatten.count S = (C.map lift0).count S + (C.map lift1).count S := by
              dsimp only [expand]
              rw [dif_neg hC0]
              have hCeq : C = C.dropLast ++ [C.getLast hC0] := (List.dropLast_append_getLast hC0).symm
              by_cases h2 : C.dropLast.map lift1 = []
              · rw [if_pos h2]
                have hdl0 : C.dropLast = [] := List.map_eq_nil_iff.mp h2
                have h1 : (C.map lift1).count S = ([lift1 (C.getLast hC0)]).count S := by
                  conv_lhs => rw [hCeq, hdl0]
                  simp
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append, h1]
              · rw [if_neg h2]
                have h1 : (C.map lift1).count S = (C.dropLast.map lift1).count S + ([lift1 (C.getLast hC0)]).count S := by
                  conv_lhs => rw [hCeq]
                  simp only [List.map_append, List.map_cons, List.map_nil, List.count_append]
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append, h1]
                omega
            omega
      rw [hflat 𝒞]
      by_cases hlast : Fin.last q ∈ S
      · let s : Finset (Fin q) := (S.erase (Fin.last q)).preimage emb (fun _ _ _ _ h => emb.injective h)
        have hS_eq : S = lift1 s := by
          ext x
          simp only [lift1, Finset.mem_insert, Finset.mem_map]
          by_cases hx : x = Fin.last q
          · subst hx; simp [hlast]
          · have hxlt : x.val < q := by have := x.isLt; have : x.val ≠ q := fun h => hx (Fin.ext h); omega
            have hxemb : emb ⟨x.val, hxlt⟩ = x := Fin.ext rfl
            constructor
            · intro hxS
              right
              refine ⟨⟨x.val, hxlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨by rw [hxemb]; exact hx, by rw [hxemb]; exact hxS⟩), hxemb⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact (hx rfl).elim
              · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
        have h0_zero : (𝒞.flatten.map lift0).count S = 0 := by
          rw [List.count_eq_zero]
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨t, _, ht⟩ := hm
          exact hlast_not t (ht.symm ▸ hlast)
        have h1_eq : (𝒞.flatten.map lift1).count S = 𝒞.flatten.count s := by
          rw [hS_eq]
          have hinj1 : Function.Injective lift1 := by
            intro a b hab
            ext x
            have hx := Finset.ext_iff.mp hab (emb x)
            simp only [lift1, emb, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_ne_last, false_or] at hx
            constructor
            · intro ha
              obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, ha, rfl⟩
              exact Fin.castSucc_injective q hyx ▸ hy
            · intro hb
              obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, hb, rfl⟩
              exact Fin.castSucc_injective q hyx ▸ hy
          exact List.count_map_of_injective _ _ hinj1 _
        rw [h0_zero, zero_add, h1_eq, h𝒞_cnt s]
      · let s : Finset (Fin q) := S.preimage emb (fun _ _ _ _ h => emb.injective h)
        have hS_eq : S = lift0 s := by
          ext x
          simp only [lift0, Finset.mem_map]
          constructor
          · intro hxS
            have hxne : x ≠ Fin.last q := fun h => hlast (h ▸ hxS)
            have hxlt : x.val < q := by have := x.isLt; have : x.val ≠ q := fun h => hxne (Fin.ext h); omega
            have hxemb : emb ⟨x.val, hxlt⟩ = x := Fin.ext rfl
            refine ⟨⟨x.val, hxlt⟩, Finset.mem_preimage.mpr (by rw [hxemb]; exact hxS), hxemb⟩
          · rintro ⟨y, hy, rfl⟩
            exact Finset.mem_preimage.mp hy
        have h1_zero : (𝒞.flatten.map lift1).count S = 0 := by
          rw [List.count_eq_zero]
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨t, _, ht⟩ := hm
          exact hlast (ht ▸ Finset.mem_insert_self _ _)
        have h0_eq : (𝒞.flatten.map lift0).count S = 𝒞.flatten.count s := by
          rw [hS_eq]
          have hinj0 : Function.Injective lift0 := Finset.map_injective emb
          exact List.count_map_of_injective _ _ hinj0 _
        rw [h1_zero, add_zero, h0_eq, h𝒞_cnt s]

private def insertByLen {α : Type*} (x : List α) : List (List α) → List (List α)
  | [] => [x]
  | y :: ys => if y.length ≤ x.length then x :: y :: ys else y :: insertByLen x ys

private def sortByLen {α : Type*} : List (List α) → List (List α)
  | [] => []
  | x :: xs => insertByLen x (sortByLen xs)

private lemma insertByLen_perm {α : Type*} (x : List α) (l : List (List α)) :
    (insertByLen x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp only [insertByLen]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortByLen_perm {α : Type*} (l : List (List α)) : (sortByLen l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertByLen_perm x (sortByLen xs)).trans (List.Perm.cons x ih)

private lemma insertByLen_sorted {α : Type*} (x : List α) (l : List (List α))
    (hl : l.Pairwise (fun a b => b.length ≤ a.length)) :
    (insertByLen x l).Pairwise (fun a b => b.length ≤ a.length) := by
  induction l with
  | nil => simp [insertByLen]
  | cons y ys ih =>
    dsimp only [insertByLen]
    rw [List.pairwise_cons] at hl
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzy
      · exact hle
      · exact (hl.1 z hzy).trans hle
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hzm : z ∈ x :: ys := (insertByLen_perm x ys).subset hz
      simp only [List.mem_cons] at hzm
      rcases hzm with rfl | hzy
      · omega
      · exact hl.1 z hzy

private lemma sortByLen_sorted {α : Type*} (l : List (List α)) :
    (sortByLen l).Pairwise (fun a b => b.length ≤ a.length) := by
  induction l with
  | nil => simp [sortByLen]
  | cons x xs ih => exact insertByLen_sorted x (sortByLen xs) ih

private lemma exists_single_chain {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    let H := (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
    ∃ B : Fin (H + 1) → Fin m → Finset (Fin q),
      (∀ t i, (B t i).Nonempty) ∧
      (∀ (t : Fin H) i, B t.castSucc i ⊆ B t.succ i) ∧
      (∀ (t : Fin H), ∃ S : Finset (Fin q),
        (∀ i, ¬ Disjoint (B t.succ i) S) ∧ ¬ (∀ i, ¬ Disjoint (B t.castSucc i) S)) := by
  classical
  intro H
  obtain ⟨𝒞, h𝒞_sym, h𝒞_cnt⟩ := exists_scd q
  let strip : List (Finset (Fin q)) → List (Finset (Fin q)) :=
    fun C => C.filter (fun s => 1 ≤ s.card ∧ s.card < q)
  let 𝒞0 : List (List (Finset (Fin q))) := (𝒞.map strip).filter (fun C => C ≠ [])
  let 𝒞s : List (List (Finset (Fin q))) := sortByLen 𝒞0
  have h𝒞s_perm : 𝒞s.Perm 𝒞0 := sortByLen_perm 𝒞0
  have h𝒞s_sorted : 𝒞s.Pairwise (fun a b => b.length ≤ a.length) := sortByLen_sorted 𝒞0
  have hstrip_prop : ∀ C ∈ 𝒞,
      (∀ s ∈ strip C, 1 ≤ s.card ∧ s.card < q) ∧
      (∀ a b, (h : a < b) → (hb : b < (strip C).length) →
        (strip C)[a]'(by omega) ⊂ (strip C)[b]'hb) ∧
      (∀ j, 1 ≤ j → j < q →
        ((∃ s ∈ strip C, s.card = j) ↔ (strip C).length ≥ max (q + 1 - 2 * j) (2 * j + 1 - q))) := by
    intro C hC_in
    have hC := h𝒞_sym C hC_in
    have hlenC := symChain_length_eq hC
    have hsub_all : ∀ a b, (h : a < b) → (hb : b < C.length) → C[a]'(by omega) ⊂ C[b]'hb := by
      intro a b hab hb
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
      have aux : ∀ d (hk : a + 1 + d < C.length), C[a]'(by omega) ⊂ C[a + 1 + d]'hk := by
        intro d
        induction d with
        | zero =>
          intro hk
          have hs := hC.2.1 a hk
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, fun he => by
            have hc1 : (C[a]'(by omega)).card = (C[a + 1]'hk).card := by simpa [Nat.add_zero] using congrArg Finset.card he
            have hc2 := hs.2; omega⟩
        | succ d ihd =>
          intro hk
          have h1 := ihd (by omega)
          have h2 := hC.2.1 (a + 1 + d) (by omega)
          have h2' : C[a + 1 + d]'(by omega) ⊂ C[a + 1 + (d + 1)]'hk :=
            Finset.ssubset_iff_subset_ne.mpr ⟨h2.1, fun he => by
              have hc1 : (C[a + 1 + d]'(by omega)).card = (C[a + 1 + d + 1]'(by omega)).card := by
                simpa [Nat.add_assoc] using congrArg Finset.card he
              have hc2 := h2.2; omega⟩
          exact h1.trans h2'
      have hfin : a + 1 + d = b := by omega
      simpa [hfin] using aux d (by omega)
    have hstrip_eq : ∀ j, 1 ≤ j → j < q → ((∃ s ∈ strip C, s.card = j) ↔ (∃ s ∈ C, s.card = j)) := by
      intro j hj1 hjq
      simp only [strip, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨s, ⟨hs, _⟩, rfl⟩; exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, ⟨hs, hj1, hjq⟩, rfl⟩
    have hstrip_len : (strip C).length = if (C.head hC.1).card = 0 then C.length - 2 else C.length := by
      by_cases h0 : (C.head hC.1).card = 0
      · rw [if_pos h0]
        have hlen_ge2 : 2 ≤ C.length ∨ q = 1 := by omega
        have hfilt : ∀ i (hi : i < C.length),
            (1 ≤ (C[i]'hi).card ∧ (C[i]'hi).card < q) ↔ (0 < i ∧ i + 1 < C.length) := by
          intro i hi
          rw [symChain_card_eq hC i hi, h0, zero_add]
          omega
        have hcnt : (strip C).length = ((List.range C.length).filter (fun i => decide (0 < i ∧ i + 1 < C.length))).length := by
          have hmap : C = (List.finRange C.length).map (fun i => C[i.val]'i.isLt) := by
            apply List.ext_getElem (by simp)
            intro i h1 h2; simp
          conv_lhs => rw [hmap]
          dsimp only [strip]
          rw [List.filter_map, List.length_map]
          dsimp only [Function.comp_def]
          have hfin_eq : (List.finRange C.length).filter (fun i => decide (1 ≤ (C[i.val]'i.isLt).card ∧ (C[i.val]'i.isLt).card < q)) =
              (List.finRange C.length).filter (fun i => decide (0 < i.val ∧ i.val + 1 < C.length)) := by
            congr 1; funext i; simp only [hfilt i.val i.isLt]
          rw [hfin_eq]
          have hrmap : List.range C.length = (List.finRange C.length).map Fin.val := by
            apply List.ext_getElem (by simp)
            intro i h1 h2; simp
          rw [hrmap, List.filter_map, List.length_map]
          rfl
        rw [hcnt]
        have hrange_filt : ∀ L : ℕ, ((List.range L).filter (fun i => decide (0 < i ∧ i + 1 < L))).length = L - 2 := by
          intro L
          cases L with
          | zero => simp
          | succ L =>
            cases L with
            | zero => simp
            | succ L =>
              have hset : (List.range (L + 2)).filter (fun i => decide (0 < i ∧ i + 1 < L + 2)) =
                  (List.range L).map (· + 1) := by
                have hr : List.range (L + 2) = 0 :: ((List.range L).map (· + 1) ++ [L + 1]) := by
                  rw [List.range_succ, List.range_succ_eq_map]; simp
                rw [hr, List.filter_cons, if_neg (by simp), List.filter_append]
                have hf1 : ((List.range L).map (· + 1)).filter (fun i => decide (0 < i ∧ i + 1 < L + 2)) =
                    (List.range L).map (· + 1) := by
                  rw [List.filter_eq_self]
                  intro x hx; rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
                  rw [List.mem_range] at ha; simp; omega
                have hf2 : ([L + 1]).filter (fun i => decide (0 < i ∧ i + 1 < L + 2)) = [] := by simp
                rw [hf1, hf2, List.append_nil]
              rw [hset, List.length_map, List.length_range]; omega
        exact hrange_filt C.length
      · rw [if_neg h0]
        have hall : ∀ s ∈ C, 1 ≤ s.card ∧ s.card < q := by
          intro s hs
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
          rw [symChain_card_eq hC idx hidx]
          omega
        have heq : strip C = C := List.filter_eq_self.mpr fun s hs => decide_eq_true (hall s hs)
        rw [heq]
    refine ⟨fun s hs => by simp only [strip, List.mem_filter, decide_eq_true_eq] at hs; exact hs.2, ?_, ?_⟩
    · have hpwC : C.Pairwise (· ⊂ ·) := by
        rw [List.pairwise_iff_getElem]
        exact fun a b ha hb hab => hsub_all a b hab hb
      have hpwS : (strip C).Pairwise (· ⊂ ·) := hpwC.filter _
      rw [List.pairwise_iff_getElem] at hpwS
      exact fun a b hab hb => hpwS a b (by omega) hb hab
    · intro j hj1 hjq
      rw [hstrip_eq j hj1 hjq, symChain_mem_card_iff hC j, hstrip_len]
      have hsym := hC.2.2 hC.1
      by_cases h0 : (C.head hC.1).card = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; omega
  -- Every s with 1 ≤ s.card < q appears in 𝒞s.flatten exactly once
  have h𝒞s_cnt : ∀ s : Finset (Fin q), 1 ≤ s.card → s.card < q → 𝒞s.flatten.count s = 1 := by
    intro s hs1 hsq
    have hperm_flat : 𝒞s.flatten.Perm 𝒞0.flatten := List.Perm.flatten h𝒞s_perm
    rw [hperm_flat.count_eq]
    have h0_eq : 𝒞0.flatten = (𝒞.map strip).flatten := by
      have aux : ∀ L : List (List (Finset (Fin q))), (L.filter (fun C => decide (C ≠ []))).flatten = L.flatten := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih =>
          by_cases ha : a = []
          · subst ha
            rw [List.filter_cons, if_neg (by simp), List.flatten_cons, List.nil_append, ih]
          · rw [List.filter_cons, if_pos (by simp [ha]), List.flatten_cons, List.flatten_cons, ih]
      exact aux (𝒞.map strip)
    rw [h0_eq]
    have hflat_strip : (𝒞.map strip).flatten = 𝒞.flatten.filter (fun t => decide (1 ≤ t.card ∧ t.card < q)) := by
      have aux : ∀ L : List (List (Finset (Fin q))),
          (L.map strip).flatten = L.flatten.filter (fun t => decide (1 ≤ t.card ∧ t.card < q)) := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih => simp [strip, List.filter_append, ih]
      exact aux 𝒞
    rw [hflat_strip]
    have hcnt_f : ∀ l : List (Finset (Fin q)),
        (l.filter (fun t => decide (1 ≤ t.card ∧ t.card < q))).count s = l.count s := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.filter_cons]
        by_cases hx : 1 ≤ x.card ∧ x.card < q
        · rw [if_pos (decide_eq_true hx), List.count_cons, List.count_cons, ih]
        · rw [if_neg (by rw [decide_eq_true_eq]; exact hx), List.count_cons, ih]
          have hne : x ≠ s := fun h => hx (h ▸ ⟨hs1, hsq⟩)
          simp [hne]
    rw [hcnt_f, h𝒞_cnt s]
  have h𝒞s_mem_orig : ∀ C' ∈ 𝒞s, ∃ C ∈ 𝒞, C' = strip C ∧ C' ≠ [] := by
    intro C' hC'
    have hm0 := h𝒞s_perm.subset hC'
    simp only [𝒞0, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm0
    obtain ⟨⟨C, hC, rfl⟩, hne⟩ := hm0
    exact ⟨C, hC, rfl, hne⟩
  -- Take top m chains from 𝒞s
  let topM := 𝒞s.take m
  have hsum_len : (topM.map List.length).sum = H := by
    have hlevel_count : ∀ j, 1 ≤ j → j < q →
        (𝒞s.filter (fun C' => decide (∃ s ∈ C', s.card = j))).length = Nat.choose q j := by
      intro j hj1 hjq
      have hcard_sets : (Finset.univ.filter (fun s : Finset (Fin q) => s.card = j)).card = Nat.choose q j := by
        have hp : (Finset.univ : Finset (Fin q)).powerset = Finset.univ := Finset.powerset_univ
        rw [← hp, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_sets]
      have hsum_flat : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin q) => s.card = j), 𝒞s.flatten.count s =
          (Finset.univ.filter (fun s : Finset (Fin q) => s.card = j)).card := by
        rw [Finset.sum_congr rfl fun s hs => h𝒞s_cnt s (by have := (Finset.mem_filter.mp hs).2; omega)
          (by have := (Finset.mem_filter.mp hs).2; omega)]
        simp
      rw [← hsum_flat]
      have hcount_chain : ∀ C' ∈ 𝒞s,
          (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin q) => s.card = j), C'.count s) =
          if ∃ s ∈ C', s.card = j then 1 else 0 := by
        intro C' hC'
        obtain ⟨C, hC_in, rfl, _⟩ := h𝒞s_mem_orig C' hC'
        have hC := h𝒞_sym C hC_in
        have hnd : (strip C).Nodup := (symChain_nodup hC).filter _
        by_cases hex : ∃ s ∈ strip C, s.card = j
        · rw [if_pos hex]
          obtain ⟨s0, hs0_in, hs0_card⟩ := hex
          rw [Finset.sum_eq_single s0]
          · exact List.count_eq_one_of_mem hnd hs0_in
          · intro s hs hne
            rw [List.count_eq_zero]
            intro hm
            have hs_inC : s ∈ C := (List.mem_filter.mp hm).1
            have hs0_inC : s0 ∈ C := (List.mem_filter.mp hs0_in).1
            exact hne (symChain_card_at_most_one hC hs_inC hs0_inC ((Finset.mem_filter.mp hs).2.trans hs0_card.symm))
          · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_card⟩)).elim
        · rw [if_neg hex]
          refine Finset.sum_eq_zero fun s hs => ?_
          rw [List.count_eq_zero]
          intro hm; exact hex ⟨s, hm, (Finset.mem_filter.mp hs).2⟩
      have hsum_chains : ∀ L : List (List (Finset (Fin q))),
          (∀ C' ∈ L, (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin q) => s.card = j), C'.count s) =
            if ∃ s ∈ C', s.card = j then 1 else 0) →
          (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin q) => s.card = j), L.flatten.count s) =
          (L.filter (fun C' => decide (∃ s ∈ C', s.card = j))).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ihL =>
          intro hL
          simp only [List.flatten_cons, List.count_append, Finset.sum_add_distrib]
          rw [hL a (by simp), ihL (fun C' hC' => hL C' (by simp [hC']))]
          by_cases ha : ∃ s ∈ a, s.card = j
          · simp [ha]; omega
          · simp [ha]
      exact (hsum_chains 𝒞s hcount_chain).symm
    have htake_level : ∀ j, 1 ≤ j → j < q →
        (topM.filter (fun C' => decide (∃ s ∈ C', s.card = j))).length = min m (Nat.choose q j) := by
      intro j hj1 hjq
      let thresh := max (q + 1 - 2 * j) (2 * j + 1 - q)
      have hiff_len : ∀ C' ∈ 𝒞s, (∃ s ∈ C', s.card = j) ↔ thresh ≤ C'.length := by
        intro C' hC'
        obtain ⟨C, hC_in, rfl, _⟩ := h𝒞s_mem_orig C' hC'
        exact (hstrip_prop C hC_in).2.2 j hj1 hjq
      have hfilt_eq1 : 𝒞s.filter (fun C' => decide (∃ s ∈ C', s.card = j)) =
          𝒞s.filter (fun C' => decide (thresh ≤ C'.length)) := by
        have aux : ∀ L : List (List (Finset (Fin q))),
            (∀ C' ∈ L, (∃ s ∈ C', s.card = j) ↔ thresh ≤ C'.length) →
            L.filter (fun C' => decide (∃ s ∈ C', s.card = j)) =
            L.filter (fun C' => decide (thresh ≤ C'.length)) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a as ih =>
            intro hL
            simp only [List.filter_cons, ih (fun c hc => hL c (by simp [hc]))]
            by_cases h1 : thresh ≤ a.length
            · rw [if_pos (decide_eq_true ((hL a (by simp)).mpr h1)), if_pos (decide_eq_true h1)]
            · rw [if_neg (by simp [(hL a (by simp)).not, h1]), if_neg (by simp [h1])]
        exact aux 𝒞s hiff_len
      have hfilt_eq2 : topM.filter (fun C' => decide (∃ s ∈ C', s.card = j)) =
          topM.filter (fun C' => decide (thresh ≤ C'.length)) := by
        have aux : ∀ L : List (List (Finset (Fin q))),
            (∀ C' ∈ L, (∃ s ∈ C', s.card = j) ↔ thresh ≤ C'.length) →
            L.filter (fun C' => decide (∃ s ∈ C', s.card = j)) =
            L.filter (fun C' => decide (thresh ≤ C'.length)) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a as ih =>
            intro hL
            simp only [List.filter_cons, ih (fun c hc => hL c (by simp [hc]))]
            by_cases h1 : thresh ≤ a.length
            · rw [if_pos (decide_eq_true ((hL a (by simp)).mpr h1)), if_pos (decide_eq_true h1)]
            · rw [if_neg (by simp [(hL a (by simp)).not, h1]), if_neg (by simp [h1])]
        exact aux topM (fun c hc => hiff_len c (List.mem_of_mem_take hc))
      rw [hfilt_eq2, ← hlevel_count j hj1 hjq, hfilt_eq1]
      have hsorted_take : ∀ (L : List (List (Finset (Fin q)))) (k : ℕ),
          L.Pairwise (fun a b => b.length ≤ a.length) →
          ((L.take k).filter (fun C' => decide (thresh ≤ C'.length))).length =
          min k (L.filter (fun C' => decide (thresh ≤ C'.length))).length := by
        intro L
        induction L with
        | nil => intro k _; simp
        | cons a as ih =>
          intro k hpw
          rw [List.pairwise_cons] at hpw
          cases k with
          | zero => simp
          | succ k =>
            simp only [List.take_succ_cons, List.filter_cons]
            by_cases ha : thresh ≤ a.length
            · rw [if_pos (decide_eq_true ha), if_pos (decide_eq_true ha), List.length_cons, List.length_cons]
              rw [ih k hpw.2]; omega
            · rw [if_neg (by simp [ha]), if_neg (by simp [ha])]
              have hrest0 : as.filter (fun C' => decide (thresh ≤ C'.length)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro b hb
                have hle := hpw.1 b hb
                simp; omega
              have htake0 : (as.take k).filter (fun C' => decide (thresh ≤ C'.length)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro b hb
                have hle := hpw.1 b (List.mem_of_mem_take hb)
                simp; omega
              rw [hrest0, htake0]; simp
      exact hsorted_take 𝒞s m h𝒞s_sorted
    have hsum_top : (topM.map List.length).sum =
        ∑ j ∈ Finset.Ico 1 q, (topM.filter (fun C' => decide (∃ s ∈ C', s.card = j))).length := by
      have hchain_len : ∀ C' ∈ topM,
          C'.length = ∑ j ∈ Finset.Ico 1 q, if ∃ s ∈ C', s.card = j then 1 else 0 := by
        intro C' hC'
        obtain ⟨C, hC_in, rfl, _⟩ := h𝒞s_mem_orig C' (List.mem_of_mem_take hC')
        have hC := h𝒞_sym C hC_in
        have hnd : (strip C).Nodup := (symChain_nodup hC).filter _
        have hcard_inj : ((strip C).map Finset.card).Nodup := by
          rw [List.nodup_map_iff_inj_on hnd]
          intro a ha b hb heq
          exact symChain_card_at_most_one hC (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 heq
        have hsub : ((strip C).map Finset.card).toFinset ⊆ Finset.Ico 1 q := by
          intro j hj
          rw [List.mem_toFinset, List.mem_map] at hj
          obtain ⟨s, hs, rfl⟩ := hj
          exact Finset.mem_Ico.mpr ((hstrip_prop C hC_in).1 s hs)
        have hfilt : (Finset.Ico 1 q).filter (fun j => ∃ s ∈ strip C, s.card = j) =
            ((strip C).map Finset.card).toFinset := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, List.mem_map]
          constructor
          · exact fun h => h.2
          · rintro ⟨s, hs, rfl⟩
            exact ⟨(hstrip_prop C hC_in).1 s hs, ⟨s, hs, rfl⟩⟩
        rw [← Finset.card_filter, hfilt, List.toFinset_card_of_nodup hcard_inj, List.length_map]
      have aux : ∀ L : List (List (Finset (Fin q))),
          (∀ C' ∈ L, C'.length = ∑ j ∈ Finset.Ico 1 q, if ∃ s ∈ C', s.card = j then 1 else 0) →
          (L.map List.length).sum = ∑ j ∈ Finset.Ico 1 q, (L.filter (fun C' => decide (∃ s ∈ C', s.card = j))).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rw [hL a (by simp), ih (fun c hc => hL c (by simp [hc])), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases ha : ∃ s ∈ a, s.card = j
          · simp [ha]; omega
          · simp [ha]
      exact aux topM hchain_len
    rw [hsum_top]
    exact Finset.sum_congr rfl fun j hj => htake_level j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  -- Turn topM into Fin m → List (Finset (Fin q))
  let chains0 : Fin m → List (Finset (Fin q)) := fun i => topM.getD i.val []
  have htopM_le : topM.length ≤ m := List.length_take_le m 𝒞s
  have hchains0_sum : (∑ i : Fin m, (chains0 i).length) = H := by
    rw [← hsum_len]
    have aux : ∀ L : List (List (Finset (Fin q))), L.length ≤ m →
        (∑ i : Fin m, (L.getD i.val []).length) = (L.map List.length).sum := by
      intro L hL
      have hsum_range : ∑ i : Fin m, (L.getD i.val []).length =
          ∑ i ∈ Finset.range m, (L.getD i []).length := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (L.getD i []).length) m]
      rw [hsum_range]
      have hsplit : ∑ i ∈ Finset.range m, (L.getD i []).length =
          ∑ i ∈ Finset.range L.length, (L.getD i []).length := by
        symm
        refine Finset.sum_subset (Finset.range_mono hL) fun i hi hni => ?_
        rw [Finset.mem_range] at hni
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hni)]; rfl
      rw [hsplit]
      clear hsum_range hsplit hL
      have aux2 : ∀ (L : List (List (Finset (Fin q)))),
          (∑ i ∈ Finset.range L.length, (L.getD i []).length) = (L.map List.length).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
          simp only [List.getD_cons_zero, List.getD_cons_succ, ih, Nat.add_comm]
      exact aux2 L
    exact aux topM htopM_le
  have hchains0_strict : ∀ i : Fin m, (chains0 i).Pairwise (· ⊂ ·) := by
    intro i
    dsimp only [chains0]
    by_cases hi : i.val < topM.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem : topM[i.val]'hi ∈ topM := List.getElem_mem hi
      obtain ⟨C, hC_in, heq, _⟩ := h𝒞s_mem_orig _ (List.mem_of_mem_take hmem)
      rw [heq, List.pairwise_iff_getElem]
      exact fun a b _ hb hab => (hstrip_prop C hC_in).2.1 a b hab hb
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
  have hchains0_proper : ∀ i : Fin m, ∀ s ∈ chains0 i, s.Nonempty ∧ s ≠ Finset.univ := by
    intro i s hs
    dsimp only [chains0] at hs
    by_cases hi : i.val < topM.length
    · rw [List.getD_eq_getElem _ _ hi] at hs
      have hmem : topM[i.val]'hi ∈ topM := List.getElem_mem hi
      obtain ⟨C, hC_in, heq, _⟩ := h𝒞s_mem_orig _ (List.mem_of_mem_take hmem)
      rw [heq] at hs
      have hbd := (hstrip_prop C hC_in).1 s hs
      exact ⟨Finset.card_pos.mp (by omega), fun hu => by subst hu; simp at hbd⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at hs; simp at hs
  have hchains0_disj : ∀ i j : Fin m, i ≠ j → ∀ s ∈ chains0 i, ∀ t ∈ chains0 j, s ≠ t := by
    intro i j hij s hs t ht heq
    subst heq
    dsimp only [chains0] at hs ht
    have hi : i.val < topM.length := by
      by_contra h; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)] at hs; simp at hs
    have hj : j.val < topM.length := by
      by_contra h; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)] at ht; simp at ht
    rw [List.getD_eq_getElem _ _ hi] at hs
    rw [List.getD_eq_getElem _ _ hj] at ht
    have hs_prop := hchains0_proper i s (by dsimp [chains0]; rw [List.getD_eq_getElem _ _ hi]; exact hs)
    have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hs_prop.1
    have hsq : s.card < q := by
      have hle : s.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ s
      rw [Finset.card_univ, Fintype.card_fin] at hle
      by_contra hge
      have heq_u : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
      exact hs_prop.2 heq_u
    have hcnt1 := h𝒞s_cnt s hs1 hsq
    have hcnt_le : topM.flatten.count s ≤ 𝒞s.flatten.count s := by
      have hsp : 𝒞s = topM ++ 𝒞s.drop m := (List.take_append_drop m 𝒞s).symm
      rw [hsp, List.flatten_append, List.count_append]; omega
    have hcnt_ge2 : 2 ≤ topM.flatten.count s := by
      have aux : ∀ (L : List (List (Finset (Fin q)))) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          a ≠ b → s ∈ L[a]'ha → s ∈ L[b]'hb → 2 ≤ L.flatten.count s := by
        intro L
        induction L with
        | nil => intro a _ ha; simp at ha
        | cons x xs ih =>
          intro a b ha hb hab hsa hsb
          simp only [List.length_cons] at ha hb
          simp only [List.flatten_cons, List.count_append]
          cases a with
          | zero =>
            cases b with
            | zero => exact (hab rfl).elim
            | succ b =>
              simp at hsa hsb
              have h1 : 1 ≤ x.count s := List.count_pos_iff.mpr hsa
              have h2 : 1 ≤ xs.flatten.count s := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨xs[b]'(by omega), List.getElem_mem _, hsb⟩)
              omega
          | succ a =>
            cases b with
            | zero =>
              simp at hsa hsb
              have h1 : 1 ≤ x.count s := List.count_pos_iff.mpr hsb
              have h2 : 1 ≤ xs.flatten.count s := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨xs[a]'(by omega), List.getElem_mem _, hsa⟩)
              omega
            | succ b =>
              simp at hsa hsb
              have h2 := ih a b (by omega) (by omega) (by omega) hsa hsb
              omega
      exact aux topM i.val j.val hi hj (fun h => hij (Fin.ext h)) hs ht
    omega
  -- Walk chains0 one minimal element at a time by induction on K = ∑ i, (chains i).length
  have walk : ∀ K : ℕ, ∀ chains : Fin m → List (Finset (Fin q)),
      (∑ i : Fin m, (chains i).length) = K →
      (∀ i, (chains i).Pairwise (· ⊂ ·)) →
      (∀ i, ∀ s ∈ chains i, s.Nonempty ∧ s ≠ Finset.univ) →
      (∀ i j, i ≠ j → ∀ s ∈ chains i, ∀ t ∈ chains j, s ≠ t) →
      ∃ B : Fin (K + 1) → Fin m → Finset (Fin q),
        (∀ i, B 0 i = (chains i).headD Finset.univ) ∧
        (∀ t i, (B t i).Nonempty) ∧
        (∀ (t : Fin K) i, B t.castSucc i ⊆ B t.succ i) ∧
        (∀ (t : Fin K), ∃ S : Finset (Fin q),
          (∀ i, ¬ Disjoint (B t.succ i) S) ∧ ¬ (∀ i, ¬ Disjoint (B t.castSucc i) S)) := by
    intro K
    induction K with
    | zero =>
      intro chains hsum _ _ _
      have hall0 : ∀ i, chains i = [] := by
        intro i
        have hle : (chains i).length ≤ ∑ j : Fin m, (chains j).length :=
          Finset.single_le_sum (f := fun j => (chains j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hsum] at hle
        exact List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨fun _ _ => Finset.univ, fun i => by simp [hall0 i],
        fun _ _ => ⟨⟨0, hq⟩, Finset.mem_univ _⟩, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    | succ K ih =>
      intro chains hsum hstr hprop hdisj
      let nonemp := Finset.univ.filter (fun i : Fin m => chains i ≠ [])
      have hne : nonemp.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have h0 : ∑ i : Fin m, (chains i).length = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hni : i ∉ nonemp := by rw [hem]; exact Finset.notMem_empty i
          simp only [nonemp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
          simp [hni]
        omega
      obtain ⟨i0, hi0_mem, hi0_min⟩ :=
        Finset.exists_min_image nonemp (fun i => ((chains i).headD Finset.univ).card) hne
      have hi0_ne : chains i0 ≠ [] := (Finset.mem_filter.mp hi0_mem).2
      let a := (chains i0).head hi0_ne
      have ha_hd : (chains i0).headD Finset.univ = a := by
        cases hci : chains i0 with
        | nil => exact (hi0_ne hci).elim
        | cons x xs => simp [a, hci]
      have ha_in : a ∈ chains i0 := List.head_mem hi0_ne
      let chains' : Fin m → List (Finset (Fin q)) := fun i => if i = i0 then (chains i0).tail else chains i
      have hsum' : ∑ i : Fin m, (chains' i).length = K := by
        have h1 : (chains i0).length = (chains i0).tail.length + 1 := by
          cases hci : chains i0 with
          | nil => exact (hi0_ne hci).elim
          | cons x xs => simp
        have hdiff : ∑ i : Fin m, (chains i).length = (∑ i : Fin m, (chains' i).length) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => (chains i).length) (Finset.mem_univ i0),
              ← Finset.add_sum_erase Finset.univ (fun i => (chains' i).length) (Finset.mem_univ i0)]
          have hrest : ∑ i ∈ Finset.univ.erase i0, (chains i).length =
              ∑ i ∈ Finset.univ.erase i0, (chains' i).length := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [chains', (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [chains', ↓reduceIte]; omega
        omega
      have hstr' : ∀ i, (chains' i).Pairwise (· ⊂ ·) := by
        intro i; dsimp only [chains']; split_ifs with h
        · exact (hstr i0).tail
        · exact hstr i
      have hprop' : ∀ i, ∀ s ∈ chains' i, s.Nonempty ∧ s ≠ Finset.univ := by
        intro i s hs; dsimp only [chains'] at hs; split_ifs at hs with h
        · exact hprop i0 s (List.mem_of_mem_tail hs)
        · exact hprop i s hs
      have hdisj' : ∀ i j, i ≠ j → ∀ s ∈ chains' i, ∀ t ∈ chains' j, s ≠ t := by
        intro i j hij s hs t ht
        have hs0 : s ∈ chains i := by
          dsimp only [chains'] at hs; split_ifs at hs with h
          · subst h; exact List.mem_of_mem_tail hs
          · exact hs
        have ht0 : t ∈ chains j := by
          dsimp only [chains'] at ht; split_ifs at ht with h
          · subst h; exact List.mem_of_mem_tail ht
          · exact ht
        exact hdisj i j hij s hs0 t ht0
      obtain ⟨B', hB'0, hB'ne, hB'mono, hB'sep⟩ := ih chains' hsum' hstr' hprop' hdisj'
      let B0 : Fin m → Finset (Fin q) := fun i => (chains i).headD Finset.univ
      let B : Fin (K + 2) → Fin m → Finset (Fin q) := fun t =>
        if h : t.val = 0 then B0 else B' ⟨t.val - 1, by omega⟩
      have hB0_ne : ∀ i, (B0 i).Nonempty := by
        intro i; dsimp only [B0]
        cases hci : chains i with
        | nil => exact ⟨⟨0, hq⟩, Finset.mem_univ _⟩
        | cons x xs => exact (hprop i x (by simp [hci])).1
      have hstep0_sub : ∀ i, B0 i ⊆ B' 0 i := by
        intro i
        rw [hB'0 i]; dsimp only [B0, chains']
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl]
          cases hci : chains i with
          | nil => exact (hi0_ne hci).elim
          | cons x xs =>
            cases xs with
            | nil => exact Finset.subset_univ _
            | cons y ys =>
              have hpw := hstr i
              rw [hci, List.pairwise_cons] at hpw
              exact (hpw.1 y (by simp)).1
        · rw [if_neg hi]
      have hstep0_sep : ∃ S : Finset (Fin q),
          (∀ i, ¬ Disjoint (B' 0 i) S) ∧ ¬ (∀ i, ¬ Disjoint (B0 i) S) := by
        refine ⟨aᶜ, ?_, ?_⟩
        · intro i
          rw [hB'0 i]; dsimp only [chains']
          by_cases hi : i = i0
          · subst hi; rw [if_pos rfl]
            have hss : a ⊂ (chains i).tail.headD Finset.univ := by
              cases hci : chains i with
              | nil => exact (hi0_ne hci).elim
              | cons x xs =>
                have hax : a = x := by simp [a, hci]
                rw [hax]
                cases xs with
                | nil =>
                  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (hprop i x (by simp [hci])).2⟩
                | cons y ys =>
                  have hpw := hstr i
                  rw [hci, List.pairwise_cons] at hpw
                  exact hpw.1 y (by simp)
            obtain ⟨c, hc1, hc2⟩ := Finset.exists_of_ssubset hss
            rw [Finset.not_disjoint_iff]
            exact ⟨c, hc1, Finset.mem_compl.mpr hc2⟩
          · rw [if_neg hi]
            by_cases hci : chains i = []
            · rw [hci]; simp only [List.headD_nil]
              have hne_u : a ≠ Finset.univ := (hprop i0 a ha_in).2
              have hss : a ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_u⟩
              obtain ⟨c, hc1, hc2⟩ := Finset.exists_of_ssubset hss
              rw [Finset.not_disjoint_iff]
              exact ⟨c, hc1, Finset.mem_compl.mpr hc2⟩
            · have himem : i ∈ nonemp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
              have hcard_le : a.card ≤ ((chains i).headD Finset.univ).card := by
                rw [← ha_hd]; exact hi0_min i himem
              have hhead_in : (chains i).headD Finset.univ ∈ chains i := by
                cases hci' : chains i with
                | nil => exact (hci hci').elim
                | cons x xs => simp
              have hne_a : (chains i).headD Finset.univ ≠ a :=
                hdisj i i0 hi _ hhead_in a ha_in
              have hnot_sub : ¬ ((chains i).headD Finset.univ ⊆ a) := fun hsub =>
                hne_a (Finset.eq_of_subset_of_card_le hsub hcard_le)
              rw [Finset.not_subset] at hnot_sub
              obtain ⟨c, hc1, hc2⟩ := hnot_sub
              rw [Finset.not_disjoint_iff]
              exact ⟨c, hc1, Finset.mem_compl.mpr hc2⟩
        · intro hall
          have hnd := hall i0
          dsimp only [B0] at hnd
          rw [ha_hd] at hnd
          exact hnd disjoint_compl_right
      refine ⟨B, fun i => by simp [B, B0], ?_, ?_, ?_⟩
      · intro t i
        dsimp only [B]; split_ifs with ht
        · exact hB0_ne i
        · exact hB'ne _ i
      · intro t i
        by_cases ht0 : t.val = 0
        · have h1 : B t.castSucc i = B0 i := by dsimp only [B]; rw [dif_pos (by simp [ht0])]
          have h2 : B t.succ i = B' 0 i := by
            simp only [B, Fin.val_succ, ht0, zero_add, Nat.one_ne_zero, ↓reduceDIte]
            congr 1
          rw [h1, h2]; exact hstep0_sub i
        · have h1 : B t.castSucc i = B' ⟨t.val - 1, by omega⟩ i := by
            dsimp only [B]; rw [dif_neg (by simp [ht0])]; rfl
          have h2 : B t.succ i = B' ⟨t.val, by omega⟩ i := by simp [B]
          rw [h1, h2]
          have hcast : (⟨t.val - 1, by omega⟩ : Fin K).castSucc = ⟨t.val - 1, by omega⟩ := rfl
          have hsucc : (⟨t.val - 1, by omega⟩ : Fin K).succ = ⟨t.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [← hcast, ← hsucc]
          exact hB'mono ⟨t.val - 1, by omega⟩ i
      · intro t
        by_cases ht0 : t.val = 0
        · have h1 : B t.castSucc = B0 := by funext i; dsimp only [B]; rw [dif_pos (by simp [ht0])]
          have h2 : B t.succ = B' 0 := by
            funext i; simp only [B, Fin.val_succ, ht0, zero_add, Nat.one_ne_zero, ↓reduceDIte]; congr 1
          rw [h1, h2]; exact hstep0_sep
        · have h1 : B t.castSucc = B' ⟨t.val - 1, by omega⟩ := by
            funext i; dsimp only [B]; rw [dif_neg (by simp [ht0])]; rfl
          have h2 : B t.succ = B' ⟨t.val, by omega⟩ := by funext i; simp [B]
          rw [h1, h2]
          have hcast : (⟨t.val - 1, by omega⟩ : Fin K).castSucc = ⟨t.val - 1, by omega⟩ := rfl
          have hsucc : (⟨t.val - 1, by omega⟩ : Fin K).succ = ⟨t.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [← hcast, ← hsucc]
          exact hB'sep ⟨t.val - 1, by omega⟩
  obtain ⟨B, _, hBne, hBmono, hBsep⟩ := walk H chains0 hchains0_sum hchains0_strict hchains0_proper hchains0_disj
  exact ⟨B, hBne, hBmono, hBsep⟩

private lemma exists_full_chain {q m n : ℕ} (hq : 0 < q) (hm : 0 < m) :
    let H := (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
    ∃ A : Fin (n * H + 1) → Fin n → Fin m → Finset (Fin q),
      (∀ t v i, (A t v i).Nonempty) ∧
      (∀ (t : Fin (n * H)) v i, A t.castSucc v i ⊆ A t.succ v i) ∧
      (∀ (t : Fin (n * H)), ∃ S : Fin n → Finset (Fin q),
        (∀ v i, ¬ Disjoint (A t.succ v i) (S v)) ∧ ¬ (∀ v i, ¬ Disjoint (A t.castSucc v i) (S v))) := by
  classical
  intro H
  obtain ⟨B, hBne, hBmono, hBsep⟩ := exists_single_chain (q := q) (m := m) hq hm
  by_cases hH : H = 0
  · refine ⟨fun _ _ _ => Finset.univ, fun _ _ _ => ⟨⟨0, hq⟩, Finset.mem_univ _⟩,
      fun t => by exfalso; have ht := t.isLt; have h0 : n * H = 0 := (by rw [hH, Nat.mul_zero]); omega,
      fun t => by exfalso; have ht := t.isLt; have h0 : n * H = 0 := (by rw [hH, Nat.mul_zero]); omega⟩
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    let A : Fin (n * H + 1) → Fin n → Fin m → Finset (Fin q) := fun t v =>
      if v.val < t.val / H then B (Fin.last H)
      else if v.val = t.val / H then B ⟨t.val % H, Nat.lt_succ_of_lt (Nat.mod_lt _ hHpos)⟩
      else B 0
    have hB_le : ∀ a b : Fin (H + 1), a.val ≤ b.val → ∀ i, B a i ⊆ B b i := by
      intro a b hab i
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      have aux : ∀ d (hk : a.val + d < H + 1), B a i ⊆ B ⟨a.val + d, hk⟩ i := by
        intro d
        induction d with
        | zero => intro _; exact Finset.Subset.refl _
        | succ d ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hBmono ⟨a.val + d, by omega⟩ i
          exact h1.trans h2
      have hfin : (⟨a.val + d, by omega⟩ : Fin (H + 1)) = b := Fin.ext hd.symm
      have h := aux d (by omega); rw [hfin] at h; exact h
    refine ⟨A, ?_, ?_, ?_⟩
    · intro t v i; dsimp only [A]; split_ifs <;> exact hBne _ i
    · intro t v i
      let q0 := t.val / H
      let r0 := t.val % H
      have hq0_lt : q0 < n := (Nat.div_lt_iff_lt_mul hHpos).mpr (by have ht := t.isLt; nlinarith)
      have hr0_lt : r0 < H := Nat.mod_lt _ hHpos
      have ht_eq : t.val = H * q0 + r0 := (Nat.div_add_mod t.val H).symm
      by_cases hlast : r0 + 1 = H
      · have hq1 : (t.val + 1) / H = q0 + 1 := by
          have : t.val + 1 = H * (q0 + 1) := by nlinarith
          rw [this, Nat.mul_div_right _ hHpos]
        have hr1 : (t.val + 1) % H = 0 := by
          have : t.val + 1 = H * (q0 + 1) := by nlinarith
          rw [this, Nat.mul_mod_right]
        simp only [A, Fin.val_castSucc, Fin.val_succ, hq1, hr1]
        change (if v.val < q0 then B (Fin.last H) else if v.val = q0 then B ⟨r0, by omega⟩ else B 0) i ⊆
          (if v.val < q0 + 1 then B (Fin.last H) else if v.val = q0 + 1 then B ⟨0, by omega⟩ else B 0) i
        by_cases hv1 : v.val < q0
        · rw [if_pos hv1, if_pos (by omega)]
        · by_cases hv2 : v.val = q0
          · rw [if_neg hv1, if_pos hv2, if_pos (by omega)]
            exact hB_le _ _ (by simp; omega) i
          · rw [if_neg hv1, if_neg hv2, if_neg (by omega)]
            split_ifs <;> exact Finset.Subset.refl _
      · have hq1 : (t.val + 1) / H = q0 := by
          have h1 : t.val + 1 = H * q0 + (r0 + 1) := by omega
          rw [h1, Nat.mul_add_div hHpos, Nat.div_eq_of_lt (by omega), add_zero]
        have hr1 : (t.val + 1) % H = r0 + 1 := by
          have h1 : t.val + 1 = H * q0 + (r0 + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [A, Fin.val_castSucc, Fin.val_succ, hq1, hr1]
        change (if v.val < q0 then B (Fin.last H) else if v.val = q0 then B ⟨r0, by omega⟩ else B 0) i ⊆
          (if v.val < q0 then B (Fin.last H) else if v.val = q0 then B ⟨r0 + 1, by omega⟩ else B 0) i
        by_cases hv1 : v.val < q0
        · rw [if_pos hv1, if_pos hv1]
        · by_cases hv2 : v.val = q0
          · rw [if_neg hv1, if_pos hv2, if_neg hv1, if_pos hv2]
            exact hB_le _ _ (by dsimp; omega) i
          · rw [if_neg hv1, if_neg hv2, if_neg hv1, if_neg hv2]
    · intro t
      let q0 := t.val / H
      let r0 := t.val % H
      have hq0_lt : q0 < n := (Nat.div_lt_iff_lt_mul hHpos).mpr (by have ht := t.isLt; nlinarith)
      have hr0_lt : r0 < H := Nat.mod_lt _ hHpos
      have ht_eq : t.val = H * q0 + r0 := (Nat.div_add_mod t.val H).symm
      obtain ⟨S0, hS0_yes, hS0_no⟩ := hBsep ⟨r0, hr0_lt⟩
      let v0 : Fin n := ⟨q0, hq0_lt⟩
      let S : Fin n → Finset (Fin q) := fun v => if v = v0 then S0 else Finset.univ
      have hAt0 : A t.castSucc v0 = B ⟨r0, by omega⟩ := by
        simp only [A, Fin.val_castSucc, v0, q0, r0, lt_irrefl, ↓reduceIte]
      have hAt1 : A t.succ v0 = B ⟨r0 + 1, by omega⟩ := by
        by_cases hlast : r0 + 1 = H
        · have hq1 : (t.val + 1) / H = q0 + 1 := by
            have : t.val + 1 = H * (q0 + 1) := by nlinarith
            rw [this, Nat.mul_div_right _ hHpos]
          simp only [A, Fin.val_succ, hq1, v0, show q0 < q0 + 1 by omega, ↓reduceIte]
          congr 1; exact Fin.ext (by simp; omega)
        · have hq1 : (t.val + 1) / H = q0 := by
            have h1 : t.val + 1 = H * q0 + (r0 + 1) := by omega
            rw [h1, Nat.mul_add_div hHpos, Nat.div_eq_of_lt (by omega), add_zero]
          have hr1 : (t.val + 1) % H = r0 + 1 := by
            have h1 : t.val + 1 = H * q0 + (r0 + 1) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [A, Fin.val_succ, hq1, hr1, v0, lt_irrefl, ↓reduceIte]
      refine ⟨S, ?_, ?_⟩
      · intro v i
        by_cases hv : v = v0
        · subst hv; simp only [S, ↓reduceIte, hAt1]; exact hS0_yes i
        · simp only [S, if_neg hv, Finset.not_disjoint_iff]
          have hne : (A t.succ v i).Nonempty := by dsimp only [A]; split_ifs <;> exact hBne _ i
          obtain ⟨c, hc⟩ := hne
          exact ⟨c, hc, Finset.mem_univ c⟩
      · intro hall
        apply hS0_no
        intro i
        have h := hall v0 i
        simp only [S, ↓reduceIte, hAt0] at h
        exact h

private lemma list_getD_foldl_append {α β : Type*} (f : List α → β → α) (gs : List β) (init : List α) (d : α) :
    (gs.foldl (fun w g => w ++ [f w g]) init).length = init.length + gs.length ∧
    ∀ i < init.length, (gs.foldl (fun w g => w ++ [f w g]) init).getD i d = init.getD i d := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hlen, hpref⟩ := ih (init ++ [f init g])
    refine ⟨by simp [hlen]; omega, fun i hi => ?_⟩
    rw [hpref i (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]

private lemma list_getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  by_cases hi : i < (l1 ++ l2).length
  · rw [List.getD_eq_getElem _ _ hi, List.getElem_append_right h]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append] at hi; omega)]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    rw [List.getD_eq_default _ _ (by rw [List.length_append] at hi; omega)]

private lemma wires_getD_step (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    let pref := C.gates.take j
    let g := C.gates[j]'hj
    (C.wires x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun i => (({ gates := pref, output := 0 } : Circuit).wires x).getD i false) := by
  intro pref g
  have hsp : C.gates = pref ++ g :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = g :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]; exact h1.symm
  dsimp only [Circuit.wires]
  conv_lhs => rw [hsp, List.foldl_append, List.foldl_cons]
  set w0 := pref.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
  have hw0_len : w0.length = x.length + j := by
    have h := (list_getD_foldl_append (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false)) pref x false).1
    simp only [pref, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h
    exact h
  have htail := (list_getD_foldl_append (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
    (C.gates.drop (j + 1)) (w0 ++ [g.op.eval (g.inputs.map fun i => w0.getD i false)]) false).2
  rw [htail (x.length + j) (by simp [hw0_len])]
  rw [List.getD_eq_getElem _ _ (by simp [hw0_len])]
  rw [List.getElem_append_right (by omega)]
  simp [hw0_len]

private lemma wires_getD_take (C : Circuit) (x : List Bool) (k i : ℕ) (hi : i < x.length + min k C.gates.length) :
    (C.wires x).getD i false = (({ gates := C.gates.take k, output := 0 } : Circuit).wires x).getD i false := by
  have hsp : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
  dsimp only [Circuit.wires]
  conv_lhs => rw [hsp, List.foldl_append]
  set w0 := (C.gates.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
  have hw0_len : w0.length = x.length + min k C.gates.length := by
    have h := (list_getD_foldl_append (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false)) (C.gates.take k) x false).1
    simp only [List.length_take] at h
    exact h
  exact (list_getD_foldl_append (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
    (C.gates.drop k) w0 false).2 i (by omega)

private lemma wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  (list_getD_foldl_append (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
    C.gates x false).2 i hi

private lemma wire_mono_if_nots_const {L n : ℕ} (C : Circuit) (hfit : FanInTwo C)
    (hrb : NestedCover.ReadsBack n C)
    (xs : Fin (L + 1) → List Bool)
    (hlen : ∀ t, (xs t).length = n)
    (hx_mono : ∀ t1 t2 : Fin (L + 1), t1.val ≤ t2.val → ∀ i < n,
      (xs t1).getD i false = true → (xs t2).getD i false = true)
    (a b : ℕ) (k : ℕ) (hk : k ≤ C.gates.length)
    (hnots : ∀ j (hj : j < k), (C.gates[j]'(Nat.lt_of_lt_of_le hj hk)).op = GateOp.not →
      ∀ t1 t2 : Fin (L + 1), a ≤ t1.val → t1.val ≤ b → a ≤ t2.val → t2.val ≤ b →
        (C.wires (xs t1)).getD (n + j) false = (C.wires (xs t2)).getD (n + j) false) :
    ∀ w < n + k, ∀ t1 t2 : Fin (L + 1), a ≤ t1.val → t1.val ≤ t2.val → t2.val ≤ b →
      (C.wires (xs t1)).getD w false = true → (C.wires (xs t2)).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw t1 t2 ha h12 hb ht1
    by_cases hwin : w < n
    · rw [wires_getD_input C (xs t1) w (by rw [hlen t1]; exact hwin)] at ht1
      rw [wires_getD_input C (xs t2) w (by rw [hlen t2]; exact hwin)]
      exact hx_mono t1 t2 h12 w hwin ht1
    · let j := w - n
      have hj : j < k := by omega
      have hjC : j < C.gates.length := by omega
      have hw_eq : w = n + j := by omega
      rw [hw_eq] at ht1 ⊢
      let g := C.gates[j]'hjC
      have hg_in : g ∈ C.gates := List.getElem_mem hjC
      have hg_op := (hfit g hg_in).1
      have hrb_j : ∀ u ∈ g.inputs, u < n + j := by
        intro u hu
        have h := hrb j hjC u
        simp only [NestedCover.gateAt, List.getD_eq_getElem _ _ hjC] at h
        exact h hu
      rcases hg_op with hop | hop | hop
      · -- AND gate
        have hs1 := wires_getD_step C (xs t1) j hjC
        have hs2 := wires_getD_step C (xs t2) j hjC
        rw [hlen t1] at hs1; rw [hlen t2] at hs2
        rw [hs1] at ht1; rw [hs2]
        rw [hop] at ht1 ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq] at ht1 ⊢
        intro u hu
        have hu_lt : u < n + j := hrb_j u hu
        have h1u : (C.wires (xs t1)).getD u false = true := by
          rw [wires_getD_take C (xs t1) j u (by rw [hlen t1, Nat.min_eq_left (Nat.le_of_lt hjC)]; exact hu_lt)]
          exact ht1 u hu
        rw [← wires_getD_take C (xs t2) j u (by rw [hlen t2, Nat.min_eq_left (Nat.le_of_lt hjC)]; exact hu_lt)]
        exact ih u (by omega) (by omega) t1 t2 ha h12 hb h1u
      · -- OR gate
        have hs1 := wires_getD_step C (xs t1) j hjC
        have hs2 := wires_getD_step C (xs t2) j hjC
        rw [hlen t1] at hs1; rw [hlen t2] at hs2
        rw [hs1] at ht1; rw [hs2]
        rw [hop] at ht1 ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq] at ht1 ⊢
        obtain ⟨u, hu, h1u⟩ := ht1
        have hu_lt : u < n + j := hrb_j u hu
        refine ⟨u, hu, ?_⟩
        rw [← wires_getD_take C (xs t2) j u (by rw [hlen t2, Nat.min_eq_left (Nat.le_of_lt hjC)]; exact hu_lt)]
        rw [← wires_getD_take C (xs t1) j u (by rw [hlen t1, Nat.min_eq_left (Nat.le_of_lt hjC)]; exact hu_lt)] at h1u
        exact ih u (by omega) (by omega) t1 t2 ha h12 hb h1u
      · -- NOT gate: constant on [a, b]!
        rw [← hnots j hj hop t1 t2 ha (by omega) (by omega) hb]
        exact ht1

private lemma mono_bool_tuple_card {L p : ℕ} (f : Fin (L + 1) → Fin p → Bool)
    (a b : ℕ)
    (hmono : ∀ t1 t2 : Fin (L + 1), a ≤ t1.val → t1.val ≤ t2.val → t2.val ≤ b →
      ∀ j : Fin p, f t1 j = true → f t2 j = true) :
    ((Finset.univ.filter (fun t : Fin (L + 1) => a ≤ t.val ∧ t.val ≤ b)).image f).card ≤ p + 1 := by
  classical
  let weight : (Fin p → Bool) → ℕ := fun v => (Finset.univ.filter (fun j : Fin p => v j = true)).card
  have hinj : Set.InjOn weight ((Finset.univ.filter (fun t : Fin (L + 1) => a ≤ t.val ∧ t.val ≤ b)).image f) := by
    intro v1 hv1 v2 hv2 hw
    obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp hv2
    obtain ⟨ha1, hb1⟩ := (Finset.mem_filter.mp ht1).2
    obtain ⟨ha2, hb2⟩ := (Finset.mem_filter.mp ht2).2
    have hord : t1.val ≤ t2.val ∨ t2.val ≤ t1.val := le_total _ _
    rcases hord with hle | hle
    · have hsub : Finset.univ.filter (fun j : Fin p => f t1 j = true) ⊆
          Finset.univ.filter (fun j : Fin p => f t2 j = true) := by
        intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono t1 t2 ha1 hle hb2 j (Finset.mem_filter.mp hj).2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hw.symm)
      funext j
      have hj := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : f t1 j <;> cases h2 : f t2 j <;> simp_all
    · have hsub : Finset.univ.filter (fun j : Fin p => f t2 j = true) ⊆
          Finset.univ.filter (fun j : Fin p => f t1 j = true) := by
        intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono t2 t1 ha2 hle hb1 j (Finset.mem_filter.mp hj).2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hw)
      funext j
      have hj := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases h1 : f t1 j <;> cases h2 : f t2 j <;> simp_all
  have hsub_rng : (((Finset.univ.filter (fun t : Fin (L + 1) => a ≤ t.val ∧ t.val ≤ b)).image f).image weight) ⊆
      Finset.range (p + 1) := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_range]
    have hle : weight v ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  calc ((Finset.univ.filter (fun t : Fin (L + 1) => a ≤ t.val ∧ t.val ≤ b)).image f).card
      = (((Finset.univ.filter (fun t : Fin (L + 1) => a ≤ t.val ∧ t.val ≤ b)).image f).image weight).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (p + 1)).card := Finset.card_le_card hsub_rng
    _ = p + 1 := Finset.card_range (p + 1)

open Classical in
private lemma markov_negation_bound {L n p z : ℕ} (C : Circuit) (out : Fin p → ℕ)
    (hfit : FanInTwo C) (hrb : NestedCover.ReadsBack n C)
    (hz : (C.gates.filter (fun g => decide (g.op = GateOp.not))).length ≤ z)
    (hout : ∀ j, out j < n + C.size)
    (xs : Fin (L + 1) → List Bool)
    (hlen : ∀ t, (xs t).length = n)
    (hx_mono : ∀ t1 t2 : Fin (L + 1), t1.val ≤ t2.val → ∀ i < n,
      (xs t1).getD i false = true → (xs t2).getD i false = true) :
    (Finset.univ.image (fun t : Fin (L + 1) => fun j : Fin p => (C.wires (xs t)).getD (out j) false)).card ≤
      (p + 1) * 2 ^ z := by
  classical
  have hpart : ∀ k (hk : k ≤ C.gates.length),
      ∃ ivs : List (ℕ × ℕ),
        ivs.length ≤ 2 ^ ((C.gates.take k).filter (fun g => decide (g.op = GateOp.not))).length ∧
        (∀ t : Fin (L + 1), ∃ iv ∈ ivs, iv.1 ≤ t.val ∧ t.val ≤ iv.2) ∧
        (∀ iv ∈ ivs, ∀ j (hj : j < k), (C.gates[j]'(Nat.lt_of_lt_of_le hj hk)).op = GateOp.not →
          ∀ t1 t2 : Fin (L + 1), iv.1 ≤ t1.val → t1.val ≤ iv.2 → iv.1 ≤ t2.val → t2.val ≤ iv.2 →
            (C.wires (xs t1)).getD (n + j) false = (C.wires (xs t2)).getD (n + j) false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[(0, L)], by simp, fun t => ⟨(0, L), by simp, Nat.zero_le _, Nat.le_of_lt_succ t.isLt⟩,
        fun _ _ j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ivs, hiv_len, hiv_cov, hiv_const⟩ := ih (by omega)
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      by_cases hnot : (C.gates[k]'(by omega)).op = GateOp.not
      · have hnot_len : ((C.gates.take (k + 1)).filter (fun g => decide (g.op = GateOp.not))).length =
            ((C.gates.take k).filter (fun g => decide (g.op = GateOp.not))).length + 1 := by
          rw [htake, List.filter_append, List.length_append]
          simp [hnot]
        let splitIv : ℕ × ℕ → List (ℕ × ℕ) := fun iv =>
          let trues := (Finset.univ : Finset (Fin (L + 1))).filter
            (fun t => iv.1 ≤ t.val ∧ t.val ≤ iv.2 ∧ (C.wires (xs t)).getD (n + k) false = false)
          if hne : trues.Nonempty then
            let c := (trues.min' hne).val
            if c = iv.1 then [iv] else [(iv.1, c - 1), (c, iv.2)]
          else [iv]
        refine ⟨(ivs.map splitIv).flatten, ?_, ?_, ?_⟩
        · have hlen_sp : ∀ iv, (splitIv iv).length ≤ 2 := by
            intro iv; dsimp only [splitIv]; split_ifs <;> simp
          have aux : ∀ l : List (ℕ × ℕ), (l.map splitIv).flatten.length ≤ 2 * l.length := by
            intro l
            induction l with
            | nil => simp
            | cons a as ihl =>
              simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
              have := hlen_sp a; omega
          rw [hnot_len, pow_succ]
          calc (ivs.map splitIv).flatten.length ≤ 2 * ivs.length := aux ivs
            _ ≤ 2 * 2 ^ ((C.gates.take k).filter (fun g => decide (g.op = GateOp.not))).length :=
              Nat.mul_le_mul_left 2 hiv_len
            _ = _ := Nat.mul_comm _ _
        · intro t
          obtain ⟨iv, hiv, h1, h2⟩ := hiv_cov t
          by_cases hne : ((Finset.univ : Finset (Fin (L + 1))).filter
              (fun t => iv.1 ≤ t.val ∧ t.val ≤ iv.2 ∧ (C.wires (xs t)).getD (n + k) false = false)).Nonempty
          · let trues := (Finset.univ : Finset (Fin (L + 1))).filter
              (fun t => iv.1 ≤ t.val ∧ t.val ≤ iv.2 ∧ (C.wires (xs t)).getD (n + k) false = false)
            let c := (trues.min' hne).val
            by_cases hc : c = iv.1
            · have hmem : iv ∈ splitIv iv := by dsimp only [splitIv]; rw [dif_pos hne, if_pos hc]; simp
              exact ⟨iv, List.mem_flatten.mpr ⟨splitIv iv, List.mem_map_of_mem hiv, hmem⟩, h1, h2⟩
            · have hsp_eq : splitIv iv = [(iv.1, c - 1), (c, iv.2)] := by
                dsimp only [splitIv]; rw [dif_pos hne, if_neg hc]
              by_cases htc : t.val < c
              · exact ⟨(iv.1, c - 1), List.mem_flatten.mpr ⟨splitIv iv, List.mem_map_of_mem hiv, by rw [hsp_eq]; simp⟩, h1, by omega⟩
              · exact ⟨(c, iv.2), List.mem_flatten.mpr ⟨splitIv iv, List.mem_map_of_mem hiv, by rw [hsp_eq]; simp⟩, by omega, h2⟩
          · have hmem : iv ∈ splitIv iv := by dsimp only [splitIv]; rw [dif_neg hne]; simp
            exact ⟨iv, List.mem_flatten.mpr ⟨splitIv iv, List.mem_map_of_mem hiv, hmem⟩, h1, h2⟩
        · intro iv' hiv' j hj hjn t1 t2 ha1 hb1 ha2 hb2
          rw [List.mem_flatten] at hiv'
          obtain ⟨grp, hgrp, hiv'_in⟩ := hiv'
          rw [List.mem_map] at hgrp
          obtain ⟨iv, hiv_in, rfl⟩ := hgrp
          have hsub_iv : iv.1 ≤ iv'.1 ∧ iv'.2 ≤ iv.2 := by
            dsimp only [splitIv] at hiv'_in
            split_ifs at hiv'_in with hne hc
            · simp only [List.mem_singleton] at hiv'_in; subst hiv'_in; exact ⟨le_refl _, le_refl _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv'_in
              have hmin_mem := Finset.min'_mem _ hne
              obtain ⟨hm1, hm2, _⟩ := (Finset.mem_filter.mp hmin_mem).2
              rcases hiv'_in with rfl | rfl <;> exact ⟨by omega, by omega⟩
            · simp only [List.mem_singleton] at hiv'_in; subst hiv'_in; exact ⟨le_refl _, le_refl _⟩
          by_cases hjk : j < k
          · exact hiv_const iv hiv_in j hjk hjn t1 t2 (by omega) (by omega) (by omega) (by omega)
          · have hjeq : j = k := by omega
            subst j
            have hanti : ∀ s1 s2 : Fin (L + 1), iv.1 ≤ s1.val → s1.val ≤ s2.val → s2.val ≤ iv.2 →
                (C.wires (xs s1)).getD (n + k) false = false → (C.wires (xs s2)).getD (n + k) false = false := by
              intro s1 s2 hs1 h12 hs2 hval1
              have hst1 := wires_getD_step C (xs s1) k (by omega)
              have hst2 := wires_getD_step C (xs s2) k (by omega)
              rw [hlen s1] at hst1; rw [hlen s2] at hst2
              rw [hst1] at hval1; rw [hst2]
              rw [hnot] at hval1 ⊢
              simp only [GateOp.eval] at hval1 ⊢
              cases hgin : (C.gates[k]'(by omega)).inputs with
              | nil => simp [hgin] at hval1
              | cons u us =>
                simp only [hgin, List.map_cons, List.headD_cons, Bool.not_eq_false'] at hval1 ⊢
                have hu_lt : u < n + k := by
                  have h := hrb k (by omega) u
                  have hgk : NestedCover.gateAt C k = C.gates[k]'(by omega) := by
                    simp only [NestedCover.gateAt, List.getD_eq_getElem C.gates _ (by omega : k < C.gates.length)]
                  rw [hgk, hgin] at h
                  exact h (by simp)
                rw [← wires_getD_take C (xs s1) k u (by rw [hlen s1, Nat.min_eq_left (by omega)]; exact hu_lt)] at hval1
                rw [← wires_getD_take C (xs s2) k u (by rw [hlen s2, Nat.min_eq_left (by omega)]; exact hu_lt)]
                exact wire_mono_if_nots_const C hfit hrb xs hlen hx_mono iv.1 iv.2 k (by omega) (hiv_const iv hiv_in)
                  u hu_lt s1 s2 hs1 h12 hs2 hval1
            dsimp only [splitIv] at hiv'_in
            by_cases hne : ((Finset.univ : Finset (Fin (L + 1))).filter
                (fun t => iv.1 ≤ t.val ∧ t.val ≤ iv.2 ∧ (C.wires (xs t)).getD (n + k) false = false)).Nonempty
            · set trues := (Finset.univ : Finset (Fin (L + 1))).filter
                (fun t => iv.1 ≤ t.val ∧ t.val ≤ iv.2 ∧ (C.wires (xs t)).getD (n + k) false = false)
              set tmin := trues.min' hne
              have htmin_mem := Finset.min'_mem trues hne
              obtain ⟨hm1, hm2, hm_val⟩ := (Finset.mem_filter.mp htmin_mem).2
              rw [dif_pos hne] at hiv'_in
              by_cases hc : tmin.val = iv.1
              · rw [if_pos hc] at hiv'_in
                simp only [List.mem_singleton] at hiv'_in; subst iv'
                rw [hanti tmin t1 hm1 (by omega) hb1 hm_val, hanti tmin t2 hm1 (by omega) hb2 hm_val]
              · rw [if_neg hc] at hiv'_in
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv'_in
                rcases hiv'_in with rfl | rfl
                · have ht1_true : (C.wires (xs t1)).getD (n + k) false = true := by
                    cases hv : (C.wires (xs t1)).getD (n + k) false
                    · have hmem : t1 ∈ trues := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, by omega, hv⟩
                      have hle : tmin ≤ t1 := Finset.min'_le trues t1 hmem
                      have : tmin.val ≤ t1.val := hle
                      omega
                    · rfl
                  have ht2_true : (C.wires (xs t2)).getD (n + k) false = true := by
                    cases hv : (C.wires (xs t2)).getD (n + k) false
                    · have hmem : t2 ∈ trues := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, by omega, hv⟩
                      have hle : tmin ≤ t2 := Finset.min'_le trues t2 hmem
                      have : tmin.val ≤ t2.val := hle
                      omega
                    · rfl
                  rw [ht1_true, ht2_true]
                · rw [hanti tmin t1 hm1 ha1 hb1 hm_val, hanti tmin t2 hm1 ha2 hb2 hm_val]
            · rw [dif_neg hne] at hiv'_in
              simp only [List.mem_singleton] at hiv'_in; subst iv'
              have hall_true : ∀ t : Fin (L + 1), iv.1 ≤ t.val → t.val ≤ iv.2 →
                  (C.wires (xs t)).getD (n + k) false = true := by
                intro t h1 h2
                cases hv : (C.wires (xs t)).getD (n + k) false
                · exact (hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hv⟩⟩).elim
                · rfl
              rw [hall_true t1 ha1 hb1, hall_true t2 ha2 hb2]
      · have hnot_len : ((C.gates.take (k + 1)).filter (fun g => decide (g.op = GateOp.not))).length =
            ((C.gates.take k).filter (fun g => decide (g.op = GateOp.not))).length := by
          rw [htake, List.filter_append, List.length_append]
          simp [hnot]
        refine ⟨ivs, by rw [hnot_len]; exact hiv_len, hiv_cov, fun iv hiv j hj hjn => ?_⟩
        have hjk : j < k := by
          by_contra hge
          have hjeq : j = k := by omega
          subst hjeq; exact hnot hjn
        exact hiv_const iv hiv j hjk hjn
  obtain ⟨ivs, hiv_len, hiv_cov, hiv_const⟩ := hpart C.gates.length (le_refl _)
  rw [List.take_length] at hiv_len
  let f : Fin (L + 1) → Fin p → Bool := fun t j => (C.wires (xs t)).getD (out j) false
  have hsub : Finset.univ.image f ⊆
      ivs.toFinset.biUnion (fun iv => (Finset.univ.filter (fun t : Fin (L + 1) => iv.1 ≤ t.val ∧ t.val ≤ iv.2)).image f) := by
    intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨iv, hiv, h1, h2⟩ := hiv_cov t
    exact Finset.mem_biUnion.mpr ⟨iv, List.mem_toFinset.mpr hiv,
      Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩⟩
  calc (Finset.univ.image f).card
      ≤ (ivs.toFinset.biUnion (fun iv => (Finset.univ.filter (fun t : Fin (L + 1) => iv.1 ≤ t.val ∧ t.val ≤ iv.2)).image f)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ iv ∈ ivs.toFinset, ((Finset.univ.filter (fun t : Fin (L + 1) => iv.1 ≤ t.val ∧ t.val ≤ iv.2)).image f).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _iv ∈ ivs.toFinset, (p + 1) := by
        refine Finset.sum_le_sum fun iv hiv => ?_
        apply mono_bool_tuple_card f iv.1 iv.2
        intro t1 t2 ha h12 hb j hj
        exact wire_mono_if_nots_const C hfit hrb xs hlen hx_mono iv.1 iv.2 C.gates.length (le_refl _)
          (hiv_const iv (List.mem_toFinset.mp hiv)) (out j) (hout j) t1 t2 ha h12 hb hj
    _ = ivs.toFinset.card * (p + 1) := by simp
    _ ≤ ivs.length * (p + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le ivs)
    _ ≤ 2 ^ z * (p + 1) := by
        have hpow : 2 ^ ((C.gates.filter (fun g => decide (g.op = GateOp.not))).length) ≤ 2 ^ z :=
          Nat.pow_le_pow_right (by decide) hz
        exact Nat.mul_le_mul_right _ (hiv_len.trans hpow)
    _ = (p + 1) * 2 ^ z := Nat.mul_comm _ _

private lemma bits_length {q m n : ℕ} (A : Fin n → Fin m → Finset (Fin q)) :
    ((List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
      List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten ++ [false, true]).length =
      n * m * q + 2 := by
  have h1 : ∀ v : Fin n,
      ((List.ofFn (fun i : Fin m => List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten).length = m * q := by
    intro v
    rw [List.length_flatten, List.map_ofFn]
    simp [Function.comp_def, List.sum_ofFn]
  rw [List.length_append, List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, h1, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    List.length_cons, List.length_nil]
  ring

private lemma bits_getD_entry {q m n : ℕ} (A : Fin n → Fin m → Finset (Fin q))
    (v : Fin n) (i : Fin m) (c : Fin q) :
    ((List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
      List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten ++ [false, true]).getD
      (v.val * (m * q) + i.val * q + c.val) false = decide (c ∈ A v i) := by
  have hrow_len : ∀ u : Fin n,
      ((List.ofFn (fun j : Fin m => List.ofFn (fun d : Fin q => decide (d ∈ A u j)))).flatten).length = m * q := by
    intro u
    rw [List.length_flatten, List.map_ofFn]; simp [Function.comp_def, List.sum_ofFn]
  have hflat_get : ∀ (k r : ℕ) (f : Fin k → List Bool) (hf : ∀ u, (f u).length = r)
      (u : Fin k) (idx : ℕ) (hidx : idx < r) (d : Bool),
      ((List.ofFn f).flatten).getD (u.val * r + idx) d = (f u).getD idx d := by
    intro k r
    induction k with
    | zero => intro _ _ u; exact Fin.elim0 u
    | succ k ih =>
      intro f hf u idx hidx d
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hf 0]; omega),
            List.getElem_append_left (by rw [hf 0]; exact hidx),
            List.getD_eq_getElem _ _ (by rw [hf 0]; exact hidx)]
      · intro u'
        simp only [Fin.val_succ, Nat.succ_mul]
        have hlen_rem : (List.ofFn (fun a : Fin k => f a.succ)).flatten.length = k * r := by
          rw [List.length_flatten, List.map_ofFn]
          simp [Function.comp_def, hf, List.sum_ofFn]
        rw [list_getD_append_right _ _ _ _ (by rw [hf 0]; omega)]
        have hsub : u'.val * r + r + idx - (f 0).length = u'.val * r + idx := by rw [hf 0]; omega
        rw [hsub]
        exact ih (fun a => f a.succ) (fun a => hf a.succ) u' idx hidx d
  have hlt1 : i.val * q + c.val < m * q := by
    have : (i.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt i.isLt)
    have := c.isLt; nlinarith
  have hlt2 : v.val * (m * q) + (i.val * q + c.val) <
      (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten.length := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, hrow_len, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : (v.val + 1) * (m * q) ≤ n * (m * q) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.isLt)
    nlinarith
  have hassoc : v.val * (m * q) + i.val * q + c.val = v.val * (m * q) + (i.val * q + c.val) := by omega
  rw [hassoc, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hlt2]
  rw [← List.getD_eq_getElem _ false hlt2]
  have h1 := hflat_get n (m * q) (fun v : Fin n => (List.ofFn (fun i : Fin m =>
    List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten) hrow_len v (i.val * q + c.val) hlt1 false
  have h2 := hflat_get m q (fun i : Fin m => List.ofFn (fun c : Fin q => decide (c ∈ A v i)))
    (fun _ => List.length_ofFn) i c.val c.isLt false
  rw [h1, h2, List.getD_eq_getElem _ _ (by simp [c.isLt])]
  simp

private lemma bits_mono {q m n : ℕ} {A1 A2 : Fin n → Fin m → Finset (Fin q)}
    (hsub : ∀ v i, A1 v i ⊆ A2 v i) (idx : ℕ) (hidx : idx < n * m * q + 2) :
    let b1 := (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
      List.ofFn (fun c : Fin q => decide (c ∈ A1 v i)))).flatten)).flatten ++ [false, true]
    let b2 := (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
      List.ofFn (fun c : Fin q => decide (c ∈ A2 v i)))).flatten)).flatten ++ [false, true]
    b1.getD idx false = true → b2.getD idx false = true := by
  intro b1 b2 h1
  by_cases hlt : idx < n * m * q
  · have hqpos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      subst this; simp at hlt
    have hmpos : 0 < m := by
      by_contra h0; have : m = 0 := by omega
      subst this; simp at hlt
    let v_val := idx / (m * q)
    let rem := idx % (m * q)
    let i_val := rem / q
    let c_val := rem % q
    have hv_lt : v_val < n := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hmpos hqpos)).mpr (by rw [← Nat.mul_assoc]; exact hlt)
    have hrem_lt : rem < m * q := Nat.mod_lt idx (Nat.mul_pos hmpos hqpos)
    have hi_lt : i_val < m := (Nat.div_lt_iff_lt_mul hqpos).mpr hrem_lt
    have hc_lt : c_val < q := Nat.mod_lt rem hqpos
    have hidx_eq : idx = v_val * (m * q) + i_val * q + c_val := by
      have h1 := Nat.div_add_mod idx (m * q)
      have h2 := Nat.div_add_mod rem q
      dsimp only [v_val, rem, i_val, c_val] at *
      nlinarith
    rw [hidx_eq] at h1 ⊢
    rw [bits_getD_entry A1 ⟨v_val, hv_lt⟩ ⟨i_val, hi_lt⟩ ⟨c_val, hc_lt⟩] at h1
    rw [bits_getD_entry A2 ⟨v_val, hv_lt⟩ ⟨i_val, hi_lt⟩ ⟨c_val, hc_lt⟩]
    rw [decide_eq_true_eq] at h1 ⊢
    exact hsub ⟨v_val, hv_lt⟩ ⟨i_val, hi_lt⟩ h1
  · have hlen1 : (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A1 v i)))).flatten)).flatten.length = n * m * q := by
      have h := bits_length A1; rw [List.length_append] at h; simp only [List.length_cons, List.length_nil] at h; omega
    have hlen2 : (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A2 v i)))).flatten)).flatten.length = n * m * q := by
      have h := bits_length A2; rw [List.length_append] at h; simp only [List.length_cons, List.length_nil] at h; omega
    dsimp only [b1, b2] at h1 ⊢
    rw [list_getD_append_right _ _ _ _ (by omega), hlen1] at h1
    rw [list_getD_append_right _ _ _ _ (by omega), hlen2]
    exact h1

open Classical in
private lemma part2 {q m n : ℕ} (hq : 0 < q) (hm : 0 < m)
    (H : ℕ) (hH : H = (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j)))
    (p z : ℕ)
    (C : Circuit) (out : Fin p → ℕ)
    (hfit : FanInTwo C)
    (hrb : NestedCover.ReadsBack (n * m * q + 2) C)
    (hz : (C.gates.filter (fun g => decide (g.op = GateOp.not))).length ≤ z)
    (hout : ∀ j, out j < n * m * q + 2 + C.size)
    (dec : (Fin p → Bool) → (Fin n → Finset (Fin q)) → Prop)
    (hdec : ∀ A : Fin n → Fin m → Finset (Fin q), (∀ v i, (A v i).Nonempty) →
      ∀ S, dec (fun j => (C.wires ((List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten ++ [false, true])).getD (out j) false) S ↔
        ∀ v i, ¬ Disjoint (A v i) (S v)) :
    n * H + 1 ≤ (p + 1) * 2 ^ z := by
  classical
  subst hH
  obtain ⟨A, hAne, hAmono, hAsep⟩ := exists_full_chain (q := q) (m := m) (n := n) hq hm
  let L := n * (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
  let xs : Fin (L + 1) → List Bool := fun t =>
    (List.ofFn (fun v : Fin n => (List.ofFn (fun i : Fin m =>
      List.ofFn (fun c : Fin q => decide (c ∈ A t v i)))).flatten)).flatten ++ [false, true]
  have hA_le : ∀ t1 t2 : Fin (L + 1), t1.val ≤ t2.val → ∀ v i, A t1 v i ⊆ A t2 v i := by
    intro t1 t2 h12 v i
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h12
    have aux : ∀ d (hk : t1.val + d < L + 1), A t1 v i ⊆ A ⟨t1.val + d, hk⟩ v i := by
      intro d
      induction d with
      | zero => intro _; exact Finset.Subset.refl _
      | succ d ih =>
        intro hk
        exact (ih (by omega)).trans (hAmono ⟨t1.val + d, by omega⟩ v i)
    have hfin : (⟨t1.val + d, by omega⟩ : Fin (L + 1)) = t2 := Fin.ext hd.symm
    have h := aux d (by omega); rw [hfin] at h; exact h
  let msg : Fin (L + 1) → Fin p → Bool := fun t j => (C.wires (xs t)).getD (out j) false
  have hmsg_inj : Function.Injective msg := by
    intro t1 t2 heq
    by_contra hne
    have hord : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
      omega
    have hstep_contra : ∀ u1 u2 : Fin (L + 1), msg u1 = msg u2 → u1.val < u2.val → False := by
      intro u1 u2 heq' hlt
      obtain ⟨S, hS_yes, hS_no⟩ := hAsep ⟨u1.val, by omega⟩
      have hS_u2 : ∀ v i, ¬ Disjoint (A u2 v i) (S v) := by
        intro v i hd
        have hsub := hA_le ⟨u1.val + 1, by omega⟩ u2 (by dsimp; omega) v i
        exact hS_yes v i (Finset.disjoint_of_subset_left hsub hd)
      have hiff : (∀ v i, ¬ Disjoint (A u1 v i) (S v)) ↔ (∀ v i, ¬ Disjoint (A u2 v i) (S v)) := by
        rw [← hdec (A u1) (hAne u1) S, ← hdec (A u2) (hAne u2) S]
        change dec (msg u1) S ↔ dec (msg u2) S
        rw [heq']
      have hfin : (⟨u1.val, by omega⟩ : Fin L).castSucc = u1 := Fin.ext rfl
      rw [hfin] at hS_no
      exact hS_no (hiff.mpr hS_u2)
    rcases hord with hlt | hlt
    · exact hstep_contra t1 t2 heq hlt
    · exact hstep_contra t2 t1 heq.symm hlt
  have hcard_eq : (Finset.univ.image msg).card = L + 1 := by
    rw [Finset.card_image_of_injective _ hmsg_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_eq]
  exact markov_negation_bound C out hfit hrb hz hout xs (fun t => bits_length (A t))
    (fun t1 t2 h12 idx hidx => bits_mono (hA_le t1 t2 h12) idx hidx)

/-! ### Part 3: Zero-NOT Monotone Upper Bound -/

private def addOrList (n falseW : ℕ) : List ℕ → List Gate → List Gate × ℕ
  | [], gs => (gs, falseW)
  | w :: ws, gs =>
    let r := addOrList n falseW ws gs
    (r.1 ++ [⟨GateOp.or, [w, r.2]⟩], n + r.1.length)

private def addAndList (n trueW : ℕ) : List ℕ → List Gate → List Gate × ℕ
  | [], gs => (gs, trueW)
  | w :: ws, gs =>
    let r := addAndList n trueW ws gs
    (r.1 ++ [⟨GateOp.and, [w, r.2]⟩], n + r.1.length)

private def MonoWF (n : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j (hj : j < gs.length), ∀ u ∈ (gs[j]'hj).inputs, u < n + j)

private lemma addOrList_spec (n falseW : ℕ) (hfw : falseW < n) (ws : List ℕ) (hws : ∀ w ∈ ws, w < n)
    (gs : List Gate) (hwf : MonoWF n gs) :
    let r := addOrList n falseW ws gs
    (∃ ext, r.1 = gs ++ ext) ∧ MonoWF n r.1 ∧ r.2 < n + r.1.length ∧
    ∀ x : List Bool, x.length = n → x.getD falseW false = false →
      (({ gates := r.1, output := 0 } : Circuit).wires x).getD r.2 false =
        ws.any (fun w => x.getD w false) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨⟨[], by simp [addOrList]⟩, hwf, by simp [addOrList]; omega, fun x hx hfx => ?_⟩
    simp only [addOrList, List.any_nil]
    rw [wires_getD_input _ x falseW (by omega), hfx]
  | cons w ws ih =>
    obtain ⟨⟨ext, hext⟩, hwf1, hr2, heval1⟩ := ih (fun u hu => hws u (by simp [hu])) gs hwf
    set r1 := addOrList n falseW ws gs
    have hw_lt : w < n := hws w (by simp)
    refine ⟨⟨ext ++ [⟨GateOp.or, [w, r1.2]⟩], by simp [addOrList, r1, hext]⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro g hg
        simp only [addOrList, r1, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hwf1.1 g hg
        · exact ⟨Or.inr rfl, by simp⟩
      · intro j hj u hu
        change j < (r1.1 ++ [({ op := GateOp.or, inputs := [w, r1.2] } : Gate)]).length at hj
        change u ∈ ((r1.1 ++ [({ op := GateOp.or, inputs := [w, r1.2] } : Gate)])[j]'hj).inputs at hu
        by_cases hlt : j < r1.1.length
        · have hg : (r1.1 ++ [({ op := GateOp.or, inputs := [w, r1.2] } : Gate)])[j]'hj = r1.1[j]'hlt :=
            List.getElem_append_left hlt
          rw [hg] at hu
          exact hwf1.2 j hlt u hu
        · have hjeq : j = r1.1.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
          have hg : (r1.1 ++ [({ op := GateOp.or, inputs := [w, r1.2] } : Gate)])[j]'hj = ⟨GateOp.or, [w, r1.2]⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [hjeq]
          rw [hg] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> omega
    · simp only [addOrList, r1, List.length_append, List.length_singleton]; omega
    · intro x hx hfx
      dsimp only [addOrList]
      let gNew : Gate := ⟨GateOp.or, [w, r1.2]⟩
      have hstep := wires_getD_step ({ gates := r1.1 ++ [gNew], output := 0 } : Circuit) x r1.1.length (by simp)
      rw [hx] at hstep
      have htake : (r1.1 ++ [gNew]).take r1.1.length = r1.1 := by simp
      have hget : (r1.1 ++ [gNew])[r1.1.length]'(by simp) = gNew := by simp
      rw [hstep, htake, hget]
      simp only [gNew, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [wires_getD_input _ x w (by omega), heval1 x hx hfx]

private lemma addAndList_spec (n trueW : ℕ) (htw : trueW < n) (ws : List ℕ)
    (gs : List Gate) (hwf : MonoWF n gs) (hws : ∀ w ∈ ws, w < n + gs.length) :
    let r := addAndList n trueW ws gs
    (∃ ext, r.1 = gs ++ ext) ∧ MonoWF n r.1 ∧ r.2 < n + r.1.length ∧
    ∀ x : List Bool, x.length = n → x.getD trueW false = true →
      (({ gates := r.1, output := 0 } : Circuit).wires x).getD r.2 false =
        ws.all (fun w => (({ gates := gs, output := 0 } : Circuit).wires x).getD w false) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨⟨[], by simp [addAndList]⟩, hwf, by simp [addAndList]; omega, fun x hx htx => ?_⟩
    simp only [addAndList, List.all_nil]
    rw [wires_getD_input _ x trueW (by omega), htx]
  | cons w ws ih =>
    obtain ⟨⟨ext, hext⟩, hwf1, hr2, heval1⟩ := ih gs hwf (fun u hu => hws u (by simp [hu]))
    set r1 := addAndList n trueW ws gs
    have hw_lt : w < n + gs.length := hws w (by simp)
    have hlen_le : gs.length ≤ r1.1.length := by rw [hext, List.length_append]; omega
    refine ⟨⟨ext ++ [⟨GateOp.and, [w, r1.2]⟩], by simp [addAndList, r1, hext]⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro g hg
        simp only [addAndList, r1, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hwf1.1 g hg
        · exact ⟨Or.inl rfl, by simp⟩
      · intro j hj u hu
        change j < (r1.1 ++ [({ op := GateOp.and, inputs := [w, r1.2] } : Gate)]).length at hj
        change u ∈ ((r1.1 ++ [({ op := GateOp.and, inputs := [w, r1.2] } : Gate)])[j]'hj).inputs at hu
        by_cases hlt : j < r1.1.length
        · have hg : (r1.1 ++ [({ op := GateOp.and, inputs := [w, r1.2] } : Gate)])[j]'hj = r1.1[j]'hlt :=
            List.getElem_append_left hlt
          rw [hg] at hu
          exact hwf1.2 j hlt u hu
        · have hjeq : j = r1.1.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
          have hg : (r1.1 ++ [({ op := GateOp.and, inputs := [w, r1.2] } : Gate)])[j]'hj = ⟨GateOp.and, [w, r1.2]⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [hjeq]
          rw [hg] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> omega
    · simp only [addAndList, r1, List.length_append, List.length_singleton]; omega
    · intro x hx htx
      dsimp only [addAndList]
      let gNew : Gate := ⟨GateOp.and, [w, r1.2]⟩
      have hstep := wires_getD_step ({ gates := r1.1 ++ [gNew], output := 0 } : Circuit) x r1.1.length (by simp)
      rw [hx] at hstep
      have htake : (r1.1 ++ [gNew]).take r1.1.length = r1.1 := by simp
      have hget : (r1.1 ++ [gNew])[r1.1.length]'(by simp) = gNew := by simp
      rw [hstep, htake, hget]
      simp only [gNew, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      have hw_eq : (({ gates := r1.1, output := 0 } : Circuit).wires x).getD w false =
          (({ gates := gs, output := 0 } : Circuit).wires x).getD w false := by
        have ht : r1.1.take gs.length = gs := by rw [hext, List.take_left]
        rw [wires_getD_take ⟨r1.1, 0⟩ x gs.length w (by rw [hx, Nat.min_eq_left hlen_le]; exact hw_lt), ht]
      rw [hw_eq, heval1 x hx htx]

private def addGroupTestLoop (q m n : ℕ) (v : Fin n) (S : Finset (Fin q)) :
    List (Fin m) → List Gate → List Gate × List ℕ
  | [], g => (g, [])
  | i :: is, g =>
    let N := n * m * q + 2
    let r1 := addGroupTestLoop q m n v S is g
    let cws := ((List.finRange q).filter (fun c : Fin q => decide (c ∈ S))).map
      (fun c => v.val * (m * q) + i.val * q + c.val)
    let r2 := addOrList N (n * m * q) cws r1.1
    (r2.1, r2.2 :: r1.2)

private def addGroupTest (q m n : ℕ) (v : Fin n) (S : Finset (Fin q)) (gs : List Gate) : List Gate × ℕ :=
  let N := n * m * q + 2
  let r := addGroupTestLoop q m n v S (List.finRange m) gs
  addAndList N (n * m * q + 1) r.2 r.1

private lemma addGroupTest_spec {q m n : ℕ} (v : Fin n) (S : Finset (Fin q))
    (gs : List Gate) (hwf : MonoWF (n * m * q + 2) gs) :
    let N := n * m * q + 2
    let r := addGroupTest q m n v S gs
    (∃ ext, r.1 = gs ++ ext) ∧ MonoWF N r.1 ∧ r.2 < N + r.1.length ∧
    ∀ A : Fin n → Fin m → Finset (Fin q),
      let bits := (List.ofFn (fun u : Fin n => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A u i)))).flatten)).flatten ++ [false, true]
      (({ gates := r.1, output := 0 } : Circuit).wires bits).getD r.2 false = true ↔
        ∀ i : Fin m, ¬ Disjoint (A v i) S := by
  classical
  let N := n * m * q + 2
  have hloop : ∀ (is : List (Fin m)) (g : List Gate), MonoWF N g →
      let r := addGroupTestLoop q m n v S is g
      (∃ ext, r.1 = g ++ ext) ∧ MonoWF N r.1 ∧ (∀ w ∈ r.2, w < N + r.1.length) ∧
      ∀ A : Fin n → Fin m → Finset (Fin q),
        let bits := (List.ofFn (fun u : Fin n => (List.ofFn (fun i : Fin m =>
          List.ofFn (fun c : Fin q => decide (c ∈ A u i)))).flatten)).flatten ++ [false, true]
        r.2.all (fun w => (({ gates := r.1, output := 0 } : Circuit).wires bits).getD w false) = true ↔
          ∀ i ∈ is, ¬ Disjoint (A v i) S := by
    intro is
    induction is with
    | nil =>
      intro g hg
      exact ⟨⟨[], by simp [addGroupTestLoop]⟩, hg, fun _ h => by simp [addGroupTestLoop] at h,
        fun _ => by simp [addGroupTestLoop]⟩
    | cons i is ih =>
      intro g hg
      obtain ⟨⟨ext1, hext1⟩, hwf1, hlt1, heval1⟩ := ih g hg
      set r1 := addGroupTestLoop q m n v S is g
      let cws := ((List.finRange q).filter (fun c : Fin q => decide (c ∈ S))).map
        (fun c => v.val * (m * q) + i.val * q + c.val)
      have hcws_lt : ∀ w ∈ cws, w < N := by
        intro w hw
        rw [List.mem_map] at hw
        obtain ⟨c, _, rfl⟩ := hw
        have h1 : (i.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt i.isLt)
        have h2 : (v.val + 1) * (m * q) ≤ n * (m * q) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.isLt)
        have hc := c.isLt
        dsimp only [N]; nlinarith
      obtain ⟨⟨ext2, hext2⟩, hwf2, hlt2, heval2⟩ :=
        addOrList_spec N (n * m * q) (by dsimp [N]; omega) cws hcws_lt r1.1 hwf1
      set r2 := addOrList N (n * m * q) cws r1.1
      have hlen_le : r1.1.length ≤ r2.1.length := by rw [hext2, List.length_append]; omega
      refine ⟨⟨ext1 ++ ext2, by change r2.1 = g ++ (ext1 ++ ext2); rw [hext2, hext1, List.append_assoc]⟩, hwf2, ?_, ?_⟩
      · intro w hw
        change w ∈ r2.2 :: r1.2 at hw
        change w < N + r2.1.length
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hlt2
        · have := hlt1 w hw; omega
      · intro A bits
        have hblen : bits.length = N := bits_length A
        have hbfalse : bits.getD (n * m * q) false = false := by
          have hplen : (List.ofFn (fun u : Fin n => (List.ofFn (fun j : Fin m =>
              List.ofFn (fun c : Fin q => decide (c ∈ A u j)))).flatten)).flatten.length = n * m * q := by
            have h := bits_length A; rw [List.length_append] at h; simp only [List.length_cons, List.length_nil] at h; omega
          dsimp only [bits]
          rw [list_getD_append_right _ _ _ _ (by omega), hplen]
          simp
        dsimp only [addGroupTestLoop]
        rw [List.all_cons, Bool.and_eq_true]
        have hhead_iff : (({ gates := r2.1, output := 0 } : Circuit).wires bits).getD r2.2 false = true ↔
            ¬ Disjoint (A v i) S := by
          rw [heval2 bits hblen hbfalse]
          simp only [cws, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, Function.comp_apply, Finset.not_disjoint_iff]
          constructor
          · rintro ⟨c, hcS, hbit⟩
            rw [bits_getD_entry A v i c, decide_eq_true_eq] at hbit
            exact ⟨c, hbit, hcS⟩
          · rintro ⟨c, hcA, hcS⟩
            refine ⟨c, hcS, ?_⟩
            rw [bits_getD_entry A v i c, decide_eq_true_eq]; exact hcA
        have htail_eq : r1.2.all (fun w => (({ gates := r2.1, output := 0 } : Circuit).wires bits).getD w false) =
            r1.2.all (fun w => (({ gates := r1.1, output := 0 } : Circuit).wires bits).getD w false) := by
          have aux : ∀ l : List ℕ, (∀ w ∈ l, w < N + r1.1.length) →
              l.all (fun w => (({ gates := r2.1, output := 0 } : Circuit).wires bits).getD w false) =
              l.all (fun w => (({ gates := r1.1, output := 0 } : Circuit).wires bits).getD w false) := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons u us ihu =>
              intro hu
              simp only [List.all_cons, ihu (fun x hx => hu x (by simp [hx]))]
              have htake : r2.1.take r1.1.length = r1.1 := by rw [hext2, List.take_left]
              rw [wires_getD_take ⟨r2.1, 0⟩ bits r1.1.length u (by rw [hblen, Nat.min_eq_left hlen_le]; exact hu u (by simp)), htake]
          exact aux r1.2 hlt1
        have he1 : r1.2.all (fun w => (({ gates := r1.1, output := 0 } : Circuit).wires bits).getD w false) = true ↔
            ∀ j ∈ is, ¬ Disjoint (A v j) S := heval1 A
        rw [hhead_iff, htail_eq, he1]
        simp only [List.mem_cons, forall_eq_or_imp]
  obtain ⟨⟨ext1, hext1⟩, hwf1, hlt1, heval1⟩ := hloop (List.finRange m) gs hwf
  set r1 := addGroupTestLoop q m n v S (List.finRange m) gs
  obtain ⟨⟨ext2, hext2⟩, hwf2, hlt2, heval2⟩ :=
    addAndList_spec N (n * m * q + 1) (by dsimp [N]; omega) r1.2 r1.1 hwf1 hlt1
  refine ⟨⟨ext1 ++ ext2, by change (addAndList N (n * m * q + 1) r1.2 r1.1).1 = gs ++ (ext1 ++ ext2); rw [hext2, hext1, List.append_assoc]⟩, hwf2, hlt2, ?_⟩
  intro A bits
  have hblen : bits.length = N := bits_length A
  have hbtrue : bits.getD (n * m * q + 1) false = true := by
    have hplen : (List.ofFn (fun u : Fin n => (List.ofFn (fun j : Fin m =>
        List.ofFn (fun c : Fin q => decide (c ∈ A u j)))).flatten)).flatten.length = n * m * q := by
      have h := bits_length A; rw [List.length_append] at h; simp only [List.length_cons, List.length_nil] at h; omega
    dsimp only [bits]
    rw [list_getD_append_right _ _ _ _ (by omega), hplen]
    have hsub : n * m * q + 1 - n * m * q = 1 := by omega
    simp [hsub]
  dsimp only [addGroupTest]
  have he1 : r1.2.all (fun w => (({ gates := r1.1, output := 0 } : Circuit).wires bits).getD w false) = true ↔
      ∀ i ∈ List.finRange m, ¬ Disjoint (A v i) S := heval1 A
  rw [heval2 bits hblen hbtrue, he1]
  simp only [List.mem_finRange, true_imp_iff]

private noncomputable def buildGo (q m n p : ℕ) (Props : Finset (Finset (Fin q)))
    (idxEquiv : Fin n × Props ≃ Fin p) : ∀ t, t ≤ p → List Gate × (Fin t → ℕ)
  | 0, _ => ([], Fin.elim0)
  | t + 1, ht =>
    let prev := buildGo q m n p Props idxEquiv t (by omega)
    let pair := idxEquiv.symm ⟨t, by omega⟩
    let step := addGroupTest q m n pair.1 pair.2.1 prev.1
    (step.1, fun j => if h : j.val < t then prev.2 ⟨j.val, h⟩ else step.2)

open Classical in
private lemma part3 {q m n : ℕ} (hq : 0 < q) (hm : 0 < m) :
    let V := Fin n
    let X := V → Fin m → Finset (Fin q)
    let Y := V → Finset (Fin q)
    let good := fun A : X => ∀ v i, (A v i).Nonempty
    let answer := fun (A : X) (S : Y) => ∀ v i, ¬ Disjoint (A v i) (S v)
    let p := n * (2 ^ q - 2)
    ∃ (C : Circuit) (out : Fin p → ℕ),
      FanInTwo C ∧
      NestedCover.ReadsBack (n * m * q + 2) C ∧
      (C.gates.filter (fun g => decide (g.op = GateOp.not))).length ≤ 0 ∧
      (∀ j, out j < n * m * q + 2 + C.size) ∧
      ∃ dec : (Fin p → Bool) → Y → Prop, ∀ A, good A → ∀ S,
        dec (fun j =>
          let bits := (List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
            List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten ++ [false, true]
          (C.wires bits).getD (out j) false) S ↔ answer A S := by
  classical
  intro V X Y good answer p
  let N := n * m * q + 2
  let Props := (Finset.univ : Finset (Finset (Fin q))).filter (fun s => s.Nonempty ∧ s ≠ Finset.univ)
  have hProps_card : Props.card = 2 ^ q - 2 := by
    have huniv_ne : (Finset.univ : Finset (Fin q)) ≠ ∅ := by
      intro h
      have hm : (⟨0, hq⟩ : Fin q) ∈ (∅ : Finset (Fin q)) := h ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ hm
    have heq : Props = ((Finset.univ : Finset (Finset (Fin q))).erase ∅).erase Finset.univ := by
      ext s
      simp only [Props, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Finset.nonempty_iff_ne_empty]
      tauto
    rw [heq]
    have h1 : (Finset.univ : Finset (Fin q)) ∈ (Finset.univ : Finset (Finset (Fin q))).erase ∅ :=
      Finset.mem_erase.mpr ⟨huniv_ne, Finset.mem_univ _⟩
    have hc1 := Finset.card_erase_add_one h1
    have hc2 := Finset.card_erase_add_one (Finset.mem_univ (∅ : Finset (Fin q)))
    have hc3 : (Finset.univ : Finset (Finset (Fin q))).card = 2 ^ q := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  have hpair_card : Fintype.card (V × Props) = p := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hProps_card]
  let idxEquiv : V × Props ≃ Fin p := Fintype.equivFinOfCardEq hpair_card
  have hgo : ∀ t (ht : t ≤ p),
      let r := buildGo q m n p Props idxEquiv t ht
      MonoWF N r.1 ∧ (∀ j : Fin t, r.2 j < N + r.1.length) ∧
      ∀ (j : Fin t) (A : X),
        let bits := (List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
          List.ofFn (fun c : Fin q => decide (c ∈ A v i)))).flatten)).flatten ++ [false, true]
        let pair := idxEquiv.symm ⟨j.val, by omega⟩
        (({ gates := r.1, output := 0 } : Circuit).wires bits).getD (r.2 j) false = true ↔
          ∀ i : Fin m, ¬ Disjoint (A pair.1 i) pair.2.1 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨⟨fun _ h => by simp [buildGo] at h, fun _ h => by simp [buildGo] at h⟩,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ t ih =>
      intro ht
      obtain ⟨hwf1, hlt1, heval1⟩ := ih (by omega)
      set prev := buildGo q m n p Props idxEquiv t (by omega)
      let pair := idxEquiv.symm ⟨t, by omega⟩
      obtain ⟨⟨ext, hext⟩, hwf2, hlt2, heval2⟩ := addGroupTest_spec pair.1 pair.2.1 prev.1 hwf1
      set step := addGroupTest q m n pair.1 pair.2.1 prev.1
      have hlen_le : prev.1.length ≤ step.1.length := by rw [hext, List.length_append]; omega
      refine ⟨hwf2, ?_, ?_⟩
      · intro j
        change (if h : j.val < t then prev.2 ⟨j.val, h⟩ else step.2) < N + step.1.length
        split_ifs with hj
        · have := hlt1 ⟨j.val, hj⟩; omega
        · exact hlt2
      · intro j A bits pairJ
        change (({ gates := step.1, output := 0 } : Circuit).wires bits).getD
          (if h : j.val < t then prev.2 ⟨j.val, h⟩ else step.2) false = true ↔ _
        by_cases hj : j.val < t
        · rw [dif_pos hj]
          have hblen : bits.length = N := bits_length A
          have htake : step.1.take prev.1.length = prev.1 := by rw [hext, List.take_left]
          rw [wires_getD_take ⟨step.1, 0⟩ bits prev.1.length (prev.2 ⟨j.val, hj⟩)
            (by rw [hblen, Nat.min_eq_left hlen_le]; exact hlt1 ⟨j.val, hj⟩), htake]
          exact heval1 ⟨j.val, hj⟩ A
        · rw [dif_neg hj]
          have hjeq : j.val = t := by omega
          have hpeq : pairJ = pair := by dsimp only [pairJ, pair]; congr 1; exact Fin.ext hjeq
          rw [hpeq]
          exact heval2 A
  obtain ⟨hwf, hout_lt, heval⟩ := hgo p (le_refl p)
  set res := buildGo q m n p Props idxEquiv p (le_refl p)
  let C : Circuit := ⟨res.1, 0⟩
  let out : Fin p → ℕ := res.2
  refine ⟨C, out, ?_, ?_, ?_, hout_lt, ?_⟩
  · intro g hg
    obtain ⟨hop, hlen⟩ := hwf.1 g hg
    refine ⟨?_, hlen⟩
    rcases hop with hop | hop <;> simp [hop]
  · intro j hj u hu
    simp only [NestedCover.gateAt, C, List.getD_eq_getElem _ _ hj] at hu
    exact hwf.2 j hj u hu
  · have hzero : C.gates.filter (fun g => decide (g.op = GateOp.not)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      rcases (hwf.1 g hg).1 with hop | hop <;> simp [hop]
    simp [hzero]
  · let dec : (Fin p → Bool) → Y → Prop := fun msg S =>
      ∀ v : V, (S v).Nonempty ∧ (S v = Finset.univ ∨
        ∃ h : S v ∈ Props, msg (idxEquiv (v, ⟨S v, h⟩)) = true)
    refine ⟨dec, fun A hA S => ?_⟩
    dsimp only [dec, answer]
    constructor
    · intro hdec v i
      obtain ⟨hSne, hcases⟩ := hdec v
      rcases hcases with hu | ⟨hmem, htrue⟩
      · rw [hu, Finset.not_disjoint_iff]
        obtain ⟨c, hc⟩ := hA v i
        exact ⟨c, hc, Finset.mem_univ c⟩
      · have hiff := heval (idxEquiv (v, ⟨S v, hmem⟩)) A
        have hsymm : idxEquiv.symm ⟨(idxEquiv (v, ⟨S v, hmem⟩)).val, (idxEquiv (v, ⟨S v, hmem⟩)).isLt⟩ = (v, ⟨S v, hmem⟩) := by
          simp
        rw [hsymm] at hiff
        exact (hiff.mp htrue) i
    · intro hans v
      have hSne : (S v).Nonempty := by
        have hnd := hans v ⟨0, hm⟩
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨c, _, hc⟩ := hnd
        exact ⟨c, hc⟩
      refine ⟨hSne, ?_⟩
      by_cases hu : S v = Finset.univ
      · exact Or.inl hu
      · right
        have hmem : S v ∈ Props := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hu⟩
        refine ⟨hmem, ?_⟩
        have hiff := heval (idxEquiv (v, ⟨S v, hmem⟩)) A
        have hsymm : idxEquiv.symm ⟨(idxEquiv (v, ⟨S v, hmem⟩)).val, (idxEquiv (v, ⟨S v, hmem⟩)).isLt⟩ = (v, ⟨S v, hmem⟩) := by
          simp
        rw [hsymm] at hiff
        exact hiff.mpr (hans v)

end PEqualNP.Outside.L_lib_2950


theorem PEqualNP.Outside.L_lib_2950 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q m n : Nat), 0 < q → 0 < m →
  let Q := Fin q
  let V := Fin n
  let X := V → Fin m → Finset Q
  let Y := V → Finset Q
  let good := fun A : X => ∀ v i, (A v i).Nonempty
  let answer := fun (A : X) (S : Y) => ∀ v i, ¬ Disjoint (A v i) (S v)
  let U := (Finset.univ.filter (fun F : Finset (Finset Q) =>
    F.Nonempty ∧ F.card ≤ m ∧ (∀ a ∈ F, a.Nonempty) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b)).card
  let H := (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
  let works := fun (p : Nat) (e : X → Fin p → Bool) =>
    ∃ dec : (Fin p → Bool) → Y → Prop, ∀ A, good A → ∀ S, dec (e A) S ↔ answer A S
  let wires := fun p z : Nat =>
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin p → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n*m*q+2) C ∧
      (C.gates.filter (fun g => decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not))).length ≤ z ∧
      (∀ j, out j < n*m*q+2+C.size) ∧
      works p (fun A j =>
        let bits := (List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
          List.ofFn (fun c : Q => decide (c ∈ A v i)))).flatten)).flatten ++ [false,true]
        (C.wires bits).getD (out j) false)
  (∀ p, (∃ e, works p e) ↔ U^n ≤ 2^p) ∧
    (∀ p z, wires p z → n*H+1 ≤ (p+1)*2^z) ∧ wires (n*(2^q-2)) 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro q m n hq hm Q V X Y good answer U H works wires
  have hmsgEq : ∀ (p : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin p → ℕ) (A : X)
      (d1 d2 : ∀ v i c, Decidable (c ∈ A v i)),
      (fun j : Fin p => (C.wires ((List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Q => @decide (c ∈ A v i) (d1 v i c)))).flatten)).flatten ++ [false, true])).getD (out j) false) =
      (fun j : Fin p => (C.wires ((List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
        List.ofFn (fun c : Q => @decide (c ∈ A v i) (d2 v i c)))).flatten)).flatten ++ [false, true])).getD (out j) false) := by
    intro p C out A d1 d2
    have hbits :
        (List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
          List.ofFn (fun c : Q => @decide (c ∈ A v i) (d1 v i c)))).flatten)).flatten =
        (List.ofFn (fun v : V => (List.ofFn (fun i : Fin m =>
          List.ofFn (fun c : Q => @decide (c ∈ A v i) (d2 v i c)))).flatten)).flatten := by
      apply congrArg List.flatten; apply congrArg List.ofFn; funext v
      apply congrArg List.flatten; apply congrArg List.ofFn; funext i
      apply congrArg List.ofFn; funext c
      exact congrArg (@decide (c ∈ A v i)) (Subsingleton.elim _ _)
    funext j
    rw [hbits]
  refine ⟨?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_lib_2950.part1 hq hm _ (fun F => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_lib_2950.isAntichain]; rfl)
  · intro p z hw
    obtain ⟨C, out, hfit, hrb, hz, hout, dec, hdec⟩ := hw
    refine PEqualNP.Outside.L_lib_2950.part2 hq hm H rfl p z C out hfit hrb hz hout dec ?_
    intro A hA S
    exact (iff_of_eq (congrArg (fun msg => dec msg S) (hmsgEq p C out A _ _))).trans (hdec A hA S)
  · obtain ⟨C, out, hfit, hrb, hz, hout, dec, hdec⟩ := PEqualNP.Outside.L_lib_2950.part3 (q := q) (m := m) (n := n) hq hm
    refine ⟨C, out, hfit, hrb, hz, hout, dec, ?_⟩
    intro A hA S
    exact (iff_of_eq (congrArg (fun msg => dec msg S) (hmsgEq _ C out A _ _))).trans (hdec A hA S)
