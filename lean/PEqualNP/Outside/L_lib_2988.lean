import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2988_aux

open Classical in
noncomputable def fillShore {q k : ℕ} (hk : 0 < k) (s : Finset (Fin q))
    (hs : s.Nonempty) : Fin k → {t : Finset (Fin q) // t.Nonempty} :=
  fun i =>
    if h : i.val < s.toList.length then
      ⟨{s.toList[i.val]'h}, Finset.singleton_nonempty _⟩
    else
      ⟨{hs.choose}, Finset.singleton_nonempty _⟩

open Classical in
lemma fillShore_mem {q k : ℕ} (hk : 0 < k) (s : Finset (Fin q)) (hs : s.Nonempty)
    (i : Fin k) (c : Fin q) (hc : c ∈ (fillShore hk s hs i).val) : c ∈ s := by
  dsimp [fillShore] at hc
  split_ifs at hc with h
  · rw [Finset.mem_singleton] at hc; subst hc
    exact Finset.mem_toList.mp (List.getElem_mem h)
  · rw [Finset.mem_singleton] at hc; subst hc
    exact hs.choose_spec

open Classical in
lemma fillShore_surj {q k : ℕ} (hk : 0 < k) (s : Finset (Fin q)) (hs : s.Nonempty)
    (hcard : s.card ≤ k) (c : Fin q) (hc : c ∈ s) :
    ∃ i : Fin k, (fillShore hk s hs i).val = {c} := by
  have hmem : c ∈ s.toList := Finset.mem_toList.mpr hc
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  have hlen : s.toList.length = s.card := Finset.length_toList s
  refine ⟨⟨idx, by omega⟩, ?_⟩
  dsimp [fillShore]
  rw [dif_pos hidx]; simp [hget]

open Classical in
lemma main_equiv (q a b n k : ℕ) (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    let Q := Fin q
    let L := {s : Finset Q // s.Nonempty}
    let X := Fin n → Fin a → L
    let Y := Fin n → Fin b → L
    let good := fun (x : X) (y : Y) =>
      ∃ (f : Fin n → Fin a → Q) (g : Fin n → Fin b → Q),
        (∀ v i, f v i ∈ (x v i).val) ∧ (∀ v j, g v j ∈ (y v j).val) ∧
        ∀ v i j, f v i ≠ g v j
    let cover := ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop),
      ∀ x y, good x y ↔ ∃ t, left t x ∧ right t y
    let splits := ∃ bank : Fin k → Fin n → Finset Q,
      ∀ u v : Fin n → Finset Q,
        (∀ i, (u i).Nonempty ∧ (v i).Nonempty ∧
          (u i).card ≤ a ∧ (v i).card ≤ b ∧ Disjoint (u i) (v i)) →
        ∃ t, ∀ i, u i ⊆ bank t i ∧ Disjoint (bank t i) (v i)
    let ranks := (Finset.Ico 1 q).filter (fun j => j ≤ a ∧ q - j ≤ b)
    (cover ↔ splits) ∧
      (q ≤ a + b → (cover ↔ (ranks.sum (fun j => Nat.choose q j)) ^ n ≤ k)) := by
  intro Q L X Y good cover splits ranks
  have hcov_iff_spl : cover ↔ splits := by
    constructor
    · rintro ⟨left, right, hcov⟩
      let encL : (u : Fin n → Finset Q) → (∀ i, (u i).Nonempty) → X :=
        fun u hu i => fillShore ha (u i) (hu i)
      let encR : (v : Fin n → Finset Q) → (∀ i, (v i).Nonempty) → Y :=
        fun v hv i => fillShore hb (v i) (hv i)
      have hgood_enc : ∀ (u v : Fin n → Finset Q) (hu : ∀ i, (u i).Nonempty) (hv : ∀ i, (v i).Nonempty),
          (∀ i, (u i).card ≤ a) → (∀ i, (v i).card ≤ b) →
          (good (encL u hu) (encR v hv) ↔ ∀ i, Disjoint (u i) (v i)) := by
        intro u v hu hv hua hvb
        constructor
        · rintro ⟨f, g, hf, hg, hne⟩ i
          rw [Finset.disjoint_left]
          intro c hcu hcv
          obtain ⟨ia, hia⟩ := fillShore_surj ha (u i) (hu i) (hua i) c hcu
          obtain ⟨jb, hjb⟩ := fillShore_surj hb (v i) (hv i) (hvb i) c hcv
          have h1 : f i ia = c := Finset.mem_singleton.mp (hia ▸ hf i ia)
          have h2 : g i jb = c := Finset.mem_singleton.mp (hjb ▸ hg i jb)
          exact hne i ia jb (h1.trans h2.symm)
        · intro hdisj
          refine ⟨fun i ia => ((encL u hu i ia).2).choose, fun i jb => ((encR v hv i jb).2).choose,
            fun i ia => ((encL u hu i ia).2).choose_spec, fun i jb => ((encR v hv i jb).2).choose_spec, ?_⟩
          intro i ia jb heq
          dsimp only at heq
          have h1 : ((encL u hu i ia).2).choose ∈ u i :=
            fillShore_mem ha (u i) (hu i) ia _ ((encL u hu i ia).2).choose_spec
          have h2 : ((encR v hv i jb).2).choose ∈ v i :=
            fillShore_mem hb (v i) (hv i) jb _ ((encR v hv i jb).2).choose_spec
          exact Finset.disjoint_left.mp (hdisj i) h1 (heq ▸ h2)
      let bank : Fin k → Fin n → Finset Q := fun t i =>
        Finset.univ.filter (fun c : Q =>
          ∃ (u : Fin n → Finset Q) (hu : ∀ j, (u j).Nonempty),
            (∀ j, (u j).card ≤ a) ∧ left t (encL u hu) ∧ c ∈ u i)
      refine ⟨bank, ?_⟩
      intro u v hspec
      have hu : ∀ i, (u i).Nonempty := fun i => (hspec i).1
      have hv : ∀ i, (v i).Nonempty := fun i => (hspec i).2.1
      have hua : ∀ i, (u i).card ≤ a := fun i => (hspec i).2.2.1
      have hvb : ∀ i, (v i).card ≤ b := fun i => (hspec i).2.2.2.1
      have hdj : ∀ i, Disjoint (u i) (v i) := fun i => (hspec i).2.2.2.2
      have hg : good (encL u hu) (encR v hv) := (hgood_enc u v hu hv hua hvb).mpr hdj
      obtain ⟨t, hlt, hrt⟩ := (hcov _ _).mp hg
      refine ⟨t, fun i => ⟨?_, ?_⟩⟩
      · intro c hcu
        simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, hu, hua, hlt, hcu⟩
      · rw [Finset.disjoint_left]
        intro c hcb hcv
        simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and] at hcb
        obtain ⟨u', hu', hu'a, hlt', hcu'⟩ := hcb
        have hg' : good (encL u' hu') (encR v hv) := (hcov _ _).mpr ⟨t, hlt', hrt⟩
        have hdj' := (hgood_enc u' v hu' hv hu'a hvb).mp hg' i
        exact Finset.disjoint_left.mp hdj' hcu' hcv
    · rintro ⟨bank, hbank⟩
      let left : Fin k → X → Prop := fun t x => ∀ v i, ¬ Disjoint (x v i).val (bank t v)
      let right : Fin k → Y → Prop := fun t y => ∀ v j, ¬ Disjoint (y v j).val (bank t v)ᶜ
      refine ⟨left, right, ?_⟩
      intro x y
      constructor
      · rintro ⟨f, g, hf, hg, hne⟩
        let u : Fin n → Finset Q := fun v => Finset.univ.image (f v)
        let w : Fin n → Finset Q := fun v => Finset.univ.image (g v)
        have hspec : ∀ i, (u i).Nonempty ∧ (w i).Nonempty ∧ (u i).card ≤ a ∧ (w i).card ≤ b ∧ Disjoint (u i) (w i) := by
          intro i
          refine ⟨⟨f i ⟨0, ha⟩, Finset.mem_image.mpr ⟨⟨0, ha⟩, Finset.mem_univ _, rfl⟩⟩,
                  ⟨g i ⟨0, hb⟩, Finset.mem_image.mpr ⟨⟨0, hb⟩, Finset.mem_univ _, rfl⟩⟩,
                  le_trans Finset.card_image_le (by simp),
                  le_trans Finset.card_image_le (by simp), ?_⟩
          rw [Finset.disjoint_left]
          intro c h1 h2
          obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨jb, _, heq⟩ := Finset.mem_image.mp h2
          exact hne i ia jb heq.symm
        obtain ⟨t, ht⟩ := hbank u w hspec
        refine ⟨t, ?_, ?_⟩
        · intro v i hdj
          have h1 : f v i ∈ u v := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact Finset.disjoint_left.mp hdj (hf v i) ((ht v).1 h1)
        · intro v j hdj
          have h1 : g v j ∈ w v := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          have hnot : g v j ∉ bank t v := Finset.disjoint_right.mp (ht v).2 h1
          exact Finset.disjoint_left.mp hdj (hg v j) (Finset.mem_compl.mpr hnot)
      · rintro ⟨t, hlt, hrt⟩
        have hexL : ∀ v i, ∃ c ∈ (x v i).val, c ∈ bank t v := by
          intro v i
          by_contra hno; push Not at hno
          exact hlt v i (Finset.disjoint_left.mpr hno)
        have hexR : ∀ v j, ∃ c ∈ (y v j).val, c ∉ bank t v := by
          intro v j
          by_contra hno; push Not at hno
          exact hrt v j (Finset.disjoint_left.mpr (fun c hc hcm => Finset.mem_compl.mp hcm (hno c hc)))
        refine ⟨fun v i => (hexL v i).choose, fun v j => (hexR v j).choose,
          fun v i => (hexL v i).choose_spec.1, fun v j => (hexR v j).choose_spec.1, ?_⟩
        intro v i j heq
        dsimp only at heq
        exact (hexR v j).choose_spec.2 (heq ▸ (hexL v i).choose_spec.2)
  refine ⟨hcov_iff_spl, fun hab => ?_⟩
  rw [hcov_iff_spl]
  let P : Finset (Finset Q) := Finset.univ.filter (fun S : Finset Q =>
    1 ≤ S.card ∧ S.card < q ∧ S.card ≤ a ∧ q - S.card ≤ b)
  have hP_card : P.card = ranks.sum (fun j => Nat.choose q j) := by
    have hbi : P = ranks.biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset Q)) := by
      ext S
      simp only [P, ranks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro ⟨h1, h2, h3, h4⟩
        exact ⟨S.card, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      · rintro ⟨j, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
        exact ⟨h1, h2, h3, h4⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j1 _ j2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [← hP_card]
  constructor
  · rintro ⟨bank, hbank⟩
    have hmatch : ∀ S : Fin n → P, ∃ t : Fin k, ∀ i : Fin n, bank t i = (S i).1 := by
      intro S
      have hspec : ∀ i, (S i).1.Nonempty ∧ ((S i).1ᶜ).Nonempty ∧
          (S i).1.card ≤ a ∧ ((S i).1ᶜ).card ≤ b ∧ Disjoint (S i).1 (S i).1ᶜ := by
        intro i
        have hi := (Finset.mem_filter.mp (S i).2).2
        have hcc : ((S i).1ᶜ).card = q - (S i).1.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hi.2.2.1, by omega, disjoint_compl_right⟩
      obtain ⟨t, ht⟩ := hbank (fun i => (S i).1) (fun i => (S i).1ᶜ) hspec
      refine ⟨t, fun i => Finset.Subset.antisymm ?_ (ht i).1⟩
      have hsub : bank t i ⊆ ((S i).1ᶜ)ᶜ := Finset.subset_compl_iff_disjoint_right.mpr (ht i).2
      rwa [compl_compl] at hsub
    let f : (Fin n → P) → Fin k := fun S => (hmatch S).choose
    have hinj : Function.Injective f := by
      intro S1 S2 heq
      funext i
      apply Subtype.ext
      have h1 := (hmatch S1).choose_spec i
      have h2 := (hmatch S2).choose_spec i
      dsimp [f] at heq; rw [heq] at h1
      exact h1.symm.trans h2
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  · intro hk
    have hcard_fun : Fintype.card (Fin n → P) ≤ k := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]; exact hk
    let e : (Fin n → P) ≃ Fin (Fintype.card (Fin n → P)) := Fintype.equivFin (Fin n → P)
    let bank : Fin k → Fin n → Finset Q := fun t i =>
      if h : t.val < Fintype.card (Fin n → P) then (e.symm ⟨t.val, h⟩ i).1 else ∅
    refine ⟨bank, ?_⟩
    intro u v hspec
    have hext : ∀ i : Fin n, ∃ S : P, u i ⊆ S.1 ∧ Disjoint S.1 (v i) := by
      intro i
      obtain ⟨hu_ne, hv_ne, hua, hvb, hdj⟩ := hspec i
      have huc : 1 ≤ (u i).card := Finset.card_pos.mpr hu_ne
      have hvc : 1 ≤ (v i).card := Finset.card_pos.mpr hv_ne
      have huv_card : (u i ∪ v i).card = (u i).card + (v i).card := Finset.card_union_of_disjoint hdj
      have huv_le : (u i).card + (v i).card ≤ q := by
        rw [← huv_card]; simpa [Q, Fintype.card_fin] using Finset.card_le_univ (u i ∪ v i)
      let r : ℕ := max (u i).card (q - b)
      have hcomp_card : ((u i ∪ v i)ᶜ).card = q - ((u i).card + (v i).card) := by
        rw [Finset.card_compl, Fintype.card_fin, huv_card]
      have hneed : r - (u i).card ≤ ((u i ∪ v i)ᶜ).card := by
        rw [hcomp_card]; dsimp [r]; omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
      have hEdj_u : Disjoint (u i) E := by
        rw [Finset.disjoint_left]; intro c hcu hcE
        exact (Finset.mem_compl.mp (hEsub hcE)) (Finset.mem_union_left _ hcu)
      have hEdj_v : Disjoint E (v i) := by
        rw [Finset.disjoint_left]; intro c hcE hcv
        exact (Finset.mem_compl.mp (hEsub hcE)) (Finset.mem_union_right _ hcv)
      have hScard : (u i ∪ E).card = r := by
        rw [Finset.card_union_of_disjoint hEdj_u, hEcard]; dsimp [r]; omega
      have hSmem : u i ∪ E ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hScard]
        dsimp [r]; omega
      exact ⟨⟨u i ∪ E, hSmem⟩, Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hdj, hEdj_v⟩⟩
    let S : Fin n → P := fun i => (hext i).choose
    let t : Fin k := ⟨(e S).val, lt_of_lt_of_le (e S).isLt hcard_fun⟩
    refine ⟨t, fun i => ?_⟩
    have hbt : bank t i = (S i).1 := by
      dsimp [bank, t]
      rw [if_pos (e S).isLt]
      simp
    rw [hbt]
    exact (hext i).choose_spec

end PEqualNP.Outside.L_lib_2988_aux

theorem PEqualNP.Outside.L_lib_2988 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q a b n k : Nat), 2 ≤ q → 0 < a → 0 < b →
  let Q := Fin q
  let L := {s : Finset Q // s.Nonempty}
  let X := Fin n → Fin a → L
  let Y := Fin n → Fin b → L
  let good := fun (x : X) (y : Y) =>
    ∃ (f : Fin n → Fin a → Q) (g : Fin n → Fin b → Q),
      (∀ v i, f v i ∈ (x v i).val) ∧ (∀ v j, g v j ∈ (y v j).val) ∧
      ∀ v i j, f v i ≠ g v j
  let cover := ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop),
    ∀ x y, good x y ↔ ∃ t, left t x ∧ right t y
  let splits := ∃ bank : Fin k → Fin n → Finset Q,
    ∀ u v : Fin n → Finset Q,
      (∀ i, (u i).Nonempty ∧ (v i).Nonempty ∧
        (u i).card ≤ a ∧ (v i).card ≤ b ∧ Disjoint (u i) (v i)) →
      ∃ t, ∀ i, u i ⊆ bank t i ∧ Disjoint (bank t i) (v i)
  let ranks := (Finset.Ico 1 q).filter (fun j => j ≤ a ∧ q - j ≤ b)
  (cover ↔ splits) ∧
    (q ≤ a + b → (cover ↔ (ranks.sum (fun j => Nat.choose q j)) ^ n ≤ k))) := by
  intro q a b n k hq ha hb Q L X Y good cover splits ranks
  have h := PEqualNP.Outside.L_lib_2988_aux.main_equiv q a b n k hq ha hb
  refine ⟨h.1, fun hab => ?_⟩
  have h2 := h.2 hab
  have hr : ranks = (Finset.Ico 1 q).filter (fun j => j ≤ a ∧ q - j ≤ b) := by
    ext j; simp [ranks]
  convert h2
