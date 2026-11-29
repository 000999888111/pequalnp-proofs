import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace PEqualNP.Outside.L_lib_3049_aux

open Classical in
private lemma main_thm (a r s : Nat) (ha : 3 ≤ a) (hr : 1 ≤ r)
    (F : Finset ((Fin a × Fin r) → Fin s)) :
    let q := a - 1 + r
    let T := Fin (a - 1) ⊕ ((Fin a × Fin r) × Fin s)
    let V := Fin (a - 1) ⊕ (Fin a × Fin r)
    let A := (Fin a × Fin r) → Fin s
    let part : V → (Fin (a - 1) ⊕ Fin r) :=
      Sum.elim Sum.inl (fun z => Sum.inr z.2)
    let site : A → V → T := fun x =>
      Sum.elim Sum.inl (fun z => Sum.inr (z, x z))
    let fits := fun (c : T → Fin q) (x : A) (U : Finset (Fin a)) =>
      ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧
        ∀ i ∈ U, ∀ j : Fin r, g i ≠ c (Sum.inr ((i, j), x (i, j)))
    let full := (Finset.univ : Finset (Fin a))
    (∀ (c : T → Fin q) (x : A), ∀ U : Finset (Fin a),
      U ≠ full → fits c x U) ∧
    ∀ x : A, (∃ c : T → Fin q,
      (∀ v w : V, part v ≠ part w → c (site x v) ≠ c (site x w)) ∧
      ∀ y ∈ F, fits c y full) ↔ x ∉ F := by
  intro q T V A part site fits full
  have hq_pos : 0 < q := by dsimp [q]; omega
  let L : (T → Fin q) → A → Fin a → Finset (Fin q) := fun c x i =>
    Finset.univ.filter (fun col => ∀ j : Fin r, col ≠ c (Sum.inr ((i, j), x (i, j))))
  have hL_card : ∀ (c : T → Fin q) (x : A) (i : Fin a), a - 1 ≤ (L c x i).card := by
    intro c x i
    let B := (Finset.univ : Finset (Fin r)).image (fun j => c (Sum.inr ((i, j), x (i, j))))
    have hdiff : Finset.univ \ L c x i ⊆ B := by
      intro col hcol
      rw [Finset.mem_sdiff] at hcol
      have hnot : ¬ ∀ j : Fin r, col ≠ c (Sum.inr ((i, j), x (i, j))) := fun h =>
        hcol.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ col, h⟩)
      push Not at hnot
      obtain ⟨j, rfl⟩ := hnot
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hB_le : B.card ≤ r := by
      calc B.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by rw [Finset.card_univ, Fintype.card_fin]
    have hcard_diff : (Finset.univ \ L c x i).card ≤ r := le_trans (Finset.card_le_card hdiff) hB_le
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L c x i))
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    dsimp [q] at hadd
    omega
  constructor
  · intro c x U hUne
    have hUcard : U.card ≤ a - 1 := by
      have hlt : U.card < (Finset.univ : Finset (Fin a)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ U, hUne⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      omega
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0, hq_pos⟩, fun i hi => False.elim (Finset.notMem_empty i hi),
        fun i hi => False.elim (Finset.notMem_empty i hi)⟩
    | @insert i U' hiU ih =>
      have hU'card : U'.card ≤ a - 1 := by
        rw [Finset.card_insert_of_notMem hiU] at hUcard; omega
      have hU'lt : U'.card < a - 1 := by
        rw [Finset.card_insert_of_notMem hiU] at hUcard; omega
      obtain ⟨g, hginj, hgf⟩ := ih (by
        intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_univ, Fintype.card_fin] at hc; omega) hU'card
      have hne_rem : (L c x i \ U'.image g).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : L c x i ⊆ U'.image g := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have h1 := hL_card c x i
        have h2 := Finset.card_le_card hsub
        have h3 : (U'.image g).card ≤ U'.card := Finset.card_image_le
        omega
      obtain ⟨col, hcol⟩ := hne_rem
      rw [Finset.mem_sdiff] at hcol
      let g' : Fin a → Fin q := fun k => if k = i then col else g k
      refine ⟨g', ?_, ?_⟩
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hk1 hk2
        dsimp [g'] at heq
        rcases hk1 with rfl | hk1' <;> rcases hk2 with rfl | hk2'
        · rfl
        · have hne : k2 ≠ k1 := fun h => hiU (h ▸ hk2')
          simp only [↓reduceIte, hne] at heq
          exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨k2, hk2', heq.symm⟩))
        · have hne : k1 ≠ k2 := fun h => hiU (h ▸ hk1')
          simp only [↓reduceIte, hne] at heq
          exact False.elim (hcol.2 (Finset.mem_image.mpr ⟨k1, hk1', heq⟩))
        · have hne1 : k1 ≠ i := fun h => hiU (h ▸ hk1')
          have hne2 : k2 ≠ i := fun h => hiU (h ▸ hk2')
          simp only [hne1, hne2, ↓reduceIte] at heq
          exact hginj hk1' hk2' heq
      · intro k hk j
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · dsimp [g']; simp only [↓reduceIte]
          exact (Finset.mem_filter.mp hcol.1).2 j
        · have hne : k ≠ i := fun h => hiU (h ▸ hk')
          dsimp [g']; simp only [hne, ↓reduceIte]
          exact hgf k hk' j
  · intro x
    constructor
    · rintro ⟨c, hprop, hfits⟩ hxF
      obtain ⟨g, hginj, hgf⟩ := hfits x hxF
      let Anch : Finset (Fin q) := (Finset.univ : Finset (Fin (a - 1))).image (fun k => c (Sum.inl k))
      have hAnch_inj : Function.Injective (fun k : Fin (a - 1) => c (Sum.inl k)) := by
        intro k1 k2 heq
        by_contra hne
        exact hprop (Sum.inl k1) (Sum.inl k2) (by dsimp [part]; intro h; exact hne (Sum.inl.inj h)) heq
      have hAnch_card : Anch.card = a - 1 := by
        rw [Finset.card_image_of_injective _ hAnch_inj, Finset.card_univ, Fintype.card_fin]
      have hg_in_Anch : ∀ i : Fin a, g i ∈ Anch := by
        intro i
        let Bi : Finset (Fin q) := (Finset.univ : Finset (Fin r)).image (fun j => c (Sum.inr ((i, j), x (i, j))))
        have hBi_inj : Function.Injective (fun j : Fin r => c (Sum.inr ((i, j), x (i, j)))) := by
          intro j1 j2 heq
          by_contra hne
          exact hprop (Sum.inr (i, j1)) (Sum.inr (i, j2)) (by dsimp [part]; intro h; exact hne (Sum.inr.inj h)) heq
        have hBi_card : Bi.card = r := by
          rw [Finset.card_image_of_injective _ hBi_inj, Finset.card_univ, Fintype.card_fin]
        have hdisj : Disjoint Anch Bi := by
          rw [Finset.disjoint_left]
          intro col h1 h2
          rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
          exact hprop (Sum.inl k) (Sum.inr (i, j)) (by dsimp [part]; exact Sum.inl_ne_inr) heq.symm
        have hunion_card : (Anch ∪ Bi).card = q := by
          rw [Finset.card_union_of_disjoint hdisj, hAnch_card, hBi_card]
        have hunion_eq : Anch ∪ Bi = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hunion_card, Fintype.card_fin])
        have hmem : g i ∈ Anch ∪ Bi := by rw [hunion_eq]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with hA | hB
        · exact hA
        · rcases Finset.mem_image.mp hB with ⟨j, _, heq⟩
          exact False.elim (hgf i (Finset.mem_univ i) j heq.symm)
      have hsub : (Finset.univ : Finset (Fin a)).image g ⊆ Anch := by
        intro col hcol
        rcases Finset.mem_image.mp hcol with ⟨i, _, rfl⟩
        exact hg_in_Anch i
      have hcard_img : ((Finset.univ : Finset (Fin a)).image g).card = a := by
        rw [Finset.card_image_of_injOn hginj, Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_card hsub
      omega
    · intro hxnotF
      let c : T → Fin q := fun t =>
        match t with
        | Sum.inl k => ⟨k.val, by dsimp [q]; omega⟩
        | Sum.inr ((i, j), l) =>
          if l = x (i, j) then ⟨a - 1 + j.val, by dsimp [q]; omega⟩
          else if i.val = 0 then ⟨0, by dsimp [q]; omega⟩
          else ⟨1, by dsimp [q]; omega⟩
      refine ⟨c, ?_, ?_⟩
      · intro v w hpart heq
        rcases v with k1 | ⟨i1, j1⟩ <;> rcases w with k2 | ⟨i2, j2⟩
        · have hv := congrArg Fin.val heq
          dsimp [c, site] at hv
          exact hpart (congrArg Sum.inl (Fin.ext hv))
        · have hv := congrArg Fin.val heq
          dsimp [c, site] at hv
          simp only [↓reduceIte] at hv
          omega
        · have hv := congrArg Fin.val heq
          dsimp [c, site] at hv
          simp only [↓reduceIte] at hv
          omega
        · have hv := congrArg Fin.val heq
          dsimp [c, site] at hv
          simp only [↓reduceIte] at hv
          exact hpart (congrArg Sum.inr (Fin.ext (by dsimp at hv ⊢; omega)))
      · intro y hyF
        have hne_yx : y ≠ x := fun h => hxnotF (h ▸ hyF)
        have hex_diff : ∃ i0 : Fin a, ∃ j0 : Fin r, y (i0, j0) ≠ x (i0, j0) := by
          by_contra hall
          push Not at hall
          apply hne_yx
          funext z; exact hall z.1 z.2
        obtain ⟨i0, j0, hdiff⟩ := hex_diff
        have hhall : ∀ U : Finset (Fin a), U.card ≤ (U.biUnion (L c y)).card := by
          intro U
          by_cases hU0 : U.card = 0
          · omega
          · by_cases hUle : U.card ≤ a - 1
            · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
              have h1 := hL_card c y i
              have h2 := Finset.card_le_card (Finset.subset_biUnion_of_mem (L c y) hi)
              omega
            · have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by
                have hle := Finset.card_le_univ U
                rw [Fintype.card_fin] at hle ⊢; omega)
              rw [hUuniv, Finset.card_univ, Fintype.card_fin]
              let emb : Fin (a - 1) → Fin q := fun k => ⟨k.val, by dsimp [q]; omega⟩
              have hemb_inj : Function.Injective emb := fun k1 k2 h => Fin.ext (by
                have hv := congrArg Fin.val h; dsimp [emb] at hv; exact hv)
              let target : Finset (Fin q) :=
                insert ⟨a - 1 + j0.val, by dsimp [q]; omega⟩
                  ((Finset.univ : Finset (Fin (a - 1))).image emb)
              have htarget_card : target.card = a := by
                have hnot : (⟨a - 1 + j0.val, by dsimp [q]; omega⟩ : Fin q) ∉
                    (Finset.univ : Finset (Fin (a - 1))).image emb := by
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
                  have hv := congrArg Fin.val heq; dsimp [emb] at hv; omega
                rw [Finset.card_insert_of_notMem hnot,
                    Finset.card_image_of_injective _ hemb_inj,
                    Finset.card_univ, Fintype.card_fin]
                omega
              have htarget_sub : target ⊆ Finset.univ.biUnion (L c y) := by
                intro col hcol
                rcases Finset.mem_insert.mp hcol with rfl | hmem_img
                · refine Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
                  dsimp [c]
                  by_cases hyeq : y (i0, j) = x (i0, j)
                  · simp only [hyeq, ↓reduceIte]
                    intro heq
                    have hv := congrArg Fin.val heq; dsimp at hv
                    have hj : j = j0 := Fin.ext (by omega)
                    rw [hj] at hyeq; exact hdiff hyeq
                  · simp only [hyeq, ↓reduceIte]
                    by_cases hi0 : i0.val = 0
                    · simp only [hi0, ↓reduceIte]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                    · simp only [hi0, ↓reduceIte]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                · rcases Finset.mem_image.mp hmem_img with ⟨k, _, rfl⟩
                  by_cases hk0 : k.val = 0
                  · refine Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
                    dsimp [c, emb]
                    split_ifs
                    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                  · refine Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
                    dsimp [c, emb]
                    split_ifs
                    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
                    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
              have hle_t := Finset.card_le_card htarget_sub
              omega
        obtain ⟨g, hginj, hgf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (L c y)).mp hhall
        exact ⟨g, hginj.injOn, fun i _ j => (Finset.mem_filter.mp (hgf i)).2 j⟩

end PEqualNP.Outside.L_lib_3049_aux

theorem PEqualNP.Outside.L_lib_3049 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a r s : Nat, 3 ≤ a → 1 ≤ r →
  let q := a-1+r
  let T := Fin (a-1) ⊕ ((Fin a × Fin r) × Fin s)
  let V := Fin (a-1) ⊕ (Fin a × Fin r)
  let A := (Fin a × Fin r) → Fin s
  let part : V → (Fin (a-1) ⊕ Fin r) :=
    Sum.elim Sum.inl (fun z => Sum.inr z.2)
  let site : A → V → T := fun x =>
    Sum.elim Sum.inl (fun z => Sum.inr (z, x z))
  let fits := fun (c : T → Fin q) (x : A) (U : Finset (Fin a)) =>
    ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧
      ∀ i ∈ U, ∀ j : Fin r, g i ≠ c (Sum.inr ((i,j), x (i,j)))
  let full := (Finset.univ : Finset (Fin a))
  ∀ F : Finset A,
    (∀ (c : T → Fin q) (x : A), ∀ U : Finset (Fin a),
      U ≠ full → fits c x U) ∧
    ∀ x : A, (∃ c : T → Fin q,
      (∀ v w : V, part v ≠ part w → c (site x v) ≠ c (site x w)) ∧
      ∀ y ∈ F, fits c y full) ↔ x ∉ F := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro a r s ha hr q T V A part site fits full F
  exact PEqualNP.Outside.L_lib_3049_aux.main_thm a r s ha hr F
