import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Graph
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma tradeGraph_no_clique_of_traded {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode)
    {i0 : Fin (dVal t)} {lbl : Fin 4 → Bool} {r : Fin 4}
    (htraded : cfg i0 = BlockMode.traded lbl r) :
    ¬ ∃ S ∈ (Finset.univ : Finset (Fin (nVal t))).powersetCard (5 * dVal t),
      S.powersetCard 2 ⊆ tradeGraph t cfg := by
  have hd := d_ge_three ht
  have hce := core_plus_ext ht
  have hM_pos : 0 < MVal t := by dsimp [MVal]; omega
  rintro ⟨S, hSm, hclq⟩
  have hScard : S.card = 5 * dVal t := (Finset.mem_powersetCard.mp hSm).2
  have hadj_S : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → graphAdj t cfg u v = true := by
    intro u hu v hv huv
    have hpair : ({u, v} : Finset (Fin (nVal t))) ∈ S.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩
    exact ((pair_mem_tradeGraph t cfg).mp (hclq hpair)).2
  let SC := S.filter (fun x => x.val < 10 * dVal t)
  let SE := S.filter (fun x => 10 * dVal t ≤ x.val)
  have hSC_SE : SC.card + SE.card = 5 * dVal t := by
    rw [← hScard, ← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [SC, SE, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : x.val < 10 * dVal t
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    · rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  let Bi : Fin (dVal t) → Finset (Fin (nVal t)) :=
    fun i => SC.filter (fun x => x.val / 10 = i.val)
  have hBi_le5 : ∀ i : Fin (dVal t), (Bi i).card ≤ 5 := by
    intro i
    let π : Fin (nVal t) → Fin 5 := fun x => ⟨(x.val % 10) / 2, by omega⟩
    have hinj : Set.InjOn π (Bi i : Set (Fin (nVal t))) := by
      intro a ha b hb heq
      by_contra hab
      have haSC := (Finset.mem_filter.mp ha).1
      have hbSC := (Finset.mem_filter.mp hb).1
      have haS := (Finset.mem_filter.mp haSC).1
      have hbS := (Finset.mem_filter.mp hbSC).1
      have haC := (Finset.mem_filter.mp haSC).2
      have hbC := (Finset.mem_filter.mp hbSC).2
      have haD := (Finset.mem_filter.mp ha).2
      have hbD := (Finset.mem_filter.mp hb).2
      have hadj := hadj_S a haS b hbS hab
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hp_eq : (a.val % 10) / 2 = (b.val % 10) / 2 := congrArg Fin.val heq
      simp only [graphAdj, hne, ↓reduceIte, ↓reduceDIte, haC, hbC, and_self, haD, hbD, i.isLt] at hadj
      simp [blockAdj, hp_eq] at hadj
    calc (Bi i).card = ((Bi i).image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      _ = 5 := by simp
  have hSC_sum : SC.card = ∑ i : Fin (dVal t), (Bi i).card := by
    have hdisj : ((Finset.univ : Finset (Fin (dVal t))) : Set (Fin (dVal t))).PairwiseDisjoint Bi := by
      intro i1 _ i2 _ hne
      change Disjoint (Bi i1) (Bi i2)
      rw [Finset.disjoint_left]; intro x h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (by omega))
    have hun : SC = Finset.univ.biUnion Bi := by
      ext x; simp only [Bi, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨⟨x.val / 10, by have := (Finset.mem_filter.mp hx).2; omega⟩, hx, rfl⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hun, Finset.card_biUnion hdisj]
  by_cases hSE_non : SE.Nonempty
  · obtain ⟨e, he⟩ := hSE_non
    have heS : e ∈ S := (Finset.mem_filter.mp he).1
    have heE : 10 * dVal t ≤ e.val := (Finset.mem_filter.mp he).2
    let j0 : Fin (dVal t) := ⟨(e.val - 10 * dVal t) / MVal t,
      div_lt_of_mul hM_pos (by rw [Nat.mul_comm (MVal t) (dVal t)]; have := e.isLt; omega)⟩
    have hBj0_empty : (Bi j0).card = 0 := by
      by_contra hne
      have hpos : (Bi j0).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ := hpos
      have hcSC := (Finset.mem_filter.mp hc).1
      have hcS := (Finset.mem_filter.mp hcSC).1
      have hcC := (Finset.mem_filter.mp hcSC).2
      have hcD := (Finset.mem_filter.mp hc).2
      have hce_ne : c ≠ e := fun h => by subst h; omega
      have hadj := hadj_S c hcS e heS hce_ne
      have hne_val : c.val ≠ e.val := by omega
      simp only [graphAdj, hne_val, ↓reduceIte, ↓reduceDIte, hcC, heE, not_lt.mpr heE, and_false, and_true,
        hcD, crossAdj] at hadj
      dsimp [j0] at hadj; simp at hadj
    have hSE_le3 : SE.card ≤ 3 := by
      let col : Fin (nVal t) → Fin 3 := fun x =>
        ⟨((x.val - 10 * dVal t) / MVal t) % 3, Nat.mod_lt _ (by omega)⟩
      have hinj : Set.InjOn col (SE : Set (Fin (nVal t))) := by
        intro a ha b hb heq
        by_contra hab
        have haS := (Finset.mem_filter.mp ha).1
        have hbS := (Finset.mem_filter.mp hb).1
        have haE := (Finset.mem_filter.mp ha).2
        have hbE := (Finset.mem_filter.mp hb).2
        have hadj := hadj_S a haS b hbS hab
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hcol : ((a.val - 10 * dVal t) / MVal t) % 3 = ((b.val - 10 * dVal t) / MVal t) % 3 :=
          congrArg Fin.val heq
        simp only [graphAdj, hne, ↓reduceIte, ↓reduceDIte, not_lt.mpr haE, not_lt.mpr hbE, and_false, extAdj, hcol] at hadj
        have h1 : (((b.val - 10 * dVal t) / MVal t) % 3 + 1) % 3 ≠ ((b.val - 10 * dVal t) / MVal t) % 3 := by omega
        simp only [if_neg h1, false_and, if_false, Bool.false_eq_true] at hadj
      calc SE.card = (SE.image col).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by simp
    have hSC_le : SC.card ≤ 5 * (dVal t - 1) := by
      rw [hSC_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hBj0_empty, zero_add]
      calc ∑ i ∈ Finset.univ.erase j0, (Bi i).card ≤ ∑ _i ∈ Finset.univ.erase j0, 5 :=
            Finset.sum_le_sum fun i _ => hBi_le5 i
        _ = (Finset.univ.erase j0).card * 5 := by simp
        _ = 5 * (dVal t - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [mul_comm]
    omega
  · have hSE_zero : SE.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSE_non)
    have hBi0_le4 : (Bi i0).card ≤ 4 := by
      let T : Finset (Fin 10) := (Bi i0).image (fun x => ⟨x.val % 10, Nat.mod_lt _ (by omega)⟩)
      have hinj : Set.InjOn (fun x : Fin (nVal t) => (⟨x.val % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10))
          (Bi i0 : Set (Fin (nVal t))) := by
        intro a ha b hb heq
        have haD := (Finset.mem_filter.mp ha).2
        have hbD := (Finset.mem_filter.mp hb).2
        have hm := congrArg Fin.val heq; dsimp at hm; exact Fin.ext (by omega)
      rw [← Finset.card_image_of_injOn hinj]
      refine blockAdj_traded_no_K5 lbl r T fun s1 hs1 s2 hs2 hne => ?_
      rcases Finset.mem_image.mp hs1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hne (by subst h; rfl)
      have haSC := (Finset.mem_filter.mp ha).1
      have hbSC := (Finset.mem_filter.mp hb).1
      have hadj := hadj_S a (Finset.mem_filter.mp haSC).1 b (Finset.mem_filter.mp hbSC).1 hab
      have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have haC := (Finset.mem_filter.mp haSC).2
      have hbC := (Finset.mem_filter.mp hbSC).2
      have haD := (Finset.mem_filter.mp ha).2
      have hbD := (Finset.mem_filter.mp hb).2
      simp only [graphAdj, hne_val, ↓reduceIte, ↓reduceDIte, haC, hbC, and_self, haD, hbD, i0.isLt] at hadj
      have hfin : (⟨i0.val, i0.isLt⟩ : Fin (dVal t)) = i0 := rfl
      change blockAdj (cfg i0) (a.val % 10) (b.val % 10) = true at hadj
      rw [htraded] at hadj; exact hadj
    have hSC_le : SC.card ≤ 4 + 5 * (dVal t - 1) := by
      rw [hSC_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, (Bi i).card ≤ 5 * (dVal t - 1) := by
        calc ∑ i ∈ Finset.univ.erase i0, (Bi i).card ≤ ∑ _i ∈ Finset.univ.erase i0, 5 :=
              Finset.sum_le_sum fun i _ => hBi_le5 i
          _ = (Finset.univ.erase i0).card * 5 := by simp
          _ = 5 * (dVal t - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [mul_comm]
      omega
    omega


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
