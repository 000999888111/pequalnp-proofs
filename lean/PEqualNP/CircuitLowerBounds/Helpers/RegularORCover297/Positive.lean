import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Graph
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma tradeGraph_has_clique {t : ℕ} (ht : 1 ≤ t) (a : Fin (dVal t) → (Fin 4 → Bool)) :
    ∃ S ∈ (Finset.univ : Finset (Fin (nVal t))).powersetCard (5 * dVal t),
      S.powersetCard 2 ⊆ tradeGraph t (fun i => BlockMode.clique (a i)) := by
  have hce := core_plus_ext ht
  let emb : Fin (dVal t) × Fin 5 → Fin (nVal t) := fun ip =>
    ⟨10 * ip.1.val + 2 * ip.2.val + if bitOf (a ip.1) ip.2.val then 1 else 0, by
      split_ifs <;> omega⟩
  have hinj : Function.Injective emb := by
    intro p1 p2 h
    have hv := congrArg Fin.val h; dsimp [emb] at hv
    exact Prod.ext (Fin.ext (by split_ifs at hv <;> omega)) (Fin.ext (by split_ifs at hv <;> omega))
  refine ⟨Finset.univ.image emb, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj]; simp [mul_comm]
  · intro e he
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases Finset.mem_image.mp (hsub (Finset.mem_insert_self u {v})) with ⟨p1, -, rfl⟩
    rcases Finset.mem_image.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))) with ⟨p2, -, rfl⟩
    rw [pair_mem_tradeGraph]
    refine ⟨huv, ?_⟩
    have hne : (emb p1).val ≠ (emb p2).val := fun h => huv (Fin.ext h)
    have hu : (emb p1).val < 10 * dVal t := by dsimp [emb]; split_ifs <;> omega
    have hv : (emb p2).val < 10 * dVal t := by dsimp [emb]; split_ifs <;> omega
    have hdi : (emb p1).val / 10 = p1.1.val := by dsimp [emb]; split_ifs <;> omega
    have hdj : (emb p2).val / 10 = p2.1.val := by dsimp [emb]; split_ifs <;> omega
    simp only [graphAdj, hne, ↓reduceIte, hu, hv, and_self, hdi, hdj]
    by_cases hij : p1.1.val = p2.1.val
    · have hi_eq : p1.1 = p2.1 := Fin.ext hij
      have hp_ne : p1.2.val ≠ p2.2.val := fun h => huv (congrArg emb (Prod.ext hi_eq (Fin.ext h)))
      simp only [hij, ↓reduceIte, ↓reduceDIte, p2.1.isLt]
      have hm1 : (emb p1).val % 10 = 2 * p1.2.val + if bitOf (a p1.1) p1.2.val then 1 else 0 := by
        dsimp [emb]; split_ifs <;> omega
      have hm2 : (emb p2).val % 10 = 2 * p2.2.val + if bitOf (a p2.1) p2.2.val then 1 else 0 := by
        dsimp [emb]; split_ifs <;> omega
      rw [hm1, hm2]
      have hd1 : (2 * p1.2.val + if bitOf (a p1.1) p1.2.val then 1 else 0) / 2 = p1.2.val := by
        cases bitOf (a p1.1) p1.2.val <;> simp <;> omega
      have hd2 : (2 * p2.2.val + if bitOf (a p2.1) p2.2.val then 1 else 0) / 2 = p2.2.val := by
        cases bitOf (a p2.1) p2.2.val <;> simp <;> omega
      have hb1 : decide ((2 * p1.2.val + if bitOf (a p1.1) p1.2.val then 1 else 0) % 2 = 1) =
          bitOf (a p1.1) p1.2.val := by cases bitOf (a p1.1) p1.2.val <;> simp <;> omega
      have hb2 : decide ((2 * p2.2.val + if bitOf (a p2.1) p2.2.val then 1 else 0) % 2 = 1) =
          bitOf (a p2.1) p2.2.val := by cases bitOf (a p2.1) p2.2.val <;> simp <;> omega
      change blockAdj (.clique (a p2.1)) _ _ = true
      simp only [blockAdj, hd1, hd2, hp_ne, ↓reduceIte, blockTag, hb1, hb2]
      simp [hi_eq]
    · simp [hij]

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
