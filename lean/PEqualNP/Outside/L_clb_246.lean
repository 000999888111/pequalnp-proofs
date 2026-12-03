import Mathlib
import PEqualNP.Outside.L_clb_234
import PEqualNP.Outside.L_clb_237
import PEqualNP.Outside.L_clb_238

namespace PEqualNP.Outside.L_clb_246_aux

lemma coloring_excludes_clique {n c : ℕ} {x : Fin (n * (n - 1) / 2) → Bool}
    (f : Fin n → Fin c)
    (hf : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true →
      f i ≠ f j) :
    ¬ ∃ K : Finset (Fin n), K.card = c + 1 ∧ ∀ i ∈ K, ∀ j ∈ K,
      (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  intro h
  obtain ⟨K, hK, hEdges⟩ := h
  have hcard : (Finset.univ : Finset (Fin c)).card < K.card := by
    simp [hK]
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := f) (fun v _ => Finset.mem_univ (f v))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hf i j hlt (hEdges i hi j hj hlt) heq
  · exact hf j i hgt (hEdges j hj i hi hgt) heq.symm

end PEqualNP.Outside.L_clb_246_aux

theorem PEqualNP.Outside.L_clb_246 :
    ∀ (q d L m r t s M k l T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → 2 ^ T ≤ L → s < k → 2 ≤ l → l * (l - 1) ≤ k - s → PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (q ^ d * (q ^ d - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin (q ^ d)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l ≤ C.size + T + 3 := by
  intro q d L m r t s M k l T C hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount hTL hsk hl hlc hC hNot hEval
  obtain ⟨B, hOrd, hDisj, hLoc⟩ :=
    PEqualNP.Outside.L_clb_234 q d L m r t s M hq hd hm hr ht hs hM hL hlarge hrCount htCount hgap hsCount
  have hsPos : 1 ≤ s := by omega
  obtain ⟨D, hMono, hSize, hYes, hNo⟩ :=
    PEqualNP.Outside.L_clb_238 (q ^ d) q L k s C.size T B C hsPos hsk hTL hOrd hDisj hLoc hC le_rfl hNot hEval
  have hck : k - s < k := by omega
  refine (PEqualNP.Outside.L_clb_237 q (k - s) k l D hl hlc hck hMono hYes ?_).trans hSize
  intro x hx
  obtain ⟨f, hf⟩ := hx
  exact hNo x (PEqualNP.Outside.L_clb_246_aux.coloring_excludes_clique f hf)
