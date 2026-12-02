import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7354

private def step (a b : Fin 3) : ℤ :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

private theorem part1 :
    ∀ c0 c1 c2 c3 : Fin 3, c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 →
      let y1 := step c0 c1
      let y2 := step c1 c2
      let y3 := step c2 c3
      1 + y1 * y2 + y2 * y3 + y3 * y1 = if c0 = c3 then 4 else 0 := by
  decide

private theorem part2_aux :
    ∀ c0 c1 c2 c3 c4 : Fin 3,
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c4 ≠ c0 →
      let y0 := step c0 c1
      let y1 := step c1 c2
      let y2 := step c2 c3
      let y3 := step c3 c4
      let y4 := step c4 c0
      (y0 + y1 + y2 + y3 + y4) ^ 2 = 9 ∧
      (y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0) = 1 ∧
      (y0 * y2 + y1 * y3 + y2 * y4 + y3 * y0 + y4 * y1) = 1 ∧
      3 * (y1 * y2) = 1 + y0 * y1 + y0 * y2 - 2 * y0 * y3 - 2 * y0 * y4 := by
  decide

private theorem part3_aux :
    ∀ c0 c1 c2 c3 c4 c5 : Fin 3,
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c4 ≠ c5 → c5 ≠ c0 →
      let y0 := step c0 c1
      let y1 := step c1 c2
      let y2 := step c2 c3
      let y3 := step c3 c4
      let y4 := step c4 c5
      let y5 := step c5 c0
      let s := y0 + y1 + y2 + y3 + y4 + y5
      (s * (y0 - y1) = 0 ∧ s * (y0 - y2) = 0 ∧ s * (y0 - y3) = 0 ∧
       s * (y0 - y4) = 0 ∧ s * (y0 - y5) = 0) ∧
      y0 * y1 + y1 * y2 + y2 * y0 = y3 * y4 + y4 * y5 + y5 * y3 ∧
      (s ^ 2 = 0 ∨ s ^ 2 = 36) := by
  decide

private theorem part4_aux :
    ∀ c0 c1 c2 c3 c4 c5 c6 : Fin 3,
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c4 ≠ c5 → c5 ≠ c6 → c6 ≠ c0 →
      let y0 := step c0 c1
      let y1 := step c1 c2
      let y2 := step c2 c3
      let y3 := step c3 c4
      let y4 := step c4 c5
      let y5 := step c5 c6
      let y6 := step c6 c0
      (y0 + y1 + y2 + y3 + y4 + y5 + y6) ^ 2 = 9 ∧
      (y0 * y1 + y1 * y2 + y2 * y0) + (y3 * y4 + y4 * y5 + y5 * y3) ≤ 2 := by
  decide

private theorem part2 :
    ∀ c : Fin 5 → Fin 3, (∀ i : Fin 5, c i ≠ c (i + 1)) →
      let y : Fin 5 → ℤ := fun i => step (c i) (c (i + 1))
      (Finset.univ.sum y) ^ 2 = 9 ∧
      Finset.univ.sum (fun i : Fin 5 => y i * y (i + 1)) = 1 ∧
      Finset.univ.sum (fun i : Fin 5 => y i * y (i + 2)) = 1 ∧
      3 * (y 1 * y 2) = 1 + y 0 * y 1 + y 0 * y 2 - 2 * y 0 * y 3 - 2 * y 0 * y 4 := by
  intro c hc
  have h := part2_aux (c 0) (c 1) (c 2) (c 3) (c 4) (hc 0) (hc 1) (hc 2) (hc 3) (hc 4)
  simpa [Fin.sum_univ_five] using h

private theorem part3 :
    ∀ c : Fin 6 → Fin 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
      let y : Fin 6 → ℤ := fun i => step (c i) (c (i + 1))
      (∀ i j : Fin 6, (Finset.univ.sum y) * (y i - y j) = 0) ∧
      y 0 * y 1 + y 1 * y 2 + y 2 * y 0 = y 3 * y 4 + y 4 * y 5 + y 5 * y 3 ∧
      ((Finset.univ.sum y) ^ 2 = 0 ∨ (Finset.univ.sum y) ^ 2 = 36) := by
  intro c hc
  have h := part3_aux (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
  rcases h with ⟨⟨h01, h02, h03, h04, h05⟩, heq, hsq⟩
  refine ⟨?_, heq, ?_⟩
  · intro i j
    have hi : ∀ k : Fin 6, (Finset.univ.sum (fun m : Fin 6 => step (c m) (c (m + 1)))) *
        (step (c 0) (c 1) - step (c k) (c (k + 1))) = 0 := by
      intro k
      fin_cases k
      · simp
      · simpa [Fin.sum_univ_six] using h01
      · simpa [Fin.sum_univ_six] using h02
      · simpa [Fin.sum_univ_six] using h03
      · simpa [Fin.sum_univ_six] using h04
      · simpa [Fin.sum_univ_six] using h05
    have h1 := hi i
    have h2 := hi j
    linarith
  · simpa [Fin.sum_univ_six] using hsq

private theorem part4 :
    ∀ c : Fin 7 → Fin 3, (∀ i : Fin 7, c i ≠ c (i + 1)) →
      let y : Fin 7 → ℤ := fun i => step (c i) (c (i + 1))
      (Finset.univ.sum y) ^ 2 = 9 ∧
      (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) + (y 3 * y 4 + y 4 * y 5 + y 5 * y 3) ≤ 2 := by
  intro c hc
  have h := part4_aux (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5) (hc 6)
  simpa [Fin.sum_univ_seven] using h

end PEqualNP.Outside.L_lib_7354

theorem PEqualNP.Outside.L_lib_7354 : (let step : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1; (∀ c0 c1 c2 c3 : Fin 3, c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → let y1 := step c0 c1; let y2 := step c1 c2; let y3 := step c2 c3; 1 + y1 * y2 + y2 * y3 + y3 * y1 = if c0 = c3 then 4 else 0) ∧ (∀ c : Fin 5 → Fin 3, (∀ i : Fin 5, c i ≠ c (i + 1)) → let y : Fin 5 → ℤ := fun i => step (c i) (c (i + 1)); (Finset.univ.sum y) ^ 2 = 9 ∧ Finset.univ.sum (fun i : Fin 5 => y i * y (i + 1)) = 1 ∧ Finset.univ.sum (fun i : Fin 5 => y i * y (i + 2)) = 1 ∧ 3 * (y 1 * y 2) = 1 + y 0 * y 1 + y 0 * y 2 - 2 * y 0 * y 3 - 2 * y 0 * y 4) ∧ (∀ c : Fin 6 → Fin 3, (∀ i : Fin 6, c i ≠ c (i + 1)) → let y : Fin 6 → ℤ := fun i => step (c i) (c (i + 1)); (∀ i j : Fin 6, (Finset.univ.sum y) * (y i - y j) = 0) ∧ y 0 * y 1 + y 1 * y 2 + y 2 * y 0 = y 3 * y 4 + y 4 * y 5 + y 5 * y 3 ∧ ((Finset.univ.sum y) ^ 2 = 0 ∨ (Finset.univ.sum y) ^ 2 = 36)) ∧ (∀ c : Fin 7 → Fin 3, (∀ i : Fin 7, c i ≠ c (i + 1)) → let y : Fin 7 → ℤ := fun i => step (c i) (c (i + 1)); (Finset.univ.sum y) ^ 2 = 9 ∧ (y 0 * y 1 + y 1 * y 2 + y 2 * y 0) + (y 3 * y 4 + y 4 * y 5 + y 5 * y 3) ≤ 2)) :=
  ⟨PEqualNP.Outside.L_lib_7354.part1,
   PEqualNP.Outside.L_lib_7354.part2,
   PEqualNP.Outside.L_lib_7354.part3,
   PEqualNP.Outside.L_lib_7354.part4⟩
