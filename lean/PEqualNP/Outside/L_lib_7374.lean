import Mathlib

namespace PEqualNP.Outside.L_lib_7374

private lemma fiveRing {R : Type} [CommRing R] (hchar : (3 : R) = 0)
    (a b c d e : R) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hd : d * d = 1) (he : e * e = 1) (hs : a + b + c + d + e = 0) :
    a * b + b * c + c * d + d * e + e * a = 1 ∧
    (a + b) ^ 2 + (b + c) ^ 2 + (c + d) ^ 2 + (d + e) ^ 2 + (e + a) ^ 2 = 0 := by
  have ht : a * b + b * c + c * d + d * e + e * a = 1 := by
    linear_combination
      (b + e + 2 * a * b * d + a * c * d + a * b * e + 2 * a * c * e) * hs -
      (2 * b * d + c * d + b * e + 2 * c * e) * ha -
      (1 + 2 * a * d + a * e) * hb - (a * d + 2 * a * e) * hc -
      (2 * a * b + a * c) * hd - (1 + a * b + 2 * a * c) * he -
      (a * b + a * e + 1 + b * d + b * e + c * e + a * b * c * d +
        a * b * d * e + a * c * d * e + a * b * c * e + a * d + a * c) * hchar
  refine ⟨ht, ?_⟩
  linear_combination 2 * (ha + hb + hc + hd + he + ht) + 4 * hchar

private lemma fiveDifferences {R : Type} [CommRing R] (hchar : (3 : R) = 0)
    (x : Fin 5 → R) :
    let step1 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 1) % 5, Nat.mod_lt (i.val + 1) (Nat.succ_pos 4)⟩
    let step2 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 2) % 5, Nat.mod_lt (i.val + 2) (Nat.succ_pos 4)⟩
    (∀ i : Fin 5, (x i - x (step1 i)) ^ (2 : ℕ) = (1 : R)) →
    (Finset.univ : Finset (Fin 5)).sum (fun i : Fin 5 => (x i - x (step2 i)) ^ (2 : ℕ)) = (0 : R) ∧
    (Finset.univ : Finset (Fin 5)).sum (fun i : Fin 5 => x i * x (step2 i) - x i * x (step1 i)) = (1 : R) := by
  dsimp only
  intro hx
  have h0 : (x 0 - x 1) ^ 2 = 1 := hx 0
  have h1 : (x 1 - x 2) ^ 2 = 1 := hx 1
  have h2 : (x 2 - x 3) ^ 2 = 1 := hx 2
  have h3 : (x 3 - x 4) ^ 2 = 1 := hx 3
  have h4 : (x 4 - x 0) ^ 2 = 1 := hx 4
  have h := fiveRing hchar (x 0 - x 1) (x 1 - x 2) (x 2 - x 3) (x 3 - x 4) (x 4 - x 0)
    (by simpa only [pow_two] using h0) (by simpa only [pow_two] using h1)
    (by simpa only [pow_two] using h2) (by simpa only [pow_two] using h3)
    (by simpa only [pow_two] using h4) (by ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  let gap := x 0 * x 2 - x 0 * x 1 + (x 1 * x 3 - x 1 * x 2) +
    (x 2 * x 4 - x 2 * x 3) + (x 3 * x 0 - x 3 * x 4) + (x 4 * x 1 - x 4 * x 0)
  change (x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 4) ^ 2 +
    (x 3 - x 0) ^ 2 + (x 4 - x 1) ^ 2 = 0 ∧ gap = 1
  have hdiag : (x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 4) ^ 2 +
      (x 3 - x 0) ^ 2 + (x 4 - x 1) ^ 2 = 0 := by
    calc
      _ = ((x 0 - x 1) + (x 1 - x 2)) ^ 2 + ((x 1 - x 2) + (x 2 - x 3)) ^ 2 +
          ((x 2 - x 3) + (x 3 - x 4)) ^ 2 + ((x 3 - x 4) + (x 4 - x 0)) ^ 2 +
          ((x 4 - x 0) + (x 0 - x 1)) ^ 2 := by ring
      _ = 0 := h.2
  refine ⟨hdiag, ?_⟩
  have hgap : 2 * gap = 5 := by
    dsimp only [gap]
    linear_combination h0 + h1 + h2 + h3 + h4 - hdiag
  linear_combination -hgap + (gap - 2) * hchar

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma fiveColor : ∀ (c : Fin 5 → Fin 3),
    let step1 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 1) % 5, Nat.mod_lt (i.val + 1) (Nat.succ_pos 4)⟩
    let step2 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 2) % 5, Nat.mod_lt (i.val + 2) (Nat.succ_pos 4)⟩
    (∀ i : Fin 5, c i ≠ c (step1 i)) →
    ((Finset.univ : Finset (Fin 5)).filter (fun i : Fin 5 => c i ≠ c (step2 i))).card = 3 ∧
    ((Finset.univ : Finset (Fin 5)).filter (fun i : Fin 5 => c i = c (step2 i))).card = 2 := by
  decide +kernel

end PEqualNP.Outside.L_lib_7374

theorem PEqualNP.Outside.L_lib_7374 :
(∀ (R : Type) [CommRing R], (3 : R) = (0 : R) →
  (∀ (d0 d1 d2 d3 d4 : R),
    d0 * d0 = (1 : R) → d1 * d1 = (1 : R) → d2 * d2 = (1 : R) →
    d3 * d3 = (1 : R) → d4 * d4 = (1 : R) →
    d0 + d1 + d2 + d3 + d4 = (0 : R) →
    d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0 = (1 : R) ∧
    (d0 + d1) ^ (2 : ℕ) + (d1 + d2) ^ (2 : ℕ) + (d2 + d3) ^ (2 : ℕ) +
      (d3 + d4) ^ (2 : ℕ) + (d4 + d0) ^ (2 : ℕ) = (0 : R)) ∧
  (∀ (x : Fin 5 → R),
    let step1 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 1) % 5, Nat.mod_lt (i.val + 1) (Nat.succ_pos 4)⟩
    let step2 (i : Fin 5) : Fin 5 :=
      ⟨(i.val + 2) % 5, Nat.mod_lt (i.val + 2) (Nat.succ_pos 4)⟩
    (∀ i : Fin 5, (x i - x (step1 i)) ^ (2 : ℕ) = (1 : R)) →
    (Finset.univ : Finset (Fin 5)).sum (fun i : Fin 5 => (x i - x (step2 i)) ^ (2 : ℕ)) = (0 : R) ∧
    (Finset.univ : Finset (Fin 5)).sum (fun i : Fin 5 => x i * x (step2 i) - x i * x (step1 i)) = (1 : R))) ∧
(∀ (c : Fin 5 → Fin 3),
  let step1 (i : Fin 5) : Fin 5 :=
    ⟨(i.val + 1) % 5, Nat.mod_lt (i.val + 1) (Nat.succ_pos 4)⟩
  let step2 (i : Fin 5) : Fin 5 :=
    ⟨(i.val + 2) % 5, Nat.mod_lt (i.val + 2) (Nat.succ_pos 4)⟩
  (∀ i : Fin 5, c i ≠ c (step1 i)) →
  ((Finset.univ : Finset (Fin 5)).filter (fun i : Fin 5 => c i ≠ c (step2 i))).card = 3 ∧
  ((Finset.univ : Finset (Fin 5)).filter (fun i : Fin 5 => c i = c (step2 i))).card = 2) := by
  refine ⟨?_, PEqualNP.Outside.L_lib_7374.fiveColor⟩
  intro R _ hchar
  exact ⟨PEqualNP.Outside.L_lib_7374.fiveRing hchar,
    PEqualNP.Outside.L_lib_7374.fiveDifferences hchar⟩
