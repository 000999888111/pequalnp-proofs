import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7517_aux

def X (c : Fin 3) : ℤ := if c = 0 then 2 else -1

def Y (c : Fin 3) : ℤ := if c = 0 then 0 else if c = 1 then 1 else -1

lemma colour_split : ∀ c d : Fin 3, d ≠ c →
    (1 : ℤ) = (if d = c + 1 then 1 else 0) + (if d = c + 2 then 1 else 0) ∧
    X d = (if d = c + 1 then X (c + 1) else 0) +
      (if d = c + 2 then X (c + 2) else 0) ∧
    Y d = (if d = c + 1 then Y (c + 1) else 0) +
      (if d = c + 2 then Y (c + 2) else 0) := by
  decide +kernel

lemma sum_indicator {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] (z : ℤ) :
    s.sum (fun w => if p w then z else 0) = ((s.filter p).card : ℤ) * z := by
  rw [← Finset.sum_filter]
  simp

lemma neighbour_sums {n : ℕ} (s : Finset (Fin n)) (colour : Fin n → Fin 3)
    (c : Fin 3) (h : ∀ w ∈ s, colour w ≠ c) :
    let a : ℤ := (s.filter (fun w => colour w = c + 1)).card
    let b : ℤ := (s.filter (fun w => colour w = c + 2)).card
    (s.card : ℤ) = a + b ∧
      s.sum (fun w => X (colour w)) = a * X (c + 1) + b * X (c + 2) ∧
      s.sum (fun w => Y (colour w)) = a * Y (c + 1) + b * Y (c + 2) := by
  dsimp only
  constructor
  · calc
      (s.card : ℤ) = s.sum (fun _ => (1 : ℤ)) := by simp
      _ = s.sum (fun w => (if colour w = c + 1 then (1 : ℤ) else 0) +
          (if colour w = c + 2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (colour_split c (colour w) (h w hw)).1
      _ = _ := by rw [Finset.sum_add_distrib, sum_indicator, sum_indicator]; simp
  constructor
  · calc
      s.sum (fun w => X (colour w)) =
          s.sum (fun w => (if colour w = c + 1 then X (c + 1) else 0) +
            (if colour w = c + 2 then X (c + 2) else 0)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (colour_split c (colour w) (h w hw)).2.1
      _ = _ := by rw [Finset.sum_add_distrib, sum_indicator, sum_indicator]
  · calc
      s.sum (fun w => Y (colour w)) =
          s.sum (fun w => (if colour w = c + 1 then Y (c + 1) else 0) +
            (if colour w = c + 2 then Y (c + 2) else 0)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (colour_split c (colour w) (h w hw)).2.2
      _ = _ := by rw [Finset.sum_add_distrib, sum_indicator, sum_indicator]

lemma coordinate_energy (c : Fin 3) (a b : ℤ) :
    (2 * (a * X (c + 1) + b * X (c + 2)) + (a + b) * X c) ^ 2 +
      3 * (2 * (a * Y (c + 1) + b * Y (c + 2)) + (a + b) * Y c) ^ 2 =
      12 * (a - b) ^ 2 := by
  fin_cases c <;> norm_num [X, Y] <;> ring

end PEqualNP.Outside.L_lib_7517_aux

namespace PEqualNP.Outside.L_lib_7517_aux

lemma odd_diff_square_ge_one (a b : ℕ) (h : Odd (a + b)) :
    (1 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := by
  rcases h with ⟨k, hk⟩
  have hn : (a : ℤ) - (b : ℤ) ≠ 0 := by
    intro he
    have he' : a = b := by exact_mod_cast (sub_eq_zero.mp he)
    omega
  have hd : (a : ℤ) - (b : ℤ) ≤ -1 ∨ 1 ≤ (a : ℤ) - (b : ℤ) := by omega
  rcases hd with hd | hd
  · nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ) + 1)]
  · nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ) - 1)]

end PEqualNP.Outside.L_lib_7517_aux

open PEqualNP.Outside.L_lib_7517_aux in
theorem PEqualNP.Outside.L_lib_7517 : ∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (colour : Fin n → Fin 3),
  (∀ v, v ∉ N v) →
  (∀ v w, w ∈ N v ↔ v ∈ N w) →
  (∀ v w, w ∈ N v → colour w ≠ colour v) →
  let x : Fin n → ℤ := fun v => if colour v = 0 then 2 else -1
  let y : Fin n → ℤ := fun v =>
    if colour v = 0 then 0 else if colour v = 1 then 1 else -1
  let op : (Fin n → ℤ) → Fin n → ℤ := fun f v =>
    2 * (N v).sum f + ((N v).card : ℤ) * f v
  let imbalance : Fin n → ℤ := fun v =>
    (((N v).filter (fun w => colour w = colour v + 1)).card : ℤ) -
    (((N v).filter (fun w => colour w = colour v + 2)).card : ℤ)
  let energy : ℤ := (Finset.univ : Finset (Fin n)).sum
    (fun v => (op x v) ^ 2 + 3 * (op y v) ^ 2)
  energy = 12 * (Finset.univ : Finset (Fin n)).sum (fun v => (imbalance v) ^ 2) ∧
    ((∀ v, Odd (N v).card) → 12 * (n : ℤ) ≤ energy) := by
  intro n N colour hirr hsym hproper
  let a : Fin n → ℕ := fun v => (N v |>.filter (fun w => colour w = colour v + 1)).card
  let b : Fin n → ℕ := fun v => (N v |>.filter (fun w => colour w = colour v + 2)).card
  let e : Fin n → ℤ := fun v =>
    (2 * (N v).sum (fun w => X (colour w)) + ((N v).card : ℤ) * X (colour v)) ^ 2 +
      3 * (2 * (N v).sum (fun w => Y (colour w)) + ((N v).card : ℤ) * Y (colour v)) ^ 2
  let E : ℤ := (Finset.univ : Finset (Fin n)).sum e
  have hs (v : Fin n) := neighbour_sums (N v) colour (colour v)
    (fun w hw => hproper v w hw)
  have hdegree (v : Fin n) : (N v).card = a v + b v := by
    have hd := (hs v).1
    exact_mod_cast hd
  have hlocal (v : Fin n) : e v = 12 * ((a v : ℤ) - (b v : ℤ)) ^ 2 := by
    dsimp only [e]
    rw [(hs v).2.1, (hs v).2.2, (hs v).1]
    exact coordinate_energy (colour v) (a v) (b v)
  have hE : E = 12 * (Finset.univ : Finset (Fin n)).sum
      (fun v => ((a v : ℤ) - (b v : ℤ)) ^ 2) := by
    dsimp only [E]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => hlocal v)
  change E = 12 * (Finset.univ : Finset (Fin n)).sum
      (fun v => ((a v : ℤ) - (b v : ℤ)) ^ 2) ∧
    ((∀ v, Odd (N v).card) → 12 * (n : ℤ) ≤ E)
  refine ⟨hE, ?_⟩
  intro hodd
  have hv (v : Fin n) : (1 : ℤ) ≤ ((a v : ℤ) - (b v : ℤ)) ^ 2 := by
    apply odd_diff_square_ge_one
    rw [← hdegree v]
    exact hodd v
  have hsum : (n : ℤ) ≤ (Finset.univ : Finset (Fin n)).sum
      (fun v => ((a v : ℤ) - (b v : ℤ)) ^ 2) := by
    calc
      (n : ℤ) = (Finset.univ : Finset (Fin n)).sum (fun _ => (1 : ℤ)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => hv v)
  rw [hE]
  nlinarith
