import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1547

abbrev W := Finset (Fin 3)

def w0 : W := ∅
def w1 : W := {0}
def w2 : W := {1}
def w3 : W := {0, 1}
def w4 : W := {2}
def w5 : W := {0, 2}
def w6 : W := {1, 2}
def w7 : W := {0, 1, 2}

lemma W_cases (A : W) :
    A = w0 ∨ A = w1 ∨ A = w2 ∨ A = w3 ∨ A = w4 ∨ A = w5 ∨ A = w6 ∨ A = w7 := by
  by_cases h0 : (0 : Fin 3) ∈ A <;>
  by_cases h1 : (1 : Fin 3) ∈ A <;>
  by_cases h2 : (2 : Fin 3) ∈ A
  · right; right; right; right; right; right; right
    ext x; fin_cases x <;> simp [w7, h0, h1, h2]
  · right; right; right; left
    ext x; fin_cases x <;> simp [w3, h0, h1, h2]
  · right; right; right; right; right; left
    ext x; fin_cases x <;> simp [w5, h0, h1, h2]
  · right; left
    ext x; fin_cases x <;> simp [w1, h0, h1, h2]
  · right; right; right; right; right; right; left
    ext x; fin_cases x <;> simp [w6, h0, h1, h2]
  · right; right; left
    ext x; fin_cases x <;> simp [w2, h0, h1, h2]
  · right; right; right; right; left
    ext x; fin_cases x <;> simp [w4, h0, h1, h2]
  · left
    ext x; fin_cases x <;> simp [w0, h0, h1, h2]

lemma univ_W : (Finset.univ : Finset W) = {w0, w1, w2, w3, w4, w5, w6, w7} := by
  ext A
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact W_cases A

lemma filter0_W : (Finset.univ.filter (fun A : W => (0 : Fin 3) ∉ A)) = {w0, w2, w4, w6} := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma filter1_W : (Finset.univ.filter (fun A : W => (1 : Fin 3) ∉ A)) = {w0, w1, w4, w5} := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma filter2_W : (Finset.univ.filter (fun A : W => (2 : Fin 3) ∉ A)) = {w0, w1, w2, w3} := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma sum_W (f : W → Nat) :
    ∑ A : W, f A = f w0 + f w1 + f w2 + f w3 + f w4 + f w5 + f w6 + f w7 := by
  rw [univ_W]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

def myFlips (u : W → Fin 5) (j : Fin 3) : Nat :=
  ∑ A ∈ (Finset.univ.filter (fun A : W => j ∉ A)),
    min (u A).val (u (insert j A)).val

lemma myFlips_0 (u : W → Fin 5) :
    myFlips u 0 =
      min (u w0).val (u w1).val + min (u w2).val (u w3).val +
      min (u w4).val (u w5).val + min (u w6).val (u w7).val := by
  unfold myFlips
  rw [filter0_W, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : insert (0 : Fin 3) w0 = w1 := by decide
  have h2 : insert (0 : Fin 3) w2 = w3 := by decide
  have h4 : insert (0 : Fin 3) w4 = w5 := by decide
  have h6 : insert (0 : Fin 3) w6 = w7 := by decide
  rw [h0, h2, h4, h6]
  omega

lemma myFlips_1 (u : W → Fin 5) :
    myFlips u 1 =
      min (u w0).val (u w2).val + min (u w1).val (u w3).val +
      min (u w4).val (u w6).val + min (u w5).val (u w7).val := by
  unfold myFlips
  rw [filter1_W, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : insert (1 : Fin 3) w0 = w2 := by decide
  have h1 : insert (1 : Fin 3) w1 = w3 := by decide
  have h4 : insert (1 : Fin 3) w4 = w6 := by decide
  have h5 : insert (1 : Fin 3) w5 = w7 := by decide
  rw [h0, h1, h4, h5]
  omega

lemma myFlips_2 (u : W → Fin 5) :
    myFlips u 2 =
      min (u w0).val (u w4).val + min (u w1).val (u w5).val +
      min (u w2).val (u w6).val + min (u w3).val (u w7).val := by
  unfold myFlips
  rw [filter2_W, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : insert (2 : Fin 3) w0 = w4 := by decide
  have h1 : insert (2 : Fin 3) w1 = w5 := by decide
  have h2 : insert (2 : Fin 3) w2 = w6 := by decide
  have h3 : insert (2 : Fin 3) w3 = w7 := by decide
  rw [h0, h1, h2, h3]
  omega

def isValid (u : W → Fin 5) : Prop := (∑ A : W, (u A).val) = 4

def isHit (u : W → Fin 5) : Prop :=
  isValid u ∧ myFlips u 0 = 1 ∧ myFlips u 1 = 1 ∧ myFlips u 2 = 1

def isSquare (u : W → Fin 5) : Prop :=
  isValid u ∧ myFlips u 0 = 0 ∧ myFlips u 1 = 2 ∧ myFlips u 2 = 2

lemma four_min_le_two (a0 b0 a1 b1 a2 b2 a3 b3 : Nat)
    (hs : a0 + b0 + a1 + b1 + a2 + b2 + a3 + b3 = 4) :
    min a0 b0 + min a1 b1 + min a2 b2 + min a3 b3 ≤ 2 := by
  have l0 := Nat.min_le_left a0 b0; have r0 := Nat.min_le_right a0 b0
  have l1 := Nat.min_le_left a1 b1; have r1 := Nat.min_le_right a1 b1
  have l2 := Nat.min_le_left a2 b2; have r2 := Nat.min_le_right a2 b2
  have l3 := Nat.min_le_left a3 b3; have r3 := Nat.min_le_right a3 b3
  generalize min a0 b0 = m0 at l0 r0 ⊢
  generalize min a1 b1 = m1 at l1 r1 ⊢
  generalize min a2 b2 = m2 at l2 r2 ⊢
  generalize min a3 b3 = m3 at l3 r3 ⊢
  omega

lemma four_min_eq_two (a0 b0 a1 b1 a2 b2 a3 b3 : Nat)
    (hs : a0 + b0 + a1 + b1 + a2 + b2 + a3 + b3 = 4)
    (hm : min a0 b0 + min a1 b1 + min a2 b2 + min a3 b3 = 2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have l0 := Nat.min_le_left a0 b0; have r0 := Nat.min_le_right a0 b0
  have l1 := Nat.min_le_left a1 b1; have r1 := Nat.min_le_right a1 b1
  have l2 := Nat.min_le_left a2 b2; have r2 := Nat.min_le_right a2 b2
  have l3 := Nat.min_le_left a3 b3; have r3 := Nat.min_le_right a3 b3
  generalize min a0 b0 = m0 at hm l0 r0
  generalize min a1 b1 = m1 at hm l1 r1
  generalize min a2 b2 = m2 at hm l2 r2
  generalize min a3 b3 = m3 at hm l3 r3
  omega

lemma myFlips_le_two (u : W → Fin 5) (hu : isValid u) (j : Fin 3) :
    myFlips u j ≤ 2 := by
  unfold isValid at hu
  rw [sum_W] at hu
  fin_cases j
  · change myFlips u 0 ≤ 2
    rw [myFlips_0]
    exact four_min_le_two _ _ _ _ _ _ _ _ (by omega)
  · change myFlips u 1 ≤ 2
    rw [myFlips_1]
    exact four_min_le_two _ _ _ _ _ _ _ _ (by omega)
  · change myFlips u 2 ≤ 2
    rw [myFlips_2]
    exact four_min_le_two _ _ _ _ _ _ _ _ (by omega)

def sq0 : W → Fin 5 := fun A => if (0 : Fin 3) ∈ A then 0 else 1
def sq1 : W → Fin 5 := fun A => if (0 : Fin 3) ∈ A then 1 else 0

lemma sq0_isSquare : isSquare sq0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isValid; rw [sum_W]; decide
  · rw [myFlips_0]; decide
  · rw [myFlips_1]; decide
  · rw [myFlips_2]; decide

lemma sq1_isSquare : isSquare sq1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isValid; rw [sum_W]; decide
  · rw [myFlips_0]; decide
  · rw [myFlips_1]; decide
  · rw [myFlips_2]; decide

lemma sq0_ne_sq1 : sq0 ≠ sq1 := by
  intro h
  have h0 := congrArg (fun f => (f w0).val) h
  revert h0; decide

lemma sat1_imp_square (u : W → Fin 5) (hu : isValid u)
    (hf1 : myFlips u 1 = 2) (hf2 : 1 ≤ myFlips u 2) :
    isSquare u ∧ (u = sq0 ∨ u = sq1) := by
  have hs := hu
  unfold isValid at hs
  rw [sum_W] at hs
  have heq1 : (u w0).val = (u w2).val ∧ (u w1).val = (u w3).val ∧
      (u w4).val = (u w6).val ∧ (u w5).val = (u w7).val :=
    four_min_eq_two _ _ _ _ _ _ _ _ (by omega) (by rw [← myFlips_1]; exact hf1)
  rcases heq1 with ⟨h02, h13, h46, h57⟩
  have h2_le := myFlips_le_two u hu 2
  have h2_even : myFlips u 2 = 2 * (min (u w2).val (u w6).val + min (u w3).val (u w7).val) := by
    rw [myFlips_2, h02, h13, h46, h57]
    generalize min (u w2).val (u w6).val = p
    generalize min (u w3).val (u w7).val = q
    omega
  have h2_eq : myFlips u 2 = 2 := by omega
  have heq2 : (u w0).val = (u w4).val ∧ (u w1).val = (u w5).val ∧
      (u w2).val = (u w6).val ∧ (u w3).val = (u w7).val :=
    four_min_eq_two _ _ _ _ _ _ _ _ (by omega) (by rw [← myFlips_2]; exact h2_eq)
  rcases heq2 with ⟨_, _, h26, h37⟩
  have h67 : ((u w6).val = 1 ∧ (u w7).val = 0) ∨ ((u w6).val = 0 ∧ (u w7).val = 1) := by
    omega
  have h0_eq : myFlips u 0 = 0 := by
    rw [myFlips_0, h02, h13, h46, h57, h26, h37]
    rcases h67 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> simp [h6, h7]
  refine ⟨⟨hu, h0_eq, hf1, h2_eq⟩, ?_⟩
  rcases h67 with ⟨h6, h7⟩ | ⟨h6, h7⟩
  · left
    funext A
    apply Fin.ext
    rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : (sq0 w0).val = 1 := by decide
      omega
    · have : (sq0 w1).val = 0 := by decide
      omega
    · have : (sq0 w2).val = 1 := by decide
      omega
    · have : (sq0 w3).val = 0 := by decide
      omega
    · have : (sq0 w4).val = 1 := by decide
      omega
    · have : (sq0 w5).val = 0 := by decide
      omega
    · have : (sq0 w6).val = 1 := by decide
      omega
    · have : (sq0 w7).val = 0 := by decide
      omega
  · right
    funext A
    apply Fin.ext
    rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : (sq1 w0).val = 0 := by decide
      omega
    · have : (sq1 w1).val = 1 := by decide
      omega
    · have : (sq1 w2).val = 0 := by decide
      omega
    · have : (sq1 w3).val = 1 := by decide
      omega
    · have : (sq1 w4).val = 0 := by decide
      omega
    · have : (sq1 w5).val = 1 := by decide
      omega
    · have : (sq1 w6).val = 0 := by decide
      omega
    · have : (sq1 w7).val = 1 := by decide
      omega

lemma sat2_imp_square (u : W → Fin 5) (hu : isValid u)
    (hf1 : 1 ≤ myFlips u 1) (hf2 : myFlips u 2 = 2) :
    isSquare u := by
  have hs := hu
  unfold isValid at hs
  rw [sum_W] at hs
  have heq2 : (u w0).val = (u w4).val ∧ (u w1).val = (u w5).val ∧
      (u w2).val = (u w6).val ∧ (u w3).val = (u w7).val :=
    four_min_eq_two _ _ _ _ _ _ _ _ (by omega) (by rw [← myFlips_2]; exact hf2)
  rcases heq2 with ⟨h04, h15, h26, h37⟩
  have h1_le := myFlips_le_two u hu 1
  have h1_even : myFlips u 1 = 2 * (min (u w4).val (u w6).val + min (u w5).val (u w7).val) := by
    rw [myFlips_1, h04, h15, h26, h37]
    generalize min (u w4).val (u w6).val = p
    generalize min (u w5).val (u w7).val = q
    omega
  have h1_eq : myFlips u 1 = 2 := by omega
  exact (sat1_imp_square u hu h1_eq (by omega)).1

lemma flips0_le_one_of_pos12 (u : W → Fin 5) (hu : isValid u)
    (hf1 : 1 ≤ myFlips u 1) (hf2 : 1 ≤ myFlips u 2) :
    myFlips u 0 ≤ 1 := by
  have hle0 := myFlips_le_two u hu 0
  by_contra hgt
  have hf0 : myFlips u 0 = 2 := by omega
  have hs := hu
  unfold isValid at hs
  rw [sum_W] at hs
  have heq0 : (u w0).val = (u w1).val ∧ (u w2).val = (u w3).val ∧
      (u w4).val = (u w5).val ∧ (u w6).val = (u w7).val :=
    four_min_eq_two _ _ _ _ _ _ _ _ (by omega) (by rw [← myFlips_0]; exact hf0)
  rcases heq0 with ⟨h01, h23, h45, h67⟩
  have h1_le := myFlips_le_two u hu 1
  have h1_even : myFlips u 1 = 2 * (min (u w1).val (u w3).val + min (u w5).val (u w7).val) := by
    rw [myFlips_1, h01, h23, h45, h67]
    generalize min (u w1).val (u w3).val = p
    generalize min (u w5).val (u w7).val = q
    omega
  have h1_eq : myFlips u 1 = 2 := by omega
  have hsq := (sat1_imp_square u hu h1_eq hf2).1
  have := hsq.2.1
  omega

lemma hit_of_pos12_flips0_eq_one (u : W → Fin 5) (hu : isValid u)
    (hf1 : 1 ≤ myFlips u 1) (hf2 : 1 ≤ myFlips u 2) (hf0 : myFlips u 0 = 1) :
    isHit u := by
  have hle1 := myFlips_le_two u hu 1
  have hle2 := myFlips_le_two u hu 2
  have hne1 : myFlips u 1 ≠ 2 := by
    intro h
    have hsq := (sat1_imp_square u hu h hf2).1
    have := hsq.2.1
    omega
  have hne2 : myFlips u 2 ≠ 2 := by
    intro h
    have hsq := sat2_imp_square u hu hf1 h
    have := hsq.2.1
    omega
  exact ⟨hu, hf0, by omega, by omega⟩

open Classical in
noncomputable def squareSet : Finset (W → Fin 5) :=
  Finset.univ.filter (fun u => isSquare u)

lemma squareSet_eq : squareSet = {sq0, sq1} := by
  ext u
  simp only [squareSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    have hf2 := hu.2.2.2
    exact (sat1_imp_square u hu.1 hu.2.2.1 (by omega)).2
  · rintro (rfl | rfl)
    · exact sq0_isSquare
    · exact sq1_isSquare

lemma squareSet_card : squareSet.card = 2 := by
  rw [squareSet_eq, Finset.card_pair sq0_ne_sq1]

lemma zero_triple_of_sum_le_one {x y z t : Nat} (h : x + y + z + t ≤ 1) :
    (y = 0 ∧ z = 0 ∧ t = 0) ∨ (x = 0 ∧ z = 0 ∧ t = 0) ∨
    (x = 0 ∧ y = 0 ∧ t = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 0) := by
  omega

lemma zero_triple_of_ge_two (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (hs : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 = 4)
    (hnot : ¬ (a0 ≤ 1 ∧ a1 ≤ 1 ∧ a2 ≤ 1 ∧ a3 ≤ 1 ∧ a4 ≤ 1 ∧ a5 ≤ 1 ∧ a6 ≤ 1 ∧ a7 ≤ 1)) :
    (a3 = 0 ∧ a5 = 0 ∧ a6 = 0) ∨ (a0 = 0 ∧ a5 = 0 ∧ a6 = 0) ∨
    (a0 = 0 ∧ a3 = 0 ∧ a6 = 0) ∨ (a0 = 0 ∧ a3 = 0 ∧ a5 = 0) ∨
    (a2 = 0 ∧ a4 = 0 ∧ a7 = 0) ∨ (a1 = 0 ∧ a4 = 0 ∧ a7 = 0) ∨
    (a1 = 0 ∧ a2 = 0 ∧ a7 = 0) ∨ (a1 = 0 ∧ a2 = 0 ∧ a4 = 0) := by
  have hge : 2 ≤ a0 ∨ 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 ∨ 2 ≤ a6 ∨ 2 ≤ a7 := by omega
  rcases hge with h | h | h | h | h | h | h | h
  · by_cases hz : a3 + a5 + a6 = 0
    · left; omega
    · right; right; right; right; exact zero_triple_of_sum_le_one (by omega)
  · by_cases hz : a2 + a4 + a7 = 0
    · right; right; right; right; left; omega
    · rcases zero_triple_of_sum_le_one (x := a0) (y := a3) (z := a5) (t := a6) (by omega) with
        h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · by_cases hz : a1 + a4 + a7 = 0
    · right; right; right; right; right; left; omega
    · rcases zero_triple_of_sum_le_one (x := a0) (y := a3) (z := a5) (t := a6) (by omega) with
        h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · by_cases hz : a0 + a5 + a6 = 0
    · right; left; omega
    · right; right; right; right; exact zero_triple_of_sum_le_one (by omega)
  · by_cases hz : a1 + a2 + a7 = 0
    · right; right; right; right; right; right; left; omega
    · rcases zero_triple_of_sum_le_one (x := a0) (y := a3) (z := a5) (t := a6) (by omega) with
        h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · by_cases hz : a0 + a3 + a6 = 0
    · right; right; left; omega
    · right; right; right; right; exact zero_triple_of_sum_le_one (by omega)
  · by_cases hz : a0 + a3 + a5 = 0
    · right; right; right; left; omega
    · right; right; right; right; exact zero_triple_of_sum_le_one (by omega)
  · by_cases hz : a1 + a2 + a4 = 0
    · right; right; right; right; right; right; right; omega
    · rcases zero_triple_of_sum_le_one (x := a0) (y := a3) (z := a5) (t := a6) (by omega) with
        h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

lemma star_le_one {c x y z : Nat} (h1 : min c x = 1) (h2 : min c y = 1) (h3 : min c z = 1)
    (hs : c + x + y + z ≤ 4) : c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  have hc : 1 ≤ c := h1 ▸ Nat.min_le_left c x
  have hx : 1 ≤ x := h1 ▸ Nat.min_le_right c x
  have hy : 1 ≤ y := h2 ▸ Nat.min_le_right c y
  have hz : 1 ≤ z := h3 ▸ Nat.min_le_right c z
  omega

lemma hit_vals_le_one (u : W → Fin 5) (hu : isHit u) :
    ∀ A : W, (u A).val ≤ 1 := by
  rcases hu with ⟨hs, hf0, hf1, hf2⟩
  unfold isValid at hs
  rw [sum_W] at hs
  rw [myFlips_0] at hf0
  rw [myFlips_1] at hf1
  rw [myFlips_2] at hf2
  set a0 := (u w0).val
  set a1 := (u w1).val
  set a2 := (u w2).val
  set a3 := (u w3).val
  set a4 := (u w4).val
  set a5 := (u w5).val
  set a6 := (u w6).val
  set a7 := (u w7).val
  have hall : a0 ≤ 1 ∧ a1 ≤ 1 ∧ a2 ≤ 1 ∧ a3 ≤ 1 ∧ a4 ≤ 1 ∧ a5 ≤ 1 ∧ a6 ≤ 1 ∧ a7 ≤ 1 := by
    by_contra hnot
    have htrip := zero_triple_of_ge_two a0 a1 a2 a3 a4 a5 a6 a7 hs hnot
    rcases htrip with
      ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ |
      ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero] at hs hf0 hf1 hf2
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a2 a3] at hf0; rw [Nat.min_comm a1 a3] at hf1
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a4 a5] at hf0; rw [Nat.min_comm a1 a5] at hf2
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a4 a6] at hf1; rw [Nat.min_comm a2 a6] at hf2
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a0 a1] at hf0
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a0 a2] at hf1
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a0 a4] at hf2
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
    · simp only [z1, z2, z3, Nat.min_zero, Nat.zero_min, Nat.add_zero, Nat.zero_add] at hs hf0 hf1 hf2
      rw [Nat.min_comm a6 a7] at hf0; rw [Nat.min_comm a5 a7] at hf1; rw [Nat.min_comm a3 a7] at hf2
      have := star_le_one hf0 hf1 hf2 (by omega)
      omega
  intro A
  rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def bit (m k : Nat) : Nat := (m / 2 ^ k) % 2

def cubeIdx (A : W) : Nat :=
  (if (0 : Fin 3) ∈ A then 1 else 0) +
  (if (1 : Fin 3) ∈ A then 2 else 0) +
  (if (2 : Fin 3) ∈ A then 4 else 0)

def ofMask (m : Nat) (A : W) : Fin 5 :=
  ⟨bit m (cubeIdx A), by unfold bit; omega⟩

lemma ofMask_val (m : Nat) (A : W) : (ofMask m A).val = bit m (cubeIdx A) := rfl

def maskOf (u : W → Fin 5) : Nat :=
  (u w0).val + 2 * (u w1).val + 4 * (u w2).val + 8 * (u w3).val +
  16 * (u w4).val + 32 * (u w5).val + 64 * (u w6).val + 128 * (u w7).val

lemma maskOf_ofMask (m : Nat) (hm : m < 256) : maskOf (ofMask m) = m := by
  unfold maskOf
  simp only [ofMask_val, bit]
  have h0 : cubeIdx w0 = 0 := by decide
  have h1 : cubeIdx w1 = 1 := by decide
  have h2 : cubeIdx w2 = 2 := by decide
  have h3 : cubeIdx w3 = 3 := by decide
  have h4 : cubeIdx w4 = 4 := by decide
  have h5 : cubeIdx w5 = 5 := by decide
  have h6 : cubeIdx w6 = 6 := by decide
  have h7 : cubeIdx w7 = 7 := by decide
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  omega

lemma ofMask_maskOf (u : W → Fin 5) (hu : ∀ A, (u A).val ≤ 1) :
    ofMask (maskOf u) = u := by
  have h0 := hu w0; have h1 := hu w1; have h2 := hu w2; have h3 := hu w3
  have h4 := hu w4; have h5 := hu w5; have h6 := hu w6; have h7 := hu w7
  funext A
  apply Fin.ext
  rw [ofMask_val]
  unfold maskOf bit
  rcases W_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : cubeIdx w0 = 0 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w1 = 1 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w2 = 2 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w3 = 3 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w4 = 4 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w5 = 5 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w6 = 6 := by decide
    rw [hc]; omega
  · have hc : cubeIdx w7 = 7 := by decide
    rw [hc]; omega

def isHitMask (m : Nat) : Bool :=
  let a0 := m % 2
  let a1 := (m / 2) % 2
  let a2 := (m / 4) % 2
  let a3 := (m / 8) % 2
  let a4 := (m / 16) % 2
  let a5 := (m / 32) % 2
  let a6 := (m / 64) % 2
  let a7 := (m / 128) % 2
  (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 == 4) &&
  (min a0 a1 + min a2 a3 + min a4 a5 + min a6 a7 == 1) &&
  (min a0 a2 + min a1 a3 + min a4 a6 + min a5 a7 == 1) &&
  (min a0 a4 + min a1 a5 + min a2 a6 + min a3 a7 == 1)

lemma isHit_ofMask_iff (m : Nat) : isHit (ofMask m) ↔ isHitMask m = true := by
  have h0 : cubeIdx w0 = 0 := by decide
  have h1 : cubeIdx w1 = 1 := by decide
  have h2 : cubeIdx w2 = 2 := by decide
  have h3 : cubeIdx w3 = 3 := by decide
  have h4 : cubeIdx w4 = 4 := by decide
  have h5 : cubeIdx w5 = 5 := by decide
  have h6 : cubeIdx w6 = 6 := by decide
  have h7 : cubeIdx w7 = 7 := by decide
  unfold isHit isValid isHitMask
  rw [sum_W, myFlips_0, myFlips_1, myFlips_2]
  simp only [ofMask_val, bit, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_eq_true, beq_iff_eq]
  norm_num
  tauto

def hitMasks : Finset Nat := (Finset.range 256).filter (fun m => isHitMask m = true)

lemma hitMasks_card : hitMasks.card = 32 := by
  have hlen : ((List.range 256).filter isHitMask).length = 32 := by decide
  have hset : hitMasks = ((List.range 256).filter isHitMask).toFinset := by
    ext m
    simp [hitMasks, List.mem_toFinset, List.mem_range]
  rw [hset, List.toFinset_card_of_nodup (List.nodup_range.filter _), hlen]

open Classical in
noncomputable def hitSet : Finset (W → Fin 5) :=
  Finset.univ.filter (fun u => isHit u)

lemma hitSet_eq_image : hitSet = hitMasks.image ofMask := by
  ext u
  simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, hitMasks, Finset.mem_range]
  constructor
  · intro hu
    have hle := hit_vals_le_one u hu
    refine ⟨maskOf u, ⟨?_, ?_⟩, ofMask_maskOf u hle⟩
    · have h0 := hle w0; have h1 := hle w1; have h2 := hle w2; have h3 := hle w3
      have h4 := hle w4; have h5 := hle w5; have h6 := hle w6; have h7 := hle w7
      unfold maskOf; omega
    · rw [← isHit_ofMask_iff, ofMask_maskOf u hle]
      exact hu
  · rintro ⟨m, ⟨_, hm⟩, rfl⟩
    exact (isHit_ofMask_iff m).2 hm

lemma hitSet_card : hitSet.card = 32 := by
  rw [hitSet_eq_image, Finset.card_image_of_injOn]
  · exact hitMasks_card
  · intro m1 hm1 m2 hm2 heq
    simp only [hitMasks, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
    have h1 := maskOf_ofMask m1 hm1.1
    have h2 := maskOf_ofMask m2 hm2.1
    rw [← h1, ← h2, heq]

lemma eq_of_le_of_sum_eq {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Nat)
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  have hrest : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s.erase x, g y :=
    Finset.sum_le_sum (fun y hy => hle y (Finset.mem_of_mem_erase hy))
  have hf := Finset.add_sum_erase s f hx
  have hg := Finset.add_sum_erase s g hx
  have hfx := hle x hx
  omega

def isBank {n k : Nat} (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat) (w : Fin n → Bool → W → Fin 5) : Prop :=
  (∀ i b, isValid (w i b)) ∧
  (∀ i, 3 ≤ myFlips (w i false) 1 + myFlips (w i true) 1) ∧
  (∀ i, 3 ≤ myFlips (w i false) 2 + myFlips (w (σ.symm i) true) 2) ∧
  (∀ j, quota j ≤ ∑ i : Fin n, ∑ b : Bool,
    if label i b = j then myFlips (w i b) 0 else 0)

def isChoice {n k : Nat} (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat) (p : Fin n → Bool) : Prop :=
  (∀ i, p (σ i) = p i) ∧
  ∀ j, (Finset.univ.filter (fun i : Fin n => label i (p i) = j)).card = quota j

def isFiber {n : Nat} (p : Fin n → Bool) (w : Fin n → Bool → W → Fin 5) : Prop :=
  ∀ i : Fin n, isHit (w i (p i)) ∧ isSquare (w i (!p i))

lemma fiber_choice_unique {n : Nat} {p1 p2 : Fin n → Bool} {w : Fin n → Bool → W → Fin 5}
    (h1 : isFiber p1 w) (h2 : isFiber p2 w) : p1 = p2 := by
  funext i
  have ha := (h1 i).1.2.1
  have hb := (h1 i).2.2.1
  have hc := (h2 i).1.2.1
  cases hp1 : p1 i <;> cases hp2 : p2 i <;> simp_all

lemma bank_of_choice_fiber {n k : Nat} (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat) {p : Fin n → Bool} {w : Fin n → Bool → W → Fin 5}
    (hp : isChoice σ label quota p) (hw : isFiber p w) :
    isBank σ label quota w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i b
    have hhi := (hw i).1.1
    have hsq := (hw i).2.1
    cases hb : b <;> cases hpi : p i <;> simp_all
  · intro i
    have hhi := (hw i).1.2.2.1
    have hsq := (hw i).2.2.2.1
    cases hpi : p i <;> simp_all
  · intro i
    have hsig : p i = p (σ.symm i) := by
      have h := hp.1 (σ.symm i)
      simpa using h
    have hhi1 := (hw i).1.2.2.2
    have hsq1 := (hw i).2.2.2.2
    have hhi2 := (hw (σ.symm i)).1.2.2.2
    have hsq2 := (hw (σ.symm i)).2.2.2.2
    cases hpi : p (σ.symm i)
    · rw [hsig, hpi] at hhi1 hsq1; rw [hpi] at hhi2 hsq2; simp at hsq1 hsq2; omega
    · rw [hsig, hpi] at hhi1 hsq1; rw [hpi] at hhi2 hsq2; simp at hsq1 hsq2; omega
  · intro j
    have hq := hp.2 j
    have hsum : (∑ i : Fin n, ∑ b : Bool, if label i b = j then myFlips (w i b) 0 else 0) =
        (Finset.univ.filter (fun i : Fin n => label i (p i) = j)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hhi := (hw i).1.2.1
      have hsq := (hw i).2.2.1
      rw [Fintype.sum_bool]
      cases hpi : p i <;> simp_all
    rw [hsum, hq]

lemma exists_choice_fiber_of_bank {n k : Nat} (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat) (hquota : (∑ j, quota j) = n) {w : Fin n → Bool → W → Fin 5}
    (hw : isBank σ label quota w) :
    ∃ p, isChoice σ label quota p ∧ isFiber p w := by
  rcases hw with ⟨hval, hf1_sum, hf2_sum, hq⟩
  have hpos1 : ∀ i b, 1 ≤ myFlips (w i b) 1 := by
    intro i b
    have h1 := hf1_sum i
    have hl0 := myFlips_le_two (w i false) (hval i false) 1
    have hl1 := myFlips_le_two (w i true) (hval i true) 1
    cases b <;> omega
  have hpos2 : ∀ i b, 1 ≤ myFlips (w i b) 2 := by
    intro i b
    cases b
    · have h2 := hf2_sum i
      have hl1 := myFlips_le_two (w (σ.symm i) true) (hval (σ.symm i) true) 2
      omega
    · have h2 := hf2_sum (σ i)
      rw [Equiv.symm_apply_apply] at h2
      have hl0 := myFlips_le_two (w (σ i) false) (hval (σ i) false) 2
      omega
  have hf0_le1 : ∀ i b, myFlips (w i b) 0 ≤ 1 := fun i b =>
    flips0_le_one_of_pos12 (w i b) (hval i b) (hpos1 i b) (hpos2 i b)
  have hf0_pair_le : ∀ i, myFlips (w i false) 0 + myFlips (w i true) 0 ≤ 1 := by
    intro i
    have h1 := hf1_sum i
    have hl0 := myFlips_le_two (w i false) (hval i false) 1
    have hl1 := myFlips_le_two (w i true) (hval i true) 1
    have h0f := hf0_le1 i false
    have h0t := hf0_le1 i true
    have hsat : myFlips (w i false) 1 = 2 ∨ myFlips (w i true) 1 = 2 := by omega
    rcases hsat with hs | hs
    · have hsq := (sat1_imp_square (w i false) (hval i false) hs (hpos2 i false)).1
      have := hsq.2.1; omega
    · have hsq := (sat1_imp_square (w i true) (hval i true) hs (hpos2 i true)).1
      have := hsq.2.1; omega
  have hswap :
      (∑ j : Fin k, ∑ i : Fin n, ∑ b : Bool, if label i b = j then myFlips (w i b) 0 else 0) =
      ∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ b : Bool,
        (∑ j : Fin k, if label i b = j then myFlips (w i b) 0 else 0) = myFlips (w i b) 0 := by
      intro b; simp
    simp only [hinner, Fintype.sum_bool]
    omega
  have hsum_ge : n ≤ ∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0) := by
    calc n = ∑ j : Fin k, quota j := hquota.symm
      _ ≤ ∑ j : Fin k, ∑ i : Fin n, ∑ b : Bool, if label i b = j then myFlips (w i b) 0 else 0 :=
          Finset.sum_le_sum (fun j _ => hq j)
      _ = ∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0) := hswap
  have hsum_le : (∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0)) ≤ n := by
    calc (∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0))
        ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ => hf0_pair_le i)
      _ = n := by simp
  have hsum_eq : (∑ i : Fin n, (myFlips (w i false) 0 + myFlips (w i true) 0)) = ∑ _ : Fin n, 1 := by
    simp; omega
  have hf0_pair_eq : ∀ i, myFlips (w i false) 0 + myFlips (w i true) 0 = 1 := fun i =>
    eq_of_le_of_sum_eq Finset.univ
      (fun i => myFlips (w i false) 0 + myFlips (w i true) 0) (fun _ => 1)
      (fun i _ => hf0_pair_le i) hsum_eq i (Finset.mem_univ i)
  have hq_eq : ∀ j, quota j = ∑ i : Fin n, ∑ b : Bool,
      if label i b = j then myFlips (w i b) 0 else 0 := fun j =>
    eq_of_le_of_sum_eq Finset.univ quota
      (fun j => ∑ i : Fin n, ∑ b : Bool, if label i b = j then myFlips (w i b) 0 else 0)
      (fun j _ => hq j) (by rw [hquota, hswap]; omega) j (Finset.mem_univ j)
  let p : Fin n → Bool := fun i => decide (myFlips (w i true) 0 = 1)
  have hfib : isFiber p w := by
    intro i
    have hpeq := hf0_pair_eq i
    have h0f := hf0_le1 i false
    have h0t := hf0_le1 i true
    have h1s := hf1_sum i
    have h1l0 := myFlips_le_two (w i false) (hval i false) 1
    have h1l1 := myFlips_le_two (w i true) (hval i true) 1
    by_cases ht : myFlips (w i true) 0 = 1
    · have hp : p i = true := by simp [p, ht]
      have hhit : isHit (w i true) :=
        hit_of_pos12_flips0_eq_one (w i true) (hval i true) (hpos1 i true) (hpos2 i true) ht
      have hsq : isSquare (w i false) :=
        (sat1_imp_square (w i false) (hval i false) (by have := hhit.2.2.1; omega) (hpos2 i false)).1
      simpa [hp] using And.intro hhit hsq
    · have hp : p i = false := by simp [p, ht]
      have hf : myFlips (w i false) 0 = 1 := by omega
      have hhit : isHit (w i false) :=
        hit_of_pos12_flips0_eq_one (w i false) (hval i false) (hpos1 i false) (hpos2 i false) hf
      have hsq : isSquare (w i true) :=
        (sat1_imp_square (w i true) (hval i true) (by have := hhit.2.2.1; omega) (hpos2 i true)).1
      simpa [hp] using And.intro hhit hsq
  have hp_mono : ∀ i, (if p i then (1 : Nat) else 0) ≤ (if p (σ i) then 1 else 0) := by
    intro i
    cases hpi : p i
    · simp
    · cases hpsi : p (σ i)
      · exfalso
        have h2 := hf2_sum (σ i)
        rw [Equiv.symm_apply_apply] at h2
        have ha := (hfib (σ i)).1.2.2.2
        have hb := (hfib i).1.2.2.2
        rw [hpsi] at ha
        rw [hpi] at hb
        omega
      · simp
  have hp_sum_eq :
      (∑ i : Fin n, if p i then (1 : Nat) else 0) =
      (∑ i : Fin n, if p (σ i) then (1 : Nat) else 0) :=
    (Fintype.sum_equiv σ
      (fun i => if p (σ i) then (1 : Nat) else 0)
      (fun i => if p i then (1 : Nat) else 0)
      (fun _ => rfl)).symm
  have hp_inv : ∀ i, p (σ i) = p i := by
    intro i
    have heq := eq_of_le_of_sum_eq Finset.univ
      (fun i => if p i then (1 : Nat) else 0)
      (fun i => if p (σ i) then (1 : Nat) else 0)
      (fun x _ => hp_mono x) hp_sum_eq i (Finset.mem_univ i)
    cases h1 : p i <;> cases h2 : p (σ i) <;> simp_all
  have hp_quota : ∀ j, (Finset.univ.filter (fun i : Fin n => label i (p i) = j)).card = quota j := by
    intro j
    rw [hq_eq j, Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hhi := (hfib i).1.2.1
    have hsq := (hfib i).2.2.1
    rw [Fintype.sum_bool]
    cases hpi : p i <;> simp_all
  exact ⟨p, ⟨hp_inv, hp_quota⟩, hfib⟩

open Classical in
lemma main_card (n k : Nat) (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat) (hquota : (∑ j, quota j) = n) :
    (Finset.univ.filter (fun w : Fin n → Bool → W → Fin 5 => isBank σ label quota w)).card =
    64 ^ n * (Finset.univ.filter (fun p : Fin n → Bool => isChoice σ label quota p)).card := by
  let choices := Finset.univ.filter (fun p : Fin n → Bool => isChoice σ label quota p)
  let banks := Finset.univ.filter (fun w : Fin n → Bool → W → Fin 5 => isBank σ label quota w)
  let T : Finset (Fin n → (W → Fin 5) × (W → Fin 5)) :=
    Fintype.piFinset (fun _ : Fin n => hitSet ×ˢ squareSet)
  have hTcard : T.card = 64 ^ n := by
    dsimp [T]
    rw [Fintype.card_piFinset]
    simp only [Finset.card_product, hitSet_card, squareSet_card, Finset.prod_const, Finset.card_fin]
  have hbij : (choices ×ˢ T).card = banks.card := by
    refine Finset.card_bij
      (fun x _ => fun i b => if b = x.1 i then (x.2 i).1 else (x.2 i).2) ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨p, f⟩
      simp only [Finset.mem_product, choices, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, hitSet, squareSet] at hx
      simp only [banks, Finset.mem_filter, Finset.mem_univ, true_and]
      refine bank_of_choice_fiber σ label quota hx.1 (fun i => ?_)
      have hfi := hx.2 i
      have hne : (!p i) ≠ p i := by cases p i <;> decide
      simp [hne, hfi]
    · intro x1 hx1 x2 hx2 heq
      rcases x1 with ⟨p1, f1⟩
      rcases x2 with ⟨p2, f2⟩
      simp only [Finset.mem_product, choices, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, hitSet, squareSet] at hx1 hx2
      have hfib1 : isFiber p1 (fun i b => if b = p1 i then (f1 i).1 else (f1 i).2) := by
        intro i
        have hne : (!p1 i) ≠ p1 i := by cases p1 i <;> decide
        simp [hne, hx1.2 i]
      have hfib2 : isFiber p2 (fun i b => if b = p1 i then (f1 i).1 else (f1 i).2) := by
        rw [heq]
        intro i
        have hne : (!p2 i) ≠ p2 i := by cases p2 i <;> decide
        simp [hne, hx2.2 i]
      have hp : p1 = p2 := fiber_choice_unique hfib1 hfib2
      subst hp
      refine Prod.ext rfl ?_
      funext i
      apply Prod.ext
      · have h := congrFun (congrFun heq i) (p1 i)
        simpa using h
      · have h := congrFun (congrFun heq i) (!p1 i)
        have hne : (!p1 i) ≠ p1 i := by cases p1 i <;> decide
        simpa [hne] using h
    · intro w hw
      simp only [banks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases exists_choice_fiber_of_bank σ label quota hquota hw with ⟨p, hp, hfib⟩
      refine ⟨(p, fun i => (w i (p i), w i (!p i))), ?_, ?_⟩
      · simp only [Finset.mem_product, choices, T, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset, hitSet, squareSet]
        exact ⟨hp, fun i => hfib i⟩
      · funext i b
        cases hb : b <;> cases hpi : p i <;> simp [hpi]
  rw [← hbij, Finset.card_product, hTcard, Nat.mul_comm]

end PEqualNP.Outside.L_lib_1547

theorem PEqualNP.Outside.L_lib_1547 :
    ∀ (n k : Nat) (σ : Equiv.Perm (Fin n)) (label : Fin n → Bool → Fin k)
    (quota : Fin k → Nat), (∑ j, quota j) = n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin 3)
  let Bank := Fin n → Bool → W → Fin 5
  let flips := fun (u : W → Fin 5) (j : Fin 3) =>
    ∑ A ∈ (Finset.univ.filter (fun A : W => j ∉ A)),
      min (u A).val (u (insert j A)).val
  let banks := Finset.univ.filter (fun w : Bank =>
    (∀ i b, (∑ A, (w i b A).val) = 4) ∧
    (∀ i, 3 ≤ flips (w i false) 1 + flips (w i true) 1) ∧
    (∀ i, 3 ≤ flips (w i false) 2 + flips (w (σ.symm i) true) 2) ∧
    ∀ j, quota j ≤ ∑ i : Fin n, ∑ b : Bool,
      if label i b = j then flips (w i b) 0 else 0)
  let choices := Finset.univ.filter (fun p : Fin n → Bool =>
    (∀ i, p (σ i) = p i) ∧
    ∀ j, (Finset.univ.filter (fun i : Fin n => label i (p i) = j)).card = quota j)
  banks.card = 64^n * choices.card := by
  intro n k σ label quota hquota
  dsimp only
  refine Eq.trans ?_ (Eq.trans (PEqualNP.Outside.L_lib_1547.main_card n k σ label quota hquota) ?_)
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold PEqualNP.Outside.L_lib_1547.isBank PEqualNP.Outside.L_lib_1547.isValid
    unfold PEqualNP.Outside.L_lib_1547.myFlips
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
    · refine forall_congr' (fun i => Iff.of_eq (congrArg (3 ≤ ·) (congrArg₂ (· + ·) ?_ ?_)))
      · exact Finset.sum_congr (by ext A; simp only [Finset.mem_filter])
          (fun A _ => congrArg (min _) (congrArg Fin.val (congrArg (w i false) (by ext x; simp only [Finset.mem_insert]))))
      · exact Finset.sum_congr (by ext A; simp only [Finset.mem_filter])
          (fun A _ => congrArg (min _) (congrArg Fin.val (congrArg (w i true) (by ext x; simp only [Finset.mem_insert]))))
    · refine forall_congr' (fun i => Iff.of_eq (congrArg (3 ≤ ·) (congrArg₂ (· + ·) ?_ ?_)))
      · exact Finset.sum_congr (by ext A; simp only [Finset.mem_filter])
          (fun A _ => congrArg (min _) (congrArg Fin.val (congrArg (w i false) (by ext x; simp only [Finset.mem_insert]))))
      · exact Finset.sum_congr (by ext A; simp only [Finset.mem_filter])
          (fun A _ => congrArg (min _) (congrArg Fin.val (congrArg (w (σ.symm i) true) (by ext x; simp only [Finset.mem_insert]))))
    · refine forall_congr' (fun j => Iff.of_eq (congrArg (quota j ≤ ·) ?_))
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => ?_))
      split_ifs
      · exact Finset.sum_congr (by ext A; simp only [Finset.mem_filter])
          (fun A _ => congrArg (min _) (congrArg Fin.val (congrArg (w i b) (by ext x; simp only [Finset.mem_insert]))))
      · rfl
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold PEqualNP.Outside.L_lib_1547.isChoice
    refine and_congr Iff.rfl (forall_congr' (fun j => Iff.of_eq (congrArg (· = quota j) (congrArg Finset.card ?_))))
    ext i; simp only [Finset.mem_filter]
