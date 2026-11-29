import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1876_aux

def consecSum (g : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => g a b + consecSum g (b :: rest)

lemma pairwise_lt_of_le_nodup : ∀ {L : List Nat},
    L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: rest, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

lemma list_head_eq_min {L : List Nat} (hPW : L.Pairwise (· < ·)) (hL : L ≠ [])
    {m : Nat} (hm : m ∈ L) (hle : ∀ x ∈ L, m ≤ x) : L.head hL = m := by
  cases L with
  | nil => contradiction
  | cons a rest =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp hm with rfl | hmr
    · rfl
    · have h1 := (List.pairwise_cons.mp hPW).1 m hmr
      have h2 := hle a (by simp)
      omega

lemma list_getLast_eq_max : ∀ {L : List Nat} (_ : L.Pairwise (· < ·)) (hL : L ≠ [])
    {M : Nat} (_ : M ∈ L) (_ : ∀ x ∈ L, x ≤ M), L.getLast hL = M
  | [], _, hL, _, _, _ => absurd rfl hL
  | [a], _, _, _, hM, _ => by
    simp only [List.mem_singleton] at hM
    simp [hM]
  | a :: b :: rest, hPW, _, M, hM, hle => by
    have hcons := List.pairwise_cons.mp hPW
    have hM' : M ∈ b :: rest := by
      rcases List.mem_cons.mp hM with rfl | hmr
      · have h1 := hcons.1 b (by simp)
        have h2 := hle b (by simp)
        omega
      · exact hmr
    rw [List.getLast_cons (List.cons_ne_nil b rest)]
    exact list_getLast_eq_max hcons.2 (List.cons_ne_nil b rest) hM'
      (fun x hx => hle x (List.mem_cons_of_mem a hx))

lemma sum_consec_eq (g : Nat → Nat → Nat) :
    ∀ L : List Nat, L.Pairwise (· < ·) →
      (∑ a ∈ L.toFinset, ∑ b ∈ L.toFinset,
        if a < b ∧ (∀ c ∈ L.toFinset, ¬(a < c ∧ c < b)) then g a b else 0) =
      consecSum g L
  | [], _ => by simp [consecSum]
  | [a], _ => by
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
      consecSum]
    split_ifs with h
    · exact absurd h.1 (Nat.lt_irrefl a)
    · rfl
  | a :: b :: rest, hPW => by
    have hPW1 := List.pairwise_cons.mp hPW
    have hPW2 := List.pairwise_cons.mp hPW1.2
    have ha_lt_b : a < b := hPW1.1 b (by simp)
    have ha_not_mem : a ∉ (b :: rest).toFinset := by
      intro hmem
      have hlt := hPW1.1 a (List.mem_toFinset.mp hmem)
      omega
    have htoF : (a :: b :: rest).toFinset = insert a (b :: rest).toFinset :=
      List.toFinset_cons
    rw [htoF, Finset.sum_insert ha_not_mem]
    have hfirst :
        (∑ y ∈ insert a (b :: rest).toFinset,
          if a < y ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(a < c ∧ c < y)) then g a y else 0) =
        g a b := by
      rw [Finset.sum_eq_single b]
      · have hcond : a < b ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(a < c ∧ c < b)) := by
          refine ⟨ha_lt_b, fun c hc hlt => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · omega
          · rcases List.mem_cons.mp (List.mem_toFinset.mp hc') with rfl | hcr
            · omega
            · have := hPW2.1 c hcr
              omega
        exact ite_eq_left_iff.mpr (fun h => absurd hcond h)
      · intro y hy hne
        have hfalse : ¬(a < y ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(a < c ∧ c < y))) := by
          rintro ⟨hay, hall⟩
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · omega
          · rcases List.mem_cons.mp (List.mem_toFinset.mp hy') with rfl | hyr
            · exact hne rfl
            · have hby : b < y := hPW2.1 y hyr
              have hb_mem : b ∈ insert a (b :: rest).toFinset :=
                Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp))
              exact hall b hb_mem ⟨ha_lt_b, hby⟩
        exact ite_eq_right_iff.mpr (fun h => absurd h hfalse)
      · intro hb_not
        exfalso
        exact hb_not (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp)))
    have hrest :
        (∑ x ∈ (b :: rest).toFinset, ∑ y ∈ insert a (b :: rest).toFinset,
          if x < y ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(x < c ∧ c < y)) then g x y else 0) =
        ∑ x ∈ (b :: rest).toFinset, ∑ y ∈ (b :: rest).toFinset,
          if x < y ∧ (∀ c ∈ (b :: rest).toFinset, ¬(x < c ∧ c < y)) then g x y else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have ha_lt_x : a < x := hPW1.1 x (List.mem_toFinset.mp hx)
      rw [Finset.sum_insert ha_not_mem]
      have hzero :
          (if x < a ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(x < c ∧ c < a)) then g x a else 0) = 0 := by
        split_ifs with h
        · omega
        · rfl
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff :
          (x < y ∧ (∀ c ∈ insert a (b :: rest).toFinset, ¬(x < c ∧ c < y))) ↔
          (x < y ∧ (∀ c ∈ (b :: rest).toFinset, ¬(x < c ∧ c < y))) := by
        constructor
        · rintro ⟨hxy, hall⟩
          exact ⟨hxy, fun c hc => hall c (Finset.mem_insert_of_mem hc)⟩
        · rintro ⟨hxy, hall⟩
          refine ⟨hxy, fun c hc hlt => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · omega
          · exact hall c hc' hlt
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    rw [hfirst, hrest, sum_consec_eq g (b :: rest) hPW1.2]
    rfl

def gamma (h n x : Nat) : Nat × Nat :=
  if x ≤ h then (h - x, 0)
  else if x ≤ h + n then (0, x - h)
  else (x - (h + n), n)

def gammaV (h n x : Nat) (hx : x ≤ n + 2 * h) : Fin (h + 1) × Fin (n + 1) :=
  (⟨(gamma h n x).1, by unfold gamma; split_ifs <;> omega⟩,
   ⟨(gamma h n x).2, by unfold gamma; split_ifs <;> omega⟩)

lemma gammaV_zero (h n : Nat) :
    gammaV h n 0 (by omega) = (Fin.last h, 0) := by
  ext <;> simp [gammaV, gamma, Fin.last]

lemma gammaV_end (h n : Nat) (hh : 0 < h) :
    gammaV h n (n + 2 * h) (by omega) = (Fin.last h, Fin.last n) := by
  ext <;> simp only [gammaV, gamma, Fin.last] <;> split_ifs <;> omega

lemma gammaV_top (h n : Nat) (j : Fin (n + 1)) :
    gammaV h n (h + j.val) (by omega) = (0, j) := by
  ext <;> simp only [gammaV, gamma, Fin.val_zero] <;> split_ifs <;> omega

def gridAdj {h n : Nat} (a b : Fin (h + 1) × Fin (n + 1)) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

lemma gridAdj_gammaV (h n x : Nat) (hx : x < n + 2 * h) :
    gridAdj (gammaV h n x (by omega)) (gammaV h n (x + 1) (by omega)) := by
  unfold gridAdj gammaV gamma
  by_cases h1 : x < h
  · right
    refine ⟨?_, ?_⟩
    · ext; dsimp only; split_ifs <;> omega
    · right; dsimp only; split_ifs <;> omega
  · by_cases h2 : x < h + n
    · left
      refine ⟨?_, ?_⟩
      · ext; dsimp only; split_ifs <;> omega
      · left; dsimp only; split_ifs <;> omega
    · right
      refine ⟨?_, ?_⟩
      · ext; dsimp only; split_ifs <;> omega
      · left; dsimp only; split_ifs <;> omega

def mdist (a b : Nat × Nat) : Int :=
  |(a.1 : Int) - (b.1 : Int)| + |(a.2 : Int) - (b.2 : Int)|

lemma mdist_self (a : Nat × Nat) : mdist a a = 0 := by
  simp [mdist]

lemma mdist_symm (a b : Nat × Nat) : mdist a b = mdist b a := by
  simp only [mdist, abs_sub_comm]

lemma mdist_triangle (a b c : Nat × Nat) : mdist a c ≤ mdist a b + mdist b c := by
  unfold mdist
  have h1 := abs_sub_le (a.1 : Int) (b.1 : Int) (c.1 : Int)
  have h2 := abs_sub_le (a.2 : Int) (b.2 : Int) (c.2 : Int)
  omega

lemma mdist_adj {h n : Nat} {a b : Fin (h + 1) × Fin (n + 1)} (hab : gridAdj a b) :
    mdist (a.1.val, a.2.val) (b.1.val, b.2.val) = 1 := by
  unfold mdist
  rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, sub_self, abs_zero, zero_add]
    have : (a.2.val : Int) - (b.2.val : Int) = -1 := by omega
    rw [this]; norm_num
  · rw [h1, sub_self, abs_zero, zero_add]
    have : (a.2.val : Int) - (b.2.val : Int) = 1 := by omega
    rw [this]; norm_num
  · rw [h1, sub_self, abs_zero, add_zero]
    have : (a.1.val : Int) - (b.1.val : Int) = -1 := by omega
    rw [this]; norm_num
  · rw [h1, sub_self, abs_zero, add_zero]
    have : (a.1.val : Int) - (b.1.val : Int) = 1 := by omega
    rw [this]; norm_num

lemma gamma_parity (h n x : Nat) :
    (((gamma h n x).1 : Int) + ((gamma h n x).2 : Int) - ((h : Int) + (x : Int))) % 2 = 0 := by
  unfold gamma
  split_ifs <;> omega

lemma mdist_gamma_zero_top (h n x : Nat) (hx1 : h ≤ x) (hx2 : x ≤ h + n) :
    mdist (gamma h n 0) (gamma h n x) = (x : Int) := by
  unfold mdist gamma
  split_ifs <;>
  · rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; omega

lemma mdist_gamma_top_top (h n x₁ x₂ : Nat) (h1 : h ≤ x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ h + n) :
    mdist (gamma h n x₁) (gamma h n x₂) = (x₂ : Int) - (x₁ : Int) := by
  unfold mdist gamma
  split_ifs <;>
  · rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; omega

lemma mdist_gamma_top_end (h n x : Nat) (hh : 0 < h) (hx1 : h ≤ x) (hx2 : x ≤ h + n) :
    mdist (gamma h n x) (gamma h n (n + 2 * h)) = (n + 2 * h : Int) - (x : Int) := by
  unfold mdist gamma
  split_ifs <;>
  · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega

lemma mdist_gamma_zero_end (h n : Nat) (hh : 0 < h) :
    mdist (gamma h n 0) (gamma h n (n + 2 * h)) = (n : Int) := by
  unfold mdist gamma
  split_ifs <;>
  · rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; omega

def step3 (c₁ c₂ : Fin 3) : Int :=
  if (c₂.val + 3 - c₁.val) % 3 = 1 then 1 else -1

lemma step3_pm1 (c₁ c₂ : Fin 3) : step3 c₁ c₂ = 1 ∨ step3 c₁ c₂ = -1 := by
  unfold step3; split_ifs <;> simp

lemma step3_symm (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) : step3 c₂ c₁ = -step3 c₁ c₂ := by
  revert hne c₁ c₂
  decide

lemma step3_mod3 (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) :
    ((c₁.val : Int) + step3 c₁ c₂ - (c₂.val : Int)) % 3 = 0 := by
  revert hne c₁ c₂
  decide

lemma step3_square (c₁ c₂ c₃ c₄ : Fin 3)
    (h12 : c₁ ≠ c₂) (h23 : c₂ ≠ c₃) (h14 : c₁ ≠ c₄) (h43 : c₄ ≠ c₃) :
    step3 c₁ c₂ + step3 c₂ c₃ = step3 c₁ c₄ + step3 c₄ c₃ := by
  revert h12 h23 h14 h43 c₁ c₂ c₃ c₄
  decide

def liftRow {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3) (i : Fin (h + 1)) :
    (j : Nat) → j ≤ n → Int
  | 0, _ => 0
  | j + 1, hj =>
      liftRow f i j (by omega) + step3 (f (i, ⟨j, by omega⟩)) (f (i, ⟨j + 1, by omega⟩))

def liftCol {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3) :
    (i : Nat) → i ≤ h → Int
  | 0, _ => (f (0, 0)).val
  | i + 1, hi =>
      liftCol f i (by omega) + step3 (f (⟨i, by omega⟩, 0)) (f (⟨i + 1, by omega⟩, 0))

def liftH {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (v : Fin (h + 1) × Fin (n + 1)) : Int :=
  liftCol f v.1.val (Nat.le_of_lt_succ v.1.isLt) +
  liftRow f v.1 v.2.val (Nat.le_of_lt_succ v.2.isLt)

lemma liftH_step_right {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (i : Fin (h + 1)) (j : Nat) (hj : j + 1 ≤ n) :
    liftH f (i, ⟨j + 1, by omega⟩) - liftH f (i, ⟨j, by omega⟩) =
    step3 (f (i, ⟨j, by omega⟩)) (f (i, ⟨j + 1, by omega⟩)) := by
  simp only [liftH, liftRow]
  ring

lemma liftH_step_down {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (hf : ∀ a b, gridAdj a b → f a ≠ f b)
    (i : Nat) (hi : i + 1 ≤ h) :
    ∀ (j : Nat) (hj : j ≤ n),
      liftH f (⟨i + 1, by omega⟩, ⟨j, by omega⟩) - liftH f (⟨i, by omega⟩, ⟨j, by omega⟩) =
      step3 (f (⟨i, by omega⟩, ⟨j, by omega⟩)) (f (⟨i + 1, by omega⟩, ⟨j, by omega⟩))
  | 0, _ => by
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp only [liftH, liftCol, liftRow, add_zero, h0]
    ring
  | j + 1, hj => by
    have ih := liftH_step_down f hf i hi j (by omega)
    have hr1 := liftH_step_right f ⟨i, by omega⟩ j hj
    have hr2 := liftH_step_right f ⟨i + 1, by omega⟩ j hj
    have h12 : f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i, by omega⟩, ⟨j + 1, by omega⟩) :=
      hf _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have h23 : f (⟨i, by omega⟩, ⟨j + 1, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩) :=
      hf _ _ (Or.inr ⟨rfl, Or.inl rfl⟩)
    have h14 : f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j, by omega⟩) :=
      hf _ _ (Or.inr ⟨rfl, Or.inl rfl⟩)
    have h43 : f (⟨i + 1, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩) :=
      hf _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hsq := step3_square _ _ _ _ h12 h23 h14 h43
    linarith

lemma liftH_adj_step {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (hf : ∀ a b, gridAdj a b → f a ≠ f b)
    {a b : Fin (h + 1) × Fin (n + 1)} (hab : gridAdj a b) :
    liftH f b - liftH f a = step3 (f a) (f b) := by
  rcases a with ⟨ai, aj⟩
  rcases b with ⟨bi, bj⟩
  rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · dsimp only at h1 h2; subst h1
    have hbj : bj = ⟨aj.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [hbj]
    exact liftH_step_right f ai aj.val (by omega)
  · dsimp only at h1 h2; subst h1
    have haj : aj = ⟨bj.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [haj]
    have hst := liftH_step_right f ai bj.val (by omega)
    have hne : f (ai, ⟨bj.val, by omega⟩) ≠ f (ai, ⟨bj.val + 1, by omega⟩) :=
      hf _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hsym := step3_symm _ _ hne
    linarith
  · dsimp only at h1 h2; subst h1
    have hbi : bi = ⟨ai.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [hbi]
    exact liftH_step_down f hf ai.val (by omega) aj.val (by omega)
  · dsimp only at h1 h2; subst h1
    have hai : ai = ⟨bi.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [hai]
    have hst := liftH_step_down f hf bi.val (by omega) aj.val (by omega)
    have hne : f (⟨bi.val, by omega⟩, aj) ≠ f (⟨bi.val + 1, by omega⟩, aj) :=
      hf _ _ (Or.inr ⟨rfl, Or.inl rfl⟩)
    have hsym := step3_symm _ _ hne
    linarith

lemma liftCol_mod3 {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (hf : ∀ a b, gridAdj a b → f a ≠ f b) :
    ∀ (i : Nat) (hi : i ≤ h),
      (liftCol f i hi - ((f (⟨i, by omega⟩, 0)).val : Int)) % 3 = 0
  | 0, _ => by
    have h0 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) = 0 := rfl
    simp [liftCol, h0]
  | i + 1, hi => by
    have ih := liftCol_mod3 f hf i (by omega)
    have hne : f (⟨i, by omega⟩, 0) ≠ f (⟨i + 1, by omega⟩, 0) :=
      hf _ _ (Or.inr ⟨rfl, Or.inl rfl⟩)
    have hst := step3_mod3 _ _ hne
    simp only [liftCol]
    omega

lemma liftH_mod3 {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (hf : ∀ a b, gridAdj a b → f a ≠ f b) (i : Fin (h + 1)) :
    ∀ (j : Nat) (hj : j ≤ n),
      (liftH f (i, ⟨j, by omega⟩) - ((f (i, ⟨j, by omega⟩)).val : Int)) % 3 = 0
  | 0, _ => by
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp only [liftH, liftRow, add_zero, h0]
    exact liftCol_mod3 f hf i.val (Nat.le_of_lt_succ i.isLt)
  | j + 1, hj => by
    have ih := liftH_mod3 f hf i j (by omega)
    have hr := liftH_step_right f i j hj
    have hne : f (i, ⟨j, by omega⟩) ≠ f (i, ⟨j + 1, by omega⟩) :=
      hf _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hst := step3_mod3 _ _ hne
    omega

lemma liftRow_abs_le {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3) (i : Fin (h + 1)) :
    ∀ (j : Nat) (hj : j ≤ n), |liftRow f i j hj| ≤ (j : Int)
  | 0, _ => by simp [liftRow]
  | j + 1, hj => by
    have ih := liftRow_abs_le f i j (by omega)
    have hpm := step3_pm1 (f (i, ⟨j, by omega⟩)) (f (i, ⟨j + 1, by omega⟩))
    simp only [liftRow]
    rcases hpm with h1 | h1 <;> rw [h1] <;>
    · rw [abs_le] at ih ⊢; omega

lemma liftH_bottom_bound {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3) :
    |liftH f (Fin.last h, Fin.last n) - liftH f (Fin.last h, 0)| ≤ (n : Int) := by
  have h1 : liftH f (Fin.last h, Fin.last n) - liftH f (Fin.last h, 0) =
      liftRow f (Fin.last h) n (le_refl n) := by
    simp [liftH, liftRow, Fin.last]
  rw [h1]
  exact liftRow_abs_le f (Fin.last h) n (le_refl n)

lemma liftH_walk_step {h n : Nat} (f : Fin (h + 1) × Fin (n + 1) → Fin 3)
    (hf : ∀ a b, gridAdj a b → f a ≠ f b) (a : Nat) :
    ∀ (k : Nat) (hk : a + k ≤ n + 2 * h),
      |liftH f (gammaV h n (a + k) hk) - liftH f (gammaV h n a (by omega))| ≤ (k : Int) ∧
      ((liftH f (gammaV h n (a + k) hk) - liftH f (gammaV h n a (by omega))) - (k : Int)) % 2 = 0
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := liftH_walk_step f hf a k (by omega)
    have hadj := gridAdj_gammaV h n (a + k) (by omega)
    have hstep := liftH_adj_step f hf hadj
    have hpm := step3_pm1 (f (gammaV h n (a + k) (by omega))) (f (gammaV h n (a + k + 1) (by omega)))
    have hgv : gammaV h n (a + (k + 1)) hk = gammaV h n (a + k + 1) (by omega) := by
      congr 1
    rw [hgv]
    have hdiff : liftH f (gammaV h n (a + k + 1) (by omega)) - liftH f (gammaV h n a (by omega)) =
        (liftH f (gammaV h n (a + k) (by omega)) - liftH f (gammaV h n a (by omega))) +
        (liftH f (gammaV h n (a + k + 1) (by omega)) - liftH f (gammaV h n (a + k) (by omega))) := by ring
    rw [hdiff, hstep]
    rcases hpm with h1 | h1 <;> rw [h1]
    · constructor
      · rw [abs_le] at ih ⊢; omega
      · omega
    · constructor
      · rw [abs_le] at ih ⊢; omega
      · omega

lemma extract_gap_t (H : Nat → Int) (a b : Nat) (hab : a < b)
    (habs : |H b - H a| ≤ (b : Int) - (a : Int))
    (hpar : ((H b - H a) - ((b : Int) - (a : Int))) % 2 = 0)
    (ha3 : (H a - (a : Int)) % 3 = 0)
    (hb3 : (H b - (b : Int)) % 3 = 0) :
    ∃ s : Nat, s ≤ (b - a) / 3 ∧ H b - H a = ((b : Int) - (a : Int)) - 6 * (s : Int) := by
  have habs' := abs_le.mp habs
  refine ⟨(((b : Int) - (a : Int)) - (H b - H a)).toNat / 6, ?_, ?_⟩ <;> omega

lemma extract_list_t (H : Nat → Int) (M : Nat)
    (hwalk : ∀ a b, a ≤ b → b ≤ M →
      |H b - H a| ≤ (b : Int) - (a : Int) ∧ ((H b - H a) - ((b : Int) - (a : Int))) % 2 = 0) :
    ∀ (L : List Nat) (hL : L ≠ []), L.Pairwise (· < ·) →
      (∀ x ∈ L, x ≤ M ∧ (H x - (x : Int)) % 3 = 0) →
      ∃ t : Nat, t ≤ consecSum (fun x y => (y - x) / 3) L ∧
        H (L.getLast hL) - H (L.head hL) = ((L.getLast hL : Int) - (L.head hL : Int)) - 6 * (t : Int)
  | [], hL, _, _ => absurd rfl hL
  | [a], _, _, _ => ⟨0, by simp [consecSum]⟩
  | a :: b :: rest, _, hPW, hmem => by
    have hPW1 := List.pairwise_cons.mp hPW
    have ha_lt_b : a < b := hPW1.1 b (by simp)
    have ha_info := hmem a (by simp)
    have hb_info := hmem b (by simp)
    have hw := hwalk a b (le_of_lt ha_lt_b) hb_info.1
    obtain ⟨s, hs_le, hs_eq⟩ := extract_gap_t H a b ha_lt_b hw.1 hw.2 ha_info.2 hb_info.2
    obtain ⟨t', ht'_le, ht'_eq⟩ := extract_list_t H M hwalk (b :: rest) (List.cons_ne_nil b rest)
      hPW1.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))
    refine ⟨s + t', ?_, ?_⟩
    · simp only [consecSum]; omega
    · simp only [List.getLast_cons (List.cons_ne_nil b rest), List.head_cons] at ht'_eq ⊢
      push_cast
      linarith

def assign : List Nat → Int → Nat → List (Nat × Int)
  | [], _, _ => []
  | [a], y0, _ => [(a, y0)]
  | a :: b :: rest, y0, t =>
      let s := min t ((b - a) / 3)
      (a, y0) :: assign (b :: rest) (y0 + ((b : Int) - (a : Int)) - 6 * (s : Int)) (t - s)

lemma assign_ne_nil : ∀ {L : List Nat} (y0 : Int) (t : Nat), L ≠ [] → assign L y0 t ≠ []
  | [], _, _, hL => absurd rfl hL
  | [_], _, _, _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _, _, _ => List.cons_ne_nil _ _

lemma assign_head_mem : ∀ (a : Nat) (rest : List Nat) (y0 : Int) (t : Nat),
    (a, y0) ∈ assign (a :: rest) y0 t
  | _, [], _, _ => by simp [assign]
  | _, _ :: _, _, _ => by simp [assign]

lemma assign_map_fst : ∀ (L : List Nat) (y0 : Int) (t : Nat),
    (assign L y0 t).map Prod.fst = L
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, y0, t => by
    simp only [assign, List.map_cons]
    congr 1
    exact assign_map_fst (b :: rest) _ _

lemma assign_mod6 : ∀ (L : List Nat) (hL : L ≠ []) (y0 : Int) (t : Nat),
    ∀ p ∈ assign L y0 t, (p.2 - y0 - ((p.1 : Int) - (L.head hL : Int))) % 6 = 0
  | [], hL, _, _, _, _ => absurd rfl hL
  | [a], _, y0, _, p, hp => by
    simp only [assign, List.mem_singleton] at hp
    subst hp
    simp
  | a :: b :: rest, _, y0, t, p, hp => by
    simp only [assign, List.mem_cons] at hp
    rcases hp with rfl | hpr
    · simp
    · set s : Nat := min t ((b - a) / 3)
      have ih := assign_mod6 (b :: rest) (List.cons_ne_nil b rest)
        (y0 + ((b : Int) - (a : Int)) - 6 * (s : Int)) (t - s) p hpr
      simp only [List.head_cons] at ih ⊢
      omega

lemma assign_last : ∀ (L : List Nat) (hL : L ≠ []) (y0 : Int) (t : Nat),
    t ≤ consecSum (fun x y => (y - x) / 3) L →
    (assign L y0 t).getLast (assign_ne_nil y0 t hL) =
    (L.getLast hL, y0 + ((L.getLast hL : Int) - (L.head hL : Int)) - 6 * (t : Int))
  | [], hL, _, _, _ => absurd rfl hL
  | [a], _, y0, t, ht => by
    simp only [consecSum] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [assign]
  | a :: b :: rest, _, y0, t, ht => by
    simp only [consecSum] at ht
    set s := min t ((b - a) / 3)
    have hs_le_t : s ≤ t := Nat.min_le_left _ _
    have ht' : t - s ≤ consecSum (fun x y => (y - x) / 3) (b :: rest) := by omega
    have ih := assign_last (b :: rest) (List.cons_ne_nil b rest)
      (y0 + ((b : Int) - (a : Int)) - 6 * (s : Int)) (t - s) ht'
    simp only [assign, List.getLast_cons (assign_ne_nil _ _ (List.cons_ne_nil b rest)),
      List.getLast_cons (List.cons_ne_nil b rest), List.head_cons] at ih ⊢
    rw [ih]
    ext
    · rfl
    · omega

lemma assign_lip : ∀ (L : List Nat) (y0 : Int) (t : Nat), L.Pairwise (· < ·) →
    ∀ p₁ ∈ assign L y0 t, ∀ p₂ ∈ assign L y0 t,
      p₁.1 ≤ p₂.1 → |p₂.2 - p₁.2| ≤ (p₂.1 : Int) - (p₁.1 : Int)
  | [], _, _, _, _, hp₁, _, _, _ => by simp [assign] at hp₁
  | [a], y0, _, _, p₁, hp₁, p₂, hp₂, _ => by
    simp only [assign, List.mem_singleton] at hp₁ hp₂
    subst hp₁; subst hp₂; simp
  | a :: b :: rest, y0, t, hPW, p₁, hp₁, p₂, hp₂, hle => by
    have hPW1 := List.pairwise_cons.mp hPW
    have ha_lt_b : a < b := hPW1.1 b (by simp)
    set s := min t ((b - a) / 3)
    set y1 := y0 + ((b : Int) - (a : Int)) - 6 * (s : Int)
    have hs_cap : s ≤ (b - a) / 3 := Nat.min_le_right _ _
    have hstep : |y1 - y0| ≤ (b : Int) - (a : Int) := by
      rw [abs_le]; omega
    simp only [assign, List.mem_cons] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁' <;> rcases hp₂ with rfl | hp₂'
    · simp
    · have hb_mem : (b, y1) ∈ assign (b :: rest) y1 (t - s) := assign_head_mem b rest y1 (t - s)
      have hp₂_in : p₂.1 ∈ b :: rest := by
        rw [← assign_map_fst (b :: rest) y1 (t - s)]
        exact List.mem_map.mpr ⟨p₂, hp₂', rfl⟩
      have hb_le_p₂ : b ≤ p₂.1 := by
        rcases List.mem_cons.mp hp₂_in with heq | hmr
        · exact le_of_eq heq.symm
        · exact le_of_lt ((List.pairwise_cons.mp hPW1.2).1 p₂.1 hmr)
      have ih := assign_lip (b :: rest) y1 (t - s) hPW1.2 (b, y1) hb_mem p₂ hp₂' hb_le_p₂
      have htri := abs_sub_le p₂.2 y1 y0
      dsimp only at ih ⊢
      omega
    · have hp₁_in : p₁.1 ∈ b :: rest := by
        rw [← assign_map_fst (b :: rest) y1 (t - s)]
        exact List.mem_map.mpr ⟨p₁, hp₁', rfl⟩
      have ha_lt_p₁ : a < p₁.1 := hPW1.1 p₁.1 hp₁_in
      dsimp only at hle
      omega
    · exact assign_lip (b :: rest) y1 (t - s) hPW1.2 p₁ hp₁' p₂ hp₂' hle

lemma nodup_fst_unique : ∀ {pts : List (Nat × Int)}, (pts.map Prod.fst).Nodup →
    ∀ {x : Nat} {y₁ y₂ : Int}, (x, y₁) ∈ pts → (x, y₂) ∈ pts → y₁ = y₂
  | [], _, _, _, _, h1, _ => by simp at h1
  | (a, b) :: rest, hnd, x, y₁, y₂, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1' <;> rcases h2 with ⟨hxa, hy⟩ | h2'
    · exact hy.symm
    · exfalso
      exact hnd.1 (List.mem_map.mpr ⟨(x, y₂), h2', rfl⟩)
    · exfalso
      subst hxa
      exact hnd.1 (List.mem_map.mpr ⟨(x, y₁), h1', rfl⟩)
    · exact nodup_fst_unique hnd.2 h1' h2'

def extH (h n : Nat) : List (Nat × Int) → Nat × Nat → Int
  | [], _ => 0
  | [(x, y)], v => y + mdist (gamma h n x) v
  | (x, y) :: r :: rest, v => min (y + mdist (gamma h n x) v) (extH h n (r :: rest) v)

lemma extH_le (h n : Nat) : ∀ (pts : List (Nat × Int)) (v : Nat × Nat),
    ∀ p ∈ pts, extH h n pts v ≤ p.2 + mdist (gamma h n p.1) v
  | [], _, _, hp => by simp at hp
  | [(x, y)], v, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp; simp [extH]
  | (x, y) :: r :: rest, v, p, hp => by
    rw [List.mem_cons] at hp
    simp only [extH]
    rcases hp with rfl | hpr
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (extH_le h n (r :: rest) v p hpr)

lemma extH_exists (h n : Nat) : ∀ (pts : List (Nat × Int)), pts ≠ [] → ∀ (v : Nat × Nat),
    ∃ p ∈ pts, extH h n pts v = p.2 + mdist (gamma h n p.1) v
  | [], hne, _ => absurd rfl hne
  | [(x, y)], _, v => ⟨(x, y), by simp, by simp [extH]⟩
  | (x, y) :: r :: rest, _, v => by
    simp only [extH]
    rcases le_total (y + mdist (gamma h n x) v) (extH h n (r :: rest) v) with hle | hle
    · exact ⟨(x, y), by simp, min_eq_left hle⟩
    · obtain ⟨p, hp, heq⟩ := extH_exists h n (r :: rest) (List.cons_ne_nil r rest) v
      exact ⟨p, List.mem_cons_of_mem _ hp, by rw [min_eq_right hle, heq]⟩

lemma le_extH (h n : Nat) : ∀ (pts : List (Nat × Int)), pts ≠ [] → ∀ (v : Nat × Nat) (M : Int),
    (∀ p ∈ pts, M ≤ p.2 + mdist (gamma h n p.1) v) → M ≤ extH h n pts v
  | [], hne, _, _, _ => absurd rfl hne
  | [(x, y)], _, v, M, hM => hM (x, y) (by simp)
  | (x, y) :: r :: rest, _, v, M, hM => by
    simp only [extH]
    exact le_min (hM (x, y) (by simp))
      (le_extH h n (r :: rest) (List.cons_ne_nil r rest) v M
        (fun p hp => hM p (List.mem_cons_of_mem _ hp)))

lemma extH_lip (h n : Nat) (pts : List (Nat × Int)) (hne : pts ≠ []) (u v : Nat × Nat) :
    |extH h n pts u - extH h n pts v| ≤ mdist u v := by
  have h1 : extH h n pts u ≤ extH h n pts v + mdist u v := by
    obtain ⟨p, hp, heq⟩ := extH_exists h n pts hne v
    rw [heq]
    have hle := extH_le h n pts u p hp
    have htri := mdist_triangle (gamma h n p.1) v u
    rw [mdist_symm v u] at htri
    omega
  have h2 : extH h n pts v ≤ extH h n pts u + mdist u v := by
    obtain ⟨p, hp, heq⟩ := extH_exists h n pts hne u
    rw [heq]
    have hle := extH_le h n pts v p hp
    have htri := mdist_triangle (gamma h n p.1) u v
    omega
  rw [abs_le]
  omega

lemma extH_parity (h n : Nat) (pts : List (Nat × Int)) (hne : pts ≠ [])
    (hpts : ∀ p ∈ pts, (p.2 - (p.1 : Int)) % 2 = 0) (v : Nat × Nat) :
    (extH h n pts v - ((v.1 : Int) + (v.2 : Int) + (h : Int))) % 2 = 0 := by
  obtain ⟨p, hp, heq⟩ := extH_exists h n pts hne v
  rw [heq]
  have hp2 := hpts p hp
  have hgp := gamma_parity h n p.1
  unfold mdist
  have ha1 : (|((gamma h n p.1).1 : Int) - (v.1 : Int)| - (((gamma h n p.1).1 : Int) - (v.1 : Int))) % 2 = 0 := by
    rcases le_total 0 (((gamma h n p.1).1 : Int) - (v.1 : Int)) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_nonpos h0]; omega
  have ha2 : (|((gamma h n p.1).2 : Int) - (v.2 : Int)| - (((gamma h n p.1).2 : Int) - (v.2 : Int))) % 2 = 0 := by
    rcases le_total 0 (((gamma h n p.1).2 : Int) - (v.2 : Int)) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_nonpos h0]; omega
  omega

lemma extH_at_pin (h n : Nat) (pts : List (Nat × Int)) (hne : pts ≠ [])
    (hcompat : ∀ p₁ ∈ pts, ∀ p₂ ∈ pts, |p₂.2 - p₁.2| ≤ mdist (gamma h n p₁.1) (gamma h n p₂.1))
    {x : Nat} {y : Int} (hxy : (x, y) ∈ pts) :
    extH h n pts (gamma h n x) = y := by
  apply le_antisymm
  · have hle := extH_le h n pts (gamma h n x) (x, y) hxy
    rw [mdist_self, add_zero] at hle
    exact hle
  · apply le_extH h n pts hne (gamma h n x) y
    intro p hp
    have hc := abs_le.mp (hcompat p hp (x, y) hxy)
    dsimp only at hc
    omega

lemma fin3_of_int_mod3 (z : Int) (m : Nat) (hmod : (z - (m : Int)) % 3 = 0) :
    (⟨(z % 3).toNat, by omega⟩ : Fin 3) = Fin.ofNat 3 m := by
  apply Fin.ext
  change (z % 3).toNat = m % 3
  omega

theorem main_thm :
    ∀ h n : Nat, 0 < h → 0 < n →
      let I := Fin (h + 1)
      let J := Fin (n + 1)
      let V := I × J
      let P := Sum Bool J
      let adj := fun (a b : V) =>
        (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
        (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))
      let fits := fun (p : P → Bool) =>
        ∃ f : V → Fin 3, (∀ a b, adj a b → f a ≠ f b) ∧
          (p (.inl false) = true → f (Fin.last h, 0) = 0) ∧
          (p (.inl true) = true → f (Fin.last h, Fin.last n) = Fin.ofNat 3 (n + 2 * h)) ∧
          ∀ j : J, p (.inr j) = true → f (0, j) = Fin.ofNat 3 (h + j.val)
      ∀ p : P → Bool,
        let marks := insert 0 (insert (n + 2 * h) ((Finset.univ.filter (fun j : J => p (.inr j) = true)).image (fun j => h + j.val)))
        let capacity := ∑ a ∈ marks, ∑ b ∈ marks,
          if a < b ∧ (∀ c ∈ marks, ¬(a < c ∧ c < b)) then (b - a) / 3 else 0
        fits p ↔ p (.inl false) = false ∨ p (.inl true) = false ∨
          ∃ t : Nat, t ≤ capacity ∧ h ≤ 3 * t ∧ 3 * t ≤ n + h := by
  intro h n hh hn I J V P adj fits p marks capacity
  set L := marks.sort (· ≤ ·)
  have hPW : L.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (marks.pairwise_sort (· ≤ ·)) (marks.sort_nodup (· ≤ ·))
  have htoF : L.toFinset = marks := by
    ext x
    simp [L]
  have hmem_cases : ∀ x ∈ L, x = 0 ∨ x = n + 2 * h ∨ (h ≤ x ∧ x ≤ h + n) := by
    intro x hx
    have hxm : x ∈ marks := (Finset.mem_sort (· ≤ ·)).mp hx
    simp only [marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hxm
    rcases hxm with rfl | rfl | ⟨j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have h0_mem : 0 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [marks])
  have hend_mem : n + 2 * h ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [marks])
  have hcap_eq : capacity = consecSum (fun x y => (y - x) / 3) L := by
    have hs := sum_consec_eq (fun x y => (y - x) / 3) L hPW
    rw [htoF] at hs
    exact hs
  have hL_ne : L ≠ [] := fun hnil => by rw [hnil] at h0_mem; simp at h0_mem
  have hL_head : L.head hL_ne = 0 :=
    list_head_eq_min hPW hL_ne h0_mem (fun x _ => Nat.zero_le x)
  have hL_last : L.getLast hL_ne = n + 2 * h :=
    list_getLast_eq_max hPW hL_ne hend_mem (fun x hx => by
      rcases hmem_cases x hx with rfl | rfl | ⟨_, h2⟩ <;> omega)
  constructor
  · rintro ⟨f, hf_adj, hf_bl, hf_br, hf_top⟩
    cases hbl : p (.inl false)
    · exact Or.inl rfl
    · cases hbr : p (.inl true)
      · exact Or.inr (Or.inl rfl)
      · right; right
        have hf_adj' : ∀ a b, gridAdj a b → f a ≠ f b := hf_adj
        let H : Nat → Int := fun x =>
          if hx : x ≤ n + 2 * h then liftH f (gammaV h n x hx) else 0
        have hwalk : ∀ a b, a ≤ b → b ≤ n + 2 * h →
            |H b - H a| ≤ (b : Int) - (a : Int) ∧
            ((H b - H a) - ((b : Int) - (a : Int))) % 2 = 0 := by
          intro a b hab hb
          have ha : a ≤ n + 2 * h := le_trans hab hb
          simp only [H, ha, hb, ↓reduceDIte]
          have hw := liftH_walk_step f hf_adj' a (b - a) (by omega)
          have hcast : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
          have hgv : gammaV h n (a + (b - a)) (by omega) = gammaV h n b hb := by
            congr 1; omega
          rw [hgv, hcast] at hw
          exact hw
        have hL_mod3 : ∀ x ∈ L, x ≤ n + 2 * h ∧ (H x - (x : Int)) % 3 = 0 := by
          intro x hx
          have hxm : x ∈ marks := (Finset.mem_sort (· ≤ ·)).mp hx
          simp only [marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hxm
          rcases hxm with rfl | rfl | ⟨j, hj, rfl⟩
          · refine ⟨by omega, ?_⟩
            simp only [H, Nat.zero_le, ↓reduceDIte, gammaV_zero]
            have hm := liftH_mod3 f hf_adj' (Fin.last h) 0 (Nat.zero_le n)
            have h0v : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
            rw [h0v, hf_bl hbl] at hm
            simpa using hm
          · refine ⟨le_refl _, ?_⟩
            simp only [H, le_refl, ↓reduceDIte, gammaV_end h n hh]
            have hm := liftH_mod3 f hf_adj' (Fin.last h) n (le_refl n)
            have hnv : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
            rw [hnv, hf_br hbr] at hm
            change (liftH f (Fin.last h, Fin.last n) - (((n + 2 * h) % 3 : Nat) : Int)) % 3 = 0 at hm
            omega
          · refine ⟨by omega, ?_⟩
            have hle_hj : h + j.val ≤ n + 2 * h := by omega
            simp only [H, hle_hj, ↓reduceDIte, gammaV_top h n j]
            have hm := liftH_mod3 f hf_adj' 0 j.val (Nat.le_of_lt_succ j.isLt)
            have hjv : (⟨j.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
            rw [hjv, hf_top j hj] at hm
            change (liftH f (0, j) - (((h + j.val) % 3 : Nat) : Int)) % 3 = 0 at hm
            omega
        obtain ⟨t, ht_le, ht_eq⟩ := extract_list_t H (n + 2 * h) hwalk L hL_ne hPW hL_mod3
        rw [hL_last, hL_head] at ht_eq
        simp only [H, le_refl, Nat.zero_le, ↓reduceDIte,
          gammaV_end h n hh, gammaV_zero, Nat.cast_zero, sub_zero] at ht_eq
        have hbot := abs_le.mp (liftH_bottom_bound f)
        rw [ht_eq] at hbot
        refine ⟨t, hcap_eq ▸ ht_le, by omega, by omega⟩
  · rintro (hbl | hbr | ⟨t, ht_cap, ht_lo, ht_hi⟩)
    · refine ⟨fun v => Fin.ofNat 3 (h + v.1.val + v.2.val), ?_, ?_, ?_, ?_⟩
      · intro a b hab heq
        have hval := congrArg Fin.val heq
        change (h + a.1.val + a.2.val) % 3 = (h + b.1.val + b.2.val) % 3 at hval
        rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        · rw [h1] at hval; omega
      · intro hc; rw [hbl] at hc; cases hc
      · intro _
        apply Fin.ext
        change (h + h + n) % 3 = (n + 2 * h) % 3
        omega
      · intro j _
        apply Fin.ext
        change (h + 0 + j.val) % 3 = (h + j.val) % 3
        omega
    · refine ⟨fun v => Fin.ofNat 3 (h - v.1.val + v.2.val), ?_, ?_, ?_, ?_⟩
      · intro a b hab heq
        have hval := congrArg Fin.val heq
        change (h - a.1.val + a.2.val) % 3 = (h - b.1.val + b.2.val) % 3 at hval
        have ha1 : a.1.val ≤ h := Nat.le_of_lt_succ a.1.isLt
        have hb1 : b.1.val ≤ h := Nat.le_of_lt_succ b.1.isLt
        rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        · rw [h1] at hval; omega
      · intro _
        apply Fin.ext
        change (h - h + 0) % 3 = 0
        omega
      · intro hc; rw [hbr] at hc; cases hc
      · intro j _
        apply Fin.ext
        change (h - 0 + j.val) % 3 = (h + j.val) % 3
        omega
    · have ht_consec : t ≤ consecSum (fun x y => (y - x) / 3) L := hcap_eq ▸ ht_cap
      set pts := assign L 0 t
      have hpts_ne : pts ≠ [] := assign_ne_nil 0 t hL_ne
      have hpts_fst : pts.map Prod.fst = L := assign_map_fst L 0 t
      have hpts_nd : (pts.map Prod.fst).Nodup := hpts_fst ▸ marks.sort_nodup (· ≤ ·)
      have hpts_mod6 : ∀ q ∈ pts, (q.2 - (q.1 : Int)) % 6 = 0 := by
        intro q hq
        have hm := assign_mod6 L hL_ne 0 t q hq
        rw [hL_head] at hm
        omega
      have hpts_mem_L : ∀ q ∈ pts, q.1 ∈ L := by
        intro q hq
        rw [← hpts_fst]
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have h0_pts : (0, (0 : Int)) ∈ pts := by
        cases hL_eq : L with
        | nil => exact absurd hL_eq hL_ne
        | cons a rest =>
          have ha0 : a = 0 := by
            have := hL_head
            simp [hL_eq] at this
            exact this
          subst ha0
          simpa [pts, hL_eq] using assign_head_mem 0 rest 0 t
      have hend_pts : (n + 2 * h, ((n + 2 * h : Nat) : Int) - 6 * (t : Int)) ∈ pts := by
        have hgl := assign_last L hL_ne 0 t ht_consec
        rw [hL_last, hL_head] at hgl
        have hmem := List.getLast_mem hpts_ne
        rw [hgl] at hmem
        simpa using hmem
      have hcompat : ∀ q₁ ∈ pts, ∀ q₂ ∈ pts,
          |q₂.2 - q₁.2| ≤ mdist (gamma h n q₁.1) (gamma h n q₂.1) := by
        have hcompat_le : ∀ q₁ ∈ pts, ∀ q₂ ∈ pts, q₁.1 ≤ q₂.1 →
            |q₂.2 - q₁.2| ≤ mdist (gamma h n q₁.1) (gamma h n q₂.1) := by
          intro q₁ hq₁ q₂ hq₂ hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · have hy : q₁.2 = q₂.2 :=
              nodup_fst_unique hpts_nd (heq ▸ hq₁) hq₂
            rw [heq, hy, sub_self, abs_zero, mdist_self]
          · have hlip := assign_lip L 0 t hPW q₁ hq₁ q₂ hq₂ hle
            rcases hmem_cases q₁.1 (hpts_mem_L q₁ hq₁) with hq1_0 | hq1_e | ⟨hq1_lo, hq1_hi⟩ <;>
            rcases hmem_cases q₂.1 (hpts_mem_L q₂ hq₂) with hq2_0 | hq2_e | ⟨hq2_lo, hq2_hi⟩
            · omega
            · have hy1 : q₁.2 = 0 :=
                nodup_fst_unique hpts_nd (hq1_0 ▸ hq₁) h0_pts
              have hy2 : q₂.2 = ((n + 2 * h : Nat) : Int) - 6 * (t : Int) :=
                nodup_fst_unique hpts_nd (hq2_e ▸ hq₂) hend_pts
              rw [hq1_0, hq2_e, hy1, hy2, mdist_gamma_zero_end h n hh, sub_zero, abs_le]
              omega
            · rw [hq1_0, mdist_gamma_zero_top h n q₂.1 hq2_lo hq2_hi]
              rw [hq1_0] at hlip; simpa using hlip
            · omega
            · omega
            · omega
            · omega
            · rw [hq2_e, mdist_gamma_top_end h n q₁.1 hh hq1_lo hq1_hi]
              rw [hq2_e] at hlip
              have : ((n + 2 * h : Nat) : Int) = (n + 2 * h : Int) := by push_cast; ring
              omega
            · rw [mdist_gamma_top_top h n q₁.1 q₂.1 hq1_lo hle hq2_hi]
              exact hlip
        intro q₁ hq₁ q₂ hq₂
        rcases le_total q₁.1 q₂.1 with hle | hle
        · exact hcompat_le q₁ hq₁ q₂ hq₂ hle
        · rw [abs_sub_comm, mdist_symm]
          exact hcompat_le q₂ hq₂ q₁ hq₁ hle
      let H : V → Int := fun v => extH h n pts (v.1.val, v.2.val)
      let f : V → Fin 3 := fun v => ⟨(H v % 3).toNat, by omega⟩
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro a b hab heq
        have hval := congrArg Fin.val heq
        change (extH h n pts (a.1.val, a.2.val) % 3).toNat =
          (extH h n pts (b.1.val, b.2.val) % 3).toNat at hval
        have hlip := abs_le.mp (extH_lip h n pts hpts_ne (a.1.val, a.2.val) (b.1.val, b.2.val))
        have hdist := mdist_adj hab
        rw [hdist] at hlip
        have hpts_par : ∀ q ∈ pts, (q.2 - (q.1 : Int)) % 2 = 0 := by
          intro q hq
          have h6 := hpts_mod6 q hq
          omega
        have hpa := extH_parity h n pts hpts_ne hpts_par (a.1.val, a.2.val)
        have hpb := extH_parity h n pts hpts_ne hpts_par (b.1.val, b.2.val)
        dsimp only at hpa hpb
        rcases hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · have h1v : a.1.val = b.1.val := congrArg Fin.val h1
          omega
        · have h1v : a.1.val = b.1.val := congrArg Fin.val h1
          omega
        · have h1v : a.2.val = b.2.val := congrArg Fin.val h1
          omega
        · have h1v : a.2.val = b.2.val := congrArg Fin.val h1
          omega
      · intro _
        have hH0 : H (Fin.last h, 0) = 0 := by
          have hg0 : ((Fin.last h : I).val, (0 : J).val) = gamma h n 0 := by
            simp [gamma, Fin.last]
          change extH h n pts ((Fin.last h : I).val, (0 : J).val) = 0
          rw [hg0]
          exact extH_at_pin h n pts hpts_ne hcompat h0_pts
        apply Fin.ext
        change (H (Fin.last h, 0) % 3).toNat = 0
        rw [hH0]
        rfl
      · intro _
        have hHe : H (Fin.last h, Fin.last n) = ((n + 2 * h : Nat) : Int) - 6 * (t : Int) := by
          have hge : ((Fin.last h : I).val, (Fin.last n : J).val) = gamma h n (n + 2 * h) := by
            apply Prod.ext <;> simp only [gamma, Fin.val_last] <;> split_ifs <;> omega
          change extH h n pts ((Fin.last h : I).val, (Fin.last n : J).val) = _
          rw [hge]
          exact extH_at_pin h n pts hpts_ne hcompat hend_pts
        apply fin3_of_int_mod3
        rw [hHe]
        omega
      · intro j hj
        have hmem_m : h + j.val ∈ marks := by
          simp only [marks, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
        have hmem_L : h + j.val ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmem_m
        rw [← hpts_fst] at hmem_L
        obtain ⟨⟨x, y⟩, hxy_mem, hx_eq⟩ := List.mem_map.mp hmem_L
        dsimp only at hx_eq
        subst hx_eq
        have hHj : H (0, j) = y := by
          have hgj : ((0 : I).val, j.val) = gamma h n (h + j.val) := by
            apply Prod.ext <;> simp only [gamma, Fin.val_zero] <;> split_ifs <;> omega
          change extH h n pts ((0 : I).val, j.val) = y
          rw [hgj]
          exact extH_at_pin h n pts hpts_ne hcompat hxy_mem
        have h6 := hpts_mod6 (h + j.val, y) hxy_mem
        apply fin3_of_int_mod3
        rw [hHj]
        omega

end PEqualNP.Outside.L_lib_1876_aux

theorem PEqualNP.Outside.L_lib_1876 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ h n : Nat, 0 < h → 0 < n →
  let I := Fin (h+1)
  let J := Fin (n+1)
  let V := I × J
  let P := Sum Bool J
  let adj := fun (a b : V) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  let fits := fun (p : P → Bool) =>
    ∃ f : V → Fin 3, (∀ a b, adj a b → f a ≠ f b) ∧
      (p (.inl false) = true → f (Fin.last h, 0) = 0) ∧
      (p (.inl true) = true → f (Fin.last h, Fin.last n) = Fin.ofNat 3 (n+2*h)) ∧
      ∀ j : J, p (.inr j) = true → f (0,j) = Fin.ofNat 3 (h+j.val)
  ∀ p : P → Bool,
    let marks := insert 0 (insert (n+2*h) ((Finset.univ.filter (fun j : J => p (.inr j) = true)).image (fun j => h+j.val)))
    let capacity := ∑ a ∈ marks, ∑ b ∈ marks,
      if a < b ∧ (∀ c ∈ marks, ¬(a < c ∧ c < b)) then (b-a)/3 else 0
    fits p ↔ p (.inl false) = false ∨ p (.inl true) = false ∨
      ∃ t : Nat, t ≤ capacity ∧ h ≤ 3*t ∧ 3*t ≤ n+h) := by
  intro h n hh hn I J V P adj fits p marks capacity
  let marks_std : Finset Nat :=
    insert 0 (insert (n + 2 * h) ((Finset.univ.filter (fun j : J => p (.inr j) = true)).image (fun j => h + j.val)))
  have hmarks : marks = marks_std := by
    ext x
    simp only [marks, marks_std, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hcap : capacity =
      ∑ a ∈ marks_std, ∑ b ∈ marks_std,
        if a < b ∧ (∀ c ∈ marks_std, ¬(a < c ∧ c < b)) then (b - a) / 3 else 0 := by
    dsimp only [capacity]
    rw [hmarks]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hcap]
  exact PEqualNP.Outside.L_lib_1876_aux.main_thm h n hh hn p
