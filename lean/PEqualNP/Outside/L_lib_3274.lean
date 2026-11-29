import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3274

open Finset

def oddB (h : Bool → Bool → Bool) : Bool :=
  Bool.xor (Bool.xor (h false false) (h true false))
           (Bool.xor (h false true) (h true true))

theorem pt1 (G : Bool → Bool → Bool) (hG : oddB G = true) (p q0 q1 : Bool)
    (ht : Bool.xor (G false false) (G false true) = Bool.xor q0 q1) :
    1 ≤ (if Bool.xor p q0 ≠ G true false then 1 else 0) +
      (if Bool.xor p q1 ≠ G true true then 1 else 0) := by
  unfold oddB at hG
  generalize G false false = a at *
  generalize G true false = b at *
  generalize G false true = c at *
  generalize G true true = d at *
  revert a b c d p q0 q1
  decide

theorem pt0 (G : Bool → Bool → Bool) (hG : oddB G = true) (p q0 q1 : Bool)
    (ht : ¬ Bool.xor (G false false) (G false true) = Bool.xor q0 q1) :
    1 ≤ (if Bool.xor p q0 ≠ G false false then 1 else 0) +
      (if Bool.xor p q1 ≠ G false true then 1 else 0) := by
  unfold oddB at hG
  generalize G false false = a at *
  generalize G true false = b at *
  generalize G false true = c at *
  generalize G true true = d at *
  revert a b c d p q0 q1
  decide

theorem cell {X Y : Type*} [Fintype X] [Fintype Y] (SX : X → Prop) (SY : Y → Prop)
    [DecidablePred SX] [DecidablePred SY]
    (f : X → Bool) (g : Y → Bool) (P : X → Bool) (Q : Y → Bool) (G : Bool → Bool → Bool)
    (hG : oddB G = true) :
    min (univ.filter (fun x => SX x ∧ f x = false)).card
        (univ.filter (fun x => SX x ∧ f x = true)).card *
      min (univ.filter (fun y => SY y ∧ g y = false)).card
        (univ.filter (fun y => SY y ∧ g y = true)).card ≤
    ∑ x, ∑ y, (if SX x ∧ SY y ∧ Bool.xor (P x) (Q y) ≠ G (f x) (g y) then 1 else 0) := by
  rw [Finset.sum_comm]
  set e : X → Y → ℕ := fun x y =>
    if SX x ∧ SY y ∧ Bool.xor (P x) (Q y) ≠ G (f x) (g y) then 1 else 0 with he
  set E : Y → ℕ := fun y => ∑ x, e x y with hE
  set kS := min (univ.filter (fun x => SX x ∧ f x = false)).card
        (univ.filter (fun x => SX x ∧ f x = true)).card with hkS
  set T0 := univ.filter (fun y => SY y ∧ g y = false) with hT0
  set T1 := univ.filter (fun y => SY y ∧ g y = true) with hT1
  have key : ∀ y0 y1, SY y0 → SY y1 → g y0 = false → g y1 = true → kS ≤ E y0 + E y1 := by
    intro y0 y1 h0 h1 g0 g1
    have hsum : E y0 + E y1 = ∑ x, (e x y0 + e x y1) := Finset.sum_add_distrib.symm
    rw [hsum]
    by_cases ht : Bool.xor (G false false) (G false true) = Bool.xor (Q y0) (Q y1)
    · have : (univ.filter (fun x => SX x ∧ f x = true)).card ≤ ∑ x, (e x y0 + e x y1) := by
        rw [Finset.card_filter]
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : SX x ∧ f x = true
        · rw [if_pos hx]
          have := pt1 G hG (P x) (Q y0) (Q y1) ht
          simp only [e, hx.1, h0, h1, g0, g1, hx.2, true_and]
          exact this
        · rw [if_neg hx]; exact Nat.zero_le _
      exact le_trans (min_le_right _ _) this
    · have : (univ.filter (fun x => SX x ∧ f x = false)).card ≤ ∑ x, (e x y0 + e x y1) := by
        rw [Finset.card_filter]
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : SX x ∧ f x = false
        · rw [if_pos hx]
          have := pt0 G hG (P x) (Q y0) (Q y1) ht
          simp only [e, hx.1, h0, h1, g0, g1, hx.2, true_and]
          exact this
        · rw [if_neg hx]; exact Nat.zero_le _
      exact le_trans (min_le_left _ _) this
  have hsplit : ∑ y ∈ T0, E y + ∑ y ∈ T1, E y ≤ ∑ y, E y := by
    rw [hT0, hT1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    split_ifs with k1 k2
    · exact absurd (k1.2.symm.trans k2.2) (by decide)
    · omega
    · omega
    · omega
  rcases Nat.eq_zero_or_pos T0.card with c0 | c0
  · rw [c0]; simp
  rcases Nat.eq_zero_or_pos T1.card with c1 | c1
  · rw [c1]; simp
  obtain ⟨y0, hy0, hm0⟩ := Finset.exists_min_image T0 E (Finset.card_pos.mp c0)
  obtain ⟨y1, hy1, hm1⟩ := Finset.exists_min_image T1 E (Finset.card_pos.mp c1)
  have s0 : T0.card * E y0 ≤ ∑ y ∈ T0, E y := by
    have := Finset.card_nsmul_le_sum T0 E (E y0) hm0
    simpa using this
  have s1 : T1.card * E y1 ≤ ∑ y ∈ T1, E y := by
    have := Finset.card_nsmul_le_sum T1 E (E y1) hm1
    simpa using this
  rw [hT0, Finset.mem_filter] at hy0
  rw [hT1, Finset.mem_filter] at hy1
  have k := key y0 y1 hy0.2.1 hy1.2.1 hy0.2.2 hy1.2.2
  set kT := min T0.card T1.card with hkT
  have m0 : kT ≤ T0.card := min_le_left _ _
  have m1 : kT ≤ T1.card := min_le_right _ _
  have a1 := Nat.mul_le_mul_right kT k
  have a2 := Nat.mul_le_mul_right (E y0) m0
  have a3 := Nat.mul_le_mul_right (E y1) m1
  nlinarith

theorem decomp {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (L : X → A) (R : Y → B) (F : X → Y → ℕ) :
    ∑ x, ∑ y, F x y = ∑ a, ∑ b, ∑ x, ∑ y, (if L x = a ∧ R y = b then F x y else 0) := by
  have h1 : ∀ x y, ∑ a, ∑ b, (if L x = a ∧ R y = b then F x y else 0) = F x y := by
    intro x y
    rw [Finset.sum_eq_single (L x) (by
      intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      exact fun h => ha h.1.symm) (by simp)]
    rw [Finset.sum_eq_single (R y) (by
      intro b _ hb
      rw [if_neg]
      exact fun h => hb h.2.symm) (by simp)]
    rw [if_pos ⟨rfl, rfl⟩]
  calc ∑ x, ∑ y, F x y
      = ∑ x, ∑ y, ∑ a, ∑ b, (if L x = a ∧ R y = b then F x y else 0) := by simp only [h1]
    _ = ∑ x, ∑ a, ∑ y, ∑ b, (if L x = a ∧ R y = b then F x y else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ y, ∑ b, (if L x = a ∧ R y = b then F x y else 0) := Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ y, (if L x = a ∧ R y = b then F x y else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ y, (if L x = a ∧ R y = b then F x y else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

def Gp (G : Bool → Bool → Bool) (cs ds c d : Bool) : Bool :=
  Bool.xor (G c d) (oddB G && (c == cs) && (d == ds))

def alpha (G : Bool → Bool → Bool) (cs ds c : Bool) : Bool := Gp G cs ds c false

def beta (G : Bool → Bool → Bool) (cs ds d : Bool) : Bool :=
  Bool.xor (Gp G cs ds false d) (Gp G cs ds false false)

theorem pt_eq (G : Bool → Bool → Bool) (cs ds c d : Bool) :
    (Bool.xor (alpha G cs ds c) (beta G cs ds d) ≠ G c d) ↔
      (oddB G = true ∧ c = cs ∧ d = ds) := by
  unfold alpha beta Gp oddB
  cases c <;> cases d <;> cases cs <;> cases ds <;>
  · generalize G false false = a
    generalize G true false = b
    generalize G false true = c
    generalize G true true = d
    revert a b c d
    decide

theorem min_sel (n0 n1 : ℕ) (k : Bool → ℕ) (h0 : k false = n0) (h1 : k true = n1) :
    min n0 n1 = k (decide (n1 < n0)) := by
  by_cases h : n1 < n0
  · simp only [h, decide_true, h1]; omega
  · simp only [h, decide_false, h0]; omega

theorem main {X Y I A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (L : X → A) (R : Y → B) (f : I → X → Bool) (g : I → Y → Bool)
    (gate : I → A → B → Bool → Bool → Bool) :
    (∀ (p : I → X → B → Bool) (q : I → Y → A → Bool) (i : I),
      (∑ a, ∑ b, if oddB (gate i a b) = true then
        min (univ.filter (fun x => L x = a ∧ f i x = false)).card
            (univ.filter (fun x => L x = a ∧ f i x = true)).card *
        min (univ.filter (fun y => R y = b ∧ g i y = false)).card
            (univ.filter (fun y => R y = b ∧ g i y = true)).card else 0) ≤
      (univ.filter (fun xy : X × Y =>
        Bool.xor (p i xy.1 (R xy.2)) (q i xy.2 (L xy.1)) ≠
          gate i (L xy.1) (R xy.2) (f i xy.1) (g i xy.2))).card) ∧
    ∃ (p : I → X → B → Bool) (q : I → Y → A → Bool), ∀ i : I,
      (∑ a, ∑ b, if oddB (gate i a b) = true then
        min (univ.filter (fun x => L x = a ∧ f i x = false)).card
            (univ.filter (fun x => L x = a ∧ f i x = true)).card *
        min (univ.filter (fun y => R y = b ∧ g i y = false)).card
            (univ.filter (fun y => R y = b ∧ g i y = true)).card else 0) =
      (univ.filter (fun xy : X × Y =>
        Bool.xor (p i xy.1 (R xy.2)) (q i xy.2 (L xy.1)) ≠
          gate i (L xy.1) (R xy.2) (f i xy.1) (g i xy.2))).card := by
  constructor
  · intro p q i
    rw [Finset.card_filter, Fintype.sum_prod_type, decomp L R]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    split_ifs with hodd
    · have hc := cell (fun x => L x = a) (fun y => R y = b) (f i) (g i)
        (fun x => p i x b) (fun y => q i y a) (gate i a b) hodd
      refine le_trans hc (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : L x = a
      · by_cases hy : R y = b
        · subst hx hy; simp
        · simp [hy]
      · simp [hx]
    · exact Nat.zero_le _
  · let cs : I → A → Bool := fun i a =>
      decide ((univ.filter (fun x => L x = a ∧ f i x = true)).card <
        (univ.filter (fun x => L x = a ∧ f i x = false)).card)
    let ds : I → B → Bool := fun i b =>
      decide ((univ.filter (fun y => R y = b ∧ g i y = true)).card <
        (univ.filter (fun y => R y = b ∧ g i y = false)).card)
    refine ⟨fun i x b => alpha (gate i (L x) b) (cs i (L x)) (ds i b) (f i x),
      fun i y a => beta (gate i a (R y)) (cs i a) (ds i (R y)) (g i y), fun i => ?_⟩
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [pt_eq]
    rw [decomp L R]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have e1 : min (univ.filter (fun x => L x = a ∧ f i x = false)).card
        (univ.filter (fun x => L x = a ∧ f i x = true)).card =
        (univ.filter (fun x => L x = a ∧ f i x = cs i a)).card :=
      min_sel _ _ (fun c => (univ.filter (fun x => L x = a ∧ f i x = c)).card) rfl rfl
    have e2 : min (univ.filter (fun y => R y = b ∧ g i y = false)).card
        (univ.filter (fun y => R y = b ∧ g i y = true)).card =
        (univ.filter (fun y => R y = b ∧ g i y = ds i b)).card :=
      min_sel _ _ (fun c => (univ.filter (fun y => R y = b ∧ g i y = c)).card) rfl rfl
    rw [e1, e2, Finset.card_filter (fun x => L x = a ∧ f i x = cs i a),
      Finset.card_filter (fun y => R y = b ∧ g i y = ds i b), Finset.sum_mul_sum]
    split_ifs with hodd
    · apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : L x = a
      · by_cases hy : R y = b
        · subst hx hy
          by_cases h1 : f i x = cs i (L x) <;> by_cases h2 : g i y = ds i (R y) <;>
            simp [hodd, h1, h2]
        · simp [hy]
      · simp [hx]
    · symm
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      by_cases hx : L x = a
      · by_cases hy : R y = b
        · subst hx hy; simp [hodd]
        · simp [hy]
      · simp [hx]

end PEqualNP.Outside.L_lib_3274
theorem PEqualNP.Outside.L_lib_3274 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ u v m l r : ℕ, let X := Fin u
  let Y := Fin v
  let I := Fin m
  let A := Fin l
  let B := Fin r
  ∀ (L : X → A) (R : Y → B) (f : I → X → Bool) (g : I → Y → Bool)
    (gate : I → A → B → Bool → Bool → Bool),
    let minorL := fun i a => min
      (Finset.univ.filter (fun x : X => L x = a ∧ f i x = false)).card
      (Finset.univ.filter (fun x : X => L x = a ∧ f i x = true)).card
    let minorR := fun i b => min
      (Finset.univ.filter (fun y : Y => R y = b ∧ g i y = false)).card
      (Finset.univ.filter (fun y : Y => R y = b ∧ g i y = true)).card
    let odd := fun (h : Bool → Bool → Bool) =>
      Bool.xor (Bool.xor (h false false) (h true false))
               (Bool.xor (h false true) (h true true))
    let floorErr := fun i => ∑ a : A, ∑ b : B,
      if odd (gate i a b) then minorL i a * minorR i b else 0
    let err := fun (p : I → X → B → Bool) (q : I → Y → A → Bool) i =>
      (Finset.univ.filter (fun xy : X × Y =>
        Bool.xor (p i xy.1 (R xy.2)) (q i xy.2 (L xy.1)) ≠
          gate i (L xy.1) (R xy.2) (f i xy.1) (g i xy.2))).card
    (∀ p q i, floorErr i ≤ err p q i) ∧ ∃ p q, ∀ i, floorErr i = err p q i) := by
  intro u v m l r
  dsimp only
  intro L R f g gate
  obtain ⟨h1, p, q, h2⟩ := PEqualNP.Outside.L_lib_3274.main L R f g gate
  refine ⟨fun p q i => ?_, p, q, fun i => ?_⟩
  · convert h1 p q i <;> rfl
  · convert h2 i <;> rfl
