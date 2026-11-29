import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1914

section Ring
open Fin.CommRing

def rs (A : ℕ → Fin 3) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i => ((A i).val + 1) % 3 = (A (i+1)).val)).card

theorem rs_zero (A : ℕ → Fin 3) : rs A 0 = 0 := by simp [rs]

theorem rs_succ (A : ℕ → Fin 3) (j : ℕ) :
    rs A (j+1) = rs A j + (if ((A j).val + 1) % 3 = (A (j+1)).val then 1 else 0) := by
  unfold rs
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rs_le (A : ℕ → Fin 3) (j : ℕ) : rs A j ≤ j := by
  unfold rs
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem rs_congr (A A' : ℕ → Fin 3) (j : ℕ) (h : ∀ k ≤ j, A k = A' k) : rs A j = rs A' j := by
  unfold rs
  congr 1
  apply Finset.filter_congr
  intro i hi
  simp at hi
  rw [h i (by omega), h (i+1) (by omega)]

theorem up_shift : ∀ x y c : Fin 3, (((x + c).val + 1) % 3 = (y + c).val ↔ (x.val + 1) % 3 = y.val) := by
  decide

theorem rs_shift (A : ℕ → Fin 3) (c : Fin 3) (j : ℕ) : rs (fun k => A k + c) j = rs A j := by
  unfold rs
  congr 1
  apply Finset.filter_congr
  intro i _
  exact up_shift _ _ _

theorem castF_add (x y : ℤ) : (((x + y : ℤ)) : Fin 3) = (x : Fin 3) + (y : Fin 3) := by
  push_cast; ring

theorem castF_mod (x y : ℤ) (h : x % 3 = y % 3) : ((x : ℤ) : Fin 3) = ((y : ℤ) : Fin 3) := by
  have hx : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
  have hy : y = 3 * (y / 3) + y % 3 := (Int.mul_ediv_add_emod y 3).symm
  have h3 : ((3 : ℤ) : Fin 3) = 0 := by decide
  rw [hx, hy]
  push_cast
  simp only [h, zero_mul, zero_add]

theorem castF_val (t : Fin 3) : (((t.val : ℤ)) : Fin 3) = t := by
  fin_cases t <;> decide

theorem word_eq (A : ℕ → Fin 3) (b : ℕ) (hA : ∀ k < b, A k ≠ A (k+1)) :
    ∀ j ≤ b, A j = A 0 + ((2 * (rs A j : ℤ) - j : ℤ) : Fin 3) := by
  intro j
  induction j with
  | zero => intro _; simp [rs_zero]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hne := hA j (by omega)
    rw [rs_succ]
    split_ifs with hu
    · have : ((2 * ((rs A j + 1 : ℕ) : ℤ) - ((j+1 : ℕ) : ℤ) : ℤ) : Fin 3)
          = ((2 * (rs A j : ℤ) - j : ℤ) : Fin 3) + 1 := by push_cast; ring
      rw [this, ← add_assoc, ← ih']
      revert hu hne; generalize A j = x; generalize A (j+1) = y; revert x y; decide
    · have : ((2 * ((rs A j + 0 : ℕ) : ℤ) - ((j+1 : ℕ) : ℤ) : ℤ) : Fin 3)
          = ((2 * (rs A j : ℤ) - j : ℤ) : Fin 3) - 1 := by push_cast; ring
      rw [this, ← add_sub_assoc, ← ih']
      revert hu hne; generalize A j = x; generalize A (j+1) = y; revert x y; decide

theorem sq_ident : ∀ x y z w : Fin 3, x ≠ y → z ≠ w → x ≠ z → y ≠ w →
    ((if (y.val + 1) % 3 = w.val then 1 else 0 : ℤ) + (if (x.val + 1) % 3 = y.val then 1 else 0 : ℤ)
     = (if (z.val + 1) % 3 = w.val then 1 else 0 : ℤ) + (if (x.val + 1) % 3 = z.val then 1 else 0 : ℤ)) := by
  decide

def ind (x y : Fin 3) : ℤ := if (x.val + 1) % 3 = y.val then 1 else 0

theorem rs_succ_int (A : ℕ → Fin 3) (j : ℕ) : (rs A (j+1) : ℤ) = rs A j + ind (A j) (A (j+1)) := by
  rw [rs_succ]; unfold ind; split_ifs <;> push_cast <;> ring

theorem rs_succ_or (A : ℕ → Fin 3) (j : ℕ) : rs A (j+1) = rs A j ∨ rs A (j+1) = rs A j + 1 := by
  rw [rs_succ]; split_ifs <;> simp

theorem colrise_step (f : ℕ → ℕ → Fin 3) (L b : ℕ)
    (hv : ∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) (hh : ∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1)) :
    ∀ m ≤ L, ∀ j < b, (rs (fun i => f i (j+1)) m : ℤ) - rs (fun i => f i j) m
      = ind (f m j) (f m (j+1)) - ind (f 0 j) (f 0 (j+1)) := by
  intro m
  induction m with
  | zero => intro _ j _; simp [rs_zero]
  | succ m ih =>
    intro hm j hj
    have ih' := ih (by omega) j hj
    rw [rs_succ_int, rs_succ_int]
    have hsq := sq_ident (f m j) (f m (j+1)) (f (m+1) j) (f (m+1) (j+1))
      (hh m (by omega) j hj) (hh (m+1) hm j hj) (hv m (by omega) j (by omega)) (hv m (by omega) (j+1) (by omega))
    simp only [ind] at ih' ⊢
    linarith

theorem colrise_sum (f : ℕ → ℕ → Fin 3) (L b : ℕ)
    (hv : ∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) (hh : ∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1)) :
    ∀ j ≤ b, (rs (fun i => f i j) L : ℤ) - rs (fun i => f i 0) L = rs (f L) j - rs (f 0) j := by
  intro j
  induction j with
  | zero => intro _; simp [rs_zero]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs := colrise_step f L b hv hh L le_rfl j (by omega)
    rw [rs_succ_int (f L), rs_succ_int (f 0)]
    linarith

theorem strip_nec (f : ℕ → ℕ → Fin 3) (L b : ℕ)
    (hv : ∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) (hh : ∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1)) :
    ∃ u : ℤ, (∀ j ≤ b, 0 ≤ u + ((rs (f L) j : ℤ) - rs (f 0) j) ∧ u + ((rs (f L) j : ℤ) - rs (f 0) j) ≤ L)
      ∧ f L 0 = f 0 0 + ((2 * u - L : ℤ) : Fin 3) := by
  refine ⟨(rs (fun i => f i 0) L : ℤ), ?_, ?_⟩
  · intro j hj
    have h1 := colrise_sum f L b hv hh j hj
    have h2 := rs_le (fun i => f i j) L
    constructor <;> omega
  · exact word_eq (fun i => f i 0) L (fun k hk => hv k hk 0 (Nat.zero_le _)) L le_rfl

theorem nec_one (P Q : ℕ → Fin 3) (L b : ℕ) (k : Fin 3) (f : ℕ → ℕ → Fin 3)
    (hb : ∀ j ≤ b, f 0 j = P j ∧ f L j = Q j + k)
    (hv : ∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) (hh : ∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1)) :
    ∃ u : ℤ, (∀ j ≤ b, 0 ≤ u + ((rs Q j : ℤ) - rs P j) ∧ u + ((rs Q j : ℤ) - rs P j) ≤ L)
      ∧ Q 0 + k = P 0 + ((2 * u - L : ℤ) : Fin 3) := by
  obtain ⟨u, hu1, hu2⟩ := strip_nec f L b hv hh
  have e0 : ∀ j ≤ b, rs (f 0) j = rs P j := fun j hj =>
    rs_congr _ _ j (fun k hk => (hb k (by omega)).1)
  have eL : ∀ j ≤ b, rs (f L) j = rs Q j := fun j hj => by
    rw [rs_congr (f L) (fun x => Q x + k) j (fun k' hk => (hb k' (by omega)).2)]
    exact rs_shift Q k j
  refine ⟨u, fun j hj => ?_, ?_⟩
  · rw [← e0 j hj, ← eL j hj]; exact hu1 j hj
  · rw [← (hb 0 (Nat.zero_le _)).2, ← (hb 0 (Nat.zero_le _)).1]; exact hu2

theorem three_mod (x y : Fin 3) (Q0 P0 : Fin 3) (L : ℕ) (u v : ℤ)
    (hx : Q0 + x = P0 + ((2 * u - L : ℤ) : Fin 3)) (hy : Q0 + y = P0 + ((2 * v - L : ℤ) : Fin 3))
    (hxy : x ≠ y) : u % 3 ≠ v % 3 := by
  intro h
  have : ((2 * u - L : ℤ) : Fin 3) = ((2 * v - L : ℤ) : Fin 3) := castF_mod _ _ (by omega)
  rw [this, ← hy] at hx
  exact hxy (add_left_cancel hx)

theorem nec_osc (P Q : ℕ → Fin 3) (L b : ℕ)
    (H : ∀ k : Fin 3, ∃ f : ℕ → ℕ → Fin 3, (∀ j ≤ b, f 0 j = P j ∧ f L j = Q j + k) ∧
      (∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1))) :
    ∀ i ≤ b, ∀ j ≤ b, (rs Q i : ℤ) - rs P i - ((rs Q j : ℤ) - rs P j) ≤ (L : ℤ) - 2 := by
  obtain ⟨f0, a0, b0, c0⟩ := H 0
  obtain ⟨f1, a1, b1, c1⟩ := H 1
  obtain ⟨f2, a2, b2, c2⟩ := H 2
  obtain ⟨u0, hu0, hc0⟩ := nec_one P Q L b 0 f0 a0 b0 c0
  obtain ⟨u1, hu1, hc1⟩ := nec_one P Q L b 1 f1 a1 b1 c1
  obtain ⟨u2, hu2, hc2⟩ := nec_one P Q L b 2 f2 a2 b2 c2
  have d01 := three_mod 0 1 _ _ L u0 u1 hc0 hc1 (by decide)
  have d02 := three_mod 0 2 _ _ L u0 u2 hc0 hc2 (by decide)
  have d12 := three_mod 1 2 _ _ L u1 u2 hc1 hc2 (by decide)
  intro i hi j hj
  have := hu0 i hi; have := hu0 j hj; have := hu1 i hi; have := hu1 j hj
  have := hu2 i hi; have := hu2 j hj
  omega

theorem castF_ne (x y : ℤ) (h : y = x + 1 ∨ y = x - 1) (c : Fin 3) :
    (x : Fin 3) + c ≠ (y : Fin 3) + c := by
  rcases h with h | h <;> subst h <;> push_cast <;> generalize (x : Fin 3) = z <;> revert z c <;> decide

def Hf (P Q : ℕ → Fin 3) (L : ℕ) (c : ℤ) (i j : ℕ) : ℤ :=
  max (2 * (rs P j : ℤ) - j - i) (2 * (rs Q j : ℤ) - j + c - L + i)

theorem strip_suff (P Q : ℕ → Fin 3) (L b : ℕ) (hP : ∀ k < b, P k ≠ P (k+1)) (hQ : ∀ k < b, Q k ≠ Q (k+1))
    (hosc : ∀ i ≤ b, ∀ j ≤ b, (rs Q i : ℤ) - rs P i - ((rs Q j : ℤ) - rs P j) ≤ (L : ℤ) - 2)
    (r0 r1 : Fin 3) :
    ∃ f : ℕ → ℕ → Fin 3, (∀ j ≤ b, f 0 j = P j + r0 ∧ f L j = Q j + r1) ∧
      (∀ i < L, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ L, ∀ j < b, f i j ≠ f i (j+1)) := by
  obtain ⟨jm, hjm, hmin⟩ := Finset.exists_min_image (Finset.range (b+1))
    (fun j => (rs Q j : ℤ) - rs P j) ⟨0, by simp⟩
  simp only [Finset.mem_range] at hjm hmin
  set Dm : ℤ := (rs Q jm : ℤ) - rs P jm with hDm
  set t : ℤ := ((Q 0 + r1 - P 0 - r0 : Fin 3).val : ℤ) with ht
  set u : ℤ := -Dm + ((2 * (t + L) + Dm) % 3) with hu
  set c : ℤ := 2 * u - L with hc
  have hcast : ((c : ℤ) : Fin 3) = Q 0 + r1 - P 0 - r0 := by
    rw [castF_mod c t (by omega), ht, castF_val]
  have hlo : ∀ j ≤ b, 0 ≤ u + ((rs Q j : ℤ) - rs P j) := by
    intro j hj; have := hmin j (by omega); omega
  have hhi : ∀ j ≤ b, u + ((rs Q j : ℤ) - rs P j) ≤ L := by
    intro j hj; have := hosc j hj jm (by omega); omega
  refine ⟨fun i j => ((Hf P Q L c i j : ℤ) : Fin 3) + (P 0 + r0), ?_, ?_, ?_⟩
  · intro j hj
    constructor
    · have e : Hf P Q L c 0 j = 2 * (rs P j : ℤ) - j := by
        have := hhi j hj; unfold Hf; omega
      show ((Hf P Q L c 0 j : ℤ) : Fin 3) + (P 0 + r0) = P j + r0
      rw [e, word_eq P b hP j hj]; ring
    · have e : Hf P Q L c L j = (2 * (rs Q j : ℤ) - j) + c := by
        have := hlo j hj; unfold Hf; omega
      show ((Hf P Q L c L j : ℤ) : Fin 3) + (P 0 + r0) = Q j + r1
      rw [e, word_eq Q b hQ j hj, castF_add, hcast]; ring
  · intro i hi j hj
    apply castF_ne
    unfold Hf; omega
  · intro i hi j hj
    apply castF_ne
    have h1 := rs_succ_or P j
    have h2 := rs_succ_or Q j
    unfold Hf; push_cast; omega

def Fi (P Q : ℕ → Fin 3) (M t : ℤ) (j : ℕ) : ℤ := max (rs P j : ℤ) ((rs Q j : ℤ) - M + t)

def gi (P Q : ℕ → Fin 3) (M t : ℤ) (j : ℕ) : ℤ := Fi P Q M t j - Fi P Q M t 0

def Wd (P Q : ℕ → Fin 3) (M t : ℤ) (j : ℕ) : Fin 3 := ((2 * gi P Q M t j - j : ℤ) : Fin 3)

theorem gi_succ (P Q : ℕ → Fin 3) (M t : ℤ) (j : ℕ) :
    gi P Q M t (j+1) = gi P Q M t j ∨ gi P Q M t (j+1) = gi P Q M t j + 1 := by
  have h1 := rs_succ_or P j
  have h2 := rs_succ_or Q j
  unfold gi Fi; omega

theorem Wd_step (P Q : ℕ → Fin 3) (M t : ℤ) (j : ℕ) :
    (Wd P Q M t (j+1) = Wd P Q M t j + 1 ∧ gi P Q M t (j+1) = gi P Q M t j + 1) ∨
    (Wd P Q M t (j+1) = Wd P Q M t j - 1 ∧ gi P Q M t (j+1) = gi P Q M t j) := by
  rcases gi_succ P Q M t j with h | h
  · right; refine ⟨?_, h⟩; unfold Wd; rw [h]; push_cast; ring
  · left; refine ⟨?_, h⟩; unfold Wd; rw [h]; push_cast; ring

theorem Wd_proper (P Q : ℕ → Fin 3) (M t : ℤ) (k : ℕ) : Wd P Q M t k ≠ Wd P Q M t (k+1) := by
  rcases Wd_step P Q M t k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> generalize Wd P Q M t k = z <;>
    revert z <;> decide

theorem Wd_rs (P Q : ℕ → Fin 3) (M t : ℤ) : ∀ j, (rs (Wd P Q M t) j : ℤ) = gi P Q M t j := by
  intro j
  induction j with
  | zero => simp [rs_zero, gi]
  | succ j ih =>
    rw [rs_succ_int, ih]
    rcases Wd_step P Q M t j with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
      have : ind (Wd P Q M t j) (Wd P Q M t j + 1) = 1 := by
        generalize Wd P Q M t j = z; revert z; decide
      rw [this]
    · rw [h, h']
      have : ind (Wd P Q M t j) (Wd P Q M t j - 1) = 0 := by
        generalize Wd P Q M t j = z; revert z; decide
      rw [this]; ring

theorem gi_start (P Q : ℕ → Fin 3) (M : ℤ) (b : ℕ) (hM : ∀ j ≤ b, (rs Q j : ℤ) - rs P j ≤ M) :
    ∀ j ≤ b, gi P Q M 0 j = rs P j := by
  intro j hj
  have h1 := hM j hj
  have h0 := hM 0 (Nat.zero_le _)
  simp only [rs_zero] at h0
  unfold gi Fi; simp only [rs_zero]; omega

theorem gi_end (P Q : ℕ → Fin 3) (M N : ℤ) (b : ℕ) (hM : ∀ j ≤ b, M - N ≤ (rs Q j : ℤ) - rs P j) :
    ∀ j ≤ b, gi P Q M N j = rs Q j := by
  intro j hj
  have h1 := hM j hj
  have h0 := hM 0 (Nat.zero_le _)
  simp only [rs_zero] at h0
  unfold gi Fi; simp only [rs_zero]; omega

theorem Fi_mono (P Q : ℕ → Fin 3) (M t t' : ℤ) (h : t ≤ t') (j : ℕ) :
    0 ≤ Fi P Q M t' j - Fi P Q M t j ∧ Fi P Q M t' j - Fi P Q M t j ≤ t' - t := by
  unfold Fi; omega

theorem gi_osc (P Q : ℕ → Fin 3) (M t t' : ℤ) (h : t ≤ t') (i j : ℕ) :
    gi P Q M t' i - gi P Q M t i - (gi P Q M t' j - gi P Q M t j) ≤ t' - t := by
  have h1 := Fi_mono P Q M t t' h i
  have h2 := Fi_mono P Q M t t' h j
  unfold gi; linarith

end Ring

def lenN (s : ℕ) (len : Fin s → ℕ) (n : ℕ) : ℕ := if h : n < s then len ⟨n, h⟩ else 2

def cum (s : ℕ) (len : Fin s → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (lenN s len k - 2)

def Tch (s : ℕ) (len : Fin s → ℕ) (A B : ℕ → Fin 3) (M : ℤ) (n : ℕ) : ℕ → Fin 3 :=
  if n = 0 then A else if n = s then B else Wd A B M (cum s len n)

theorem main_rs (b s : ℕ) (hs : 0 < s) (len : Fin s → ℕ) (hlen : ∀ e, 2 ≤ len e) (A B : ℕ → Fin 3)
    (hAB : ∀ j < b, A j ≠ A (j+1) ∧ B j ≠ B (j+1)) :
    (∃ T : ℕ → ℕ → Fin 3, (∀ j ≤ b, T 0 j = A j ∧ T s j = B j) ∧
      ∀ rot : ℕ → Fin 3, ∀ e : Fin s, ∃ f : ℕ → ℕ → Fin 3,
        (∀ j ≤ b, f 0 j = T e.val j + rot e.val ∧ f (len e) j = T (e.val+1) j + rot (e.val+1)) ∧
        (∀ i < len e, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ len e, ∀ j < b, f i j ≠ f i (j+1))) ↔
    (∀ i ≤ b, ∀ j ≤ b, (rs B i : ℤ) - (rs A i : ℤ) - (rs B j : ℤ) + (rs A j : ℤ)
      ≤ ((∑ e : Fin s, (len e - 2) : ℕ) : ℤ)) := by
  have hc : ((∑ e : Fin s, (len e - 2) : ℕ) : ℤ) = ∑ e : Fin s, ((len e : ℤ) - 2) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun e _ => by have := hlen e; omega)
  constructor
  · rintro ⟨T, hT, hstrip⟩
    have hosc : ∀ e : Fin s, ∀ i ≤ b, ∀ j ≤ b, (rs (T (e.val+1)) i : ℤ) - rs (T e.val) i
        - ((rs (T (e.val+1)) j : ℤ) - rs (T e.val) j) ≤ (len e : ℤ) - 2 := by
      intro e
      apply nec_osc (T e.val) (T (e.val+1)) (len e) b
      intro k
      obtain ⟨f, hf1, hf2, hf3⟩ := hstrip (fun n => if n = e.val + 1 then k else 0) e
      refine ⟨f, fun j hj => ?_, hf2, hf3⟩
      have := hf1 j hj
      simpa using this
    intro i hi j hj
    have tel : ∀ x ≤ b, ∑ e : Fin s, ((rs (T (e.val+1)) x : ℤ) - rs (T e.val) x)
        = (rs B x : ℤ) - rs A x := by
      intro x hx
      rw [Fin.sum_univ_eq_sum_range (fun n => (rs (T (n+1)) x : ℤ) - rs (T n) x) s,
        Finset.sum_range_sub (fun n => (rs (T n) x : ℤ))]
      rw [rs_congr (T s) B x (fun k hk => (hT k (by omega)).2),
        rs_congr (T 0) A x (fun k hk => (hT k (by omega)).1)]
    have hsum : ∑ e : Fin s, (((rs (T (e.val+1)) i : ℤ) - rs (T e.val) i)
        - ((rs (T (e.val+1)) j : ℤ) - rs (T e.val) j)) ≤ ∑ e : Fin s, ((len e : ℤ) - 2) :=
      Finset.sum_le_sum (fun e _ => hosc e i hi j hj)
    rw [Finset.sum_sub_distrib, tel i hi, tel j hj] at hsum
    rw [hc]; linarith
  · intro hclose
    rw [hc] at hclose
    set N : ℤ := ∑ e : Fin s, ((len e : ℤ) - 2) with hN
    obtain ⟨jM, hjM, hmax⟩ := Finset.exists_max_image (Finset.range (b+1))
      (fun j => (rs B j : ℤ) - rs A j) ⟨0, by simp⟩
    simp only [Finset.mem_range] at hjM hmax
    set M : ℤ := (rs B jM : ℤ) - rs A jM with hM
    have hM1 : ∀ j ≤ b, (rs B j : ℤ) - rs A j ≤ M := fun j hj => hmax j (by omega)
    have hM2 : ∀ j ≤ b, M - N ≤ (rs B j : ℤ) - rs A j := fun j hj => by
      have := hclose jM (by omega) j hj; omega
    have hcumS : ((cum s len s : ℕ) : ℤ) = N := by
      rw [← hc]
      congr 1
      unfold cum
      rw [← Fin.sum_univ_eq_sum_range (fun k => lenN s len k - 2) s]
      apply Finset.sum_congr rfl
      intro e _
      simp [lenN]
    have hcum_succ : ∀ e : Fin s, ((cum s len (e.val + 1) : ℕ) : ℤ) = cum s len e.val + ((len e : ℤ) - 2) := by
      intro e
      have := hlen e
      have h2 : cum s len (e.val + 1) = cum s len e.val + (len e - 2) := by
        unfold cum; rw [Finset.sum_range_succ]; simp [lenN, e.isLt]
      rw [h2]; push_cast; omega
    have hTp : ∀ n, ∀ k < b, Tch s len A B M n k ≠ Tch s len A B M n (k+1) := by
      intro n k hk; unfold Tch; split_ifs
      · exact (hAB k hk).1
      · exact (hAB k hk).2
      · exact Wd_proper _ _ _ _ k
    have hTr : ∀ n ≤ s, ∀ j ≤ b, (rs (Tch s len A B M n) j : ℤ) = gi A B M (cum s len n) j := by
      intro n hn j hj; unfold Tch; split_ifs with h0 hs'
      · subst h0
        have : cum s len 0 = 0 := by simp [cum]
        rw [this]; exact (gi_start A B M b hM1 j hj).symm
      · subst hs'; rw [hcumS]; exact (gi_end A B M N b hM2 j hj).symm
      · exact Wd_rs _ _ _ _ j
    refine ⟨Tch s len A B M, ?_, ?_⟩
    · intro j _
      simp [Tch, Nat.pos_iff_ne_zero.mp hs]
    · intro rot e
      apply strip_suff (Tch s len A B M e.val) (Tch s len A B M (e.val+1)) (len e) b (hTp _) (hTp _)
      intro i hi j hj
      rw [hTr _ (by omega) i hi, hTr _ e.isLt.le i hi, hTr _ (by omega) j hj, hTr _ e.isLt.le j hj]
      have := gi_osc A B M (cum s len e.val) (cum s len (e.val + 1))
        (by have := hlen e; rw [hcum_succ]; omega) i j
      rw [hcum_succ] at this ⊢
      linarith

end PEqualNP.Outside.L_lib_1914

theorem PEqualNP.Outside.L_lib_1914 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ b s : Nat, 0 < s → ∀ len : Fin s → Nat, (∀ e, 2 ≤ len e) →
  let W := Nat → Fin 3
  let rise := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i =>
    ((A i).val+1)%3 = (A (i+1)).val)).card
  let close := fun (A B : W) (r : Nat) => ∀ i ≤ b, ∀ j ≤ b,
    (rise B i : Int) - (rise A i : Int) - (rise B j : Int) + (rise A j : Int) ≤ (r : Int)
  ∀ A B : W, (∀ j < b, A j ≠ A (j+1) ∧ B j ≠ B (j+1)) →
    ((∃ T : Nat → W,
      (∀ j ≤ b, T 0 j = A j ∧ T s j = B j) ∧
      ∀ rot : Nat → Fin 3, ∀ e : Fin s, ∃ f : Nat → Nat → Fin 3,
        (∀ j ≤ b, f 0 j = T e.val j + rot e.val ∧ f (len e) j = T (e.val+1) j + rot (e.val+1)) ∧
        (∀ i < len e, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ len e, ∀ j < b, f i j ≠ f i (j+1))) ↔
    close A B (∑ e : Fin s, (len e - 2)))) := by
  intro b s hs len hlen W rise close A B hAB
  have hr : ∀ (X : ℕ → Fin 3) (j : ℕ), rise X j = PEqualNP.Outside.L_lib_1914.rs X j := by
    intro X j
    simp only [rise, PEqualNP.Outside.L_lib_1914.rs]
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  simp only [close, hr]
  exact PEqualNP.Outside.L_lib_1914.main_rs b s hs len hlen A B hAB
