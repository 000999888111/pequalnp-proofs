import Mathlib
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7448_aux

open PEqualNP.UniformTemplate

def rules : List Rule :=
  [.prev 48, .prev 41, .prev 42, .prev 43, .prev 49,
   .eq 1 2, .lt 1 2, .lt 2 1, .E 1 2, .not 1,
   .and 1 2, .and 10 9, .or 11 12, .and 6 3, .ex 2 14,
   .not 3, .not 15, .and 7 17, .ex 1 18, .not 19,
   .and 16 20, .and 21 13, .ex 2 22, .not 4, .and 24 23,
   .and 6 25, .ex 1 26, .and 8 27, .ex 2 28, .not 29,
   .and 25 30, .not 31, .and 25 32, .and 31 13, .ex 1 34,
   .and 33 35, .not 36, .and 13 37, .not 13, .and 39 36,
   .or 38 40, .or 3 21, .or 4 31, .ex 2 21, .ex 1 25,
   .not 45, .and 44 46, .eq 1 1, .or 5 47]

variable {n : ℕ}

def col (C : Fin n → Bool) (j : Fin n) : Bool :=
  !C j && !(decide (∃ q : Fin n, q < j ∧ C q = false))

def eligible (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (r : Fin n) : Bool :=
  !U r && decide (∃ j : Fin n, col C j = true ∧ A r j = true)

def pivot (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (r : Fin n) : Bool :=
  eligible A C U r && !(decide (∃ q : Fin n, q < r ∧ eligible A C U q = true))

def nextA (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (r j : Fin n) : Bool :=
  Bool.xor (A r j) ((eligible A C U r && !pivot A C U r) &&
    decide (∃ p : Fin n, pivot A C U p = true ∧ A p j = true))

def nextC (C : Fin n → Bool) (j : Fin n) : Bool := C j || col C j

def nextU (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (r : Fin n) : Bool :=
  U r || pivot A C U r

def fail (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) : Bool :=
  (decide (∃ j : Fin n, col C j = true)) && !(decide (∃ r : Fin n, eligible A C U r = true))

-- Bitmask lemmas adapted from lean/PEqualNP/Outside/L_meta_115714.lean at
-- e158c713562a4641342b14d9f4117bf6ae0e2ff0 (Apache-2.0). The packing and
-- digit-replacement arguments specialize to two digits with bounded Fin coordinates.
private theorem mask_bit (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

private theorem mask_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit, mask_bit]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

def pack (n : ℕ) (hn : 0 < n) (f : Fin n → Fin n → Bool) : Nat :=
  maskOf (n ^ 2) (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩ ⟨t / n % n, Nat.mod_lt _ hn⟩)

theorem pack_false (n : ℕ) (hn : 0 < n) : pack n hn (fun _ _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [pack, mask_bit]

theorem pack_const_answer (n : ℕ) (hn : 0 < n) (b : Bool) :
    (pack n hn (fun _ _ => b) == 2 ^ (n ^ 2) - 1) = b := by
  cases b
  · rw [Bool.eq_false_iff]
    intro h
    rw [beq_iff_eq, pack_false] at h
    have ht : 0 < n ^ 2 := Nat.pow_pos hn
    have he : false = (2 ^ (n ^ 2) - 1).testBit 0 := congrArg (fun a : Nat => a.testBit 0) h
    simp only [Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.false_eq_true] at he
  · rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    simp [pack, mask_bit, Nat.testBit_two_pow_sub_one]

private theorem pack_and (hn : 0 < n) (f g : Fin n → Fin n → Bool) :
    pack n hn f &&& pack n hn g = pack n hn (fun i j => f i j && g i j) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  simp only [pack, mask_bit]
  by_cases ht : t < n ^ 2 <;> simp [ht]

private theorem pack_or (hn : 0 < n) (f g : Fin n → Fin n → Bool) :
    pack n hn f ||| pack n hn g = pack n hn (fun i j => f i j || g i j) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or]
  simp only [pack, mask_bit]
  by_cases ht : t < n ^ 2 <;> simp [ht]

private theorem pack_not (hn : 0 < n) (f : Fin n → Fin n → Bool) :
    (2 ^ (n ^ 2) - 1) ^^^ pack n hn f = pack n hn (fun i j => !f i j) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [pack, mask_bit]
  by_cases ht : t < n ^ 2 <;> simp [ht]

private theorem pack_pair (hn : 0 < n) (f : Fin n → Fin n → Bool) (i j : Fin n) :
    (pack n hn f).testBit (n * j.val + i.val) = f i j := by
  have hle := Nat.mul_le_mul_left n (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hle
  have hb : n * j.val + i.val < n ^ 2 := by rw [pow_two]; omega
  have hm : (n * j.val + i.val) % n = i.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hd : (n * j.val + i.val) / n = j.val := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  unfold pack
  rw [mask_bit]
  simp only [hb, decide_true, Bool.true_and]
  congr 1
  · exact Fin.ext hm
  · apply Fin.ext
    change (n * j.val + i.val) / n % n = j.val
    rw [hd, Nat.mod_eq_of_lt j.isLt]

private theorem any_fin (f : Fin n → Bool) (g : Nat → Bool)
    (h : ∀ i : Fin n, g i.val = f i) :
    (List.range n).any g = decide (∃ i : Fin n, f i = true) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, ht⟩
    exact ⟨⟨v, List.mem_range.mp hv⟩, (h _).symm.trans ht⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, (h i).trans hi⟩

private theorem pack_dig1 (t : Nat) : dig n t 1 = t % n := by simp [dig]

private theorem pack_dig2 (t : Nat) : dig n t 2 = t / n % n := by simp [dig]

private theorem pack_ex1 (hn : 0 < n) (f : Fin n → Fin n → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v => (pack n hn f).testBit (setDig n t 1 v)) =
      pack n hn (fun _ j => decide (∃ i : Fin n, f i j = true)) := by
  apply mask_congr
  intro t ht
  have hq : t / n < n := Nat.div_lt_of_lt_mul (by simpa [pow_two] using ht)
  apply any_fin
  intro i
  have h : setDig n t 1 i.val = n * (t / n % n) + i.val := by
    unfold setDig
    rw [pack_dig1, Nat.mod_eq_of_lt hq]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    have h := Nat.div_add_mod t n
    omega
  rw [h]
  exact pack_pair hn f i ⟨t / n % n, Nat.mod_lt _ hn⟩

private theorem pack_ex2 (hn : 0 < n) (f : Fin n → Fin n → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v => (pack n hn f).testBit (setDig n t 2 v)) =
      pack n hn (fun i _ => decide (∃ j : Fin n, f i j = true)) := by
  apply mask_congr
  intro t ht
  have hq : t / n < n := Nat.div_lt_of_lt_mul (by simpa [pow_two] using ht)
  apply any_fin
  intro j
  have h : setDig n t 2 j.val = n * j.val + t % n := by
    unfold setDig
    rw [pack_dig2, Nat.mod_eq_of_lt hq]
    simp only [Nat.reduceSub, Nat.pow_one]
    rw [Nat.mul_comm (t / n) n, Nat.mul_comm j.val n]
    have h := Nat.div_add_mod t n
    omega
  rw [h]
  exact pack_pair hn f ⟨t % n, Nat.mod_lt _ hn⟩ j

private theorem pack_atom_eq (hn : 0 < n) :
    maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 2) =
      pack n hn (fun i j => decide (i = j)) := by
  apply mask_congr
  intro t _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, pack_dig1, pack_dig2, Fin.ext_iff]

private theorem pack_atom_lt (hn : 0 < n) :
    maskOf (n ^ 2) (fun t => decide (dig n t 1 < dig n t 2)) =
      pack n hn (fun i j => decide (i < j)) := by simp only [pack, pack_dig1, pack_dig2, Fin.lt_def]

private theorem pack_atom_gt (hn : 0 < n) :
    maskOf (n ^ 2) (fun t => decide (dig n t 2 < dig n t 1)) =
      pack n hn (fun i j => decide (j < i)) := by simp only [pack, pack_dig1, pack_dig2, Fin.lt_def]

private theorem pack_atom_adj (hn : 0 < n) (m : ℕ) :
    maskOf (n ^ 2) (fun t => adj m (dig n t 1) (dig n t 2)) =
      pack n hn (fun i j => adj m i.val j.val) := by simp only [pack, pack_dig1, pack_dig2]

private theorem pack_atom_true (hn : 0 < n) :
    maskOf (n ^ 2) (fun t => dig n t 1 == dig n t 1) = pack n hn (fun _ _ => true) := by
  simp [pack]

-- The diagonal copies a column flag to a row flag, or conversely.
private theorem diag_col (C : Fin n → Bool) (i : Fin n) :
    decide (∃ j : Fin n, (decide (i = j) && C j) = true) = C i := by
  simp

private theorem diag_row (U : Fin n → Bool) (j : Fin n) :
    decide (∃ i : Fin n, (decide (i = j) && U i) = true) = U j := by
  simp

private theorem circuit_col (C : Fin n → Bool) (j : Fin n) :
    (!C j && !(decide (∃ q : Fin n, (decide (q < j) && !C q) = true))) = col C j := by
  simp [col]

private theorem circuit_xor (a b : Bool) :
    ((a && !b) || (!a && b)) = Bool.xor a b := by cases a <;> cases b <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem round_registers (hn : 0 < n) (m : ℕ) (s : List Nat)
    (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (started F : Bool)
    (h41 : getRel s 41 = pack n hn A)
    (h42 : getRel s 42 = pack n hn (fun _ j => C j))
    (h43 : getRel s 43 = pack n hn (fun r _ => U r))
    (h48 : getRel s 48 = pack n hn (fun _ _ => started))
    (h49 : getRel s 49 = pack n hn (fun _ _ => F)) :
    let A₀ : Fin n → Fin n → Bool := fun r j => (started && A r j) || (!started && adj m r.val j.val)
    let s' := UniformTemplate.round n 2 m rules s
    getRel s' 41 = pack n hn (nextA A₀ C U) ∧
    getRel s' 42 = pack n hn (fun _ j => nextC C j) ∧
    getRel s' 43 = pack n hn (fun r _ => nextU A₀ C U r) ∧
    getRel s' 48 = pack n hn (fun _ _ => true) ∧
    getRel s' 49 = pack n hn (fun _ _ => F || fail A₀ C U) := by
  dsimp only
  simp only [getRel, Nat.reduceSub] at h41 h42 h43 h48 h49
  simp only [UniformTemplate.round, rules, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append,
    evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ,
    h41, h42, h43, h48, h49,
    pack_atom_eq hn, pack_atom_lt hn, pack_atom_gt hn, pack_atom_adj hn,
    pack_atom_true hn, pack_and, pack_or, pack_not, pack_ex1, pack_ex2,
    diag_col, diag_row, circuit_col, circuit_xor, nextC, nextU, fail]
  delta nextA
  simp only [pivot, eligible, Bool.and_eq_true, decide_eq_true_eq, true_and]

open scoped BigOperators

variable {n : ℕ}

-- Adapted from lean/PEqualNP/Outside/L_lib_7414.lean at proof snapshot
-- e158c713562a4641342b14d9f4117bf6ae0e2ff0, with the resulting matrix named separately.
def elim (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p c : Fin n) (U : Fin n → Bool) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun r j => if U r = false ∧ r ≠ p ∧ M r c = 1 then M r j + M p j else M r j

theorem elim_spec (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p c : Fin n) (U : Fin n → Bool)
    (hc : M p c = 1) (hp : U p = false) :
    (elim M p c U).det = M.det ∧
    elim M p c U p c = 1 ∧
    (∀ r, U r = false → r ≠ p → elim M p c U r c = 0) ∧
    (∀ j, (∀ r, U r = false → M r j = 0) → ∀ r, U r = false → elim M p c U r j = 0) := by
  let R := Finset.univ.filter (fun r : Fin n => U r = false ∧ r ≠ p ∧ M r c = 1)
  let B (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of (fun r j => if r ∈ S then M r j + M p j else M r j)
  have hdet (S : Finset (Fin n)) (hpS : p ∉ S) : (B S).det = M.det := by
    induction S using Finset.induction_on with
    | empty =>
      have heq : B ∅ = M := by ext r j; simp [B]
      rw [heq]
    | insert r S hr ih =>
      have hpr : p ≠ r := fun h => hpS (Finset.mem_insert.mpr (Or.inl h))
      have hpOld : p ∉ S := fun h => hpS (Finset.mem_insert.mpr (Or.inr h))
      have heq : B (insert r S) = (B S).updateRow r ((B S) r + (B S) p) := by
        ext u j
        by_cases hu : u = r
        · subst u
          simp [B, hr, hpOld, Matrix.updateRow_self]
        · simp [B, hu, Matrix.updateRow_ne]
      rw [heq, Matrix.det_updateRow_add_self _ hpr.symm, ih hpOld]
  have hpR : p ∉ R := by simp [R]
  have hRows : elim M p c U = B R := by
    ext r j
    simp [elim, B, R]
  rw [hRows]
  refine ⟨hdet R hpR, by simpa [B, hpR] using hc, ?_, ?_⟩
  · intro r hr hrp
    have choices : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases choices (M r c) with hzero | hone
    · simp [B, R, hzero]
    · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
      simp [B, R, hr, hrp, hone, hc, hsum]
  · intro j hz r hr
    simp [B, hz r hr, hz p hp]

theorem det_failed (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n)
    (p : Fin n → Fin n) (U : Fin n → Bool)
    (hused : ∀ r, U r = true ↔ ∃ j : Fin n, j < i ∧ p j = r)
    (hz : ∀ r j, U r = false → j ≤ i → M r j = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices hprod : (∏ j : Fin n, M (σ j) j) = 0 by rw [hprod, smul_zero]
  by_contra hn
  have hsub : (Finset.Iic i).image (fun j => σ j) ⊆ (Finset.Iio i).image p := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hu : U (σ j) = true := by
      cases he : U (σ j) with
      | false =>
        exact (hn (Finset.prod_eq_zero (Finset.mem_univ j)
          (hz (σ j) j he (Finset.mem_Iic.mp hj)))).elim
      | true => rfl
    obtain ⟨k, hk, hpk⟩ := (hused (σ j)).mp hu
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr hk, hpk⟩
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_image_le : ((Finset.Iio i).image p).card ≤ (Finset.Iio i).card)
  rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Iio] at hcard
  omega

theorem det_success (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p : Fin n → Fin n)
    (hinj : Function.Injective p) (hdiag : ∀ j, M (p j) j = 1)
    (hz : ∀ j k, j < k → M (p k) j = 0) : M.det ≠ 0 := by
  classical
  let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  have htri : (M.submatrix σ id).IsUpperTriangular := by
    intro k j hjk
    exact hz j k hjk
  have hdet : (M.submatrix σ id).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    change (∏ j : Fin n, M (p j) j) = 1
    simp only [hdiag, Finset.prod_const_one]
  intro hzero
  rw [Matrix.det_permute, hzero, mul_zero] at hdet
  exact zero_ne_one hdet

private def processed {n : ℕ} (i : ℕ) (j : Fin n) : Bool := decide (j.val < i)

private lemma col_prefix {n i : ℕ} (j : Fin n) :
    col (processed i) j = true ↔ j.val = i := by
  simp only [col, processed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h, h'⟩
    by_contra hne
    have hi : i < j.val := by omega
    exact h' ⟨⟨i, hi.trans j.isLt⟩, hi, Nat.lt_irrefl i⟩
  · rintro h
    refine ⟨by omega, ?_⟩
    rintro ⟨q, hq, hq'⟩
    have : q.val < j.val := hq
    omega

private lemma nextC_prefix {n i : ℕ} :
    nextC (processed (n := n) i) = processed (i + 1) := by
  funext j
  rw [Bool.eq_iff_iff]
  simp only [nextC, Bool.or_eq_true, col_prefix, processed, decide_eq_true_eq]
  omega

private lemma eligible_prefix {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (c r : Fin n) (hc : c.val = i) :
    eligible A (processed i) U r = true ↔ U r = false ∧ A r c = true := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, col_prefix]
  constructor
  · rintro ⟨hr, j, hj, hA⟩
    have h : j = c := Fin.ext (hj.trans hc.symm)
    exact ⟨hr, h ▸ hA⟩
  · rintro ⟨hr, hA⟩
    exact ⟨hr, c, hc, hA⟩

private lemma pivot_iff {n : ℕ} (A : Fin n → Fin n → Bool) (C U : Fin n → Bool) (r : Fin n) :
    pivot A C U r = true ↔ eligible A C U r = true ∧
      ¬ ∃ q : Fin n, q < r ∧ eligible A C U q = true := by
  simp only [pivot, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

private lemma pivot_choice {n : ℕ} (A : Fin n → Fin n → Bool) (C U : Fin n → Bool)
    (h : ∃ r : Fin n, eligible A C U r = true) :
    ∃ p : Fin n, eligible A C U p = true ∧ ∀ r : Fin n, pivot A C U r = true ↔ r = p := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun r => eligible A C U r = true
  have mem (r : Fin n) : r ∈ S ↔ eligible A C U r = true := by simp [S]
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, (mem r).mpr hr⟩
  let p := S.min' hS
  have hp : p ∈ S := Finset.min'_mem S hS
  have hmin (r : Fin n) (hr : eligible A C U r = true) : p ≤ r :=
    Finset.min'_le S r ((mem r).mpr hr)
  refine ⟨p, (mem p).mp hp, fun r => ?_⟩
  rw [pivot_iff]
  constructor
  · rintro ⟨hr, hnone⟩
    have hle := hmin r hr
    apply le_antisymm _ hle
    apply le_of_not_gt
    intro hlt
    exact hnone ⟨p, hlt, (mem p).mp hp⟩
  · rintro rfl
    refine ⟨(mem p).mp hp, ?_⟩
    rintro ⟨q, hqp, hq⟩
    exact (not_lt_of_ge (hmin q hq)) hqp

private lemma fail_at {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (c : Fin n) (hc : c.val = i) :
    fail A (processed i) U = true ↔ ¬ ∃ r : Fin n, eligible A (processed i) U r = true := by
  have h : ∃ j : Fin n, col (processed i) j = true := ⟨c, (col_prefix c).mpr hc⟩
  simp [fail, h]

private lemma fail_past {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (hi : n ≤ i) : fail A (processed i) U = false := by
  have h : ¬ ∃ j : Fin n, col (processed i) j = true := by
    rintro ⟨j, hj⟩
    have hji := (col_prefix j).mp hj
    have hn := j.isLt
    omega
  simp [fail, h]

private def bval (b : Bool) : ZMod 2 := if b then 1 else 0

private def mat {n : ℕ} (A : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun r j => bval (A r j)

private lemma bval_zero (b : Bool) : bval b = 0 ↔ b = false := by cases b <;> simp [bval]
private lemma bval_one (b : Bool) : bval b = 1 ↔ b = true := by cases b <;> simp [bval]
private lemma bval_xor (a b : Bool) : bval (Bool.xor a b) = bval a + bval b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  cases a <;> cases b <;> simp [bval, Bool.xor, h]

private lemma nextA_used {n : ℕ} (A : Fin n → Fin n → Bool) (C U : Fin n → Bool)
    (r j : Fin n) (hr : U r = true) : nextA A C U r j = A r j := by
  have he : eligible A C U r = false := by simp [eligible, hr]
  simp [nextA, he]

private lemma nextA_matrix {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (c p : Fin n) (hc : c.val = i)
    (hp : ∀ r : Fin n, pivot A (processed i) U r = true ↔ r = p) :
    mat (nextA A (processed i) U) = elim (mat A) p c U := by
  ext r j
  have e : (decide (∃ q : Fin n, pivot A (processed i) U q = true ∧ A q j = true) : Bool) = A p j := by
    rw [Bool.eq_iff_iff]
    simp [hp]
  have hchange : (eligible A (processed i) U r && !(pivot A (processed i) U r)) = true ↔
      U r = false ∧ r ≠ p ∧ A r c = true := by
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hp, eligible_prefix A U c r hc]
    tauto
  change bval (nextA A (processed i) U r j) =
    (if U r = false ∧ r ≠ p ∧ bval (A r c) = 1 then bval (A r j) + bval (A p j) else bval (A r j))
  rw [nextA, e]
  simp only [bval_one]
  by_cases h : U r = false ∧ r ≠ p ∧ A r c = true
  · have h' := hchange.mpr h
    simp [h, h', bval_xor]
  · have h' := Bool.eq_false_iff.mpr (mt hchange.mp h)
    simp [h, h']

private def Good {n : ℕ} (i : ℕ) (A : Fin n → Fin n → Bool) (U : Fin n → Bool) : Prop :=
  ∃ p : Fin n → Fin n,
    (∀ j k : Fin n, j.val < i → k.val < i → p j = p k → j = k) ∧
    (∀ r : Fin n, U r = true ↔ ∃ j : Fin n, j.val < i ∧ p j = r) ∧
    (∀ j : Fin n, j.val < i → A (p j) j = true) ∧
    (∀ j k : Fin n, j < k → k.val < i → A (p k) j = false) ∧
    (∀ r j : Fin n, U r = false → j.val < i → A r j = false)

private lemma good_zero {n : ℕ} (A : Fin n → Fin n → Bool) : Good 0 A (fun _ => false) := by
  refine ⟨id, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k hj
    omega
  · intro r
    simp
  · intro j hj
    omega
  · intro j k hj hk
    omega
  · intro r j hr hj
    omega

private lemma good_step {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (c q : Fin n) (hc : c.val = i) (hq : eligible A (processed i) U q = true)
    (hchoice : ∀ r : Fin n, pivot A (processed i) U r = true ↔ r = q)
    (h : Good i A U) :
    let B := nextA A (processed i) U
    (mat B).det = (mat A).det ∧ Good (i + 1) B (nextU A (processed i) U) := by
  rcases h with ⟨p, hinj, hused, hdiag, htri, hzero⟩
  obtain ⟨hqU, hqc⟩ := (eligible_prefix A U c q hc).mp hq
  have he := nextA_matrix A U c q hc hchoice
  obtain ⟨hdet, hqdiag, hnew, hkeep⟩ :=
    elim_spec (mat A) q c U ((bval_one _).mpr hqc) hqU
  rw [← he] at hdet hqdiag hnew hkeep
  dsimp only
  refine ⟨hdet, ?_⟩
  let p' (j : Fin n) := if j = c then q else p j
  have p_c : p' c = q := by simp [p']
  have old (j : Fin n) (hj : j.val < i) : p' j = p j := by
    have hne : j ≠ c := by
      intro h
      subst j
      omega
    simp [p', hne]
  have old_used (j : Fin n) (hj : j.val < i) : U (p j) = true :=
    (hused _).mpr ⟨j, hj, rfl⟩
  have used_new (r : Fin n) : nextU A (processed i) U r = true ↔ U r = true ∨ r = q := by
    simp only [nextU, Bool.or_eq_true, hchoice]
  have coll (j : Fin n) (hj : j.val < i + 1) (hnj : ¬ j.val < i) : j = c :=
    Fin.ext (by omega)
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · intro j k hj hk e
    by_cases hji : j.val < i
    · by_cases hki : k.val < i
      · exact hinj j k hji hki (by simpa only [old j hji, old k hki] using e)
      · rw [coll k hk hki, p_c, old j hji] at e
        have ht : U q = true := e ▸ old_used j hji
        simp [hqU] at ht
    · by_cases hki : k.val < i
      · rw [coll j hj hji, p_c, old k hki] at e
        have ht : U q = true := e.symm ▸ old_used k hki
        simp [hqU] at ht
      · exact (coll j hj hji).trans (coll k hk hki).symm
  · intro r
    rw [used_new, hused]
    constructor
    · rintro (⟨j, hj, e⟩ | rfl)
      · exact ⟨j, by omega, (old j hj).trans e⟩
      · exact ⟨c, by omega, p_c⟩
    · rintro ⟨j, hj, e⟩
      by_cases hji : j.val < i
      · exact Or.inl ⟨j, hji, (old j hji).symm.trans e⟩
      · rw [coll j hj hji, p_c] at e
        exact Or.inr e.symm
  · intro j hj
    by_cases hji : j.val < i
    · rw [old j hji, nextA_used A _ U _ _ (old_used j hji)]
      exact hdiag j hji
    · rw [coll j hj hji, p_c]
      exact (bval_one _).mp hqdiag
  · intro j k hj hki
    by_cases hki' : k.val < i
    · rw [old k hki', nextA_used A _ U _ _ (old_used k hki')]
      exact htri j k hj hki'
    · have hj' : j.val < i := by
        have ht : j.val < k.val := hj
        omega
      rw [coll k hki hki', p_c]
      exact (bval_zero _).mp (hkeep j (fun r hr => (bval_zero _).mpr (hzero r j hr hj')) q hqU)
  · intro r j hr hj
    have h' : ¬ (U r = true ∨ r = q) := fun hh => by
      have hT := (used_new r).mpr hh
      simp [hr] at hT
    have hU : U r = false := Bool.eq_false_iff.mpr fun hT => h' (Or.inl hT)
    have hrq : r ≠ q := fun e => h' (Or.inr e)
    by_cases hji : j.val < i
    · exact (bval_zero _).mp (hkeep j (fun t ht => (bval_zero _).mpr (hzero t j ht hji)) r hU)
    · rw [coll j hj hji]
      exact (bval_zero _).mp (hnew r hU hrq)

private lemma good_fail {n i : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (c : Fin n) (hc : c.val = i) (h : Good i A U)
    (hno : ¬ ∃ r : Fin n, eligible A (processed i) U r = true) : (mat A).det = 0 := by
  obtain ⟨p, _, hU, _, _, hz⟩ := h
  apply det_failed (mat A) c p U
  · simpa only [Fin.lt_def, hc] using hU
  · intro r j hr hj
    apply (bval_zero _).mpr
    have hji : j.val ≤ i := (show j.val ≤ c.val from hj).trans_eq hc
    by_cases hj' : j.val < i
    · exact hz r j hr hj'
    · have h : j = c := Fin.ext (by omega)
      subst j
      apply Bool.eq_false_iff.mpr
      intro he
      exact hno ⟨r, (eligible_prefix A U c r hc).mpr ⟨hr, he⟩⟩

private lemma good_succeed {n : ℕ} (A : Fin n → Fin n → Bool) (U : Fin n → Bool)
    (h : Good n A U) : (mat A).det ≠ 0 := by
  obtain ⟨p, hinj, _, hd, ht, _⟩ := h
  apply det_success (mat A) p
  · intro j k e
    exact hinj j k j.isLt k.isLt e
  · intro j
    exact (bval_one _).mpr (hd j j.isLt)
  · intro j k hlt
    exact (bval_zero _).mpr (ht j k hlt k.isLt)
private abbrev ElimState (n : ℕ) := (Fin n → Fin n → Bool) × (Fin n → Bool) × Bool

private def step {n : ℕ} (i : ℕ) (s : ElimState n) : ElimState n :=
  (nextA s.1 (processed i) s.2.1, nextU s.1 (processed i) s.2.1,
    s.2.2 || fail s.1 (processed i) s.2.1)

private def alg {n : ℕ} (A₀ : Fin n → Fin n → Bool) : ℕ → ElimState n
  | 0 => (A₀, fun _ => false, false)
  | i + 1 => step i (alg A₀ i)

private lemma alg_inv {n : ℕ} (A₀ : Fin n → Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    let s := alg A₀ k
    (s.2.2 = true ∧ (mat A₀).det = 0) ∨
      (s.2.2 = false ∧ (mat s.1).det = (mat A₀).det ∧ Good k s.1 s.2.1) := by
  dsimp only
  induction k with
  | zero => exact Or.inr ⟨rfl, rfl, good_zero A₀⟩
  | succ i ih =>
    let s := alg A₀ i
    let c : Fin n := ⟨i, by omega⟩
    change ((step i s).2.2 = true ∧ (mat A₀).det = 0) ∨
      ((step i s).2.2 = false ∧ (mat (step i s).1).det = (mat A₀).det ∧
        Good (i + 1) (step i s).1 (step i s).2.1)
    rcases ih (by omega) with ⟨hF, hz⟩ | ⟨hF, hdet, hgood⟩
    · change s.2.2 = true at hF
      exact Or.inl ⟨by simp [step, hF], hz⟩
    · change s.2.2 = false at hF
      change (mat s.1).det = (mat A₀).det at hdet
      change Good i s.1 s.2.1 at hgood
      by_cases he : ∃ r : Fin n, eligible s.1 (processed i) s.2.1 r = true
      · obtain ⟨q, hq, hchoice⟩ := pivot_choice s.1 (processed i) s.2.1 he
        obtain ⟨hd, hg⟩ := good_step s.1 s.2.1 c q rfl hq hchoice hgood
        have hfail : fail s.1 (processed i) s.2.1 = false :=
          Bool.eq_false_iff.mpr fun ht => ((fail_at s.1 s.2.1 c rfl).mp ht) he
        exact Or.inr ⟨by simp [step, hF, hfail], hd.trans hdet, hg⟩
      · have hfail : fail s.1 (processed i) s.2.1 = true :=
          (fail_at s.1 s.2.1 c rfl).mpr he
        have hzero := good_fail s.1 s.2.1 c rfl hgood he
        exact Or.inl ⟨by simp [step, hfail], hdet.symm.trans hzero⟩

private lemma alg_flag {n : ℕ} (A₀ : Fin n → Fin n → Bool) :
    (alg A₀ n).2.2 = true ↔ (mat A₀).det = 0 := by
  rcases alg_inv A₀ n le_rfl with ⟨hF, hz⟩ | ⟨hF, hdet, hgood⟩
  · simp [hF, hz]
  · have hnz : (mat A₀).det ≠ 0 := fun hz =>
      good_succeed _ _ hgood (hdet.trans hz)
    simp [hF, hnz]

private lemma alg_tail_flag {n : ℕ} (A₀ : Fin n → Fin n → Bool) (k : ℕ) :
    (alg A₀ (n + k)).2.2 = (alg A₀ n).2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := alg A₀ (n + k)
    change (step (n + k) s).2.2 = (alg A₀ n).2.2
    have h := fail_past s.1 s.2.1 (i := n + k) (by omega)
    change (s.2.2 || fail s.1 (processed (n + k)) s.2.1) = _
    rw [h, Bool.or_false]
    exact ih

private def graph (n m : ℕ) (r j : Fin n) : Bool := adj m r.val j.val

private def rounds (n m : ℕ) : ℕ → List Nat
  | 0 => rules.map (fun _ => 0)
  | k + 1 => UniformTemplate.round n 2 m rules (rounds n m k)

private lemma iter_rounds (n m k i : ℕ) :
    iter n 2 m rules k (rounds n m i) = rounds n m (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change iter n 2 m rules k (rounds n m (i + 1)) = _
    rw [ih]
    congr 1
    omega

private lemma rounds_regs {n : ℕ} (hn : 0 < n) (m k : ℕ) :
    let s := alg (graph n m) k
    let t := rounds n m k
    let started : Bool := decide (0 < k)
    getRel t 41 = pack n hn (fun r j => started && s.1 r j) ∧
    getRel t 42 = pack n hn (fun _ j => processed k j) ∧
    getRel t 43 = pack n hn (fun r _ => s.2.1 r) ∧
    getRel t 48 = pack n hn (fun _ _ => started) ∧
    getRel t 49 = pack n hn (fun _ _ => s.2.2) := by
  dsimp only
  induction k with
  | zero =>
    simp only [rounds, alg, processed, Nat.not_lt_zero, lt_irrefl, decide_false,
      Bool.false_and, pack_false]
    decide
  | succ k ih =>
    let s := alg (graph n m) k
    let t := rounds n m k
    let start : Bool := decide (0 < k)
    obtain ⟨h41, h42, h43, h48, h49⟩ := ih
    have h := round_registers hn m t (fun r j => start && s.1 r j) (processed k) s.2.1
      start s.2.2 h41 h42 h43 h48 h49
    dsimp only at h
    have hbase : (fun r j => (start && (start && s.1 r j)) || (!start && adj m r.val j.val)) = s.1 := by
      funext r j
      cases k with
      | zero => rfl
      | succ k => simp [start]
    rw [hbase, nextC_prefix] at h
    simpa only [rounds, alg, step, Nat.zero_lt_succ, decide_true, Bool.true_and] using h

lemma answer_spec (n m : ℕ) (hn : 0 < n) :
    UniformTemplate.answer n 2 m rules = true ↔ (mat (graph n m)).det = 0 := by
  let k := rules.length * n ^ 2
  have hkn : n ≤ k := by
    change n ≤ 49 * n ^ 2
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ ≤ 49 * n ^ 2 := by rw [pow_two]; omega
  have hit : iter n 2 m rules k (rules.map fun _ => 0) = rounds n m k := by
    simpa only [rounds, Nat.zero_add] using iter_rounds n m k 0
  have hf := (rounds_regs hn m k).2.2.2.2
  have htail := alg_tail_flag (graph n m) (k - n)
  have hk : n + (k - n) = k := by omega
  rw [hk] at htail
  have hlen : rules.length = 49 := rfl
  change (getRel (iter n 2 m rules k (rules.map fun _ => 0)) rules.length == _ ) = true ↔ _
  rw [hit, hlen, hf, pack_const_answer, htail]
  exact alg_flag (graph n m)
end PEqualNP.Outside.L_lib_7448_aux

open PEqualNP.UniformTemplate

theorem PEqualNP.Outside.L_lib_7448 :
  let T : List PEqualNP.UniformTemplate.Rule :=
    [PEqualNP.UniformTemplate.Rule.prev 48, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 49, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 10 9, PEqualNP.UniformTemplate.Rule.or 11 12, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 7 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.not 19, PEqualNP.UniformTemplate.Rule.and 16 20, PEqualNP.UniformTemplate.Rule.and 21 13, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 24 23, PEqualNP.UniformTemplate.Rule.and 6 25, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 25 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.and 25 32, PEqualNP.UniformTemplate.Rule.and 31 13, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 33 35, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 13 37, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 39 36, PEqualNP.UniformTemplate.Rule.or 38 40, PEqualNP.UniformTemplate.Rule.or 3 21, PEqualNP.UniformTemplate.Rule.or 4 31, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 45, PEqualNP.UniformTemplate.Rule.and 44 46, PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.or 5 47]
  (PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
    ∀ n m : ℕ, 1 ≤ n →
      (PEqualNP.UniformTemplate.answer n 2 m T = true ↔
        (Matrix.of (fun u v : Fin n =>
          if PEqualNP.UniformTemplate.adj m u.val v.val = true then (1 : ZMod 2) else (0 : ZMod 2))).det = (0 : ZMod 2)))
    := by
  change WellFormed 2 true PEqualNP.Outside.L_lib_7448_aux.rules = true ∧ _
  refine ⟨by decide, ?_⟩
  intro n m hn
  exact PEqualNP.Outside.L_lib_7448_aux.answer_spec n m hn
