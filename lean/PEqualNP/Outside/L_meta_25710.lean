import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25710_aux

open PEqualNP.CircuitLowerBounds

/-! ## Section 1: Bitwise primitives, `AgreeOn`, and `AgreeExcept` -/

private def foldOr (g : Nat → Bool) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc cell => acc ||| ((g cell).toNat <<< cell)) 0

private lemma foldOr_spec (g : Nat → Bool) (n : Nat) :
    foldOr g n < 2 ^ n ∧ ∀ j : Nat, (foldOr g n).testBit j = if j < n then g j else false := by
  induction n with
  | zero =>
    exact ⟨by simp [foldOr], fun j => by simp [foldOr]⟩
  | succ n ih =>
    have hstep : foldOr g (n + 1) = foldOr g n ||| ((g n).toNat <<< n) := by
      unfold foldOr
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep]
    refine ⟨?_, ?_⟩
    · apply Nat.or_lt_two_pow
      · exact lt_trans ih.1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
      · cases g n
        · simp
        · simp [Nat.shiftLeft_eq, Nat.pow_succ']
    · intro j
      rw [Nat.testBit_or, ih.2 j, Nat.testBit_shiftLeft]
      by_cases hjn : j < n
      · have hjle : ¬ (n ≤ j) := by omega
        have hjlt : j < n + 1 := by omega
        simp [hjn, hjle, hjlt]
      · by_cases hjeq : j = n
        · subst hjeq
          cases g j <;> simp
        · have hjlt : ¬ (j < n + 1) := by omega
          cases g n <;> simp [hjn, hjlt]
          · cases h : j - n with
            | zero => omega
            | succ r => simp [Nat.testBit_succ]

private lemma sum_testBit_two_pow (n x : Nat) (hx : x < 2 ^ n) :
    (∑ i : Fin n, (x.testBit i.val).toNat * 2 ^ i.val) = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlo : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.two_pow_pos n)
    have hsum_lo : (∑ i : Fin n, (x.testBit i.val).toNat * 2 ^ i.val) = x % 2 ^ n := by
      have h1 := ih (x % 2 ^ n) hlo
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    change (∑ i : Fin n, (x.testBit i.val).toNat * 2 ^ i.val) + (x.testBit n).toNat * 2 ^ n = x
    rw [hsum_lo]
    have hdiv : x / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
      simpa [Nat.pow_succ'] using hx
    have htop : (x.testBit n).toNat = x / 2 ^ n := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hq : x / 2 ^ n with
      | zero => simp
      | succ d =>
        have hd0 : d = 0 := by omega
        subst hd0; simp
    rw [htop]
    have hdm := Nat.mod_add_div x (2 ^ n)
    rw [mul_comm]
    omega

private def rotK (k offset x : Nat) : Nat :=
  ((x <<< (offset % k)) ||| (x >>> (k - offset % k))) % 2 ^ k

private def mixK (k gap value : Nat) : Nat :=
  value ^^^ rotK k gap value ^^^ rotK k (k - gap) value

private def chiK (k word : Nat) : Nat :=
  (List.range k).foldl (fun acc site =>
    acc ||| ((xor (word.testBit site)
      (!(word.testBit ((site + 1) % k)) && word.testBit ((site + 2) % k))).toNat <<< site)) 0

private def stepK (k r : Nat) (constants : Nat → Fin (2 ^ k)) (col : Bool) (raw prev t : Nat) : Nat :=
  chiK k (mixK k (if col then 2 else 1) prev) ^^^
    rotK k (if col then 3 * t + 1 else 2 * (t - 1)) raw ^^^
    (constants (if col then r + t else t)).val

private def stateAt (k r : Nat) (c : Nat → Fin (2 ^ k)) (side : Bool) (key name t : Nat) : Nat :=
  (List.range t).foldl (fun v tick => stepK k r c side key v (tick + 1))
    (rotK k (if side then 3 else 1) key ^^^ name)

private lemma rotK_lt (k offset x : Nat) : rotK k offset x < 2 ^ k :=
  Nat.mod_lt _ (Nat.two_pow_pos k)

private lemma mixK_lt {k : Nat} (gap value : Nat) (hv : value < 2 ^ k) : mixK k gap value < 2 ^ k :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv (rotK_lt k gap value)) (rotK_lt k (k - gap) value)

private lemma chiK_lt (k word : Nat) : chiK k word < 2 ^ k :=
  (foldOr_spec _ k).1

private lemma stepK_lt (k r : Nat) (c : Nat → Fin (2 ^ k)) (col : Bool) (raw prev t : Nat) :
    stepK k r c col raw prev t < 2 ^ k :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (chiK_lt k _) (rotK_lt k _ raw)) (c _).isLt

private lemma stateAt_lt {k r : Nat} (c : Nat → Fin (2 ^ k)) (side : Bool)
    (key name : Nat) (hname : name < 2 ^ k) (t : Nat) :
    stateAt k r c side key name t < 2 ^ k := by
  induction t with
  | zero =>
    unfold stateAt
    simpa using Nat.xor_lt_two_pow (rotK_lt k _ key) hname
  | succ t _ =>
    have hs : stateAt k r c side key name (t + 1) =
        stepK k r c side key (stateAt k r c side key name t) (t + 1) := by
      unfold stateAt
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hs]
    exact stepK_lt k r c side key _ _

private lemma stateAt_zero (k r : Nat) (c : Nat → Fin (2 ^ k)) (side : Bool) (key name : Nat) :
    stateAt k r c side key name 0 = rotK k (if side then 3 else 1) key ^^^ name := rfl

private lemma stateAt_succ (k r : Nat) (c : Nat → Fin (2 ^ k)) (side : Bool) (key name t : Nat) :
    stateAt k r c side key name (t + 1) =
      stepK k r c side key (stateAt k r c side key name t) (t + 1) := by
  unfold stateAt
  rw [List.range_succ, List.foldl_append]
  rfl

private lemma stateAt_r_eq {k r : Nat} (hr : 0 < r) (c : Nat → Fin (2 ^ k)) (side : Bool) (key name : Nat) :
    stateAt k r c side key name r =
      stepK k r c side key (stateAt k r c side key name (r - 1)) r := by
  unfold stateAt
  have hrange : List.range r = List.range (r - 1) ++ [r - 1] := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    exact List.range_succ
  rw [hrange, List.foldl_append]
  dsimp only [List.foldl]
  rw [show r - 1 + 1 = r by omega]

private lemma testBit_rotK {k : Nat} (hk : 0 < k) (s word : Nat) (hw : word < 2 ^ k) (pos : Nat) :
    (rotK k s word).testBit (pos % k) = word.testBit ((pos + (k - s % k)) % k) := by
  unfold rotK
  have hp : pos % k < k := Nat.mod_lt pos hk
  have hr : s % k < k := Nat.mod_lt s hk
  rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hmod_eq : (pos + (k - s % k)) % k = (pos % k + (k - s % k)) % k := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  rw [hmod_eq]
  by_cases hle : s % k ≤ pos % k
  · have hge : k ≤ k - s % k + pos % k := by omega
    have hhi : word.testBit (k - s % k + pos % k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hge))
    rw [hhi, Bool.or_false, decide_eq_true hle, Bool.true_and]
    congr 1
    have : pos % k + (k - s % k) = (pos % k - s % k) + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : pos % k - s % k < k)]
  · rw [decide_eq_false hle, Bool.false_and, Bool.false_or]
    congr 1
    have h1 : k - s % k + pos % k = pos % k + (k - s % k) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : pos % k + (k - s % k) < k)]

private lemma testBit_chiK {k : Nat} (hk : 0 < k) (word pos : Nat) :
    (chiK k word).testBit (pos % k) =
      xor (word.testBit (pos % k))
        (!(word.testBit ((pos + 1) % k)) && word.testBit ((pos + 2) % k)) := by
  change (foldOr _ k).testBit (pos % k) = _
  have hp : pos % k < k := Nat.mod_lt pos hk
  rw [(foldOr_spec _ k).2 (pos % k)]
  simp only [hp, ↓reduceIte]
  have h1 : (pos % k + 1) % k = (pos + 1) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (pos % k + 2) % k = (pos + 2) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]

private lemma testBit_mixK {k gap : Nat} (hg0 : 0 < gap) (hgk : gap < k) (v : Nat)
    (hv : v < 2 ^ k) (pos : Nat) :
    (mixK k gap v).testBit (pos % k) =
      xor (xor (v.testBit (pos % k)) (v.testBit ((pos + (k - gap)) % k)))
        (v.testBit ((pos + gap) % k)) := by
  have hk : 0 < k := by omega
  unfold mixK
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_rotK hk gap v hv pos,
    testBit_rotK hk (k - gap) v hv pos]
  rw [Nat.mod_eq_of_lt hgk, Nat.mod_eq_of_lt (by omega : k - gap < k),
    show k - (k - gap) = gap by omega]

private def AgreeOn (k x y L B : Nat) : Prop :=
  ∀ j : Nat, L ≤ j → j < B → x.testBit (j % k) = y.testBit (j % k)

private def AgreeExcept (k x y L B : Nat) : Prop :=
  AgreeOn k x y (L + 1) B ∧ x.testBit (L % k) = !(y.testBit (L % k))

private lemma agreeOn_mono {k x y L B L' B' : Nat} (hL : L ≤ L') (hB : B' ≤ B)
    (h : AgreeOn k x y L B) : AgreeOn k x y L' B' :=
  fun j hj1 hj2 => h j (le_trans hL hj1) (lt_of_lt_of_le hj2 hB)

private lemma agreeOn_symm {k x y L B : Nat} (h : AgreeOn k x y L B) : AgreeOn k y x L B :=
  fun j h1 h2 => (h j h1 h2).symm

private lemma agreeOn_trans {k x y z L B : Nat} (h1 : AgreeOn k x y L B) (h2 : AgreeOn k y z L B) :
    AgreeOn k x z L B :=
  fun j hj1 hj2 => (h1 j hj1 hj2).trans (h2 j hj1 hj2)

private lemma agreeExcept_mono_right {k x y L B B' : Nat} (hB : B' ≤ B)
    (h : AgreeExcept k x y L B) : AgreeExcept k x y L B' :=
  ⟨agreeOn_mono le_rfl hB h.1, h.2⟩

private lemma agreeExcept_to_agreeOn {k x y L B L' B' : Nat} (hL : L + 1 ≤ L') (hB : B' ≤ B)
    (h : AgreeExcept k x y L B) : AgreeOn k x y L' B' :=
  agreeOn_mono hL hB h.1

private lemma agreeOn_extend_left {k x y L B : Nat}
    (h : AgreeOn k x y (L + 1) B) (hL : x.testBit (L % k) = y.testBit (L % k)) :
    AgreeOn k x y L B := by
  intro j hj1 hj2
  by_cases heq : j = L
  · subst heq; exact hL
  · exact h j (by omega) hj2

private lemma agreeOn_xor {k a1 a2 b1 b2 L B : Nat}
    (ha : AgreeOn k a1 a2 L B) (hb : AgreeOn k b1 b2 L B) :
    AgreeOn k (a1 ^^^ b1) (a2 ^^^ b2) L B := by
  intro j hj1 hj2
  rw [Nat.testBit_xor, Nat.testBit_xor, ha j hj1 hj2, hb j hj1 hj2]

private lemma agreeOn_xor_const {k a1 a2 c L B : Nat} (ha : AgreeOn k a1 a2 L B) :
    AgreeOn k (a1 ^^^ c) (a2 ^^^ c) L B := by
  intro j hj1 hj2
  rw [Nat.testBit_xor, Nat.testBit_xor, ha j hj1 hj2]

private lemma agreeExcept_xor_const {k a1 a2 c L B : Nat} (ha : AgreeExcept k a1 a2 L B) :
    AgreeExcept k (a1 ^^^ c) (a2 ^^^ c) L B := by
  refine ⟨agreeOn_xor_const ha.1, ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_xor, ha.2]
  cases a2.testBit (L % k) <;> cases c.testBit (L % k) <;> rfl

private lemma agreeExcept_xor_agreeOn {k a1 a2 b1 b2 L B : Nat} (hLB : L < B)
    (ha : AgreeExcept k a1 a2 L B) (hb : AgreeOn k b1 b2 L B) :
    AgreeExcept k (a1 ^^^ b1) (a2 ^^^ b2) L B := by
  refine ⟨agreeOn_xor ha.1 (agreeOn_mono (by omega) le_rfl hb), ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_xor, ha.2, hb L le_rfl hLB]
  cases a2.testBit (L % k) <;> cases b2.testBit (L % k) <;> rfl

private lemma agreeOn_xor_agreeExcept {k a1 a2 b1 b2 L B : Nat} (hLB : L < B)
    (ha : AgreeOn k a1 a2 L B) (hb : AgreeExcept k b1 b2 L B) :
    AgreeExcept k (a1 ^^^ b1) (a2 ^^^ b2) L B := by
  refine ⟨agreeOn_xor (agreeOn_mono (by omega) le_rfl ha) hb.1, ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_xor, ha L le_rfl hLB, hb.2]
  cases a2.testBit (L % k) <;> cases b2.testBit (L % k) <;> rfl

private lemma agreeExcept_xor_agreeExcept {k a1 a2 b1 b2 L B : Nat}
    (ha : AgreeExcept k a1 a2 L B) (hb : AgreeExcept k b1 b2 L B) :
    AgreeOn k (a1 ^^^ b1) (a2 ^^^ b2) L B := by
  apply agreeOn_extend_left (agreeOn_xor ha.1 hb.1)
  rw [Nat.testBit_xor, Nat.testBit_xor, ha.2, hb.2]
  cases a2.testBit (L % k) <;> cases b2.testBit (L % k) <;> rfl

private lemma agreeOn_rot {k s x y L B : Nat} (hk : 0 < k) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : AgreeOn k x y L B) :
    AgreeOn k (rotK k s x) (rotK k s y) (L + s % k) (B + s % k) := by
  intro j hj1 hj2
  rw [testBit_rotK hk s x hx j, testBit_rotK hk s y hy j]
  have hr : s % k < k := Nat.mod_lt s hk
  have hsub : (j + (k - s % k)) % k = (j - s % k) % k := by
    have h1 : j + (k - s % k) = (j - s % k) + k := by omega
    rw [h1, Nat.add_mod_right]
  rw [hsub]
  exact h (j - s % k) (by omega) (by omega)

private lemma agreeExcept_rot {k s x y L B : Nat} (hk : 0 < k) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : AgreeExcept k x y L B) :
    AgreeExcept k (rotK k s x) (rotK k s y) (L + s % k) (B + s % k) := by
  refine ⟨by have := agreeOn_rot (s := s) hk hx hy h.1; rwa [show L + 1 + s % k = L + s % k + 1 by omega] at this, ?_⟩
  rw [testBit_rotK hk s x hx (L + s % k), testBit_rotK hk s y hy (L + s % k)]
  have hr : s % k < k := Nat.mod_lt s hk
  have hsub : (L + s % k + (k - s % k)) % k = L % k := by
    rw [show L + s % k + (k - s % k) = L + k by omega, Nat.add_mod_right]
  rw [hsub]
  exact h.2

private lemma agreeOn_mix {k gap x y L B : Nat} (hg0 : 0 < gap) (hgk : gap < k)
    (hx : x < 2 ^ k) (hy : y < 2 ^ k) (h : AgreeOn k x y L B) :
    AgreeOn k (mixK k gap x) (mixK k gap y) (L + gap) (B - gap) := by
  intro j hj1 hj2
  rw [testBit_mixK hg0 hgk x hx j, testBit_mixK hg0 hgk y hy j]
  have hsub : (j + (k - gap)) % k = (j - gap) % k := by
    have h1 : j + (k - gap) = (j - gap) + k := by omega
    rw [h1, Nat.add_mod_right]
  rw [hsub, h j (by omega) (by omega), h (j - gap) (by omega) (by omega),
    h (j + gap) (by omega) (by omega)]

private lemma agreeExcept_mix1 {k x y L B : Nat} (hk : 2 ≤ k)
    (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hB : L + 3 ≤ B)
    (h : AgreeExcept k x y L B) :
    AgreeExcept k (mixK k 1 x) (mixK k 1 y) (L + 1) (B - 1) := by
  refine ⟨by
    have := agreeOn_mix (gap := 1) (by omega) (by omega) hx hy h.1
    rwa [show L + 1 + 1 = L + 1 + 1 from rfl] at this, ?_⟩
  rw [testBit_mixK (by omega) (by omega) x hx (L + 1),
    testBit_mixK (by omega) (by omega) y hy (L + 1)]
  have hsub : (L + 1 + (k - 1)) % k = L % k := by
    rw [show L + 1 + (k - 1) = L + k by omega, Nat.add_mod_right]
  rw [hsub, h.1 (L + 1) le_rfl (by omega), h.1 (L + 1 + 1) (by omega) (by omega), h.2]
  cases y.testBit ((L + 1) % k) <;> cases y.testBit (L % k) <;> cases y.testBit ((L + 1 + 1) % k) <;> rfl

private lemma agreeOn_chi {k x y L B : Nat} (hk : 0 < k) (h : AgreeOn k x y L B) :
    AgreeOn k (chiK k x) (chiK k y) L (B - 2) := by
  intro j hj1 hj2
  rw [testBit_chiK hk x j, testBit_chiK hk y j,
    h j (by omega) (by omega), h (j + 1) (by omega) (by omega), h (j + 2) (by omega) (by omega)]

private lemma agreeExcept_chi {k x y L B : Nat} (hk : 0 < k) (hB : L + 3 ≤ B)
    (h : AgreeExcept k x y L B) :
    AgreeExcept k (chiK k x) (chiK k y) L (B - 2) := by
  refine ⟨agreeOn_chi hk h.1, ?_⟩
  rw [testBit_chiK hk x L, testBit_chiK hk y L,
    h.1 (L + 1) le_rfl (by omega), h.1 (L + 2) (by omega) (by omega), h.2]
  cases y.testBit (L % k) <;> cases y.testBit ((L + 1) % k) <;> cases y.testBit ((L + 2) % k) <;> rfl

private lemma agreeOn_chi_guard {k x y L B : Nat} (hk : 0 < k) (h : AgreeOn k x y L B)
    (hB : 2 ≤ B) (hguard : x.testBit ((B - 1) % k) = true) :
    AgreeOn k (chiK k x) (chiK k y) L (B - 1) := by
  intro j hj1 hj2
  by_cases hlt : j < B - 2
  · exact agreeOn_chi hk h j hj1 hlt
  · have hjeq : j = B - 2 := by omega
    subst hjeq
    rw [testBit_chiK hk x (B - 2), testBit_chiK hk y (B - 2)]
    have h1 : B - 2 + 1 = B - 1 := by omega
    rw [h1, h (B - 2) hj1 (by omega), ← h (B - 1) (by omega) (by omega), hguard]
    simp

private lemma eq_of_agreeOn_full {k x y L B : Nat} (hk : 0 < k)
    (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hwidth : k ≤ B - L) (h : AgreeOn k x y L B) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · let d := (j + (k - L % k)) % k
    have hd_lt : d < k := Nat.mod_lt _ hk
    have hmod : (L + d) % k = j := by
      dsimp only [d]
      calc (L + (j + (k - L % k)) % k) % k
          = (L % k + (j + (k - L % k)) % k) % k := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (L % k + (j + (k - L % k))) % k := by
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        _ = j := by
          rw [show L % k + (j + (k - L % k)) = j + k by have := Nat.mod_lt L hk; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have heq := h (L + d) (by omega) (by omega)
    rw [hmod] at heq
    exact heq
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega : k ≤ j)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega : k ≤ j)))
    rw [h1, h2]

/-! ## Section 2: Guard history, pivot positions, and triangular history bijection -/

private def histStep (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (ref : Nat)
    (triple : Nat × Nat × Nat) (idx : Nat) : Nat × Nat × Nat :=
  let time := idx + 1
  let place := k - q + 3 * (r - time) + min (q - 1) triple.2.2
  let bit := (mixK k 1 triple.1).testBit ((place + 1) % k)
  let next := stepK k r sched false ref triple.1 time
  if time = 4 then (next, triple.2.1, triple.2.2)
  else (next, 2 * triple.2.1 + bit.toNat, triple.2.2 + bit.toNat)

private def histAt (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref : Nat) (t : Nat) :
    Nat × Nat × Nat :=
  (List.range t).foldl (histStep k r q sched ref) (rotK k 1 ref ^^^ rowVal, 0, 0)

private lemma histAt_succ (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t : Nat) :
    histAt k r q sched rowVal ref (t + 1) =
      histStep k r q sched ref (histAt k r q sched rowVal ref t) t := by
  unfold histAt
  rw [List.range_succ, List.foldl_append]
  rfl

private lemma histAt_fst (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t : Nat) :
    (histAt k r q sched rowVal ref t).1 = stateAt k r sched false ref rowVal t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histAt_succ, stateAt_succ]
    dsimp only [histStep]
    split_ifs <;> dsimp only <;> rw [ih]

private lemma histAt_cnt_le_add (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t1 t2 : Nat)
    (hle : t1 ≤ t2) :
    (histAt k r q sched rowVal ref t2).2.2 ≤ (histAt k r q sched rowVal ref t1).2.2 + (t2 - t1) := by
  have hbit_le : ∀ b : Bool, b.toNat ≤ 1 := by intro b; cases b <;> decide
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; simp
  | succ t2 ih =>
    by_cases heq : t1 = t2 + 1
    · subst heq; simp
    · have hprev := ih (by omega)
      rw [histAt_succ]
      dsimp only [histStep]
      split_ifs
      · dsimp only; omega
      · dsimp only
        exact le_trans (Nat.add_le_add hprev (hbit_le _)) (by omega)

private lemma histAt_cnt_mono (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t1 t2 : Nat)
    (hle : t1 ≤ t2) :
    (histAt k r q sched rowVal ref t1).2.2 ≤ (histAt k r q sched rowVal ref t2).2.2 := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact le_rfl
  | succ t2 ih =>
    by_cases heq : t1 = t2 + 1
    · subst heq; exact le_rfl
    · have hprev := ih (by omega)
      rw [histAt_succ]
      dsimp only [histStep]
      split_ifs <;> dsimp only <;> omega

private lemma histAt_code_lt (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t : Nat) :
    (histAt k r q sched rowVal ref t).2.1 < 2 ^ (if t < 4 then t else t - 1) := by
  induction t with
  | zero => simp [histAt]
  | succ t ih =>
    rw [histAt_succ]
    dsimp only [histStep]
    by_cases h4 : t + 1 = 4
    · have ht_eq : t = 3 := by omega
      subst ht_eq
      simp only [↓reduceIte] at ih ⊢
      exact ih
    · simp only [h4, ↓reduceIte]
      have hb : ((mixK k 1 (histAt k r q sched rowVal ref t).1).testBit
          ((k - q + 3 * (r - (t + 1)) + min (q - 1) (histAt k r q sched rowVal ref t).2.2 + 1) % k)).toNat ≤ 1 := by
        cases (mixK k 1 (histAt k r q sched rowVal ref t).1).testBit _ <;> decide
      by_cases hlt : t < 4
      · have hlt1 : t + 1 < 4 := by omega
        simp only [hlt, hlt1, ↓reduceIte] at ih ⊢
        rw [Nat.pow_succ']
        omega
      · have hlt1 : ¬ (t + 1 < 4) := by omega
        simp only [hlt, hlt1, ↓reduceIte] at ih ⊢
        have hsub : t + 1 - 1 = (t - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ']
        omega

private def weightOf (n code : Nat) : Nat :=
  ((List.range n).filter (fun jj => code.testBit jj)).length

private lemma weightOf_two_mul_add (n code : Nat) (b : Bool) :
    weightOf (n + 1) (2 * code + b.toNat) = weightOf n code + b.toNat := by
  unfold weightOf
  rw [List.range_succ_eq_map, List.filter_cons]
  have h0 : (2 * code + b.toNat).testBit 0 = b := by
    rw [Nat.testBit_zero]; cases b <;> simp
  have hsucc : ∀ j : Nat, (2 * code + b.toNat).testBit (j + 1) = code.testBit j := by
    intro j
    rw [Nat.testBit_succ]
    have hdiv : (2 * code + b.toNat) / 2 = code := by cases b <;> simp <;> omega
    rw [hdiv]
  have hmap : ((List.range n).map (· + 1)).filter (fun jj => (2 * code + b.toNat).testBit jj) =
      ((List.range n).filter (fun jj => code.testBit jj)).map (· + 1) := by
    rw [List.filter_map]
    have hf : ((fun jj => (2 * code + b.toNat).testBit jj) ∘ (· + 1)) = (fun jj => code.testBit jj) :=
      funext hsucc
    rw [hf]
  rw [h0, hmap]
  cases b <;> simp

private lemma histAt_weight (k r q : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal ref t : Nat) :
    weightOf (if t < 4 then t else t - 1) (histAt k r q sched rowVal ref t).2.1 =
      (histAt k r q sched rowVal ref t).2.2 := by
  induction t with
  | zero => simp [histAt, weightOf]
  | succ t ih =>
    rw [histAt_succ]
    dsimp only [histStep]
    by_cases ht3 : t + 1 = 4
    · have ht_eq : t = 3 := by omega
      subst ht_eq
      simp only [↓reduceIte] at ih ⊢
      exact ih
    · simp only [ht3, ↓reduceIte]
      by_cases htlt : t < 4
      · have ht1lt : t + 1 < 4 := by omega
        simp only [htlt, ht1lt, ↓reduceIte] at ih ⊢
        rw [weightOf_two_mul_add, ih]
      · have ht1ge : ¬ (t + 1 < 4) := by omega
        simp only [htlt, ht1ge, ↓reduceIte] at ih ⊢
        rw [show t + 1 - 1 = (t - 1) + 1 by omega, weightOf_two_mul_add, ih]

private def pivTime (s : Nat) : Nat :=
  if s < 3 then s + 1 else s + 2

private def pivShift (time : Nat) : Nat :=
  if time ≤ 3 then time + 1 else 2 * time - 3

private def pivAbs (k r q s cnt : Nat) : Nat :=
  (k - q + 3 * (r - pivTime s) + min (q - 1) cnt + 1) - pivShift (pivTime s)

private def pivRel (k r q s cnt : Nat) : Nat :=
  pivAbs k r q s cnt - (k - (2 * r - 2))

private def codeBit (tries code s : Nat) : Bool :=
  code.testBit (tries - 1 - s)

private def prefixOnes (tries code s : Nat) : Nat :=
  ((List.range s).filter (fun i => codeBit tries code i)).length

private lemma prefixOnes_zero (tries code : Nat) : prefixOnes tries code 0 = 0 := rfl

private lemma prefixOnes_succ (tries code s : Nat) :
    prefixOnes tries code (s + 1) = prefixOnes tries code s + (codeBit tries code s).toNat := by
  unfold prefixOnes
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : codeBit tries code s <;> simp [h]

private lemma prefixOnes_le (tries code s : Nat) : prefixOnes tries code s ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [prefixOnes_succ]
    cases codeBit tries code s <;> simp <;> omega

private lemma prefixOnes_mono {tries code s1 s2 : Nat} (hle : s1 ≤ s2) :
    prefixOnes tries code s1 ≤ prefixOnes tries code s2 := by
  induction s2 with
  | zero =>
    have : s1 = 0 := by omega
    subst this; exact le_rfl
  | succ s2 ih =>
    by_cases heq : s1 = s2 + 1
    · subst heq; exact le_rfl
    · have := ih (by omega)
      rw [prefixOnes_succ]; omega

private lemma prefixOnes_le_add {tries code s1 s2 : Nat} (hle : s1 ≤ s2) :
    prefixOnes tries code s2 ≤ prefixOnes tries code s1 + (s2 - s1) := by
  induction s2 with
  | zero =>
    have : s1 = 0 := by omega
    subst this; simp
  | succ s2 ih =>
    by_cases heq : s1 = s2 + 1
    · subst heq; simp
    · have := ih (by omega)
      rw [prefixOnes_succ]
      cases codeBit tries code s2 <;> simp <;> omega

private lemma prefixOnes_full (tries code : Nat) :
    prefixOnes tries code tries = weightOf tries code := by
  unfold prefixOnes weightOf codeBit
  have hlen : ∀ n (f : Nat → Bool),
      ((List.range n).filter (fun i => f (n - 1 - i))).length =
      ((List.range n).filter f).length := by
    intro n f
    have hrev : (List.range n).reverse = (List.range n).map (fun i => n - 1 - i) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [List.getElem_reverse]
    have h1 := congrArg (fun l => (l.filter f).length) hrev
    rw [List.filter_reverse, List.length_reverse, List.filter_map, List.length_map] at h1
    exact h1.symm
  exact hlen tries (fun j => code.testBit j)

private lemma pivRel_lt_and_anti {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (code : Nat) :
    (∀ s < ell - 1,
      k - (2 * r - 2) ≤ pivAbs k r q s (prefixOnes (ell - 1) code s) ∧
      pivRel k r q s (prefixOnes (ell - 1) code s) < 5 * r - 3 - q) ∧
    (∀ s1 s2, s1 < s2 → s2 < ell - 1 →
      pivRel k r q s2 (prefixOnes (ell - 1) code s2) <
        pivRel k r q s1 (prefixOnes (ell - 1) code s1)) := by
  constructor
  · intro s hs
    have hle := prefixOnes_le (ell - 1) code s
    dsimp only [pivRel, pivAbs, pivTime, pivShift]
    split_ifs <;> omega
  · intro s1 s2 h12 hs2
    have hmono := prefixOnes_mono (tries := ell - 1) (code := code) (by omega : s1 ≤ s2)
    have hadd := prefixOnes_le_add (tries := ell - 1) (code := code) (by omega : s1 ≤ s2)
    have hle1 := prefixOnes_le (ell - 1) code s1
    have hle2 := prefixOnes_le (ell - 1) code s2
    dsimp only [pivRel, pivAbs, pivTime, pivShift]
    split_ifs <;> omega

-- How stateAt responds to AgreeOn vs AgreeExcept on `ref`
private def histL (piv : Nat) : Nat → Nat
  | 0 => piv + 1
  | 1 => piv + 2
  | 2 => piv + 3
  | 3 => piv + 4
  | t => piv + 2 * t - 2

private lemma stateAt_agreeOn_ref {k r : Nat} (hk : 7 * r ≤ k)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (ref1 ref2 : Nat) (href1 : ref1 < 2 ^ k) (href2 : ref2 < 2 ^ k)
    (L B : Nat) (hL : L ≤ B) (t : Nat) (ht : t < r)
    (hagree : AgreeOn k ref1 ref2 L B) :
    AgreeOn k (stateAt k r sched false ref1 rowVal t)
      (stateAt k r sched false ref2 rowVal t)
      (histL L t) (B + 1 - 3 * t) := by
  have hk_pos : 0 < k := by omega
  induction t with
  | zero =>
    rw [stateAt_zero, stateAt_zero]
    dsimp only [histL]
    have hrot := agreeOn_rot (s := 1) hk_pos href1 href2 hagree
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hrot
    exact agreeOn_xor_const (agreeOn_mono le_rfl (by omega) hrot)
  | succ t ih =>
    have hprev := ih (by omega)
    have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
      (stateAt_lt sched false ref1 rowVal hrow t)
      (stateAt_lt sched false ref2 rowVal hrow t) hprev
    have hchi := agreeOn_chi hk_pos hmix
    have hL_step : histL L t + 1 ≤ histL L (t + 1) := by
      cases t with
      | zero => simp [histL]
      | succ t1 =>
        cases t1 with
        | zero => simp [histL]
        | succ t2 =>
          cases t2 with
          | zero => simp [histL]
          | succ t3 =>
            cases t3 with
            | zero => simp [histL]
            | succ t4 => simp [histL]; omega
    have hB_step : B + 1 - 3 * (t + 1) ≤ B + 1 - 3 * t - 1 - 2 := by omega
    have hchi_ag := agreeOn_mono hL_step hB_step hchi
    have hrot := agreeOn_rot (s := 2 * t) hk_pos href1 href2 hagree
    rw [Nat.mod_eq_of_lt (by omega : 2 * t < k)] at hrot
    have hrot_L : L + 2 * t ≤ histL L (t + 1) := by
      cases t with
      | zero => simp [histL]
      | succ t1 =>
        cases t1 with
        | zero => simp [histL]
        | succ t2 =>
          cases t2 with
          | zero => simp [histL]
          | succ t3 => simp [histL]; omega
    have hrot_B : B + 1 - 3 * (t + 1) ≤ B + 2 * t := by omega
    have hrot_ag := agreeOn_mono hrot_L hrot_B hrot
    rw [stateAt_succ, stateAt_succ]
    unfold stepK
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    exact agreeOn_xor_const (agreeOn_xor hchi_ag hrot_ag)

private lemma stateAt_agreeExcept_ref {k r : Nat} (hk : 7 * r ≤ k)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (ref1 ref2 : Nat) (href1 : ref1 < 2 ^ k) (href2 : ref2 < 2 ^ k)
    (piv : Nat)
    (hex : AgreeExcept k ref1 ref2 piv (k + piv)) :
    ∀ t < r,
      if t = 3 then
        AgreeOn k (stateAt k r sched false ref1 rowVal t)
          (stateAt k r sched false ref2 rowVal t) (piv + 4) (k + piv - 8)
      else
        AgreeExcept k (stateAt k r sched false ref1 rowVal t)
          (stateAt k r sched false ref2 rowVal t) (histL piv t) (k + piv + 1 - 3 * t) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hk_pos : 0 < k := by omega
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, Nat.sub_zero, histL]
    rw [stateAt_zero, stateAt_zero]
    have hrot := agreeExcept_rot (s := 1) hk_pos href1 href2 hex
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hrot
    exact agreeExcept_xor_const hrot
  | succ t ih =>
    intro ht
    have hk_pos : 0 < k := by omega
    have hk2 : 2 ≤ k := by omega
    have hprev := ih (by omega)
    rw [stateAt_succ, stateAt_succ]
    unfold stepK
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    have hrot := agreeExcept_rot (s := 2 * t) hk_pos href1 href2 hex
    rw [Nat.mod_eq_of_lt (by omega : 2 * t < k)] at hrot
    cases t with
    | zero =>
      simp only [Nat.reduceEqDiff, ↓reduceIte, OfNat.zero_ne_ofNat, mul_zero, Nat.sub_zero, add_zero,
        histL] at hprev hrot ⊢
      have hmix := agreeExcept_mix1 hk2 (stateAt_lt sched false ref1 rowVal hrow 0)
        (stateAt_lt sched false ref2 rowVal hrow 0) (by omega) hprev
      have hchi := agreeExcept_chi hk_pos (by omega) hmix
      have hchi' := agreeExcept_mono_right (B' := k + piv + 1 - 3) (by omega) hchi
      have hrot_ag := agreeExcept_to_agreeOn (L' := piv + 2) (B' := k + piv + 1 - 3)
        (by omega) (by omega) hrot
      exact agreeExcept_xor_const (agreeExcept_xor_agreeOn (by omega) hchi' hrot_ag)
    | succ t1 =>
      cases t1 with
      | zero =>
        simp only [Nat.reduceEqDiff, ↓reduceIte, histL] at hprev hrot ⊢
        have hmix := agreeExcept_mix1 hk2 (stateAt_lt sched false ref1 rowVal hrow 1)
          (stateAt_lt sched false ref2 rowVal hrow 1) (by omega) hprev
        have hchi := agreeExcept_chi hk_pos (by omega) hmix
        have hchi' := agreeExcept_mono_right (B' := k + piv + 1 - 6) (by omega) hchi
        have hrot_ag := agreeExcept_to_agreeOn (L' := piv + 3) (B' := k + piv + 1 - 6)
          (by omega) (by omega) hrot
        exact agreeExcept_xor_const (agreeExcept_xor_agreeOn (by omega) hchi' hrot_ag)
      | succ t2 =>
        cases t2 with
        | zero =>
          simp only [Nat.reduceEqDiff, ↓reduceIte, histL] at hprev hrot ⊢
          have hmix := agreeExcept_mix1 hk2 (stateAt_lt sched false ref1 rowVal hrow 2)
            (stateAt_lt sched false ref2 rowVal hrow 2) (by omega) hprev
          have hchi := agreeExcept_chi hk_pos (by omega) hmix
          have hchi' := agreeExcept_mono_right (B' := k + piv - 8) (by omega) hchi
          have hrot' := agreeExcept_mono_right (B' := k + piv - 8) (by omega) hrot
          exact agreeOn_xor_const (agreeExcept_xor_agreeExcept hchi' hrot')
        | succ t3 =>
          cases t3 with
          | zero =>
            simp only [↓reduceIte, Nat.reduceEqDiff, histL] at hprev hrot ⊢
            have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
              (stateAt_lt sched false ref1 rowVal hrow 3)
              (stateAt_lt sched false ref2 rowVal hrow 3) hprev
            have hchi := agreeOn_chi hk_pos hmix
            have hchi_ag := agreeOn_mono (L' := piv + 6) (B' := k + piv + 1 - 12) (by omega) (by omega) hchi
            have hrot' := agreeExcept_mono_right (B' := k + piv + 1 - 12) (by omega) hrot
            exact agreeExcept_xor_const (agreeOn_xor_agreeExcept (by omega) hchi_ag hrot')
          | succ t4 =>
            have hne3 : t4 + 4 ≠ 3 := by omega
            have hne3' : t4 + 5 ≠ 3 := by omega
            simp only [hne3, hne3', ↓reduceIte] at hprev ⊢
            have hLprev : histL piv (t4 + 4) = piv + 2 * (t4 + 4) - 2 := rfl
            have hLcur : histL piv (t4 + 5) = piv + 2 * (t4 + 5) - 2 := rfl
            rw [hLprev] at hprev
            rw [hLcur]
            have hmix := agreeExcept_mix1 hk2 (stateAt_lt sched false ref1 rowVal hrow (t4 + 4))
              (stateAt_lt sched false ref2 rowVal hrow (t4 + 4)) (by omega) hprev
            have hchi := agreeExcept_chi hk_pos (by omega) hmix
            have hchi_ag := agreeExcept_to_agreeOn (L' := piv + 2 * (t4 + 5) - 2)
              (B' := k + piv + 1 - 3 * (t4 + 5)) (by omega) (by omega) hchi
            have hrot_eq : piv + 2 * (t4 + 4) = piv + 2 * (t4 + 5) - 2 := by omega
            rw [hrot_eq] at hrot
            have hrot' := agreeExcept_mono_right (B' := k + piv + 1 - 3 * (t4 + 5)) (by omega) hrot
            exact agreeExcept_xor_const (agreeOn_xor_agreeExcept (by omega) hchi_ag hrot')

private lemma mix1_agree_of_tag_above {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (tag1 tag2 : Nat) (ht1 : tag1 < 2 ^ (5 * r - 3 - q)) (ht2 : tag2 < 2 ^ (5 * r - 3 - q))
    (s cnt : Nat) (hs : s < ell - 1) (hcnt : cnt ≤ s)
    (habove : ∀ j, pivRel k r q s cnt ≤ j → j < 5 * r - 3 - q → tag1.testBit j = tag2.testBit j) :
    let start := k - (2 * r - 2)
    let time := pivTime s
    let gpos := k - q + 3 * (r - time) + min (q - 1) cnt + 1
    (mixK k 1 (stateAt k r sched false (rotK k start tag1) rowVal (time - 1))).testBit (gpos % k) =
    (mixK k 1 (stateAt k r sched false (rotK k start tag2) rowVal (time - 1))).testBit (gpos % k) := by
  intro start time gpos
  have hk_pos : 0 < k := by omega
  have hstart_lt : start < k := by dsimp only [start]; omega
  have huq_le : 5 * r - 3 - q ≤ k := by omega
  have ht1k : tag1 < 2 ^ k := lt_of_lt_of_le ht1 (Nat.pow_le_pow_right (by omega) huq_le)
  have ht2k : tag2 < 2 ^ k := lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) huq_le)
  let piv := pivAbs k r q s cnt
  have hpiv_ge : start ≤ piv := by dsimp only [piv, pivAbs, pivTime, pivShift, start]; split_ifs <;> omega
  have hrel_eq : pivRel k r q s cnt = piv - start := rfl
  have href_agree : AgreeOn k (rotK k start tag1) (rotK k start tag2) piv (k + start) := by
    intro j hj1 hj2
    rw [testBit_rotK hk_pos start tag1 ht1k j, testBit_rotK hk_pos start tag2 ht2k j,
      Nat.mod_eq_of_lt hstart_lt]
    have hsub : (j + (k - start)) % k = j - start := by
      have h1 : j + (k - start) = (j - start) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    by_cases hlt : j - start < 5 * r - 3 - q
    · exact habove (j - start) (by omega) hlt
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht1 (Nat.pow_le_pow_right (by omega) (by omega : 5 * r - 3 - q ≤ j - start)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) (by omega : 5 * r - 3 - q ≤ j - start)))
      rw [h1, h2]
  have hst := stateAt_agreeOn_ref (by omega : 7 * r ≤ k) sched rowVal hrow
    (rotK k start tag1) (rotK k start tag2) (rotK_lt k start tag1) (rotK_lt k start tag2)
    piv (k + start) (by dsimp only [piv, pivAbs, pivTime, pivShift, start]; split_ifs <;> omega)
    (time - 1) (by dsimp only [time, pivTime]; split_ifs <;> omega) href_agree
  have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
    (stateAt_lt sched false _ rowVal hrow (time - 1))
    (stateAt_lt sched false _ rowVal hrow (time - 1)) hst
  have hL_le : histL piv (time - 1) + 1 ≤ gpos := by
    dsimp only [gpos, piv, pivAbs, time, pivTime, pivShift]
    by_cases h0 : s = 0
    · subst h0; simp [histL]; omega
    · by_cases h1 : s = 1
      · subst h1; simp [histL]; omega
      · by_cases h2 : s = 2
        · subst h2; simp [histL]; omega
        · have hge3 : ¬ (s < 3) := by omega
          simp only [hge3, ↓reduceIte]
          have hgt3 : ¬ (s + 2 ≤ 3) := by omega
          simp only [hgt3, ↓reduceIte]
          have hsub : s + 2 - 1 = (s - 3) + 4 := by omega
          rw [hsub]
          simp [histL]
          omega
  have hB_lt : gpos < k + start + 1 - 3 * (time - 1) - 1 := by
    dsimp only [gpos, start, time, pivTime]; split_ifs <;> omega
  exact hmix gpos hL_le hB_lt

private lemma mix1_flip_of_tag_piv {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (tag : Nat) (ht : tag < 2 ^ (5 * r - 3 - q))
    (s cnt : Nat) (hs : s < ell - 1) (hcnt : cnt ≤ s) :
    let start := k - (2 * r - 2)
    let time := pivTime s
    let gpos := k - q + 3 * (r - time) + min (q - 1) cnt + 1
    let tag' := tag ^^^ (1 <<< pivRel k r q s cnt)
    (mixK k 1 (stateAt k r sched false (rotK k start tag') rowVal (time - 1))).testBit (gpos % k) =
    !((mixK k 1 (stateAt k r sched false (rotK k start tag) rowVal (time - 1))).testBit (gpos % k)) := by
  intro start time gpos tag'
  have hk_pos : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hstart_lt : start < k := by dsimp only [start]; omega
  have huq_le : 5 * r - 3 - q ≤ k := by omega
  let piv := pivAbs k r q s cnt
  let pRel := pivRel k r q s cnt
  have hpiv_ge : start ≤ piv := by dsimp only [piv, pivAbs, pivTime, pivShift, start]; split_ifs <;> omega
  have hpRel_lt : pRel < 5 * r - 3 - q := by dsimp only [pRel, pivRel, pivAbs, pivTime, pivShift]; split_ifs <;> omega
  have htk : tag < 2 ^ k := lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) huq_le)
  have ht' : tag' < 2 ^ (5 * r - 3 - q) := by
    dsimp only [tag']
    apply Nat.xor_lt_two_pow ht
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hpRel_lt
  have ht'k : tag' < 2 ^ k := lt_of_lt_of_le ht' (Nat.pow_le_pow_right (by omega) huq_le)
  have hex : AgreeExcept k (rotK k start tag') (rotK k start tag) piv (k + piv) := by
    have hbit : ∀ j, piv ≤ j → j < k + piv →
        (rotK k start tag').testBit (j % k) =
          xor ((rotK k start tag).testBit (j % k)) (decide (j = piv)) := by
      intro j hj1 hj2
      rw [testBit_rotK hk_pos start tag' ht'k j, testBit_rotK hk_pos start tag htk j,
        Nat.mod_eq_of_lt hstart_lt]
      dsimp only [tag']
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      have hp_mod : (j + (k - start)) % k = pRel ↔ j = piv := by
        have h1 : (piv + (k - start)) % k = pRel := by
          have : piv + (k - start) = pRel + k := by dsimp only [pRel, pivRel]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro heq
          have hmod_eq : (j + (k - start)) % k = (piv + (k - start)) % k := by rw [heq, h1]
          have hjk : j % k = piv % k := by
            have := congrArg (fun x => (x + start) % k) hmod_eq
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (k - start) + start = j + k by omega,
              Nat.add_mod_right] at this
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show piv + (k - start) + start = piv + k by omega,
              Nat.add_mod_right] at this
            exact this
          have hdiff : (j - piv) % k = 0 := by
            have : j - piv < k := by omega
            by_cases h0 : j = piv
            · simp [h0]
            · exfalso
              have hq1 := Nat.div_add_mod j k
              have hq2 := Nat.div_add_mod piv k
              have hq_diff : k * (j / k) - k * (piv / k) = j - piv := by omega
              have hdiv_gt : piv / k < j / k := by
                by_contra hle
                have : j / k ≤ piv / k := by omega
                have : k * (j / k) ≤ k * (piv / k) := Nat.mul_le_mul_left k this
                omega
              have hge_k : k ≤ k * (j / k) - k * (piv / k) := by
                have : k * (piv / k + 1) ≤ k * (j / k) := Nat.mul_le_mul_left k hdiv_gt
                rw [Nat.mul_add, mul_one] at this
                omega
              omega
          have : j - piv < k := by omega
          rw [Nat.mod_eq_of_lt this] at hdiff
          omega
        · intro heq; subst heq; exact h1
      by_cases hj : j = piv
      · subst hj
        rw [hp_mod.mpr rfl]
        dsimp only [pRel]
        simp only [le_rfl, decide_true, Nat.sub_self, Nat.testBit_zero, Bool.true_and,
          Nat.mod_two_of_bodd, Nat.bodd_one]
        cases (tag.testBit (pivRel k r q s cnt)) <;> rfl
      · have hne : (j + (k - start)) % k ≠ pRel := fun h => hj (hp_mod.mp h)
        by_cases hge : pRel ≤ (j + (k - start)) % k
        · have hsub_pos : 0 < (j + (k - start)) % k - pRel := by omega
          cases hdiff : (j + (k - start)) % k - pRel with
          | zero => omega
          | succ d => simp [hj, hge, Nat.testBit_succ]
        · dsimp only [pRel] at hge ⊢
          simp only [hj, decide_false, hge, Bool.false_and]
    refine ⟨fun j hj1 hj2 => ?_, ?_⟩
    · have h1 := hbit j (by omega) hj2
      have hne : j ≠ piv := by omega
      simpa [hne] using h1
    · have h1 := hbit piv le_rfl (by omega)
      simpa using h1
  have hst := stateAt_agreeExcept_ref (by omega : 7 * r ≤ k) sched rowVal hrow
    (rotK k start tag') (rotK k start tag) (rotK_lt k start tag') (rotK_lt k start tag)
    piv hex (time - 1) (by dsimp only [time, pivTime]; split_ifs <;> omega)
  have hne3 : time - 1 ≠ 3 := by dsimp only [time, pivTime]; split_ifs <;> omega
  simp only [hne3, ↓reduceIte] at hst
  have hmix := agreeExcept_mix1 hk2 (stateAt_lt sched false _ rowVal hrow (time - 1))
    (stateAt_lt sched false _ rowVal hrow (time - 1))
    (by
      dsimp only [time, pivTime]
      by_cases h0 : s = 0
      · subst h0; simp [histL]; omega
      · by_cases h1 : s = 1
        · subst h1; simp [histL]; omega
        · by_cases h2 : s = 2
          · subst h2; simp [histL]; omega
          · have hge3 : ¬ (s < 3) := by omega
            simp only [hge3, ↓reduceIte]
            have hsub : s + 2 - 1 = (s - 3) + 4 := by omega
            rw [hsub]; simp [histL]; omega) hst
  have hg_eq : histL piv (time - 1) + 1 = gpos := by
    dsimp only [gpos, piv, pivAbs, time, pivTime, pivShift]
    by_cases h0 : s = 0
    · subst h0; simp [histL]; omega
    · by_cases h1 : s = 1
      · subst h1; simp [histL]; omega
      · by_cases h2 : s = 2
        · subst h2; simp [histL]; omega
        · have hge3 : ¬ (s < 3) := by omega
          simp only [hge3, ↓reduceIte]
          have hgt3 : ¬ (s + 2 ≤ 3) := by omega
          simp only [hgt3, ↓reduceIte]
          have hsub : s + 2 - 1 = (s - 3) + 4 := by omega
          rw [hsub]; simp [histL]; omega
  rw [← hg_eq]
  exact hmix.2

-- Scatter / extract non-pivot bits
private def countFalse (m : Nat) (isPiv : Nat → Bool) : Nat :=
  ((List.range m).filter (fun j => !(isPiv j))).length

private lemma countFalse_succ (m : Nat) (isPiv : Nat → Bool) :
    countFalse (m + 1) isPiv = countFalse m isPiv + if isPiv m then 0 else 1 := by
  unfold countFalse
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : isPiv m <;> simp [h]

private def scatterState (m : Nat) (isPiv : Nat → Bool) (rest : Nat) : Nat × Nat :=
  (List.range m).foldl (fun (st : Nat × Nat) j =>
    if isPiv j then st
    else (st.1 ||| ((st.2.testBit 0).toNat <<< j), st.2 >>> 1)) (0, rest)

private def scatterRest (m : Nat) (isPiv : Nat → Bool) (rest : Nat) : Nat :=
  (scatterState m isPiv rest).1

private def extractState (m : Nat) (isPiv : Nat → Bool) (tag : Nat) : Nat × Nat :=
  (List.range m).foldl (fun (st : Nat × Nat) j =>
    if isPiv j then st
    else (st.1 ||| ((tag.testBit j).toNat <<< st.2), st.2 + 1)) (0, 0)

private def extractNonPivots (m : Nat) (isPiv : Nat → Bool) (tag : Nat) : Nat :=
  (extractState m isPiv tag).1

private lemma scatterState_spec (m : Nat) (isPiv : Nat → Bool) (rest : Nat) :
    (scatterState m isPiv rest).1 < 2 ^ m ∧
    (scatterState m isPiv rest).2 = rest >>> countFalse m isPiv ∧
    (∀ j < m, (scatterState m isPiv rest).1.testBit j =
      if isPiv j then false else rest.testBit (countFalse j isPiv)) := by
  induction m with
  | zero =>
    refine ⟨by simp [scatterState], by simp [scatterState, countFalse], fun j hj => by omega⟩
  | succ m ih =>
    have hstep : scatterState (m + 1) isPiv rest =
        if isPiv m then scatterState m isPiv rest
        else ((scatterState m isPiv rest).1 ||| (((scatterState m isPiv rest).2.testBit 0).toNat <<< m),
              (scatterState m isPiv rest).2 >>> 1) := by
      unfold scatterState
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep, countFalse_succ]
    by_cases hp : isPiv m = true
    · simp only [hp, ↓reduceIte, add_zero]
      refine ⟨lt_trans ih.1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)), ih.2.1, ?_⟩
      intro j hj
      by_cases hjm : j < m
      · exact ih.2.2 j hjm
      · have : j = m := by omega
        subst this
        simp only [hp, ↓reduceIte]
        exact Nat.testBit_lt_two_pow ih.1
    · have hpf : isPiv m = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · apply Nat.or_lt_two_pow
        · exact lt_trans ih.1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
        · cases (scatterState m isPiv rest).2.testBit 0
          · simp
          · simp [Nat.shiftLeft_eq, Nat.pow_succ']
      · rw [ih.2.1, Nat.shiftRight_add]
      · intro j hj
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hjm : j < m
        · have hnot : ¬ (m ≤ j) := by omega
          simp [hnot, ih.2.2 j hjm]
        · have hjeq : j = m := by omega
          rw [hjeq]
          have hhi : (scatterState m isPiv rest).1.testBit m = false := Nat.testBit_lt_two_pow ih.1
          rw [hhi, Bool.false_or, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self, ih.2.1,
            Nat.testBit_shiftRight, add_zero]
          cases rest.testBit (countFalse m isPiv) <;> simp [hpf]

private lemma countFalse_mono {a b : Nat} (isPiv : Nat → Bool) (hab : a ≤ b) :
    countFalse a isPiv ≤ countFalse b isPiv := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]
    · rw [countFalse_succ]; have := ih (by omega); omega

private lemma extractState_spec (m : Nat) (isPiv : Nat → Bool) (tag : Nat) :
    (extractState m isPiv tag).2 = countFalse m isPiv ∧
    (extractState m isPiv tag).1 < 2 ^ countFalse m isPiv ∧
    (∀ i, (extractState m isPiv tag).1.testBit i =
      if i < countFalse m isPiv then
        decide (∃ j < m, isPiv j = false ∧ countFalse j isPiv = i ∧ tag.testBit j = true)
      else false) := by
  induction m with
  | zero =>
    exact ⟨by simp [extractState, countFalse], by simp [extractState, countFalse], fun i => by simp [extractState, countFalse]⟩
  | succ m ih =>
    have hstep : extractState (m + 1) isPiv tag =
        if isPiv m then extractState m isPiv tag
        else ((extractState m isPiv tag).1 ||| ((tag.testBit m).toNat <<< (extractState m isPiv tag).2),
              (extractState m isPiv tag).2 + 1) := by
      unfold extractState
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep, countFalse_succ]
    by_cases hp : isPiv m = true
    · simp only [hp, ↓reduceIte, add_zero]
      refine ⟨ih.1, ih.2.1, fun i => ?_⟩
      rw [ih.2.2 i]
      by_cases hi : i < countFalse m isPiv
      · simp only [hi, ↓reduceIte]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨j, by omega, h1, h2, h3⟩
        · rintro ⟨j, hj, h1, h2, h3⟩
          have hne : j ≠ m := fun heq => by subst heq; rw [hp] at h1; exact Bool.noConfusion h1
          exact ⟨j, by omega, h1, h2, h3⟩
      · simp [hi]
    · have hpf : isPiv m = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [ih.1], ?_, ?_⟩
      · apply Nat.or_lt_two_pow
        · exact lt_trans ih.2.1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
        · rw [ih.1]
          cases tag.testBit m
          · simp
          · simp [Nat.shiftLeft_eq, Nat.pow_succ']
      · intro i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih.1, ih.2.2 i]
        by_cases hi : i < countFalse m isPiv
        · have hnot : ¬ (countFalse m isPiv ≤ i) := by omega
          have hi1 : i < countFalse m isPiv + 1 := by omega
          simp only [hi, hi1, decide_eq_false hnot, Bool.false_and, Bool.or_false, ↓reduceIte]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨j, by omega, h1, h2, h3⟩
          · rintro ⟨j, hj, h1, h2, h3⟩
            have hne : j ≠ m := fun heq => by subst heq; omega
            exact ⟨j, by omega, h1, h2, h3⟩
        · by_cases hieq : i = countFalse m isPiv
          · subst hieq
            have hi1 : countFalse m isPiv < countFalse m isPiv + 1 := by omega
            simp only [lt_irrefl, ↓reduceIte, Bool.false_or, le_rfl, decide_true, Bool.true_and,
              Nat.sub_self, hi1]
            have hiff : tag.testBit m = true ↔
                ∃ j < m + 1, isPiv j = false ∧ countFalse j isPiv = countFalse m isPiv ∧ tag.testBit j = true := by
              constructor
              · intro ht; exact ⟨m, by omega, hpf, rfl, ht⟩
              · rintro ⟨j, hj, h1, h2, h3⟩
                have hjeq : j = m := by
                  by_contra hne
                  have hstep_le : countFalse (j + 1) isPiv ≤ countFalse m isPiv :=
                    countFalse_mono isPiv (by omega)
                  rw [countFalse_succ, h1] at hstep_le
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep_le
                  omega
                subst hjeq; exact h3
            cases htm : tag.testBit m
            · simp only [Bool.toNat_false, Nat.zero_testBit]
              symm; exact decide_eq_false (hiff.not.mp (by simp [htm]))
            · simp only [Bool.toNat_true, Nat.testBit_zero, Nat.mod_two_of_bodd, Nat.bodd_one]
              symm; exact decide_eq_true (hiff.mp htm)
          · have hnot1 : ¬ (i < countFalse m isPiv + 1) := by omega
            simp only [hi, hnot1, ↓reduceIte, Bool.false_or]
            cases htm : tag.testBit m
            · simp
            · have hpos : 0 < i - countFalse m isPiv := by omega
              cases hd : i - countFalse m isPiv with
              | zero => omega
              | succ d => simp [Nat.testBit_succ]

private lemma extract_scatter_eq (m : Nat) (isPiv : Nat → Bool) (rest : Nat)
    (hrest : rest < 2 ^ countFalse m isPiv) :
    extractNonPivots m isPiv (scatterRest m isPiv rest) = rest := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold extractNonPivots scatterRest
  rw [(extractState_spec m isPiv _).2.2 i]
  by_cases hi : i < countFalse m isPiv
  · simp only [hi, ↓reduceIte]
    have hex : ∃ j < m, isPiv j = false ∧ countFalse j isPiv = i := by
      clear hrest
      induction m with
      | zero => simp [countFalse] at hi
      | succ m ih =>
        rw [countFalse_succ] at hi
        by_cases hlt : i < countFalse m isPiv
        · obtain ⟨j, hj, h1, h2⟩ := ih hlt
          exact ⟨j, by omega, h1, h2⟩
        · cases hp : isPiv m
          · exact ⟨m, by omega, hp, by simp [hp] at hi; omega⟩
          · simp [hp] at hi; omega
    obtain ⟨j, hj, hjp, hjc⟩ := hex
    have hiff : (∃ j' < m, isPiv j' = false ∧ countFalse j' isPiv = i ∧
        (scatterState m isPiv rest).1.testBit j' = true) ↔ rest.testBit i = true := by
      constructor
      · rintro ⟨j', hj', h1, h2, h3⟩
        rw [(scatterState_spec m isPiv rest).2.2 j' hj', h1] at h3
        simpa [h2] using h3
      · intro hri
        refine ⟨j, hj, hjp, hjc, ?_⟩
        rw [(scatterState_spec m isPiv rest).2.2 j hj, hjp, hjc]
        exact hri
    cases hri : rest.testBit i
    · exact decide_eq_false (mt hiff.mp (by simp [hri]))
    · exact decide_eq_true (hiff.mpr hri)
  · simp only [hi, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma extract_eq_of_nonpiv_agree (m : Nat) (isPiv : Nat → Bool) (tag1 tag2 : Nat)
    (h : ∀ j < m, isPiv j = false → tag1.testBit j = tag2.testBit j) :
    extractNonPivots m isPiv tag1 = extractNonPivots m isPiv tag2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold extractNonPivots
  rw [(extractState_spec m isPiv tag1).2.2 i, (extractState_spec m isPiv tag2).2.2 i]
  by_cases hi : i < countFalse m isPiv
  · simp only [hi, ↓reduceIte]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨j, hj, h1, h2, by rw [← h j hj h1]; exact h3⟩
    · rintro ⟨j, hj, h1, h2, h3⟩; exact ⟨j, hj, h1, h2, by rw [h j hj h1]; exact h3⟩
  · simp [hi]

private lemma tag_eq_of_extract_and_piv (m : Nat) (isPiv : Nat → Bool) (tag1 tag2 : Nat)
    (ht1 : tag1 < 2 ^ m) (ht2 : tag2 < 2 ^ m)
    (hex : extractNonPivots m isPiv tag1 = extractNonPivots m isPiv tag2)
    (hpiv : ∀ j < m, isPiv j = true → tag1.testBit j = tag2.testBit j) :
    tag1 = tag2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hjm : j < m
  · cases hp : isPiv j
    · have hcf_lt : countFalse j isPiv < countFalse m isPiv := by
        have hstep : countFalse (j + 1) isPiv ≤ countFalse m isPiv := countFalse_mono isPiv (by omega)
        rw [countFalse_succ, hp] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        omega
      have hi := congrArg (fun n => n.testBit (countFalse j isPiv)) hex
      unfold extractNonPivots at hi
      rw [(extractState_spec m isPiv tag1).2.2 _, (extractState_spec m isPiv tag2).2.2 _] at hi
      simp only [hcf_lt, ↓reduceIte, decide_eq_decide] at hi
      have huniq : ∀ t : Nat,
          (∃ j' < m, isPiv j' = false ∧ countFalse j' isPiv = countFalse j isPiv ∧ t.testBit j' = true) ↔
          t.testBit j = true := by
        intro t
        constructor
        · rintro ⟨j', hj', h1, h2, h3⟩
          have hjeq : j' = j := by
            by_contra hne
            have hmono : ∀ a b, a < b → isPiv a = false → countFalse a isPiv < countFalse b isPiv := by
              intro a b hab ha
              have hstep : countFalse (a + 1) isPiv ≤ countFalse b isPiv := countFalse_mono isPiv (by omega)
              rw [countFalse_succ, ha] at hstep
              simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              omega
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := hmono j' j hlt h1; omega
            · have := hmono j j' hgt hp; omega
          subst hjeq; exact h3
        · intro ht; exact ⟨j, hjm, hp, rfl, ht⟩
      rw [huniq tag1, huniq tag2] at hi
      cases h1 : tag1.testBit j <;> cases h2 : tag2.testBit j <;> simp_all
    · exact hpiv j hjm hp
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht1 (Nat.pow_le_pow_right (by omega) (by omega : m ≤ j)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht2 (Nat.pow_le_pow_right (by omega) (by omega : m ≤ j)))
    rw [h1, h2]

-- Pivot mask for a given `code`
private def isPivCode (k r q ell code j : Nat) : Bool :=
  (List.range (ell - 1)).any (fun s => decide (pivRel k r q s (prefixOnes (ell - 1) code s) = j))

private lemma countFalse_isPivCode {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (code : Nat) :
    countFalse (5 * r - 3 - q) (isPivCode k r q ell code) = 5 * r - 3 - q - (ell - 1) := by
  let m := 5 * r - 3 - q
  let tries := ell - 1
  have hanti := pivRel_lt_and_anti hq hqr h7r hell5 hellr h5ell code
  have hcard_true : ((Finset.range m).filter (fun j => isPivCode k r q ell code j = true)).card = tries := by
    let f : Nat → Nat := fun s => pivRel k r q s (prefixOnes tries code s)
    have heq : (Finset.range m).filter (fun j => isPivCode k r q ell code j = true) =
        (Finset.range tries).image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, isPivCode, List.any_eq_true,
        List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, s, hs, hfj⟩; exact ⟨s, hs, hfj⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨(hanti.1 s hs).2, s, hs, rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    · exact Finset.card_range tries
    · intro s1 hs1 s2 hs2 hfeq
      simp only [Finset.coe_range, Set.mem_Iio] at hs1 hs2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hanti.2 s1 s2 hlt hs2; dsimp only [f, tries] at hfeq ⊢; omega
      · have := hanti.2 s2 s1 hgt hs1; dsimp only [f, tries] at hfeq ⊢; omega
  have hsum : countFalse m (isPivCode k r q ell code) +
      ((Finset.range m).filter (fun j => isPivCode k r q ell code j = true)).card = m := by
    have hcf : countFalse m (isPivCode k r q ell code) =
        ((Finset.range m).filter (fun j => isPivCode k r q ell code j = false)).card := by
      unfold countFalse
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext j; simp
    rw [hcf]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range m)
      (p := fun j => isPivCode k r q ell code j = true)
    have hneg : (Finset.range m).filter (fun j => ¬ isPivCode k r q ell code j = true) =
        (Finset.range m).filter (fun j => isPivCode k r q ell code j = false) := by
      ext j; simp
    rw [hneg, Finset.card_range] at hpart
    omega
  dsimp only [m, tries] at hcard_true hsum
  omega

-- Pure triangular history inverter `(rest, code) ↦ tag`
private def invertHistStep (k r q ell : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal code tag s : Nat) : Nat :=
  let start := k - (2 * r - 2)
  let tries := ell - 1
  let cnt := prefixOnes tries code s
  let time := pivTime s
  let gpos := k - q + 3 * (r - time) + min (q - 1) cnt + 1
  let cur := (mixK k 1 (stateAt k r sched false (rotK k start tag) rowVal (time - 1))).testBit (gpos % k)
  let want := codeBit tries code s
  if xor cur want then tag ^^^ (1 <<< pivRel k r q s cnt) else tag

private def invertHistory (k r q ell : Nat) (sched : Nat → Fin (2 ^ k)) (rowVal rest code : Nat) : Nat :=
  let tag0 := scatterRest (5 * r - 3 - q) (isPivCode k r q ell code) rest
  (List.range (ell - 1)).foldl (invertHistStep k r q ell sched rowVal code) tag0

private lemma invertHistory_spec {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (rest code : Nat) (hrest : rest < 2 ^ (5 * r - 3 - q - (ell - 1))) (hcode : code < 2 ^ (ell - 1)) :
    let tag := invertHistory k r q ell sched rowVal rest code
    let start := k - (2 * r - 2)
    tag < 2 ^ (5 * r - 3 - q) ∧
    (histAt k r q sched rowVal (rotK k start tag) ell).2.1 = code ∧
    extractNonPivots (5 * r - 3 - q) (isPivCode k r q ell code) tag = rest := by
  intro tag start
  let m := 5 * r - 3 - q
  let tries := ell - 1
  let tagAt : Nat → Nat := fun n =>
    (List.range n).foldl (invertHistStep k r q ell sched rowVal code) (scatterRest m (isPivCode k r q ell code) rest)
  have hanti := pivRel_lt_and_anti hq hqr h7r hell5 hellr h5ell code
  -- By induction on step n ≤ tries: tagAt n < 2^m, non-pivots unchanged, and first n guard bits match code!
  have hinv : ∀ n ≤ tries,
      tagAt n < 2 ^ m ∧
      (∀ j < m, isPivCode k r q ell code j = false → (tagAt n).testBit j = (tagAt 0).testBit j) ∧
      (∀ s < n,
        let cnt := prefixOnes tries code s
        let time := pivTime s
        let gpos := k - q + 3 * (r - time) + min (q - 1) cnt + 1
        (mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (time - 1))).testBit (gpos % k) =
          codeBit tries code s) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨(scatterState_spec m _ rest).1, fun _ _ _ => rfl, fun s hs => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨hlt_prev, hnp_prev, hbits_prev⟩ := ih (by omega)
      have hstep : tagAt (n + 1) = invertHistStep k r q ell sched rowVal code (tagAt n) n := by
        dsimp only [tagAt]
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hstep]
      unfold invertHistStep
      dsimp only
      let pN := pivRel k r q n (prefixOnes tries code n)
      have hpN_lt : pN < m := (hanti.1 n (by omega)).2
      have hlt_cur : (if xor ((mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (pivTime n - 1))).testBit
            ((k - q + 3 * (r - pivTime n) + min (q - 1) (prefixOnes tries code n) + 1) % k))
            (codeBit tries code n)
          then tagAt n ^^^ (1 <<< pN) else tagAt n) < 2 ^ m := by
        split_ifs
        · apply Nat.xor_lt_two_pow hlt_prev
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) hpN_lt
        · exact hlt_prev
      have hbit_flip : ∀ j, (tagAt n ^^^ (1 <<< pN)).testBit j =
          if j = pN then !(tagAt n).testBit j else (tagAt n).testBit j := by
        intro j
        rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hj : j = pN
        · subst hj; simp
        · by_cases hge : pN ≤ j
          · cases hd : j - pN with
            | zero => omega
            | succ d => simp [hj, hge, Nat.testBit_succ]
          · simp [hj, hge]
      refine ⟨hlt_cur, ?_, ?_⟩
      · intro j hj hnp
        split_ifs
        · rw [hbit_flip j]
          have hne : j ≠ pN := by
            intro heq; subst heq
            have htr : isPivCode k r q ell code pN = true := by
              unfold isPivCode
              rw [List.any_eq_true]
              exact ⟨n, List.mem_range.mpr (by omega), decide_eq_true rfl⟩
            rw [htr] at hnp; exact Bool.noConfusion hnp
          simp only [hne, ↓reduceIte]
          exact hnp_prev j hj hnp
        · exact hnp_prev j hj hnp
      · intro s hs
        by_cases hsn : s < n
        · -- Earlier pivot s < n: pN < pivRel s, so bit pN is strictly BELOW pivRel s!
          have hlt_piv : pN < pivRel k r q s (prefixOnes tries code s) := hanti.2 s n hsn (by omega)
          have habove : ∀ j, pivRel k r q s (prefixOnes tries code s) ≤ j → j < m →
              (if xor ((mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (pivTime n - 1))).testBit
                ((k - q + 3 * (r - pivTime n) + min (q - 1) (prefixOnes tries code n) + 1) % k))
                (codeBit tries code n)
              then tagAt n ^^^ (1 <<< pN) else tagAt n).testBit j = (tagAt n).testBit j := by
            intro j hj _
            split_ifs
            · rw [hbit_flip j]
              have hne : j ≠ pN := by omega
              simp [hne]
            · rfl
          have heq := mix1_agree_of_tag_above hq hqr h7r hell5 hellr h5ell sched rowVal hrow
            _ (tagAt n) hlt_cur hlt_prev s (prefixOnes tries code s) (by omega)
            (prefixOnes_le tries code s) habove
          rw [heq]
          exact hbits_prev s hsn
        · have hs_eq : s = n := by omega
          rw [hs_eq]
          by_cases hflip : xor ((mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (pivTime n - 1))).testBit
              ((k - q + 3 * (r - pivTime n) + min (q - 1) (prefixOnes tries code n) + 1) % k))
              (codeBit tries code n) = true
          · rw [if_pos hflip]
            have hfl := mix1_flip_of_tag_piv hq hqr h7r hell5 hellr h5ell sched rowVal hrow
              (tagAt n) hlt_prev n (prefixOnes tries code n) (by omega) (prefixOnes_le tries code n)
            dsimp only at hfl
            rw [hfl]
            cases h1 : (mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (pivTime n - 1))).testBit _ <;>
            cases h2 : codeBit tries code n <;> simp_all
          · rw [if_neg hflip]
            cases h1 : (mixK k 1 (stateAt k r sched false (rotK k start (tagAt n)) rowVal (pivTime n - 1))).testBit _ <;>
            cases h2 : codeBit tries code n <;> simp_all
  obtain ⟨hlt_tag, hnp_tag, hbits_tag⟩ := hinv tries le_rfl
  refine ⟨hlt_tag, ?_, ?_⟩
  · -- Prove histAt ... ell has code = code (and cnt = prefixOnes) by induction on t ≤ ell!
    have hhist_ind : ∀ t ≤ ell,
        let n := if t < 4 then t else t - 1
        (histAt k r q sched rowVal (rotK k start tag) t).2.1 = code >>> (tries - n) ∧
        (histAt k r q sched rowVal (rotK k start tag) t).2.2 = prefixOnes tries code n := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.reduceLT, ↓reduceIte, Nat.sub_zero, histAt, List.range_zero, List.foldl_nil,
          prefixOnes_zero, and_true]
        symm
        exact Nat.shiftRight_eq_zero _ _ hcode
      | succ t ih =>
        intro ht
        obtain ⟨hc_prev, hcnt_prev⟩ := ih (by omega)
        rw [histAt_succ]
        dsimp only [histStep]
        rw [histAt_fst]
        by_cases h4 : t + 1 = 4
        · have ht_eq : t = 3 := by omega
          subst ht_eq
          simp only [↓reduceIte] at hc_prev hcnt_prev ⊢
          exact ⟨hc_prev, hcnt_prev⟩
        · simp only [h4, ↓reduceIte]
          let s := if t < 4 then t else t - 1
          have hs_lt : s < tries := by dsimp only [s, tries]; split_ifs <;> omega
          have htime_eq : pivTime s = t + 1 := by dsimp only [s, pivTime]; split_ifs <;> omega
          have hn_prev : (if t < 4 then t else t - 1) = s := rfl
          have hn_cur : (if t + 1 < 4 then t + 1 else t + 1 - 1) = s + 1 := by
            dsimp only [s]; split_ifs <;> omega
          rw [hn_prev] at hc_prev hcnt_prev
          rw [hn_cur, hcnt_prev, hc_prev]
          have hbit_eq : (mixK k 1 (stateAt k r sched false (rotK k start tag) rowVal t)).testBit
              ((k - q + 3 * (r - (t + 1)) + min (q - 1) (prefixOnes tries code s) + 1) % k) =
              codeBit tries code s := by
            have hb := hbits_tag s hs_lt
            dsimp only at hb
            rw [htime_eq, Nat.add_sub_cancel] at hb
            exact hb
          rw [hbit_eq, prefixOnes_succ]
          refine ⟨?_, rfl⟩
          apply Nat.eq_of_testBit_eq
          intro j
          cases j with
          | zero =>
            rw [Nat.testBit_shiftRight, Nat.testBit_zero, add_zero]
            have hsub : tries - (s + 1) = tries - 1 - s := by omega
            rw [hsub]
            cases h : code.testBit (tries - 1 - s) <;> simp [codeBit, h]
          | succ j =>
            rw [Nat.testBit_shiftRight, Nat.testBit_succ]
            have hdiv : (2 * (code >>> (tries - s)) + (codeBit tries code s).toNat) / 2 =
                code >>> (tries - s) := by
              cases codeBit tries code s <;> simp <;> omega
            rw [hdiv, Nat.testBit_shiftRight]
            congr 1; omega
    have hfull := hhist_ind ell le_rfl
    have hnot4 : ¬ (ell < 4) := by omega
    simp only [hnot4, ↓reduceIte] at hfull
    have h0 : tries - (ell - 1) = 0 := by dsimp only [tries]; omega
    rw [h0, Nat.shiftRight_zero] at hfull
    exact hfull.1
  · rw [extract_eq_of_nonpiv_agree m (isPivCode k r q ell code) tag (tagAt 0) hnp_tag]
    have hcf := countFalse_isPivCode hq hqr h7r hell5 hellr h5ell code
    exact extract_scatter_eq m (isPivCode k r q ell code) rest (by rwa [hcf])

private lemma invertHistory_left_inv {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (rowVal : Nat) (hrow : rowVal < 2 ^ k)
    (tag : Nat) (htag : tag < 2 ^ (5 * r - 3 - q)) :
    let start := k - (2 * r - 2)
    let code := (histAt k r q sched rowVal (rotK k start tag) ell).2.1
    let rest := extractNonPivots (5 * r - 3 - q) (isPivCode k r q ell code) tag
    invertHistory k r q ell sched rowVal rest code = tag := by
  intro start code rest
  let m := 5 * r - 3 - q
  let tries := ell - 1
  have hcode_lt : code < 2 ^ tries := by
    have h := histAt_code_lt k r q sched rowVal (rotK k start tag) ell
    have hnot4 : ¬ (ell < 4) := by omega
    simp only [hnot4, ↓reduceIte] at h
    exact h
  have hcf := countFalse_isPivCode hq hqr h7r hell5 hellr h5ell code
  have hrest_lt : rest < 2 ^ (m - tries) := by
    have h := (extractState_spec m (isPivCode k r q ell code) tag).2.1
    rwa [hcf] at h
  let tag' := invertHistory k r q ell sched rowVal rest code
  obtain ⟨htag'_lt, hhist', hex'⟩ := invertHistory_spec hq hqr h7r hell5 hellr h5ell
    sched rowVal hrow rest code hrest_lt hcode_lt
  -- Prove tag' = tag by strong downward induction on j from m - 1 down to 0!
  have hanti := pivRel_lt_and_anti hq hqr h7r hell5 hellr h5ell code
  -- First, both tag' and tag have the same histAt code = code, hence the same guard bits at every s < tries!
  have hguard_bits : ∀ t_ : Nat, t_ < 2 ^ m →
      (histAt k r q sched rowVal (rotK k start t_) ell).2.1 = code →
      ∀ s < tries,
        let cnt := prefixOnes tries code s
        let time := pivTime s
        let gpos := k - q + 3 * (r - time) + min (q - 1) cnt + 1
        (mixK k 1 (stateAt k r sched false (rotK k start t_) rowVal (time - 1))).testBit (gpos % k) =
          codeBit tries code s := by
    intro t_ _ hhc
    -- Walk backwards from t = ell down to 0 to identify (histAt t).2.1 = code >>> (tries - n)
    have hstep_code : ∀ t ≤ ell,
        let n := if t < 4 then t else t - 1
        (histAt k r q sched rowVal (rotK k start t_) t).2.1 = code >>> (tries - n) ∧
        (histAt k r q sched rowVal (rotK k start t_) t).2.2 = prefixOnes tries code n := by
      have hback : ∀ d ≤ ell,
          let t := ell - d
          let n := if t < 4 then t else t - 1
          (histAt k r q sched rowVal (rotK k start t_) t).2.1 = code >>> (tries - n) := by
        intro d
        induction d with
        | zero =>
          intro _
          have hnot4 : ¬ (ell < 4) := by omega
          simp only [Nat.sub_zero, hnot4, ↓reduceIte]
          have h0 : tries - (ell - 1) = 0 := by dsimp only [tries]; omega
          rw [h0, Nat.shiftRight_zero]
          exact hhc
        | succ d ih =>
          intro hd
          have hnext := ih (by omega)
          dsimp only at hnext ⊢
          let t := ell - (d + 1)
          have ht1 : ell - d = t + 1 := by dsimp only [t]; omega
          rw [ht1, histAt_succ] at hnext
          dsimp only [histStep] at hnext
          by_cases h4 : t + 1 = 4
          · have ht_eq : t = 3 := by omega
            simp only [h4, ↓reduceIte] at hnext
            change (histAt k r q sched rowVal (rotK k start t_) t).2.1 = code >>> (tries - if t < 4 then t else t - 1)
            rw [ht_eq] at hnext ⊢
            simpa using hnext
          · simp only [h4, ↓reduceIte] at hnext
            have hdiv := congrArg (· / 2) hnext
            have hlhs' : ∀ a (b : Bool), (2 * a + b.toNat) / 2 = a := fun a b => by cases b <;> simp <;> omega
            rw [hlhs'] at hdiv
            have hsr1 : ∀ x, x / 2 = x >>> 1 := fun x => by rw [Nat.shiftRight_eq_div_pow, pow_one]
            rw [hsr1, ← Nat.shiftRight_add] at hdiv
            change (histAt k r q sched rowVal (rotK k start t_) t).2.1 = code >>> (tries - if t < 4 then t else t - 1)
            rw [hdiv]
            congr 1
            dsimp only [t, tries]
            split_ifs <;> omega
      intro t ht
      have hc := hback (ell - t) (by omega)
      rw [Nat.sub_sub_self ht] at hc
      refine ⟨hc, ?_⟩
      rw [← histAt_weight k r q sched rowVal (rotK k start t_) t, hc]
      -- weightOf n (code >>> (tries - n)) = prefixOnes tries code n
      have hwn : ∀ n ≤ tries, weightOf n (code >>> (tries - n)) = prefixOnes tries code n := by
        intro n
        induction n with
        | zero => intro _; simp [weightOf, prefixOnes]
        | succ n ihn =>
          intro hn
          have hdecomp : code >>> (tries - (n + 1)) =
              2 * (code >>> (tries - n)) + (codeBit tries code n).toNat := by
            apply Nat.eq_of_testBit_eq
            intro j
            cases j with
            | zero =>
              rw [Nat.testBit_shiftRight, Nat.testBit_zero, add_zero]
              have hsub : tries - (n + 1) = tries - 1 - n := by omega
              rw [hsub]; cases h : code.testBit (tries - 1 - n) <;> simp [codeBit, h]
            | succ j =>
              rw [Nat.testBit_shiftRight, Nat.testBit_succ]
              have hdiv : ∀ a (b : Bool), (2 * a + b.toNat) / 2 = a := fun a b => by cases b <;> simp <;> omega
              rw [hdiv, Nat.testBit_shiftRight]
              congr 1; omega
          rw [hdecomp, weightOf_two_mul_add, ihn (by omega), prefixOnes_succ]
      exact hwn (if t < 4 then t else t - 1) (by dsimp only [tries]; split_ifs <;> omega)
    intro s hs
    let t := pivTime s - 1
    have ht1 : t + 1 ≤ ell := by dsimp only [t, pivTime]; split_ifs <;> omega
    have h4 : t + 1 ≠ 4 := by dsimp only [t, pivTime]; split_ifs <;> omega
    have hcur := (hstep_code (t + 1) ht1).1
    have hprev_c := (hstep_code t (by omega)).1
    have hprev_cnt := (hstep_code t (by omega)).2
    have hn_prev : (if t < 4 then t else t - 1) = s := by dsimp only [t, pivTime]; split_ifs <;> omega
    have hn_cur : (if t + 1 < 4 then t + 1 else t + 1 - 1) = s + 1 := by dsimp only [t, pivTime]; split_ifs <;> omega
    rw [hn_cur] at hcur
    rw [hn_prev] at hprev_c hprev_cnt
    rw [histAt_succ] at hcur
    dsimp only [histStep] at hcur
    simp only [h4, ↓reduceIte, histAt_fst, hprev_cnt, hprev_c] at hcur
    have hbit0 := congrArg (fun x => x.testBit 0) hcur
    rw [Nat.testBit_shiftRight, add_zero] at hbit0
    have hsub : tries - (s + 1) = tries - 1 - s := by omega
    rw [hsub] at hbit0
    have hmod2 : ∀ a (b : Bool), (2 * a + b.toNat).testBit 0 = b := fun a b => by
      rw [Nat.testBit_zero]; cases b <;> simp
    rw [hmod2] at hbit0
    have hteq : t + 1 = pivTime s := by dsimp only [t, pivTime]; split_ifs <;> omega
    simpa [hteq, codeBit] using hbit0
  have hgb1 := hguard_bits tag' htag'_lt hhist'
  have hgb2 := hguard_bits tag htag rfl
  -- Now prove tag'.testBit j = tag.testBit j for all j < m by downward induction!
  -- First prove non-pivot bits agree (from hex' : extract tag' = extract tag)
  have hnp_agree : ∀ j < m, isPivCode k r q ell code j = false → tag'.testBit j = tag.testBit j := by
    intro j hj hnp
    have hcf_lt : countFalse j (isPivCode k r q ell code) < countFalse m (isPivCode k r q ell code) := by
      have hstep : countFalse (j + 1) (isPivCode k r q ell code) ≤ countFalse m (isPivCode k r q ell code) :=
        countFalse_mono _ (by omega)
      rw [countFalse_succ, hnp] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega
    have hi := congrArg (fun n => n.testBit (countFalse j (isPivCode k r q ell code))) hex'
    change (extractState m (isPivCode k r q ell code) tag').1.testBit (countFalse j (isPivCode k r q ell code)) =
        (extractState m (isPivCode k r q ell code) tag).1.testBit (countFalse j (isPivCode k r q ell code)) at hi
    rw [(extractState_spec m _ tag').2.2 _, (extractState_spec m _ tag).2.2 _] at hi
    simp only [hcf_lt, ↓reduceIte, decide_eq_decide] at hi
    have huniq : ∀ t : Nat,
        (∃ j' < m, isPivCode k r q ell code j' = false ∧
          countFalse j' (isPivCode k r q ell code) = countFalse j (isPivCode k r q ell code) ∧
          t.testBit j' = true) ↔ t.testBit j = true := by
      intro t
      constructor
      · rintro ⟨j', hj', h1, h2, h3⟩
        have hjeq : j' = j := by
          by_contra hne
          have hmono : ∀ a b, a < b → isPivCode k r q ell code a = false →
              countFalse a (isPivCode k r q ell code) < countFalse b (isPivCode k r q ell code) := by
            intro a b hab ha
            have hstep : countFalse (a + 1) (isPivCode k r q ell code) ≤
                countFalse b (isPivCode k r q ell code) := countFalse_mono _ (by omega)
            rw [countFalse_succ, ha] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            omega
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hmono j' j hlt h1; omega
          · have := hmono j j' hgt hnp; omega
        subst hjeq; exact h3
      · intro ht; exact ⟨j, hj, hnp, rfl, ht⟩
    rw [huniq tag', huniq tag] at hi
    cases h1 : tag'.testBit j <;> cases h2 : tag.testBit j <;> simp_all
  -- Downward induction on d = m - j to prove all bits agree!
  have hall : ∀ d ≤ m, ∀ j, m - d ≤ j → j < m → tag'.testBit j = tag.testBit j := by
    intro d
    induction d with
    | zero => intro _ j h1 h2; omega
    | succ d ih =>
      intro hd j hj1 hj2
      by_cases hgt : m - d ≤ j
      · exact ih (by omega) j hgt hj2
      · have hjeq : j = m - (d + 1) := by omega
        subst hjeq
        cases hp : isPivCode k r q ell code (m - (d + 1))
        · exact hnp_agree _ hj2 hp
        · unfold isPivCode at hp
          rw [List.any_eq_true] at hp
          rcases hp with ⟨s, hs_mem, hps⟩
          have hs : s < tries := List.mem_range.mp hs_mem
          have hpeq : pivRel k r q s (prefixOnes tries code s) = m - (d + 1) := decide_eq_true_eq.mp hps
          by_contra hneq
          let tag_fl := tag ^^^ (1 <<< pivRel k r q s (prefixOnes tries code s))
          have hfl_lt : tag_fl < 2 ^ m := by
            apply Nat.xor_lt_two_pow htag
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by omega) (hanti.1 s hs).2
          have habove : ∀ i, pivRel k r q s (prefixOnes tries code s) ≤ i → i < m →
              tag'.testBit i = tag_fl.testBit i := by
            intro i hi1 hi2
            dsimp only [tag_fl]
            rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
            by_cases hieq : i = pivRel k r q s (prefixOnes tries code s)
            · subst hieq
              simp only [le_rfl, decide_true, Nat.sub_self, Nat.testBit_zero, Bool.true_and,
                Nat.mod_two_of_bodd, Nat.bodd_one, Bool.bne_true]
              rw [hpeq]
              cases h1 : tag'.testBit (m - (d + 1)) <;> cases h2 : tag.testBit (m - (d + 1)) <;> simp_all
            · have hgt' : pivRel k r q s (prefixOnes tries code s) < i := by omega
              have hle' : pivRel k r q s (prefixOnes tries code s) ≤ i := by omega
              cases hdiff : i - pivRel k r q s (prefixOnes tries code s) with
              | zero => omega
              | succ dd =>
                have hbit0 : (1 : Nat).testBit (dd + 1) = false := by
                  rw [Nat.testBit_succ]; simp
                simp only [hle', decide_true, Bool.true_and, hbit0, Bool.bne_false]
                exact ih (by omega) i (by omega) hi2
          have hag := mix1_agree_of_tag_above hq hqr h7r hell5 hellr h5ell sched rowVal hrow
            tag' tag_fl htag'_lt hfl_lt s (prefixOnes tries code s) hs (prefixOnes_le tries code s) habove
          have hfl := mix1_flip_of_tag_piv hq hqr h7r hell5 hellr h5ell sched rowVal hrow
            tag htag s (prefixOnes tries code s) hs (prefixOnes_le tries code s)
          dsimp only at hag hfl
          rw [hgb1 s hs, hfl, hgb2 s hs] at hag
          cases codeBit tries code s <;> simp at hag
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · exact hall m le_rfl j (by omega) hj
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le htag'_lt (Nat.pow_le_pow_right (by omega) (by omega : m ≤ j)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le htag (Nat.pow_le_pow_right (by omega) (by omega : m ≤ j)))
    rw [h1, h2]

/-! ## Section 3: Binomial DP unranking bijection `addr < slots ↔ (rest, code, extra)` -/

private def leafW (q ones : Nat) : Nat :=
  if ones < q then 2 ^ q else 1

private def dpVal (q rem ones : Nat) : Nat :=
  ∑ t ∈ Finset.range (rem + 1), Nat.choose rem t * leafW q (ones + t)

private lemma dpVal_zero (q ones : Nat) : dpVal q 0 ones = leafW q ones := by
  simp [dpVal]

private lemma dpVal_succ (q rem ones : Nat) :
    dpVal q (rem + 1) ones = dpVal q rem ones + dpVal q rem (ones + 1) := by
  unfold dpVal
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, add_zero]
  have hsplit : (∑ t ∈ Finset.range (rem + 1), Nat.choose (rem + 1) (t + 1) * leafW q (ones + (t + 1))) =
      (∑ t ∈ Finset.range (rem + 1), Nat.choose rem t * leafW q (ones + 1 + t)) +
      (∑ t ∈ Finset.range (rem + 1), Nat.choose rem (t + 1) * leafW q (ones + (t + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_mul, show ones + (t + 1) = ones + 1 + t by omega]
  rw [hsplit]
  have hdrop : (∑ t ∈ Finset.range (rem + 1), Nat.choose rem (t + 1) * leafW q (ones + (t + 1))) =
      (∑ t ∈ Finset.range rem, Nat.choose rem (t + 1) * leafW q (ones + (t + 1))) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self rem), zero_mul, add_zero]
  rw [hdrop]
  have hre : leafW q ones + ∑ t ∈ Finset.range rem, Nat.choose rem (t + 1) * leafW q (ones + (t + 1)) =
      ∑ t ∈ Finset.range (rem + 1), Nat.choose rem t * leafW q (ones + t) := by
    rw [Finset.sum_range_succ']
    simp [Nat.choose_zero_right, add_comm]
  omega

private lemma dpVal_pos (q rem ones : Nat) : 0 < dpVal q rem ones := by
  induction rem generalizing ones with
  | zero =>
    rw [dpVal_zero]; unfold leafW
    split_ifs
    · exact Nat.two_pow_pos q
    · omega
  | succ rem ih =>
    rw [dpVal_succ]
    have := ih ones
    omega

private lemma dpVal_le_pow (q rem ones : Nat) : dpVal q rem ones ≤ 2 ^ (rem + q) := by
  induction rem generalizing ones with
  | zero =>
    rw [dpVal_zero]; unfold leafW
    split_ifs
    · simp
    · simp; exact Nat.one_le_two_pow
  | succ rem ih =>
    rw [dpVal_succ, show rem + 1 + q = (rem + q) + 1 by omega, Nat.pow_succ']
    have h1 := ih ones
    have h2 := ih (ones + 1)
    omega

private def unrankStep (q tries : Nat) (st : Nat × Nat × Nat) (s : Nat) : Nat × Nat × Nat :=
  let rem := tries - 1 - s
  let thresh := dpVal q rem st.2.1
  if thresh ≤ st.1 then
    (st.1 - thresh, st.2.1 + 1, 2 * st.2.2 + 1)
  else
    (st.1, st.2.1, 2 * st.2.2)

private def unrankHigh (q tries idx : Nat) : Nat × Nat × Nat :=
  (List.range tries).foldl (unrankStep q tries) (idx, 0, 0)

private def rankHigh (q tries code extra : Nat) : Nat :=
  ((List.range tries).foldl (fun (st : Nat × Nat) s =>
    let rem := tries - 1 - s
    if codeBit tries code s then
      (st.1 + dpVal q rem st.2, st.2 + 1)
    else
      st) (0, 0)).1 + extra

private lemma unrank_spec (q tries idx : Nat) (hidx : idx < dpVal q tries 0) :
    let res := unrankHigh q tries idx
    let extra := res.1
    let ones := res.2.1
    let code := res.2.2
    code < 2 ^ tries ∧
    ones = weightOf tries code ∧
    extra < leafW q ones ∧
    rankHigh q tries code extra = idx := by
  -- Prove by induction on step s ≤ tries using invariant:
  -- idx = rankPrefix s + st.1, st.1 < dpVal q (tries - s) st.2.1, st.2.2 < 2^s, weightOf s st.2.2 = st.2.1
  let stAt : Nat → Nat × Nat × Nat := fun s => (List.range s).foldl (unrankStep q tries) (idx, 0, 0)
  have hinv : ∀ s ≤ tries,
      (stAt s).1 < dpVal q (tries - s) (stAt s).2.1 ∧
      (stAt s).2.2 < 2 ^ s ∧
      weightOf s (stAt s).2.2 = (stAt s).2.1 := by
    intro s
    induction s with
    | zero =>
      intro _; simpa [stAt, weightOf] using hidx
    | succ s ih =>
      intro hs
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hstep : stAt (s + 1) = unrankStep q tries (stAt s) s := by
        dsimp only [stAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep]
      unfold unrankStep
      have hsub : tries - s = (tries - 1 - s) + 1 := by omega
      have hsub2 : tries - (s + 1) = tries - 1 - s := by omega
      rw [hsub, dpVal_succ] at h1
      rw [hsub2]
      by_cases hle : dpVal q (tries - 1 - s) (stAt s).2.1 ≤ (stAt s).1
      · simp only [hle, ↓reduceIte]
        refine ⟨by omega, by rw [Nat.pow_succ']; omega, ?_⟩
        have h := weightOf_two_mul_add s (stAt s).2.2 true
        simpa [h3] using h
      · simp only [hle, ↓reduceIte]
        refine ⟨by omega, by rw [Nat.pow_succ']; omega, ?_⟩
        have h := weightOf_two_mul_add s (stAt s).2.2 false
        simpa [h3] using h
  obtain ⟨h1, h2, h3⟩ := hinv tries le_rfl
  rw [Nat.sub_self, dpVal_zero] at h1
  refine ⟨h2, h3.symm, h1, ?_⟩
  -- Prove rankHigh q tries code extra = idx by tracking running sum along s ≤ tries
  let code := (stAt tries).2.2
  have hcode_part : ∀ s ≤ tries,
      (stAt s).2.2 = code >>> (tries - s) := by
    have hback : ∀ d ≤ tries, (stAt (tries - d)).2.2 = code >>> d := by
      intro d
      induction d with
      | zero => intro _; simp [code]
      | succ d ih =>
        intro hd
        have hnext := ih (by omega)
        have hsucc : tries - d = (tries - (d + 1)) + 1 := by omega
        rw [hsucc] at hnext
        have hstep : stAt (tries - (d + 1) + 1) = unrankStep q tries (stAt (tries - (d + 1))) (tries - (d + 1)) := by
          dsimp only [stAt]; rw [List.range_succ, List.foldl_append]; rfl
        rw [hstep] at hnext
        unfold unrankStep at hnext
        have hdiv := congrArg (· / 2) hnext
        have hsr1 : ∀ x, x / 2 = x >>> 1 := fun x => by rw [Nat.shiftRight_eq_div_pow, pow_one]
        conv_rhs at hdiv => rw [hsr1, ← Nat.shiftRight_add]
        dsimp only at hdiv
        split_ifs at hdiv
        · have : (2 * (stAt (tries - (d + 1))).2.2 + 1) / 2 = (stAt (tries - (d + 1))).2.2 := by omega
          simpa [this] using hdiv
        · have : (2 * (stAt (tries - (d + 1))).2.2) / 2 = (stAt (tries - (d + 1))).2.2 := by omega
          simpa [this] using hdiv
    intro s hs
    simpa [Nat.sub_sub_self hs] using hback (tries - s) (by omega)
  let rkAt : Nat → Nat × Nat := fun s =>
    (List.range s).foldl (fun (st : Nat × Nat) i =>
      let rem := tries - 1 - i
      if codeBit tries code i then (st.1 + dpVal q rem st.2, st.2 + 1) else st) (0, 0)
  have hrk : ∀ s ≤ tries, (rkAt s).1 + (stAt s).1 = idx ∧ (rkAt s).2 = (stAt s).2.1 := by
    intro s
    induction s with
    | zero => intro _; simp [rkAt, stAt]
    | succ s ih =>
      intro hs
      obtain ⟨hsum, hones⟩ := ih (by omega)
      have hsr : rkAt (s + 1) =
          if codeBit tries code s then ((rkAt s).1 + dpVal q (tries - 1 - s) (rkAt s).2, (rkAt s).2 + 1)
          else rkAt s := by
        dsimp only [rkAt]; rw [List.range_succ, List.foldl_append]; rfl
      have hsu : stAt (s + 1) = unrankStep q tries (stAt s) s := by
        dsimp only [stAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsr, hsu]
      unfold unrankStep
      have hbit : codeBit tries code s = decide (dpVal q (tries - 1 - s) (stAt s).2.1 ≤ (stAt s).1) := by
        have h1 := hcode_part (s + 1) hs
        rw [hsu] at h1
        unfold unrankStep at h1
        have h0 := congrArg (fun x => x.testBit 0) h1
        rw [Nat.testBit_shiftRight, add_zero, show tries - (s + 1) = tries - 1 - s by omega] at h0
        dsimp only [codeBit]
        rw [← h0]
        dsimp only
        by_cases hle : dpVal q (tries - 1 - s) (stAt s).2.1 ≤ (stAt s).1
        · simp only [hle, decide_true, ↓reduceIte, Nat.testBit_zero]
          have : (2 * (stAt s).2.2 + 1) % 2 = 1 := by omega
          simp [this]
        · simp only [hle, decide_false, ↓reduceIte, Nat.testBit_zero]
          have : (2 * (stAt s).2.2) % 2 = 0 := by omega
          simp [this]
      rw [hbit, hones]
      dsimp only
      by_cases hle : dpVal q (tries - 1 - s) (stAt s).2.1 ≤ (stAt s).1
      · simp only [hle, decide_true, ↓reduceIte]
        exact ⟨by omega, trivial⟩
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, hones⟩
  exact (hrk tries le_rfl).1

private lemma rank_unrank_spec (q tries code extra : Nat)
    (hcode : code < 2 ^ tries) (hextra : extra < leafW q (weightOf tries code)) :
    rankHigh q tries code extra < dpVal q tries 0 ∧
    unrankHigh q tries (rankHigh q tries code extra) = (extra, weightOf tries code, code) := by
  let rkAt : Nat → Nat × Nat := fun s =>
    (List.range s).foldl (fun (st : Nat × Nat) i =>
      let rem := tries - 1 - i
      if codeBit tries code i then (st.1 + dpVal q rem st.2, st.2 + 1) else st) (0, 0)
  have hrk_ones : ∀ s ≤ tries, (rkAt s).2 = prefixOnes tries code s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hstep : rkAt (s + 1) =
          if codeBit tries code s then ((rkAt s).1 + dpVal q (tries - 1 - s) (rkAt s).2, (rkAt s).2 + 1)
          else rkAt s := by
        dsimp only [rkAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep, prefixOnes_succ]
      cases h : codeBit tries code s <;> simp [h, ih (by omega)]
  -- Tail sum from s to tries is strictly less than dpVal q (tries - s) (prefixOnes tries code s)
  have htail : ∀ s ≤ tries,
      rankHigh q tries code extra - (rkAt s).1 < dpVal q (tries - s) (prefixOnes tries code s) ∧
      (rkAt s).1 ≤ rankHigh q tries code extra := by
    have hback : ∀ d ≤ tries,
        let s := tries - d
        rankHigh q tries code extra - (rkAt s).1 < dpVal q d (prefixOnes tries code s) ∧
        (rkAt s).1 ≤ rankHigh q tries code extra := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero, dpVal_zero, prefixOnes_full]
        have heq : rankHigh q tries code extra = (rkAt tries).1 + extra := rfl
        rw [heq, Nat.add_sub_cancel_left]
        exact ⟨hextra, Nat.le_add_right _ _⟩
      | succ d ih =>
        intro hd
        obtain ⟨h1, h2⟩ := ih (by omega)
        let s := tries - (d + 1)
        have hs1 : tries - d = s + 1 := by dsimp only [s]; omega
        rw [hs1] at h1 h2
        have hstep : rkAt (s + 1) =
            if codeBit tries code s then ((rkAt s).1 + dpVal q d (rkAt s).2, (rkAt s).2 + 1)
            else rkAt s := by
          dsimp only [rkAt]
          rw [List.range_succ, List.foldl_append]
          have hsub : tries - 1 - s = d := by dsimp only [s]; omega
          simp [hsub]
        rw [hstep, hrk_ones s (by omega)] at h1 h2
        rw [prefixOnes_succ] at h1
        dsimp only [s] at h1 h2 ⊢
        rw [dpVal_succ]
        cases h : codeBit tries code (tries - (d + 1))
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero] at h1 h2
          exact ⟨by omega, h2⟩
        · simp only [h, ↓reduceIte, Bool.toNat_true] at h1 h2
          exact ⟨by omega, by omega⟩
    intro s hs
    simpa [Nat.sub_sub_self hs] using hback (tries - s) (by omega)
  have hlt : rankHigh q tries code extra < dpVal q tries 0 := by
    have h0 := (htail 0 (Nat.zero_le tries)).1
    simpa [rkAt, prefixOnes] using h0
  refine ⟨hlt, ?_⟩
  let stAt : Nat → Nat × Nat × Nat := fun s =>
    (List.range s).foldl (unrankStep q tries) (rankHigh q tries code extra, 0, 0)
  have hst : ∀ s ≤ tries,
      stAt s = (rankHigh q tries code extra - (rkAt s).1, prefixOnes tries code s, code >>> (tries - s)) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [stAt, rkAt, List.range_zero, List.foldl_nil, Nat.sub_zero, prefixOnes_zero]
      rw [Nat.shiftRight_eq_zero _ _ hcode]
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hsu : stAt (s + 1) = unrankStep q tries (stAt s) s := by
        dsimp only [stAt]; rw [List.range_succ, List.foldl_append]; rfl
      have hsr : rkAt (s + 1) =
          if codeBit tries code s then ((rkAt s).1 + dpVal q (tries - 1 - s) (rkAt s).2, (rkAt s).2 + 1)
          else rkAt s := by
        dsimp only [rkAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsu, hprev, hsr, hrk_ones s (by omega)]
      unfold unrankStep
      have hnext := htail (s + 1) hs
      rw [hsr, hrk_ones s (by omega), prefixOnes_succ] at hnext
      have hshift : code >>> (tries - (s + 1)) = 2 * (code >>> (tries - s)) + (codeBit tries code s).toNat := by
        apply Nat.eq_of_testBit_eq
        intro j
        cases j with
        | zero =>
          rw [Nat.testBit_shiftRight, Nat.testBit_zero, add_zero, show tries - (s + 1) = tries - 1 - s by omega]
          cases h : code.testBit (tries - 1 - s) <;> simp [codeBit, h]
        | succ j =>
          rw [Nat.testBit_shiftRight, Nat.testBit_succ]
          have hdiv : ∀ a (b : Bool), (2 * a + b.toNat) / 2 = a := fun a b => by cases b <;> simp <;> omega
          rw [hdiv, Nat.testBit_shiftRight]; congr 1; omega
      rw [hshift, prefixOnes_succ]
      cases hb : codeBit tries code s
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero] at hnext ⊢
        have hlt' : ¬ (dpVal q (tries - 1 - s) (prefixOnes tries code s) ≤
            rankHigh q tries code extra - (rkAt s).1) := by
          have : tries - (s + 1) = tries - 1 - s := by omega
          rw [this] at hnext; omega
        simp [hlt']
      · simp only [hb, ↓reduceIte, Bool.toNat_true] at hnext ⊢
        have hle' : dpVal q (tries - 1 - s) (prefixOnes tries code s) ≤
            rankHigh q tries code extra - (rkAt s).1 := by omega
        simp only [hle', ↓reduceIte]
        exact Prod.ext (by omega) rfl
  have hfull := hst tries le_rfl
  change stAt tries = _
  rw [hfull, prefixOnes_full, Nat.sub_self, Nat.shiftRight_zero]
  have heq : rankHigh q tries code extra = (rkAt tries).1 + extra := rfl
  rw [heq, Nat.add_sub_cancel_left]

/-! ## Section 4: Unified constructive key recovery and pure decoder theorem -/

private def setBitK (w idx : Nat) (b : Bool) : Nat :=
  if xor (w.testBit idx) b then w ^^^ (1 <<< idx) else w

private lemma setBitK_lt {k w idx : Nat} (hw : w < 2 ^ k) (hidx : idx < k) (b : Bool) :
    setBitK w idx b < 2 ^ k := by
  unfold setBitK
  split_ifs
  · apply Nat.xor_lt_two_pow hw
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hidx
  · exact hw

private lemma testBit_setBitK (w idx : Nat) (b : Bool) (j : Nat) :
    (setBitK w idx b).testBit j = if j = idx then b else w.testBit j := by
  unfold setBitK
  by_cases hj : j = idx
  · subst hj
    simp only [↓reduceIte]
    cases h1 : w.testBit j <;> cases b <;> simp [Nat.testBit_xor, Nat.testBit_shiftLeft, h1]
  · simp only [hj, ↓reduceIte]
    split_ifs
    · rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hge : idx ≤ j
      · cases hd : j - idx with
        | zero => omega
        | succ d => simp [hge, Nat.testBit_succ]
      · simp [hge]
    · rfl

private lemma guard_hit_agree_capped {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (rowVal wVal ref : Nat)
    (hrow : rowVal < 2 ^ k) (hw : wVal < 2 ^ k) (href_lt : ref < 2 ^ k)
    (hw_ref : AgreeOn k wVal ref (k - (2 * r - 2)) (k + 3 * r - q - 1)) :
    let capCnt : Nat → Nat := fun t => min q (histAt k r q sched rowVal ref t).2.2
    ∀ t : Nat, 1 ≤ t → t ≤ ell → t ≠ 4 →
      capCnt t = capCnt (t - 1) + 1 →
      (mixK k 1 (stateAt k r sched false wVal rowVal (t - 1))).testBit
        ((k - q + 3 * (r - t) + capCnt (t - 1) + 1) % k) = true := by
  intro capCnt
  have hk_pos : 0 < k := by omega
  have hr5 : 5 ≤ r := by omega
  let start := k - (2 * r - 2)
  have hcap_le_id : ∀ m, capCnt m ≤ m := by
    intro m
    have h0 := histAt_cnt_le_add k r q sched rowVal ref 0 m (Nat.zero_le m)
    dsimp only [capCnt]
    have : (histAt k r q sched rowVal ref 0).2.2 = 0 := rfl
    omega
  let Lref : Nat → Nat := fun t => if t ≤ 2 then start + t + 1 else start + 2 * t - 2
  let Bref : Nat → Nat := fun t => k - q + 3 * (r - t) + capCnt t
  have hstate_agree : ∀ t : Nat, t < ell →
      AgreeOn k (stateAt k r sched false wVal rowVal t)
        (stateAt k r sched false ref rowVal t) (Lref t) (Bref t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [stateAt_zero, stateAt_zero]
      dsimp only [Lref, Bref, capCnt, histAt]
      simp only [Nat.zero_le, ↓reduceIte, add_zero, Nat.sub_zero, List.range_zero, List.foldl_nil,
        Nat.min_zero]
      have hrot := agreeOn_rot (s := 1) hk_pos hw href_lt hw_ref
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hrot
      have hB : k - q + 3 * r ≤ k + 3 * r - q - 1 + 1 := by omega
      exact agreeOn_xor_const (agreeOn_mono le_rfl hB hrot)
    | succ t ih =>
      intro ht_lt
      have hprev := ih (by omega)
      have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
        (stateAt_lt sched false wVal rowVal hrow t)
        (stateAt_lt sched false ref rowVal hrow t) hprev
      have hL_step : Lref t + 1 ≤ Lref (t + 1) := by dsimp only [Lref]; split_ifs <;> omega
      have hkey_L : start + (2 * t) % k ≤ Lref (t + 1) := by
        have hlt2 : 2 * t < k := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        dsimp only [Lref]; split_ifs <;> omega
      have hkey_B : Bref (t + 1) ≤ k + 3 * r - q - 1 + (2 * t) % k := by
        have hlt2 : 2 * t < k := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have hc_le : capCnt (t + 1) ≤ t + 1 := hcap_le_id (t + 1)
        dsimp only [Bref]; omega
      have hkey_agree : AgreeOn k (rotK k (2 * t) wVal) (rotK k (2 * t) ref)
          (Lref (t + 1)) (Bref (t + 1)) :=
        agreeOn_mono hkey_L hkey_B (agreeOn_rot hk_pos hw href_lt hw_ref)
      have hchi_agree : AgreeOn k
          (chiK k (mixK k 1 (stateAt k r sched false wVal rowVal t)))
          (chiK k (mixK k 1 (stateAt k r sched false ref rowVal t)))
          (Lref (t + 1)) (Bref (t + 1)) := by
        have hcap_step : capCnt (t + 1) = capCnt t ∨
            (t + 1 ≠ 4 ∧ capCnt (t + 1) = capCnt t + 1 ∧
              (mixK k 1 (stateAt k r sched false ref rowVal t)).testBit
                ((k - q + 3 * (r - (t + 1)) + capCnt t + 1) % k) = true) := by
          dsimp only [capCnt]
          rw [histAt_succ]
          dsimp only [histStep]
          rw [histAt_fst]
          by_cases hq_hit : (histAt k r q sched rowVal ref t).2.2 < q
          · have hmin : min (q - 1) (histAt k r q sched rowVal ref t).2.2 =
                (histAt k r q sched rowVal ref t).2.2 := by omega
            have hcap_eq : min q (histAt k r q sched rowVal ref t).2.2 =
                (histAt k r q sched rowVal ref t).2.2 := by omega
            rw [hmin]
            by_cases h4 : t + 1 = 4
            · left; simp only [h4, ↓reduceIte]
            · simp only [h4, ↓reduceIte]
              cases hbit : (mixK k 1 (stateAt k r sched false ref rowVal t)).testBit
                  ((k - q + 3 * (r - (t + 1)) + (histAt k r q sched rowVal ref t).2.2 + 1) % k)
              · exact Or.inl rfl
              · right; refine ⟨h4, by simp only [Bool.toNat_true]; omega, ?_⟩
                rwa [hcap_eq]
          · left
            by_cases h4 : t + 1 = 4
            · simp only [h4, ↓reduceIte]
            · simp only [h4, ↓reduceIte]
              cases (mixK k 1 (stateAt k r sched false ref rowVal t)).testBit _ <;> simp <;> omega
        rcases hcap_step with hsame | ⟨_, hinc, href_true⟩
        · have hchi := agreeOn_chi hk_pos hmix
          have hB_le : Bref (t + 1) ≤ Bref t - 1 - 2 := by
            dsimp only [Bref]; rw [hsame]; omega
          exact agreeOn_mono hL_step hB_le hchi
        · have hplace_eq : Bref t - 1 - 1 = k - q + 3 * (r - (t + 1)) + capCnt t + 1 := by
            dsimp only [Bref]; omega
          have hL_le_place1 : Lref t + 1 ≤ Bref t - 1 - 1 := by
            dsimp only [Lref, Bref, start]; split_ifs <;> omega
          have hw_true : (mixK k 1 (stateAt k r sched false wVal rowVal t)).testBit
              ((Bref t - 1 - 1) % k) = true := by
            rw [hmix (Bref t - 1 - 1) hL_le_place1 (by dsimp only [Bref]; omega),
              hplace_eq, href_true]
          have hchi := agreeOn_chi_guard hk_pos hmix (by dsimp only [Bref]; omega) hw_true
          have hB_le : Bref (t + 1) ≤ Bref t - 1 - 1 := by
            dsimp only [Bref]; rw [hinc]; omega
          exact agreeOn_mono hL_step hB_le hchi
      rw [stateAt_succ, stateAt_succ]
      unfold stepK
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact agreeOn_xor_const (agreeOn_xor hchi_agree hkey_agree)
  intro t ht1 htle ht4 hinc
  have hprev := hstate_agree (t - 1) (by omega)
  have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
    (stateAt_lt sched false wVal rowVal hrow (t - 1))
    (stateAt_lt sched false ref rowVal hrow (t - 1)) hprev
  have href_true : (mixK k 1 (stateAt k r sched false ref rowVal (t - 1))).testBit
      ((k - q + 3 * (r - t) + capCnt (t - 1) + 1) % k) = true := by
    have hlt_q : (histAt k r q sched rowVal ref (t - 1)).2.2 < q := by
      dsimp only [capCnt] at hinc; omega
    have hstep : (histAt k r q sched rowVal ref t).2.2 =
        (histStep k r q sched ref (histAt k r q sched rowVal ref (t - 1)) (t - 1)).2.2 := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq, histAt_succ]
    dsimp only [capCnt] at hinc ⊢
    rw [hstep] at hinc
    dsimp only [histStep] at hinc
    have ht_eq : t - 1 + 1 = t := by omega
    rw [ht_eq, histAt_fst] at hinc
    simp only [ht4, ↓reduceIte] at hinc
    have hmin1 : min (q - 1) (histAt k r q sched rowVal ref (t - 1)).2.2 =
        (histAt k r q sched rowVal ref (t - 1)).2.2 := by omega
    have hmin2 : min q (histAt k r q sched rowVal ref (t - 1)).2.2 =
        (histAt k r q sched rowVal ref (t - 1)).2.2 := by omega
    rw [hmin1] at hinc
    rw [hmin2]
    cases hbit : (mixK k 1 (stateAt k r sched false ref rowVal (t - 1))).testBit
        ((k - q + 3 * (r - t) + (histAt k r q sched rowVal ref (t - 1)).2.2 + 1) % k)
    · rw [hbit] at hinc; simp at hinc
    · rfl
  have hL_le : Lref (t - 1) + 1 ≤ k - q + 3 * (r - t) + capCnt (t - 1) + 1 := by
    dsimp only [Lref, start]; split_ifs <;> omega
  have hB_lt : k - q + 3 * (r - t) + capCnt (t - 1) + 1 < Bref (t - 1) - 1 := by
    dsimp only [Bref]; omega
  rw [hmix _ hL_le hB_lt, href_true]

-- Constructive single-bit row step and column step!
private def rowRecoverStep (k r z : Nat) (sched : Nat → Fin (2 ^ k)) (leftVal taVal : Nat)
    (w : Nat) (idx : Nat) : Nat :=
  let p := idx + (2 * r - 2)
  let chiBit := (chiK k (mixK k 1 (stateAt k r sched false w leftVal (r - 1)))).testBit p
  let schedBit := (sched r).val.testBit p
  let targetBit := taVal.testBit (p - z)
  setBitK w idx (xor (xor chiBit schedBit) targetBit)

private def colRecoverStep (k r z : Nat) (sched : Nat → Fin (2 ^ k)) (rightVal tbVal : Nat)
    (w : Nat) (idx : Nat) : Nat :=
  let p := idx + (3 * r + 1)
  let chiBit := (chiK k (mixK k 2 (stateAt k r sched true w rightVal (r - 1)))).testBit p
  let schedBit := (sched (2 * r)).val.testBit p
  let targetBit := tbVal.testBit (p - z)
  setBitK w idx (xor (xor chiBit schedBit) targetBit)

private def colL (idx : Nat) : Nat → Nat
  | 0 => idx + 4
  | 1 => idx + 6
  | t => idx + 3 * t + 2

private lemma rowRecoverStep_correct {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (leftVal taVal keyVal wCur ref : Nat)
    (hleft : leftVal < 2 ^ k) (hkey : keyVal < 2 ^ k) (hw : wCur < 2 ^ k) (href : ref < 2 ^ k)
    (hpass_left : stateAt k r sched false keyVal leftVal r >>> (k - (k + 1) / 2) = taVal)
    (hkey_ref : AgreeOn k keyVal ref (k - (2 * r - 2)) (k + 3 * r - q - 1))
    (useGuard : Bool)
    (hguard_ok : useGuard = true → q ≤ (histAt k r q sched leftVal ref ell).2.2)
    (idx : Nat)
    (hidx_lo : k - (2 * r - 2) - min ((k + 1) / 2) (k - (5 * r - 3)) ≤ idx)
    (hidx_hi : idx < k - (2 * r - 2) - if useGuard then 0 else q)
    (hagree : AgreeOn k wCur keyVal (idx + 1) (k + 3 * r - q - 1)) :
    let wNext := rowRecoverStep k r (k - (k + 1) / 2) sched leftVal taVal wCur idx
    wNext < 2 ^ k ∧
    AgreeOn k wNext keyVal idx (k + 3 * r - q - 1) ∧
    (∀ j < k, j ≠ idx → wNext.testBit j = wCur.testBit j) := by
  intro wNext
  have hk_pos : 0 < k := by omega
  have hr5 : 5 ≤ r := by omega
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let start := k - (2 * r - 2)
  let a := min h (k - u)
  have hidx_lt_k : idx < k := by omega
  have hwNext_lt : wNext < 2 ^ k := setBitK_lt hw hidx_lt_k _
  have hother : ∀ j < k, j ≠ idx → wNext.testBit j = wCur.testBit j := fun j _ hne => by
    dsimp only [wNext, rowRecoverStep]
    rw [testBit_setBitK]
    simp [hne]
  refine ⟨hwNext_lt, ?_, hother⟩
  -- Prove chi(mix 1 (stateAt wCur (r-1))).testBit p = chi(mix 1 (stateAt keyVal (r-1))).testBit p
  let capCnt : Nat → Nat := fun t => if useGuard then min q (histAt k r q sched leftVal ref t).2.2 else 0
  have hcap_le_id : ∀ m, capCnt m ≤ m := by
    intro m
    dsimp only [capCnt]
    split_ifs
    · have h0 := histAt_cnt_le_add k r q sched leftVal ref 0 m (Nat.zero_le m)
      have : (histAt k r q sched leftVal ref 0).2.2 = 0 := rfl
      omega
    · exact Nat.zero_le m
  have hguard := guard_hit_agree_capped hq hqr h7r hell5 hellr h5ell sched leftVal keyVal ref
    hleft hkey href hkey_ref
  let L : Nat → Nat := fun t => if t ≤ 2 then (idx + 1) + t + 1 else (idx + 1) + 2 * t - 2
  let B : Nat → Nat := fun t => k - q + 3 * (r - t) + (if t ≤ ell then capCnt t else capCnt ell)
  have hst : ∀ t : Nat, t ≤ r - 1 →
      AgreeOn k (stateAt k r sched false wCur leftVal t)
        (stateAt k r sched false keyVal leftVal t) (L t) (B t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [stateAt_zero, stateAt_zero]
      dsimp only [L, B, capCnt, histAt]
      simp only [Nat.zero_le, ↓reduceIte, add_zero, Nat.sub_zero, List.range_zero, List.foldl_nil,
        Nat.min_zero]
      have hrot := agreeOn_rot (s := 1) hk_pos hw hkey hagree
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hrot
      exact agreeOn_xor_const (agreeOn_mono le_rfl (by split_ifs <;> omega) hrot)
    | succ t ih =>
      intro ht_le
      have hprev := ih (by omega)
      have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
        (stateAt_lt sched false wCur leftVal hleft t)
        (stateAt_lt sched false keyVal leftVal hleft t) hprev
      have hL_step : L t + 1 ≤ L (t + 1) := by dsimp only [L]; split_ifs <;> omega
      have hkey_L : (idx + 1) + (2 * t) % k ≤ L (t + 1) := by
        have hlt2 : 2 * t < k := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        dsimp only [L]; split_ifs <;> omega
      have hkey_B : B (t + 1) ≤ k + 3 * r - q - 1 + (2 * t) % k := by
        have hlt2 : 2 * t < k := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        dsimp only [B]
        split_ifs with hle
        · have := hcap_le_id (t + 1); omega
        · have := hcap_le_id ell; omega
      have hkey_agree : AgreeOn k (rotK k (2 * t) wCur) (rotK k (2 * t) keyVal)
          (L (t + 1)) (B (t + 1)) :=
        agreeOn_mono hkey_L hkey_B (agreeOn_rot hk_pos hw hkey hagree)
      have hchi_agree : AgreeOn k
          (chiK k (mixK k 1 (stateAt k r sched false wCur leftVal t)))
          (chiK k (mixK k 1 (stateAt k r sched false keyVal leftVal t)))
          (L (t + 1)) (B (t + 1)) := by
        by_cases htle : t + 1 ≤ ell
        · have ht_le' : t ≤ ell := by omega
          by_cases hhit : useGuard = true ∧ t + 1 ≠ 4 ∧ capCnt (t + 1) = capCnt t + 1
          · rcases hhit with ⟨hug, h4, hinc⟩
            dsimp only [capCnt] at hinc
            simp only [hug, ↓reduceIte] at hinc
            have hguard1 := hguard (t + 1) (by omega) htle h4 hinc
            have hBprev_eq : B t - 1 - 1 = k - q + 3 * (r - (t + 1)) + min q (histAt k r q sched leftVal ref t).2.2 + 1 := by
              dsimp only [B, capCnt]; simp only [ht_le', hug, ↓reduceIte]; omega
            have hchi := agreeOn_chi_guard hk_pos (agreeOn_symm hmix) (by dsimp only [B]; omega)
              (by rw [hBprev_eq]; simpa using hguard1)
            have hB_le : B (t + 1) ≤ B t - 1 - 1 := by
              dsimp only [B, capCnt]; simp only [htle, ht_le', hug, ↓reduceIte]; omega
            exact agreeOn_symm (agreeOn_mono hL_step hB_le hchi)
          · have hsame : capCnt (t + 1) = capCnt t := by
              cases hug : useGuard
              · simp [capCnt, hug]
              · dsimp only [capCnt]
                simp only [hug, ↓reduceIte]
                have hmono := histAt_cnt_mono k r q sched leftVal ref t (t + 1) (by omega)
                have hadd := histAt_cnt_le_add k r q sched leftVal ref t (t + 1) (by omega)
                by_cases h4 : t + 1 = 4
                · rw [histAt_succ]; dsimp only [histStep]; simp [h4]
                · by_contra hne
                  apply hhit
                  refine ⟨hug, h4, ?_⟩
                  dsimp only [capCnt]; simp only [hug, ↓reduceIte]; omega
            have hchi := agreeOn_chi hk_pos hmix
            have hB_le : B (t + 1) ≤ B t - 1 - 2 := by
              dsimp only [B]; simp only [htle, ht_le', ↓reduceIte]; omega
            exact agreeOn_mono hL_step hB_le hchi
        · have hchi := agreeOn_chi hk_pos hmix
          have hB_le : B (t + 1) ≤ B t - 1 - 2 := by
            dsimp only [B]
            by_cases ht_eq : t = ell
            · subst ht_eq; simp only [htle, le_rfl, ↓reduceIte]; omega
            · have hnot : ¬ (t ≤ ell) := by omega
              simp only [htle, hnot, ↓reduceIte]; omega
          exact agreeOn_mono hL_step hB_le hchi
      rw [stateAt_succ, stateAt_succ]
      unfold stepK
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact agreeOn_xor_const (agreeOn_xor hchi_agree hkey_agree)
  let p := idx + (2 * r - 2)
  have hp_lo : z ≤ p := by dsimp only [p, z, h]; omega
  have hp_lt_k : p < k := by dsimp only [p]; split_ifs at hidx_hi <;> omega
  have hprev := hst (r - 1) le_rfl
  have hmix := agreeOn_mix (gap := 1) (by omega) (by omega)
    (stateAt_lt sched false wCur leftVal hleft (r - 1))
    (stateAt_lt sched false keyVal leftVal hleft (r - 1)) hprev
  have hLr1 : L (r - 1) + 1 = p := by
    dsimp only [L, p]
    have hgt2 : ¬ (r - 1 ≤ 2) := by omega
    simp only [hgt2, ↓reduceIte]
    omega
  have hchi_p : (chiK k (mixK k 1 (stateAt k r sched false wCur leftVal (r - 1)))).testBit p =
      (chiK k (mixK k 1 (stateAt k r sched false keyVal leftVal (r - 1)))).testBit p := by
    by_cases hlt : p < B (r - 1) - 1 - 2
    · have h1 := agreeOn_chi hk_pos hmix p (by omega) hlt
      rwa [Nat.mod_eq_of_lt hp_lt_k] at h1
    · -- Only possible when useGuard = true, r = ell, and q-th hit happens at round r!
      have hug : useGuard = true := by
        cases hug' : useGuard
        · simp only [hug', Bool.false_eq_true, ↓reduceIte] at hidx_hi
          dsimp only [B, capCnt, p] at hlt
          simp only [hug', ↓reduceIte, Bool.false_eq_true] at hlt
          omega
        · rfl
      have hq_ell := hguard_ok hug
      have hr_eq_ell : r = ell := by
        dsimp only [B, capCnt] at hlt
        simp only [hug, ↓reduceIte] at hlt
        by_contra hne
        have hnot : ¬ (r - 1 ≤ ell) ∨ r - 1 = ell := by omega
        rcases hnot with h1 | h2
        · simp only [h1, ↓reduceIte] at hlt; omega
        · rw [h2] at hlt; simp only [le_rfl, ↓reduceIte] at hlt; omega
      have hinc : min q (histAt k r q sched leftVal ref r).2.2 =
          min q (histAt k r q sched leftVal ref (r - 1)).2.2 + 1 := by
        have hr1_le : r - 1 ≤ ell := by omega
        dsimp only [B, capCnt] at hlt
        simp only [hr1_le, hug, ↓reduceIte] at hlt
        have hle1 := histAt_cnt_le_add k r q sched leftVal ref (r - 1) r (by omega)
        rw [← hr_eq_ell] at hq_ell
        omega
      have hguard1 := hguard r (by omega) (by omega) (by omega) hinc
      have hBprev_eq : B (r - 1) - 1 - 1 = k - q + 3 * (r - r) + min q (histAt k r q sched leftVal ref (r - 1)).2.2 + 1 := by
        dsimp only [B, capCnt]; simp only [show r - 1 ≤ ell by omega, hug, ↓reduceIte]; omega
      have hchi := agreeOn_chi_guard hk_pos (agreeOn_symm hmix) (by dsimp only [B]; omega)
        (by rw [hBprev_eq]; simpa using hguard1)
      have hp_lt_guard : p < B (r - 1) - 1 - 1 := by
        dsimp only [B, capCnt]; simp only [show r - 1 ≤ ell by omega, hug, ↓reduceIte]
        rw [← hr_eq_ell] at hq_ell; omega
      have h1 := hchi p (by omega) hp_lt_guard
      rw [Nat.mod_eq_of_lt hp_lt_k] at h1
      exact h1.symm
  -- Compute bit idx of wNext and match keyVal.testBit idx!
  have hta_bit : taVal.testBit (p - z) = (stateAt k r sched false keyVal leftVal r).testBit p := by
    rw [← hpass_left, Nat.testBit_shiftRight, show z + (p - z) = p by omega]
  have hkey_p : (stateAt k r sched false keyVal leftVal r).testBit p =
      xor (xor ((chiK k (mixK k 1 (stateAt k r sched false keyVal leftVal (r - 1)))).testBit p)
        (keyVal.testBit idx)) ((sched r).val.testBit p) := by
    rw [stateAt_r_eq (by omega : 0 < r)]
    unfold stepK
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor]
    congr 1; congr 1
    have hp_mod : p % k = p := Nat.mod_eq_of_lt hp_lt_k
    rw [← hp_mod, testBit_rotK hk_pos (2 * (r - 1)) keyVal hkey p,
      Nat.mod_eq_of_lt (by omega : 2 * (r - 1) < k)]
    have hidx_mod : (p + (k - 2 * (r - 1))) % k = idx := by
      rw [show p + (k - 2 * (r - 1)) = idx + k by dsimp only [p]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt_k]
    rw [hidx_mod]
  have hbit_idx : wNext.testBit idx = keyVal.testBit idx := by
    dsimp only [wNext, rowRecoverStep]
    rw [testBit_setBitK]
    simp only [↓reduceIte]
    change xor (xor ((chiK k (mixK k 1 (stateAt k r sched false wCur leftVal (r - 1)))).testBit p)
      ((sched r).val.testBit p)) (taVal.testBit (p - z)) = keyVal.testBit idx
    rw [hchi_p, hta_bit, hkey_p]
    cases (chiK k (mixK k 1 (stateAt k r sched false keyVal leftVal (r - 1)))).testBit p <;>
    cases keyVal.testBit idx <;> cases (sched r).val.testBit p <;> rfl
  -- Prove AgreeOn k wNext keyVal idx (k + 3*r - q - 1)
  intro j hj1 hj2
  by_cases hjeq : j = idx
  · subst hjeq; rw [Nat.mod_eq_of_lt hidx_lt_k]; exact hbit_idx
  · have hmod_ne : j % k ≠ idx := by
      by_cases hjk : j < k
      · rw [Nat.mod_eq_of_lt hjk]; omega
      · have hsub : j % k = j - k := by
          conv_lhs => rw [show j = (j - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
    rw [hother (j % k) (Nat.mod_lt j hk_pos) hmod_ne]
    exact hagree j (by omega) hj2

private lemma colRecoverStep_correct {k r q : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r) (hr5 : 5 ≤ r)
    (sched : Nat → Fin (2 ^ k)) (rightVal tbVal keyVal wCur : Nat)
    (hright : rightVal < 2 ^ k) (hkey : keyVal < 2 ^ k) (hw : wCur < 2 ^ k)
    (hpass_right : stateAt k r sched true keyVal rightVal r >>> (k - (k + 1) / 2) = tbVal)
    (idx : Nat)
    (hidx_lo : 3 * r - q - 1 ≤ idx)
    (hidx_hi : idx < k - (2 * r - 2) - min ((k + 1) / 2) (k - (5 * r - 3)))
    (hagree : AgreeOn k wCur keyVal (idx + 1) (k + 3 * r - q - 1)) :
    let wNext := colRecoverStep k r (k - (k + 1) / 2) sched rightVal tbVal wCur idx
    wNext < 2 ^ k ∧
    AgreeOn k wNext keyVal idx (k + 3 * r - q - 1) ∧
    (∀ j < k, j ≠ idx → wNext.testBit j = wCur.testBit j) := by
  intro wNext
  have hk_pos : 0 < k := by omega
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let a := min h (k - u)
  let g := z - u
  have hmid_eq : k - (2 * r - 2) - a = 3 * r - q - 1 + (q + g) := by dsimp only [a, g, h, z, u]; omega
  have hcol_right : 7 * r + q + g ≤ k + 2 := by dsimp only [g, z, h, u]; omega
  have hcol_top : 6 * r + g ≤ k := by dsimp only [g, z, h, u]; omega
  have hidx_lt_k : idx < k := by omega
  have hwNext_lt : wNext < 2 ^ k := setBitK_lt hw hidx_lt_k _
  have hother : ∀ j < k, j ≠ idx → wNext.testBit j = wCur.testBit j := fun j _ hne => by
    dsimp only [wNext, colRecoverStep]
    rw [testBit_setBitK]
    simp [hne]
  refine ⟨hwNext_lt, ?_, hother⟩
  let Bc : Nat → Nat := fun t => k + 3 * r - q + 2 - 4 * t
  have hst : ∀ t : Nat, t ≤ r - 1 →
      AgreeOn k (stateAt k r sched true wCur rightVal t)
        (stateAt k r sched true keyVal rightVal t) (colL idx t) (Bc t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [stateAt_zero, stateAt_zero]
      dsimp only [colL, Bc]
      simp only [mul_zero, Nat.sub_zero]
      have hrot := agreeOn_rot (s := 3) hk_pos hw hkey hagree
      rw [Nat.mod_eq_of_lt (by omega : 3 < k)] at hrot
      exact agreeOn_xor_const (agreeOn_mono (by omega) (by omega) hrot)
    | succ t ih =>
      intro ht_le
      have hprev := ih (by omega)
      have hmix := agreeOn_mix (gap := 2) (by omega) (by omega)
        (stateAt_lt sched true wCur rightVal hright t)
        (stateAt_lt sched true keyVal rightVal hright t) hprev
      have hchi := agreeOn_chi hk_pos hmix
      have hL_step : colL idx t + 2 ≤ colL idx (t + 1) := by
        cases t with
        | zero => simp [colL]
        | succ t' =>
          cases t' with
          | zero => simp [colL]
          | succ t'' => simp [colL]; omega
      have hB_step : Bc (t + 1) ≤ Bc t - 2 - 2 := by dsimp only [Bc]; omega
      have hchi_agree := agreeOn_mono hL_step hB_step hchi
      have hkey_L : (idx + 1) + (3 * (t + 1) + 1) % k ≤ colL idx (t + 1) := by
        rw [Nat.mod_eq_of_lt (by omega : 3 * (t + 1) + 1 < k)]
        cases t with
        | zero => simp [colL]
        | succ t' =>
          cases t' with
          | zero => simp [colL]
          | succ t'' => simp [colL]; omega
      have hkey_B : Bc (t + 1) ≤ k + 3 * r - q - 1 + (3 * (t + 1) + 1) % k := by
        rw [Nat.mod_eq_of_lt (by omega : 3 * (t + 1) + 1 < k)]
        dsimp only [Bc]; omega
      have hkey_agree : AgreeOn k (rotK k (3 * (t + 1) + 1) wCur) (rotK k (3 * (t + 1) + 1) keyVal)
          (colL idx (t + 1)) (Bc (t + 1)) :=
        agreeOn_mono hkey_L hkey_B (agreeOn_rot hk_pos hw hkey hagree)
      rw [stateAt_succ, stateAt_succ]
      unfold stepK
      simp only [↓reduceIte]
      exact agreeOn_xor_const (agreeOn_xor hchi_agree hkey_agree)
  let p := idx + (3 * r + 1)
  have hp_lo : z ≤ p := by dsimp only [p, z, h]; omega
  have hp_lt_k : p < k := by dsimp only [p]; omega
  have hprev := hst (r - 1) le_rfl
  have hmix := agreeOn_mix (gap := 2) (by omega) (by omega)
    (stateAt_lt sched true wCur rightVal hright (r - 1))
    (stateAt_lt sched true keyVal rightVal hright (r - 1)) hprev
  have hchi := agreeOn_chi hk_pos hmix
  have hL_le : colL idx (r - 1) + 2 ≤ p := by
    have hr2 : r - 1 = (r - 3) + 2 := by omega
    rw [hr2]; simp [colL, p]; omega
  have hB_lt : p < Bc (r - 1) - 2 - 2 := by dsimp only [Bc, p]; omega
  have hchi_p : (chiK k (mixK k 2 (stateAt k r sched true wCur rightVal (r - 1)))).testBit p =
      (chiK k (mixK k 2 (stateAt k r sched true keyVal rightVal (r - 1)))).testBit p := by
    have h1 := hchi p hL_le hB_lt
    rwa [Nat.mod_eq_of_lt hp_lt_k] at h1
  have htb_bit : tbVal.testBit (p - z) = (stateAt k r sched true keyVal rightVal r).testBit p := by
    rw [← hpass_right, Nat.testBit_shiftRight, show z + (p - z) = p by omega]
  have hkey_p : (stateAt k r sched true keyVal rightVal r).testBit p =
      xor (xor ((chiK k (mixK k 2 (stateAt k r sched true keyVal rightVal (r - 1)))).testBit p)
        (keyVal.testBit idx)) ((sched (2 * r)).val.testBit p) := by
    rw [stateAt_r_eq (by omega : 0 < r)]
    unfold stepK
    simp only [↓reduceIte, Nat.testBit_xor, show r + r = 2 * r by omega]
    congr 1; congr 1
    have hp_mod : p % k = p := Nat.mod_eq_of_lt hp_lt_k
    rw [← hp_mod, testBit_rotK hk_pos (3 * r + 1) keyVal hkey p,
      Nat.mod_eq_of_lt (by omega : 3 * r + 1 < k)]
    have hidx_mod : (p + (k - (3 * r + 1))) % k = idx := by
      rw [show p + (k - (3 * r + 1)) = idx + k by dsimp only [p]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt_k]
    rw [hidx_mod]
  have hbit_idx : wNext.testBit idx = keyVal.testBit idx := by
    dsimp only [wNext, colRecoverStep]
    rw [testBit_setBitK]
    simp only [↓reduceIte]
    change xor (xor ((chiK k (mixK k 2 (stateAt k r sched true wCur rightVal (r - 1)))).testBit p)
      ((sched (2 * r)).val.testBit p)) (tbVal.testBit (p - z)) = keyVal.testBit idx
    rw [hchi_p, htb_bit, hkey_p]
    cases (chiK k (mixK k 2 (stateAt k r sched true keyVal rightVal (r - 1)))).testBit p <;>
    cases keyVal.testBit idx <;> cases (sched (2 * r)).val.testBit p <;> rfl
  intro j hj1 hj2
  by_cases hjeq : j = idx
  · subst hjeq; rw [Nat.mod_eq_of_lt hidx_lt_k]; exact hbit_idx
  · have hmod_ne : j % k ≠ idx := by
      by_cases hjk : j < k
      · rw [Nat.mod_eq_of_lt hjk]; omega
      · have hsub : j % k = j - k := by
          conv_lhs => rw [show j = (j - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
    rw [hother (j % k) (Nat.mod_lt j hk_pos) hmod_ne]
    exact hagree j (by omega) hj2

-- Pure key recovery function (unified for both hits < q and hits ≥ q!)
private def recoverKey (k r q : Nat) (sched : Nat → Fin (2 ^ k))
    (leftVal rightVal taVal tbVal tag extra : Nat) (hitsLtQ : Bool) : Nat :=
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let start := k - (2 * r - 2)
  let a := min h (k - u)
  let w0 := foldOr (fun j =>
    if start ≤ j then tag.testBit (j - start)
    else if j < 3 * r - q - 1 then tag.testBit (j + (2 * r - 2))
    else if hitsLtQ && (start - q ≤ j) then extra.testBit (j - (start - q))
    else false) k
  let w1 := (List.range a).foldl (fun w step =>
    let idx := start - 1 - step
    if hitsLtQ && (start - q ≤ idx) then w
    else rowRecoverStep k r z sched leftVal taVal w idx) w0
  let colCount := start - a - (3 * r - q - 1)
  (List.range colCount).foldl (fun w step =>
    let idx := start - a - 1 - step
    colRecoverStep k r z sched rightVal tbVal w idx) w1

private lemma recoverKey_preserves {k r q : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r) (hr5 : 5 ≤ r)
    (sched : Nat → Fin (2 ^ k)) (leftVal rightVal taVal tbVal tag extra : Nat) (hitsLtQ : Bool)
    (htag : tag < 2 ^ (5 * r - 3 - q)) (hextra : extra < 2 ^ q) :
    let start := k - (2 * r - 2)
    let w := recoverKey k r q sched leftVal rightVal taVal tbVal tag extra hitsLtQ
    w < 2 ^ k ∧
    rotK k (k - start % k) w % 2 ^ (5 * r - 3 - q) = tag ∧
    (hitsLtQ = true → (w >>> (start - q)) % 2 ^ q = extra) := by
  intro start w
  have hk_pos : 0 < k := by omega
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let a := min h (k - u)
  let w0 := foldOr (fun j =>
    if start ≤ j then tag.testBit (j - start)
    else if j < 3 * r - q - 1 then tag.testBit (j + (2 * r - 2))
    else if hitsLtQ && (start - q ≤ j) then extra.testBit (j - (start - q))
    else false) k
  let w1 := (List.range a).foldl (fun w_ step =>
    let idx := start - 1 - step
    if hitsLtQ && (start - q ≤ idx) then w_
    else rowRecoverStep k r z sched leftVal taVal w_ idx) w0
  let colCount := start - a - (3 * r - q - 1)
  have hw0_lt : w0 < 2 ^ k := (foldOr_spec _ k).1
  have hrow_pres : ∀ m ≤ a,
      let wm := (List.range m).foldl (fun w_ step =>
        let idx := start - 1 - step
        if hitsLtQ && (start - q ≤ idx) then w_
        else rowRecoverStep k r z sched leftVal taVal w_ idx) w0
      wm < 2 ^ k ∧
      (∀ j < k, (start ≤ j ∨ j < 3 * r - q - 1 ∨ (hitsLtQ = true ∧ start - q ≤ j)) →
        wm.testBit j = w0.testBit j) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hw0_lt, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlt, hbit⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl]
      set idx := start - 1 - m
      have hidx_lt : idx < k := by dsimp only [idx, start]; omega
      split_ifs with hskip
      · exact ⟨hlt, hbit⟩
      · refine ⟨setBitK_lt hlt hidx_lt _, ?_⟩
        intro j hj hcond
        dsimp only [rowRecoverStep]
        rw [testBit_setBitK]
        have hne : j ≠ idx := by
          rcases hcond with h1 | h2 | ⟨h3, h4⟩
          · dsimp only [idx]; omega
          · dsimp only [idx, start, a, h, u]; omega
          · intro heq; subst heq
            have : (hitsLtQ && decide (start - q ≤ idx)) = true := by simp [h3, h4]
            exact hskip this
        simp only [hne, ↓reduceIte]
        exact hbit j hj hcond
  obtain ⟨hw1_lt, hw1_bit⟩ := hrow_pres a le_rfl
  have hcol_pres : ∀ m ≤ colCount,
      let wm := (List.range m).foldl (fun w_ step =>
        let idx := start - a - 1 - step
        colRecoverStep k r z sched rightVal tbVal w_ idx) w1
      wm < 2 ^ k ∧
      (∀ j < k, (start ≤ j ∨ j < 3 * r - q - 1 ∨ (hitsLtQ = true ∧ start - q ≤ j)) →
        wm.testBit j = w1.testBit j) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hw1_lt, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlt, hbit⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl]
      set idx := start - a - 1 - m
      have hidx_lt : idx < k := by dsimp only [idx, start]; omega
      refine ⟨setBitK_lt hlt hidx_lt _, ?_⟩
      intro j hj hcond
      dsimp only [colRecoverStep]
      rw [testBit_setBitK]
      have hne : j ≠ idx := by
        rcases hcond with h1 | h2 | ⟨_, h4⟩
        · dsimp only [idx]; omega
        · dsimp only [idx, colCount]; omega
        · dsimp only [idx, start, a, h, u]; omega
      simp only [hne, ↓reduceIte]
      exact hbit j hj hcond
  obtain ⟨hw_lt, hw_bit⟩ := hcol_pres colCount le_rfl
  have hw_eq : w = (List.range colCount).foldl (fun w_ step =>
      let idx := start - a - 1 - step
      colRecoverStep k r z sched rightVal tbVal w_ idx) w1 := rfl
  refine ⟨hw_lt, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases him : i < 5 * r - 3 - q
    · rw [decide_eq_true him, Bool.true_and]
      have hst : start % k = start := Nat.mod_eq_of_lt (by dsimp only [start]; omega)
      rw [hst]
      have hrot := testBit_rotK hk_pos (k - start) w hw_lt i
      rw [Nat.mod_eq_of_lt (by omega : i < k), Nat.mod_eq_of_lt (by dsimp only [start]; omega : k - start < k),
        show k - (k - start) = start by dsimp only [start]; omega] at hrot
      rw [hrot, hw_eq]
      by_cases h1 : i < 2 * r - 2
      · have hmod : (i + start) % k = i + start := Nat.mod_eq_of_lt (by dsimp only [start]; omega)
        rw [hmod, hw_bit (i + start) (by dsimp only [start]; omega) (Or.inl (by omega)),
          hw1_bit (i + start) (by dsimp only [start]; omega) (Or.inl (by omega))]
        dsimp only [w0]
        rw [(foldOr_spec _ k).2 (i + start)]
        simp only [show i + start < k by dsimp only [start]; omega, show start ≤ i + start by omega,
          ↓reduceIte, Nat.add_sub_cancel]
      · have hmod : (i + start) % k = i - (2 * r - 2) := by
          rw [show i + start = (i - (2 * r - 2)) + k by dsimp only [start]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt_lo : i - (2 * r - 2) < 3 * r - q - 1 := by omega
        rw [hmod, hw_bit _ (by omega) (Or.inr (Or.inl hlt_lo)),
          hw1_bit _ (by omega) (Or.inr (Or.inl hlt_lo))]
        dsimp only [w0]
        rw [(foldOr_spec _ k).2 _]
        have hnot : ¬ (start ≤ i - (2 * r - 2)) := by dsimp only [start]; omega
        simp only [show i - (2 * r - 2) < k by omega, hnot, hlt_lo, ↓reduceIte,
          show i - (2 * r - 2) + (2 * r - 2) = i by omega]
    · rw [decide_eq_false him, Bool.false_and]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le htag (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro hltq
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hiq : i < q
    · rw [decide_eq_true hiq, Bool.true_and, Nat.testBit_shiftRight, hw_eq]
      have hj_lt : start - q + i < k := by dsimp only [start]; omega
      have hcond : start ≤ start - q + i ∨ start - q + i < 3 * r - q - 1 ∨
          (hitsLtQ = true ∧ start - q ≤ start - q + i) := Or.inr (Or.inr ⟨hltq, by omega⟩)
      rw [hw_bit _ hj_lt hcond, hw1_bit _ hj_lt hcond]
      dsimp only [w0]
      rw [(foldOr_spec _ k).2 _]
      have h1 : ¬ (start ≤ start - q + i) := by omega
      have h2 : ¬ (start - q + i < 3 * r - q - 1) := by dsimp only [start]; omega
      simp only [hj_lt, h1, h2, hltq, show start - q ≤ start - q + i by omega,
        decide_true, Bool.and_true, ↓reduceIte, Nat.add_sub_cancel_left]
    · rw [decide_eq_false hiq, Bool.false_and]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hextra (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma recoverKey_exact {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (leftVal rightVal taVal tbVal keyVal : Nat)
    (hleft : leftVal < 2 ^ k) (hright : rightVal < 2 ^ k) (hkey : keyVal < 2 ^ k)
    (hpass_left : stateAt k r sched false keyVal leftVal r >>> (k - (k + 1) / 2) = taVal)
    (hpass_right : stateAt k r sched true keyVal rightVal r >>> (k - (k + 1) / 2) = tbVal) :
    let start := k - (2 * r - 2)
    let tag := rotK k (k - start % k) keyVal % 2 ^ (5 * r - 3 - q)
    let hits := (histAt k r q sched leftVal (rotK k start tag) ell).2.2
    let hitsLtQ := decide (hits < q)
    let extra := if hitsLtQ then (keyVal >>> (start - q)) % 2 ^ q else 0
    recoverKey k r q sched leftVal rightVal taVal tbVal tag extra hitsLtQ = keyVal := by
  intro start tag hits hitsLtQ extra
  have hk_pos : 0 < k := by omega
  have hr5 : 5 ≤ r := by omega
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let a := min h (k - u)
  let ref := rotK k start tag
  have htag_lt : tag < 2 ^ (5 * r - 3 - q) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have htag_k : tag < 2 ^ k := lt_of_lt_of_le htag_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have href_lt : ref < 2 ^ k := rotK_lt k start tag
  have hstart_lt : start < k := by dsimp only [start]; omega
  -- keyVal agrees with ref on [start, k + 3*r - q - 1)
  have hkey_ref : AgreeOn k keyVal ref start (k + 3 * r - q - 1) := by
    intro j hj1 hj2
    have hlen : j - start < 5 * r - 3 - q := by dsimp only [start]; omega
    have hproj_bit : (rotK k (k - start % k) keyVal).testBit (j - start) = tag.testBit (j - start) := by
      dsimp only [tag]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlen, Bool.true_and]
    have hw_rot : (rotK k (k - start % k) keyVal).testBit (j - start) = keyVal.testBit (j % k) := by
      rw [Nat.mod_eq_of_lt hstart_lt]
      have h1 := testBit_rotK hk_pos (k - start) keyVal hkey (j - start)
      rw [Nat.mod_eq_of_lt (by omega : j - start < k),
        Nat.mod_eq_of_lt (by omega : k - start < k), show k - (k - start) = start by omega,
        show j - start + start = j by omega] at h1
      exact h1
    have href_bit : ref.testBit (j % k) = tag.testBit (j - start) := by
      dsimp only [ref]
      rw [testBit_rotK hk_pos start tag htag_k j, Nat.mod_eq_of_lt hstart_lt]
      have hsub : (j + (k - start)) % k = j - start := by
        rw [show j + (k - start) = (j - start) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
    rw [← hw_rot, hproj_bit, href_bit]
  -- Initial word w0
  let w0 := foldOr (fun j =>
    if start ≤ j then tag.testBit (j - start)
    else if j < 3 * r - q - 1 then tag.testBit (j + (2 * r - 2))
    else if hitsLtQ && (start - q ≤ j) then extra.testBit (j - (start - q))
    else false) k
  have hw0_lt : w0 < 2 ^ k := (foldOr_spec _ k).1
  have hw0_agree : AgreeOn k w0 keyVal (start - if hitsLtQ then q else 0) (k + 3 * r - q - 1) := by
    intro j hj1 hj2
    by_cases hjs : start ≤ j
    · rw [hkey_ref j hjs hj2]
      by_cases hjk : j < k
      · rw [Nat.mod_eq_of_lt hjk]
        dsimp only [w0]
        rw [(foldOr_spec _ k).2 j]
        simp only [hjk, hjs, ↓reduceIte]
        have hrefj := testBit_rotK hk_pos start tag htag_k j
        rw [Nat.mod_eq_of_lt hjk, Nat.mod_eq_of_lt hstart_lt] at hrefj
        dsimp only [ref]
        rw [hrefj]
        congr 1
        rw [show j + (k - start) = (j - start) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : j % k = j - k := by
          conv_lhs => rw [show j = (j - k) + k by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        dsimp only [w0]
        rw [(foldOr_spec _ k).2 (j - k)]
        have h1 : j - k < k := by omega
        have h2 : ¬ (start ≤ j - k) := by dsimp only [start]; omega
        have h3 : j - k < 3 * r - q - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        dsimp only [ref]
        have hrefj := testBit_rotK hk_pos start tag htag_k j
        rw [hmod, Nat.mod_eq_of_lt hstart_lt] at hrefj
        rw [hrefj]
        congr 1
        rw [show j + (k - start) = (j - k + (2 * r - 2)) + k by dsimp only [start]; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hltq : hitsLtQ = true := by
        cases hq' : hitsLtQ
        · simp [hq'] at hj1; omega
        · rfl
      have hjk : j < k := by omega
      rw [Nat.mod_eq_of_lt hjk]
      dsimp only [w0]
      rw [(foldOr_spec _ k).2 j]
      have h1 : ¬ (j < 3 * r - q - 1) := by dsimp only [start] at hj1; simp [hltq] at hj1; omega
      have h2 : start - q ≤ j := by simp [hltq] at hj1; omega
      simp only [hjk, hjs, h1, hltq, h2, decide_true, Bool.and_true, ↓reduceIte, extra,
        Nat.testBit_mod_two_pow, show j - (start - q) < q by omega, Bool.true_and,
        Nat.testBit_shiftRight, show start - q + (j - (start - q)) = j by omega]
  -- Row sweep invariant: after m steps (m ≤ a), AgreeOn k wm keyVal (min (start - if hitsLtQ then q else 0) (start - m)) (k + 3*r - q - 1)
  let rowFn : Nat → Nat → Nat := fun w_ step =>
    let idx := start - 1 - step
    if hitsLtQ && (start - q ≤ idx) then w_
    else rowRecoverStep k r z sched leftVal taVal w_ idx
  have hrow_inv : ∀ m ≤ a,
      let wm := (List.range m).foldl rowFn w0
      wm < 2 ^ k ∧
      AgreeOn k wm keyVal (min (start - if hitsLtQ then q else 0) (start - m)) (k + 3 * r - q - 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
      exact ⟨hw0_lt, agreeOn_mono (by omega) le_rfl hw0_agree⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlt, hag⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl, rowFn]
      set idx := start - 1 - m
      by_cases hskip : (hitsLtQ && decide (start - q ≤ idx)) = true
      · simp only [hskip, ↓reduceIte]
        have hltq : hitsLtQ = true := by
          cases hq' : hitsLtQ
          · rw [hq'] at hskip; simp at hskip
          · rfl
        have hge : start - q ≤ idx := by simpa [hltq] using hskip
        exact ⟨hlt, agreeOn_mono (by simp only [hltq, ↓reduceIte]; dsimp only [idx] at hge; omega) le_rfl hag⟩
      · simp only [hskip, ↓reduceIte]
        have hidx_hi : idx < start - if !hitsLtQ then 0 else q := by
          cases hq' : hitsLtQ
          · simp only [hq', Bool.not_false, ↓reduceIte, Nat.sub_zero]; dsimp only [idx]; omega
          · simp only [hq', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have : ¬ (start - q ≤ idx) := by simpa [hq'] using hskip
            omega
        have hag' : AgreeOn k ((List.range m).foldl rowFn w0) keyVal (idx + 1) (k + 3 * r - q - 1) := by
          refine agreeOn_mono ?_ le_rfl hag
          dsimp only [idx]; omega
        have hstep := rowRecoverStep_correct hq hqr h7r hell5 hellr h5ell sched leftVal taVal keyVal
          ((List.range m).foldl rowFn w0) ref hleft hkey hlt href_lt hpass_left hkey_ref (!hitsLtQ)
          (by intro hnh; dsimp only [hitsLtQ] at hnh; simp at hnh; exact hnh)
          idx (by dsimp only [idx, start, a, h, u]; omega) hidx_hi hag'
        exact ⟨hstep.1, agreeOn_mono (by cases hq' : hitsLtQ <;> simp [hq'] at hidx_hi ⊢ <;> dsimp only [idx] at hidx_hi ⊢ <;> omega) le_rfl hstep.2.1⟩
  obtain ⟨hw1_lt, hw1_ag⟩ := hrow_inv a le_rfl
  have ha_ge_q : q ≤ a := by dsimp only [a, h, u]; omega
  have hw1_ag' : AgreeOn k ((List.range a).foldl rowFn w0) keyVal (start - a) (k + 3 * r - q - 1) :=
    agreeOn_mono (by split_ifs <;> omega) le_rfl hw1_ag
  -- Col sweep invariant
  let colCount := start - a - (3 * r - q - 1)
  let colFn : Nat → Nat → Nat := fun w_ step =>
    let idx := start - a - 1 - step
    colRecoverStep k r z sched rightVal tbVal w_ idx
  have hcol_inv : ∀ m ≤ colCount,
      let wm := (List.range m).foldl colFn ((List.range a).foldl rowFn w0)
      wm < 2 ^ k ∧
      AgreeOn k wm keyVal (start - a - m) (k + 3 * r - q - 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
      exact ⟨hw1_lt, hw1_ag'⟩
    | succ m ih =>
      intro hm
      obtain ⟨hlt, hag⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl, colFn]
      set idx := start - a - 1 - m
      have hstep := colRecoverStep_correct hq hqr h7r h6r hr5 sched rightVal tbVal keyVal
        ((List.range m).foldl colFn ((List.range a).foldl rowFn w0)) hright hkey hlt hpass_right
        idx (by dsimp only [idx, colCount]; omega) (by dsimp only [idx, start, a, h, u]; omega)
        (agreeOn_mono (by dsimp only [idx]; omega) le_rfl hag)
      exact ⟨hstep.1, agreeOn_mono (by dsimp only [idx]; omega) le_rfl hstep.2.1⟩
  obtain ⟨hfin_lt, hfin_ag⟩ := hcol_inv colCount le_rfl
  have hstart_eq : start - a - colCount = 3 * r - q - 1 := by dsimp only [colCount, start, a, h, u]; omega
  rw [hstart_eq] at hfin_ag
  exact eq_of_agreeOn_full hk_pos hfin_lt hkey (by omega) hfin_ag

private lemma recoverKey_lt {k r q : Nat}
    (h7r : 7 * r + q ≤ k) (hr5 : 5 ≤ r)
    (sched : Nat → Fin (2 ^ k)) (leftVal rightVal taVal tbVal tag extra : Nat) (hitsLtQ : Bool) :
    recoverKey k r q sched leftVal rightVal taVal tbVal tag extra hitsLtQ < 2 ^ k := by
  unfold recoverKey
  dsimp only
  have h1 : ∀ (a : Nat) (w : Nat), w < 2 ^ k →
      (List.range a).foldl (fun w_ step =>
        let idx := k - (2 * r - 2) - 1 - step
        if hitsLtQ && (k - (2 * r - 2) - q ≤ idx) then w_
        else rowRecoverStep k r (k - (k + 1) / 2) sched leftVal taVal w_ idx) w < 2 ^ k := by
    intro a w hw
    induction a with
    | zero => exact hw
    | succ a ih =>
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      split_ifs
      · exact ih
      · exact setBitK_lt ih (by omega) _
  have h2 : ∀ (c : Nat) (w : Nat), w < 2 ^ k →
      (List.range c).foldl (fun w_ step =>
        let idx := k - (2 * r - 2) - min ((k + 1) / 2) (k - (5 * r - 3)) - 1 - step
        colRecoverStep k r (k - (k + 1) / 2) sched rightVal tbVal w_ idx) w < 2 ^ k := by
    intro c w hw
    induction c with
    | zero => exact hw
    | succ c ih =>
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      exact setBitK_lt ih (by omega) _
  exact h2 _ _ (h1 _ _ (foldOr_spec _ k).1)

-- Complete pure decoder!
private def pureDecode (k r q ell : Nat) (sched : Nat → Fin (2 ^ k))
    (leftVal rightVal taVal tbVal addrVal : Nat) : Bool × Nat :=
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let tries := ell - 1
  let lowLen := u - q - tries
  let slots := 2 ^ lowLen * dpVal q tries 0
  let inRange := decide (addrVal < slots)
  let rest := addrVal % 2 ^ lowLen
  let idx := addrVal / 2 ^ lowLen
  let unrk := unrankHigh q tries idx
  let extra := unrk.1
  let ones := unrk.2.1
  let code := unrk.2.2
  let hitsLtQ := decide (ones < q)
  let tag := invertHistory k r q ell sched leftVal rest code
  let w := recoverKey k r q sched leftVal rightVal taVal tbVal tag extra hitsLtQ
  let okL := decide (stateAt k r sched false w leftVal r >>> z = taVal)
  let okR := decide (stateAt k r sched true w rightVal r >>> z = tbVal)
  let live := inRange && okL && okR
  (live, if live then w else 0)

private lemma pureDecode_spec {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (sched : Nat → Fin (2 ^ k)) (leftName rightName : Fin (2 ^ k))
    (ta tb : Fin (2 ^ ((k + 1) / 2))) :
    let h := (k + 1) / 2
    let z := k - h
    let u := 5 * r - 3
    let tries := ell - 1
    let slots := 2 ^ (u - q - tries) * dpVal q tries 0
    let width := Nat.clog 2 slots
    let passes := fun raw : Nat =>
      stateAt k r sched false raw leftName.val r >>> z = ta.val ∧
      stateAt k r sched true raw rightName.val r >>> z = tb.val
    let dec := fun addr : Fin (2 ^ width) =>
      pureDecode k r q ell sched leftName.val rightName.val ta.val tb.val addr.val
    (∀ addr : Fin (2 ^ width), (dec addr).2 < 2 ^ k) ∧
    (∀ addr : Fin (2 ^ width), (dec addr).1 = true → addr.val < slots ∧ passes (dec addr).2) ∧
    (∀ addr : Fin (2 ^ width), (dec addr).1 = false → (dec addr).2 = 0) ∧
    (∀ key : Fin (2 ^ k), passes key.val →
      ∃! ticket : Fin (2 ^ width), (dec ticket).1 = true ∧ (dec ticket).2 = key.val) := by
  intro h z u tries slots width passes dec
  have hr5 : 5 ≤ r := by omega
  have hk_pos : 0 < k := by omega
  let lowLen := u - q - tries
  let start := k - (2 * r - 2)
  have hslots_le : slots ≤ 2 ^ width := Nat.le_pow_clog (by omega : 1 < 2) slots
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (dec addr).2 < 2^k
    intro addr
    dsimp only [dec, pureDecode]
    split_ifs
    · exact recoverKey_lt h7r hr5 sched _ _ _ _ _ _ _
    · exact Nat.two_pow_pos k
  · -- live = true → addr < slots ∧ passes key
    intro addr hlive
    dsimp only [dec, pureDecode] at hlive ⊢
    rw [hlive]
    simp only [↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlive
    exact ⟨hlive.1.1, hlive.1.2, hlive.2⟩
  · -- live = false → key = 0
    intro addr hlive
    dsimp only [dec, pureDecode] at hlive ⊢
    rw [hlive]; rfl
  · -- Existence and uniqueness of ticket for every passing key!
    intro key ⟨hpassL, hpassR⟩
    let tag := rotK k (k - start % k) key.val % 2 ^ (5 * r - 3 - q)
    have htag_lt : tag < 2 ^ (5 * r - 3 - q) := Nat.mod_lt _ (Nat.two_pow_pos _)
    let code := (histAt k r q sched leftName.val (rotK k start tag) ell).2.1
    have hcode_lt : code < 2 ^ tries := by
      have h1 := histAt_code_lt k r q sched leftName.val (rotK k start tag) ell
      have hnot4 : ¬ (ell < 4) := by omega
      simp only [hnot4, ↓reduceIte] at h1
      exact h1
    have hhits_eq : weightOf tries code = (histAt k r q sched leftName.val (rotK k start tag) ell).2.2 := by
      have h1 := histAt_weight k r q sched leftName.val (rotK k start tag) ell
      have hnot4 : ¬ (ell < 4) := by omega
      simp only [hnot4, ↓reduceIte] at h1
      exact h1
    let rest := extractNonPivots (5 * r - 3 - q) (isPivCode k r q ell code) tag
    have hrest_lt : rest < 2 ^ lowLen := by
      have h1 := (extractState_spec (5 * r - 3 - q) (isPivCode k r q ell code) tag).2.1
      rwa [countFalse_isPivCode hq hqr h7r hell5 hellr h5ell code] at h1
    let hits := (histAt k r q sched leftName.val (rotK k start tag) ell).2.2
    let extra := if decide (hits < q) then (key.val >>> (start - q)) % 2 ^ q else 0
    have hextra_lt : extra < leafW q (weightOf tries code) := by
      rw [hhits_eq]
      unfold leafW
      dsimp only [extra, hits]
      by_cases hlt : (histAt k r q sched leftName.val (rotK k start tag) ell).2.2 < q
      · simp only [hlt, decide_true, ↓reduceIte]; exact Nat.mod_lt _ (Nat.two_pow_pos q)
      · simp [hlt]
    obtain ⟨hrk_lt, hunrk_eq⟩ := rank_unrank_spec q tries code extra hcode_lt hextra_lt
    let addrVal := rest + 2 ^ lowLen * rankHigh q tries code extra
    have haddr_slots : addrVal < slots := by
      dsimp only [addrVal, slots]
      have h1 : 2 ^ lowLen * (rankHigh q tries code extra + 1) ≤
          2 ^ lowLen * dpVal q tries 0 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, mul_one] at h1
      change rest + 2 ^ lowLen * rankHigh q tries code extra < 2 ^ lowLen * dpVal q tries 0
      omega
    let ticket : Fin (2 ^ width) := ⟨addrVal, lt_of_lt_of_le haddr_slots hslots_le⟩
    refine ⟨ticket, ?_, ?_⟩
    · -- Verify dec ticket = (true, key.val)
      have hmod : addrVal % 2 ^ lowLen = rest := by
        dsimp only [addrVal]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrest_lt]
      have hdiv : addrVal / 2 ^ lowLen = rankHigh q tries code extra := by
        dsimp only [addrVal]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos lowLen), Nat.div_eq_of_lt hrest_lt, zero_add]
      have hinv_tag : invertHistory k r q ell sched leftName.val rest code = tag :=
        invertHistory_left_inv hq hqr h7r hell5 hellr h5ell sched leftName.val leftName.isLt tag htag_lt
      have hrec : recoverKey k r q sched leftName.val rightName.val ta.val tb.val tag extra
          (decide (hits < q)) = key.val :=
        recoverKey_exact hq hqr h7r h6r hell5 hellr h5ell sched leftName.val rightName.val
          ta.val tb.val key.val leftName.isLt rightName.isLt key.isLt hpassL hpassR
      have hdec_eq : pureDecode k r q ell sched leftName.val rightName.val ta.val tb.val addrVal =
          (true, key.val) := by
        unfold pureDecode
        dsimp only
        rw [show 5 * r - 3 - q - (ell - 1) = lowLen from rfl, hmod, hdiv, hunrk_eq]
        dsimp only
        rw [hinv_tag, hhits_eq, hrec]
        have ha' : addrVal < 2 ^ lowLen * dpVal q (ell - 1) 0 := haddr_slots
        have hl' : stateAt k r sched false key.val leftName.val r >>> (k - (k + 1) / 2) = ta.val := hpassL
        have hr' : stateAt k r sched true key.val rightName.val r >>> (k - (k + 1) / 2) = tb.val := hpassR
        simp [ha', hl', hr']
      exact ⟨congrArg Prod.fst hdec_eq, congrArg Prod.snd hdec_eq⟩
    · -- Uniqueness!
      intro ticket' ⟨hlive', hkey'⟩
      dsimp only [dec, pureDecode] at hlive' hkey'
      rw [hlive'] at hkey'
      simp only [↓reduceIte] at hkey'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlive'
      rcases hlive' with ⟨⟨hin', _⟩, _⟩
      let rest' := ticket'.val % 2 ^ lowLen
      let idx' := ticket'.val / 2 ^ lowLen
      have hrest'_lt : rest' < 2 ^ lowLen := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hidx'_lt : idx' < dpVal q tries 0 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lowLen)]
        rw [Nat.mul_comm]
        exact hin'
      let unrk' := unrankHigh q tries idx'
      let extra' := unrk'.1
      let ones' := unrk'.2.1
      let code' := unrk'.2.2
      obtain ⟨hcode'_lt, hones'_eq, hextra'_lt, hrk'_eq⟩ := unrank_spec q tries idx' hidx'_lt
      change code' < 2 ^ tries at hcode'_lt
      change ones' = weightOf tries code' at hones'_eq
      change extra' < leafW q ones' at hextra'_lt
      change rankHigh q tries code' extra' = idx' at hrk'_eq
      let tag' := invertHistory k r q ell sched leftName.val rest' code'
      obtain ⟨htag'_lt, hhist'_eq, hex'_eq⟩ := invertHistory_spec hq hqr h7r hell5 hellr h5ell
        sched leftName.val leftName.isLt rest' code' hrest'_lt hcode'_lt
      change tag' < 2 ^ (5 * r - 3 - q) at htag'_lt
      change (histAt k r q sched leftName.val (rotK k start tag') ell).2.1 = code' at hhist'_eq
      change extractNonPivots (5 * r - 3 - q) (isPivCode k r q ell code') tag' = rest' at hex'_eq
      have hextra'_q : extra' < 2 ^ q := by
        have h1 : leafW q ones' ≤ 2 ^ q := by unfold leafW; split_ifs <;> simp [Nat.one_le_two_pow]
        exact lt_of_lt_of_le hextra'_lt h1
      obtain ⟨_, hproj', htail'⟩ := recoverKey_preserves hq hqr h7r h6r hr5 sched
        leftName.val rightName.val ta.val tb.val tag' extra' (decide (ones' < q)) htag'_lt hextra'_q
      change recoverKey k r q sched leftName.val rightName.val ta.val tb.val tag' extra'
        (decide (ones' < q)) = key.val at hkey'
      rw [hkey'] at hproj' htail'
      have htag_eq : tag' = tag := hproj'.symm
      have hcode_eq : code' = code := by
        rw [← hhist'_eq, htag_eq]
      have hrest_eq : rest' = rest := by
        rw [← hex'_eq, hcode_eq, htag_eq]
      have hones_eq : ones' = hits := by
        rw [hones'_eq, hcode_eq, hhits_eq]
      have hextra_eq : extra' = extra := by
        by_cases hlt : hits < q
        · have h1 : decide (ones' < q) = true := by rw [hones_eq]; simp [hlt]
          have ht := htail' h1
          dsimp only [extra]
          simp only [hlt, decide_true, ↓reduceIte]
          exact ht.symm
        · have h1 : leafW q ones' = 1 := by unfold leafW; rw [hones_eq]; simp [hlt]
          rw [h1] at hextra'_lt
          dsimp only [extra]
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
      apply Fin.ext
      dsimp only [ticket, addrVal]
      have hdm := Nat.mod_add_div ticket'.val (2 ^ lowLen)
      rw [← hdm]
      change rest' + 2 ^ lowLen * idx' = rest + 2 ^ lowLen * rankHigh q tries code extra
      rw [hrest_eq, ← hrk'_eq, hcode_eq, hextra_eq]

/-! ## Section 5: Fan-in-2 Circuit Builder (`CB n`) and Word Combinators -/

private structure CB (n : Nat) where
  gates : List Gate
  hfan : ∀ g ∈ gates,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
  hreads : ∀ j < gates.length, ∀ i ∈ (gates.getD j ⟨.or, []⟩).inputs, i < n + j

private def CB.empty (n : Nat) : CB n :=
  { gates := [], hfan := (fun _ h => nomatch h), hreads := (fun _ h => nomatch h) }

private def CB.eval {n : Nat} (B : CB n) (xs : List Bool) (w : Nat) : Bool :=
  ((Circuit.mk B.gates 0).wires xs).getD w false

private def CB.Ext {n : Nat} (B1 B2 : CB n) : Prop :=
  B1.gates.length ≤ B2.gates.length ∧
  ∀ xs : List Bool, xs.length = n → ∀ w < n + B1.gates.length, B2.eval xs w = B1.eval xs w

private lemma CB.ext_refl {n : Nat} (B : CB n) : B.Ext B :=
  ⟨le_rfl, fun _ _ _ _ => rfl⟩

private lemma CB.ext_trans {n : Nat} {B1 B2 B3 : CB n} (h12 : B1.Ext B2) (h23 : B2.Ext B3) :
    B1.Ext B3 :=
  ⟨le_trans h12.1 h23.1, fun xs hxs w hw =>
    (h23.2 xs hxs w (by have := h12.1; omega)).trans (h12.2 xs hxs w hw)⟩

private lemma wires_len {gs : List Gate} {xs : List Bool} :
    ((Circuit.mk gs 0).wires xs).length = xs.length + gs.length := by
  unfold Circuit.wires
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma wires_append_gate (gs : List Gate) (g : Gate) (xs : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires xs =
      (Circuit.mk gs 0).wires xs ++
        [g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires xs).getD i false)] := by
  unfold Circuit.wires
  rw [List.foldl_append]
  rfl

private def CB.addGate {n : Nat} (B : CB n) (op : GateOp) (ins : List Nat)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : ins.length ≤ 2) (hins : ∀ i ∈ ins, i < n + B.gates.length) : CB n × Nat :=
  let g : Gate := ⟨op, ins⟩
  let B' : CB n :=
    { gates := B.gates ++ [g]
      hfan := fun h hh => by
        rcases List.mem_append.mp hh with h1 | h2
        · exact B.hfan h h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hop, hlen⟩
      hreads := fun j hj i hi => by
        rw [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < B.gates.length
        · have hget : (B.gates ++ [g]).getD j ⟨.or, []⟩ = B.gates.getD j ⟨.or, []⟩ := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget] at hi
          exact B.hreads j hlt i hi
        · have hjeq : j = B.gates.length := by omega
          subst hjeq
          have hget : (B.gates ++ [g]).getD B.gates.length ⟨.or, []⟩ = g := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
          rw [hget] at hi
          exact hins i hi }
  (B', n + B.gates.length)

private lemma CB.addGate_spec {n : Nat} (B : CB n) (op : GateOp) (ins : List Nat)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : ins.length ≤ 2) (hins : ∀ i ∈ ins, i < n + B.gates.length) :
    let res := B.addGate op ins hop hlen hins
    res.1.gates.length = B.gates.length + 1 ∧
    res.2 = n + B.gates.length ∧
    res.2 < n + res.1.gates.length ∧
    B.Ext res.1 ∧
    (∀ xs : List Bool, xs.length = n →
      res.1.eval xs res.2 = op.eval (ins.map (B.eval xs))) := by
  refine ⟨by simp [CB.addGate], rfl, by simp [CB.addGate], ⟨by simp [CB.addGate], ?_⟩, ?_⟩
  · intro xs hxs w hw
    unfold CB.eval CB.addGate
    dsimp only
    rw [wires_append_gate]
    have hwl : ((Circuit.mk B.gates 0).wires xs).length = n + B.gates.length := by
      rw [wires_len, hxs]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · intro xs hxs
    unfold CB.eval CB.addGate
    dsimp only
    rw [wires_append_gate]
    have hwl : ((Circuit.mk B.gates 0).wires xs).length = n + B.gates.length := by
      rw [wires_len, hxs]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hwl, Nat.sub_self]
    rfl

-- Basic gate combinators (returning CB n × Nat, with exact spec lemmas!)
private def mkFalse {n : Nat} (B : CB n) : CB n × Nat :=
  B.addGate .or [] (by simp) (by simp) (fun _ h => nomatch h)

private lemma mkFalse_spec {n : Nat} (B : CB n) :
    let r := mkFalse B
    r.1.gates.length = B.gates.length + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = false := by
  have h := B.addGate_spec .or [] (by simp) (by simp) (fun _ h => nomatch h)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun xs hxs => by simpa [mkFalse, GateOp.eval] using h.2.2.2.2 xs hxs⟩

private def mkTrue {n : Nat} (B : CB n) : CB n × Nat :=
  B.addGate .and [] (by simp) (by simp) (fun _ h => nomatch h)

private lemma mkTrue_spec {n : Nat} (B : CB n) :
    let r := mkTrue B
    r.1.gates.length = B.gates.length + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = true := by
  have h := B.addGate_spec .and [] (by simp) (by simp) (fun _ h => nomatch h)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun xs hxs => by simpa [mkTrue, GateOp.eval] using h.2.2.2.2 xs hxs⟩

-- Safe wire clamp so combinators don't need proof terms in their signatures!
private def clampW {n : Nat} (B : CB n) (w : Nat) : Nat :=
  if w < n + B.gates.length then w else 0

private lemma clampW_lt {n : Nat} (hn : 0 < n) (B : CB n) (w : Nat) :
    clampW B w < n + B.gates.length := by
  unfold clampW; split_ifs with h <;> omega

private lemma clampW_eq {n : Nat} (B : CB n) {w : Nat} (hw : w < n + B.gates.length) :
    clampW B w = w := by
  unfold clampW; simp [hw]

private def mkNot {n : Nat} (hn : 0 < n) (B : CB n) (a : Nat) : CB n × Nat :=
  B.addGate .not [clampW B a] (by simp) (by simp) (by intro i hi; simp at hi; subst hi; exact clampW_lt hn B a)

private lemma mkNot_spec {n : Nat} (hn : 0 < n) (B : CB n) (a : Nat) (ha : a < n + B.gates.length) :
    let r := mkNot hn B a
    r.1.gates.length = B.gates.length + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = !(B.eval xs a) := by
  have h := B.addGate_spec .not [clampW B a] (by simp) (by simp) (by intro i hi; simp at hi; subst hi; exact clampW_lt hn B a)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun xs hxs => by simpa [mkNot, GateOp.eval, clampW_eq B ha] using h.2.2.2.2 xs hxs⟩

private def mkAnd {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat) : CB n × Nat :=
  B.addGate .and [clampW B a, clampW B b] (by simp) (by simp)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> exact clampW_lt hn B _)

private lemma mkAnd_spec {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    let r := mkAnd hn B a b
    r.1.gates.length = B.gates.length + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = (B.eval xs a && B.eval xs b) := by
  have h := B.addGate_spec .and [clampW B a, clampW B b] (by simp) (by simp)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> exact clampW_lt hn B _)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun xs hxs => by simpa [mkAnd, GateOp.eval, clampW_eq B ha, clampW_eq B hb] using h.2.2.2.2 xs hxs⟩

private def mkOr {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat) : CB n × Nat :=
  B.addGate .or [clampW B a, clampW B b] (by simp) (by simp)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> exact clampW_lt hn B _)

private lemma mkOr_spec {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    let r := mkOr hn B a b
    r.1.gates.length = B.gates.length + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = (B.eval xs a || B.eval xs b) := by
  have h := B.addGate_spec .or [clampW B a, clampW B b] (by simp) (by simp)
    (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> exact clampW_lt hn B _)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun xs hxs => by simpa [mkOr, GateOp.eval, clampW_eq B ha, clampW_eq B hb] using h.2.2.2.2 xs hxs⟩

private def mkXor {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat) : CB n × Nat :=
  let r1 := mkNot hn B b
  let r2 := mkAnd hn r1.1 a r1.2
  let r3 := mkNot hn r2.1 a
  let r4 := mkAnd hn r3.1 r3.2 b
  mkOr hn r4.1 r2.2 r4.2

private lemma mkXor_spec {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    let r := mkXor hn B a b
    r.1.gates.length = B.gates.length + 5 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = xor (B.eval xs a) (B.eval xs b) := by
  dsimp only [mkXor]
  let r1 := mkNot hn B b
  let r2 := mkAnd hn r1.1 a r1.2
  let r3 := mkNot hn r2.1 a
  let r4 := mkAnd hn r3.1 r3.2 b
  have h1 := mkNot_spec hn B b hb
  have h1l : r1.1.gates.length = B.gates.length + 1 := h1.1
  have h2 := mkAnd_spec hn r1.1 a r1.2 (by omega) h1.2.1
  have h2l : r2.1.gates.length = r1.1.gates.length + 1 := h2.1
  have h2w : r2.2 < n + r2.1.gates.length := h2.2.1
  have h3 := mkNot_spec hn r2.1 a (by omega)
  have h3l : r3.1.gates.length = r2.1.gates.length + 1 := h3.1
  have h4 := mkAnd_spec hn r3.1 r3.2 b h3.2.1 (by omega)
  have h4l : r4.1.gates.length = r3.1.gates.length + 1 := h4.1
  have h5 := mkOr_spec hn r4.1 r2.2 r4.2 (by omega) h4.2.1
  have h5l : (mkOr hn r4.1 r2.2 r4.2).1.gates.length = r4.1.gates.length + 1 := h5.1
  have hext := CB.ext_trans h1.2.2.1 (CB.ext_trans h2.2.2.1 (CB.ext_trans h3.2.2.1 (CB.ext_trans h4.2.2.1 h5.2.2.1)))
  refine ⟨by change (mkOr hn r4.1 r2.2 r4.2).1.gates.length = B.gates.length + 5; omega, h5.2.1, hext, fun xs hxs => ?_⟩
  rw [h5.2.2.2 xs hxs, h4.2.2.2 xs hxs, h4.2.2.1.2 xs hxs r2.2 (by omega), h3.2.2.1.2 xs hxs r2.2 h2w,
    h3.2.2.2 xs hxs, h2.2.2.2 xs hxs, h1.2.2.2 xs hxs,
    h3.2.2.1.2 xs hxs b (by omega), h2.2.2.1.2 xs hxs b (by omega), h1.2.2.1.2 xs hxs b hb,
    h2.2.2.1.2 xs hxs a (by omega), h1.2.2.1.2 xs hxs a ha]
  cases B.eval xs a <;> cases B.eval xs b <;> rfl

private def mkMux {n : Nat} (hn : 0 < n) (B : CB n) (s t f : Nat) : CB n × Nat :=
  let r1 := mkAnd hn B s t
  let r2 := mkNot hn r1.1 s
  let r3 := mkAnd hn r2.1 r2.2 f
  mkOr hn r3.1 r1.2 r3.2

private lemma mkMux_spec {n : Nat} (hn : 0 < n) (B : CB n) (s t f : Nat)
    (hs : s < n + B.gates.length) (ht : t < n + B.gates.length) (hf : f < n + B.gates.length) :
    let r := mkMux hn B s t f
    r.1.gates.length = B.gates.length + 4 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = if B.eval xs s then B.eval xs t else B.eval xs f := by
  dsimp only [mkMux]
  let r1 := mkAnd hn B s t
  let r2 := mkNot hn r1.1 s
  let r3 := mkAnd hn r2.1 r2.2 f
  have h1 := mkAnd_spec hn B s t hs ht
  have h1l : r1.1.gates.length = B.gates.length + 1 := h1.1
  have h1w : r1.2 < n + r1.1.gates.length := h1.2.1
  have h2 := mkNot_spec hn r1.1 s (by omega)
  have h2l : r2.1.gates.length = r1.1.gates.length + 1 := h2.1
  have h3 := mkAnd_spec hn r2.1 r2.2 f h2.2.1 (by omega)
  have h3l : r3.1.gates.length = r2.1.gates.length + 1 := h3.1
  have h4 := mkOr_spec hn r3.1 r1.2 r3.2 (by omega) h3.2.1
  have h4l : (mkOr hn r3.1 r1.2 r3.2).1.gates.length = r3.1.gates.length + 1 := h4.1
  have hext := CB.ext_trans h1.2.2.1 (CB.ext_trans h2.2.2.1 (CB.ext_trans h3.2.2.1 h4.2.2.1))
  refine ⟨by change (mkOr hn r3.1 r1.2 r3.2).1.gates.length = B.gates.length + 4; omega, h4.2.1, hext, fun xs hxs => ?_⟩
  rw [h4.2.2.2 xs hxs, h3.2.2.2 xs hxs, h3.2.2.1.2 xs hxs r1.2 (by omega), h2.2.2.1.2 xs hxs r1.2 h1w,
    h2.2.2.2 xs hxs, h1.2.2.2 xs hxs,
    h2.2.2.1.2 xs hxs f (by omega), h1.2.2.1.2 xs hxs f hf, h1.2.2.1.2 xs hxs s hs]
  cases B.eval xs s <;> cases B.eval xs t <;> cases B.eval xs f <;> rfl

private def mkEq {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat) : CB n × Nat :=
  let r1 := mkXor hn B a b
  mkNot hn r1.1 r1.2

private lemma mkEq_spec {n : Nat} (hn : 0 < n) (B : CB n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    let r := mkEq hn B a b
    r.1.gates.length = B.gates.length + 6 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = (B.eval xs a == B.eval xs b) := by
  dsimp only [mkEq]
  have h1 := mkXor_spec hn B a b ha hb
  have h2 := mkNot_spec hn _ _ h1.2.1
  refine ⟨by omega, h2.2.1, CB.ext_trans h1.2.2.1 h2.2.2.1, fun xs hxs => ?_⟩
  rw [h2.2.2.2 xs hxs, h1.2.2.2 xs hxs]
  cases B.eval xs a <;> cases B.eval xs b <;> rfl

-- Word semantics and combinators
private def WOk {n : Nat} (B : CB n) (m : Nat) (w : Nat → Nat) : Prop :=
  ∀ i < m, w i < n + B.gates.length

private lemma wOk_ext {n : Nat} {B1 B2 : CB n} {m : Nat} {w : Nat → Nat}
    (hext : B1.Ext B2) (hw : WOk B1 m w) : WOk B2 m w :=
  fun i hi => lt_of_lt_of_le (hw i hi) (Nat.add_le_add_left hext.1 n)

private def wordVal {n : Nat} (B : CB n) (xs : List Bool) (m : Nat) (w : Nat → Nat) : Nat :=
  foldOr (fun i => B.eval xs (w i)) m

private lemma wordVal_lt {n : Nat} (B : CB n) (xs : List Bool) (m : Nat) (w : Nat → Nat) :
    wordVal B xs m w < 2 ^ m :=
  (foldOr_spec _ m).1

private lemma testBit_wordVal {n : Nat} (B : CB n) (xs : List Bool) (m : Nat) (w : Nat → Nat) (i : Nat) :
    (wordVal B xs m w).testBit i = if i < m then B.eval xs (w i) else false :=
  (foldOr_spec _ m).2 i

private lemma wordVal_ext {n : Nat} {B1 B2 : CB n} (hext : B1.Ext B2) {xs : List Bool} (hxs : xs.length = n)
    {m : Nat} {w : Nat → Nat} (hw : WOk B1 m w) :
    wordVal B2 xs m w = wordVal B1 xs m w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_wordVal, testBit_wordVal]
  split_ifs with hi
  · exact hext.2 xs hxs (w i) (hw i hi)
  · rfl

-- Map a bit-wise binary op across two words (e.g. XOR, MUX, etc.)
private def mkMapWord {n : Nat} (B : CB n) (m : Nat) (f : CB n → Nat → CB n × Nat) :
    CB n × (Nat → Nat) :=
  (List.range m).foldl (fun (st : CB n × (Nat → Nat)) i =>
    let r := f st.1 i
    (r.1, fun j => if j = i then r.2 else st.2 j)) (B, fun _ => 0)

private lemma mkMapWord_spec {n : Nat} (B : CB n) (m : Nat) (cost : Nat)
    (f : CB n → Nat → CB n × Nat) (g : List Bool → Nat → Bool)
    (hf : ∀ (B' : CB n), B.Ext B' → ∀ i < m,
      (f B' i).1.gates.length ≤ B'.gates.length + cost ∧
      (f B' i).2 < n + (f B' i).1.gates.length ∧
      B'.Ext (f B' i).1 ∧
      ∀ xs : List Bool, xs.length = n → (f B' i).1.eval xs (f B' i).2 = g xs i) :
    let res := mkMapWord B m f
    res.1.gates.length ≤ B.gates.length + m * cost ∧
    WOk res.1 m res.2 ∧
    B.Ext res.1 ∧
    ∀ xs : List Bool, xs.length = n → ∀ i < m, res.1.eval xs (res.2 i) = g xs i := by
  have hinv : ∀ t ≤ m,
      let res := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) i =>
        let r := f st.1 i
        (r.1, fun j => if j = i then r.2 else st.2 j)) (B, fun _ => 0)
      res.1.gates.length ≤ B.gates.length + t * cost ∧
      WOk res.1 t res.2 ∧
      B.Ext res.1 ∧
      ∀ xs : List Bool, xs.length = n → ∀ i < t, res.1.eval xs (res.2 i) = g xs i := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨by simp, fun i hi => by omega, CB.ext_refl B, fun _ _ i hi => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hlen, hwok, hext, hev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      dsimp only [List.foldl]
      obtain ⟨hfc, hfw, hfext, hfev⟩ := hf _ hext t (by omega)
      refine ⟨le_trans hfc (by rw [Nat.succ_mul]; omega), ?_, CB.ext_trans hext hfext, ?_⟩
      · intro i hi
        by_cases heq : i = t
        · subst heq; simp only [↓reduceIte]; exact hfw
        · simp only [heq, ↓reduceIte]; exact lt_of_lt_of_le (hwok i (by omega)) (Nat.add_le_add_left hfext.1 n)
      · intro xs hxs i hi
        by_cases heq : i = t
        · subst heq; simp only [↓reduceIte]; exact hfev xs hxs
        · simp only [heq, ↓reduceIte]
          rw [hfext.2 xs hxs _ (hwok i (by omega))]
          exact hev xs hxs i (by omega)
  exact hinv m le_rfl

private def mkXorWord {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat) :
    CB n × (Nat → Nat) :=
  mkMapWord B m (fun B' i => mkXor hn B' (a i) (b i))

private lemma mkXorWord_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat)
    (ha : WOk B m a) (hb : WOk B m b) :
    let r := mkXorWord hn B m a b
    r.1.gates.length ≤ B.gates.length + 5 * m ∧ WOk r.1 m r.2 ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → wordVal r.1 xs m r.2 = wordVal B xs m a ^^^ wordVal B xs m b := by
  have h := mkMapWord_spec B m 5 (fun B' i => mkXor hn B' (a i) (b i))
    (fun xs i => xor (B.eval xs (a i)) (B.eval xs (b i)))
    (fun B' hext i hi => by
      have hx := mkXor_spec hn B' (a i) (b i) (wOk_ext hext ha i hi) (wOk_ext hext hb i hi)
      refine ⟨by omega, hx.2.1, hx.2.2.1, fun xs hxs => ?_⟩
      rw [hx.2.2.2 xs hxs, hext.2 xs hxs _ (ha i hi), hext.2 xs hxs _ (hb i hi)])
  refine ⟨by rw [Nat.mul_comm]; exact h.1, h.2.1, h.2.2.1, fun xs hxs => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_wordVal, testBit_wordVal, testBit_wordVal]
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte]; exact h.2.2.2 xs hxs i hi
  · simp [hi]

private def mkMuxWord {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (sel : Nat) (t f : Nat → Nat) :
    CB n × (Nat → Nat) :=
  mkMapWord B m (fun B' i => mkMux hn B' sel (t i) (f i))

private lemma mkMuxWord_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (sel : Nat) (t f : Nat → Nat)
    (hs : sel < n + B.gates.length) (ht : WOk B m t) (hf : WOk B m f) :
    let r := mkMuxWord hn B m sel t f
    r.1.gates.length ≤ B.gates.length + 4 * m ∧ WOk r.1 m r.2 ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n →
      wordVal r.1 xs m r.2 = if B.eval xs sel then wordVal B xs m t else wordVal B xs m f := by
  have h := mkMapWord_spec B m 4 (fun B' i => mkMux hn B' sel (t i) (f i))
    (fun xs i => if B.eval xs sel then B.eval xs (t i) else B.eval xs (f i))
    (fun B' hext i hi => by
      have hm := mkMux_spec hn B' sel (t i) (f i) (lt_of_lt_of_le hs (Nat.add_le_add_left hext.1 n))
        (wOk_ext hext ht i hi) (wOk_ext hext hf i hi)
      refine ⟨by omega, hm.2.1, hm.2.2.1, fun xs hxs => ?_⟩
      rw [hm.2.2.2 xs hxs, hext.2 xs hxs sel hs, hext.2 xs hxs _ (ht i hi), hext.2 xs hxs _ (hf i hi)])
  refine ⟨by rw [Nat.mul_comm]; exact h.1, h.2.1, h.2.2.1, fun xs hxs => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  cases hsel : B.eval xs sel
  · simp only [Bool.false_eq_true, ↓reduceIte, testBit_wordVal]
    by_cases hi : i < m
    · simp only [hi, ↓reduceIte, mkMuxWord]; rw [h.2.2.2 xs hxs i hi, hsel]; rfl
    · simp [hi]
  · simp only [↓reduceIte, testBit_wordVal]
    by_cases hi : i < m
    · simp only [hi, ↓reduceIte, mkMuxWord]; rw [h.2.2.2 xs hxs i hi, hsel]; rfl
    · simp [hi]

private def mkAnyBit {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (w : Nat → Nat) : CB n × Nat :=
  let r0 := mkFalse B
  (List.range m).foldl (fun (st : CB n × Nat) i => mkOr hn st.1 st.2 (w i)) r0

private lemma mkAnyBit_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (w : Nat → Nat)
    (hw : WOk B m w) :
    let r := mkAnyBit hn B m w
    r.1.gates.length = B.gates.length + m + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (∃ i < m, B.eval xs (w i) = true) := by
  have hinv : ∀ t ≤ m,
      let r := (List.range t).foldl (fun (st : CB n × Nat) i => mkOr hn st.1 st.2 (w i)) (mkFalse B)
      r.1.gates.length = B.gates.length + t + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
      ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (∃ i < t, B.eval xs (w i) = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hf := mkFalse_spec B
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨by omega, hf.2.1, hf.2.2.1, fun xs hxs => by simpa using hf.2.2.2 xs hxs⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hw', hext, hev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have ho := mkOr_spec hn _ _ (w t) hw' (wOk_ext hext hw t (by omega))
      refine ⟨by omega, ho.2.1, CB.ext_trans hext ho.2.2.1, fun xs hxs => ?_⟩
      rw [ho.2.2.2 xs hxs, hev xs hxs, hext.2 xs hxs (w t) (hw t (by omega))]
      by_cases h1 : ∃ i < t, B.eval xs (w i) = true
      · have ⟨i, hi, hbi⟩ := h1
        have h2 : ∃ i < t + 1, B.eval xs (w i) = true := ⟨i, by omega, hbi⟩
        rw [show decide (∃ i < t, B.eval xs (w i) = true) = true from decide_eq_true h1,
            show decide (∃ i < t + 1, B.eval xs (w i) = true) = true from decide_eq_true h2]
        rfl
      · cases hbt : B.eval xs (w t)
        · have h2 : ¬ ∃ i < t + 1, B.eval xs (w i) = true := by
            rintro ⟨i, hi, hbi⟩
            by_cases heq : i = t
            · subst heq; rw [hbt] at hbi; exact Bool.noConfusion hbi
            · exact h1 ⟨i, by omega, hbi⟩
          rw [show decide (∃ i < t, B.eval xs (w i) = true) = false from decide_eq_false h1,
              show decide (∃ i < t + 1, B.eval xs (w i) = true) = false from decide_eq_false h2]
          rfl
        · have h2 : ∃ i < t + 1, B.eval xs (w i) = true := ⟨t, by omega, hbt⟩
          rw [show decide (∃ i < t, B.eval xs (w i) = true) = false from decide_eq_false h1,
              show decide (∃ i < t + 1, B.eval xs (w i) = true) = true from decide_eq_true h2]
          rfl
  exact hinv m le_rfl

private def mkAllBit {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (w : Nat → Nat) : CB n × Nat :=
  let r0 := mkTrue B
  (List.range m).foldl (fun (st : CB n × Nat) i => mkAnd hn st.1 st.2 (w i)) r0

private lemma mkAllBit_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (w : Nat → Nat)
    (hw : WOk B m w) :
    let r := mkAllBit hn B m w
    r.1.gates.length = B.gates.length + m + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (∀ i < m, B.eval xs (w i) = true) := by
  have hinv : ∀ t ≤ m,
      let r := (List.range t).foldl (fun (st : CB n × Nat) i => mkAnd hn st.1 st.2 (w i)) (mkTrue B)
      r.1.gates.length = B.gates.length + t + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
      ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (∀ i < t, B.eval xs (w i) = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      have ht := mkTrue_spec B
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨by omega, ht.2.1, ht.2.2.1, fun xs hxs => by simpa using ht.2.2.2 xs hxs⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hw', hext, hev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have ha := mkAnd_spec hn _ _ (w t) hw' (wOk_ext hext hw t (by omega))
      refine ⟨by omega, ha.2.1, CB.ext_trans hext ha.2.2.1, fun xs hxs => ?_⟩
      rw [ha.2.2.2 xs hxs, hev xs hxs, hext.2 xs hxs (w t) (hw t (by omega))]
      by_cases h1 : ∀ i < t, B.eval xs (w i) = true
      · cases hbt : B.eval xs (w t)
        · have h2 : ¬ ∀ i < t + 1, B.eval xs (w i) = true := fun h => by
            have := h t (by omega); rw [hbt] at this; exact Bool.noConfusion this
          rw [show decide (∀ i < t, B.eval xs (w i) = true) = true from decide_eq_true h1,
              show decide (∀ i < t + 1, B.eval xs (w i) = true) = false from decide_eq_false h2]
          rfl
        · have h2 : ∀ i < t + 1, B.eval xs (w i) = true := fun i hi => by
            by_cases heq : i = t
            · subst heq; exact hbt
            · exact h1 i (by omega)
          rw [show decide (∀ i < t, B.eval xs (w i) = true) = true from decide_eq_true h1,
              show decide (∀ i < t + 1, B.eval xs (w i) = true) = true from decide_eq_true h2]
          rfl
      · have h2 : ¬ ∀ i < t + 1, B.eval xs (w i) = true := fun h => h1 (fun i hi => h i (by omega))
        rw [show decide (∀ i < t, B.eval xs (w i) = true) = false from decide_eq_false h1,
            show decide (∀ i < t + 1, B.eval xs (w i) = true) = false from decide_eq_false h2]
        rfl
  exact hinv m le_rfl

private def mkEqWord {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat) : CB n × Nat :=
  let rEq := mkMapWord B m (fun B' i => mkEq hn B' (a i) (b i))
  mkAllBit hn rEq.1 m rEq.2

private lemma mkEqWord_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat)
    (ha : WOk B m a) (hb : WOk B m b) :
    let r := mkEqWord hn B m a b
    r.1.gates.length ≤ B.gates.length + 7 * m + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (wordVal B xs m a = wordVal B xs m b) := by
  dsimp only [mkEqWord]
  have h1 := mkMapWord_spec B m 6 (fun B' i => mkEq hn B' (a i) (b i))
    (fun xs i => (B.eval xs (a i) == B.eval xs (b i)))
    (fun B' hext i hi => by
      have he := mkEq_spec hn B' (a i) (b i) (wOk_ext hext ha i hi) (wOk_ext hext hb i hi)
      refine ⟨by omega, he.2.1, he.2.2.1, fun xs hxs => ?_⟩
      rw [he.2.2.2 xs hxs, hext.2 xs hxs _ (ha i hi), hext.2 xs hxs _ (hb i hi)])
  have h2 := mkAllBit_spec hn _ m _ h1.2.1
  refine ⟨by omega, h2.2.1, CB.ext_trans h1.2.2.1 h2.2.2.1, fun xs hxs => ?_⟩
  rw [h2.2.2.2 xs hxs]
  apply decide_eq_decide.mpr
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_wordVal, testBit_wordVal]
    by_cases hi : i < m
    · simp only [hi, ↓reduceIte]
      have hbi := hall i hi
      rw [h1.2.2.2 xs hxs i hi] at hbi
      exact beq_iff_eq.mp hbi
    · simp [hi]
  · intro heq i hi
    rw [h1.2.2.2 xs hxs i hi]
    have ht := congrArg (fun v => v.testBit i) heq
    rw [testBit_wordVal, testBit_wordVal] at ht
    simp only [hi, ↓reduceIte] at ht
    exact beq_iff_eq.mpr ht

-- m-bit unsigned comparator `a ≤ b`
private def mkLeStep {n : Nat} (hn : 0 < n) (B : CB n) (ai bi lePrev : Nat) : CB n × Nat :=
  let r1 := mkNot hn B ai
  let r2 := mkAnd hn r1.1 r1.2 bi
  let r3 := mkEq hn r2.1 ai bi
  let r4 := mkAnd hn r3.1 r3.2 lePrev
  mkOr hn r4.1 r2.2 r4.2

private lemma mkLeStep_spec {n : Nat} (hn : 0 < n) (B : CB n) (ai bi lePrev : Nat)
    (ha : ai < n + B.gates.length) (hb : bi < n + B.gates.length) (hl : lePrev < n + B.gates.length) :
    let r := mkLeStep hn B ai bi lePrev
    r.1.gates.length = B.gates.length + 10 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n →
      r.1.eval xs r.2 = ((!(B.eval xs ai) && B.eval xs bi) || ((B.eval xs ai == B.eval xs bi) && B.eval xs lePrev)) := by
  dsimp only [mkLeStep]
  let r1 := mkNot hn B ai
  let r2 := mkAnd hn r1.1 r1.2 bi
  let r3 := mkEq hn r2.1 ai bi
  let r4 := mkAnd hn r3.1 r3.2 lePrev
  have h1 := mkNot_spec hn B ai ha
  have h1l : r1.1.gates.length = B.gates.length + 1 := h1.1
  have h2 := mkAnd_spec hn r1.1 r1.2 bi h1.2.1 (by omega)
  have h2l : r2.1.gates.length = r1.1.gates.length + 1 := h2.1
  have h2w : r2.2 < n + r2.1.gates.length := h2.2.1
  have h3 := mkEq_spec hn r2.1 ai bi (by omega) (by omega)
  have h3l : r3.1.gates.length = r2.1.gates.length + 6 := h3.1
  have h4 := mkAnd_spec hn r3.1 r3.2 lePrev h3.2.1 (by omega)
  have h4l : r4.1.gates.length = r3.1.gates.length + 1 := h4.1
  have h5 := mkOr_spec hn r4.1 r2.2 r4.2 (by omega) h4.2.1
  have h5l : (mkOr hn r4.1 r2.2 r4.2).1.gates.length = r4.1.gates.length + 1 := h5.1
  have hext := CB.ext_trans h1.2.2.1 (CB.ext_trans h2.2.2.1 (CB.ext_trans h3.2.2.1 (CB.ext_trans h4.2.2.1 h5.2.2.1)))
  refine ⟨by change (mkOr hn r4.1 r2.2 r4.2).1.gates.length = B.gates.length + 10; omega, h5.2.1, hext, fun xs hxs => ?_⟩
  rw [h5.2.2.2 xs hxs, h4.2.2.2 xs hxs, h4.2.2.1.2 xs hxs r2.2 (by omega), h3.2.2.1.2 xs hxs r2.2 h2w,
    h3.2.2.2 xs hxs, h2.2.2.2 xs hxs, h1.2.2.2 xs hxs,
    h3.2.2.1.2 xs hxs lePrev (by omega), h2.2.2.1.2 xs hxs lePrev (by omega), h1.2.2.1.2 xs hxs lePrev hl,
    h2.2.2.1.2 xs hxs ai (by omega), h1.2.2.1.2 xs hxs ai ha,
    h2.2.2.1.2 xs hxs bi (by omega), h1.2.2.1.2 xs hxs bi hb]

private def mkLeWord {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat) : CB n × Nat :=
  (List.range m).foldl (fun (st : CB n × Nat) i => mkLeStep hn st.1 (a i) (b i) st.2) (mkTrue B)

private lemma mkLeWord_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat)
    (ha : WOk B m a) (hb : WOk B m b) :
    let r := mkLeWord hn B m a b
    r.1.gates.length = B.gates.length + 10 * m + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (wordVal B xs m a ≤ wordVal B xs m b) := by
  have hinv : ∀ t ≤ m,
      let r := (List.range t).foldl (fun (st : CB n × Nat) i => mkLeStep hn st.1 (a i) (b i) st.2) (mkTrue B)
      r.1.gates.length = B.gates.length + 10 * t + 1 ∧ r.2 < n + r.1.gates.length ∧ B.Ext r.1 ∧
      ∀ xs : List Bool, xs.length = n → r.1.eval xs r.2 = decide (wordVal B xs t a ≤ wordVal B xs t b) := by
    intro t
    induction t with
    | zero =>
      intro _
      have ht := mkTrue_spec B
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨by omega, ht.2.1, ht.2.2.1, fun xs hxs => by simpa [wordVal, foldOr] using ht.2.2.2 xs hxs⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hw', hext, hev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hs := mkLeStep_spec hn _ (a t) (b t) _ (wOk_ext hext ha t (by omega)) (wOk_ext hext hb t (by omega)) hw'
      refine ⟨by omega, hs.2.1, CB.ext_trans hext hs.2.2.1, fun xs hxs => ?_⟩
      rw [hs.2.2.2 xs hxs, hev xs hxs, hext.2 xs hxs _ (ha t (by omega)), hext.2 xs hxs _ (hb t (by omega))]
      have ha_step : wordVal B xs (t + 1) a = wordVal B xs t a + (B.eval xs (a t)).toNat * 2 ^ t := by
        rw [← sum_testBit_two_pow (t + 1) _ (wordVal_lt B xs (t + 1) a), Fin.sum_univ_castSucc]
        have hlo : (∑ i : Fin t, ((wordVal B xs (t + 1) a).testBit i.val).toNat * 2 ^ i.val) = wordVal B xs t a := by
          rw [← sum_testBit_two_pow t _ (wordVal_lt B xs t a)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [testBit_wordVal, testBit_wordVal]
          simp [i.isLt, Nat.lt_succ_of_lt i.isLt]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hlo, testBit_wordVal]; simp
      have hb_step : wordVal B xs (t + 1) b = wordVal B xs t b + (B.eval xs (b t)).toNat * 2 ^ t := by
        rw [← sum_testBit_two_pow (t + 1) _ (wordVal_lt B xs (t + 1) b), Fin.sum_univ_castSucc]
        have hlo : (∑ i : Fin t, ((wordVal B xs (t + 1) b).testBit i.val).toNat * 2 ^ i.val) = wordVal B xs t b := by
          rw [← sum_testBit_two_pow t _ (wordVal_lt B xs t b)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [testBit_wordVal, testBit_wordVal]
          simp [i.isLt, Nat.lt_succ_of_lt i.isLt]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hlo, testBit_wordVal]; simp
      have ha_lt := wordVal_lt B xs t a
      have hb_lt := wordVal_lt B xs t b
      rw [ha_step, hb_step]
      cases B.eval xs (a t) <;> cases B.eval xs (b t)
      · simp only [Bool.not_false, Bool.and_false, Bool.false_or, beq_self_eq_true, Bool.true_and,
          Bool.toNat_false, zero_mul, add_zero]
      · simp only [Bool.not_false, Bool.and_true, Bool.true_or, Bool.toNat_false, Bool.toNat_true,
          zero_mul, one_mul, add_zero]
        exact (decide_eq_true (by omega)).symm
      · simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.toNat_true, Bool.toNat_false,
          one_mul, zero_mul, add_zero]
        change false = _
        exact (decide_eq_false (by omega)).symm
      · simp only [Bool.not_true, Bool.false_and, Bool.false_or, beq_self_eq_true, Bool.true_and,
          Bool.toNat_true, one_mul]
        exact decide_eq_decide.mpr (by omega)
  exact hinv m le_rfl

-- m-bit unsigned subtractor `a - b` (valid whenever `wordVal b ≤ wordVal a`)
private def mkSubStep {n : Nat} (hn : 0 < n) (B : CB n) (ai bi bor : Nat) : CB n × Nat × Nat :=
  let r1 := mkXor hn B ai bi
  let r2 := mkXor hn r1.1 r1.2 bor
  let r3 := mkNot hn r2.1 ai
  let r4 := mkOr hn r3.1 bi bor
  let r5 := mkAnd hn r4.1 r3.2 r4.2
  let r6 := mkAnd hn r5.1 bi bor
  let r7 := mkOr hn r6.1 r5.2 r6.2
  (r7.1, r2.2, r7.2)

private lemma mkSubStep_spec {n : Nat} (hn : 0 < n) (B : CB n) (ai bi bor : Nat)
    (ha : ai < n + B.gates.length) (hb : bi < n + B.gates.length) (hbo : bor < n + B.gates.length) :
    let r := mkSubStep hn B ai bi bor
    r.1.gates.length = B.gates.length + 15 ∧ r.2.1 < n + r.1.gates.length ∧ r.2.2 < n + r.1.gates.length ∧
    B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n →
      r.1.eval xs r.2.1 = xor (xor (B.eval xs ai) (B.eval xs bi)) (B.eval xs bor) ∧
      r.1.eval xs r.2.2 = ((!(B.eval xs ai) && (B.eval xs bi || B.eval xs bor)) || (B.eval xs bi && B.eval xs bor)) := by
  dsimp only [mkSubStep]
  let r1 := mkXor hn B ai bi
  let r2 := mkXor hn r1.1 r1.2 bor
  let r3 := mkNot hn r2.1 ai
  let r4 := mkOr hn r3.1 bi bor
  let r5 := mkAnd hn r4.1 r3.2 r4.2
  let r6 := mkAnd hn r5.1 bi bor
  have h1 := mkXor_spec hn B ai bi ha hb
  have h1l : r1.1.gates.length = B.gates.length + 5 := h1.1
  have h2 := mkXor_spec hn r1.1 r1.2 bor h1.2.1 (by omega)
  have h2l : r2.1.gates.length = r1.1.gates.length + 5 := h2.1
  have h2w : r2.2 < n + r2.1.gates.length := h2.2.1
  have h3 := mkNot_spec hn r2.1 ai (by omega)
  have h3l : r3.1.gates.length = r2.1.gates.length + 1 := h3.1
  have h3w : r3.2 < n + r3.1.gates.length := h3.2.1
  have h4 := mkOr_spec hn r3.1 bi bor (by omega) (by omega)
  have h4l : r4.1.gates.length = r3.1.gates.length + 1 := h4.1
  have h5 := mkAnd_spec hn r4.1 r3.2 r4.2 (by omega) h4.2.1
  have h5l : r5.1.gates.length = r4.1.gates.length + 1 := h5.1
  have h5w : r5.2 < n + r5.1.gates.length := h5.2.1
  have h6 := mkAnd_spec hn r5.1 bi bor (by omega) (by omega)
  have h6l : r6.1.gates.length = r5.1.gates.length + 1 := h6.1
  have h7 := mkOr_spec hn r6.1 r5.2 r6.2 (by omega) h6.2.1
  have h7l : (mkOr hn r6.1 r5.2 r6.2).1.gates.length = r6.1.gates.length + 1 := h7.1
  have hext := CB.ext_trans h1.2.2.1 (CB.ext_trans h2.2.2.1 (CB.ext_trans h3.2.2.1
    (CB.ext_trans h4.2.2.1 (CB.ext_trans h5.2.2.1 (CB.ext_trans h6.2.2.1 h7.2.2.1)))))
  have hext27 := CB.ext_trans h3.2.2.1 (CB.ext_trans h4.2.2.1 (CB.ext_trans h5.2.2.1
    (CB.ext_trans h6.2.2.1 h7.2.2.1)))
  have hext12 := CB.ext_trans h1.2.2.1 h2.2.2.1
  have hext13 := CB.ext_trans hext12 h3.2.2.1
  have hext15 := CB.ext_trans hext13 (CB.ext_trans h4.2.2.1 h5.2.2.1)
  refine ⟨by change (mkOr hn r6.1 r5.2 r6.2).1.gates.length = B.gates.length + 15; omega,
    by change r2.2 < n + (mkOr hn r6.1 r5.2 r6.2).1.gates.length; omega, h7.2.1, hext, fun xs hxs => ⟨?_, ?_⟩⟩
  · rw [hext27.2 xs hxs r2.2 h2w, h2.2.2.2 xs hxs, h1.2.2.2 xs hxs, h1.2.2.1.2 xs hxs bor hbo]
  · rw [h7.2.2.2 xs hxs, h6.2.2.2 xs hxs, h6.2.2.1.2 xs hxs r5.2 h5w, h5.2.2.2 xs hxs,
      h4.2.2.1.2 xs hxs r3.2 h3w, h3.2.2.2 xs hxs, h4.2.2.2 xs hxs,
      hext15.2 xs hxs bi hb, hext15.2 xs hxs bor hbo,
      hext13.2 xs hxs bi hb, hext13.2 xs hxs bor hbo, hext12.2 xs hxs ai ha]

private def mkSubWord {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat) :
    CB n × (Nat → Nat) :=
  let r0 := mkFalse B
  let res := (List.range m).foldl (fun (st : CB n × (Nat → Nat) × Nat) i =>
    let r := mkSubStep hn st.1 (a i) (b i) st.2.2
    (r.1, (fun j => if j = i then r.2.1 else st.2.1 j), r.2.2)) (r0.1, (fun _ => 0), r0.2)
  (res.1, res.2.1)

private lemma mkSubWord_spec {n : Nat} (hn : 0 < n) (B : CB n) (m : Nat) (a b : Nat → Nat)
    (ha : WOk B m a) (hb : WOk B m b) :
    let r := mkSubWord hn B m a b
    r.1.gates.length = B.gates.length + 15 * m + 1 ∧ WOk r.1 m r.2 ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n →
      wordVal B xs m b ≤ wordVal B xs m a →
      wordVal r.1 xs m r.2 = wordVal B xs m a - wordVal B xs m b := by
  have hinv : ∀ t ≤ m,
      let st := (List.range t).foldl (fun (st : CB n × (Nat → Nat) × Nat) i =>
        let r := mkSubStep hn st.1 (a i) (b i) st.2.2
        (r.1, (fun j => if j = i then r.2.1 else st.2.1 j), r.2.2)) ((mkFalse B).1, (fun _ => 0), (mkFalse B).2)
      st.1.gates.length = B.gates.length + 15 * t + 1 ∧
      WOk st.1 t st.2.1 ∧ st.2.2 < n + st.1.gates.length ∧ B.Ext st.1 ∧
      ∀ xs : List Bool, xs.length = n →
        wordVal st.1 xs t st.2.1 + wordVal B xs t b =
          wordVal B xs t a + (st.1.eval xs st.2.2).toNat * 2 ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      have hf := mkFalse_spec B
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by omega, fun _ hi => by omega, hf.2.1, hf.2.2.1, fun xs hxs => ?_⟩
      simp [wordVal, foldOr, hf.2.2.2 xs hxs]
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwok, hbo, hext, heq⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hs := mkSubStep_spec hn _ (a t) (b t) _
        (wOk_ext hext ha t (by omega)) (wOk_ext hext hb t (by omega)) hbo
      refine ⟨by rw [hs.1, hl]; omega, ?_, hs.2.2.1, CB.ext_trans hext hs.2.2.2.1, fun xs hxs => ?_⟩
      · intro i hi
        by_cases heqi : i = t
        · subst heqi; simp only [↓reduceIte]; exact hs.2.1
        · simp only [heqi, ↓reduceIte]; exact lt_of_lt_of_le (hwok i (by omega)) (Nat.add_le_add_left hs.2.2.2.1.1 n)
      · have hprev_eq := heq xs hxs
        have hstep_bits := hs.2.2.2.2 xs hxs
        rw [hext.2 xs hxs _ (ha t (by omega)), hext.2 xs hxs _ (hb t (by omega))] at hstep_bits
        have hd_step : ∀ (B' : CB n) (w' : Nat → Nat),
            wordVal B' xs (t + 1) w' = wordVal B' xs t w' + (B'.eval xs (w' t)).toNat * 2 ^ t := by
          intro B' w'
          rw [← sum_testBit_two_pow (t + 1) _ (wordVal_lt B' xs (t + 1) w'), Fin.sum_univ_castSucc]
          have hlo : (∑ i : Fin t, ((wordVal B' xs (t + 1) w').testBit i.val).toNat * 2 ^ i.val) = wordVal B' xs t w' := by
            rw [← sum_testBit_two_pow t _ (wordVal_lt B' xs t w')]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [testBit_wordVal, testBit_wordVal]; simp [i.isLt, Nat.lt_succ_of_lt i.isLt]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [hlo, testBit_wordVal]; simp
        rw [hd_step, hd_step, hd_step]
        let stPrev := (List.range t).foldl (fun (st : CB n × (Nat → Nat) × Nat) i =>
          let r := mkSubStep hn st.1 (a i) (b i) st.2.2
          (r.1, (fun j => if j = i then r.2.1 else st.2.1 j), r.2.2)) ((mkFalse B).1, (fun _ => 0), (mkFalse B).2)
        let rCur := mkSubStep hn stPrev.1 (a t) (b t) stPrev.2.2
        have hlo_same : wordVal rCur.1 xs t (fun j => if j = t then rCur.2.1 else stPrev.2.1 j) =
            wordVal stPrev.1 xs t stPrev.2.1 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [testBit_wordVal, testBit_wordVal]
          by_cases hi : i < t
          · have hne : i ≠ t := by omega
            simp only [hi, hne, ↓reduceIte]
            exact hs.2.2.2.1.2 xs hxs _ (hwok i hi)
          · simp [hi]
        change wordVal stPrev.1 xs t stPrev.2.1 + wordVal B xs t b =
          wordVal B xs t a + (stPrev.1.eval xs stPrev.2.2).toNat * 2 ^ t at hprev_eq
        change rCur.1.eval xs rCur.2.1 = xor (xor (B.eval xs (a t)) (B.eval xs (b t))) (stPrev.1.eval xs stPrev.2.2) ∧
          rCur.1.eval xs rCur.2.2 = ((!(B.eval xs (a t)) && (B.eval xs (b t) || stPrev.1.eval xs stPrev.2.2)) ||
            (B.eval xs (b t) && stPrev.1.eval xs stPrev.2.2)) at hstep_bits
        change wordVal rCur.1 xs t (fun j => if j = t then rCur.2.1 else stPrev.2.1 j) +
          (rCur.1.eval xs (if t = t then rCur.2.1 else stPrev.2.1 t)).toNat * 2 ^ t +
          (wordVal B xs t b + (B.eval xs (b t)).toNat * 2 ^ t) =
          wordVal B xs t a + (B.eval xs (a t)).toNat * 2 ^ t + (rCur.1.eval xs rCur.2.2).toNat * 2 ^ (t + 1)
        rw [hlo_same]
        simp only [↓reduceIte, hstep_bits.1, hstep_bits.2, Nat.pow_succ']
        cases ha_b : B.eval xs (a t) <;> cases hb_b : B.eval xs (b t) <;>
        cases hc_b : stPrev.1.eval xs stPrev.2.2 <;>
          simp [ha_b, hb_b, hc_b] at hprev_eq ⊢ <;> omega
  obtain ⟨hl, hwok, hbo, hext, heq⟩ := hinv m le_rfl
  refine ⟨hl, hwok, hext, fun xs hxs hle => ?_⟩
  let res := (List.range m).foldl (fun (st : CB n × (Nat → Nat) × Nat) i =>
    let r := mkSubStep hn st.1 (a i) (b i) st.2.2
    (r.1, (fun j => if j = i then r.2.1 else st.2.1 j), r.2.2)) ((mkFalse B).1, (fun _ => 0), (mkFalse B).2)
  have h1 : wordVal res.1 xs m res.2.1 + wordVal B xs m b =
      wordVal B xs m a + (res.1.eval xs res.2.2).toNat * 2 ^ m := heq xs hxs
  have hd_lt := wordVal_lt res.1 xs m res.2.1
  change wordVal res.1 xs m res.2.1 = wordVal B xs m a - wordVal B xs m b
  cases hbor : res.1.eval xs res.2.2
  · simp [hbor] at h1; omega
  · simp [hbor] at h1; omega

-- Crypto round circuit combinators!
private def rotWord (k offset : Nat) (w : Nat → Nat) : Nat → Nat :=
  fun i => w ((i + (k - offset % k)) % k)

private lemma rotWord_spec {n k : Nat} (hk : 0 < k) (B : CB n) (offset : Nat) (w : Nat → Nat)
    (hw : WOk B k w) :
    WOk B k (rotWord k offset w) ∧
    ∀ xs : List Bool, wordVal B xs k (rotWord k offset w) = rotK k offset (wordVal B xs k w) := by
  refine ⟨fun i _ => hw _ (Nat.mod_lt _ hk), fun xs => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [testBit_wordVal, show i = i % k from (Nat.mod_eq_of_lt hi).symm,
      testBit_rotK hk offset _ (wordVal_lt B xs k w) i, testBit_wordVal]
    have h1 : (i % k + (k - offset % k)) % k = (i + (k - offset % k)) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp [hi, rotWord, h1, Nat.mod_lt _ hk]
  · rw [testBit_wordVal]
    simp only [hi, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (rotK_lt k offset _) (Nat.pow_le_pow_right (by omega) (by omega)))

private def mkMixWord {n : Nat} (hn : 0 < n) (B : CB n) (k gap : Nat) (w : Nat → Nat) :
    CB n × (Nat → Nat) :=
  let r1 := mkXorWord hn B k w (rotWord k gap w)
  mkXorWord hn r1.1 k r1.2 (rotWord k (k - gap) w)

private lemma mkMixWord_spec {n k : Nat} (hn : 0 < n) (hk : 0 < k) (B : CB n) (gap : Nat) (w : Nat → Nat)
    (hw : WOk B k w) :
    let r := mkMixWord hn B k gap w
    r.1.gates.length ≤ B.gates.length + 10 * k ∧ WOk r.1 k r.2 ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → wordVal r.1 xs k r.2 = mixK k gap (wordVal B xs k w) := by
  dsimp only [mkMixWord]
  have hrot1 := rotWord_spec hk B gap w hw
  have hrot2 := rotWord_spec hk B (k - gap) w hw
  have h1 := mkXorWord_spec hn B k w _ hw hrot1.1
  have h2 := mkXorWord_spec hn _ k _ _ h1.2.1 (wOk_ext h1.2.2.1 hrot2.1)
  refine ⟨by omega, h2.2.1, CB.ext_trans h1.2.2.1 h2.2.2.1, fun xs hxs => ?_⟩
  rw [h2.2.2.2 xs hxs, h1.2.2.2 xs hxs, wordVal_ext h1.2.2.1 hxs hrot2.1, hrot1.2 xs, hrot2.2 xs]
  rfl

private def mkChiBit {n : Nat} (hn : 0 < n) (B : CB n) (k : Nat) (w : Nat → Nat) (i : Nat) : CB n × Nat :=
  let r1 := mkNot hn B (w ((i + 1) % k))
  let r2 := mkAnd hn r1.1 r1.2 (w ((i + 2) % k))
  mkXor hn r2.1 (w i) r2.2

private def mkChiWord {n : Nat} (hn : 0 < n) (B : CB n) (k : Nat) (w : Nat → Nat) :
    CB n × (Nat → Nat) :=
  mkMapWord B k (fun B' i => mkChiBit hn B' k w i)

private lemma mkChiWord_spec {n k : Nat} (hn : 0 < n) (hk : 0 < k) (B : CB n) (w : Nat → Nat)
    (hw : WOk B k w) :
    let r := mkChiWord hn B k w
    r.1.gates.length ≤ B.gates.length + 7 * k ∧ WOk r.1 k r.2 ∧ B.Ext r.1 ∧
    ∀ xs : List Bool, xs.length = n → wordVal r.1 xs k r.2 = chiK k (wordVal B xs k w) := by
  have h := mkMapWord_spec B k 7 (fun B' i => mkChiBit hn B' k w i)
    (fun xs i => xor (B.eval xs (w i)) (!(B.eval xs (w ((i + 1) % k))) && B.eval xs (w ((i + 2) % k))))
    (fun B' hext i hi => by
      dsimp only [mkChiBit]
      have h1 := mkNot_spec hn B' (w ((i + 1) % k)) (wOk_ext hext hw _ (Nat.mod_lt _ hk))
      have h2 := mkAnd_spec hn _ _ (w ((i + 2) % k)) h1.2.1 (wOk_ext (CB.ext_trans hext h1.2.2.1) hw _ (Nat.mod_lt _ hk))
      have h3 := mkXor_spec hn _ (w i) _ (wOk_ext (CB.ext_trans hext (CB.ext_trans h1.2.2.1 h2.2.2.1)) hw i hi) h2.2.1
      refine ⟨by omega, h3.2.1, CB.ext_trans h1.2.2.1 (CB.ext_trans h2.2.2.1 h3.2.2.1), fun xs hxs => ?_⟩
      rw [h3.2.2.2 xs hxs, h2.2.2.2 xs hxs, h1.2.2.2 xs hxs,
        h2.2.2.1.2 xs hxs _ (wOk_ext (CB.ext_trans hext h1.2.2.1) hw i hi),
        h1.2.2.1.2 xs hxs _ (wOk_ext hext hw i hi),
        h1.2.2.1.2 xs hxs _ (wOk_ext hext hw _ (Nat.mod_lt _ hk)),
        hext.2 xs hxs _ (hw i hi), hext.2 xs hxs _ (hw _ (Nat.mod_lt _ hk)),
        hext.2 xs hxs _ (hw _ (Nat.mod_lt _ hk))])
  refine ⟨by rw [Nat.mul_comm]; exact h.1, h.2.1, h.2.2.1, fun xs hxs => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [testBit_wordVal, show i = i % k from (Nat.mod_eq_of_lt hi).symm, testBit_chiK hk _ i,
      testBit_wordVal, testBit_wordVal, testBit_wordVal]
    have h1 : (i % k + 1) % k = (i + 1) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (i % k + 2) % k = (i + 2) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [hi, Nat.mod_lt _ hk, ↓reduceIte, h1, h2]
    rw [Nat.mod_eq_of_lt hi]
    exact h.2.2.2 xs hxs i hi
  · rw [testBit_wordVal]
    simp only [hi, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (chiK_lt k _) (Nat.pow_le_pow_right (by omega) (by omega)))

private def mkStepWord {n : Nat} (hn : 0 < n) (B : CB n) (k r : Nat)
    (schedW : Nat → Nat → Nat) (col : Bool) (rawW prevW : Nat → Nat) (t : Nat) :
    CB n × (Nat → Nat) :=
  let r1 := mkMixWord hn B k (if col then 2 else 1) prevW
  let r2 := mkChiWord hn r1.1 k r1.2
  let r3 := mkXorWord hn r2.1 k r2.2 (rotWord k (if col then 3 * t + 1 else 2 * (t - 1)) rawW)
  mkXorWord hn r3.1 k r3.2 (schedW (if col then r + t else t))

private lemma mkStepWord_spec {n k r : Nat} (hn : 0 < n) (hk : 0 < k) (B : CB n)
    (schedW : Nat → Nat → Nat) (col : Bool)
    (rawW prevW : Nat → Nat) (t : Nat)
    (hraw : WOk B k rawW) (hprev : WOk B k prevW)
    (hsch_ok : WOk B k (schedW (if col then r + t else t))) :
    let res := mkStepWord hn B k r schedW col rawW prevW t
    res.1.gates.length ≤ B.gates.length + 27 * k ∧ WOk res.1 k res.2 ∧ B.Ext res.1 ∧
    ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
      wordVal B xs k (schedW (if col then r + t else t)) = (sched (if col then r + t else t)).val →
      wordVal res.1 xs k res.2 = stepK k r sched col (wordVal B xs k rawW) (wordVal B xs k prevW) t := by
  dsimp only [mkStepWord]
  have h1 := mkMixWord_spec hn hk B (if col then 2 else 1) prevW hprev
  have h2 := mkChiWord_spec hn hk _ _ h1.2.1
  have hext12 := CB.ext_trans h1.2.2.1 h2.2.2.1
  have hrot := rotWord_spec hk B (if col then 3 * t + 1 else 2 * (t - 1)) rawW hraw
  have h3 := mkXorWord_spec hn _ k _ _ h2.2.1 (wOk_ext hext12 hrot.1)
  have hext13 := CB.ext_trans hext12 h3.2.2.1
  have h4 := mkXorWord_spec hn _ k _ _ h3.2.1 (wOk_ext hext13 hsch_ok)
  refine ⟨by omega, h4.2.1, CB.ext_trans hext13 h4.2.2.1, fun sched xs hxs hsch_val => ?_⟩
  rw [h4.2.2.2 xs hxs, h3.2.2.2 xs hxs, h2.2.2.2 xs hxs, h1.2.2.2 xs hxs,
    wordVal_ext hext12 hxs hrot.1, hrot.2 xs, wordVal_ext hext13 hxs hsch_ok, hsch_val]
  rfl

private def mkStateAtWord {n : Nat} (hn : 0 < n) (B : CB n) (k r : Nat)
    (schedW : Nat → Nat → Nat) (side : Bool) (rawW nameW : Nat → Nat) (t : Nat) :
    CB n × (Nat → Nat) :=
  let r0 := mkXorWord hn B k (rotWord k (if side then 3 else 1) rawW) nameW
  (List.range t).foldl (fun (st : CB n × (Nat → Nat)) tick =>
    mkStepWord hn st.1 k r schedW side rawW st.2 (tick + 1)) r0

private lemma mkStateAtWord_spec {n k r : Nat} (hn : 0 < n) (hk : 0 < k) (B : CB n)
    (schedW : Nat → Nat → Nat) (side : Bool)
    (rawW nameW : Nat → Nat) (t : Nat) (ht : t ≤ r)
    (hraw : WOk B k rawW) (hname : WOk B k nameW)
    (hsch_ok : ∀ j, 1 ≤ j → j ≤ 2 * r → WOk B k (schedW j)) :
    let res := mkStateAtWord hn B k r schedW side rawW nameW t
    res.1.gates.length ≤ B.gates.length + 5 * k + 27 * k * t ∧ WOk res.1 k res.2 ∧ B.Ext res.1 ∧
    ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
      (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
      wordVal res.1 xs k res.2 = stateAt k r sched side (wordVal B xs k rawW) (wordVal B xs k nameW) t := by
  induction t with
  | zero =>
    dsimp only [mkStateAtWord, List.range_zero, List.foldl_nil]
    have hrot := rotWord_spec hk B (if side then 3 else 1) rawW hraw
    have h0 := mkXorWord_spec hn B k _ nameW hrot.1 hname
    refine ⟨by omega, h0.2.1, h0.2.2.1, fun sched xs hxs _ => ?_⟩
    rw [h0.2.2.2 xs hxs, hrot.2 xs, stateAt_zero]
  | succ t ih =>
    obtain ⟨hl, hwok, hext, hev⟩ := ih (by omega)
    dsimp only [mkStateAtWord] at hl hwok hext hev ⊢
    rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
    have hj1 : 1 ≤ (if side then r + (t + 1) else t + 1) := by split_ifs <;> omega
    have hj2 : (if side then r + (t + 1) else t + 1) ≤ 2 * r := by split_ifs <;> omega
    have hs := mkStepWord_spec hn hk _ schedW side rawW _ (t + 1)
      (wOk_ext hext hraw) hwok (wOk_ext hext (hsch_ok _ hj1 hj2))
    refine ⟨by rw [Nat.mul_succ]; omega, hs.2.1, CB.ext_trans hext hs.2.2.1, fun sched xs hxs hsch_val => ?_⟩
    rw [hs.2.2.2 sched xs hxs (by rw [wordVal_ext hext hxs (hsch_ok _ hj1 hj2)]; exact hsch_val _ hj1 hj2),
      wordVal_ext hext hxs hraw, hev sched xs hxs hsch_val, stateAt_succ]

/-! ## Section 5B: Compiling Stages 0–4 (`pureDecode`) into a `FanInTwo` + `ReadsBack` circuit -/

private def bitsList (len v : Nat) : List Bool :=
  (List.range len).map (fun pos => v.testBit pos)

private lemma bitsList_length (len v : Nat) : (bitsList len v).length = len := by
  simp [bitsList]

private lemma bitsList_getD (len v i : Nat) :
    (bitsList len v).getD i false = if i < len then v.testBit i else false := by
  unfold bitsList
  by_cases hi : i < len
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi]

private lemma flatMap_bits_length (cnt len : Nat) (f : Nat → Nat) :
    ((List.range cnt).flatMap (fun j => bitsList len (f j))).length = cnt * len := by
  induction cnt with
  | zero => simp
  | succ cnt ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      bitsList_length, Nat.succ_mul]

private lemma flatMap_bits_getD (cnt len : Nat) (f : Nat → Nat) (j b : Nat)
    (hj : j < cnt) (hb : b < len) :
    ((List.range cnt).flatMap (fun i => bitsList len (f i))).getD (j * len + b) false =
      (f j).testBit b := by
  induction cnt with
  | zero => omega
  | succ cnt ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range cnt).flatMap (fun i => bitsList len (f i))).length = cnt * len :=
      flatMap_bits_length cnt len f
    by_cases hlt : j < cnt
    · have hidx : j * len + b < cnt * len := by
        have h1 : (j + 1) * len ≤ cnt * len := Nat.mul_le_mul_right len (by omega)
        rw [Nat.succ_mul] at h1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hlt
    · have hjeq : j = cnt := by omega
      subst hjeq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, bitsList_getD]
      simp [hb]

-- Stage 1: Binomial DP unranking circuit
private structure UnrankOut (n : Nat) where
  B : CB n
  remIdxW : Nat → Nat
  isOnesW : Nat → Nat
  codeW : Nat → Nat
  isOnesHist : Nat → Nat → Nat

private def mkUnrankStep {n : Nat} (hn : 0 < n) (q tries hw wF : Nat)
    (st : UnrankOut n) (s : Nat) : UnrankOut n :=
  let rem := tries - 1 - s
  let rTh := mkMapWord st.B hw (fun B' b =>
    mkAnyBit hn B' (tries + 1) (fun c => if (dpVal q rem c).testBit b then st.isOnesW c else wF))
  let rBit := mkLeWord hn rTh.1 hw rTh.2 st.remIdxW
  let rSub := mkSubWord hn rBit.1 hw st.remIdxW rTh.2
  let rRem := mkMuxWord hn rSub.1 hw rBit.2 rSub.2 st.remIdxW
  let rOnes := mkMapWord rRem.1 (tries + 1) (fun B' c =>
    mkMux hn B' rBit.2 (if c = 0 then wF else st.isOnesW (c - 1)) (st.isOnesW c))
  { B := rOnes.1
    remIdxW := rRem.2
    isOnesW := rOnes.2
    codeW := fun j => if j = tries - 1 - s then rBit.2 else st.codeW j
    isOnesHist := fun s' => if s' = s then st.isOnesW else st.isOnesHist s' }

private def mkUnrank {n : Nat} (hn : 0 < n) (q tries hw wF wT : Nat)
    (B : CB n) (idxPadW : Nat → Nat) : UnrankOut n :=
  let init : UnrankOut n :=
    { B := B
      remIdxW := idxPadW
      isOnesW := fun c => if c = 0 then wT else wF
      codeW := fun _ => wF
      isOnesHist := fun _ _ => wF }
  (List.range tries).foldl (mkUnrankStep hn q tries hw wF) init

private lemma mkUnrank_spec {n : Nat} (hn : 0 < n) (q tries hw wF wT : Nat)
    (B : CB n) (idxPadW : Nat → Nat)
    (hdp_lt : dpVal q tries 0 < 2 ^ hw)
    (hwF : wF < n + B.gates.length) (hwT : wT < n + B.gates.length)
    (hidx_ok : WOk B hw idxPadW)
    (hevalF : ∀ xs : List Bool, xs.length = n → B.eval xs wF = false)
    (hevalT : ∀ xs : List Bool, xs.length = n → B.eval xs wT = true) :
    let out := mkUnrank hn q tries hw wF wT B idxPadW
    out.B.gates.length ≤ B.gates.length + tries * ((tries + 2) * hw + 29 * hw + 4 * (tries + 1) + 2) ∧
    WOk out.B hw out.remIdxW ∧
    WOk out.B (tries + 1) out.isOnesW ∧
    WOk out.B tries out.codeW ∧
    (∀ s < tries, WOk out.B (tries + 1) (out.isOnesHist s)) ∧
    B.Ext out.B ∧
    ∀ xs : List Bool, xs.length = n →
      let idx := wordVal B xs hw idxPadW
      idx < dpVal q tries 0 →
      let unrk := unrankHigh q tries idx
      wordVal out.B xs hw out.remIdxW = unrk.1 ∧
      (∀ c < tries + 1, out.B.eval xs (out.isOnesW c) = decide (c = unrk.2.1)) ∧
      wordVal out.B xs tries out.codeW = unrk.2.2 ∧
      (∀ s < tries, ∀ c < tries + 1,
        out.B.eval xs (out.isOnesHist s c) = decide (c = prefixOnes tries unrk.2.2 s)) := by
  let stAt : Nat → UnrankOut n := fun t =>
    (List.range t).foldl (mkUnrankStep hn q tries hw wF)
      ⟨B, idxPadW, (fun c => if c = 0 then wT else wF), (fun _ => wF), (fun _ _ => wF)⟩
  let uAt : Nat → Nat → Nat × Nat × Nat := fun idx t =>
    (List.range t).foldl (unrankStep q tries) (idx, 0, 0)
  have hdp_mono : ∀ rem1 rem2 c, rem1 ≤ rem2 → dpVal q rem1 c ≤ dpVal q rem2 c := by
    intro rem1 rem2 c hle
    induction rem2 with
    | zero =>
      have : rem1 = 0 := by omega
      subst this; exact le_rfl
    | succ r2 ih =>
      by_cases heq : rem1 = r2 + 1
      · subst heq; exact le_rfl
      · rw [dpVal_succ]; have := ih (by omega); omega
  have hdp_step_lt : ∀ rem c, rem + c ≤ tries → dpVal q rem c ≤ dpVal q tries 0 := by
    have h : ∀ d rem c, rem + c = d → dpVal q rem c ≤ dpVal q d 0 := by
      intro d
      induction d with
      | zero =>
        intro rem c heq
        have : rem = 0 := by omega
        have : c = 0 := by omega
        subst_vars; exact le_rfl
      | succ d ih =>
        intro rem c heq
        cases c with
        | zero =>
          have : rem = d + 1 := by omega
          subst this; exact le_rfl
        | succ c =>
          -- dpVal q rem (c + 1) ≤ dpVal q (rem + 1) c ≤ dpVal q (d + 1) 0?
          -- Wait: prove by induction on c: dpVal q rem c ≤ dpVal q (rem + c) 0!
          have h1 : ∀ a b, dpVal q a b ≤ dpVal q (a + b) 0 := by
            intro a b
            induction b generalizing a with
            | zero => simp
            | succ b ihb =>
              have hstep : dpVal q a (b + 1) ≤ dpVal q (a + 1) b := by
                rw [dpVal_succ]; omega
              exact le_trans hstep (by simpa [Nat.add_assoc, Nat.add_comm 1 b] using ihb (a + 1))
          exact le_trans (h1 rem (c + 1)) (by rw [heq])
    intro rem c hle
    exact le_trans (h (rem + c) rem c rfl) (hdp_mono (rem + c) tries 0 hle)
  have hinv : ∀ t ≤ tries,
      let out := stAt t
      out.B.gates.length ≤ B.gates.length + t * ((tries + 2) * hw + 29 * hw + 4 * (tries + 1) + 2) ∧
      WOk out.B hw out.remIdxW ∧
      WOk out.B (tries + 1) out.isOnesW ∧
      WOk out.B tries out.codeW ∧
      (∀ s < t, WOk out.B (tries + 1) (out.isOnesHist s)) ∧
      B.Ext out.B ∧
      ∀ xs : List Bool, xs.length = n →
        let idx := wordVal B xs hw idxPadW
        idx < dpVal q tries 0 →
        wordVal out.B xs hw out.remIdxW = (uAt idx t).1 ∧
        (uAt idx t).1 < dpVal q (tries - t) (uAt idx t).2.1 ∧
        (uAt idx t).2.1 ≤ t ∧
        (∀ c < tries + 1, out.B.eval xs (out.isOnesW c) = decide (c = (uAt idx t).2.1)) ∧
        (∀ j < t, out.B.eval xs (out.codeW (tries - 1 - j)) = ((uAt idx t).2.2).testBit (t - 1 - j)) ∧
        (∀ s < t, ∀ c < tries + 1,
          out.B.eval xs (out.isOnesHist s c) = decide (c = (uAt idx s).2.1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [stAt, List.range_zero, List.foldl_nil]
      refine ⟨by simp, hidx_ok, fun c _ => by dsimp only; split_ifs <;> assumption, fun _ _ => hwF,
        fun s hs => by omega, CB.ext_refl B, fun xs hxs hidx => ?_⟩
      refine ⟨rfl, by simpa [uAt] using hidx, le_rfl, ?_, fun j hj => by omega, fun s hs => by omega⟩
      intro c _
      by_cases hc : c = 0
      · subst hc; simp [uAt, hevalT xs hxs]
      · simp [uAt, hc, hevalF xs hxs]
    | succ t ih =>
      intro ht
      obtain ⟨hl, hrem, hones, hcode, hhist, hext, hval⟩ := ih (by omega)
      have hstep_out : stAt (t + 1) = mkUnrankStep hn q tries hw wF (stAt t) t := by
        dsimp only [stAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep_out]
      unfold mkUnrankStep
      dsimp only
      let rem := tries - 1 - t
      have hwF' : wF < n + (stAt t).B.gates.length := lt_of_lt_of_le hwF (Nat.add_le_add_left hext.1 n)
      -- Analyze each sub-circuit of mkUnrankStep
      have hTh := mkMapWord_spec (stAt t).B hw (tries + 2)
        (fun B' b => mkAnyBit hn B' (tries + 1) (fun c => if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF))
        (fun xs b => decide (∃ c < tries + 1,
          (stAt t).B.eval xs (if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF) = true))
        (fun B' hext' b _ => by
          have ha := mkAnyBit_spec hn B' (tries + 1)
            (fun c => if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF)
            (fun c hc => by
              dsimp only
              split_ifs
              · exact lt_of_lt_of_le (hones c hc) (Nat.add_le_add_left hext'.1 n)
              · exact lt_of_lt_of_le hwF' (Nat.add_le_add_left hext'.1 n))
          refine ⟨by omega, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
          rw [ha.2.2.2 xs hxs]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            have hw1 : (if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF) < n + (stAt t).B.gates.length := by
              split_ifs
              · exact hones c hc
              · exact hwF'
            rwa [hext'.2 xs hxs _ hw1] at hce
          · rintro ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            have hw1 : (if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF) < n + (stAt t).B.gates.length := by
              split_ifs
              · exact hones c hc
              · exact hwF'
            rwa [hext'.2 xs hxs _ hw1])
      have hBit := mkLeWord_spec hn _ hw _ (stAt t).remIdxW hTh.2.1 (wOk_ext hTh.2.2.1 hrem)
      have hext1 := CB.ext_trans hTh.2.2.1 hBit.2.2.1
      have hSub := mkSubWord_spec hn _ hw (stAt t).remIdxW _ (wOk_ext hext1 hrem) (wOk_ext hBit.2.2.1 hTh.2.1)
      have hext2 := CB.ext_trans hext1 hSub.2.2.1
      have hRem := mkMuxWord_spec hn _ hw _ _ (stAt t).remIdxW
        (lt_of_lt_of_le hBit.2.1 (Nat.add_le_add_left hSub.2.2.1.1 n)) hSub.2.1 (wOk_ext hext2 hrem)
      have hext3 := CB.ext_trans hext2 hRem.2.2.1
      have hOnes := mkMapWord_spec _ (tries + 1) 4
        (fun B' c => mkMux hn B' _ (if c = 0 then wF else (stAt t).isOnesW (c - 1)) ((stAt t).isOnesW c))
        (fun xs c => if (mkLeWord hn _ hw _ (stAt t).remIdxW).1.eval xs (mkLeWord hn _ hw _ (stAt t).remIdxW).2
          then (stAt t).B.eval xs (if c = 0 then wF else (stAt t).isOnesW (c - 1))
          else (stAt t).B.eval xs ((stAt t).isOnesW c))
        (fun B' hext' c hc => by
          have hext_all := CB.ext_trans hext3 hext'
          have hbit_ok : (mkLeWord hn _ hw _ (stAt t).remIdxW).2 < n + B'.gates.length :=
            lt_of_lt_of_le hBit.2.1 (Nat.add_le_add_left (CB.ext_trans (CB.ext_trans hSub.2.2.1 hRem.2.2.1) hext').1 n)
          have h1ok : (if c = 0 then wF else (stAt t).isOnesW (c - 1)) < n + (stAt t).B.gates.length := by
            split_ifs; exact hwF'; exact hones (c - 1) (by omega)
          have hm := mkMux_spec hn B' _ _ _ hbit_ok
            (lt_of_lt_of_le h1ok (Nat.add_le_add_left hext_all.1 n))
            (lt_of_lt_of_le (hones c hc) (Nat.add_le_add_left hext_all.1 n))
          refine ⟨by omega, hm.2.1, hm.2.2.1, fun xs hxs => ?_⟩
          rw [hm.2.2.2 xs hxs, (CB.ext_trans (CB.ext_trans hSub.2.2.1 hRem.2.2.1) hext').2 xs hxs _ hBit.2.1,
            hext_all.2 xs hxs _ h1ok, hext_all.2 xs hxs _ (hones c hc)])
      have hext_step := CB.ext_trans hext3 hOnes.2.2.1
      refine ⟨le_trans hOnes.1 (by
          have h1 := hTh.1; have h2 := hBit.1; have h3 := hSub.1; have h4 := hRem.1
          have h4c : (tries + 1) * 4 = 4 * (tries + 1) := Nat.mul_comm _ _
          rw [Nat.mul_comm hw (tries + 2)] at h1
          rw [Nat.succ_mul t]
          omega),
        wOk_ext hOnes.2.2.1 hRem.2.1, hOnes.2.1, ?_, ?_, CB.ext_trans hext hext_step, ?_⟩
      · intro j hj
        by_cases heq : j = tries - 1 - t
        · subst heq; simp only [↓reduceIte]
          exact lt_of_lt_of_le hBit.2.1 (Nat.add_le_add_left (CB.ext_trans (CB.ext_trans hSub.2.2.1 hRem.2.2.1) hOnes.2.2.1).1 n)
        · simp only [heq, ↓reduceIte]; exact wOk_ext hext_step hcode j hj
      · intro s hs
        by_cases heq : s = t
        · subst heq; simp only [↓reduceIte]; exact wOk_ext hext_step hones
        · simp only [heq, ↓reduceIte]; exact wOk_ext hext_step (hhist s (by omega))
      · intro xs hxs hidx
        obtain ⟨hv_rem, hv_lt, hv_ones_le, hv_ones, hv_code, hv_hist⟩ := hval xs hxs hidx
        set idx := wordVal B xs hw idxPadW
        let rTh := mkMapWord (stAt t).B hw (fun B' b =>
          mkAnyBit hn B' (tries + 1) (fun c => if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF))
        let rBit := mkLeWord hn rTh.1 hw rTh.2 (stAt t).remIdxW
        have hth_val : wordVal rTh.1 xs hw rTh.2 = dpVal q rem (uAt idx t).2.1 := by
          have hdp_cur_lt : dpVal q rem (uAt idx t).2.1 < 2 ^ hw :=
            lt_of_le_of_lt (hdp_step_lt rem (uAt idx t).2.1 (by dsimp only [rem]; omega)) hdp_lt
          apply Nat.eq_of_testBit_eq
          intro b
          rw [testBit_wordVal]
          by_cases hb : b < hw
          · simp only [hb, ↓reduceIte, rTh, hTh.2.2.2 xs hxs b hb]
            have hiff : (∃ c < tries + 1,
                (stAt t).B.eval xs (if (dpVal q rem c).testBit b then (stAt t).isOnesW c else wF) = true) ↔
                (dpVal q rem (uAt idx t).2.1).testBit b = true := by
              constructor
              · rintro ⟨c, hc, hce⟩
                by_cases htb : (dpVal q rem c).testBit b = true
                · simp only [htb, ↓reduceIte, hv_ones c hc, decide_eq_true_eq] at hce
                  rwa [← hce]
                · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hce
                  rw [hext.2 xs hxs wF hwF, hevalF xs hxs] at hce
                  exact Bool.noConfusion hce
              · intro htb
                refine ⟨(uAt idx t).2.1, by omega, ?_⟩
                simp only [htb, ↓reduceIte, hv_ones (uAt idx t).2.1 (by omega), decide_true]
            cases htb : (dpVal q rem (uAt idx t).2.1).testBit b
            · exact decide_eq_false (mt hiff.mp (by rw [htb]; exact Bool.noConfusion))
            · exact decide_eq_true (hiff.mpr htb)
          · simp only [hb, ↓reduceIte]
            symm
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hdp_cur_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        have hbit_val : rBit.1.eval xs rBit.2 =
            decide (dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1) := by
          dsimp only [rBit]
          rw [hBit.2.2.2 xs hxs, hth_val, wordVal_ext hTh.2.2.1 hxs hrem, hv_rem]
        have hu_step : uAt idx (t + 1) = unrankStep q tries (uAt idx t) t := by
          dsimp only [uAt]; rw [List.range_succ, List.foldl_append]; rfl
        have hsub_tr : tries - t = rem + 1 := by dsimp only [rem]; omega
        have hsub_tr2 : tries - (t + 1) = rem := by dsimp only [rem]; omega
        rw [hsub_tr, dpVal_succ] at hv_lt
        rw [hu_step, hsub_tr2]
        unfold unrankStep
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [wordVal_ext hOnes.2.2.1 hxs hRem.2.1, hRem.2.2.2 xs hxs,
            hSub.2.2.1.2 xs hxs _ hBit.2.1, hbit_val]
          by_cases hle : dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1
          · simp only [hle, decide_true, ↓reduceIte]
            rw [hSub.2.2.2 xs hxs (by
              rw [wordVal_ext hext1 hxs hrem, hv_rem, wordVal_ext hBit.2.2.1 hxs hTh.2.1, hth_val]; exact hle),
              wordVal_ext hext1 hxs hrem, hv_rem, wordVal_ext hBit.2.2.1 hxs hTh.2.1, hth_val]
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [wordVal_ext hext2 hxs hrem, hv_rem]
        · dsimp only [rem] at hv_lt ⊢
          by_cases hle : dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1 <;>
            simp only [hle, ↓reduceIte] <;> omega
        · by_cases hle : dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1 <;>
            simp only [hle, ↓reduceIte] <;> omega
        · intro c hc
          rw [hOnes.2.2.2 xs hxs c hc, hbit_val]
          by_cases hle : dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1
          · simp only [hle, decide_true, ↓reduceIte]
            by_cases hc0 : c = 0
            · subst hc0; simp [hext.2 xs hxs wF hwF, hevalF xs hxs]
            · simp only [hc0, ↓reduceIte, hv_ones (c - 1) (by omega)]
              apply decide_eq_decide.mpr; omega
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hv_ones c hc]
        · intro j hj
          by_cases hjeq : j = t
          · subst hjeq
            simp only [↓reduceIte, Nat.sub_self]
            rw [(CB.ext_trans (CB.ext_trans hSub.2.2.1 hRem.2.2.1) hOnes.2.2.1).2 xs hxs _ hBit.2.1, hbit_val]
            by_cases hle : dpVal q (tries - 1 - j) (uAt idx j).2.1 ≤ (uAt idx j).1
            · simp only [hle, decide_true, ↓reduceIte, Nat.testBit_zero]
              have : (2 * (uAt idx j).2.2 + 1) % 2 = 1 := by omega
              simp [this]
            · simp only [hle, decide_false, ↓reduceIte, Nat.testBit_zero]
              have : (2 * (uAt idx j).2.2) % 2 = 0 := by omega
              simp [this]
          · have hne : tries - 1 - j ≠ tries - 1 - t := by omega
            simp only [hne, ↓reduceIte]
            rw [hext_step.2 xs hxs _ (hcode _ (by omega)), hv_code j (by omega)]
            have hsub1 : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
            rw [hsub1]
            by_cases hle : dpVal q (tries - 1 - t) (uAt idx t).2.1 ≤ (uAt idx t).1
            · simp only [hle, decide_true, ↓reduceIte, Nat.testBit_succ]
              have : (2 * (uAt idx t).2.2 + 1) / 2 = (uAt idx t).2.2 := by omega
              rw [this]
            · simp only [hle, decide_false, ↓reduceIte, Nat.testBit_succ]
              have : (2 * (uAt idx t).2.2) / 2 = (uAt idx t).2.2 := by omega
              rw [this]
        · intro s hs c hc
          by_cases hseq : s = t
          · subst hseq; simp only [↓reduceIte]
            rw [hext_step.2 xs hxs _ (hones c hc), hv_ones c hc]
          · simp only [hseq, ↓reduceIte]
            rw [hext_step.2 xs hxs _ (hhist s (by omega) c hc), hv_hist s (by omega) c hc]
  obtain ⟨hl, hrem, hones, hcode, hhist, hext, hval⟩ := hinv tries le_rfl
  refine ⟨hl, hrem, hones, hcode, hhist, hext, fun xs hxs hidx => ?_⟩
  obtain ⟨hv_rem, _, _, hv_ones, hv_code, hv_hist⟩ := hval xs hxs hidx
  have hcode_eq : wordVal (stAt tries).B xs tries (stAt tries).codeW = (unrankHigh q tries (wordVal B xs hw idxPadW)).2.2 := by
    have hlt_c := (unrank_spec q tries (wordVal B xs hw idxPadW) hidx).1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_wordVal]
    by_cases hi : i < tries
    · simp only [hi, ↓reduceIte]
      have h1 := hv_code (tries - 1 - i) (by omega)
      have hsub : tries - 1 - (tries - 1 - i) = i := by omega
      rwa [hsub] at h1
    · simp only [hi, ↓reduceIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_c (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨hv_rem, hv_ones, hcode_eq, fun s hs c hc => ?_⟩
  change (stAt tries).B.eval xs ((stAt tries).isOnesHist s c) = _
  rw [hv_hist s hs c hc]
  -- Show (uAt idx s).2.1 = prefixOnes tries (uAt idx tries).2.2 s
  have hpref : ∀ m ≤ tries, (uAt (wordVal B xs hw idxPadW) m).2.1 =
      prefixOnes tries (uAt (wordVal B xs hw idxPadW) tries).2.2 m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hm
      have h1 := ihm (by omega)
      have hstep : uAt (wordVal B xs hw idxPadW) (m + 1) = unrankStep q tries (uAt (wordVal B xs hw idxPadW) m) m := by
        dsimp only [uAt]; rw [List.range_succ, List.foldl_append]; rfl
      rw [hstep, prefixOnes_succ, ← h1]
      -- Identify codeBit tries (uAt idx tries).2.2 m with the branch of unrankStep!
      have hb_m : codeBit tries (uAt (wordVal B xs hw idxPadW) tries).2.2 m =
          decide (dpVal q (tries - 1 - m) (uAt (wordVal B xs hw idxPadW) m).2.1 ≤ (uAt (wordVal B xs hw idxPadW) m).1) := by
        -- From hinv (m + 1)
        have hstep_m := (hinv (m + 1) hm).2.2.2.2.2.2 xs hxs hidx
        have hb0 := hstep_m.2.2.2.2.1 m (by omega)
        rw [show m + 1 - 1 - m = 0 by omega] at hb0
        have hb_end := hv_code m (by omega)
        -- Use rank_unrank or simply compare bit 0 of uAt (m + 1) with codeBit via uAt back-shift!
        have hback : ∀ d ≤ tries, (uAt (wordVal B xs hw idxPadW) (tries - d)).2.2 =
            (uAt (wordVal B xs hw idxPadW) tries).2.2 >>> d := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have hnext := ihd (by omega)
            have hsu : tries - d = (tries - (d + 1)) + 1 := by omega
            rw [hsu] at hnext
            have hst : uAt (wordVal B xs hw idxPadW) (tries - (d + 1) + 1) =
                unrankStep q tries (uAt (wordVal B xs hw idxPadW) (tries - (d + 1))) (tries - (d + 1)) := by
              dsimp only [uAt]; rw [List.range_succ, List.foldl_append]; rfl
            rw [hst] at hnext
            unfold unrankStep at hnext
            have hdiv := congrArg (· / 2) hnext
            have hsr1 : ∀ x, x / 2 = x >>> 1 := fun x => by rw [Nat.shiftRight_eq_div_pow, pow_one]
            conv_rhs at hdiv => rw [hsr1, ← Nat.shiftRight_add]
            dsimp only at hdiv
            split_ifs at hdiv
            · have : (2 * (uAt (wordVal B xs hw idxPadW) (tries - (d + 1))).2.2 + 1) / 2 =
                  (uAt (wordVal B xs hw idxPadW) (tries - (d + 1))).2.2 := by omega
              simpa [this] using hdiv
            · have : (2 * (uAt (wordVal B xs hw idxPadW) (tries - (d + 1))).2.2) / 2 =
                  (uAt (wordVal B xs hw idxPadW) (tries - (d + 1))).2.2 := by omega
              simpa [this] using hdiv
        have hsh := hback (tries - (m + 1)) (by omega)
        rw [Nat.sub_sub_self hm, hstep] at hsh
        unfold unrankStep at hsh
        have h0 := congrArg (fun x => x.testBit 0) hsh
        rw [Nat.testBit_shiftRight, add_zero, show tries - (m + 1) = tries - 1 - m by omega] at h0
        dsimp only [codeBit]
        rw [← h0]
        dsimp only
        by_cases hle : dpVal q (tries - 1 - m) (uAt (wordVal B xs hw idxPadW) m).2.1 ≤ (uAt (wordVal B xs hw idxPadW) m).1
        · simp only [hle, decide_true, ↓reduceIte, Nat.testBit_zero]
          have : (2 * (uAt (wordVal B xs hw idxPadW) m).2.2 + 1) % 2 = 1 := by omega
          simp [this]
        · simp only [hle, decide_false, ↓reduceIte, Nat.testBit_zero]
          have : (2 * (uAt (wordVal B xs hw idxPadW) m).2.2) % 2 = 0 := by omega
          simp [this]
      rw [hb_m]
      unfold unrankStep
      dsimp only
      by_cases hle : dpVal q (tries - 1 - m) (uAt (wordVal B xs hw idxPadW) m).2.1 ≤ (uAt (wordVal B xs hw idxPadW) m).1
      · simp [hle]
      · simp [hle]
  rw [hpref s (by omega)]
  rfl

-- Stage 2: Triangular history inversion circuit
private def mkInvertHistory {n : Nat} (hn : 0 < n) (k r q ell wF : Nat)
    (B : CB n) (schedW : Nat → Nat → Nat) (leftW restW codeW : Nat → Nat)
    (isOnesHist : Nat → Nat → Nat) : CB n × (Nat → Nat) :=
  let m := 5 * r - 3 - q
  let tries := ell - 1
  let lowLen := m - tries
  let start := k - (2 * r - 2)
  -- Build isPivAt s j for s < tries, j < m
  let rPivAt := (List.range tries).foldl (fun (st : CB n × (Nat → Nat → Nat)) s =>
    let rRow := mkMapWord st.1 m (fun B' j =>
      mkAnyBit hn B' (tries + 1) (fun c => if pivRel k r q s c = j then isOnesHist s c else wF))
    (rRow.1, fun s' => if s' = s then rRow.2 else st.2 s')) (B, fun _ _ => wF)
  let isPivAt := rPivAt.2
  -- Build isPivW j for j < m
  let rIsPiv := mkMapWord rPivAt.1 m (fun B' j => mkAnyBit hn B' tries (fun s => isPivAt s j))
  let isPivW := rIsPiv.2
  -- Scatter restW into tag0W via shift register
  let rScat := (List.range m).foldl (fun (st : CB n × (Nat → Nat) × (Nat → Nat)) j =>
    let rNot := mkNot hn st.1 (isPivW j)
    let rBit := mkAnd hn rNot.1 rNot.2 (st.2.2 0)
    let shifted : Nat → Nat := fun i => if i + 1 < lowLen then st.2.2 (i + 1) else wF
    let rRem := mkMuxWord hn rBit.1 lowLen (isPivW j) st.2.2 shifted
    (rRem.1, (fun j' => if j' = j then rBit.2 else st.2.1 j'), rRem.2))
    (rIsPiv.1, (fun _ => wF), restW)
  -- Restore tries pivots
  (List.range tries).foldl (fun (st : CB n × (Nat → Nat)) s =>
    let tagPad : Nat → Nat := fun i => if i < m then st.2 i else wF
    let rSt := mkStateAtWord hn st.1 k r schedW false (rotWord k start tagPad) leftW (pivTime s - 1)
    let rMix := mkMixWord hn rSt.1 k 1 rSt.2
    let rAnds := mkMapWord rMix.1 (tries + 1) (fun B' c =>
      let gpos := (k - q + 3 * (r - pivTime s) + min (q - 1) c + 1) % k
      mkAnd hn B' (isOnesHist s c) (rMix.2 gpos))
    let rCur := mkAnyBit hn rAnds.1 (tries + 1) rAnds.2
    let rFlip := mkXor hn rCur.1 rCur.2 (codeW (tries - 1 - s))
    mkMapWord rFlip.1 m (fun B' j =>
      let rA := mkAnd hn B' rFlip.2 (isPivAt s j)
      mkXor hn rA.1 (st.2 j) rA.2)) (rScat.1, rScat.2.1)

private lemma mkInvertHistory_spec {n k r q ell wF : Nat} (hn : 0 < n)
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2)
    (B : CB n) (schedW : Nat → Nat → Nat) (leftW restW codeW : Nat → Nat)
    (isOnesHist : Nat → Nat → Nat)
    (hwF : wF < n + B.gates.length)
    (hsch_ok : ∀ j, 1 ≤ j → j ≤ 2 * r → WOk B k (schedW j))
    (hleft_ok : WOk B k leftW)
    (hrest_ok : WOk B (5 * r - 3 - q - (ell - 1)) restW)
    (hcode_ok : WOk B (ell - 1) codeW)
    (hhist_ok : ∀ s < ell - 1, WOk B (ell - 1 + 1) (isOnesHist s))
    (hevalF : ∀ xs : List Bool, xs.length = n → B.eval xs wF = false) :
    let m := 5 * r - 3 - q
    let tries := ell - 1
    let res := mkInvertHistory hn k r q ell wF B schedW leftW restW codeW isOnesHist
    res.1.gates.length ≤ B.gates.length +
      tries * m * (tries + 2) + m * (tries + 1) + m * (4 * (m - tries) + 2) +
      tries * (5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * m) ∧
    WOk res.1 m res.2 ∧ B.Ext res.1 ∧
    ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
      (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
      (∀ s < tries, ∀ c < tries + 1,
        B.eval xs (isOnesHist s c) = decide (c = prefixOnes tries (wordVal B xs tries codeW) s)) →
      wordVal res.1 xs m res.2 =
        invertHistory k r q ell sched (wordVal B xs k leftW) (wordVal B xs (m - tries) restW)
          (wordVal B xs tries codeW) := by
  intro m tries
  have hk_pos : 0 < k := by omega
  let lowLen := m - tries
  let start := k - (2 * r - 2)
  have hlow_pos : 0 < lowLen := by dsimp only [lowLen, m, tries]; omega
  -- Step A: isPivAt
  have hPivAt : ∀ t ≤ tries,
      let rP := (List.range t).foldl (fun (st : CB n × (Nat → Nat → Nat)) s =>
        let rRow := mkMapWord st.1 m (fun B' j =>
          mkAnyBit hn B' (tries + 1) (fun c => if pivRel k r q s c = j then isOnesHist s c else wF))
        (rRow.1, fun s' => if s' = s then rRow.2 else st.2 s')) (B, fun _ _ => wF)
      rP.1.gates.length ≤ B.gates.length + t * (m * (tries + 2)) ∧
      (∀ s < t, WOk rP.1 m (rP.2 s)) ∧ B.Ext rP.1 ∧
      ∀ xs : List Bool, xs.length = n →
        (∀ s < tries, ∀ c < tries + 1,
          B.eval xs (isOnesHist s c) = decide (c = prefixOnes tries (wordVal B xs tries codeW) s)) →
        ∀ s < t, ∀ j < m,
          rP.1.eval xs (rP.2 s j) = decide (pivRel k r q s (prefixOnes tries (wordVal B xs tries codeW) s) = j) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨by simp, fun s hs => by omega, CB.ext_refl B, fun _ _ _ s hs => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwok, hext, hev⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hRow := mkMapWord_spec _ m (tries + 2)
        (fun B' j => mkAnyBit hn B' (tries + 1) (fun c => if pivRel k r q t c = j then isOnesHist t c else wF))
        (fun xs j => decide (∃ c < tries + 1,
          B.eval xs (if pivRel k r q t c = j then isOnesHist t c else wF) = true))
        (fun B' hext' j _ => by
          have he := CB.ext_trans hext hext'
          have ha := mkAnyBit_spec hn B' (tries + 1)
            (fun c => if pivRel k r q t c = j then isOnesHist t c else wF)
            (fun c hc => by
              dsimp only
              split_ifs
              · exact wOk_ext he (hhist_ok t (by omega)) c hc
              · exact lt_of_lt_of_le hwF (Nat.add_le_add_left he.1 n))
          refine ⟨by omega, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
          rw [ha.2.2.2 xs hxs]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            have hw1 : (if pivRel k r q t c = j then isOnesHist t c else wF) < n + B.gates.length := by
              split_ifs
              · exact hhist_ok t (by omega) c hc
              · exact hwF
            rwa [he.2 xs hxs _ hw1] at hce
          · rintro ⟨c, hc, hce⟩
            refine ⟨c, hc, ?_⟩
            have hw1 : (if pivRel k r q t c = j then isOnesHist t c else wF) < n + B.gates.length := by
              split_ifs
              · exact hhist_ok t (by omega) c hc
              · exact hwF
            rwa [he.2 xs hxs _ hw1])
      refine ⟨le_trans hRow.1 (by rw [Nat.succ_mul]; omega), ?_, CB.ext_trans hext hRow.2.2.1, ?_⟩
      · intro s hs
        by_cases heq : s = t
        · subst heq; simp only [↓reduceIte]; exact hRow.2.1
        · simp only [heq, ↓reduceIte]; exact wOk_ext hRow.2.2.1 (hwok s (by omega))
      · intro xs hxs hoh s hs j hj
        by_cases heq : s = t
        · subst heq
          simp only [↓reduceIte, hRow.2.2.2 xs hxs j hj]
          have hle_p : prefixOnes tries (wordVal B xs tries codeW) s < tries + 1 := by
            have := prefixOnes_le tries (wordVal B xs tries codeW) s; omega
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨c, hc, hce⟩
            by_cases hp : pivRel k r q s c = j
            · simp only [hp, ↓reduceIte, hoh s (by omega) c hc, decide_eq_true_eq] at hce
              rwa [← hce]
            · simp only [hp, ↓reduceIte, hevalF xs hxs] at hce
              exact Bool.noConfusion hce
          · intro hp
            refine ⟨prefixOnes tries (wordVal B xs tries codeW) s, hle_p, ?_⟩
            simp only [hp, ↓reduceIte, hoh s (by omega) _ hle_p, decide_true]
        · simp only [heq, ↓reduceIte]
          rw [hRow.2.2.1.2 xs hxs _ (hwok s (by omega) j hj)]
          exact hev xs hxs hoh s (by omega) j hj
  obtain ⟨hlA, hwA, hextA, hevA⟩ := hPivAt tries le_rfl
  -- Step B: isPivW
  let rPivAt := (List.range tries).foldl (fun (st : CB n × (Nat → Nat → Nat)) s =>
    let rRow := mkMapWord st.1 m (fun B' j =>
      mkAnyBit hn B' (tries + 1) (fun c => if pivRel k r q s c = j then isOnesHist s c else wF))
    (rRow.1, fun s' => if s' = s then rRow.2 else st.2 s')) (B, fun _ _ => wF)
  have hIsPiv := mkMapWord_spec rPivAt.1 m (tries + 1)
    (fun B' j => mkAnyBit hn B' tries (fun s => rPivAt.2 s j))
    (fun xs j => decide (∃ s < tries, rPivAt.1.eval xs (rPivAt.2 s j) = true))
    (fun B' hext' j hj => by
      have ha := mkAnyBit_spec hn B' tries (fun s => rPivAt.2 s j) (fun s hs => wOk_ext hext' (hwA s hs) j hj)
      refine ⟨by omega, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
      rw [ha.2.2.2 xs hxs]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨s, hs, hse⟩
        refine ⟨s, hs, ?_⟩
        rwa [hext'.2 xs hxs _ (hwA s hs j hj)] at hse
      · rintro ⟨s, hs, hse⟩
        refine ⟨s, hs, ?_⟩
        rwa [hext'.2 xs hxs _ (hwA s hs j hj)])
  let rIsPiv := mkMapWord rPivAt.1 m (fun B' j => mkAnyBit hn B' tries (fun s => rPivAt.2 s j))
  have hextAB := CB.ext_trans hextA hIsPiv.2.2.1
  have hevB : ∀ xs : List Bool, xs.length = n →
      (∀ s < tries, ∀ c < tries + 1,
        B.eval xs (isOnesHist s c) = decide (c = prefixOnes tries (wordVal B xs tries codeW) s)) →
      ∀ j < m, rIsPiv.1.eval xs (rIsPiv.2 j) = isPivCode k r q ell (wordVal B xs tries codeW) j := by
    intro xs hxs hoh j hj
    rw [hIsPiv.2.2.2 xs hxs j hj]
    unfold isPivCode
    have hiff : (∃ s < tries, rPivAt.1.eval xs (rPivAt.2 s j) = true) ↔
        ((List.range tries).any fun s => decide (pivRel k r q s (prefixOnes tries (wordVal B xs tries codeW) s) = j)) = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨s, hs, hse⟩
        rw [hevA xs hxs hoh s hs j hj] at hse
        exact ⟨s, List.mem_range.mpr hs, hse⟩
      · rintro ⟨s, hs, hse⟩
        have hs' := List.mem_range.mp hs
        exact ⟨s, hs', by rw [hevA xs hxs hoh s hs' j hj]; exact hse⟩
    cases h : ((List.range tries).any fun s => decide (pivRel k r q s (prefixOnes tries (wordVal B xs tries codeW) s) = j))
    · exact decide_eq_false (mt hiff.mp (by simp [h]))
    · exact decide_eq_true (hiff.mpr h)
  -- Step C: scatterRest
  have hScat : ∀ t ≤ m,
      let rS := (List.range t).foldl (fun (st : CB n × (Nat → Nat) × (Nat → Nat)) j =>
        let rNot := mkNot hn st.1 (rIsPiv.2 j)
        let rBit := mkAnd hn rNot.1 rNot.2 (st.2.2 0)
        let shifted : Nat → Nat := fun i => if i + 1 < lowLen then st.2.2 (i + 1) else wF
        let rRem := mkMuxWord hn rBit.1 lowLen (rIsPiv.2 j) st.2.2 shifted
        (rRem.1, (fun j' => if j' = j then rBit.2 else st.2.1 j'), rRem.2))
        (rIsPiv.1, (fun _ => wF), restW)
      rS.1.gates.length ≤ rIsPiv.1.gates.length + t * (4 * lowLen + 2) ∧
      WOk rS.1 m rS.2.1 ∧ WOk rS.1 lowLen rS.2.2 ∧ rIsPiv.1.Ext rS.1 ∧
      ∀ xs : List Bool, xs.length = n →
        (∀ s < tries, ∀ c < tries + 1,
          B.eval xs (isOnesHist s c) = decide (c = prefixOnes tries (wordVal B xs tries codeW) s)) →
        wordVal rS.1 xs t rS.2.1 = (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).1 ∧
        wordVal rS.1 xs lowLen rS.2.2 = (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp, fun _ _ => lt_of_lt_of_le hwF (Nat.add_le_add_left hextAB.1 n),
        wOk_ext hextAB hrest_ok, CB.ext_refl _, fun xs hxs _ => ?_⟩
      exact ⟨by simp [wordVal, foldOr, scatterState], wordVal_ext hextAB hxs hrest_ok⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwT, hwR, hextS, hevS⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hp_ok := wOk_ext hextS hIsPiv.2.1 t (by omega)
      have hNot := mkNot_spec hn _ _ hp_ok
      have hBit := mkAnd_spec hn _ _ _ hNot.2.1 (lt_of_lt_of_le (hwR 0 hlow_pos) (Nat.add_le_add_left hNot.2.2.1.1 n))
      have hext12 := CB.ext_trans hNot.2.2.1 hBit.2.2.1
      have hSh_ok : WOk _ lowLen (fun i => if i + 1 < lowLen then _ else wF) := fun i hi => by
        dsimp only
        split_ifs with h1
        · exact wOk_ext hext12 hwR (i + 1) h1
        · exact lt_of_lt_of_le hwF (Nat.add_le_add_left (CB.ext_trans hextAB (CB.ext_trans hextS hext12)).1 n)
      have hRem := mkMuxWord_spec hn _ lowLen (rIsPiv.2 t) _ _
        (lt_of_lt_of_le hp_ok (Nat.add_le_add_left hext12.1 n)) (wOk_ext hext12 hwR) hSh_ok
      have hext_step := CB.ext_trans hext12 hRem.2.2.1
      refine ⟨calc _ ≤ _ + 4 * lowLen := hRem.1
          _ = _ + 1 + 4 * lowLen := by rw [hBit.1]
          _ = _ + 1 + 1 + 4 * lowLen := by rw [hNot.1]
          _ ≤ rIsPiv.1.gates.length + (t + 1) * (4 * lowLen + 2) := by rw [Nat.succ_mul t]; omega,
        ?_, hRem.2.1, CB.ext_trans hextS hext_step, ?_⟩
      · intro j hj
        by_cases heq : j = t
        · subst heq; simp only [↓reduceIte]; exact lt_of_lt_of_le hBit.2.1 (Nat.add_le_add_left hRem.2.2.1.1 n)
        · simp only [heq, ↓reduceIte]; exact wOk_ext hext_step hwT j hj
      · intro xs hxs hoh
        obtain ⟨hev1, hev2⟩ := hevS xs hxs hoh
        let stPrev := (List.range t).foldl (fun (st : CB n × (Nat → Nat) × (Nat → Nat)) j =>
          let rNot := mkNot hn st.1 (rIsPiv.2 j)
          let rBit := mkAnd hn rNot.1 rNot.2 (st.2.2 0)
          let shifted : Nat → Nat := fun i => if i + 1 < lowLen then st.2.2 (i + 1) else wF
          let rRem := mkMuxWord hn rBit.1 lowLen (rIsPiv.2 j) st.2.2 shifted
          (rRem.1, (fun j' => if j' = j then rBit.2 else st.2.1 j'), rRem.2))
          (rIsPiv.1, (fun _ => wF), restW)
        have hp_val : stPrev.1.eval xs (rIsPiv.2 t) =
            isPivCode k r q ell (wordVal B xs tries codeW) t := by
          rw [hextS.2 xs hxs _ (hIsPiv.2.1 t (by omega)), hevB xs hxs hoh t (by omega)]
        have hsc_step : scatterState (t + 1) (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW) =
            if isPivCode k r q ell (wordVal B xs tries codeW) t then
              scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)
            else
              ((scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).1 |||
                (((scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2.testBit 0).toNat <<< t),
               (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2 >>> 1) := by
          unfold scatterState; rw [List.range_succ, List.foldl_append]; rfl
        rw [hsc_step]
        let rNotS := mkNot hn stPrev.1 (rIsPiv.2 t)
        let rBitS := mkAnd hn rNotS.1 rNotS.2 (stPrev.2.2 0)
        have hsh_val : wordVal rBitS.1 xs lowLen (fun i => if i + 1 < lowLen then stPrev.2.2 (i + 1) else wF) =
            (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2 >>> 1 := by
          rw [← hev2]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [testBit_wordVal, Nat.testBit_shiftRight, testBit_wordVal]
          by_cases hi : i < lowLen
          · simp only [hi, ↓reduceIte]
            by_cases hi1 : i + 1 < lowLen
            · simp only [hi1, ↓reduceIte, show 1 + i = i + 1 by omega]
              exact hext12.2 xs hxs _ (hwR (i + 1) hi1)
            · simp only [hi1, ↓reduceIte, show 1 + i = i + 1 by omega]
              rw [(CB.ext_trans hextAB (CB.ext_trans hextS hext12)).2 xs hxs wF hwF, hevalF xs hxs]
          · have hnot1 : ¬ (1 + i < lowLen) := by omega
            simp [hi, hnot1]
        have hbit_val : rBitS.1.eval xs rBitS.2 =
            (!(isPivCode k r q ell (wordVal B xs tries codeW) t) &&
              (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2.testBit 0) := by
          dsimp only [rBitS, rNotS]
          rw [hBit.2.2.2 xs hxs, hNot.2.2.2 xs hxs, hNot.2.2.1.2 xs hxs _ (hwR 0 hlow_pos), hp_val]
          have h0 : (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2.testBit 0 =
              stPrev.1.eval xs (stPrev.2.2 0) := by
            rw [← hev2, testBit_wordVal]; simp only [hlow_pos, ↓reduceIte]; rfl
          rw [h0]
        constructor
        · apply Nat.eq_of_testBit_eq
          intro i
          rw [testBit_wordVal]
          by_cases hit : i < t
          · have hne : i ≠ t := by omega
            have hi1 : i < t + 1 := by omega
            simp only [hi1, hne, ↓reduceIte]
            rw [hext_step.2 xs hxs _ (hwT i (by omega))]
            have hprev_b : stPrev.1.eval xs (stPrev.2.1 i) =
                (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).1.testBit i := by
              rw [← hev1, testBit_wordVal]; simp only [hit, ↓reduceIte]; rfl
            rw [hprev_b]
            cases isPivCode k r q ell (wordVal B xs tries codeW) t
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hnot : ¬ (t ≤ i) := by omega
              simp [hnot]
            · simp
          · by_cases hieq : i = t
            · subst hieq
              simp only [Nat.lt_succ_self, ↓reduceIte]
              rw [hRem.2.2.1.2 xs hxs _ hBit.2.1, hbit_val]
              cases hp : isPivCode k r q ell (wordVal B xs tries codeW) i
              · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                  Nat.testBit_or, Nat.testBit_shiftLeft, le_rfl, decide_true, Nat.sub_self, Bool.true_and]
                have hhi : (scatterState i (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).1.testBit i = false :=
                  Nat.testBit_lt_two_pow (scatterState_spec i _ _).1
                rw [hhi, Bool.false_or]
                cases (scatterState i (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2.testBit 0 <;> simp
              · simp only [Bool.not_true, Bool.false_and, ↓reduceIte]
                symm
                exact Nat.testBit_lt_two_pow (scatterState_spec i _ _).1
            · have hnot1 : ¬ (i < t + 1) := by omega
              simp only [hnot1, ↓reduceIte]
              symm
              cases isPivCode k r q ell (wordVal B xs tries codeW) t
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hlt1 : (scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).1 |||
                    (((scatterState t (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)).2.testBit 0).toNat <<< t) < 2 ^ (t + 1) := by
                  apply Nat.or_lt_two_pow
                  · exact lt_trans (scatterState_spec t _ _).1 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self t))
                  · cases (scatterState t _ _).2.testBit 0 <;> simp [Nat.shiftLeft_eq, Nat.pow_succ']
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega)))
              · simp only [↓reduceIte]
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (scatterState_spec t _ _).1 (Nat.pow_le_pow_right (by omega) (by omega)))
        · rw [hRem.2.2.2 xs hxs, hext12.2 xs hxs _ hp_ok, hp_val, wordVal_ext hext12 hxs hwR, hev2, hsh_val]
          cases isPivCode k r q ell (wordVal B xs tries codeW) t <;> simp
  obtain ⟨hlC, hwC, _, hextC, hevC⟩ := hScat m le_rfl
  let rScat := (List.range m).foldl (fun (st : CB n × (Nat → Nat) × (Nat → Nat)) j =>
    let rNot := mkNot hn st.1 (rIsPiv.2 j)
    let rBit := mkAnd hn rNot.1 rNot.2 (st.2.2 0)
    let shifted : Nat → Nat := fun i => if i + 1 < lowLen then st.2.2 (i + 1) else wF
    let rRem := mkMuxWord hn rBit.1 lowLen (rIsPiv.2 j) st.2.2 shifted
    (rRem.1, (fun j' => if j' = j then rBit.2 else st.2.1 j'), rRem.2))
    (rIsPiv.1, (fun _ => wF), restW)
  have hextABC := CB.ext_trans hextAB hextC
  -- Step D: restore tries pivots
  have hRest : ∀ t ≤ tries,
      let rD := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) s =>
        let tagPad : Nat → Nat := fun i => if i < m then st.2 i else wF
        let rSt := mkStateAtWord hn st.1 k r schedW false (rotWord k start tagPad) leftW (pivTime s - 1)
        let rMix := mkMixWord hn rSt.1 k 1 rSt.2
        let rAnds := mkMapWord rMix.1 (tries + 1) (fun B' c =>
          let gpos := (k - q + 3 * (r - pivTime s) + min (q - 1) c + 1) % k
          mkAnd hn B' (isOnesHist s c) (rMix.2 gpos))
        let rCur := mkAnyBit hn rAnds.1 (tries + 1) rAnds.2
        let rFlip := mkXor hn rCur.1 rCur.2 (codeW (tries - 1 - s))
        mkMapWord rFlip.1 m (fun B' j =>
          let rA := mkAnd hn B' rFlip.2 (rPivAt.2 s j)
          mkXor hn rA.1 (st.2 j) rA.2)) (rScat.1, rScat.2.1)
      rD.1.gates.length ≤ rScat.1.gates.length + t * (5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * m) ∧
      WOk rD.1 m rD.2 ∧ rScat.1.Ext rD.1 ∧
      ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
        (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
        (∀ s < tries, ∀ c < tries + 1,
          B.eval xs (isOnesHist s c) = decide (c = prefixOnes tries (wordVal B xs tries codeW) s)) →
        wordVal rD.1 xs m rD.2 =
          (List.range t).foldl (invertHistStep k r q ell sched (wordVal B xs k leftW) (wordVal B xs tries codeW))
            (scatterRest m (isPivCode k r q ell (wordVal B xs tries codeW)) (wordVal B xs lowLen restW)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp, hwC, CB.ext_refl _, fun _ xs hxs _ hoh => ?_⟩
      exact (hevC xs hxs hoh).1
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwT, hextD, hevD⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hextAll := CB.ext_trans hextABC hextD
      have hpad_ok : WOk _ k (fun i => if i < m then _ else wF) := fun i _ => by
        dsimp only
        split_ifs with h1
        · exact hwT i h1
        · exact lt_of_lt_of_le hwF (Nat.add_le_add_left hextAll.1 n)
      have hrot := rotWord_spec hk_pos _ start (fun i => if i < m then _ else wF) hpad_ok
      have htime_le : pivTime t - 1 ≤ r := by dsimp only [pivTime]; split_ifs <;> omega
      have hSt := mkStateAtWord_spec hn hk_pos _ schedW false _ leftW (pivTime t - 1) htime_le
        hrot.1 (wOk_ext hextAll hleft_ok) (fun j h1 h2 => wOk_ext hextAll (hsch_ok j h1 h2))
      have hMix := mkMixWord_spec hn hk_pos _ 1 _ hSt.2.1
      have hextSM := CB.ext_trans hSt.2.2.1 hMix.2.2.1
      let stD := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) s =>
        let tagPad : Nat → Nat := fun i => if i < m then st.2 i else wF
        let rSt := mkStateAtWord hn st.1 k r schedW false (rotWord k start tagPad) leftW (pivTime s - 1)
        let rMix := mkMixWord hn rSt.1 k 1 rSt.2
        let rAnds := mkMapWord rMix.1 (tries + 1) (fun B' c =>
          let gpos := (k - q + 3 * (r - pivTime s) + min (q - 1) c + 1) % k
          mkAnd hn B' (isOnesHist s c) (rMix.2 gpos))
        let rCur := mkAnyBit hn rAnds.1 (tries + 1) rAnds.2
        let rFlip := mkXor hn rCur.1 rCur.2 (codeW (tries - 1 - s))
        mkMapWord rFlip.1 m (fun B' j =>
          let rA := mkAnd hn B' rFlip.2 (rPivAt.2 s j)
          mkXor hn rA.1 (st.2 j) rA.2)) (rScat.1, rScat.2.1)
      let rStD := mkStateAtWord hn stD.1 k r schedW false (rotWord k start (fun i => if i < m then stD.2 i else wF)) leftW (pivTime t - 1)
      let rMixD := mkMixWord hn rStD.1 k 1 rStD.2
      have hAnds := mkMapWord_spec rMixD.1 (tries + 1) 1
        (fun B' c => mkAnd hn B' (isOnesHist t c) (rMixD.2 ((k - q + 3 * (r - pivTime t) + min (q - 1) c + 1) % k)))
        (fun xs c => B.eval xs (isOnesHist t c) &&
          rMixD.1.eval xs (rMixD.2 ((k - q + 3 * (r - pivTime t) + min (q - 1) c + 1) % k)))
        (fun B' hext' c hc => by
          have he1 := CB.ext_trans hextAll (CB.ext_trans hextSM hext')
          have ha := mkAnd_spec hn B' (isOnesHist t c) (rMixD.2 ((k - q + 3 * (r - pivTime t) + min (q - 1) c + 1) % k))
            (wOk_ext he1 (hhist_ok t (by omega)) c hc) (wOk_ext hext' hMix.2.1 _ (Nat.mod_lt _ hk_pos))
          refine ⟨le_of_eq ha.1, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
          rw [ha.2.2.2 xs hxs, he1.2 xs hxs _ (hhist_ok t (by omega) c hc),
            hext'.2 xs hxs _ (hMix.2.1 _ (Nat.mod_lt _ hk_pos))])
      have hCur := mkAnyBit_spec hn _ (tries + 1) _ hAnds.2.1
      have hextAC := CB.ext_trans hAnds.2.2.1 hCur.2.2.1
      have hFlip := mkXor_spec hn _ _ (codeW (tries - 1 - t)) hCur.2.1
        (wOk_ext (CB.ext_trans hextAll (CB.ext_trans hextSM hextAC)) hcode_ok _ (by omega))
      have hext1 := CB.ext_trans hextSM (CB.ext_trans hextAC hFlip.2.2.1)
      let rAndsD := mkMapWord rMixD.1 (tries + 1) (fun B' c =>
        let gpos := (k - q + 3 * (r - pivTime t) + min (q - 1) c + 1) % k
        mkAnd hn B' (isOnesHist t c) (rMixD.2 gpos))
      let rCurD := mkAnyBit hn rAndsD.1 (tries + 1) rAndsD.2
      let rFlipD := mkXor hn rCurD.1 rCurD.2 (codeW (tries - 1 - t))
      have hUpd := mkMapWord_spec rFlipD.1 m 6
        (fun B' j =>
          let rA := mkAnd hn B' rFlipD.2 (rPivAt.2 t j)
          mkXor hn rA.1 (stD.2 j) rA.2)
        (fun xs j => xor (stD.1.eval xs (stD.2 j))
          (rFlipD.1.eval xs rFlipD.2 && rPivAt.1.eval xs (rPivAt.2 t j)))
        (fun B' hext' j hj => by
          have heP := CB.ext_trans hIsPiv.2.2.1 (CB.ext_trans hextC (CB.ext_trans hextD (CB.ext_trans hext1 hext')))
          have heT := CB.ext_trans hext1 hext'
          have ha := mkAnd_spec hn B' rFlipD.2 (rPivAt.2 t j)
            (lt_of_lt_of_le hFlip.2.1 (Nat.add_le_add_left hext'.1 n)) (wOk_ext heP (hwA t (by omega)) j hj)
          have hx := mkXor_spec hn _ (stD.2 j) _ (wOk_ext (CB.ext_trans heT ha.2.2.1) hwT j hj) ha.2.1
          refine ⟨by rw [hx.1, ha.1], hx.2.1, CB.ext_trans ha.2.2.1 hx.2.2.1, fun xs hxs => ?_⟩
          rw [hx.2.2.2 xs hxs, ha.2.2.2 xs hxs, (CB.ext_trans heT ha.2.2.1).2 xs hxs _ (hwT j hj),
            hext'.2 xs hxs _ hFlip.2.1, heP.2 xs hxs _ (hwA t (by omega) j hj)])
      have hmul_le : 27 * k * (pivTime t - 1) ≤ 27 * k * r := Nat.mul_le_mul_left _ htime_le
      refine ⟨calc _ ≤ _ + m * 6 := hUpd.1
            _ = _ + 5 + m * 6 := by rw [hFlip.1]
            _ = _ + (tries + 1) + 1 + 5 + m * 6 := by rw [hCur.1]
            _ ≤ _ + (tries + 1) * 1 + (tries + 1) + 1 + 5 + m * 6 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hAnds.1 _) 1) 5) _
            _ ≤ _ + 10 * k + (tries + 1) * 1 + (tries + 1) + 1 + 5 + m * 6 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hMix.1 _) _) 1) 5) _
            _ ≤ _ + 5 * k + 27 * k * (pivTime t - 1) + 10 * k + (tries + 1) * 1 + (tries + 1) + 1 + 5 + m * 6 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hSt.1 _) _) _) 1) 5) _
            _ ≤ rScat.1.gates.length + (t + 1) * (5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * m) := by
              have h6c : m * 6 = 6 * m := Nat.mul_comm _ _
              have := hl
              rw [Nat.succ_mul t]; omega,
        hUpd.2.1, CB.ext_trans hextD (CB.ext_trans hext1 hUpd.2.2.1), fun sched xs hxs hsch hoh => ?_⟩
      rw [List.foldl_append]; dsimp only [List.foldl]
      have htag_eq := hevD sched xs hxs hsch hoh
      have hpad_val : wordVal stD.1 xs k (fun i => if i < m then stD.2 i else wF) = wordVal stD.1 xs m stD.2 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [testBit_wordVal, testBit_wordVal]
        by_cases hi : i < m
        · have hik : i < k := by dsimp only [m] at hi; omega
          simp [hi, hik]
        · by_cases hik : i < k
          · simp only [hi, hik, ↓reduceIte]
            rw [hextAll.2 xs hxs wF hwF, hevalF xs hxs]
          · simp [hi, hik]
      have hmix_val : wordVal rMixD.1 xs k rMixD.2 =
          mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1)) := by
        dsimp only [rMixD, rStD]
        rw [hMix.2.2.2 xs hxs, hSt.2.2.2 sched xs hxs (fun j h1 h2 => by
          rw [wordVal_ext hextAll hxs (hsch_ok j h1 h2)]; exact hsch j h1 h2),
          hrot.2 xs, hpad_val, wordVal_ext hextAll hxs hleft_ok]
      let cntT := prefixOnes tries (wordVal B xs tries codeW) t
      have hcntT_lt : cntT < tries + 1 := by have := prefixOnes_le tries (wordVal B xs tries codeW) t; omega
      have hcur_val : rCurD.1.eval xs rCurD.2 =
          (mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
            ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k) := by
        dsimp only [rCurD]
        rw [hCur.2.2.2 xs hxs]
        have hiff : (∃ c < tries + 1, rAndsD.1.eval xs (rAndsD.2 c) = true) ↔
            (mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
              ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k) = true := by
          constructor
          · rintro ⟨c, hc, hce⟩
            rw [hAnds.2.2.2 xs hxs c hc, hoh t (by omega) c hc] at hce
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
            rcases hce with ⟨rfl, hm⟩
            rw [← hmix_val, testBit_wordVal]
            simpa [Nat.mod_lt _ hk_pos] using hm
          · intro hm
            refine ⟨cntT, hcntT_lt, ?_⟩
            rw [hAnds.2.2.2 xs hxs cntT hcntT_lt, hoh t (by omega) cntT hcntT_lt]
            simp only [cntT, decide_true, Bool.true_and]
            rw [← hmix_val, testBit_wordVal] at hm
            simpa [Nat.mod_lt _ hk_pos] using hm
        cases h : (mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
            ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k)
        · exact decide_eq_false (mt hiff.mp (by rw [h]; exact Bool.noConfusion))
        · exact decide_eq_true (hiff.mpr h)
      have hflip_val : rFlipD.1.eval xs rFlipD.2 =
          xor ((mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
            ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k))
            (codeBit tries (wordVal B xs tries codeW) t) := by
        dsimp only [rFlipD]
        rw [hFlip.2.2.2 xs hxs, hcur_val,
          (CB.ext_trans hextAll (CB.ext_trans hextSM hextAC)).2 xs hxs _ (hcode_ok _ (by omega))]
        congr 1
        dsimp only [codeBit]; rw [testBit_wordVal]; simp [show tries - 1 - t < tries by omega]
      rw [← htag_eq]
      unfold invertHistStep
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_wordVal]
      by_cases hj : j < m
      · simp only [hj, ↓reduceIte]
        have hprev_j : stD.1.eval xs (stD.2 j) = (wordVal stD.1 xs m stD.2).testBit j := by
          rw [testBit_wordVal]; simp [hj]
        change (mkMapWord rFlipD.1 m (fun B' j =>
          let rA := mkAnd hn B' rFlipD.2 (rPivAt.2 t j)
          mkXor hn rA.1 (stD.2 j) rA.2)).1.eval xs
          ((mkMapWord rFlipD.1 m (fun B' j =>
            let rA := mkAnd hn B' rFlipD.2 (rPivAt.2 t j)
            mkXor hn rA.1 (stD.2 j) rA.2)).2 j) = _
        rw [hUpd.2.2.2 xs hxs j hj, hflip_val, hevA xs hxs hoh t (by omega) j hj, hprev_j]
        change xor ((wordVal stD.1 xs m stD.2).testBit j)
            (xor ((mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
              ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k))
              (codeBit tries (wordVal B xs tries codeW) t) && decide (pivRel k r q t cntT = j)) =
          (if xor ((mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
              ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k))
              (codeBit tries (wordVal B xs tries codeW) t)
            then wordVal stD.1 xs m stD.2 ^^^ (1 <<< pivRel k r q t cntT)
            else wordVal stD.1 xs m stD.2).testBit j
        by_cases hf : xor ((mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
            ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k))
            (codeBit tries (wordVal B xs tries codeW) t) = true
        · simp only [hf, ↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftLeft]
          by_cases hjeq : pivRel k r q t cntT = j
          · subst hjeq; simp
          · have hne : ¬ (pivRel k r q t cntT = j) := hjeq
            simp only [hne, decide_false, Bool.bne_false]
            by_cases hge : pivRel k r q t cntT ≤ j
            · cases hd : j - pivRel k r q t cntT with
              | zero => omega
              | succ dd => simp [hge, Nat.testBit_succ]
            · simp [hge]
        · simp [hf]
      · simp only [hj, ↓reduceIte]
        symm
        have hlt_step : (if xor ((mixK k 1 (stateAt k r sched false (rotK k start (wordVal stD.1 xs m stD.2)) (wordVal B xs k leftW) (pivTime t - 1))).testBit
            ((k - q + 3 * (r - pivTime t) + min (q - 1) cntT + 1) % k))
            (codeBit tries (wordVal B xs tries codeW) t)
            then wordVal stD.1 xs m stD.2 ^^^ (1 <<< pivRel k r q t cntT) else wordVal stD.1 xs m stD.2) < 2 ^ m := by
          split_ifs
          · apply Nat.xor_lt_two_pow (wordVal_lt stD.1 xs m stD.2)
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by omega) ((pivRel_lt_and_anti hq hqr h7r hell5 hellr h5ell _).1 t (by omega)).2
          · exact wordVal_lt stD.1 xs m stD.2
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_step (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨hlD, hwD, hextD, hevD⟩ := hRest tries le_rfl
  have hlA' : rPivAt.1.gates.length ≤ B.gates.length + tries * m * (tries + 2) := by
    rw [Nat.mul_assoc]; exact hlA
  have hlB' : rIsPiv.1.gates.length ≤ rPivAt.1.gates.length + m * (tries + 1) := hIsPiv.1
  have hlC' : rScat.1.gates.length ≤ rIsPiv.1.gates.length + m * (4 * (m - tries) + 2) := hlC
  refine ⟨le_trans hlD (by omega), hwD, CB.ext_trans hextABC hextD, fun sched xs hxs hsch hoh => ?_⟩
  exact hevD sched xs hxs hsch hoh

-- Stage 3: Unified constructive key recovery circuit!
private def mkRecoverKey {n : Nat} (hn : 0 < n) (k r q wF : Nat)
    (B : CB n) (schedW : Nat → Nat → Nat) (leftW rightW taW tbW tagW extraW : Nat → Nat)
    (hitsLtQW : Nat) : CB n × (Nat → Nat) :=
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let start := k - (2 * r - 2)
  let a := min h (k - u)
  let rW0 := mkMapWord B k (fun B' j =>
    if start ≤ j then (B', tagW (j - start))
    else if j < 3 * r - q - 1 then (B', tagW (j + (2 * r - 2)))
    else if start - q ≤ j then mkAnd hn B' hitsLtQW (extraW (j - (start - q)))
    else (B', wF))
  let rW1 := (List.range a).foldl (fun (st : CB n × (Nat → Nat)) step =>
    let idx := start - 1 - step
    let p := idx + (2 * r - 2)
    let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
    let rMix := mkMixWord hn rSt.1 k 1 rSt.2
    let rChi := mkChiWord hn rMix.1 k rMix.2
    let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
    let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
    let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
    (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0
  let colCount := start - a - (3 * r - q - 1)
  (List.range colCount).foldl (fun (st : CB n × (Nat → Nat)) step =>
    let idx := start - a - 1 - step
    let p := idx + (3 * r + 1)
    let rSt := mkStateAtWord hn st.1 k r schedW true st.2 rightW (r - 1)
    let rMix := mkMixWord hn rSt.1 k 2 rSt.2
    let rChi := mkChiWord hn rMix.1 k rMix.2
    let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW (2 * r) p)
    let rX2 := mkXor hn rX1.1 rX1.2 (tbW (p - z))
    (rX2.1, fun j => if j = idx then rX2.2 else st.2 j)) rW1

set_option maxHeartbeats 400000 in
private lemma mkRecoverKey_spec {n k r q wF : Nat} (hn : 0 < n)
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r) (hr5 : 5 ≤ r)
    (B : CB n) (schedW : Nat → Nat → Nat) (leftW rightW taW tbW tagW extraW : Nat → Nat)
    (hitsLtQW : Nat)
    (hwF : wF < n + B.gates.length)
    (hsch_ok : ∀ j, 1 ≤ j → j ≤ 2 * r → WOk B k (schedW j))
    (hleft_ok : WOk B k leftW) (hright_ok : WOk B k rightW)
    (hta_ok : WOk B ((k + 1) / 2) taW) (htb_ok : WOk B ((k + 1) / 2) tbW)
    (htag_ok : WOk B (5 * r - 3 - q) tagW) (hextra_ok : WOk B q extraW)
    (hhits_ok : hitsLtQW < n + B.gates.length)
    (hevalF : ∀ xs : List Bool, xs.length = n → B.eval xs wF = false) :
    let res := mkRecoverKey hn k r q wF B schedW leftW rightW taW tbW tagW extraW hitsLtQW
    res.1.gates.length ≤ B.gates.length + k + k * (27 * k * r + 22 * k + 14) ∧
    WOk res.1 k res.2 ∧ B.Ext res.1 ∧
    ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
      (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
      wordVal res.1 xs k res.2 =
        recoverKey k r q sched (wordVal B xs k leftW) (wordVal B xs k rightW)
          (wordVal B xs ((k + 1) / 2) taW) (wordVal B xs ((k + 1) / 2) tbW)
          (wordVal B xs (5 * r - 3 - q) tagW) (wordVal B xs q extraW) (B.eval xs hitsLtQW) := by
  have hk_pos : 0 < k := by omega
  let h := (k + 1) / 2
  let z := k - h
  let u := 5 * r - 3
  let start := k - (2 * r - 2)
  let a := min h (k - u)
  let colCount := start - a - (3 * r - q - 1)
  have hW0 := mkMapWord_spec B k 1
    (fun B' j =>
      if start ≤ j then (B', tagW (j - start))
      else if j < 3 * r - q - 1 then (B', tagW (j + (2 * r - 2)))
      else if start - q ≤ j then mkAnd hn B' hitsLtQW (extraW (j - (start - q)))
      else (B', wF))
    (fun xs j =>
      if start ≤ j then (wordVal B xs (5 * r - 3 - q) tagW).testBit (j - start)
      else if j < 3 * r - q - 1 then (wordVal B xs (5 * r - 3 - q) tagW).testBit (j + (2 * r - 2))
      else if B.eval xs hitsLtQW && decide (start - q ≤ j) then (wordVal B xs q extraW).testBit (j - (start - q))
      else false)
    (fun B' hext' j hj => by
      by_cases h1 : start ≤ j
      · simp only [h1, ↓reduceIte]
        refine ⟨by omega, wOk_ext hext' htag_ok _ (by dsimp only [start]; omega), CB.ext_refl _, fun xs hxs => ?_⟩
        rw [hext'.2 xs hxs _ (htag_ok _ (by dsimp only [start]; omega)), testBit_wordVal]
        simp [show j - start < 5 * r - 3 - q by dsimp only [start]; omega]
      · by_cases h2 : j < 3 * r - q - 1
        · simp only [h1, h2, ↓reduceIte]
          refine ⟨by omega, wOk_ext hext' htag_ok _ (by omega), CB.ext_refl _, fun xs hxs => ?_⟩
          rw [hext'.2 xs hxs _ (htag_ok _ (by omega)), testBit_wordVal]
          simp [show j + (2 * r - 2) < 5 * r - 3 - q by omega]
        · by_cases h3 : start - q ≤ j
          · simp only [h1, h2, h3, ↓reduceIte]
            have ha := mkAnd_spec hn B' hitsLtQW (extraW (j - (start - q)))
              (lt_of_lt_of_le hhits_ok (Nat.add_le_add_left hext'.1 n))
              (wOk_ext hext' hextra_ok _ (by dsimp only [start]; omega))
            refine ⟨by omega, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
            rw [ha.2.2.2 xs hxs, hext'.2 xs hxs _ hhits_ok, hext'.2 xs hxs _ (hextra_ok _ (by dsimp only [start]; omega)),
              testBit_wordVal]
            simp only [show j - (start - q) < q by dsimp only [start]; omega, ↓reduceIte, h3, decide_true, Bool.and_true]
            cases B.eval xs hitsLtQW <;> simp
          · simp only [h1, h2, h3, ↓reduceIte]
            refine ⟨by omega, lt_of_lt_of_le hwF (Nat.add_le_add_left hext'.1 n), CB.ext_refl _, fun xs hxs => ?_⟩
            rw [hext'.2 xs hxs wF hwF, hevalF xs hxs]
            simp [h3])
  let rW0 := mkMapWord B k (fun B' j =>
    if start ≤ j then (B', tagW (j - start))
    else if j < 3 * r - q - 1 then (B', tagW (j + (2 * r - 2)))
    else if start - q ≤ j then mkAnd hn B' hitsLtQW (extraW (j - (start - q)))
    else (B', wF))
  have hw0_val : ∀ xs : List Bool, xs.length = n →
      wordVal rW0.1 xs k rW0.2 = foldOr (fun j =>
        if start ≤ j then (wordVal B xs (5 * r - 3 - q) tagW).testBit (j - start)
        else if j < 3 * r - q - 1 then (wordVal B xs (5 * r - 3 - q) tagW).testBit (j + (2 * r - 2))
        else if B.eval xs hitsLtQW && decide (start - q ≤ j) then (wordVal B xs q extraW).testBit (j - (start - q))
        else false) k := by
    intro xs hxs
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_wordVal, (foldOr_spec _ k).2 j]
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte]; exact hW0.2.2.2 xs hxs j hj
    · simp [hj]
  -- Row sweep loop
  have hRow : ∀ t ≤ a,
      let rR := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
        let idx := start - 1 - step
        let p := idx + (2 * r - 2)
        let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
        let rMix := mkMixWord hn rSt.1 k 1 rSt.2
        let rChi := mkChiWord hn rMix.1 k rMix.2
        let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
        let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
        let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
        (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0
      rR.1.gates.length ≤ rW0.1.gates.length + t * (27 * k * r + 22 * k + 14) ∧
      WOk rR.1 k rR.2 ∧ rW0.1.Ext rR.1 ∧
      ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
        (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
        wordVal rR.1 xs k rR.2 = (List.range t).foldl (fun w_ step =>
          let idx := start - 1 - step
          if B.eval xs hitsLtQW && decide (start - q ≤ idx) then w_
          else rowRecoverStep k r z sched (wordVal B xs k leftW) (wordVal B xs h taW) w_ idx) (wordVal rW0.1 xs k rW0.2) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨by simp, hW0.2.1, CB.ext_refl _, fun _ _ _ _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwW, hextR, hevR⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hextAll := CB.ext_trans hW0.2.2.1 hextR
      set idx := start - 1 - t
      set p := idx + (2 * r - 2)
      have hidx_lt : idx < k := by dsimp only [idx, start]; omega
      have hp_lt : p < k := by dsimp only [p, idx, start]; omega
      have hpz_lt : p - z < h := by dsimp only [p, idx, start, z, h, a, u]; omega
      have hSt := mkStateAtWord_spec hn hk_pos _ schedW false _ leftW (r - 1) (by omega)
        hwW (wOk_ext hextAll hleft_ok) (fun j h1 h2 => wOk_ext hextAll (hsch_ok j h1 h2))
      have hMix := mkMixWord_spec hn hk_pos _ 1 _ hSt.2.1
      have hChi := mkChiWord_spec hn hk_pos _ _ hMix.2.1
      have hext1 := CB.ext_trans hSt.2.2.1 (CB.ext_trans hMix.2.2.1 hChi.2.2.1)
      have hX1 := mkXor_spec hn _ _ (schedW r p) (hChi.2.1 p hp_lt)
        (wOk_ext (CB.ext_trans hextAll hext1) (hsch_ok r (by omega) (by omega)) p hp_lt)
      have hX2 := mkXor_spec hn _ _ (taW (p - z)) hX1.2.1
        (wOk_ext (CB.ext_trans hextAll (CB.ext_trans hext1 hX1.2.2.1)) hta_ok (p - z) hpz_lt)
      have hext2 := CB.ext_trans hext1 (CB.ext_trans hX1.2.2.1 hX2.2.2.1)
      have hmul_le : 27 * k * (r - 1) ≤ 27 * k * r := Nat.mul_le_mul_left _ (by omega)
      have hlen_x2 : (mkXor hn (mkXor hn (mkChiWord hn (mkMixWord hn (mkStateAtWord hn
          ((List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
            let idx := start - 1 - step
            let p := idx + (2 * r - 2)
            let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
            let rMix := mkMixWord hn rSt.1 k 1 rSt.2
            let rChi := mkChiWord hn rMix.1 k rMix.2
            let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
            let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
            let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
            (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0).1 k r schedW false _ leftW (r - 1)).1 k 1 _).1 k _).1 _ (schedW r p)).1 _ (taW (p - z))).1.gates.length ≤
          rW0.1.gates.length + t * (27 * k * r + 22 * k + 14) + (27 * k * r + 22 * k + 10) :=
        calc _ = _ + 5 := hX2.1
          _ = _ + 5 + 5 := by rw [hX1.1]
          _ ≤ _ + 7 * k + 5 + 5 := Nat.add_le_add_right (Nat.add_le_add_right hChi.1 5) 5
          _ ≤ _ + 10 * k + 7 * k + 5 + 5 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hMix.1 _) 5) 5
          _ ≤ _ + 5 * k + 27 * k * (r - 1) + 10 * k + 7 * k + 5 + 5 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hSt.1 _) _) 5) 5
          _ ≤ rW0.1.gates.length + t * (27 * k * r + 22 * k + 14) + (27 * k * r + 22 * k + 10) := by
            have := hl; omega
      by_cases hge : start - q ≤ idx
      · simp only [hge, ↓reduceIte]
        have hMux := mkMux_spec hn _ hitsLtQW _ _
          (lt_of_lt_of_le hhits_ok (Nat.add_le_add_left (CB.ext_trans hextAll hext2).1 n))
          (wOk_ext hext2 hwW idx hidx_lt) hX2.2.1
        have hext_step := CB.ext_trans hext2 hMux.2.2.1
        refine ⟨calc _ = _ + 4 := hMux.1
            _ ≤ rW0.1.gates.length + t * (27 * k * r + 22 * k + 14) + (27 * k * r + 22 * k + 10) + 4 :=
              Nat.add_le_add_right hlen_x2 4
            _ = rW0.1.gates.length + (t + 1) * (27 * k * r + 22 * k + 14) := by rw [Nat.succ_mul t]; omega,
          fun j hj => by
            by_cases heq : j = idx
            · subst heq; simp only [↓reduceIte]; exact hMux.2.1
            · simp only [heq, ↓reduceIte]; exact wOk_ext hext_step hwW j hj,
          CB.ext_trans hextR hext_step, fun sched xs hxs hsch => ?_⟩
        rw [List.foldl_append]; dsimp only [List.foldl]
        rw [← hevR sched xs hxs hsch]
        let stR := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
          let idx := start - 1 - step
          let p := idx + (2 * r - 2)
          let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
          let rMix := mkMixWord hn rSt.1 k 1 rSt.2
          let rChi := mkChiWord hn rMix.1 k rMix.2
          let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
          let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
          let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
          (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0
        let rStR := mkStateAtWord hn stR.1 k r schedW false stR.2 leftW (r - 1)
        let rMixR := mkMixWord hn rStR.1 k 1 rStR.2
        let rChiR := mkChiWord hn rMixR.1 k rMixR.2
        let rX1R := mkXor hn rChiR.1 (rChiR.2 p) (schedW r p)
        let rX2R := mkXor hn rX1R.1 rX1R.2 (taW (p - z))
        have hchi_v : wordVal rChiR.1 xs k rChiR.2 =
            chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1))) := by
          dsimp only [rChiR, rMixR, rStR]
          rw [hChi.2.2.2 xs hxs, hMix.2.2.2 xs hxs,
            hSt.2.2.2 sched xs hxs (fun j h1 h2 => by rw [wordVal_ext hextAll hxs (hsch_ok j h1 h2)]; exact hsch j h1 h2),
            wordVal_ext hextAll hxs hleft_ok]
        have hx2_v : rX2R.1.eval xs rX2R.2 =
            xor (xor ((chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1)))).testBit p)
              ((sched r).val.testBit p)) ((wordVal B xs h taW).testBit (p - z)) := by
          dsimp only [rX2R, rX1R]
          rw [hX2.2.2.2 xs hxs, hX1.2.2.2 xs hxs,
            (CB.ext_trans hextAll hext1).2 xs hxs _ (hsch_ok r (by omega) (by omega) p hp_lt),
            (CB.ext_trans hextAll (CB.ext_trans hext1 hX1.2.2.1)).2 xs hxs _ (hta_ok (p - z) hpz_lt)]
          have hc_b : rChiR.1.eval xs (rChiR.2 p) =
              (chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1)))).testBit p := by
            rw [← hchi_v, testBit_wordVal]; simp [hp_lt]
          have hs_b : B.eval xs (schedW r p) = (sched r).val.testBit p := by
            rw [← hsch r (by omega) (by omega), testBit_wordVal]; simp [hp_lt]
          have ht_b : B.eval xs (taW (p - z)) = (wordVal B xs h taW).testBit (p - z) := by
            rw [testBit_wordVal]; simp [hpz_lt]
          rw [hc_b, hs_b, ht_b]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [testBit_wordVal]
        have hge' : start - q ≤ start - 1 - t := hge
        by_cases hj : j < k
        · simp only [hj, ↓reduceIte]
          by_cases hjeq : j = idx
          · subst hjeq
            simp only [↓reduceIte, hMux.2.2.2 xs hxs, (CB.ext_trans hextAll hext2).2 xs hxs _ hhits_ok,
              hext2.2 xs hxs _ (hwW idx hidx_lt), hge', decide_true, Bool.and_true]
            change (if B.eval xs hitsLtQW then stR.1.eval xs (stR.2 idx) else rX2R.1.eval xs rX2R.2) = _
            rw [hx2_v]
            cases B.eval xs hitsLtQW
            · simp only [Bool.false_eq_true, ↓reduceIte, rowRecoverStep, testBit_setBitK, p, idx]; rfl
            · simp only [↓reduceIte, testBit_wordVal, hidx_lt]; rfl
          · simp only [hjeq, ↓reduceIte, hext_step.2 xs hxs _ (hwW j hj), hge', decide_true, Bool.and_true]
            change stR.1.eval xs (stR.2 j) = _
            have hprev_j : stR.1.eval xs (stR.2 j) = (wordVal stR.1 xs k stR.2).testBit j := by
              rw [testBit_wordVal]; simp [hj]
            rw [hprev_j]
            have hjeq' : j ≠ start - 1 - t := hjeq
            cases B.eval xs hitsLtQW
            · simp only [Bool.false_eq_true, ↓reduceIte, rowRecoverStep, testBit_setBitK, hjeq']; rfl
            · simp only [↓reduceIte]; rfl
        · simp only [hj, ↓reduceIte]
          symm
          have hlt_w : (if B.eval xs hitsLtQW && decide (start - q ≤ start - 1 - t) then wordVal stR.1 xs k stR.2
              else rowRecoverStep k r z sched (wordVal B xs k leftW) (wordVal B xs h taW) (wordVal stR.1 xs k stR.2) idx) < 2 ^ k := by
            split_ifs
            · exact wordVal_lt stR.1 xs k stR.2
            · exact setBitK_lt (wordVal_lt stR.1 xs k stR.2) hidx_lt _
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_w (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ j)))
      · simp only [hge, ↓reduceIte]
        refine ⟨le_trans hlen_x2 (by rw [Nat.succ_mul t]; omega),
          fun j hj => by
            by_cases heq : j = idx
            · subst heq; simp only [↓reduceIte]; exact hX2.2.1
            · simp only [heq, ↓reduceIte]; exact wOk_ext hext2 hwW j hj,
          CB.ext_trans hextR hext2, fun sched xs hxs hsch => ?_⟩
        rw [List.foldl_append]; dsimp only [List.foldl]
        rw [← hevR sched xs hxs hsch]
        let stR := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
          let idx := start - 1 - step
          let p := idx + (2 * r - 2)
          let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
          let rMix := mkMixWord hn rSt.1 k 1 rSt.2
          let rChi := mkChiWord hn rMix.1 k rMix.2
          let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
          let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
          let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
          (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0
        let rStR := mkStateAtWord hn stR.1 k r schedW false stR.2 leftW (r - 1)
        let rMixR := mkMixWord hn rStR.1 k 1 rStR.2
        let rChiR := mkChiWord hn rMixR.1 k rMixR.2
        let rX1R := mkXor hn rChiR.1 (rChiR.2 p) (schedW r p)
        let rX2R := mkXor hn rX1R.1 rX1R.2 (taW (p - z))
        have hchi_v : wordVal rChiR.1 xs k rChiR.2 =
            chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1))) := by
          dsimp only [rChiR, rMixR, rStR]
          rw [hChi.2.2.2 xs hxs, hMix.2.2.2 xs hxs,
            hSt.2.2.2 sched xs hxs (fun j h1 h2 => by rw [wordVal_ext hextAll hxs (hsch_ok j h1 h2)]; exact hsch j h1 h2),
            wordVal_ext hextAll hxs hleft_ok]
        have hx2_v : rX2R.1.eval xs rX2R.2 =
            xor (xor ((chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1)))).testBit p)
              ((sched r).val.testBit p)) ((wordVal B xs h taW).testBit (p - z)) := by
          dsimp only [rX2R, rX1R]
          rw [hX2.2.2.2 xs hxs, hX1.2.2.2 xs hxs,
            (CB.ext_trans hextAll hext1).2 xs hxs _ (hsch_ok r (by omega) (by omega) p hp_lt),
            (CB.ext_trans hextAll (CB.ext_trans hext1 hX1.2.2.1)).2 xs hxs _ (hta_ok (p - z) hpz_lt)]
          have hc_b : rChiR.1.eval xs (rChiR.2 p) =
              (chiK k (mixK k 1 (stateAt k r sched false (wordVal stR.1 xs k stR.2) (wordVal B xs k leftW) (r - 1)))).testBit p := by
            rw [← hchi_v, testBit_wordVal]; simp [hp_lt]
          have hs_b : B.eval xs (schedW r p) = (sched r).val.testBit p := by
            rw [← hsch r (by omega) (by omega), testBit_wordVal]; simp [hp_lt]
          have ht_b : B.eval xs (taW (p - z)) = (wordVal B xs h taW).testBit (p - z) := by
            rw [testBit_wordVal]; simp [hpz_lt]
          rw [hc_b, hs_b, ht_b]
        have hge' : ¬ (start - q ≤ start - 1 - t) := hge
        simp only [hge', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [testBit_wordVal]
        by_cases hj : j < k
        · simp only [hj, ↓reduceIte]
          by_cases hjeq : j = idx
          · subst hjeq
            simp only [↓reduceIte]
            change rX2R.1.eval xs rX2R.2 = _
            rw [hx2_v]
            simp only [rowRecoverStep, testBit_setBitK, ↓reduceIte, p, idx]; rfl
          · simp only [hjeq, ↓reduceIte, hext2.2 xs hxs _ (hwW j hj)]
            change stR.1.eval xs (stR.2 j) = _
            have hjeq' : j ≠ start - 1 - t := hjeq
            simp only [rowRecoverStep, testBit_setBitK, hjeq', ↓reduceIte, testBit_wordVal, hj]; rfl
        · simp only [hj, ↓reduceIte]
          symm
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (setBitK_lt (wordVal_lt stR.1 xs k stR.2) hidx_lt _)
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ j)))
  obtain ⟨hlR, hwR, hextR, hevR⟩ := hRow a le_rfl
  let rW1 := (List.range a).foldl (fun (st : CB n × (Nat → Nat)) step =>
    let idx := start - 1 - step
    let p := idx + (2 * r - 2)
    let rSt := mkStateAtWord hn st.1 k r schedW false st.2 leftW (r - 1)
    let rMix := mkMixWord hn rSt.1 k 1 rSt.2
    let rChi := mkChiWord hn rMix.1 k rMix.2
    let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW r p)
    let rX2 := mkXor hn rX1.1 rX1.2 (taW (p - z))
    let rNew := if start - q ≤ idx then mkMux hn rX2.1 hitsLtQW (st.2 idx) rX2.2 else rX2
    (rNew.1, fun j => if j = idx then rNew.2 else st.2 j)) rW0
  have hext01 := CB.ext_trans hW0.2.2.1 hextR
  have hcol_bounds : ∀ t < colCount,
      start - a - 1 - t < k ∧ start - a - 1 - t + (3 * r + 1) < k ∧
      start - a - 1 - t + (3 * r + 1) - z < h := by
    intro t ht; dsimp only [colCount, start, a, z, h, u] at ht ⊢; omega
  -- Col sweep loop
  have hCol : ∀ t ≤ colCount,
      let rC := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
        let idx := start - a - 1 - step
        let p := idx + (3 * r + 1)
        let rSt := mkStateAtWord hn st.1 k r schedW true st.2 rightW (r - 1)
        let rMix := mkMixWord hn rSt.1 k 2 rSt.2
        let rChi := mkChiWord hn rMix.1 k rMix.2
        let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW (2 * r) p)
        let rX2 := mkXor hn rX1.1 rX1.2 (tbW (p - z))
        (rX2.1, fun j => if j = idx then rX2.2 else st.2 j)) rW1
      rC.1.gates.length ≤ rW1.1.gates.length + t * (27 * k * r + 22 * k + 14) ∧
      WOk rC.1 k rC.2 ∧ rW1.1.Ext rC.1 ∧
      ∀ (sched : Nat → Fin (2 ^ k)) (xs : List Bool), xs.length = n →
        (∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B xs k (schedW j) = (sched j).val) →
        wordVal rC.1 xs k rC.2 = (List.range t).foldl (fun w_ step =>
          let idx := start - a - 1 - step
          colRecoverStep k r z sched (wordVal B xs k rightW) (wordVal B xs h tbW) w_ idx) (wordVal rW1.1 xs k rW1.2) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨by simp, hwR, CB.ext_refl _, fun _ _ _ _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hl, hwW, hextC, hevC⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]; dsimp only [List.foldl]
      have hextAll := CB.ext_trans hext01 hextC
      let idx := start - a - 1 - t
      let p := idx + (3 * r + 1)
      have ⟨hidx_lt, hp_lt, hpz_lt⟩ := hcol_bounds t (by omega)
      have hSt := mkStateAtWord_spec hn hk_pos _ schedW true _ rightW (r - 1) (by omega)
        hwW (wOk_ext hextAll hright_ok) (fun j h1 h2 => wOk_ext hextAll (hsch_ok j h1 h2))
      have hMix := mkMixWord_spec hn hk_pos _ 2 _ hSt.2.1
      have hChi := mkChiWord_spec hn hk_pos _ _ hMix.2.1
      have hext1 := CB.ext_trans hSt.2.2.1 (CB.ext_trans hMix.2.2.1 hChi.2.2.1)
      have hX1 := mkXor_spec hn _ _ (schedW (2 * r) p) (hChi.2.1 p hp_lt)
        (wOk_ext (CB.ext_trans hextAll hext1) (hsch_ok (2 * r) (by omega) (by omega)) p hp_lt)
      have hX2 := mkXor_spec hn _ _ (tbW (p - z)) hX1.2.1
        (wOk_ext (CB.ext_trans hextAll (CB.ext_trans hext1 hX1.2.2.1)) htb_ok (p - z) hpz_lt)
      have hext2 := CB.ext_trans hext1 (CB.ext_trans hX1.2.2.1 hX2.2.2.1)
      have hmul_le : 27 * k * (r - 1) ≤ 27 * k * r := Nat.mul_le_mul_left _ (by omega)
      refine ⟨calc _ = _ + 5 := hX2.1
            _ = _ + 5 + 5 := by rw [hX1.1]
            _ ≤ _ + 7 * k + 5 + 5 := Nat.add_le_add_right (Nat.add_le_add_right hChi.1 5) 5
            _ ≤ _ + 10 * k + 7 * k + 5 + 5 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hMix.1 _) 5) 5
            _ ≤ _ + 5 * k + 27 * k * (r - 1) + 10 * k + 7 * k + 5 + 5 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hSt.1 _) _) 5) 5
            _ ≤ rW1.1.gates.length + (t + 1) * (27 * k * r + 22 * k + 14) := by
              have := hl; rw [Nat.succ_mul t]; omega,
        fun j hj => by
          by_cases heq : j = start - a - 1 - t
          · subst heq; simp only [↓reduceIte]; exact hX2.2.1
          · simp only [heq, ↓reduceIte]; exact wOk_ext hext2 hwW j hj,
        CB.ext_trans hextC hext2, fun sched xs hxs hsch => ?_⟩
      rw [List.foldl_append]; dsimp only [List.foldl]
      rw [← hevC sched xs hxs hsch]
      let stC := (List.range t).foldl (fun (st : CB n × (Nat → Nat)) step =>
        let idx := start - a - 1 - step
        let p := idx + (3 * r + 1)
        let rSt := mkStateAtWord hn st.1 k r schedW true st.2 rightW (r - 1)
        let rMix := mkMixWord hn rSt.1 k 2 rSt.2
        let rChi := mkChiWord hn rMix.1 k rMix.2
        let rX1 := mkXor hn rChi.1 (rChi.2 p) (schedW (2 * r) p)
        let rX2 := mkXor hn rX1.1 rX1.2 (tbW (p - z))
        (rX2.1, fun j => if j = idx then rX2.2 else st.2 j)) rW1
      let rStC := mkStateAtWord hn stC.1 k r schedW true stC.2 rightW (r - 1)
      let rMixC := mkMixWord hn rStC.1 k 2 rStC.2
      let rChiC := mkChiWord hn rMixC.1 k rMixC.2
      let rX1C := mkXor hn rChiC.1 (rChiC.2 p) (schedW (2 * r) p)
      let rX2C := mkXor hn rX1C.1 rX1C.2 (tbW (p - z))
      have hchi_v : wordVal rChiC.1 xs k rChiC.2 =
          chiK k (mixK k 2 (stateAt k r sched true (wordVal stC.1 xs k stC.2) (wordVal B xs k rightW) (r - 1))) := by
        dsimp only [rChiC, rMixC, rStC]
        rw [hChi.2.2.2 xs hxs, hMix.2.2.2 xs hxs,
          hSt.2.2.2 sched xs hxs (fun j h1 h2 => by rw [wordVal_ext hextAll hxs (hsch_ok j h1 h2)]; exact hsch j h1 h2),
          wordVal_ext hextAll hxs hright_ok]
      have hx2_v : rX2C.1.eval xs rX2C.2 =
          xor (xor ((chiK k (mixK k 2 (stateAt k r sched true (wordVal stC.1 xs k stC.2) (wordVal B xs k rightW) (r - 1)))).testBit p)
            ((sched (2 * r)).val.testBit p)) ((wordVal B xs h tbW).testBit (p - z)) := by
        dsimp only [rX2C, rX1C]
        rw [hX2.2.2.2 xs hxs, hX1.2.2.2 xs hxs,
          (CB.ext_trans hextAll hext1).2 xs hxs _ (hsch_ok (2 * r) (by omega) (by omega) p hp_lt),
          (CB.ext_trans hextAll (CB.ext_trans hext1 hX1.2.2.1)).2 xs hxs _ (htb_ok (p - z) hpz_lt)]
        have hc_b : rChiC.1.eval xs (rChiC.2 p) =
            (chiK k (mixK k 2 (stateAt k r sched true (wordVal stC.1 xs k stC.2) (wordVal B xs k rightW) (r - 1)))).testBit p := by
          rw [← hchi_v, testBit_wordVal]; simp only [show p < k from hp_lt, ↓reduceIte]
        have hs_b : B.eval xs (schedW (2 * r) p) = (sched (2 * r)).val.testBit p := by
          rw [← hsch (2 * r) (by omega) (by omega), testBit_wordVal]; simp only [show p < k from hp_lt, ↓reduceIte]
        have ht_b : B.eval xs (tbW (p - z)) = (wordVal B xs h tbW).testBit (p - z) := by
          rw [testBit_wordVal]; simp only [show p - z < h from hpz_lt, ↓reduceIte]
        rw [hc_b, hs_b, ht_b]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_wordVal]
      by_cases hj : j < k
      · simp only [hj, ↓reduceIte]
        by_cases hjeq : j = start - a - 1 - t
        · subst hjeq
          simp only [↓reduceIte]
          change rX2C.1.eval xs rX2C.2 = _
          rw [hx2_v]
          simp only [colRecoverStep, testBit_setBitK, ↓reduceIte, p, idx]; rfl
        · simp only [hjeq, ↓reduceIte]
          rw [hext2.2 xs hxs _ (hwW j hj)]
          change stC.1.eval xs (stC.2 j) = _
          simp only [colRecoverStep, testBit_setBitK, hjeq, ↓reduceIte, testBit_wordVal, hj]; rfl
      · simp only [hj, ↓reduceIte]
        symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (setBitK_lt (wordVal_lt stC.1 xs k stC.2) hidx_lt _)
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ j)))
  obtain ⟨hlC, hwC, hextC, hevC⟩ := hCol colCount le_rfl
  have hac_le : a + colCount ≤ k := by dsimp only [a, colCount, start, h, u]; omega
  refine ⟨le_trans hlC (by
      have h1 : rW0.1.gates.length ≤ B.gates.length + k := by have := hW0.1; dsimp only [rW0]; omega
      have h2 : rW1.1.gates.length ≤ rW0.1.gates.length + a * (27 * k * r + 22 * k + 14) := hlR
      have hmul : (a + colCount) * (27 * k * r + 22 * k + 14) ≤ k * (27 * k * r + 22 * k + 14) :=
        Nat.mul_le_mul_right _ hac_le
      rw [Nat.add_mul] at hmul
      omega),
    hwC, CB.ext_trans hext01 hextC, fun sched xs hxs hsch => ?_⟩
  dsimp only [mkRecoverKey]
  rw [hevC sched xs hxs hsch, hevR sched xs hxs hsch, hw0_val xs hxs]
  rfl

-- Full decoder circuit assembly!
set_option maxHeartbeats 800000 in
private lemma build_full_decoder {k r q ell : Nat}
    (hq : 0 < q) (hqr : q + 2 ≤ r) (h7r : 7 * r + q ≤ k)
    (h6r : k - (k + 1) / 2 + q ≤ 6 * r)
    (hell5 : 5 ≤ ell) (hellr : ell ≤ r) (h5ell : 5 * ell + q ≤ 5 * r + 2) :
    let h := (k + 1) / 2
    let z := k - h
    let u := 5 * r - 3
    let tries := ell - 1
    let slots := 2 ^ (u - q - tries) * dpVal q tries 0
    let width := Nat.clog 2 slots
    let n := 2 * r * k + 2 * k + 2 * h + width
    ∃ (C : Circuit) (wires : Fin k → Fin (n + C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧
      C.output < n + C.size ∧ C.size ≤ 1048576 * (k + 1) ^ 6 * (r + 1) ∧
      ∀ (sched : Nat → Fin (2 ^ k)) (leftName rightName : Fin (2 ^ k))
        (ta tb : Fin (2 ^ h)) (addr : Fin (2 ^ width)),
        let xs := (List.range (2 * r)).flatMap (fun j => bitsList k (sched (j + 1)).val) ++
          bitsList k leftName.val ++ bitsList k rightName.val ++
          bitsList h ta.val ++ bitsList h tb.val ++ bitsList width addr.val
        let dec := pureDecode k r q ell sched leftName.val rightName.val ta.val tb.val addr.val
        C.eval xs = dec.1 ∧
        (∑ i : Fin k, ((C.wires xs).getD (wires i).val false).toNat * 2 ^ i.val) = dec.2 := by
  intro h z u tries slots width n
  have hr5 : 5 ≤ r := by omega
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by dsimp only [n]; omega
  let lowLen := u - q - tries
  have hslots_le_pow : slots ≤ 2 ^ width := Nat.le_pow_clog (by omega : 1 < 2) slots
  have hdp_ge2 : 2 ≤ dpVal q tries 0 := by
    have h1 : leafW q 0 ≤ dpVal q tries 0 := by
      unfold dpVal
      have h0 : 0 ∈ Finset.range (tries + 1) := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun t => Nat.choose tries t * leafW q (0 + t))
        (fun _ _ => Nat.zero_le _) h0
      simpa using this
    have h2 : 2 ≤ 2 ^ q := by
      have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
      simpa using this
    unfold leafW at h1
    simp only [hq, ↓reduceIte] at h1
    omega
  have hlow_lt_width : lowLen < width := by
    have h1 : 2 ^ lowLen < slots := by
      dsimp only [slots, lowLen]
      have := Nat.mul_le_mul_left (2 ^ (u - q - tries)) hdp_ge2
      have hpos := Nat.two_pow_pos (u - q - tries)
      omega
    have h2 : 2 ^ lowLen < 2 ^ width := lt_of_lt_of_le h1 hslots_le_pow
    by_contra hge
    have : 2 ^ width ≤ 2 ^ lowLen := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hwidth_le_u : width ≤ u := by
    have hslots_le_u : slots ≤ 2 ^ u := by
      have hdp := dpVal_le_pow q tries 0
      dsimp only [slots]
      calc 2 ^ (u - q - tries) * dpVal q tries 0
          ≤ 2 ^ (u - q - tries) * 2 ^ (tries + q) := Nat.mul_le_mul_left _ hdp
        _ = 2 ^ ((u - q - tries) + (tries + q)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ u := by congr 1; dsimp only [u, tries]; omega
    exact Nat.clog_le_of_le_pow hslots_le_u
  let highLen := width - lowLen
  let hw := highLen + 1
  have hdp_lt_hw : dpVal q tries 0 < 2 ^ hw := by
    have h1 : 2 ^ lowLen * dpVal q tries 0 ≤ 2 ^ lowLen * 2 ^ highLen := by
      rw [← Nat.pow_add, show lowLen + highLen = width by dsimp only [highLen]; omega]
      exact hslots_le_pow
    have h2 : dpVal q tries 0 ≤ 2 ^ highLen := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos lowLen)
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self highLen))
  -- Input wire maps
  let schedW : Nat → Nat → Nat := fun t i => (t - 1) * k + i
  let leftW : Nat → Nat := fun i => 2 * r * k + i
  let rightW : Nat → Nat := fun i => 2 * r * k + k + i
  let taW : Nat → Nat := fun i => 2 * r * k + 2 * k + i
  let tbW : Nat → Nat := fun i => 2 * r * k + 2 * k + h + i
  let addrW : Nat → Nat := fun i => 2 * r * k + 2 * k + 2 * h + i
  let restW : Nat → Nat := fun i => addrW i
  have hn : 0 < n := by dsimp only [n]; omega
  let B0 := CB.empty n
  let rF := mkFalse B0
  let wF := rF.2
  let rT := mkTrue rF.1
  let wT := rT.2
  let B1 := rT.1
  have hF := mkFalse_spec B0
  have hT := mkTrue_spec rF.1
  have hext01 : B0.Ext B1 := CB.ext_trans hF.2.2.1 hT.2.2.1
  have hwF1 : wF < n + B1.gates.length := lt_of_lt_of_le hF.2.1 (Nat.add_le_add_left hT.2.2.1.1 n)
  have hwT1 : wT < n + B1.gates.length := hT.2.1
  have hevF1 : ∀ xs : List Bool, xs.length = n → B1.eval xs wF = false := fun xs hxs => by
    rw [hT.2.2.1.2 xs hxs wF hF.2.1, hF.2.2.2 xs hxs]
  have hevT1 : ∀ xs : List Bool, xs.length = n → B1.eval xs wT = true := hT.2.2.2
  have hsch_ok1 : ∀ j, 1 ≤ j → j ≤ 2 * r → WOk B1 k (schedW j) := fun j h1 h2 i hi => by
    dsimp only [schedW, n]
    have hmul : (j - 1 + 1) * k ≤ 2 * r * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.succ_mul] at hmul; omega
  have hleft_ok1 : WOk B1 k leftW := fun i hi => by dsimp only [leftW, n]; omega
  have hright_ok1 : WOk B1 k rightW := fun i hi => by dsimp only [rightW, n]; omega
  have hta_ok1 : WOk B1 h taW := fun i hi => by dsimp only [taW, n]; omega
  have htb_ok1 : WOk B1 h tbW := fun i hi => by dsimp only [tbW, n]; omega
  have haddr_ok1 : WOk B1 width addrW := fun i hi => by dsimp only [addrW, n]; omega
  have hrest_ok1 : WOk B1 lowLen restW := fun i hi => haddr_ok1 i (by omega)
  -- Stage 0: inRangeW = decide (addr < slots)
  let addrPadW : Nat → Nat := fun i => if i < width then addrW i else wF
  let slotsW : Nat → Nat := fun i => if slots.testBit i then wT else wF
  let rLeSlots := mkLeWord hn B1 (width + 1) slotsW addrPadW
  let rInRange := mkNot hn rLeSlots.1 rLeSlots.2
  have hLeS := mkLeWord_spec hn B1 (width + 1) slotsW addrPadW
    (fun i _ => by dsimp only [slotsW]; split_ifs <;> assumption)
    (fun i _ => by dsimp only [addrPadW]; split_ifs with h1; exact haddr_ok1 i h1; exact hwF1)
  have hInR := mkNot_spec hn rLeSlots.1 rLeSlots.2 hLeS.2.1
  have hext1S0 := CB.ext_trans hLeS.2.2.1 hInR.2.2.1
  -- Stage 1: mkUnrank
  let idxPadW : Nat → Nat := fun i => if i < highLen then addrW (lowLen + i) else wF
  have hidx_okS0 : WOk rInRange.1 hw idxPadW := fun i _ => by
    dsimp only [idxPadW]; split_ifs with h1
    · exact wOk_ext hext1S0 haddr_ok1 (lowLen + i) (by dsimp only [highLen] at h1; omega)
    · exact lt_of_lt_of_le hwF1 (Nat.add_le_add_left hext1S0.1 n)
  let uOut := mkUnrank hn q tries hw wF wT rInRange.1 idxPadW
  have hU := mkUnrank_spec hn q tries hw wF wT rInRange.1 idxPadW hdp_lt_hw
    (lt_of_lt_of_le hwF1 (Nat.add_le_add_left hext1S0.1 n))
    (lt_of_lt_of_le hwT1 (Nat.add_le_add_left hext1S0.1 n))
    hidx_okS0
    (fun xs hxs => by rw [hext1S0.2 xs hxs wF hwF1, hevF1 xs hxs])
    (fun xs hxs => by rw [hext1S0.2 xs hxs wT hwT1, hevT1 xs hxs])
  let rHitsLtQ := mkAnyBit hn uOut.B (min q (tries + 1)) uOut.isOnesW
  have hHits := mkAnyBit_spec hn uOut.B (min q (tries + 1)) uOut.isOnesW
    (fun c hc => hU.2.2.1 c (by omega))
  have hext1S1 := CB.ext_trans hext1S0 (CB.ext_trans hU.2.2.2.2.2.1 hHits.2.2.1)
  -- Stage 2: mkInvertHistory
  let rInv := mkInvertHistory hn k r q ell wF rHitsLtQ.1 schedW leftW restW uOut.codeW uOut.isOnesHist
  have hInv := mkInvertHistory_spec hn hq hqr h7r hell5 hellr h5ell rHitsLtQ.1 schedW leftW restW
    uOut.codeW uOut.isOnesHist
    (lt_of_lt_of_le hwF1 (Nat.add_le_add_left hext1S1.1 n))
    (fun j h1 h2 => wOk_ext hext1S1 (hsch_ok1 j h1 h2))
    (wOk_ext hext1S1 hleft_ok1)
    (wOk_ext hext1S1 hrest_ok1)
    (wOk_ext hHits.2.2.1 hU.2.2.2.1)
    (fun s hs => wOk_ext hHits.2.2.1 (hU.2.2.2.2.1 s hs))
    (fun xs hxs => by rw [hext1S1.2 xs hxs wF hwF1, hevF1 xs hxs])
  have hext1S2 := CB.ext_trans hext1S1 hInv.2.2.1
  -- Stage 3: mkRecoverKey
  let extraW : Nat → Nat := fun i => if i < hw then uOut.remIdxW i else wF
  have hextra_okS2 : WOk rInv.1 q extraW := fun i _ => by
    dsimp only [extraW]; split_ifs with h1
    · exact wOk_ext (CB.ext_trans hHits.2.2.1 hInv.2.2.1) hU.2.1 i h1
    · exact lt_of_lt_of_le hwF1 (Nat.add_le_add_left hext1S2.1 n)
  let rRec := mkRecoverKey hn k r q wF rInv.1 schedW leftW rightW taW tbW rInv.2 extraW rHitsLtQ.2
  have hRec := mkRecoverKey_spec hn hq hqr h7r h6r hr5 rInv.1 schedW leftW rightW taW tbW
    rInv.2 extraW rHitsLtQ.2
    (lt_of_lt_of_le hwF1 (Nat.add_le_add_left hext1S2.1 n))
    (fun j h1 h2 => wOk_ext hext1S2 (hsch_ok1 j h1 h2))
    (wOk_ext hext1S2 hleft_ok1) (wOk_ext hext1S2 hright_ok1)
    (wOk_ext hext1S2 hta_ok1) (wOk_ext hext1S2 htb_ok1)
    hInv.2.1 hextra_okS2
    (lt_of_lt_of_le hHits.2.1 (Nat.add_le_add_left hInv.2.2.1.1 n))
    (fun xs hxs => by rw [hext1S2.2 xs hxs wF hwF1, hevF1 xs hxs])
  have hext1S3 := CB.ext_trans hext1S2 hRec.2.2.1
  -- Stage 4: verify passes and mask outputs
  let rStL := mkStateAtWord hn rRec.1 k r schedW false rRec.2 leftW r
  have hStL := mkStateAtWord_spec hn hk_pos rRec.1 schedW false rRec.2 leftW r le_rfl
    hRec.2.1 (wOk_ext hext1S3 hleft_ok1) (fun j h1 h2 => wOk_ext hext1S3 (hsch_ok1 j h1 h2))
  let rOkL := mkEqWord hn rStL.1 h (fun i => rStL.2 (z + i)) taW
  have hOkL := mkEqWord_spec hn rStL.1 h (fun i => rStL.2 (z + i)) taW
    (fun i hi => hStL.2.1 (z + i) (by dsimp only [z, h]; omega))
    (wOk_ext (CB.ext_trans hext1S3 hStL.2.2.1) hta_ok1)
  have hext3L := CB.ext_trans hStL.2.2.1 hOkL.2.2.1
  let rStR := mkStateAtWord hn rOkL.1 k r schedW true rRec.2 rightW r
  have hStR := mkStateAtWord_spec hn hk_pos rOkL.1 schedW true rRec.2 rightW r le_rfl
    (wOk_ext hext3L hRec.2.1) (wOk_ext (CB.ext_trans hext1S3 hext3L) hright_ok1)
    (fun j h1 h2 => wOk_ext (CB.ext_trans hext1S3 hext3L) (hsch_ok1 j h1 h2))
  let rOkR := mkEqWord hn rStR.1 h (fun i => rStR.2 (z + i)) tbW
  have hOkR := mkEqWord_spec hn rStR.1 h (fun i => rStR.2 (z + i)) tbW
    (fun i hi => hStR.2.1 (z + i) (by dsimp only [z, h]; omega))
    (wOk_ext (CB.ext_trans hext1S3 (CB.ext_trans hext3L hStR.2.2.1)) htb_ok1)
  have hext3R := CB.ext_trans hext3L (CB.ext_trans hStR.2.2.1 hOkR.2.2.1)
  have hextS0R := CB.ext_trans (CB.ext_trans hU.2.2.2.2.2.1 (CB.ext_trans hHits.2.2.1 (CB.ext_trans hInv.2.2.1 hRec.2.2.1))) hext3R
  let rAnd1 := mkAnd hn rOkR.1 rInRange.2 rOkL.2
  have hAnd1 := mkAnd_spec hn rOkR.1 rInRange.2 rOkL.2
    (lt_of_lt_of_le hInR.2.1 (Nat.add_le_add_left hextS0R.1 n))
    (lt_of_lt_of_le hOkL.2.1 (Nat.add_le_add_left (CB.ext_trans hStR.2.2.1 hOkR.2.2.1).1 n))
  let rLive := mkAnd hn rAnd1.1 rAnd1.2 rOkR.2
  have hLive := mkAnd_spec hn rAnd1.1 rAnd1.2 rOkR.2 hAnd1.2.1
    (lt_of_lt_of_le hOkR.2.1 (Nat.add_le_add_left hAnd1.2.2.1.1 n))
  have hextRLive := CB.ext_trans hext3R (CB.ext_trans hAnd1.2.2.1 hLive.2.2.1)
  let rOut := mkMapWord rLive.1 k (fun B' i => mkAnd hn B' rLive.2 (rRec.2 i))
  have hOut := mkMapWord_spec rLive.1 k 1 (fun B' i => mkAnd hn B' rLive.2 (rRec.2 i))
    (fun xs i => rLive.1.eval xs rLive.2 && rRec.1.eval xs (rRec.2 i))
    (fun B' hext' i hi => by
      have ha := mkAnd_spec hn B' rLive.2 (rRec.2 i)
        (lt_of_lt_of_le hLive.2.1 (Nat.add_le_add_left hext'.1 n))
        (wOk_ext (CB.ext_trans hextRLive hext') hRec.2.1 i hi)
      refine ⟨by omega, ha.2.1, ha.2.2.1, fun xs hxs => ?_⟩
      rw [ha.2.2.2 xs hxs, hext'.2 xs hxs _ hLive.2.1, (CB.ext_trans hextRLive hext').2 xs hxs _ (hRec.2.1 i hi)])
  -- Final circuit!
  let C : Circuit := ⟨rOut.1.gates, rLive.2⟩
  have hout_lt : C.output < n + C.size := by
    change rLive.2 < n + rOut.1.gates.length
    exact lt_of_lt_of_le hLive.2.1 (Nat.add_le_add_left hOut.2.2.1.1 n)
  let wires : Fin k → Fin (n + C.size) := fun i => ⟨rOut.2 i.val, hOut.2.1 i.val i.isLt⟩
  -- Size bound!
  have hsize : C.size ≤ 1048576 * (k + 1) ^ 6 * (r + 1) := by
    change rOut.1.gates.length ≤ 1048576 * (k + 1) ^ 6 * (r + 1)
    have h0 : B1.gates.length = 2 := by
      have h0a : rF.1.gates.length = 1 := hF.1
      have h0b : B1.gates.length = rF.1.gates.length + 1 := hT.1
      omega
    have hw_le_k : width ≤ k := by dsimp only [u] at hwidth_le_u; omega
    have hhw_le : hw ≤ k + 1 := by dsimp only [hw, highLen]; omega
    have htr_le : tries ≤ r := by dsimp only [tries]; omega
    have hm_le : 5 * r - 3 - q ≤ k := by omega
    have hle_s0a : rLeSlots.1.gates.length = B1.gates.length + 10 * (width + 1) + 1 := hLeS.1
    have hle_s0b : rInRange.1.gates.length = rLeSlots.1.gates.length + 1 := hInR.1
    have h_s0 : rInRange.1.gates.length ≤ 10 * (k + 1) + 5 := by omega
    have h_s1 : rHitsLtQ.1.gates.length ≤ rInRange.1.gates.length + 50 * (k + 1) ^ 2 * (r + 1) + (r + 2) := by
      have h1 : uOut.B.gates.length ≤ rInRange.1.gates.length + tries * ((tries + 2) * hw + 29 * hw + 4 * (tries + 1) + 2) := hU.1
      have h2 : rHitsLtQ.1.gates.length = uOut.B.gates.length + min q (tries + 1) + 1 := hHits.1
      have hmin : min q (tries + 1) ≤ r + 1 := by omega
      have hstep : (tries + 2) * hw + 29 * hw + 4 * (tries + 1) + 2 ≤ 50 * (k + 1) ^ 2 := by
        have h1' : (tries + 2) * hw ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) hhw_le
        have h2' : 29 * hw ≤ 29 * (k + 1) := Nat.mul_le_mul_left 29 hhw_le
        have h3' : (k + 1) ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
        have h4' : 1 ≤ (k + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hsq : (k + 1) ^ 2 = (k + 1) * (k + 1) := sq (k + 1)
        omega
      have hmul := Nat.mul_le_mul (by omega : tries ≤ r + 1) hstep
      rw [Nat.mul_comm (r + 1)] at hmul
      omega
    have hk1_sq : (k + 1) * (k + 1) = (k + 1) ^ 2 := (sq (k + 1)).symm
    have hk1_cu : (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 := (Nat.pow_succ (k + 1) 2).symm
    have hk1_le_sq : k + 1 ≤ (k + 1) ^ 2 := by rw [← hk1_sq]; exact Nat.le_mul_self (k + 1)
    have hk1_le_cu : k + 1 ≤ (k + 1) ^ 3 := le_trans hk1_le_sq (by rw [← hk1_cu]; exact Nat.le_mul_of_pos_right _ (by omega))
    have hk1_sq_le_cu : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by rw [← hk1_cu]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h_s2 : rInv.1.gates.length ≤ rHitsLtQ.1.gates.length + 100 * (k + 1) ^ 3 * (r + 1) := by
      have h1 : rInv.1.gates.length ≤ rHitsLtQ.1.gates.length +
          tries * (5 * r - 3 - q) * (tries + 2) + (5 * r - 3 - q) * (tries + 1) +
          (5 * r - 3 - q) * (4 * (5 * r - 3 - q - tries) + 2) +
          tries * (5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * (5 * r - 3 - q)) := hInv.1
      have hkr1 : tries * (5 * r - 3 - q) * (tries + 2) ≤ (k + 1) ^ 3 * (r + 1) := by
        have ha1 : tries * (5 * r - 3 - q) ≤ (k + 1) ^ 2 := by rw [← hk1_sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have ha2 : tries + 2 ≤ (k + 1) * (r + 1) := le_trans (by omega : tries + 2 ≤ k + 1) (Nat.le_mul_of_pos_right _ (by omega))
        calc tries * (5 * r - 3 - q) * (tries + 2)
            ≤ (k + 1) ^ 2 * ((k + 1) * (r + 1)) := Nat.mul_le_mul ha1 ha2
          _ = (k + 1) ^ 3 * (r + 1) := by rw [← Nat.mul_assoc, hk1_cu]
      have hkr2 : (5 * r - 3 - q) * (tries + 1) ≤ (k + 1) ^ 3 * (r + 1) := by
        have ha1 : (5 * r - 3 - q) * (tries + 1) ≤ (k + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
        exact le_trans ha1 (Nat.mul_le_mul_right _ hk1_le_cu)
      have hkr3 : (5 * r - 3 - q) * (4 * (5 * r - 3 - q - tries) + 2) ≤ 6 * (k + 1) ^ 3 * (r + 1) := by
        have ha1 : (5 * r - 3 - q) * (4 * (5 * r - 3 - q - tries) + 2) ≤ (k + 1) * (6 * (k + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have ha2 : (k + 1) * (6 * (k + 1)) = 6 * (k + 1) ^ 2 := by rw [← hk1_sq]; ring
        have ha3 : 6 * (k + 1) ^ 2 ≤ 6 * (k + 1) ^ 3 := Nat.mul_le_mul_left 6 hk1_sq_le_cu
        exact le_trans (le_trans ha1 (le_of_eq ha2)) (le_trans ha3 (Nat.le_mul_of_pos_right _ (by omega)))
      have hkr4 : tries * (5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * (5 * r - 3 - q)) ≤
          60 * (k + 1) ^ 3 * (r + 1) := by
        have hkr_le : k * r ≤ (k + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h27 : 27 * k * r = 27 * (k * r) := Nat.mul_assoc 27 k r
        have hk_le_kr : k + 1 ≤ (k + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have ha1 : 5 * k + 27 * k * r + 10 * k + 2 * (tries + 1) + 6 + 6 * (5 * r - 3 - q) ≤ 60 * ((k + 1) * (r + 1)) := by
          omega
        have ha2 : tries ≤ (k + 1) ^ 2 := le_trans (by omega : tries ≤ k + 1) hk1_le_sq
        calc tries * _ ≤ (k + 1) ^ 2 * (60 * ((k + 1) * (r + 1))) := Nat.mul_le_mul ha2 ha1
          _ = 60 * (k + 1) ^ 3 * (r + 1) := by ring
      simp only [Nat.mul_assoc] at h1 hkr1 hkr2 hkr3 hkr4 ⊢
      omega
    have h_s3 : rRec.1.gates.length ≤ rInv.1.gates.length + 60 * (k + 1) ^ 3 * (r + 1) := by
      have h1 : rRec.1.gates.length ≤ rInv.1.gates.length + k + k * (27 * k * r + 22 * k + 14) := hRec.1
      have hkr_le : k * r ≤ (k + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h27 : 27 * k * r = 27 * (k * r) := Nat.mul_assoc 27 k r
      have hk_le_kr : k + 1 ≤ (k + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have ha1 : 27 * k * r + 22 * k + 14 ≤ 55 * ((k + 1) * (r + 1)) := by omega
      have ha2 : k * (27 * k * r + 22 * k + 14) ≤ (k + 1) ^ 2 * (55 * ((k + 1) * (r + 1))) :=
        Nat.mul_le_mul (le_trans (by omega : k ≤ k + 1) hk1_le_sq) ha1
      have ha3 : (k + 1) ^ 2 * (55 * ((k + 1) * (r + 1))) = 55 * ((k + 1) ^ 3 * (r + 1)) := by ring
      have ha4 : k ≤ (k + 1) ^ 3 * (r + 1) :=
        le_trans (le_trans (by omega : k ≤ k + 1) hk1_le_cu) (Nat.le_mul_of_pos_right _ (by omega))
      rw [Nat.mul_assoc]
      omega
    have h_s4 : rOut.1.gates.length ≤ rRec.1.gates.length + 100 * (k + 1) ^ 2 * (r + 1) := by
      have hs1 : rStL.1.gates.length ≤ rRec.1.gates.length + 5 * k + 27 * k * r := hStL.1
      have hs2 : rOkL.1.gates.length ≤ rStL.1.gates.length + 7 * h + 1 := hOkL.1
      have hs3 : rStR.1.gates.length ≤ rOkL.1.gates.length + 5 * k + 27 * k * r := hStR.1
      have hs4 : rOkR.1.gates.length ≤ rStR.1.gates.length + 7 * h + 1 := hOkR.1
      have hs5 : rAnd1.1.gates.length = rOkR.1.gates.length + 1 := hAnd1.1
      have hs6 : rLive.1.gates.length = rAnd1.1.gates.length + 1 := hLive.1
      have hs7 : rOut.1.gates.length ≤ rLive.1.gates.length + k * 1 := hOut.1
      have hkr_le : k * r ≤ (k + 1) ^ 2 * (r + 1) :=
        Nat.mul_le_mul (le_trans (by omega : k ≤ k + 1) hk1_le_sq) (by omega)
      have h27 : 27 * k * r = 27 * (k * r) := Nat.mul_assoc 27 k r
      have hk_le : k + 1 ≤ (k + 1) ^ 2 * (r + 1) :=
        le_trans hk1_le_sq (Nat.le_mul_of_pos_right _ (by omega))
      have hh_le : h ≤ k + 1 := by dsimp only [h]; omega
      rw [Nat.mul_assoc]
      omega
    have hpow : (k + 1) ^ 3 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : (k + 1) ^ 2 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow1 : (k + 1) ≤ (k + 1) ^ 6 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ k + 1) (by omega : 1 ≤ 6); simpa using this
    have hb0 : 10 * (k + 1) + 5 ≤ 15 * ((k + 1) ^ 6 * (r + 1)) := by
      have : k + 1 ≤ (k + 1) ^ 6 * (r + 1) := le_trans hpow1 (Nat.le_mul_of_pos_right _ (by omega))
      have : 1 ≤ (k + 1) ^ 6 * (r + 1) := le_trans (by omega) this
      omega
    have hb1 : 50 * (k + 1) ^ 2 * (r + 1) + (r + 2) ≤ 53 * ((k + 1) ^ 6 * (r + 1)) := by
      have h1' : (k + 1) ^ 2 * (r + 1) ≤ (k + 1) ^ 6 * (r + 1) := Nat.mul_le_mul_right _ hpow2
      have h2' : r + 1 ≤ (k + 1) ^ 6 * (r + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      have h3' : 1 ≤ (k + 1) ^ 6 * (r + 1) := le_trans (by omega) h2'
      rw [Nat.mul_assoc]
      omega
    have hb2 : 100 * (k + 1) ^ 3 * (r + 1) ≤ 100 * ((k + 1) ^ 6 * (r + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right _ hpow)
    have hb3 : 60 * (k + 1) ^ 3 * (r + 1) ≤ 60 * ((k + 1) ^ 6 * (r + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 (Nat.mul_le_mul_right _ hpow)
    have hb4 : 100 * (k + 1) ^ 2 * (r + 1) ≤ 100 * ((k + 1) ^ 6 * (r + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right _ hpow2)
    rw [Nat.mul_assoc]
    omega
  refine ⟨C, wires, rOut.1.hfan, rOut.1.hreads, hout_lt, hsize, ?_⟩
  -- Correctness on every input!
  intro sched leftName rightName ta tb addr xs dec
  have hxs_len : xs.length = n := by
    dsimp only [xs, n]
    simp only [List.length_append, flatMap_bits_length, bitsList_length]
    omega
  -- Verify B0 (hence B1) input wire values!
  have hB0_get : ∀ i < n, B0.eval xs i = xs.getD i false := fun i _ => by
    simp [CB.eval, B0, CB.empty, Circuit.wires]
  have hB1_get : ∀ i < n, B1.eval xs i = xs.getD i false := fun i hi => by
    rw [hext01.2 xs hxs_len i (by dsimp only [B0, CB.empty]; omega), hB0_get i hi]
  have hsch_val1 : ∀ j, 1 ≤ j → j ≤ 2 * r → wordVal B1 xs k (schedW j) = (sched j).val := by
    intro j h1 h2
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_wordVal]
    by_cases hb : b < k
    · simp only [hb, ↓reduceIte]
      rw [hB1_get _ (by dsimp only [schedW, n]; have hm := Nat.mul_le_mul_right k (by omega : j - 1 + 1 ≤ 2 * r); rw [Nat.succ_mul] at hm; omega)]
      dsimp only [xs, schedW]
      have hidx_lt : (j - 1) * k + b < ((List.range (2 * r)).flatMap (fun j => bitsList k (sched (j + 1)).val)).length := by
        rw [flatMap_bits_length]
        have hm := Nat.mul_le_mul_right k (by omega : j - 1 + 1 ≤ 2 * r)
        rw [Nat.succ_mul] at hm; omega
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hidx_lt, ← List.getD_eq_getElem?_getD,
        flatMap_bits_getD (2 * r) k (fun i => (sched (i + 1)).val) (j - 1) b (by omega) hb,
        show j - 1 + 1 = j by omega]
    · simp only [hb, ↓reduceIte]
      symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (sched j).isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hleft_val1 : wordVal B1 xs k leftW = leftName.val := by
    apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
    by_cases hb : b < k
    · simp only [hb, ↓reduceIte]
      rw [hB1_get _ (by dsimp only [leftW, n]; omega)]
      dsimp only [xs, leftW]
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [flatMap_bits_length]; omega), flatMap_bits_length,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [bitsList_length]; exact hb),
        ← List.getD_eq_getElem?_getD, bitsList_getD]; simp [hb]
    · simp only [hb, ↓reduceIte]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le leftName.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hright_val1 : wordVal B1 xs k rightW = rightName.val := by
    apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
    by_cases hb : b < k
    · simp only [hb, ↓reduceIte]
      rw [hB1_get _ (by dsimp only [rightW, n]; omega)]
      dsimp only [xs, rightW]
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [flatMap_bits_length]; omega), flatMap_bits_length,
        show 2 * r * k + k + b - 2 * r * k = k + b by omega,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length,
        Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [bitsList_length]; exact hb),
        ← List.getD_eq_getElem?_getD, bitsList_getD]; simp [hb]
    · simp only [hb, ↓reduceIte]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le rightName.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hta_val1 : wordVal B1 xs h taW = ta.val := by
    apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
    by_cases hb : b < h
    · simp only [hb, ↓reduceIte]
      rw [hB1_get _ (by dsimp only [taW, n]; omega)]
      dsimp only [xs, taW]
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [flatMap_bits_length]; omega), flatMap_bits_length,
        show 2 * r * k + 2 * k + b - 2 * r * k = k + (k + b) by omega,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [bitsList_length]; exact hb),
        ← List.getD_eq_getElem?_getD, bitsList_getD]; simp [hb]
    · simp only [hb, ↓reduceIte]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ta.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have htb_val1 : wordVal B1 xs h tbW = tb.val := by
    apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
    by_cases hb : b < h
    · simp only [hb, ↓reduceIte]
      rw [hB1_get _ (by dsimp only [tbW, n]; omega)]
      dsimp only [xs, tbW]
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [flatMap_bits_length]; omega), flatMap_bits_length,
        show 2 * r * k + 2 * k + h + b - 2 * r * k = k + (k + (h + b)) by omega,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
        List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [bitsList_length]; exact hb),
        ← List.getD_eq_getElem?_getD, bitsList_getD]; simp [hb]
    · simp only [hb, ↓reduceIte]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le tb.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have haddr_bit : ∀ b < width, B1.eval xs (addrW b) = addr.val.testBit b := by
    intro b hb
    rw [hB1_get _ (by dsimp only [addrW, n]; omega)]
    dsimp only [xs, addrW]
    simp only [List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [flatMap_bits_length]; omega), flatMap_bits_length,
      show 2 * r * k + 2 * k + 2 * h + b - 2 * r * k = k + (k + (h + (h + b))) by omega,
      List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [bitsList_length]; omega), bitsList_length, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD, bitsList_getD]; simp [hb]
  -- Stage 0 value: inRangeW
  have hinRange_val : rInRange.1.eval xs rInRange.2 = decide (addr.val < slots) := by
    rw [hInR.2.2.2 xs hxs_len, hLeS.2.2.2 xs hxs_len]
    have hsl_v : wordVal B1 xs (width + 1) slotsW = slots := by
      apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
      by_cases hb : b < width + 1
      · simp only [hb, ↓reduceIte, slotsW]
        cases htb : slots.testBit b <;> simp [htb, hevF1 xs hxs_len, hevT1 xs hxs_len]
      · simp only [hb, ↓reduceIte]; symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt hslots_le_pow (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self width)))
          (Nat.pow_le_pow_right (by omega) (by omega)))
    have had_v : wordVal B1 xs (width + 1) addrPadW = addr.val := by
      apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal]
      by_cases hb : b < width
      · simp only [hb, show b < width + 1 by omega, ↓reduceIte, addrPadW, haddr_bit b hb]
      · by_cases hb1 : b < width + 1
        · simp only [hb, hb1, ↓reduceIte, addrPadW, hevF1 xs hxs_len]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le addr.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
        · simp only [hb1, ↓reduceIte]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le addr.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hsl_v, had_v]
    by_cases hlt : addr.val < slots
    · simp [hlt, show ¬ (slots ≤ addr.val) by omega]
    · simp [hlt, show slots ≤ addr.val by omega]
  -- Evaluate C.eval xs and keyAt!
  have hlive_eval : C.eval xs = (rInRange.1.eval xs rInRange.2 && rOkL.1.eval xs rOkL.2 && rOkR.1.eval xs rOkR.2) := by
    change rOut.1.eval xs rLive.2 = _
    rw [hOut.2.2.1.2 xs hxs_len rLive.2 hLive.2.1, hLive.2.2.2 xs hxs_len,
      hAnd1.2.2.2 xs hxs_len, hAnd1.2.2.1.2 xs hxs_len rOkR.2 hOkR.2.1,
      hextS0R.2 xs hxs_len rInRange.2 hInR.2.1,
      (CB.ext_trans hStR.2.2.1 hOkR.2.2.1).2 xs hxs_len rOkL.2 hOkL.2.1]
  have hkey_eval : (∑ i : Fin k, ((C.wires xs).getD (wires i).val false).toNat * 2 ^ i.val) =
      if C.eval xs then wordVal rRec.1 xs k rRec.2 else 0 := by
    have hsum_w : (∑ i : Fin k, ((C.wires xs).getD (wires i).val false).toNat * 2 ^ i.val) =
        wordVal rOut.1 xs k rOut.2 := by
      rw [← sum_testBit_two_pow k _ (wordVal_lt rOut.1 xs k rOut.2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [testBit_wordVal]
      simp only [i.isLt, ↓reduceIte]
      rfl
    rw [hsum_w]
    have hl_eq : rLive.1.eval xs rLive.2 = C.eval xs := by
      change rLive.1.eval xs rLive.2 = rOut.1.eval xs rLive.2
      exact (hOut.2.2.1.2 xs hxs_len rLive.2 hLive.2.1).symm
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_wordVal]
    by_cases hb : b < k
    · simp only [hb, ↓reduceIte]
      rw [hOut.2.2.2 xs hxs_len b hb, hl_eq]
      cases hce : C.eval xs
      · simp
      · simp [testBit_wordVal, hb]
    · simp only [hb, ↓reduceIte]
      symm
      cases hce : C.eval xs
      · simp
      · simp only [↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (wordVal_lt rRec.1 xs k rRec.2) (Nat.pow_le_pow_right (by omega) (by omega)))
  -- Case split on addr.val < slots!
  by_cases hin : addr.val < slots
  · -- In range: Stages 1–3 compute exact pureDecode values!
    have hrest_v : wordVal B1 xs lowLen restW = addr.val % 2 ^ lowLen := by
      apply Nat.eq_of_testBit_eq; intro b; rw [testBit_wordVal, Nat.testBit_mod_two_pow]
      by_cases hb : b < lowLen
      · simp [hb, restW, haddr_bit b (by omega)]
      · simp [hb]
    have hidx_v : wordVal rInRange.1 xs hw idxPadW = addr.val / 2 ^ lowLen := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [testBit_wordVal, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      by_cases hb : b < highLen
      · simp only [hb, show b < hw by dsimp only [hw]; omega, ↓reduceIte, idxPadW]
        rw [hext1S0.2 xs hxs_len _ (haddr_ok1 (lowLen + b) (by dsimp only [highLen] at hb; omega)),
          haddr_bit (lowLen + b) (by dsimp only [highLen] at hb; omega)]
      · by_cases hb1 : b < hw
        · simp only [hb, hb1, ↓reduceIte, idxPadW]
          rw [hext1S0.2 xs hxs_len wF hwF1, hevF1 xs hxs_len]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le addr.isLt
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by dsimp only [highLen] at hb; omega : width ≤ lowLen + b)))
        · simp only [hb1, ↓reduceIte]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le addr.isLt
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by dsimp only [hw, highLen] at hb1; omega : width ≤ lowLen + b)))
    have hidx_lt : addr.val / 2 ^ lowLen < dpVal q tries 0 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lowLen), Nat.mul_comm]; exact hin
    obtain ⟨hv_rem, hv_ones, hv_code, hv_hist⟩ := hU.2.2.2.2.2.2 xs hxs_len (by rw [hidx_v]; exact hidx_lt)
    rw [hidx_v] at hv_rem hv_ones hv_code hv_hist
    have hhits_v : rHitsLtQ.1.eval xs rHitsLtQ.2 = decide ((unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1 < q) := by
      rw [hHits.2.2.2 xs hxs_len]
      have hones_le : (unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1 ≤ tries := by
        have h1 := (unrank_spec q tries (addr.val / 2 ^ lowLen) hidx_lt).2.1
        rw [h1]; unfold weightOf
        exact le_trans (List.length_filter_le _ _) (by simp)
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨c, hc, hce⟩
        rw [hv_ones c (by omega)] at hce
        have : c = (unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1 := decide_eq_true_eq.mp hce
        omega
      · intro hlt
        refine ⟨(unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1, by omega, ?_⟩
        rw [hv_ones _ (by omega)]; simp
    have hinv_v : wordVal rInv.1 xs (5 * r - 3 - q) rInv.2 =
        invertHistory k r q ell sched leftName.val (addr.val % 2 ^ lowLen)
          (unrankHigh q tries (addr.val / 2 ^ lowLen)).2.2 := by
      rw [hInv.2.2.2 sched xs hxs_len
        (fun j h1 h2 => by rw [wordVal_ext hext1S1 hxs_len (hsch_ok1 j h1 h2)]; exact hsch_val1 j h1 h2)
        (fun s hs c hc => by
          rw [hHits.2.2.1.2 xs hxs_len _ (hU.2.2.2.2.1 s hs c hc), hv_hist s hs c hc,
            wordVal_ext hHits.2.2.1 hxs_len hU.2.2.2.1, hv_code]),
        wordVal_ext hext1S1 hxs_len hleft_ok1, hleft_val1,
        wordVal_ext hext1S1 hxs_len hrest_ok1, hrest_v,
        wordVal_ext hHits.2.2.1 hxs_len hU.2.2.2.1, hv_code]
    have hextra_v : wordVal rInv.1 xs q extraW = (unrankHigh q tries (addr.val / 2 ^ lowLen)).1 := by
      have hex_lt : (unrankHigh q tries (addr.val / 2 ^ lowLen)).1 < 2 ^ q := by
        have h1 := (unrank_spec q tries (addr.val / 2 ^ lowLen) hidx_lt).2.2.1
        have h2 : leafW q (unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1 ≤ 2 ^ q := by
          unfold leafW; split_ifs <;> simp [Nat.one_le_two_pow]
        exact lt_of_lt_of_le h1 h2
      have hex_lt_hw : (unrankHigh q tries (addr.val / 2 ^ lowLen)).1 < 2 ^ hw := by
        rw [← hv_rem]; exact wordVal_lt _ xs hw _
      apply Nat.eq_of_testBit_eq
      intro b
      rw [testBit_wordVal]
      by_cases hb : b < q
      · simp only [hb, ↓reduceIte, extraW]
        by_cases hbh : b < hw
        · simp only [hbh, ↓reduceIte]
          rw [(CB.ext_trans hHits.2.2.1 hInv.2.2.1).2 xs hxs_len _ (hU.2.1 b hbh), ← hv_rem, testBit_wordVal]
          simp only [hbh, ↓reduceIte]; rfl
        · simp only [hbh, ↓reduceIte, extraW]
          rw [hext1S2.2 xs hxs_len wF hwF1, hevF1 xs hxs_len]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hex_lt_hw
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : hw ≤ b)))
      · simp only [hb, ↓reduceIte]
        symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hex_lt
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : q ≤ b)))
    have hrec_v : wordVal rRec.1 xs k rRec.2 =
        recoverKey k r q sched leftName.val rightName.val ta.val tb.val
          (invertHistory k r q ell sched leftName.val (addr.val % 2 ^ lowLen)
            (unrankHigh q tries (addr.val / 2 ^ lowLen)).2.2)
          (unrankHigh q tries (addr.val / 2 ^ lowLen)).1
          (decide ((unrankHigh q tries (addr.val / 2 ^ lowLen)).2.1 < q)) := by
      rw [hRec.2.2.2 sched xs hxs_len
        (fun j h1 h2 => by rw [wordVal_ext hext1S2 hxs_len (hsch_ok1 j h1 h2)]; exact hsch_val1 j h1 h2),
        wordVal_ext hext1S2 hxs_len hleft_ok1, hleft_val1,
        wordVal_ext hext1S2 hxs_len hright_ok1, hright_val1,
        wordVal_ext hext1S2 hxs_len hta_ok1, hta_val1,
        wordVal_ext hext1S2 hxs_len htb_ok1, htb_val1,
        hinv_v, hextra_v, hInv.2.2.1.2 xs hxs_len _ hHits.2.1, hhits_v]
    have hokL_v : rOkL.1.eval xs rOkL.2 =
        decide (stateAt k r sched false (wordVal rRec.1 xs k rRec.2) leftName.val r >>> z = ta.val) := by
      rw [hOkL.2.2.2 xs hxs_len, wordVal_ext (CB.ext_trans hext1S3 hStL.2.2.1) hxs_len hta_ok1, hta_val1]
      have hstL_eq := hStL.2.2.2 sched xs hxs_len
        (fun j h1 h2 => by rw [wordVal_ext hext1S3 hxs_len (hsch_ok1 j h1 h2)]; exact hsch_val1 j h1 h2)
      rw [wordVal_ext hext1S3 hxs_len hleft_ok1, hleft_val1] at hstL_eq
      have hvalL : wordVal rStL.1 xs h (fun i => rStL.2 (z + i)) =
          stateAt k r sched false (wordVal rRec.1 xs k rRec.2) leftName.val r >>> z := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [testBit_wordVal, Nat.testBit_shiftRight, ← hstL_eq, testBit_wordVal]
        by_cases hb : b < h
        · simp only [hb, show z + b < k by dsimp only [z, h]; omega, ↓reduceIte]; rfl
        · simp [hb, show ¬ (z + b < k) by dsimp only [z, h]; omega]
      rw [hvalL]
    have hokR_v : rOkR.1.eval xs rOkR.2 =
        decide (stateAt k r sched true (wordVal rRec.1 xs k rRec.2) rightName.val r >>> z = tb.val) := by
      rw [hOkR.2.2.2 xs hxs_len,
        wordVal_ext (CB.ext_trans hext1S3 (CB.ext_trans hext3L hStR.2.2.1)) hxs_len htb_ok1, htb_val1]
      have hstR_eq := hStR.2.2.2 sched xs hxs_len
        (fun j h1 h2 => by rw [wordVal_ext (CB.ext_trans hext1S3 hext3L) hxs_len (hsch_ok1 j h1 h2)]; exact hsch_val1 j h1 h2)
      rw [wordVal_ext hext3L hxs_len hRec.2.1,
        wordVal_ext (CB.ext_trans hext1S3 hext3L) hxs_len hright_ok1, hright_val1] at hstR_eq
      have hvalR : wordVal rStR.1 xs h (fun i => rStR.2 (z + i)) =
          stateAt k r sched true (wordVal rRec.1 xs k rRec.2) rightName.val r >>> z := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [testBit_wordVal, Nat.testBit_shiftRight, ← hstR_eq, testBit_wordVal]
        by_cases hb : b < h
        · simp only [hb, show z + b < k by dsimp only [z, h]; omega, ↓reduceIte]; rfl
        · simp [hb, show ¬ (z + b < k) by dsimp only [z, h]; omega]
      rw [hvalR]
    have hl_match : C.eval xs = dec.1 := by
      rw [hlive_eval, hinRange_val, hokL_v, hokR_v, hrec_v]
      rfl
    refine ⟨hl_match, ?_⟩
    rw [hkey_eval, hl_match, hrec_v]
    rfl
  · -- Out of range (addr.val ≥ slots): BOTH C and pureDecode return (false, 0)!
    have hl_false : C.eval xs = false := by
      rw [hlive_eval, hinRange_val, decide_eq_false hin]; rfl
    have hdec_false : dec.1 = false := by
      dsimp only [dec, pureDecode]
      have h1 : decide (addr.val < 2 ^ (5 * r - 3 - q - (ell - 1)) * dpVal q (ell - 1) 0) = false :=
        decide_eq_false hin
      rw [h1]; rfl
    have hdec_zero : dec.2 = 0 := by
      dsimp only [dec, pureDecode]
      have h1 : decide (addr.val < 2 ^ (5 * r - 3 - q - (ell - 1)) * dpVal q (ell - 1) 0) = false :=
        decide_eq_false hin
      simp [h1]
    rw [hl_false, hdec_false, hkey_eval, hl_false, hdec_zero]
    exact ⟨rfl, rfl⟩

end PEqualNP.Outside.L_meta_25710_aux

open PEqualNP.Outside.L_meta_25710_aux

theorem PEqualNP.Outside.L_meta_25710 :
    ∀ (k r q ell : Nat), 0 < q → q + 2 ≤ r → 7 * r + q ≤ k → k - (k + 1) / 2 + q ≤ 6 * r →
      5 ≤ ell → ell ≤ r → 5 * ell + q ≤ 5 * r + 2 →
      let h := (k + 1) / 2
      let z := k - h
      let u := 5 * r - 3
      let tries := ell - 1
      let rot := fun (offset x : Nat) =>
        ((x <<< (offset % k)) ||| (x >>> (k - offset % k))) % 2 ^ k
      let mix := fun (gap value : Nat) => value ^^^ rot gap value ^^^ rot (k - gap) value
      let chi := fun (word : Nat) => (List.range k).foldl (fun acc site =>
        acc ||| ((xor (word.testBit site)
          (!(word.testBit ((site + 1) % k)) && word.testBit ((site + 2) % k))).toNat <<< site)) 0
      let step := fun (constants : Nat → Fin (2 ^ k)) (col : Bool) (raw prev t : Nat) =>
        chi (mix (if col then 2 else 1) prev) ^^^ rot (if col then 3 * t + 1 else 2 * (t - 1)) raw ^^^
          (constants (if col then r + t else t)).val
      let state := fun (c : Nat → Fin (2 ^ k)) (side : Bool) (key name : Nat) =>
        (List.range r).foldl (fun v tick => step c side key v (tick + 1))
          (rot (if side then 3 else 1) key ^^^ name)
      let slots := 2 ^ (u - q - tries) * (∑ j ∈ Finset.range (tries + 1),
        Nat.choose tries j * (if j < q then 2 ^ q else 1))
      let width := Nat.clog 2 slots
      let n := 2 * r * k + 2 * k + 2 * h + width
      let bits := fun (len v : Nat) => (List.range len).map (fun pos => v.testBit pos)
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (wires : Fin k → Fin (n + C.size)),
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧
          C.output < n + C.size ∧ C.size ≤ 1048576 * (k + 1) ^ 6 * (r + 1) ∧
        ∀ (schedule : Nat → Fin (2 ^ k)) (leftName rightName : Fin (2 ^ k)) (ta tb : Fin (2 ^ h)),
          let passes := fun (raw : Nat) =>
            state schedule false raw leftName.val >>> z = ta.val ∧
            state schedule true raw rightName.val >>> z = tb.val
          let input := fun (addr : Fin (2 ^ width)) =>
            (List.range (2 * r)).flatMap (fun j => bits k (schedule (j + 1)).val) ++
            bits k leftName.val ++ bits k rightName.val ++ bits h ta.val ++ bits h tb.val ++ bits width addr.val
          let live := fun addressArg => C.eval (input addressArg)
          let keyAt := fun loc => ∑ i : Fin k,
            ((C.wires (input loc)).getD (wires i).val false).toNat * 2 ^ i.val
          (∀ address : Fin (2 ^ width), live address = true → address.val < slots ∧ passes (keyAt address)) ∧
          (∀ address : Fin (2 ^ width), live address = false → keyAt address = 0) ∧
          (∀ key : Fin (2 ^ k), passes key.val →
            ∃! ticket : Fin (2 ^ width), live ticket = true ∧ keyAt ticket = key.val) := by
  intro k r q ell hq hqr h7r h6r hell5 hellr h5ell
    h z u tries rot mix chi step state slots width n bits
  have hslots_eq : slots = 2 ^ (u - q - tries) * dpVal q tries 0 := by
    dsimp only [slots, dpVal, leafW]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hwidth_eq : width = Nat.clog 2 (2 ^ (u - q - tries) * dpVal q tries 0) := by
    dsimp only [width]; rw [hslots_eq]
  have hn_eq : n = 2 * r * k + 2 * k + 2 * h + Nat.clog 2 (2 ^ (u - q - tries) * dpVal q tries 0) := by
    dsimp only [n]; rw [hwidth_eq]
  obtain ⟨C, wires, hfan, hreads, hout, hsize, hcorr⟩ :=
    build_full_decoder hq hqr h7r h6r hell5 hellr h5ell
  refine ⟨C, fun i => ⟨(wires i).val, by rw [hn_eq]; exact (wires i).isLt⟩,
    hfan, by rwa [hn_eq], by rw [hn_eq]; exact hout, hsize, ?_⟩
  intro schedule leftName rightName ta tb passes input live keyAt
  obtain ⟨_, hspec_live, hspec_dead, hspec_uniq⟩ :=
    pureDecode_spec hq hqr h7r h6r hell5 hellr h5ell schedule leftName rightName ta tb
  have hmatch : ∀ addr : Fin (2 ^ width),
      live addr = (pureDecode k r q ell schedule leftName.val rightName.val ta.val tb.val addr.val).1 ∧
      keyAt addr = (pureDecode k r q ell schedule leftName.val rightName.val ta.val tb.val addr.val).2 := by
    intro addr
    have hxs_eq : input addr =
        (List.range (2 * r)).flatMap (fun j => bitsList k (schedule (j + 1)).val) ++
        bitsList k leftName.val ++ bitsList k rightName.val ++ bitsList h ta.val ++ bitsList h tb.val ++
        bitsList (Nat.clog 2 (2 ^ (u - q - tries) * dpVal q tries 0)) addr.val := by
      dsimp only [input, bits, bitsList]
      exact congrArg (fun w =>
        (List.range (2 * r)).flatMap (fun j => (List.range k).map (fun pos => (schedule (j + 1)).val.testBit pos)) ++
        (List.range k).map (fun pos => leftName.val.testBit pos) ++
        (List.range k).map (fun pos => rightName.val.testBit pos) ++
        (List.range h).map (fun pos => ta.val.testBit pos) ++
        (List.range h).map (fun pos => tb.val.testBit pos) ++
        (List.range w).map (fun pos => addr.val.testBit pos)) hwidth_eq
    dsimp only [live, keyAt]
    rw [hxs_eq]
    exact hcorr schedule leftName rightName ta tb ⟨addr.val, by rw [← hwidth_eq]; exact addr.isLt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro addr hlive
    obtain ⟨h1, h2⟩ := hmatch addr
    rw [h1] at hlive
    rw [h2, hslots_eq]
    exact hspec_live ⟨addr.val, by rw [← hwidth_eq]; exact addr.isLt⟩ hlive
  · intro addr hlive
    obtain ⟨h1, h2⟩ := hmatch addr
    rw [h1] at hlive
    rw [h2]
    exact hspec_dead ⟨addr.val, by rw [← hwidth_eq]; exact addr.isLt⟩ hlive
  · intro key hpass
    obtain ⟨ticket, ⟨ht1, ht2⟩, huniq⟩ := hspec_uniq key hpass
    let t' : Fin (2 ^ width) := ⟨ticket.val, by rw [hwidth_eq]; exact ticket.isLt⟩
    refine ⟨t', ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hmatch t'
      exact ⟨by rw [h1]; exact ht1, by rw [h2]; exact ht2⟩
    · intro t2 ⟨h21, h22⟩
      obtain ⟨m1, m2⟩ := hmatch t2
      rw [m1] at h21; rw [m2] at h22
      have heq := huniq ⟨t2.val, by rw [← hwidth_eq]; exact t2.isLt⟩ ⟨h21, h22⟩
      exact Fin.ext (by simpa [t'] using congrArg Fin.val heq)

