import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1826_aux

open PEqualNP.CircuitLowerBounds

theorem fold_prefix {α : Type} (F : List α → Gate → α) (gs : List Gate) (acc : List α) :
    ∃ t, gs.foldl (fun w g => w ++ [F w g]) acc = acc ++ t ∧ t.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (acc ++ [F acc g])
    refine ⟨[F acc g] ++ t, ?_, ?_⟩
    · simp [List.foldl_cons, ht]
    · simp [hl]

theorem fold_at {α : Type} (F : List α → Gate → α) (gs : List Gate) (g : Gate) (j : ℕ)
    (hj : gs[j]? = some g) (acc : List α) (d : α) :
    ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).length = acc.length + j ∧
    (gs.foldl (fun w g => w ++ [F w g]) acc).getD (acc.length + j) d =
      F ((gs.take j).foldl (fun w g => w ++ [F w g]) acc) g ∧
    ∀ a < acc.length + j, (gs.foldl (fun w g => w ++ [F w g]) acc).getD a d =
      ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).getD a d := by
  have hjl : j < gs.length := by
    rcases Nat.lt_or_ge j gs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hg : gs[j] = g := by
    rw [List.getElem?_eq_getElem hjl] at hj; exact Option.some.inj hj
  have hsplit : gs = gs.take j ++ g :: gs.drop (j+1) := by
    rw [← hg, ← List.drop_eq_getElem_cons hjl, List.take_append_drop]
  have htl : (gs.take j).length = j := by simp; omega
  obtain ⟨t, ht, hl⟩ := fold_prefix F (gs.take j) acc
  set mid := (gs.take j).foldl (fun w g => w ++ [F w g]) acc with hmid
  have hml : mid.length = acc.length + j := by rw [ht]; simp [hl, htl]
  obtain ⟨u, hu, -⟩ := fold_prefix F (gs.drop (j+1)) (mid ++ [F mid g])
  have hres : gs.foldl (fun w g => w ++ [F w g]) acc = mid ++ [F mid g] ++ u := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, ← hmid, hu]
  refine ⟨hml, ?_, ?_⟩
  · rw [hres, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp [hml]
  · intro a ha
    rw [hres, List.append_assoc, List.getD_append _ _ _ _ (by omega)]

def wv (gs : List Gate) (x : List Bool) (w : ℕ) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ x).getD w false

theorem wv_input (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    wv gs x w = x.getD w false := by
  unfold wv Circuit.wires
  obtain ⟨t, ht, -⟩ := fold_prefix
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs x
  simp only at ht ⊢
  rw [ht, List.getD_append _ _ _ _ hw]

theorem wv_or (gs : List Gate) (x : List Bool) (j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < x.length + j) (hb : b < x.length + j) :
    wv gs x (x.length + j) = (wv gs x a || wv gs x b) := by
  unfold wv Circuit.wires
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs _ j hj x false
  simp only at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp [GateOp.eval]

theorem wv_or2 (gs : List Gate) (x : List Bool) (N j a b : ℕ) (hx : x.length = N)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < N + j) (hb : b < N + j) :
    wv gs x (N + j) = (wv gs x a || wv gs x b) := by
  subst hx; exact wv_or gs x j a b hj ha hb

def dv (gs : List Gate) (N : ℕ) (w : ℕ) : ℕ :=
  ((⟨gs, 0⟩ : Circuit).depths N).getD w 0

theorem dv_input (gs : List Gate) (N w : ℕ) (hw : w < N) : dv gs N w = 0 := by
  unfold dv Circuit.depths
  obtain ⟨t, ht, -⟩ := fold_prefix
    (fun d g => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) gs (List.replicate N 0)
  simp only at ht ⊢
  rw [ht, List.getD_append _ _ _ _ (by simpa using hw)]
  simp [hw]

theorem dv_or (gs : List Gate) (N j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < N + j) (hb : b < N + j) :
    dv gs N (N + j) = max (dv gs N a) (dv gs N b) + 1 := by
  unfold dv Circuit.depths
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun d g => (g.inputs.map fun i => d.getD i 0).foldr max 0 + 1) gs _ j hj
    (List.replicate N 0) 0
  simp only [List.length_replicate] at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp

def lv (n h k : ℕ) : ℕ := (n + 2^h - 2) / 2^k

def st (n h k : ℕ) : ℕ := 2*n + ∑ j ∈ Finset.range (k-1), lv n h (j+1)

def bw (n h k m : ℕ) : ℕ := if k = 0 then 2*((m+1)%n) else st n h k + m

def lvGates (n h k : ℕ) : List Gate :=
  (List.range (lv n h k)).map
    (fun m => ⟨GateOp.or, [bw n h (k-1) (2*m), bw n h (k-1) (2*m+1)]⟩)

def blk (n h : ℕ) : ℕ → List Gate
  | 0 => []
  | t+1 => blk n h t ++ lvGates n h (t+1)

def cf (n h i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (i, i + 2^h - 1)
  | k+1 => if (cf n h i k).1 % 2 = 1 then (((cf n h i k).1+1)/2, (cf n h i k).2/2)
      else ((cf n h i k).1/2, ((cf n h i k).2-1)/2)

def sel (n h i k : ℕ) : ℕ :=
  if (cf n h i k).1 % 2 = 1 then (cf n h i k).1 else (cf n h i k).2 - 1

def cw (n h i k : ℕ) : ℕ := st n h h + i*h + k

def chGate (n h t : ℕ) : Gate :=
  ⟨GateOp.or, [if t % h = 0 then 2*(t/h)+1 else cw n h (t/h) (t%h - 1),
    bw n h (t%h) (sel n h (t/h) (t%h))]⟩

def gates (n h : ℕ) : List Gate := blk n h (h-1) ++ (List.range (n*h)).map (chGate n h)

theorem blk_len (n h t : ℕ) : (blk n h t).length = ∑ j ∈ Finset.range t, lv n h (j+1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [blk, lvGates, ih, Finset.sum_range_succ]

theorem st_eq (n h k : ℕ) : st n h k = 2*n + (blk n h (k-1)).length := by
  rw [blk_len]; rfl

theorem st_succ (n h k : ℕ) (hk : 1 ≤ k) : st n h (k+1) = st n h k + lv n h k := by
  unfold st
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
  simp [Finset.sum_range_succ]; ring

theorem lv_succ (n h k : ℕ) : lv n h (k+1) = lv n h k / 2 := by
  unfold lv; rw [Nat.div_div_eq_div_mul, pow_succ]

theorem blk_get (n h t : ℕ) : ∀ j g, (blk n h t)[j]? = some g ↔
    ∃ k m, 1 ≤ k ∧ k ≤ t ∧ m < lv n h k ∧ j = (blk n h (k-1)).length + m ∧
      g = ⟨GateOp.or, [bw n h (k-1) (2*m), bw n h (k-1) (2*m+1)]⟩ := by
  induction t with
  | zero =>
    intro j g; simp only [blk, List.getElem?_nil, reduceCtorEq, false_iff]
    rintro ⟨k, m, h1, h2, -⟩; omega
  | succ t ih =>
    intro j g
    simp only [blk]
    rcases Nat.lt_or_ge j (blk n h t).length with hj | hj
    · rw [List.getElem?_append_left hj, ih]
      constructor
      · rintro ⟨k, m, h1, h2, h3, h4, h5⟩; exact ⟨k, m, h1, by omega, h3, h4, h5⟩
      · rintro ⟨k, m, h1, h2, h3, h4, h5⟩
        refine ⟨k, m, h1, ?_, h3, h4, h5⟩
        by_contra hc
        have : k = t+1 := by omega
        subst this; simp at h4; omega
    · rw [List.getElem?_append_right hj]
      simp only [lvGates, List.getElem?_map]
      constructor
      · intro hh
        by_cases hl : j - (blk n h t).length < lv n h (t+1)
        · rw [List.getElem?_range hl] at hh
          simp only [Option.map_some, Option.some.injEq] at hh
          refine ⟨t+1, j - (blk n h t).length, by omega, le_refl _, hl, ?_, hh.symm⟩
          simp; omega
        · rw [List.getElem?_eq_none (by simpa using hl)] at hh; simp at hh
      · rintro ⟨k, m, h1, h2, h3, h4, h5⟩
        rcases Nat.lt_or_ge k (t+1) with hk | hk
        · exfalso
          have hmono : (blk n h (k-1)).length + lv n h k ≤ (blk n h t).length := by
            rw [blk_len, blk_len]
            have : k - 1 + 1 ≤ t := by omega
            calc ∑ j ∈ Finset.range (k-1), lv n h (j+1) + lv n h k
                = ∑ j ∈ Finset.range (k-1+1), lv n h (j+1) := by
                  rw [Finset.sum_range_succ]; congr 2; omega
              _ ≤ ∑ j ∈ Finset.range t, lv n h (j+1) :=
                  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr this)
          omega
        · have : k = t+1 := by omega
          subst this
          simp only [Nat.add_sub_cancel] at h4 h5
          subst h4
          rw [show (blk n h t).length + m - (blk n h t).length = m by omega,
            List.getElem?_range h3]
          simp [h5]

theorem cf_inv (n h i : ℕ) : ∀ k ≤ h, (cf n h i k).2 + 1 = (cf n h i k).1 + 2^(h-k) ∧
    i ≤ (cf n h i k).1 * 2^k ∧ (cf n h i k).2 * 2^k ≤ i + 2^h - 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have := Nat.one_le_two_pow (n := h)
    simp [cf]; omega
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set c := (cf n h i k).1
    set f := (cf n h i k).2
    have hp : 2^(h-k) = 2 * 2^(h-(k+1)) := by
      rw [← pow_succ']; congr 1; omega
    have hpk : 2^(k+1) = 2^k * 2 := pow_succ 2 k
    have hpos := Nat.one_le_two_pow (n := h-(k+1))
    simp only [cf]
    split_ifs with hc
    · simp only
      refine ⟨by omega, ?_, ?_⟩
      · have e1 : (c+1)/2*2 = c+1 := by omega
        calc i ≤ c * 2^k := h2
          _ ≤ (c+1) * 2^k := Nat.mul_le_mul_right _ (by omega)
          _ = ((c+1)/2*2) * 2^k := by rw [e1]
          _ = (c+1)/2 * 2^(k+1) := by rw [hpk]; ring
      · rw [hpk]
        have : f/2*2 = f := by omega
        calc f/2 * (2^k*2) = (f/2*2) * 2^k := by ring
          _ = f * 2^k := by rw [this]
          _ ≤ _ := h3
    · simp only
      refine ⟨by omega, ?_, ?_⟩
      · rw [hpk]
        have : c/2*2 = c := by omega
        calc i ≤ c * 2^k := h2
          _ = (c/2*2) * 2^k := by rw [this]
          _ = c/2 * (2^k*2) := by ring
      · rw [hpk]
        have : (f-1)/2*2 ≤ f := by omega
        calc (f-1)/2 * (2^k*2) = ((f-1)/2*2) * 2^k := by ring
          _ ≤ f * 2^k := Nat.mul_le_mul_right _ this
          _ ≤ _ := h3

def R (n h i k q : ℕ) : Prop :=
  i ≤ q ∧ q < i + 2^h - 1 ∧ (q / 2^k < (cf n h i k).1 ∨ (cf n h i k).2 ≤ q / 2^k)

theorem R_zero (n h i q : ℕ) : ¬ R n h i 0 q := by
  unfold R; simp [cf]; omega

theorem div_bounds (q D x : ℕ) (hD : 0 < D) (hx : q / D = x) : x * D ≤ q ∧ q < (x+1) * D := by
  subst hx
  refine ⟨Nat.div_mul_le_self q D, ?_⟩
  have := Nat.lt_div_mul_add (a := q) hD
  rw [add_mul, one_mul]; exact this

theorem R_succ (n h i k q : ℕ) (hk : k < h) :
    R n h i (k+1) q ↔ R n h i k q ∨ q / 2^k = sel n h i k := by
  obtain ⟨h1, h2, h3⟩ := cf_inv n h i k (by omega)
  have hp : 2^(h-k) = 2 * 2^(h-(k+1)) := by
    rw [← pow_succ']; congr 1; omega
  have hpos := Nat.one_le_two_pow (n := h-(k+1))
  have hD : 0 < 2^k := Nat.two_pow_pos k
  have hq : q / 2^(k+1) = q / 2^k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold R sel
  rw [hq]
  simp only [cf]
  set c := (cf n h i k).1
  set f := (cf n h i k).2
  set x := q / 2^k with hxdef
  split_ifs with hc
  · simp only
    constructor
    · rintro ⟨a1, a2, a3⟩
      by_cases hxc : x = c
      · right; exact hxc
      · left; exact ⟨a1, a2, by omega⟩
    · rintro (⟨a1, a2, a3⟩ | hxc)
      · exact ⟨a1, a2, by omega⟩
      · obtain ⟨b1, b2⟩ := div_bounds q _ x hD rfl
        rw [hxc] at b1 b2
        have : (c+1) * 2^k ≤ f * 2^k := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by omega, by omega, by omega⟩
  · simp only
    constructor
    · rintro ⟨a1, a2, a3⟩
      by_cases hxc : x = f - 1
      · right; exact hxc
      · left; exact ⟨a1, a2, by omega⟩
    · rintro (⟨a1, a2, a3⟩ | hxc)
      · exact ⟨a1, a2, by omega⟩
      · obtain ⟨b1, b2⟩ := div_bounds q _ x hD rfl
        rw [hxc] at b1 b2
        have e1 : c * 2^k ≤ (f-1) * 2^k := Nat.mul_le_mul_right _ (by omega)
        have e2 : (f - 1 + 1) * 2^k = f * 2^k := by congr 1; omega
        refine ⟨by omega, by omega, by omega⟩

theorem R_top (n h i q : ℕ) : R n h i h q ↔ i ≤ q ∧ q < i + 2^h - 1 := by
  obtain ⟨h1, -, -⟩ := cf_inv n h i h le_rfl
  simp at h1
  unfold R; omega

theorem sel_lt (n h i k : ℕ) (hk : k < h) (hi : i < n) : sel n h i k < lv n h k := by
  obtain ⟨h1, h2, h3⟩ := cf_inv n h i k (by omega)
  have hp : 2^(h-k) = 2 * 2^(h-(k+1)) := by
    rw [← pow_succ']; congr 1; omega
  have hpos := Nat.one_le_two_pow (n := h-(k+1))
  unfold lv
  apply Nat.lt_of_succ_le
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k)]
  have hs : sel n h i k + 1 ≤ (cf n h i k).2 := by unfold sel; split_ifs <;> omega
  have e1 := Nat.mul_le_mul_right (2^k) hs
  have e2 := Nat.one_le_two_pow (n := h)
  have e3 : i + 2^h - 1 ≤ n + 2^h - 2 := by omega
  exact le_trans e1 (le_trans h3 e3)

theorem st_one (n h : ℕ) : st n h 1 = 2*n := by simp [st]

theorem st_mono (n h k k' : ℕ) (hk : k ≤ k') : st n h k ≤ st n h k' := by
  unfold st
  have := Finset.sum_le_sum_of_subset (f := fun j => lv n h (j+1))
    (Finset.range_subset_range.mpr (show k - 1 ≤ k' - 1 by omega))
  omega

theorem bw_lt (n h k m : ℕ) (hn : 0 < n) (hm : k = 0 ∨ m < lv n h k) :
    bw n h k m < st n h (k+1) := by
  unfold bw
  split_ifs with hk
  · subst hk; rw [st_one]
    have := Nat.mod_lt (m+1) hn; omega
  · rw [st_succ n h k (by omega)]
    rcases hm with hm | hm
    · omega
    · omega

theorem gates_of_blk (n h j : ℕ) (g : Gate) (hg : (blk n h (h-1))[j]? = some g) :
    (gates n h)[j]? = some g := by
  have hj := (List.getElem?_eq_some_iff.mp hg).1
  unfold gates; rw [List.getElem?_append_left hj]; exact hg

theorem gates_ch (n h t : ℕ) (ht : t < n*h) :
    (gates n h)[(blk n h (h-1)).length + t]? = some (chGate n h t) := by
  unfold gates
  rw [List.getElem?_append_right (by omega)]
  simp [ht]

theorem st_h (n h : ℕ) : st n h h = 2*n + (blk n h (h-1)).length := st_eq n h h

theorem blk_input_ok (n h k m : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (hm : m < lv n h k) (x : ℕ)
    (hx : x ≤ 2*m+1) : bw n h (k-1) x < st n h k := by
  have := bw_lt n h (k-1) x hn (by
    by_cases h0 : k - 1 = 0
    · left; exact h0
    · right
      have e : lv n h k = lv n h (k-1) / 2 := by
        rw [show k = (k-1)+1 by omega, lv_succ]; simp
      omega)
  rwa [show k - 1 + 1 = k by omega] at this

theorem ch_div (h i k : ℕ) (hk : k < h) : (i*h+k)/h = i ∧ (i*h+k)%h = k := by
  have hh : 0 < h := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hk]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem gate_spec (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (j : ℕ) (g : Gate)
    (hg : (gates n h)[j]? = some g) :
    ∃ a b, g = ⟨GateOp.or, [a, b]⟩ ∧ a < 2*n + j ∧ b < 2*n + j := by
  unfold gates at hg
  rcases Nat.lt_or_ge j (blk n h (h-1)).length with hj | hj
  · rw [List.getElem?_append_left hj, blk_get] at hg
    obtain ⟨k, m, h1, h2, h3, h4, h5⟩ := hg
    have e := st_eq n h k
    refine ⟨_, _, h5, ?_, ?_⟩
    · have := blk_input_ok n h k m hn h1 h3 (2*m) (by omega); omega
    · have := blk_input_ok n h k m hn h1 h3 (2*m+1) (by omega); omega
  · rw [List.getElem?_append_right hj] at hg
    set t := j - (blk n h (h-1)).length with ht
    by_cases htl : t < n*h
    · simp only [List.getElem?_map, List.getElem?_range htl, Option.map_some,
        Option.some.injEq] at hg
      subst hg
      have hi : t / h < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact htl
      have hkk : t % h < h := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod t h
      refine ⟨_, _, rfl, ?_, ?_⟩
      · split_ifs with h0
        · omega
        · unfold cw; rw [st_h]
          have : t / h * h = h * (t / h) := Nat.mul_comm _ _
          omega
      · have := bw_lt n h (t%h) (sel n h (t/h) (t%h)) hn (by
          right; exact sel_lt n h (t/h) (t%h) hkk hi)
        have := st_mono n h (t%h+1) h (by omega)
        have := st_h n h
        omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hg; cases hg

theorem inp_len (n : ℕ) (l : Fin (2*n)) :
    (List.ofFn (fun h : Fin (2*n) => decide (h = l))).length = 2*n := by simp

theorem W_input (n h : ℕ) (l : Fin (2*n)) (w : ℕ) (hw : w < 2*n) :
    wv (gates n h) (List.ofFn (fun h : Fin (2*n) => decide (h = l))) w = decide (w = l.val) := by
  rw [wv_input _ _ _ (by simpa using hw), List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hw, Fin.ext_iff]

theorem W_blk (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (l : Fin (2*n)) :
    ∀ k, k ≤ h - 1 → ∀ m, (k = 0 ∨ m < lv n h k) →
    (wv (gates n h) (List.ofFn (fun h : Fin (2*n) => decide (h = l))) (bw n h k m) = true ↔
      ∃ q, q / 2^k = m ∧ l.val = 2*((q+1)%n)) := by
  intro k
  induction k with
  | zero =>
    intro _ m _
    have hb : bw n h 0 m < 2*n := by have := bw_lt n h 0 m hn (Or.inl rfl); rwa [st_one] at this
    rw [W_input n h l _ hb]
    simp only [bw, decide_eq_true_eq, pow_zero, Nat.div_one]
    constructor
    · intro e; exact ⟨m, rfl, e.symm⟩
    · rintro ⟨q, rfl, e⟩; exact e.symm
  | succ k ih =>
    intro hk m hm
    have hm' : m < lv n h (k+1) := by rcases hm with hm | hm; omega; exact hm
    have hget : (blk n h (h-1))[(blk n h k).length + m]? =
        some ⟨GateOp.or, [bw n h k (2*m), bw n h k (2*m+1)]⟩ := by
      rw [blk_get]; exact ⟨k+1, m, by omega, hk, hm', by simp, by simp⟩
    have hb : bw n h (k+1) m = (List.ofFn (fun h : Fin (2*n) => decide (h = l))).length +
        ((blk n h k).length + m) := by
      rw [inp_len]; unfold bw; simp [st_eq]; omega
    have hlt := fun x (hx : x ≤ 2*m+1) => blk_input_ok n h (k+1) m hn (by omega) hm' x hx
    have e := st_eq n h (k+1)
    simp only [Nat.add_sub_cancel] at hlt e
    rw [hb, wv_or _ _ _ _ _ (gates_of_blk _ _ _ _ hget) (by rw [inp_len]; have := hlt (2*m) (by omega); omega)
      (by rw [inp_len]; have := hlt (2*m+1) (by omega); omega)]
    have hlvk : k = 0 ∨ 2*m+1 < lv n h k := by
      by_cases h0 : k = 0
      · left; exact h0
      · right; rw [lv_succ] at hm'; omega
    rw [Bool.or_eq_true, ih (by omega) (2*m) (by rcases hlvk with h | h; left; exact h; right; omega),
      ih (by omega) (2*m+1) hlvk]
    have hq : ∀ q, q / 2^(k+1) = q / 2^k / 2 := fun q => by rw [pow_succ, Nat.div_div_eq_div_mul]
    constructor
    · rintro (⟨q, h1, h2⟩ | ⟨q, h1, h2⟩)
      · exact ⟨q, by rw [hq]; omega, h2⟩
      · exact ⟨q, by rw [hq]; omega, h2⟩
    · rintro ⟨q, h1, h2⟩
      rw [hq] at h1
      by_cases hc : q / 2^k = 2*m
      · left; exact ⟨q, hc, h2⟩
      · right; exact ⟨q, by omega, h2⟩

theorem ch_lt (n h i k : ℕ) (hi : i < n) (hk : k < h) : i*h + k < n*h := by
  have : (i+1)*h ≤ n*h := Nat.mul_le_mul_right _ hi
  rw [add_mul, one_mul] at this; omega

theorem cw_eq (n h i k : ℕ) : cw n h i k = 2*n + ((blk n h (h-1)).length + (i*h+k)) := by
  unfold cw; rw [st_h]; ring

theorem ch_gate_eq (n h i k : ℕ) (hk : k < h) : chGate n h (i*h+k) =
    ⟨GateOp.or, [if k = 0 then 2*i+1 else cw n h i (k-1), bw n h k (sel n h i k)]⟩ := by
  obtain ⟨d1, d2⟩ := ch_div h i k hk
  unfold chGate; rw [d1, d2]

theorem W_ch (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (l : Fin (2*n)) (i : ℕ) (hi : i < n) :
    ∀ k < h,
    (wv (gates n h) (List.ofFn (fun h : Fin (2*n) => decide (h = l))) (cw n h i k) = true ↔
      l.val = 2*i+1 ∨ ∃ q, R n h i (k+1) q ∧ l.val = 2*((q+1)%n)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hg := gates_ch n h (i*h+0) (ch_lt n h i 0 hi hk)
    obtain ⟨a, b, hab, ha, hb⟩ := gate_spec n h hn hh _ _ hg
    rw [ch_gate_eq n h i 0 hk] at hab hg
    simp only [↓reduceIte, Gate.mk.injEq, List.cons.injEq, and_true, true_and] at hab hg
    obtain ⟨rfl, rfl⟩ := hab
    rw [cw_eq, wv_or2 _ _ (2*n) _ _ _ (inp_len n l) hg ha hb, W_input n h l _ (by omega),
      Bool.or_eq_true, decide_eq_true_iff,
      W_blk n h hn hh l 0 (by omega) _ (Or.inl rfl)]
    constructor
    · rintro (e | ⟨q, h1, h2⟩)
      · left; exact e.symm
      · right; exact ⟨q, (R_succ n h i 0 q hk).mpr (Or.inr h1), h2⟩
    · rintro (e | ⟨q, h1, h2⟩)
      · left; exact e.symm
      · right
        rcases (R_succ n h i 0 q hk).mp h1 with h3 | h3
        · exact absurd h3 (R_zero n h i q)
        · exact ⟨q, h3, h2⟩
  | succ k ih =>
    intro hk
    have hg := gates_ch n h (i*h+(k+1)) (ch_lt n h i (k+1) hi hk)
    obtain ⟨a, b, hab, ha, hb⟩ := gate_spec n h hn hh _ _ hg
    rw [ch_gate_eq n h i (k+1) hk] at hab hg
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Gate.mk.injEq,
      List.cons.injEq, and_true, true_and] at hab hg
    obtain ⟨rfl, rfl⟩ := hab
    have hih := ih (by omega)
    rw [cw_eq n h i (k+1), wv_or2 _ _ (2*n) _ _ _ (inp_len n l) hg ha hb, Bool.or_eq_true, hih,
      W_blk n h hn hh l (k+1) (by omega) _ (Or.inr (sel_lt n h i (k+1) hk hi))]
    constructor
    · rintro ((e | ⟨q, h1, h2⟩) | ⟨q, h1, h2⟩)
      · left; exact e
      · right; exact ⟨q, (R_succ n h i (k+1) q hk).mpr (Or.inl h1), h2⟩
      · right; exact ⟨q, (R_succ n h i (k+1) q hk).mpr (Or.inr h1), h2⟩
    · rintro (e | ⟨q, h1, h2⟩)
      · left; left; exact e
      · rcases (R_succ n h i (k+1) q hk).mp h1 with h3 | h3
        · left; right; exact ⟨q, h3, h2⟩
        · right; exact ⟨q, h3, h2⟩

theorem D_blk (n h : ℕ) (hn : 0 < n) :
    ∀ k, k ≤ h - 1 → ∀ m, (k = 0 ∨ m < lv n h k) → dv (gates n h) (2*n) (bw n h k m) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _ m _
    have hb : bw n h 0 m < 2*n := by have := bw_lt n h 0 m hn (Or.inl rfl); rwa [st_one] at this
    rw [dv_input _ _ _ hb]
  | succ k ih =>
    intro hk m hm
    have hm' : m < lv n h (k+1) := by rcases hm with hm | hm; omega; exact hm
    have hget : (blk n h (h-1))[(blk n h k).length + m]? =
        some ⟨GateOp.or, [bw n h k (2*m), bw n h k (2*m+1)]⟩ := by
      rw [blk_get]; exact ⟨k+1, m, by omega, hk, hm', by simp, by simp⟩
    have hb : bw n h (k+1) m = 2*n + ((blk n h k).length + m) := by
      unfold bw; simp [st_eq]; omega
    have hlt := fun x (hx : x ≤ 2*m+1) => blk_input_ok n h (k+1) m hn (by omega) hm' x hx
    have e := st_eq n h (k+1)
    simp only [Nat.add_sub_cancel] at hlt e
    rw [hb, dv_or _ _ _ _ _ (gates_of_blk _ _ _ _ hget) (by have := hlt (2*m) (by omega); omega)
      (by have := hlt (2*m+1) (by omega); omega)]
    have hlvk : k = 0 ∨ 2*m+1 < lv n h k := by
      by_cases h0 : k = 0
      · left; exact h0
      · right; rw [lv_succ] at hm'; omega
    have := ih (by omega) (2*m) (by rcases hlvk with h | h; left; exact h; right; omega)
    have := ih (by omega) (2*m+1) hlvk
    omega

theorem D_ch (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (i : ℕ) (hi : i < n) :
    ∀ k < h, dv (gates n h) (2*n) (cw n h i k) ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hg := gates_ch n h (i*h+0) (ch_lt n h i 0 hi hk)
    obtain ⟨a, b, hab, ha, hb⟩ := gate_spec n h hn hh _ _ hg
    rw [ch_gate_eq n h i 0 hk] at hab hg
    simp only [↓reduceIte, Gate.mk.injEq, List.cons.injEq, and_true, true_and] at hab hg
    obtain ⟨rfl, rfl⟩ := hab
    rw [cw_eq, dv_or _ _ _ _ _ hg ha hb, dv_input _ _ _ (by omega)]
    have := D_blk n h hn 0 (by omega) (sel n h i 0) (Or.inl rfl)
    omega
  | succ k ih =>
    intro hk
    have hg := gates_ch n h (i*h+(k+1)) (ch_lt n h i (k+1) hi hk)
    obtain ⟨a, b, hab, ha, hb⟩ := gate_spec n h hn hh _ _ hg
    rw [ch_gate_eq n h i (k+1) hk] at hab hg
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Gate.mk.injEq,
      List.cons.injEq, and_true, true_and] at hab hg
    obtain ⟨rfl, rfl⟩ := hab
    have hih := ih (by omega)
    rw [cw_eq n h i (k+1), dv_or _ _ _ _ _ hg ha hb]
    have := D_blk n h hn (k+1) (by omega) _ (Or.inr (sel_lt n h i (k+1) hk hi))
    omega

theorem gates_len (n h : ℕ) : (gates n h).length = (blk n h (h-1)).length + n*h := by
  simp [gates]

theorem D_all (n h : ℕ) (hn : 0 < n) (hh : 1 ≤ h) (j : ℕ) (hj : j < (gates n h).length) :
    dv (gates n h) (2*n) (2*n+j) ≤ h := by
  rcases Nat.lt_or_ge j (blk n h (h-1)).length with hb | hb
  · obtain ⟨g, hg⟩ : ∃ g, (blk n h (h-1))[j]? = some g :=
      ⟨_, List.getElem?_eq_getElem hb⟩
    rw [blk_get] at hg
    obtain ⟨k, m, h1, h2, h3, h4, -⟩ := hg
    have e : 2*n + j = bw n h k m := by unfold bw; rw [if_neg (by omega), st_eq]; omega
    rw [e]
    have := D_blk n h hn k h2 m (Or.inr h3)
    omega
  · rw [gates_len] at hj
    set t := j - (blk n h (h-1)).length
    have hdm := Nat.div_add_mod t h
    have hi : t / h < n := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hk : t % h < h := Nat.mod_lt _ (by omega)
    have e : 2*n + j = cw n h (t/h) (t%h) := by
      rw [cw_eq]; rw [Nat.mul_comm] at hdm; omega
    rw [e]
    have := D_ch n h hn hh (t/h) hi (t%h) hk
    omega

theorem mod2 (n x : ℕ) (hx : x < 2*n) : (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
  rcases Nat.lt_or_ge x n with h | h
  · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
  · right; refine ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem dist (n i z : ℕ) (hi : i < n) (hz : z < n) :
    (i + (if i ≤ z then z - i else z + n - i)) % n = z := by
  split_ifs with h
  · rw [show i + (z - i) = z by omega, Nat.mod_eq_of_lt hz]
  · rw [show i + (z + n - i) = z + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]

end PEqualNP.Outside.L_lib_1826_aux

open PEqualNP.Outside.L_lib_1826_aux in
theorem PEqualNP.Outside.L_lib_1826 : ∀ n : Nat, 3 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h : Nat, 2^h ≤ n → n < 2^(h+1) →
  let M := fun (_ : Bool) (i : Fin n) => Finset.univ.filter (fun j : Fin n =>
    ∃ a : Fin (2^h), j.val = (i.val+a.val) % n)
  fits M ∧ ∃ C, makes M C ∧ shallow C h ∧
    C.size ≤ n*h + (Finset.range (h-1)).sum (fun j => (n+2^h-2)/2^(j+1)) := by
  intro n hn fits makes shallow h h1 h2 M
  have hn0 : 0 < n := by omega
  have hh : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at h2; omega
    · exact h0
  have hP := Nat.one_le_two_pow (n := h)
  have hP2 : 2^(h+1) = 2 * 2^h := by rw [pow_succ]; ring
  have memM : ∀ (b : Bool) (i j : Fin n), j ∈ M b i ↔ ∃ a : Fin (2^h), j.val = (i.val + a.val) % n := by
    intro b i j; simp [M]
  refine ⟨?_, ⟨gates n h, 0⟩, ⟨?_, ?_, ?_⟩, ⟨fun w => dv (gates n h) (2*n) w, ?_, ?_⟩, ?_⟩
  · show ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    intro i z hiz
    have hiz' : i.val ≠ z.val := fun e => hiz (Fin.ext e)
    by_cases hd : (if i.val ≤ z.val then z.val - i.val else z.val + n - i.val) < 2^h
    · refine ⟨z, (memM false _ _).mpr ⟨⟨_, hd⟩, (dist n i z i.2 z.2).symm⟩,
        (memM true _ _).mpr ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt z.2]⟩, ?_⟩
      constructor
      · intro e; exact absurd e.symm hiz
      · intro e; exact absurd rfl e
    · have hd2 : (if z.val ≤ i.val then i.val - z.val else i.val + n - z.val) < 2^h := by
        split_ifs at hd ⊢ <;> omega
      refine ⟨i, (memM false _ _).mpr ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt i.2]⟩,
        (memM true _ _).mpr ⟨⟨_, hd2⟩, (dist n z i z.2 i.2).symm⟩, ?_⟩
      exact ⟨fun _ => hiz, fun _ => rfl⟩
  · intro j hj w hw
    obtain ⟨g, hg⟩ : ∃ g, (gates n h)[j]? = some g := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := gate_spec n h hn0 hh j _ hg
    have : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gates n h, 0⟩ j = ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, hg]
    rw [this] at hw
    simp at hw; rcases hw with rfl | rfl <;> assumption
  · intro g hg
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg
    obtain ⟨a, b, rfl, -, -⟩ := gate_spec n h hn0 hh j _ hj
    simp
  · intro b i
    refine ⟨cw n h i.val (h-1), ?_, ?_⟩
    · rw [cw_eq]
      have := ch_lt n h i.val (h-1) i.2 (by omega)
      show _ < 2*n + (gates n h).length
      rw [gates_len]; omega
    · intro l
      show wv (gates n h) _ _ = _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, W_ch n h hn0 hh l i.val i.2 (h-1) (by omega),
        show h - 1 + 1 = h by omega]
      simp only [R_top]
      constructor
      · rintro (e | ⟨q, ⟨q1, q2⟩, e⟩)
        · exact ⟨i, (memM b _ _).mpr ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt i.2]⟩, by simp [e]⟩
        · have hq : q + 1 < 2*n := by have := i.2; omega
          refine ⟨⟨(q+1)%n, Nat.mod_lt _ hn0⟩,
            (memM b _ _).mpr ⟨⟨q + 1 - i.val, by omega⟩, by simp only; congr 1; omega⟩, ?_⟩
          have hne : (⟨(q+1)%n, Nat.mod_lt _ hn0⟩ : Fin n) ≠ i := by
            intro e
            have e' := congrArg Fin.val e
            simp only at e'
            have := i.2
            rcases mod2 n (q+1) hq with ⟨_, m⟩ | ⟨_, m⟩ <;> omega
          rw [if_neg hne]; simpa using e
      · rintro ⟨j, hj, e⟩
        obtain ⟨⟨a, ha⟩, hja⟩ := (memM b _ _).mp hj
        by_cases hji : j = i
        · left; subst hji; simpa using e
        · right
          rw [if_neg hji] at e
          have ha0 : a ≠ 0 := by
            intro a0; subst a0
            apply hji; apply Fin.ext; simp only at hja; rw [hja, Nat.add_zero, Nat.mod_eq_of_lt i.2]
          refine ⟨i.val + a - 1, ⟨by omega, by omega⟩, ?_⟩
          rw [show i.val + a - 1 + 1 = i.val + a by omega, ← hja]; simpa using e
  · intro w hw; exact dv_input _ _ _ hw
  · intro j hj
    refine ⟨D_all n h hn0 hh j hj, ?_⟩
    intro w hw
    obtain ⟨g, hg⟩ : ∃ g, (gates n h)[j]? = some g := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := gate_spec n h hn0 hh j _ hg
    have : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gates n h, 0⟩ j = ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [a, b]⟩ := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getD_eq_getElem?_getD, hg]
    rw [this] at hw
    simp only
    rw [dv_or _ _ _ _ _ hg ha hb]
    simp at hw; rcases hw with rfl | rfl <;> omega
  · show (gates n h).length ≤ _
    rw [gates_len, blk_len]
    simp only [lv]; omega
