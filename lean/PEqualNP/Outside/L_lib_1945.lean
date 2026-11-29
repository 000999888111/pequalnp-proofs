import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1945
open PEqualNP.CircuitLowerBounds

-- value of a gate under a wire valuation
def evalG (W : ℕ → Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map W)

-- layered automaton circuit, gate number j (absolute wire c + j)
-- layout j = (((t*m + q')*m + q)*(K+1)) + k
def autoGate (c m K : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : Gate :=
  let k := j % (K+1)
  let q := (j / (K+1)) % m
  let q' := (j / (K+1) / m) % m
  let t := j / (K+1) / m / m
  let base := c + ((t*m + q')*m + q)*(K+1)
  let prevW := if t = 0 then prev0 q else c + (((t-1)*m + q)*m + (m-1))*(K+1) + K
  if k < K then
    (if k = 0 then ⟨GateOp.and, [prevW, lab t q q' 0]⟩ else ⟨GateOp.and, [base + k - 1, lab t q q' k]⟩)
  else
    (if q = 0 then ⟨GateOp.or, [base + K - 1]⟩ else ⟨GateOp.or, [base - 1, base + K - 1]⟩)

def layerWire (c m K t q : ℕ) : ℕ := c + ((t*m + q)*m + (m-1))*(K+1) + K

def aval (W : ℕ → Bool) (m K : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, q' => ∃ q < m, W (prev0 q) = true ∧ ∀ k < K, W (lab 0 q q' k) = true
  | t+1, q' => ∃ q < m, aval W m K prev0 lab t q ∧ ∀ k < K, W (lab (t+1) q q' k) = true

theorem evalG_congr (W W' : ℕ → Bool) (g : Gate) (h : ∀ i ∈ g.inputs, W i = W' i) :
    evalG W g = evalG W' g := by
  unfold evalG
  rw [List.map_congr_left h]

def ix (m K t q' q k : ℕ) : ℕ := ((t*m + q')*m + q)*(K+1) + k

def pw (c m K : ℕ) (prev0 : ℕ → ℕ) (t q : ℕ) : ℕ :=
  if t = 0 then prev0 q else c + (((t-1)*m + q)*m + (m-1))*(K+1) + K

theorem dm_div (a b n : ℕ) (h : b < n) : (a*n + b) / n = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem dm_mod (a b n : ℕ) (h : b < n) : (a*n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem ix_parts (m K t q' q k : ℕ) (hq' : q' < m) (hq : q < m) (hk : k < K+1) :
    ix m K t q' q k % (K+1) = k ∧ ix m K t q' q k / (K+1) % m = q ∧
    ix m K t q' q k / (K+1) / m % m = q' ∧ ix m K t q' q k / (K+1) / m / m = t := by
  unfold ix
  rw [dm_mod _ _ _ hk, dm_div _ _ _ hk, dm_mod _ _ _ hq, dm_div _ _ _ hq, dm_mod _ _ _ hq',
    dm_div _ _ _ hq']
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem ix_decomp (m K T j : ℕ) (hm : 0 < m) (hj : j < T*m*m*(K+1)) :
    ∃ t q' q k, t < T ∧ q' < m ∧ q < m ∧ k < K+1 ∧ j = ix m K t q' q k := by
  refine ⟨j/(K+1)/m/m, j/(K+1)/m%m, j/(K+1)%m, j%(K+1), ?_, Nat.mod_lt _ hm, Nat.mod_lt _ hm,
    Nat.mod_lt _ (by omega), ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc j < T*m*m*(K+1) := hj
      _ = _ := by ring
  · unfold ix
    have e1 := Nat.div_add_mod j (K+1)
    have e2 := Nat.div_add_mod (j/(K+1)) m
    have e3 := Nat.div_add_mod (j/(K+1)/m) m
    set a := j/(K+1)
    set b := a / m
    set d := b / m
    calc j = (K+1)*a + j%(K+1) := e1.symm
      _ = (K+1)*(m*b + a%m) + j%(K+1) := by rw [e2]
      _ = (K+1)*(m*(m*d + b%m) + a%m) + j%(K+1) := by rw [e3]
      _ = _ := by ring

theorem ix_lt (m K T t q' q k : ℕ) (ht : t < T) (hq' : q' < m) (hq : q < m) (hk : k < K+1) :
    ix m K t q' q k < T*m*m*(K+1) := by
  unfold ix
  have h1 : ((t*m + q')*m + q)*(K+1) + k < ((t*m + q')*m + q + 1)*(K+1) := by
    rw [Nat.add_mul _ 1, one_mul]; omega
  have h2 : (t*m + q')*m + q + 1 ≤ (t*m + q' + 1)*m := by rw [Nat.add_mul _ 1, one_mul]; omega
  have h3 : t*m + q' + 1 ≤ T*m := by
    have : (t+1)*m ≤ T*m := Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul _ 1, one_mul] at this; omega
  calc ((t*m + q')*m + q)*(K+1) + k < ((t*m + q')*m + q + 1)*(K+1) := h1
    _ ≤ ((t*m + q' + 1)*m)*(K+1) := Nat.mul_le_mul_right _ h2
    _ ≤ ((T*m)*m)*(K+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)

theorem autoGate_ix (c m K : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ) (t q' q k : ℕ)
    (hq' : q' < m) (hq : q < m) (hk : k < K+1) :
    autoGate c m K prev0 lab (ix m K t q' q k) =
      if k < K then
        (if k = 0 then ⟨GateOp.and, [pw c m K prev0 t q, lab t q q' 0]⟩
         else ⟨GateOp.and, [c + ((t*m + q')*m + q)*(K+1) + k - 1, lab t q q' k]⟩)
      else
        (if q = 0 then ⟨GateOp.or, [c + ((t*m + q')*m + q)*(K+1) + K - 1]⟩
         else ⟨GateOp.or, [c + ((t*m + q')*m + q)*(K+1) - 1, c + ((t*m + q')*m + q)*(K+1) + K - 1]⟩) := by
  obtain ⟨h1, h2, h3, h4⟩ := ix_parts m K t q' q k hq' hq hk
  simp only [autoGate, h1, h2, h3, h4, pw]

theorem ix_eq (m K t q' q k : ℕ) : ix m K t q' q k = ((t*m + q')*m + q)*(K+1) + k := rfl

theorem evalG_and2 (W : ℕ → Bool) (a b : ℕ) :
    evalG W ⟨GateOp.and, [a, b]⟩ = true ↔ W a = true ∧ W b = true := by
  simp [evalG, GateOp.eval]

theorem evalG_or1 (W : ℕ → Bool) (a : ℕ) :
    evalG W ⟨GateOp.or, [a]⟩ = true ↔ W a = true := by
  simp [evalG, GateOp.eval]

theorem evalG_or2 (W : ℕ → Bool) (a b : ℕ) :
    evalG W ⟨GateOp.or, [a, b]⟩ = true ↔ W a = true ∨ W b = true := by
  simp [evalG, GateOp.eval]

theorem wires_aux (x : List Bool) (G : ℕ → Gate) (M : ℕ)
    (hG : ∀ j < M, ∀ i ∈ (G j).inputs, i < x.length + j) :
    let w := ((List.range M).map G).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    w.length = x.length + M ∧ (∀ i < x.length, w.getD i false = x.getD i false) ∧
    (∀ j < M, w.getD (x.length + j) false = evalG (fun i => w.getD i false) (G j)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ih := ih (fun j hj => hG j (by omega))
    intro w
    obtain ⟨h1, h2, h3⟩ := ih
    set w0 := ((List.range M).map G).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x with hw0
    have hw : w = w0 ++ [evalG (fun i => w0.getD i false) (G M)] := by
      simp only [w, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, evalG, w0]
    have hpre : ∀ i < w0.length, w.getD i false = w0.getD i false := by
      intro i hi; rw [hw, List.getD_append _ _ _ _ hi]
    refine ⟨?_, ?_, ?_⟩
    · rw [hw, List.length_append, h1]; simp; omega
    · intro i hi; rw [hpre i (by omega)]; exact h2 i hi
    · intro j hj
      have hcong : evalG (fun i => w.getD i false) (G j) = evalG (fun i => w0.getD i false) (G j) :=
        evalG_congr _ _ _ (fun i hi => hpre i (by have := hG j hj i hi; omega))
      rw [hcong]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · rw [hpre _ (by omega)]; exact h3 j hj
      · subst hj
        rw [hw, List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self]
        rfl

theorem auto_sem (W : ℕ → Bool) (c m K T : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hm : 0 < m) (hK : 0 < K)
    (hW : ∀ j < T*m*m*(K+1), W (c + j) = evalG W (autoGate c m K prev0 lab j)) :
    ∀ t < T, ∀ q < m, (W (layerWire c m K t q) = true ↔ aval W m K prev0 lab t q) := by
  have hand : ∀ t < T, ∀ q' < m, ∀ q < m, ∀ k < K, (W (c + ix m K t q' q k) = true ↔
      W (pw c m K prev0 t q) = true ∧ ∀ i ≤ k, W (lab t q q' i) = true) := by
    intro t ht q' hq' q hq k
    induction k with
    | zero =>
      intro hk
      rw [hW _ (ix_lt m K T t q' q 0 ht hq' hq (by omega)), autoGate_ix c m K prev0 lab t q' q 0 hq' hq
        (by omega), if_pos hk, if_pos rfl, evalG_and2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi => by rw [Nat.le_zero.mp hi]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 0 le_rfl⟩
    | succ k ih =>
      intro hk
      rw [hW _ (ix_lt m K T t q' q (k+1) ht hq' hq (by omega)), autoGate_ix c m K prev0 lab t q' q (k+1)
        hq' hq (by omega), if_pos hk, if_neg (Nat.succ_ne_zero k), evalG_and2]
      rw [show c + ((t*m + q')*m + q)*(K+1) + (k+1) - 1 = c + ix m K t q' q k by rw [ix_eq]; omega,
        ih (by omega)]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun i hi => ?_⟩
        rcases Nat.le_succ_iff.mp hi with hi | hi
        · exact h2 i hi
        · rw [hi]; exact h3
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun i hi => h2 i (by omega)⟩, h2 (k+1) le_rfl⟩
  have hor : ∀ t < T, ∀ q' < m, ∀ q < m, (W (c + ix m K t q' q K) = true ↔
      ∃ p ≤ q, W (pw c m K prev0 t p) = true ∧ ∀ i < K, W (lab t p q' i) = true) := by
    intro t ht q' hq' q
    induction q with
    | zero =>
      intro hq
      rw [hW _ (ix_lt m K T t q' 0 K ht hq' hq (by omega)), autoGate_ix c m K prev0 lab t q' 0 K hq' hq
        (by omega), if_neg (lt_irrefl K), if_pos rfl, evalG_or1]
      rw [show c + ((t*m + q')*m + 0)*(K+1) + K - 1 = c + ix m K t q' 0 (K-1) by rw [ix_eq]; omega,
        hand t ht q' hq' 0 hq (K-1) (by omega)]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨0, le_rfl, h1, fun i hi => h2 i (by omega)⟩
      · rintro ⟨p, hp, h1, h2⟩
        rw [Nat.le_zero.mp hp] at h1 h2
        exact ⟨h1, fun i hi => h2 i (by omega)⟩
    | succ q ih =>
      intro hq
      rw [hW _ (ix_lt m K T t q' (q+1) K ht hq' hq (by omega)), autoGate_ix c m K prev0 lab t q' (q+1) K
        hq' hq (by omega), if_neg (lt_irrefl K), if_neg (Nat.succ_ne_zero q), evalG_or2]
      have e : ((t*m + q')*m + (q+1))*(K+1) = ((t*m + q')*m + q)*(K+1) + K + 1 := by ring
      rw [show c + ((t*m + q')*m + (q+1))*(K+1) - 1 = c + ix m K t q' q K by rw [ix_eq, e]; omega,
        show c + ((t*m + q')*m + (q+1))*(K+1) + K - 1 = c + ix m K t q' (q+1) (K-1) by
          rw [ix_eq]; omega,
        ih (by omega), hand t ht q' hq' (q+1) hq (K-1) (by omega)]
      constructor
      · rintro (⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨p, by omega, h1, h2⟩
        · exact ⟨q+1, le_rfl, h1, fun i hi => h2 i (by omega)⟩
      · rintro ⟨p, hp, h1, h2⟩
        rcases Nat.le_succ_iff.mp hp with hp | hp
        · exact Or.inl ⟨p, hp, h1, h2⟩
        · subst hp; exact Or.inr ⟨h1, fun i hi => h2 i (by omega)⟩
  intro t
  induction t with
  | zero =>
    intro ht q' hq'
    rw [show layerWire c m K 0 q' = c + ix m K 0 q' (m-1) K by rw [ix_eq, layerWire, Nat.add_assoc],
      hor 0 ht q' hq' (m-1) (by omega)]
    simp only [aval, pw, if_pos rfl]
    constructor
    · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, by omega, h1, h2⟩
    · rintro ⟨p, hp, h1, h2⟩; exact ⟨p, by omega, h1, h2⟩
  | succ t ih =>
    intro ht q' hq'
    rw [show layerWire c m K (t+1) q' = c + ix m K (t+1) q' (m-1) K by rw [ix_eq, layerWire, Nat.add_assoc],
      hor (t+1) ht q' hq' (m-1) (by omega)]
    have hpw : ∀ p, pw c m K prev0 (t+1) p = layerWire c m K t p := by
      intro p; simp [pw, layerWire]
    simp only [aval, hpw]
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨p, by omega, (ih (by omega) p (by omega)).mp h1, h2⟩
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨p, by omega, (ih (by omega) p hp).mpr h1, h2⟩

theorem aval_run (W : ℕ → Bool) (m K : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∀ t, ∀ q' < m, (aval W m K prev0 lab t q' ↔ ∃ ρ : ℕ → ℕ, (∀ i ≤ t+1, ρ i < m) ∧ ρ (t+1) = q' ∧
      W (prev0 (ρ 0)) = true ∧ ∀ i ≤ t, ∀ k < K, W (lab i (ρ i) (ρ (i+1)) k) = true) := by
  intro t
  induction t with
  | zero =>
    intro q' hq'
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      refine ⟨fun i => if i = 0 then q else q', ?_, by simp, by simpa using h1, ?_⟩
      · intro i _; show (if i = 0 then q else q') < m; split_ifs <;> assumption
      · intro i hi k hk
        have : i = 0 := by omega
        subst this; simpa using h2 k hk
    · rintro ⟨ρ, hρ, hρ1, h0, hl⟩
      refine ⟨ρ 0, hρ 0 (by omega), h0, ?_⟩
      intro k hk
      have := hl 0 le_rfl k hk
      rw [hρ1] at this; exact this
  | succ t ih =>
    intro q' hq'
    constructor
    · rintro ⟨q, hq, ha, hl⟩
      obtain ⟨ρ, hρ, hρ1, h0, hl'⟩ := (ih q hq).mp ha
      refine ⟨fun i => if i = t+2 then q' else ρ i, ?_, by simp, by simpa using h0, ?_⟩
      · intro i hi
        show (if i = t+2 then q' else ρ i) < m
        split_ifs with h
        · exact hq'
        · exact hρ i (by omega)
      · intro i hi k hk
        rcases Nat.lt_or_ge i (t+1) with h | h
        · have := hl' i (by omega) k hk
          simp only [show i ≠ t+2 by omega, show i + 1 ≠ t+2 by omega, ite_false]
          exact this
        · have hi' : i = t+1 := by omega
          subst hi'
          simp only [show t+1 ≠ t+2 by omega, ite_false, ite_true, hρ1]
          exact hl k hk
    · rintro ⟨ρ, hρ, hρ1, h0, hl⟩
      refine ⟨ρ (t+1), hρ _ (by omega), ?_, ?_⟩
      · exact (ih _ (hρ _ (by omega))).mpr ⟨ρ, fun i hi => hρ i (by omega), rfl, h0,
          fun i hi k hk => hl i (by omega) k hk⟩
      · intro k hk
        have := hl (t+1) le_rfl k hk
        rw [hρ1] at this; exact this

theorem autoGate_ok (c m K T : ℕ) (prev0 : ℕ → ℕ) (lab : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hm : 0 < m) (hK : 0 < K)
    (hp : ∀ q < m, prev0 q < c) (hl : ∀ t < T, ∀ q < m, ∀ q' < m, ∀ k < K, lab t q q' k < c) :
    ∀ j < T*m*m*(K+1), (autoGate c m K prev0 lab j).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (autoGate c m K prev0 lab j).inputs.length ≤ 2 ∧
      ∀ i ∈ (autoGate c m K prev0 lab j).inputs, i < c + j := by
  intro j hj
  obtain ⟨t, q', q, k, ht, hq', hq, hk, rfl⟩ := ix_decomp m K T j hm hj
  rw [autoGate_ix c m K prev0 lab t q' q k hq' hq hk, ix_eq]
  split_ifs with h1 h2 h3
  · refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · unfold pw
      split_ifs with h0
      · have := hp q hq; omega
      · have hlt := ix_lt m K t (t-1) q (m-1) K (by omega) hq (by omega) (by omega)
        rw [ix_eq] at hlt
        have hle : t*m*m*(K+1) ≤ ((t*m + q')*m + q)*(K+1) := by
          apply Nat.mul_le_mul_right
          have : t*m*m ≤ (t*m + q')*m := Nat.mul_le_mul_right _ (by omega)
          omega
        omega
    · have := hl t ht q hq q' hq' 0 hK; omega
  · refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · have := hl t ht q hq q' hq' k h1; omega
  · refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; omega
  · refine ⟨by simp, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega

theorem layerWire_lt (c m K T : ℕ) (hm : 0 < m) : ∀ t < T, ∀ q < m, layerWire c m K t q < c + T*m*m*(K+1) := by
  intro t ht q hq
  unfold layerWire
  have h1 : ((t*m + q)*m + (m-1))*(K+1) + K < ((t*m + q)*m + m)*(K+1) := by
    have : ((t*m + q)*m + m)*(K+1) = ((t*m + q)*m + (m-1))*(K+1) + (K+1) := by
      rw [show (t*m + q)*m + m = ((t*m + q)*m + (m-1)) + 1 by omega, Nat.add_mul, one_mul]
    omega
  have h2 : ((t*m + q)*m + m)*(K+1) ≤ T*m*m*(K+1) := by
    apply Nat.mul_le_mul_right
    have : (t*m + q)*m + m = (t*m+q+1)*m := by ring
    rw [this, Nat.mul_assoc T]
    have h3 : t*m+q+1 ≤ T*m := by
      have : (t+1)*m ≤ T*m := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul, one_mul] at this; omega
    calc (t*m+q+1)*m ≤ (T*m)*m := Nat.mul_le_mul_right _ h3
      _ = T*(m*m) := by ring
  omega


theorem wires_range (x : List Bool) (G : ℕ → Gate) (M o : ℕ)
    (hG : ∀ j < M, ∀ i ∈ (G j).inputs, i < x.length + j) :
    (∀ i < x.length, ((Circuit.mk ((List.range M).map G) o).wires x).getD i false = x.getD i false) ∧
    (∀ j < M, ((Circuit.mk ((List.range M).map G) o).wires x).getD (x.length + j) false =
      evalG (fun i => ((Circuit.mk ((List.range M).map G) o).wires x).getD i false) (G j)) := by
  obtain ⟨_, h2, h3⟩ := wires_aux x G M hG
  exact ⟨h2, h3⟩

-- input encoding
def word (N : ℕ) (A : Fin N → Fin 3 → Bool) : List Bool :=
  (List.ofFn (fun j : Fin N => List.ofFn (A j))).flatten

theorem word_length (N : ℕ) (A : Fin N → Fin 3 → Bool) : (word N A).length = 3*N := by
  induction N with
  | zero => simp [word]
  | succ n ih =>
    have := ih (fun i => A i.succ)
    have hw : word (n+1) A = List.ofFn (A 0) ++ word n (fun i => A i.succ) := by
      rw [word, List.ofFn_succ, List.flatten_cons]; rfl
    rw [hw, List.length_append, List.length_ofFn, this]; omega

theorem word_getD (N : ℕ) (A : Fin N → Fin 3 → Bool) (j : Fin N) (c : Fin 3) :
    (word N A).getD (3*j.val + c.val) false = A j c := by
  induction N with
  | zero => exact j.elim0
  | succ n ih =>
    have hw : word (n+1) A = List.ofFn (A 0) ++ word n (fun i => A i.succ) := by
      rw [word, List.ofFn_succ, List.flatten_cons]; rfl
    rw [hw]
    cases j using Fin.cases with
    | zero =>
      have hc := c.isLt
      rw [List.getD_append _ _ _ _ (by simp only [List.length_ofFn, Fin.val_zero]; omega)]
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      fin_cases c <;> rfl
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp only [List.length_ofFn, Fin.val_succ]; omega)]
      have := ih (fun i => A i.succ) i
      simp only [List.length_ofFn, Fin.val_succ] at this ⊢
      rw [show 3 * (i.val + 1) + c.val - 3 = 3 * i.val + c.val by omega]
      exact this

theorem inputs_spec (N : ℕ) (B T L R : Fin N → Fin 3 → Bool) :
    let x := word N B ++ word N T ++ word N L ++ word N R ++ [false, true]
    x.length = 12*N+2 ∧ x.getD (12*N) false = false ∧ x.getD (12*N+1) false = true ∧
    ∀ j : Fin N, ∀ c : Fin 3,
      x.getD (3*j.val + c.val) false = B j c ∧ x.getD (3*N + 3*j.val + c.val) false = T j c ∧
      x.getD (6*N + 3*j.val + c.val) false = L j c ∧ x.getD (9*N + 3*j.val + c.val) false = R j c := by
  intro x
  have hB := word_length N B
  have hT := word_length N T
  have hL := word_length N L
  have hR := word_length N R
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [x, List.length_append, hB, hT, hL, hR]; simp; omega
  · simp only [x]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
    simp only [List.length_append, hB, hT, hL, hR]
    rw [show 12 * N - (3*N + 3*N + 3*N + 3*N) = 0 by omega]; rfl
  · simp only [x]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
    simp only [List.length_append, hB, hT, hL, hR]
    rw [show 12 * N + 1 - (3*N + 3*N + 3*N + 3*N) = 1 by omega]; rfl
  · intro j c
    have hj := j.isLt
    have hc := c.isLt
    simp only [x]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
      exact word_getD N B j c
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append_right _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
      rw [hB, show 3 * N + 3 * j.val + c.val - 3 * N = 3 * j.val + c.val by omega]
      exact word_getD N T j c
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append_right _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
      rw [List.length_append, hB, hT, show 6 * N + 3 * j.val + c.val - (3 * N + 3 * N) = 3 * j.val + c.val by omega]
      exact word_getD N L j c
    · rw [List.getD_append _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega),
        List.getD_append_right _ _ _ _ (by simp only [List.length_append, hB, hT, hL, hR]; omega)]
      rw [List.length_append, List.length_append, hB, hT, hL,
        show 9 * N + 3 * j.val + c.val - (3 * N + 3 * N + 3 * N) = 3 * j.val + c.val by omega]
      exact word_getD N R j c



-- colour of an integer height
def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩
def cv (c : Fin 3) : ℤ := (c.val : ℤ)

theorem col_eq_iff (z z' : ℤ) : col z = col z' ↔ (z - z') % 3 = 0 := by
  simp only [col, Fin.ext_iff]
  omega
theorem col_ne_of (z z' : ℤ) (h : |z - z'| = 1) : col z ≠ col z' := by
  rw [Ne, col_eq_iff]
  rw [abs_eq (by norm_num)] at h
  omega
theorem col_cv (c : Fin 3) : col (cv c) = c := by
  apply Fin.ext
  simp only [col, cv]
  omega
theorem cv_col (z : ℤ) : (cv (col z) - z) % 3 = 0 := by
  simp only [col, cv]
  omega
theorem col_add_cv (c : Fin 3) (z w : ℤ) (h : col w = c) : col (cv c + z) = col (w + z) := by
  subst h
  rw [col_eq_iff]
  have := cv_col w
  omega

-- walks are Lipschitz and parity-respecting
theorem walk_lip (w : ℕ → ℤ) (a n : ℕ) (hw : ∀ i, a ≤ i → i < a + n → |w (i+1) - w i| = 1) :
    ∀ i j, a ≤ i → i ≤ j → j ≤ a + n → |w j - w i| ≤ (j : ℤ) - i ∧ (w j - w i - ((j : ℤ) - i)) % 2 = 0 := by
  intro i j hi hij hj
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h1 := hw k (by omega) (by omega)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [abs_eq (by norm_num)] at h1
    push_cast
    constructor
    · rw [abs_le] at ih1 ⊢
      omega
    · omega

def step (c c' : Fin 3) : ℤ := if (c.val + 1) % 3 = c'.val then 1 else -1

def bottom (g : ℕ → ℕ → Fin 3) : ℕ → ℤ
  | 0 => cv (g 0 0)
  | u+1 => bottom g u + step (g u 0) (g (u+1) 0)

def hh (g : ℕ → ℕ → Fin 3) (u : ℕ) : ℕ → ℤ
  | 0 => bottom g u
  | v+1 => hh g u v + step (g u v) (g u (v+1))

theorem step_pm (c c' : Fin 3) : step c c' = 1 ∨ step c c' = -1 := by
  unfold step; split_ifs <;> simp

theorem col_step (c c' : Fin 3) (w : ℤ) (hne : c ≠ c') (hw : col w = c) :
    col (w + step c c') = c' := by
  subst hw
  obtain ⟨a, ha⟩ := c'
  rw [Ne, Fin.ext_iff] at hne
  apply Fin.ext
  simp only [col, step] at *
  split_ifs with h1 <;> omega

theorem hcol (W H : ℕ) (g : ℕ → ℕ → Fin 3)
    (hx : ∀ u < W, ∀ v ≤ H, g u v ≠ g (u+1) v)
    (hy : ∀ u ≤ W, ∀ v < H, g u v ≠ g u (v+1)) :
    ∀ u ≤ W, ∀ v ≤ H, col (hh g u v) = g u v := by
  intro u hu v hv
  induction v with
  | zero =>
    induction u with
    | zero => exact col_cv _
    | succ u ih =>
      exact col_step _ _ _ (hx u (by omega) 0 (by omega)) (ih (by omega))
  | succ v ih =>
    exact col_step _ _ _ (hy u hu v (by omega)) (ih (by omega))

-- lifting a proper 3-colouring of a grid rectangle to a height function
theorem lift_rect (W H : ℕ) (g : ℕ → ℕ → Fin 3)
    (hx : ∀ u < W, ∀ v ≤ H, g u v ≠ g (u+1) v)
    (hy : ∀ u ≤ W, ∀ v < H, g u v ≠ g u (v+1)) :
    ∃ h : ℕ → ℕ → ℤ, (∀ u ≤ W, ∀ v ≤ H, col (h u v) = g u v) ∧
      (∀ u < W, ∀ v ≤ H, |h (u+1) v - h u v| = 1) ∧ (∀ u ≤ W, ∀ v < H, |h u (v+1) - h u v| = 1) := by
  refine ⟨hh g, hcol W H g hx hy, ?_, ?_⟩
  · intro u hu v hv
    induction v with
    | zero =>
      show |bottom g u + step (g u 0) (g (u+1) 0) - bottom g u| = 1
      rw [add_sub_cancel_left]
      rcases step_pm (g u 0) (g (u+1) 0) with e | e <;> rw [e] <;> norm_num
    | succ v ih =>
      have ih' := ih (by omega)
      have hc : col (hh g (u+1) (v+1)) ≠ col (hh g u (v+1)) := by
        rw [hcol W H g hx hy (u+1) (by omega) (v+1) hv, hcol W H g hx hy u (by omega) (v+1) hv]
        exact (hx u hu (v+1) hv).symm
      rw [Ne, col_eq_iff] at hc
      have e1 := step_pm (g u v) (g u (v+1))
      have e2 := step_pm (g (u+1) v) (g (u+1) (v+1))
      have q1 : hh g u (v+1) = hh g u v + step (g u v) (g u (v+1)) := rfl
      have q2 : hh g (u+1) (v+1) = hh g (u+1) v + step (g (u+1) v) (g (u+1) (v+1)) := rfl
      rw [abs_eq (by norm_num)] at ih' ⊢
      omega
  · intro u hu v hv
    show |hh g u v + step (g u v) (g u (v+1)) - hh g u v| = 1
    rw [add_sub_cancel_left]
    rcases step_pm (g u v) (g u (v+1)) with e | e <;> rw [e] <;> norm_num


-- integer coordinates in a window of radius N
def zv (N : ℕ) (a : Fin (2*N+1)) : ℤ := (a.val : ℤ) - N
def ze (N : ℕ) (z : ℤ) : Fin (2*N+1) := ⟨(z + N).toNat % (2*N+1), Nat.mod_lt _ (by omega)⟩

-- tracked rows: row 2i = i*p (bottom of band i), row 2i+1 = i*p+b (top of band i)
def row (p b r : ℕ) : ℕ := r / 2 * p + r % 2 * b
-- height of piece k (between rows k and k+1): bands (k even) have height b, gaps height l
def hgt (b l k : ℕ) : ℕ := if k % 2 = 0 then b else l
-- piece k is active at column x: bands always, gap pieces only on solid columns
def active (p b k x : ℕ) : Prop := k % 2 = 0 ∨ x % p ≤ b

-- states of the column automaton P: piece, Delta, left colour, right colour, left walk, right walk
abbrev SP (s N : ℕ) := Fin (2*s+1) × Fin (2*N+1) × Fin 3 × Fin 3 × Fin (2*N+1) × Fin (2*N+1)
-- states of the row automaton X: colours of the 2s+2 tracked rows, and per piece
-- (difference, difference at column 0, bottom colour at column 0, Delta)
abbrev SX (s N : ℕ) := (Fin (2*s+2) → Fin 3) × (Fin (2*s+1) → Fin (2*N+1) × Fin (2*N+1) × Fin 3 × Fin (2*N+1))

def pk {s N : ℕ} (σ : SP s N) : ℕ := σ.1.val
def pD {s N : ℕ} (σ : SP s N) : ℤ := zv N σ.2.1
def pcL {s N : ℕ} (σ : SP s N) : Fin 3 := σ.2.2.1
def pcR {s N : ℕ} (σ : SP s N) : Fin 3 := σ.2.2.2.1
def pu {s N : ℕ} (σ : SP s N) : ℤ := zv N σ.2.2.2.2.1
def pv {s N : ℕ} (σ : SP s N) : ℤ := zv N σ.2.2.2.2.2

def xc {s N : ℕ} (σ : SX s N) (r : ℕ) : Fin 3 := if h : r < 2*s+2 then σ.1 ⟨r, h⟩ else 0
def xp {s N : ℕ} (σ : SX s N) (k : ℕ) : Fin (2*N+1) × Fin (2*N+1) × Fin 3 × Fin (2*N+1) :=
  if h : k < 2*s+1 then σ.2 ⟨k, h⟩ else (0, 0, 0, 0)
def xd {s N : ℕ} (σ : SX s N) (k : ℕ) : ℤ := zv N (xp σ k).1
def xd0 {s N : ℕ} (σ : SX s N) (k : ℕ) : ℤ := zv N (xp σ k).2.1
def xb0 {s N : ℕ} (σ : SX s N) (k : ℕ) : Fin 3 := (xp σ k).2.2.1
def xD {s N : ℕ} (σ : SX s N) (k : ℕ) : ℤ := zv N (xp σ k).2.2.2

-- the P state queried by X at the end for piece k
def pst {s N : ℕ} (σ : SX s N) (k : ℕ) : SP s N :=
  (⟨k % (2*s+1), Nat.mod_lt _ (by omega)⟩, (xp σ k).2.2.2, (xp σ k).2.2.1, xc σ k, (xp σ k).2.1, (xp σ k).1)

-- transition t of P enters row t (t = 0: initial)
def okP (s b l p D N : ℕ) (t : ℕ) (σ σ' : SP s N) : Prop :=
  if t = 0 then pu σ' = 0 ∧ pv σ' = 0
  else σ'.1 = σ.1 ∧ σ'.2.1 = σ.2.1 ∧ pcL σ' = pcL σ ∧ pcR σ' = pcR σ ∧
    (if row p b (pk σ) ≤ t - 1 ∧ t - 1 < row p b (pk σ + 1) then
      |pu σ' - pu σ| = 1 ∧ |pv σ' - pv σ| = 1 ∧ (pk σ % 2 = 0 → |pu σ' - pv σ' - pD σ| ≤ D)
    else pu σ' = pu σ ∧ pv σ' = pv σ)

def PLab {s N : ℕ} (p b : ℕ) (L R : ℕ → Fin 3 → Bool) (t : ℕ) (σ' : SP s N) : Prop :=
  row p b (pk σ') ≤ t ∧ t ≤ row p b (pk σ' + 1) →
    L t (col (cv (pcL σ') + pu σ')) = true ∧ R t (col (cv (pcR σ') + pv σ')) = true

def PReach (s b l p D N : ℕ) (L R : ℕ → Fin 3 → Bool) (y : ℕ) (σ : SP s N) : Prop :=
  ∃ π : ℕ → SP s N, π (y+1) = σ ∧ ∀ i ≤ y, okP s b l p D N i (π i) (π (i+1)) ∧ PLab p b L R i (π (i+1))

def diffok {s N : ℕ} (b l : ℕ) (σ : SX s N) (k : ℕ) : Prop :=
  (xd σ k - (cv (xc σ (k+1)) - cv (xc σ k))) % 3 = 0 ∧ (xd σ k - hgt b l k) % 2 = 0 ∧ |xd σ k| ≤ hgt b l k

-- transition t of X enters column t (t = 0: initial, t = D+1: final check)
def okX (s b l p D N : ℕ) (t : ℕ) (σ σ' : SX s N) : Prop :=
  if t = 0 then ∀ k < 2*s+1, xD σ' k = 0 ∧ xd0 σ' k = xd σ' k ∧ xb0 σ' k = xc σ' k ∧ diffok b l σ' k
  else if t ≤ D then (∀ r < 2*s+2, xc σ' r ≠ xc σ r) ∧ ∀ k < 2*s+1, xd0 σ' k = xd0 σ k ∧ xb0 σ' k = xb0 σ k ∧
      (k % 2 = 0 → |xD σ' k - xD σ k| = 1 ∧ (xD σ' k - xD σ k - (cv (xc σ' k) - cv (xc σ k))) % 3 = 0) ∧
      (active p b k t → diffok b l σ' k ∧ (active p b k (t-1) → |xd σ' k - xd σ k| ≤ 2))
  else True

def XLab (s b l p D N : ℕ) (B T L R : ℕ → Fin 3 → Bool) (t : ℕ) (σ σ' : SX s N) : Prop :=
  if t ≤ D then B t (xc σ' 0) = true ∧ T t (xc σ' (2*s+1)) = true
  else ∀ k < 2*s+1, PReach s b l p D N L R (row p b (k+1)) (pst σ k)

def meshOK (p b : ℕ) (x y : ℕ) : Prop := x % p ≤ b ∨ y % p ≤ b

def Good (s b l p D : ℕ) (B T L R : ℕ → Fin 3 → Bool) (f : ℕ → ℕ → Fin 3) : Prop :=
  (∀ x ≤ D, ∀ y ≤ D, meshOK p b x y →
    (x < D → meshOK p b (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → meshOK p b x (y+1) → f x y ≠ f x (y+1))) ∧
  ∀ j ≤ D, B j (f j 0) = true ∧ T j (f j D) = true ∧ L j (f 0 j) = true ∧ R j (f D j) = true

def m4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)

-- the min-of-boundary-terms extension of a height function to a W x H rectangle
def rectF (W H : ℕ) (eL eR : Bool) (bot top lef rig : ℕ → ℤ) (u v : ℕ) : ℤ :=
  m4 (bot u + v) (top u + ((H : ℤ) - v)) (if eL then lef v + u else bot u + v)
    (if eR then rig v + ((W : ℤ) - u) else bot u + v)

theorem m4_step (a b c d a' b' c' d' : ℤ) (ha : a' = a + 1 ∨ a' = a - 1) (hb : b' = b + 1 ∨ b' = b - 1)
    (hc : c' = c + 1 ∨ c' = c - 1) (hd : d' = d + 1 ∨ d' = d - 1)
    (h1 : (a - b) % 2 = 0) (h2 : (a - c) % 2 = 0) (h3 : (a - d) % 2 = 0) :
    |m4 a' b' c' d' - m4 a b c d| = 1 := by
  unfold m4
  rw [abs_eq (by norm_num)]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> omega

theorem ab1 (x : ℤ) (h : |x| = 1) : x = 1 ∨ x = -1 := (abs_eq (by norm_num)).1 h

theorem wl (w : ℕ → ℤ) (n : ℕ) (hw : ∀ i < n, |w (i+1) - w i| = 1) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    -((j:ℤ) - i) ≤ w j - w i ∧ w j - w i ≤ (j:ℤ) - i ∧ (w j - w i - ((j:ℤ) - i)) % 2 = 0 := by
  have := walk_lip w 0 n (fun k _ hk => hw k (by omega)) i j (by omega) hij (by omega)
  rw [abs_le] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem rect_ext (W H : ℕ) (eL eR : Bool) (bot top lef rig : ℕ → ℤ)
    (hbot : ∀ u < W, |bot (u+1) - bot u| = 1) (htop : ∀ u < W, |top (u+1) - top u| = 1)
    (hlef : eL = true → ∀ v < H, |lef (v+1) - lef v| = 1)
    (hrig : eR = true → ∀ v < H, |rig (v+1) - rig v| = 1)
    (hTB : ∀ u ≤ W, |top u - bot u| ≤ H ∧ (top u - bot u - H) % 2 = 0)
    (hL0 : eL = true → lef 0 = bot 0 ∧ lef H = top 0)
    (hR0 : eR = true → rig 0 = bot W ∧ rig H = top W)
    (hLR : eL = true → eR = true → ∀ v ≤ H, |lef v - rig v| ≤ W) :
    (∀ u < W, ∀ v ≤ H, |rectF W H eL eR bot top lef rig (u+1) v - rectF W H eL eR bot top lef rig u v| = 1) ∧
    (∀ u ≤ W, ∀ v < H, |rectF W H eL eR bot top lef rig u (v+1) - rectF W H eL eR bot top lef rig u v| = 1) ∧
    (∀ u ≤ W, rectF W H eL eR bot top lef rig u 0 = bot u ∧ rectF W H eL eR bot top lef rig u H = top u) ∧
    (eL = true → ∀ v ≤ H, rectF W H eL eR bot top lef rig 0 v = lef v) ∧
    (eR = true → ∀ v ≤ H, rectF W H eL eR bot top lef rig W v = rig v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    have b1 := ab1 _ (hbot u hu)
    have t1 := ab1 _ (htop u hu)
    have tb := (hTB u (by omega)).2
    have bp := (wl bot W hbot 0 u (by omega) (by omega)).2.2
    have bW := (wl bot W hbot 0 W (by omega) (by omega)).2.2
    have lp : eL = true → (lef v - lef 0 - v) % 2 = 0 ∧ lef 0 = bot 0 :=
      fun h => ⟨(wl lef H (hlef h) 0 v (by omega) hv).2.2, (hL0 h).1⟩
    have rp : eR = true → (rig v - rig 0 - v) % 2 = 0 ∧ rig 0 = bot W :=
      fun h => ⟨(wl rig H (hrig h) 0 v (by omega) hv).2.2, (hR0 h).1⟩
    unfold rectF
    apply m4_step <;> cases eL <;> cases eR <;>
      simp only [↓reduceIte, Bool.false_eq_true, false_implies, forall_const] at lp rp ⊢ <;>
      push_cast <;> omega
  · intro u hu v hv
    have tb := (hTB u hu).2
    have bp := (wl bot W hbot 0 u (by omega) hu).2.2
    have bW := (wl bot W hbot 0 W (by omega) (by omega)).2.2
    have lp : eL = true → (lef v - lef 0 - v) % 2 = 0 ∧ lef 0 = bot 0 ∧
        (lef (v+1) - lef v = 1 ∨ lef (v+1) - lef v = -1) :=
      fun h => ⟨(wl lef H (hlef h) 0 v (by omega) (by omega)).2.2, (hL0 h).1, ab1 _ (hlef h v hv)⟩
    have rp : eR = true → (rig v - rig 0 - v) % 2 = 0 ∧ rig 0 = bot W ∧
        (rig (v+1) - rig v = 1 ∨ rig (v+1) - rig v = -1) :=
      fun h => ⟨(wl rig H (hrig h) 0 v (by omega) (by omega)).2.2, (hR0 h).1, ab1 _ (hrig h v hv)⟩
    unfold rectF
    apply m4_step <;> cases eL <;> cases eR <;>
      simp only [↓reduceIte, Bool.false_eq_true, false_implies, forall_const] at lp rp ⊢ <;>
      push_cast <;> omega
  · intro u hu
    have tb := hTB u hu
    rw [abs_le] at tb
    have b0 := wl bot W hbot 0 u (by omega) hu
    have bW := wl bot W hbot u W hu le_rfl
    have t0 := wl top W htop 0 u (by omega) hu
    have tW := wl top W htop u W hu le_rfl
    have lp : eL = true → lef 0 = bot 0 ∧ lef H = top 0 := hL0
    have rp : eR = true → rig 0 = bot W ∧ rig H = top W := hR0
    unfold rectF m4
    constructor <;> cases eL <;> cases eR <;>
      simp only [↓reduceIte, Bool.false_eq_true, false_implies, forall_const] at lp rp ⊢ <;>
      push_cast at * <;> omega
  · intro hL v hv
    have l0 := wl lef H (hlef hL) 0 v (by omega) hv
    have lH := wl lef H (hlef hL) v H hv le_rfl
    have e := hL0 hL
    have rp : eR = true → |lef v - rig v| ≤ W := fun h => hLR hL h v hv
    subst hL
    unfold rectF m4
    cases eR <;>
      simp only [↓reduceIte, Bool.false_eq_true, false_implies, forall_const] at rp ⊢
    · push_cast at *; omega
    · rw [abs_le] at rp; push_cast at *; omega
  · intro hR v hv
    have r0 := wl rig H (hrig hR) 0 v (by omega) hv
    have rH := wl rig H (hrig hR) v H hv le_rfl
    have e := hR0 hR
    have lp : eL = true → |lef v - rig v| ≤ W := fun h => hLR h hR v hv
    subst hR
    unfold rectF m4
    cases eL <;>
      simp only [↓reduceIte, Bool.false_eq_true, false_implies, forall_const] at lp ⊢
    · push_cast at *; omega
    · rw [abs_le] at lp; push_cast at *; omega



theorem zv_ze (N : ℕ) (z : ℤ) (h : |z| ≤ N) : zv N (ze N z) = z := by
  rw [abs_le] at h
  simp only [zv, ze]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul_add_mod_p (j u p : ℕ) (h : u < p) : (j*p+u) % p = u ∧ (j*p+u) / p = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem row_even (p b i : ℕ) : row p b (2*i) = i*p := by
  simp only [row]; rw [show 2*i/2 = i by omega, show 2*i%2 = 0 by omega]; simp
theorem row_odd (p b i : ℕ) : row p b (2*i+1) = i*p+b := by
  simp only [row]; rw [show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]; simp
theorem row_odd1 (p b i : ℕ) : row p b (2*i+1+1) = i*p+p := by
  simp only [row]; rw [show (2*i+1+1)/2 = i+1 by omega, show (2*i+1+1)%2 = 0 by omega]; ring
theorem hgt_even (b l i : ℕ) : hgt b l (2*i) = b := by
  simp only [hgt]; rw [if_pos (by omega)]
theorem hgt_odd (b l i : ℕ) : hgt b l (2*i+1) = l := by
  simp only [hgt]; rw [if_neg (by omega)]

theorem row_mesh {s b l p D r : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hr : r < 2*s+2) : row p b r % p ≤ b ∧ row p b r ≤ D := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' r
  · rw [row_even]
    have h2 := Nat.mul_le_mul_right p (show i ≤ s by omega)
    have h3 := (mul_add_mod_p i 0 p (by omega)).1
    rw [Nat.add_zero] at h3
    omega
  · rw [row_odd]
    have h2 := Nat.mul_le_mul_right p (show i ≤ s by omega)
    have h3 := (mul_add_mod_p i b p (by omega)).1
    omega

theorem div_le_s {s b l p D x : ℕ} (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b) (hx : x ≤ D) :
    x / p ≤ s := by
  by_contra h
  have h2 := Nat.mul_le_mul_right p (show s + 1 ≤ x / p by omega)
  have h3 := Nat.div_add_mod' x p
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem p_le_D {s b l p D : ℕ} (hs : 0 < s) (hp : p = b + l) (hD : D = s*p+b) : p ≤ D := by
  have := Nat.le_mul_of_pos_left p hs
  omega

def BandOK (s b p D : ℕ) (f : ℕ → ℕ → Fin 3) (hB : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ i ≤ s, (∀ u ≤ D, ∀ v ≤ b, col (hB i u v) = f u (i*p+v)) ∧
    (∀ u < D, ∀ v ≤ b, |hB i (u+1) v - hB i u v| = 1) ∧ (∀ u ≤ D, ∀ v < b, |hB i u (v+1) - hB i u v| = 1)

def GapOK (s b l p : ℕ) (f : ℕ → ℕ → Fin 3) (hG : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ i < s, ∀ j ≤ s, (∀ u ≤ b, ∀ v ≤ l, col (hG i j u v) = f (j*p+u) (i*p+b+v)) ∧
    (∀ u < b, ∀ v ≤ l, |hG i j (u+1) v - hG i j u v| = 1) ∧
    (∀ u ≤ b, ∀ v < l, |hG i j u (v+1) - hG i j u v| = 1)

theorem band_exists {s b l p D : ℕ} {B T L R : ℕ → Fin 3 → Bool} {f : ℕ → ℕ → Fin 3}
    (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s * p + b) (hf : Good s b l p D B T L R f) :
    ∃ hB, BandOK s b p D f hB := by
  have : ∀ i, ∃ h : ℕ → ℕ → ℤ, i ≤ s → ((∀ u ≤ D, ∀ v ≤ b, col (h u v) = f u (i*p+v)) ∧
      (∀ u < D, ∀ v ≤ b, |h (u+1) v - h u v| = 1) ∧ (∀ u ≤ D, ∀ v < b, |h u (v+1) - h u v| = 1)) := by
    intro i
    by_cases hi : i ≤ s
    · have h2 := Nat.mul_le_mul_right p hi
      have hx : ∀ u < D, ∀ v ≤ b, f u (i*p+v) ≠ f (u+1) (i*p+v) := by
        intro u hu v hv
        have hm := (mul_add_mod_p i v p (by omega)).1
        exact (hf.1 u (by omega) (i*p+v) (by omega) (Or.inr (by omega))).1 hu (Or.inr (by omega))
      have hy : ∀ u ≤ D, ∀ v < b, f u (i*p+v) ≠ f u (i*p+v+1) := by
        intro u hu v hv
        have hm : (i*p+v+1) % p = v+1 := by
          rw [Nat.add_assoc]; exact (mul_add_mod_p i (v+1) p (by omega)).1
        have hm' := (mul_add_mod_p i v p (by omega)).1
        exact (hf.1 u hu (i*p+v) (by omega) (Or.inr (by omega))).2 (by omega) (Or.inr (by omega))
      obtain ⟨h, h1, h2', h3⟩ := lift_rect D b (fun u v => f u (i*p+v)) hx hy
      exact ⟨h, fun _ => ⟨h1, h2', h3⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hi⟩
  choose hB hB' using this
  exact ⟨hB, hB'⟩

theorem gap_exists {s b l p D : ℕ} {B T L R : ℕ → Fin 3 → Bool} {f : ℕ → ℕ → Fin 3}
    (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s * p + b) (hf : Good s b l p D B T L R f) :
    ∃ hG, GapOK s b l p f hG := by
  have : ∀ i j, ∃ h : ℕ → ℕ → ℤ, i < s → j ≤ s →
      ((∀ u ≤ b, ∀ v ≤ l, col (h u v) = f (j*p+u) (i*p+b+v)) ∧
      (∀ u < b, ∀ v ≤ l, |h (u+1) v - h u v| = 1) ∧ (∀ u ≤ b, ∀ v < l, |h u (v+1) - h u v| = 1)) := by
    intro i j
    by_cases hi : i < s ∧ j ≤ s
    · have h2 := Nat.mul_le_mul_right p hi.2
      have h4 := Nat.mul_le_mul_right p (show i + 1 ≤ s by omega)
      rw [Nat.add_mul, Nat.one_mul] at h4
      have hx : ∀ u < b, ∀ v ≤ l, f (j*p+u) (i*p+b+v) ≠ f (j*p+u+1) (i*p+b+v) := by
        intro u hu v hv
        have hm := (mul_add_mod_p j u p (by omega)).1
        have hm' : (j*p+u+1) % p = u+1 := by
          rw [Nat.add_assoc]; exact (mul_add_mod_p j (u+1) p (by omega)).1
        exact (hf.1 (j*p+u) (by omega) (i*p+b+v) (by omega) (Or.inl (by omega))).1 (by omega)
          (Or.inl (by omega))
      have hy : ∀ u ≤ b, ∀ v < l, f (j*p+u) (i*p+b+v) ≠ f (j*p+u) (i*p+b+v+1) := by
        intro u hu v hv
        have hm := (mul_add_mod_p j u p (by omega)).1
        exact (hf.1 (j*p+u) (by omega) (i*p+b+v) (by omega) (Or.inl (by omega))).2 (by omega)
          (Or.inl (by omega))
      obtain ⟨h, h1, h2', h3⟩ := lift_rect b l (fun u v => f (j*p+u) (i*p+b+v)) hx hy
      exact ⟨h, fun _ _ => ⟨h1, h2', h3⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose hG hG' using this
  exact ⟨hG, fun i hi j hj => hG' i j hi hj⟩

def Hd (p b l : ℕ) (hB : ℕ → ℕ → ℕ → ℤ) (hG : ℕ → ℕ → ℕ → ℕ → ℤ) (k x : ℕ) : ℤ :=
  if k % 2 = 0 then hB (k/2) x b - hB (k/2) x 0
  else if x % p ≤ b then hG (k/2) (x/p) (x%p) l - hG (k/2) (x/p) (x%p) 0 else 0

def HDel (hB : ℕ → ℕ → ℕ → ℤ) (k x : ℕ) : ℤ := if k % 2 = 0 then hB (k/2) x 0 - hB (k/2) 0 0 else 0

theorem Hd_even (p b l : ℕ) (hB : ℕ → ℕ → ℕ → ℤ) (hG : ℕ → ℕ → ℕ → ℕ → ℤ) (i x : ℕ) :
    Hd p b l hB hG (2*i) x = hB i x b - hB i x 0 := by
  simp only [Hd]; rw [if_pos (by omega), show 2*i/2 = i by omega]
theorem Hd_odd (p b l : ℕ) (hB : ℕ → ℕ → ℕ → ℤ) (hG : ℕ → ℕ → ℕ → ℕ → ℤ) (i x : ℕ) :
    Hd p b l hB hG (2*i+1) x =
      if x % p ≤ b then hG i (x/p) (x%p) l - hG i (x/p) (x%p) 0 else 0 := by
  simp only [Hd]; rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
theorem HDel_even (hB : ℕ → ℕ → ℕ → ℤ) (i x : ℕ) : HDel hB (2*i) x = hB i x 0 - hB i 0 0 := by
  simp only [HDel]; rw [if_pos (by omega), show 2*i/2 = i by omega]
theorem HDel_odd (hB : ℕ → ℕ → ℕ → ℤ) (i x : ℕ) : HDel hB (2*i+1) x = 0 := by
  simp only [HDel]; rw [if_neg (by omega)]
theorem HDel_zero (hB : ℕ → ℕ → ℕ → ℤ) (k : ℕ) : HDel hB k 0 = 0 := by
  simp only [HDel]; split_ifs <;> simp

theorem diff_mod3 (z1 z0 : ℤ) (c1 c0 : Fin 3) (h1 : col z1 = c1) (h0 : col z0 = c0) :
    (z1 - z0 - (cv c1 - cv c0)) % 3 = 0 := by
  subst h1 h0; have := cv_col z1; have := cv_col z0; omega

theorem Hd_core {s b l p D : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (k x : ℕ) (hk : k < 2*s+1) (hx : x ≤ D)
    (ha : active p b k x) :
    (Hd p b l hB hG k x - (cv (f x (row p b (k+1))) - cv (f x (row p b k)))) % 3 = 0 ∧
    (Hd p b l hB hG k x - hgt b l k) % 2 = 0 ∧ |Hd p b l hB hG k x| ≤ hgt b l k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨h1, h2, h3⟩ := hBo i (by omega)
    rw [Hd_even, hgt_even, row_even, row_odd]
    have w := walk_lip (hB i x) 0 b (fun v _ hv => h3 x hx v (by omega)) 0 b le_rfl (by omega)
      (by omega)
    push_cast at w
    have c0 := h1 x hx 0 (by omega)
    rw [Nat.add_zero] at c0
    refine ⟨diff_mod3 _ _ _ _ (h1 x hx b le_rfl) c0, by omega, by simpa using w.1⟩
  · have ha' : x % p ≤ b := ha.resolve_left (by omega)
    have hj := div_le_s hl hp hD hx
    obtain ⟨h1, h2, h3⟩ := hGo i (by omega) (x/p) hj
    rw [Hd_odd, if_pos ha', hgt_odd, row_odd1, row_odd]
    have w := walk_lip (hG i (x/p) (x%p)) 0 l (fun v _ hv => h3 (x%p) ha' v (by omega)) 0 l le_rfl
      (by omega) (by omega)
    push_cast at w
    have c1 : col (hG i (x/p) (x%p) l) = f x (i*p+p) := by
      rw [h1 _ ha' _ le_rfl, Nat.div_add_mod']; congr 1; omega
    have c0 : col (hG i (x/p) (x%p) 0) = f x (i*p+b) := by
      rw [h1 _ ha' _ (by omega), Nat.div_add_mod']; rfl
    refine ⟨diff_mod3 _ _ _ _ c1 c0, by omega, by simpa using w.1⟩

theorem Hd_bound {s b l p D N : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hs : 0 < s) (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hN : N = D + 1)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (k x : ℕ) (hk : k < 2*s+1) (hx : x ≤ D) :
    |Hd p b l hB hG k x| ≤ N := by
  have hpD := p_le_D hs hp hD
  by_cases ha : active p b k x
  · have := (Hd_core hl hp hD hBo hGo k x hk hx ha).2.2
    have h2 : (hgt b l k : ℤ) ≤ N := by
      unfold hgt; split_ifs <;> push_cast <;> omega
    exact this.trans h2
  · simp only [active, not_or] at ha
    simp only [Hd]; rw [if_neg ha.1, if_neg (by omega)]; simp

theorem HDel_bound {s b p D N : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    (hN : N = D + 1) (hBo : BandOK s b p D f hB) (k x : ℕ) (hk : k < 2*s+1) (hx : x ≤ D) :
    |HDel hB k x| ≤ N := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨h1, h2, h3⟩ := hBo i (by omega)
    rw [HDel_even]
    have w := walk_lip (fun u => hB i u 0) 0 D (fun u _ hu => h2 u (by omega) 0 (by omega)) 0 x
      le_rfl (by omega) (by omega)
    push_cast at w
    have := w.1
    rw [abs_le] at this ⊢
    constructor <;> omega
  · rw [HDel_odd]; simp

theorem Hd_step {s b l p D : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (k x : ℕ) (hk : k < 2*s+1)
    (hx : x + 1 ≤ D) (ha1 : active p b k (x+1)) (ha0 : active p b k x) :
    |Hd p b l hB hG k (x+1) - Hd p b l hB hG k x| ≤ 2 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨h1, h2, h3⟩ := hBo i (by omega)
    rw [Hd_even, Hd_even]
    have e1 := h2 x (by omega) b le_rfl
    have e2 := h2 x (by omega) 0 (by omega)
    rw [abs_eq (by norm_num)] at e1 e2
    rw [abs_le]; constructor <;> omega
  · have ha1' : (x+1) % p ≤ b := ha1.resolve_left (by omega)
    have ha0' : x % p ≤ b := ha0.resolve_left (by omega)
    have hd := Nat.div_add_mod' x p
    have hq : (x+1) % p = x%p + 1 ∧ (x+1)/p = x/p := by
      have := mul_add_mod_p (x/p) (x%p+1) p (by omega)
      rw [show x/p*p + (x%p+1) = x+1 by omega] at this
      exact this
    rw [Hd_odd, Hd_odd, if_pos ha1', if_pos ha0', hq.1, hq.2]
    have hj := div_le_s hl hp hD (show x ≤ D by omega)
    obtain ⟨h1, h2, h3⟩ := hGo i (by omega) (x/p) hj
    have e1 := h2 (x%p) (by omega) l le_rfl
    have e2 := h2 (x%p) (by omega) 0 (by omega)
    rw [abs_eq (by norm_num)] at e1 e2
    rw [abs_le]; constructor <;> omega

theorem HDel_step {s b p D : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    (hBo : BandOK s b p D f hB) (i x : ℕ) (hi : i ≤ s) (hx : x + 1 ≤ D) :
    |HDel hB (2*i) (x+1) - HDel hB (2*i) x| = 1 ∧
    (HDel hB (2*i) (x+1) - HDel hB (2*i) x - (cv (f (x+1) (row p b (2*i))) - cv (f x (row p b (2*i))))) % 3 = 0 := by
  obtain ⟨h1, h2, h3⟩ := hBo i hi
  rw [HDel_even, HDel_even, row_even]
  have e := h2 x (by omega) 0 (by omega)
  have c1 := h1 (x+1) hx 0 (by omega)
  have c0 := h1 x (by omega) 0 (by omega)
  simp only [Nat.add_zero] at c1 c0
  have m := diff_mod3 _ _ _ _ c1 c0
  constructor
  · rw [show hB i (x+1) 0 - hB i 0 0 - (hB i x 0 - hB i 0 0) = hB i (x+1) 0 - hB i x 0 by ring]
    exact e
  · omega

def mkX (s N p b l : ℕ) (f : ℕ → ℕ → Fin 3) (hB : ℕ → ℕ → ℕ → ℤ) (hG : ℕ → ℕ → ℕ → ℕ → ℤ)
    (x : ℕ) : SX s N :=
  (fun r => f x (row p b r.val), fun k => (ze N (Hd p b l hB hG k.val x), ze N (Hd p b l hB hG k.val 0),
    f 0 (row p b k.val), ze N (HDel hB k.val x)))

theorem xc_mkX {s N p b l : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} {x r : ℕ} (hr : r < 2*s+2) :
    xc (mkX s N p b l f hB hG x) r = f x (row p b r) := by
  simp [xc, mkX, hr]

theorem xp_mkX {s N p b l : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} {x k : ℕ} (hk : k < 2*s+1) :
    xp (mkX s N p b l f hB hG x) k = (ze N (Hd p b l hB hG k x), ze N (Hd p b l hB hG k 0),
      f 0 (row p b k), ze N (HDel hB k x)) := by
  simp [xp, mkX, hk]

theorem diffok_mkX {s b l p D N : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hs : 0 < s) (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hN : N = D + 1)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (k x : ℕ) (hk : k < 2*s+1) (hx : x ≤ D)
    (ha : active p b k x) : diffok b l (mkX s N p b l f hB hG x) k := by
  unfold diffok
  rw [xd, xp_mkX hk, xc_mkX (by omega), xc_mkX (by omega)]
  dsimp only
  rw [zv_ze _ _ (Hd_bound hs hl hp hD hN hBo hGo k x hk hx)]
  exact Hd_core hl hp hD hBo hGo k x hk hx ha

theorem X0 {s b l p D N : ℕ} {f : ℕ → ℕ → Fin 3} {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hs : 0 < s) (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (hN : N = D + 1)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (σ : SX s N) :
    okX s b l p D N 0 σ (mkX s N p b l f hB hG 0) := by
  unfold okX
  rw [if_pos rfl]
  intro k hk
  refine ⟨?_, ?_, ?_, diffok_mkX hs hl hp hD hN hBo hGo k 0 hk (by omega) (Or.inr (by simp))⟩
  · rw [xD, xp_mkX hk]; dsimp only; rw [HDel_zero]; exact zv_ze _ _ (by simp)
  · rw [xd0, xd, xp_mkX hk]
  · rw [xb0, xp_mkX hk, xc_mkX (by omega)]

theorem Xstep {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {f : ℕ → ℕ → Fin 3}
    {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s*p+b) (hN : N = D + 1) (hf : Good s b l p D B T L R f)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (x : ℕ) (hx : x + 1 ≤ D) :
    okX s b l p D N (x+1) (mkX s N p b l f hB hG x) (mkX s N p b l f hB hG (x+1)) := by
  unfold okX
  rw [if_neg (by omega), if_pos hx]
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · rw [xc_mkX hr, xc_mkX hr]
    obtain ⟨m1, m2⟩ := row_mesh hb hl hp hD hr
    exact ((hf.1 x (by omega) (row p b r) m2 (Or.inr m1)).1 (by omega) (Or.inr m1)).symm
  · refine ⟨by rw [xd0, xd0, xp_mkX hk, xp_mkX hk], by rw [xb0, xb0, xp_mkX hk, xp_mkX hk],
      fun he => ?_, fun ha => ⟨diffok_mkX hs hl hp hD hN hBo hGo k (x+1) hk hx ha, fun ha0 => ?_⟩⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = 2*i := ⟨k/2, by omega⟩
      rw [xD, xD, xp_mkX hk, xp_mkX hk, xc_mkX (by omega), xc_mkX (by omega)]
      dsimp only
      rw [zv_ze _ _ (HDel_bound hN hBo _ _ hk hx), zv_ze _ _ (HDel_bound hN hBo _ _ hk (by omega))]
      exact HDel_step hBo i x (by omega) hx
    · rw [Nat.add_sub_cancel] at ha0
      rw [xd, xd, xp_mkX hk, xp_mkX hk]
      dsimp only
      rw [zv_ze _ _ (Hd_bound hs hl hp hD hN hBo hGo k _ hk hx),
        zv_ze _ _ (Hd_bound hs hl hp hD hN hBo hGo k _ hk (by omega))]
      exact Hd_step hl hp hD hBo hGo k x hk hx ha ha0

theorem XLab_le {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {f : ℕ → ℕ → Fin 3}
    {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hD : D = s*p+b) (hf : Good s b l p D B T L R f)
    (t : ℕ) (ht : t ≤ D) (σ : SX s N) :
    XLab s b l p D N B T L R t σ (mkX s N p b l f hB hG t) := by
  unfold XLab
  rw [if_pos ht, xc_mkX (by omega), xc_mkX (by omega), row_odd, show row p b 0 = 0 by simp [row],
    show s*p+b = D by omega]
  exact ⟨(hf.2 t ht).1, (hf.2 t ht).2.1⟩

def mkP (s N p b l k : ℕ) (hk : k % (2*s+1) < 2*s+1) (dl : Fin (2*N+1)) (cL cR : Fin 3)
    (Lf Rf : ℕ → ℤ) (t : ℕ) : SP s N :=
  (⟨k % (2*s+1), hk⟩, dl, cL, cR, ze N (Lf (min (t - row p b k) (hgt b l k)) - Lf 0),
    ze N (Rf (min (t - row p b k) (hgt b l k)) - Rf 0))

theorem preach_of {s b l p D N : ℕ} (L R : ℕ → Fin 3 → Bool) (k : ℕ) (hk : k < 2*s+1)
    (hA : row p b (k+1) = row p b k + hgt b l k) (hH : hgt b l k ≤ D) (hN : N = D+1)
    (Lf Rf : ℕ → ℤ) (cL cR : Fin 3) (dl : Fin (2*N+1))
    (ha1 : ∀ m < hgt b l k, |Lf (m+1) - Lf m| = 1) (ha2 : ∀ m < hgt b l k, |Rf (m+1) - Rf m| = 1)
    (hcL : col (Lf 0) = cL) (hcR : col (Rf 0) = cR)
    (hL : ∀ t, row p b k ≤ t → t ≤ row p b (k+1) → L t (col (Lf (t - row p b k))) = true)
    (hR : ∀ t, row p b k ≤ t → t ≤ row p b (k+1) → R t (col (Rf (t - row p b k))) = true)
    (hc : k % 2 = 0 → ∀ m ≤ hgt b l k, |(Lf m - Lf 0) - (Rf m - Rf 0) - zv N dl| ≤ D) :
    PReach s b l p D N L R (row p b (k+1))
      (⟨k % (2*s+1), Nat.mod_lt _ (by omega)⟩, dl, cL, cR, ze N (Lf (hgt b l k) - Lf 0),
        ze N (Rf (hgt b l k) - Rf 0)) := by
  have hkm : k % (2*s+1) = k := Nat.mod_eq_of_lt hk
  have bnd : ∀ F : ℕ → ℤ, (∀ m < hgt b l k, |F (m+1) - F m| = 1) →
      ∀ m ≤ hgt b l k, |F m - F 0| ≤ N := by
    intro F hF m hm
    have w := walk_lip F 0 (hgt b l k) (fun i _ hi => hF i (by omega)) 0 m le_rfl (by omega)
      (by omega)
    push_cast at w
    have := w.1
    rw [abs_le] at this ⊢
    constructor <;> omega
  have bL := bnd Lf ha1
  have bR := bnd Rf ha2
  let S := mkP s N p b l k (Nat.mod_lt _ (by omega)) dl cL cR Lf Rf
  have hS : ∀ t, (fun n => if n = 0 then default else S (n-1)) (t+1) = S t := by
    intro t; simp
  refine ⟨fun n => if n = 0 then default else S (n-1), ?_, ?_⟩
  · rw [hS]
    simp only [S, mkP]
    rw [show min (row p b (k+1) - row p b k) (hgt b l k) = hgt b l k by omega]
  · intro t ht
    refine ⟨?_, ?_⟩
    · rcases t with _ | t
      · rw [hS]
        simp only [okP, if_true, pu, pv, S, mkP, Nat.zero_sub, Nat.zero_min, sub_self]
        exact ⟨zv_ze _ _ (by simp), zv_ze _ _ (by simp)⟩
      · rw [hS, hS]
        simp only [okP, Nat.add_one_ne_zero, if_false, pk, pu, pv, pD, pcL, pcR, S, mkP, hkm,
          Nat.add_sub_cancel]
        refine ⟨trivial, trivial, trivial, trivial, ?_⟩
        split_ifs with hc1
        · rw [show min (t + 1 - row p b k) (hgt b l k) = t - row p b k + 1 by omega,
            show min (t - row p b k) (hgt b l k) = t - row p b k by omega]
          rw [zv_ze _ _ (bL _ (by omega)), zv_ze _ _ (bL _ (by omega)), zv_ze _ _ (bR _ (by omega)),
            zv_ze _ _ (bR _ (by omega))]
          refine ⟨?_, ?_, fun he => hc he _ (by omega)⟩
          · rw [show Lf (t - row p b k + 1) - Lf 0 - (Lf (t - row p b k) - Lf 0) =
              Lf (t - row p b k + 1) - Lf (t - row p b k) by ring]
            exact ha1 _ (by omega)
          · rw [show Rf (t - row p b k + 1) - Rf 0 - (Rf (t - row p b k) - Rf 0) =
              Rf (t - row p b k + 1) - Rf (t - row p b k) by ring]
            exact ha2 _ (by omega)
        · rw [show min (t + 1 - row p b k) (hgt b l k) = 0 by omega,
            show min (t - row p b k) (hgt b l k) = 0 by omega]
          exact ⟨rfl, rfl⟩
    · rw [hS]
      simp only [PLab, pk, pu, pv, pcL, pcR, S, mkP, hkm]
      intro ⟨h1, h2⟩
      rw [show min (t - row p b k) (hgt b l k) = t - row p b k by omega]
      rw [zv_ze _ _ (bL _ (by omega)), zv_ze _ _ (bR _ (by omega)), col_add_cv cL _ _ hcL,
        col_add_cv cR _ _ hcR, add_sub_cancel, add_sub_cancel]
      exact ⟨hL t h1 h2, hR t h1 h2⟩

theorem XLab_end {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {f : ℕ → ℕ → Fin 3}
    {hB : ℕ → ℕ → ℕ → ℤ}
    {hG : ℕ → ℕ → ℕ → ℕ → ℤ} (hs : 0 < s) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s*p+b) (hN : N = D + 1) (hf : Good s b l p D B T L R f)
    (hBo : BandOK s b p D f hB) (hGo : GapOK s b l p f hG) (σ : SX s N) :
    XLab s b l p D N B T L R (D+1) (mkX s N p b l f hB hG D) σ := by
  unfold XLab
  rw [if_neg (by omega)]
  intro k hk
  unfold pst
  rw [xp_mkX hk, xc_mkX (by omega)]
  dsimp only
  have hpD := p_le_D hs hp hD
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨h1, h2, h3⟩ := hBo i (by omega)
    have hip := Nat.mul_le_mul_right p (show i ≤ s by omega)
    rw [Hd_even, Hd_even]
    have hA : row p b (2*i+1) = row p b (2*i) + hgt b l (2*i) := by
      rw [row_odd, row_even, hgt_even]
    have P := preach_of (s := s) L R (2*i) hk hA (by rw [hgt_even]; omega) hN (hB i 0) (hB i D)
      (f 0 (row p b (2*i))) (f D (row p b (2*i))) (ze N (HDel hB (2*i) D))
      (fun m hm => h3 0 (by omega) m (by rw [hgt_even] at hm; exact hm))
      (fun m hm => h3 D le_rfl m (by rw [hgt_even] at hm; exact hm))
      (by rw [row_even, h1 0 (by omega) 0 (by omega), Nat.add_zero])
      (by rw [row_even, h1 D le_rfl 0 (by omega), Nat.add_zero])
      (by
        intro t ht1 ht2
        rw [row_even] at ht1 ⊢
        rw [row_odd] at ht2
        rw [h1 0 (by omega) _ (by omega), show i*p + (t - i*p) = t by omega]
        exact (hf.2 t (by omega)).2.2.1)
      (by
        intro t ht1 ht2
        rw [row_even] at ht1 ⊢
        rw [row_odd] at ht2
        rw [h1 D le_rfl _ (by omega), show i*p + (t - i*p) = t by omega]
        exact (hf.2 t (by omega)).2.2.2)
      (by
        intro _ m hm
        rw [hgt_even] at hm
        rw [zv_ze _ _ (HDel_bound hN hBo _ _ hk le_rfl), HDel_even]
        have w := walk_lip (fun u => hB i u m) 0 D (fun u _ hu => h2 u (by omega) m hm) 0 D
          le_rfl (by omega) (by omega)
        push_cast at w
        rw [show hB i 0 m - hB i 0 0 - (hB i D m - hB i D 0) - (hB i D 0 - hB i 0 0) =
          -(hB i D m - hB i 0 m) by ring, abs_neg]
        simpa using w.1)
    rw [hgt_even] at P
    exact P
  · have hi : i < s := by omega
    have hip := Nat.mul_le_mul_right p (show i + 1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at hip
    have hDm : D % p = b ∧ D / p = s := by rw [hD]; exact mul_add_mod_p s b p (by omega)
    rw [Hd_odd, Hd_odd, if_pos (by simp), if_pos (by omega), hDm.1, hDm.2, Nat.zero_div,
      Nat.zero_mod]
    obtain ⟨h1, h2, h3⟩ := hGo i hi 0 (by omega)
    obtain ⟨h1', h2', h3'⟩ := hGo i hi s le_rfl
    have hA : row p b (2*i+1+1) = row p b (2*i+1) + hgt b l (2*i+1) := by
      rw [row_odd, row_odd1, hgt_odd]; omega
    have P := preach_of (s := s) L R (2*i+1) hk hA (by rw [hgt_odd]; omega) hN (hG i 0 0)
      (hG i s b)
      (f 0 (row p b (2*i+1))) (f D (row p b (2*i+1))) (ze N (HDel hB (2*i+1) D))
      (fun m hm => h3 0 (by omega) m (by rw [hgt_odd] at hm; exact hm))
      (fun m hm => h3' b le_rfl m (by rw [hgt_odd] at hm; exact hm))
      (by rw [row_odd, h1 0 (by omega) 0 (by omega)]; simp)
      (by rw [row_odd, h1' b le_rfl 0 (by omega), ← hD, Nat.add_zero])
      (by
        intro t ht1 ht2
        rw [row_odd] at ht1 ⊢
        rw [row_odd1] at ht2
        rw [h1 0 (by omega) _ (by omega), show i*p + b + (t - (i*p+b)) = t by omega]
        simpa using (hf.2 t (by omega)).2.2.1)
      (by
        intro t ht1 ht2
        rw [row_odd] at ht1 ⊢
        rw [row_odd1] at ht2
        rw [h1' b le_rfl _ (by omega), show i*p + b + (t - (i*p+b)) = t by omega, ← hD]
        exact (hf.2 t (by omega)).2.2.2)
      (fun he => absurd he (by omega))
    rw [hgt_odd] at P
    exact P


theorem charac_fwd (s b l p D N : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s * p + b) (hN : N = D + 1) (B T L R : ℕ → Fin 3 → Bool) (f : ℕ → ℕ → Fin 3)
    (hf : Good s b l p D B T L R f) :
    ∃ ρ : ℕ → SX s N, ∀ i ≤ D+1, okX s b l p D N i (ρ i) (ρ (i+1)) ∧ XLab s b l p D N B T L R i (ρ i) (ρ (i+1)) := by
  obtain ⟨hB, hBo⟩ := band_exists hl hp hD hf
  obtain ⟨hG, hGo⟩ := gap_exists hl hp hD hf
  have hρ : ∀ t, (fun n => if n = 0 then default else mkX s N p b l f hB hG (n-1)) (t+1) =
      mkX s N p b l f hB hG t := by
    intro t; simp
  refine ⟨fun n => if n = 0 then default else mkX s N p b l f hB hG (n-1), ?_⟩
  intro i hi
  rw [hρ]
  rcases i with _ | x
  · exact ⟨X0 hs hl hp hD hN hBo hGo _, XLab_le hD hf 0 (by omega) _⟩
  · rw [hρ]
    by_cases hx : x + 1 ≤ D
    · exact ⟨Xstep hs hb hl hp hD hN hf hBo hGo x hx, XLab_le hD hf (x+1) hx _⟩
    · obtain rfl : x = D := by omega
      refine ⟨?_, XLab_end hs hl hp hD hN hf hBo hGo _⟩
      unfold okX
      rw [if_neg (by omega), if_neg (by omega)]
      trivial

-- BWD-HELPERS
def XOK (s b l p D N : ℕ) (B T L R : ℕ → Fin 3 → Bool) (ρ : ℕ → SX s N) : Prop :=
  ∀ i ≤ D+1, okX s b l p D N i (ρ i) (ρ (i+1)) ∧ XLab s b l p D N B T L R i (ρ i) (ρ (i+1))

section bwd
variable {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {ρ : ℕ → SX s N}

theorem xok_init (h : XOK s b l p D N B T L R ρ) : ∀ k < 2*s+1,
    xD (ρ 1) k = 0 ∧ xd0 (ρ 1) k = xd (ρ 1) k ∧ xb0 (ρ 1) k = xc (ρ 1) k ∧ diffok b l (ρ 1) k := by
  have := (h 0 (by omega)).1
  simpa [okX] using this

theorem xok_step (h : XOK s b l p D N B T L R ρ) (x : ℕ) (hx : x < D) :
    (∀ r < 2*s+2, xc (ρ (x+2)) r ≠ xc (ρ (x+1)) r) ∧ ∀ k < 2*s+1,
      xd0 (ρ (x+2)) k = xd0 (ρ (x+1)) k ∧ xb0 (ρ (x+2)) k = xb0 (ρ (x+1)) k ∧
      (k % 2 = 0 → |xD (ρ (x+2)) k - xD (ρ (x+1)) k| = 1 ∧
        (xD (ρ (x+2)) k - xD (ρ (x+1)) k - (cv (xc (ρ (x+2)) k) - cv (xc (ρ (x+1)) k))) % 3 = 0) ∧
      (active p b k (x+1) → diffok b l (ρ (x+2)) k ∧ (active p b k x → |xd (ρ (x+2)) k - xd (ρ (x+1)) k| ≤ 2)) := by
  have := (h (x+1) (by omega)).1
  simp only [okX] at this
  rw [if_neg (by omega), if_pos (by omega)] at this
  simpa using this

theorem xok_lab (h : XOK s b l p D N B T L R ρ) (x : ℕ) (hx : x ≤ D) :
    B x (xc (ρ (x+1)) 0) = true ∧ T x (xc (ρ (x+1)) (2*s+1)) = true := by
  have := (h x (by omega)).2
  simp only [XLab] at this
  rw [if_pos hx] at this
  exact this

theorem xok_fin (h : XOK s b l p D N B T L R ρ) :
    ∀ k < 2*s+1, PReach s b l p D N L R (row p b (k+1)) (pst (ρ (D+1)) k) := by
  have := (h (D+1) le_rfl).2
  simp only [XLab] at this
  rw [if_neg (by omega)] at this
  exact this

theorem xok_ret (h : XOK s b l p D N B T L R ρ) : ∀ x ≤ D, ∀ k < 2*s+1,
    xd0 (ρ (x+1)) k = xd (ρ 1) k ∧ xb0 (ρ (x+1)) k = xc (ρ 1) k := by
  intro x hx k hk
  induction x with
  | zero => exact ⟨(xok_init h k hk).2.1, (xok_init h k hk).2.2.1⟩
  | succ x ih =>
    obtain ⟨_, h2⟩ := xok_step h x (by omega)
    obtain ⟨a1, a2, _⟩ := h2 k hk
    obtain ⟨b1, b2⟩ := ih (by omega)
    exact ⟨a1.trans b1, a2.trans b2⟩

end bwd

theorem okP_succ {s b l p D N : ℕ} (y : ℕ) (σ σ' : SP s N) (h : okP s b l p D N (y+1) σ σ') :
    σ'.1 = σ.1 ∧ σ'.2.1 = σ.2.1 ∧ pcL σ' = pcL σ ∧ pcR σ' = pcR σ ∧
    (if row p b (pk σ) ≤ y ∧ y < row p b (pk σ + 1) then
      |pu σ' - pu σ| = 1 ∧ |pv σ' - pv σ| = 1 ∧ (pk σ % 2 = 0 → |pu σ' - pv σ' - pD σ| ≤ D)
    else pu σ' = pu σ ∧ pv σ' = pv σ) := by
  simp only [okP, if_neg (Nat.succ_ne_zero y), Nat.add_sub_cancel] at h
  exact h

theorem preach_facts {s b l p D N : ℕ} {L R : ℕ → Fin 3 → Bool} (k : ℕ) (σ : SP s N) (hk : pk σ = k)
    (hrow : row p b k ≤ row p b (k+1)) (h : PReach s b l p D N L R (row p b (k+1)) σ) :
    ∃ U V : ℕ → ℤ, U (row p b k) = 0 ∧ V (row p b k) = 0 ∧ U (row p b (k+1)) = pu σ ∧
      V (row p b (k+1)) = pv σ ∧
      (∀ y, row p b k ≤ y → y < row p b (k+1) → |U (y+1) - U y| = 1 ∧ |V (y+1) - V y| = 1 ∧
         (k % 2 = 0 → |U (y+1) - V (y+1) - pD σ| ≤ D)) ∧
      (∀ y, row p b k ≤ y → y ≤ row p b (k+1) →
         L y (col (cv (pcL σ) + U y)) = true ∧ R y (col (cv (pcR σ) + V y)) = true) := by
  obtain ⟨π, hπe, hπ⟩ := h
  set Y := row p b (k+1) with hY
  have hconst : ∀ i ≤ Y, (π (i+1)).1 = (π 1).1 ∧ (π (i+1)).2.1 = (π 1).2.1 ∧
      pcL (π (i+1)) = pcL (π 1) ∧ pcR (π (i+1)) = pcR (π 1) := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨a1, a2, a3, a4, _⟩ := okP_succ i _ _ (hπ (i+1) hi).1
      obtain ⟨b1, b2, b3, b4⟩ := ih (by omega)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  have hfin := hconst Y le_rfl
  rw [hπe] at hfin
  have hc : ∀ i ≤ Y, pk (π (i+1)) = k ∧ pD (π (i+1)) = pD σ ∧ pcL (π (i+1)) = pcL σ ∧
      pcR (π (i+1)) = pcR σ := by
    intro i hi
    obtain ⟨a1, a2, a3, a4⟩ := hconst i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pk] at hk ⊢; rw [a1, ← hfin.1, hk]
    · simp only [pD]; rw [a2, ← hfin.2.1]
    · rw [a3, ← hfin.2.2.1]
    · rw [a4, ← hfin.2.2.2]
  refine ⟨fun y => pu (π (y+1)), fun y => pv (π (y+1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz : ∀ y ≤ row p b k, pu (π (y+1)) = 0 ∧ pv (π (y+1)) = 0 := by
      intro y hy
      induction y with
      | zero =>
        have := (hπ 0 (by omega)).1
        simpa [okP] using this
      | succ y ih =>
        have h1 := okP_succ y _ _ (hπ (y+1) (by omega)).1
        rw [(hc y (by omega)).1] at h1
        rw [if_neg (by omega)] at h1
        obtain ⟨_, _, _, _, e1, e2⟩ := h1
        obtain ⟨i1, i2⟩ := ih (by omega)
        exact ⟨e1.trans i1, e2.trans i2⟩
    exact (hz _ le_rfl).1
  · have hz : ∀ y ≤ row p b k, pu (π (y+1)) = 0 ∧ pv (π (y+1)) = 0 := by
      intro y hy
      induction y with
      | zero =>
        have := (hπ 0 (by omega)).1
        simpa [okP] using this
      | succ y ih =>
        have h1 := okP_succ y _ _ (hπ (y+1) (by omega)).1
        rw [(hc y (by omega)).1] at h1
        rw [if_neg (by omega)] at h1
        obtain ⟨_, _, _, _, e1, e2⟩ := h1
        obtain ⟨i1, i2⟩ := ih (by omega)
        exact ⟨e1.trans i1, e2.trans i2⟩
    exact (hz _ le_rfl).2
  · show pu (π (Y+1)) = pu σ
    rw [hπe]
  · show pv (π (Y+1)) = pv σ
    rw [hπe]
  · intro y hy1 hy2
    have h1 := okP_succ y _ _ (hπ (y+1) (by omega)).1
    obtain ⟨c1, c2, _, _⟩ := hc y (by omega)
    rw [c1, if_pos ⟨hy1, hy2⟩, c2] at h1
    exact h1.2.2.2.2
  · intro y hy1 hy2
    have h1 := (hπ y hy2).2
    obtain ⟨c1, _, c3, c4⟩ := hc y hy2
    simp only [PLab, c1, c3, c4] at h1
    exact h1 ⟨hy1, hy2⟩


theorem abs1b (z : ℤ) : |z| = 1 ↔ z = 1 ∨ z = -1 := abs_eq (by norm_num)

theorem cv_lt (c : Fin 3) : 0 ≤ cv c ∧ cv c ≤ 2 := by
  unfold cv; have := c.isLt; omega

theorem cv_ne {c c' : Fin 3} (h : c ≠ c') : cv c ≠ cv c' := by
  unfold cv; intro e; apply h; ext; omega

theorem row_evenb (p b i : ℕ) : row p b (2*i) = i*p := by
  simp [row]

theorem row_oddb (p b i : ℕ) : row p b (2*i+1) = i*p + b := by
  simp only [row]
  have h1 : (2*i+1)/2 = i := by omega
  have h2 : (2*i+1)%2 = 1 := by omega
  rw [h1, h2]; ring

theorem row_succ (p b l k : ℕ) (hp : p = b + l) : row p b (k+1) = row p b k + hgt b l k := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · rw [row_evenb, show 2*i+1 = 2*i+1 from rfl, row_oddb]; simp [hgt]
  · rw [show 2*i+1+1 = 2*(i+1) from by ring, row_evenb, row_oddb]
    simp [hgt]; subst hp; ring

def hbB {s N : ℕ} (ρ : ℕ → SX s N) (k x : ℕ) : ℤ := cv (xc (ρ 1) k) + xD (ρ (x+1)) k
def htB {s N : ℕ} (ρ : ℕ → SX s N) (k x : ℕ) : ℤ := hbB ρ k x + xd (ρ (x+1)) k
def hLB {s N : ℕ} (ρ : ℕ → SX s N) (U : ℕ → ℕ → ℤ) (p b k v : ℕ) : ℤ :=
  cv (xc (ρ 1) k) + U k (row p b k + v)
def hRB {s N : ℕ} (ρ : ℕ → SX s N) (V : ℕ → ℕ → ℤ) (p b D k v : ℕ) : ℤ :=
  cv (xc (ρ 1) k) + xD (ρ (D+1)) k + V k (row p b k + v)
def hbG {s N : ℕ} (ρ : ℕ → SX s N) (k x : ℕ) : ℤ := htB ρ (k-1) x
def htG {s N : ℕ} (ρ : ℕ → SX s N) (k x : ℕ) : ℤ := hbG ρ k x + xd (ρ (x+1)) k
def hLG {s N : ℕ} (ρ : ℕ → SX s N) (U : ℕ → ℕ → ℤ) (p b k v : ℕ) : ℤ := hbG ρ k 0 + U k (row p b k + v)
def hRG {s N : ℕ} (ρ : ℕ → SX s N) (V : ℕ → ℕ → ℤ) (p b D k v : ℕ) : ℤ := hbG ρ k D + V k (row p b k + v)

section bwd2
variable {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {ρ : ℕ → SX s N}

theorem hbB_facts (h : XOK s b l p D N B T L R ρ) (k : ℕ) (hk : k < 2*s+1) (he : k % 2 = 0) :
    (∀ x ≤ D, (hbB ρ k x - cv (xc (ρ (x+1)) k)) % 3 = 0) ∧ (∀ x < D, |hbB ρ k (x+1) - hbB ρ k x| = 1) := by
  constructor
  · intro x hx
    induction x with
    | zero => simp [hbB, (xok_init h k hk).1]
    | succ x ih =>
      have := ((xok_step h x (by omega)).2 k hk).2.2.1 he
      have ih := ih (by omega)
      simp only [hbB, show x + 1 + 1 = x + 2 from rfl] at ih ⊢
      omega
  · intro x hx
    have := ((xok_step h x (by omega)).2 k hk).2.2.1 he
    simp only [hbB]
    rw [show cv (xc (ρ 1) k) + xD (ρ (x + 1 + 1)) k - (cv (xc (ρ 1) k) + xD (ρ (x + 1)) k)
      = xD (ρ (x + 2)) k - xD (ρ (x + 1)) k by ring_nf]
    exact this.1

theorem htB_facts (h : XOK s b l p D N B T L R ρ) (k : ℕ) (hk : k < 2*s+1) (he : k % 2 = 0) :
    (∀ x ≤ D, (htB ρ k x - cv (xc (ρ (x+1)) (k+1))) % 3 = 0) ∧
    (∀ x < D, |htB ρ k (x+1) - htB ρ k x| = 1) := by
  have hA : ∀ x ≤ D, active p b k x := fun x _ => Or.inl he
  have hdo : ∀ x ≤ D, diffok b l (ρ (x+1)) k := by
    intro x hx
    cases x with
    | zero => exact (xok_init h k hk).2.2.2
    | succ x => exact (((xok_step h x (by omega)).2 k hk).2.2.2 (hA _ hx)).1
  have hm : ∀ x ≤ D, (htB ρ k x - cv (xc (ρ (x+1)) (k+1))) % 3 = 0 := by
    intro x hx
    have h1 := (hbB_facts h k hk he).1 x hx
    have h2 := (hdo x hx).1
    simp only [htB] at ⊢
    omega
  refine ⟨hm, ?_⟩
  intro x hx
  have h1 := (hbB_facts h k hk he).2 x hx
  have hs := xok_step h x hx
  have h2 := ((hs.2 k hk).2.2.2 (hA _ (by omega))).2 (hA _ (by omega))
  have hc := hs.1 (k+1) (by omega)
  have hc1 := cv_ne hc
  have hc2 := cv_lt (xc (ρ (x+2)) (k+1))
  have hc3 := cv_lt (xc (ρ (x+1)) (k+1))
  have m1 := hm x (by omega)
  have m2 := hm (x+1) (by omega)
  have p1 := (hdo x (by omega)).2.1
  have p2 := (hdo (x+1) (by omega)).2.1
  simp only [htB, show x + 1 + 1 = x + 2 from rfl] at m1 m2 h1 p2 ⊢
  rw [abs1b] at h1 ⊢
  rw [abs_le] at h2
  simp only [hgt, he, if_true] at p1 p2
  omega

theorem htG_facts (h : XOK s b l p D N B T L R ρ) (k : ℕ) (hk : k < 2*s+1) (ho : k % 2 = 1) :
    (∀ x ≤ D, x % p ≤ b → (htG ρ k x - cv (xc (ρ (x+1)) (k+1))) % 3 = 0 ∧ |xd (ρ (x+1)) k| ≤ l ∧
        (xd (ρ (x+1)) k - l) % 2 = 0) ∧
    (∀ x < D, x % p ≤ b → (x+1) % p ≤ b → |htG ρ k (x+1) - htG ρ k x| = 1) := by
  have hdo : ∀ x ≤ D, x % p ≤ b → diffok b l (ρ (x+1)) k := by
    intro x hx ha
    cases x with
    | zero => exact (xok_init h k hk).2.2.2
    | succ x => exact (((xok_step h x (by omega)).2 k hk).2.2.2 (Or.inr ha)).1
  have hk1 : k - 1 < 2*s+1 := by omega
  have he1 : (k-1) % 2 = 0 := by omega
  have hk2 : k - 1 + 1 = k := by omega
  have hm : ∀ x ≤ D, x % p ≤ b → (htG ρ k x - cv (xc (ρ (x+1)) (k+1))) % 3 = 0 := by
    intro x hx ha
    have h1 := (htB_facts h (k-1) hk1 he1).1 x hx
    rw [hk2] at h1
    have h2 := (hdo x hx ha).1
    simp only [htG, hbG] at ⊢
    omega
  refine ⟨fun x hx ha => ⟨hm x hx ha, ?_, ?_⟩, ?_⟩
  · have := (hdo x hx ha).2.2; simpa [hgt, ho] using this
  · have := (hdo x hx ha).2.1; simpa [hgt, ho] using this
  intro x hx ha ha'
  have h1 := (htB_facts h (k-1) hk1 he1).2 x hx
  have hs := xok_step h x hx
  have h2 := ((hs.2 k hk).2.2.2 (Or.inr ha')).2 (Or.inr ha)
  have hc := hs.1 (k+1) (by omega)
  have hc1 := cv_ne hc
  have hc2 := cv_lt (xc (ρ (x+2)) (k+1))
  have hc3 := cv_lt (xc (ρ (x+1)) (k+1))
  have m1 := hm x (by omega) ha
  have m2 := hm (x+1) (by omega) ha'
  have p1 := (hdo x (by omega) ha).2.1
  have p2 := (hdo (x+1) (by omega) ha').2.1
  simp only [htG, hbG, show x + 1 + 1 = x + 2 from rfl] at m1 m2 h1 p2 ⊢
  rw [abs1b] at h1 ⊢
  rw [abs_le] at h2
  simp only [hgt, ho] at p1 p2
  simp at p1 p2
  omega

end bwd2

def WalkOK (s b l p D N : ℕ) (L R : ℕ → Fin 3 → Bool) (ρ : ℕ → SX s N) (U V : ℕ → ℕ → ℤ) : Prop :=
  ∀ k < 2*s+1, U k (row p b k) = 0 ∧ V k (row p b k) = 0 ∧ U k (row p b (k+1)) = xd0 (ρ (D+1)) k ∧
    V k (row p b (k+1)) = xd (ρ (D+1)) k ∧
    (∀ y, row p b k ≤ y → y < row p b (k+1) → |U k (y+1) - U k y| = 1 ∧ |V k (y+1) - V k y| = 1 ∧
       (k % 2 = 0 → |U k (y+1) - V k (y+1) - xD (ρ (D+1)) k| ≤ D)) ∧
    (∀ y, row p b k ≤ y → y ≤ row p b (k+1) →
       L y (col (cv (xb0 (ρ (D+1)) k) + U k y)) = true ∧ R y (col (cv (xc (ρ (D+1)) k) + V k y)) = true)

section bwd3
variable {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {ρ : ℕ → SX s N}

theorem walkok_exists (hp : p = b + l) (h : XOK s b l p D N B T L R ρ) :
    ∃ U V : ℕ → ℕ → ℤ, WalkOK s b l p D N L R ρ U V := by
  have hPF : ∀ k, ∃ U V : ℕ → ℤ, k < 2*s+1 → (U (row p b k) = 0 ∧ V (row p b k) = 0 ∧
      U (row p b (k+1)) = xd0 (ρ (D+1)) k ∧ V (row p b (k+1)) = xd (ρ (D+1)) k ∧
      (∀ y, row p b k ≤ y → y < row p b (k+1) → |U (y+1) - U y| = 1 ∧ |V (y+1) - V y| = 1 ∧
         (k % 2 = 0 → |U (y+1) - V (y+1) - xD (ρ (D+1)) k| ≤ D)) ∧
      (∀ y, row p b k ≤ y → y ≤ row p b (k+1) →
         L y (col (cv (xb0 (ρ (D+1)) k) + U y)) = true ∧ R y (col (cv (xc (ρ (D+1)) k) + V y)) = true)) := by
    intro k
    by_cases hk : k < 2*s+1
    · have hpk : pk (pst (ρ (D+1)) k) = k := by simp [pk, pst, Nat.mod_eq_of_lt hk]
      obtain ⟨U, V, h1⟩ := preach_facts k _ hpk (by rw [row_succ p b l k hp]; omega) (xok_fin h k hk)
      exact ⟨U, V, fun _ => h1⟩
    · exact ⟨0, 0, fun h' => absurd h' hk⟩
  choose U V hUV using hPF
  exact ⟨U, V, fun k hk => hUV k hk⟩

theorem diffok_even (h : XOK s b l p D N B T L R ρ) (k : ℕ) (hk : k < 2*s+1) (he : k % 2 = 0) :
    ∀ x ≤ D, |xd (ρ (x+1)) k| ≤ b ∧ (xd (ρ (x+1)) k - b) % 2 = 0 := by
  intro x hx
  have : diffok b l (ρ (x+1)) k := by
    cases x with
    | zero => exact (xok_init h k hk).2.2.2
    | succ x => exact (((xok_step h x (by omega)).2 k hk).2.2.2 (Or.inl he)).1
  simp only [diffok, hgt, he, if_true] at this
  exact ⟨this.2.2, this.2.1⟩

theorem band_rect (hp : p = b + l) (hD : D = s*p+b) (h : XOK s b l p D N B T L R ρ) {U V : ℕ → ℕ → ℤ}
    (hW : WalkOK s b l p D N L R ρ U V) (i : ℕ) (hi : i ≤ s) :
    let F := rectF D b true true (hbB ρ (2*i)) (htB ρ (2*i)) (hLB ρ U p b (2*i)) (hRB ρ V p b D (2*i))
    (∀ u < D, ∀ v ≤ b, |F (u+1) v - F u v| = 1) ∧ (∀ u ≤ D, ∀ v < b, |F u (v+1) - F u v| = 1) ∧
    (∀ u ≤ D, F u 0 = hbB ρ (2*i) u ∧ F u b = htB ρ (2*i) u) ∧
    (true = true → ∀ v ≤ b, F 0 v = hLB ρ U p b (2*i) v) ∧
    (true = true → ∀ v ≤ D, v ≤ b → F D v = hRB ρ V p b D (2*i) v) := by
  intro F
  have hk : 2*i < 2*s+1 := by omega
  have he : (2*i) % 2 = 0 := by omega
  have hrs : row p b (2*i+1) = row p b (2*i) + b := by rw [row_succ p b l _ hp]; simp [hgt]
  obtain ⟨w1, w2, w3, w4, w5, _⟩ := hW (2*i) hk
  have hb1 := hbB_facts h (2*i) hk he
  have ht1 := htB_facts h (2*i) hk he
  have hd := diffok_even h (2*i) hk he
  have hr := xok_ret h D le_rfl (2*i) hk
  have hi0 := (xok_init h (2*i) hk).1
  have hDl : |xD (ρ (D+1)) (2*i)| ≤ D := by
    have := (walk_lip (hbB ρ (2*i)) 0 D (fun x _ hx => hb1.2 x (by omega)) 0 D le_rfl (Nat.zero_le _) (by omega)).1
    simp only [hbB, hi0] at this
    rw [abs_le] at this ⊢; push_cast at this; constructor <;> linarith [this.1, this.2]
  have R := rect_ext D b true true (hbB ρ (2*i)) (htB ρ (2*i)) (hLB ρ U p b (2*i)) (hRB ρ V p b D (2*i))
    hb1.2 ht1.2
    (fun _ v hv => by
      have := (w5 (row p b (2*i) + v) (by omega) (by omega)).1
      simpa [hLB, add_assoc] using this)
    (fun _ v hv => by
      have := (w5 (row p b (2*i) + v) (by omega) (by omega)).2.1
      simp only [hRB, add_assoc] at this ⊢
      rw [show cv (xc (ρ 1) (2 * i)) + (xD (ρ (D + 1)) (2 * i) + V (2 * i) (row p b (2 * i) + (v + 1))) -
        (cv (xc (ρ 1) (2 * i)) + (xD (ρ (D + 1)) (2 * i) + V (2 * i) (row p b (2 * i) + v)))
        = V (2 * i) (row p b (2 * i) + v + 1) - V (2 * i) (row p b (2 * i) + v) by ring_nf]
      exact this)
    (fun u hu => by
      have := hd u hu
      simp only [htB]
      rw [show hbB ρ (2 * i) u + xd (ρ (u + 1)) (2 * i) - hbB ρ (2 * i) u = xd (ρ (u + 1)) (2 * i) by ring]
      exact this)
    (fun _ => by
      refine ⟨?_, ?_⟩
      · simp [hLB, hbB, w1, hi0]
      · simp only [hLB, htB, hbB, hi0]
        rw [← hrs, w3, hr.1]; ring)
    (fun _ => by
      refine ⟨?_, ?_⟩
      · simp [hRB, hbB, w2]
      · simp only [hRB, htB, hbB]
        rw [← hrs, w4])
    (fun _ _ v hv => by
      simp only [hLB, hRB]
      rcases Nat.eq_zero_or_pos v with hv0 | hv0
      · subst hv0; simp only [add_zero, w1, w2]
        rw [abs_le] at hDl ⊢; constructor <;> linarith [hDl.1, hDl.2]
      · have := (w5 (row p b (2*i) + (v-1)) (by omega) (by omega)).2.2 he
        rw [show row p b (2*i) + (v-1) + 1 = row p b (2*i) + v by omega] at this
        rw [show cv (xc (ρ 1) (2 * i)) + U (2 * i) (row p b (2 * i) + v) -
          (cv (xc (ρ 1) (2 * i)) + xD (ρ (D + 1)) (2 * i) + V (2 * i) (row p b (2 * i) + v))
          = U (2 * i) (row p b (2 * i) + v) - V (2 * i) (row p b (2 * i) + v) - xD (ρ (D + 1)) (2 * i) by ring]
        exact this)
  exact ⟨R.1, R.2.1, R.2.2.1, R.2.2.2.1, fun hh v _ hv => R.2.2.2.2 hh v hv⟩

end bwd3

section bwd4
variable {s b l p D N : ℕ} {B T L R : ℕ → Fin 3 → Bool} {ρ : ℕ → SX s N}

theorem mod_lem (j p u : ℕ) (hu : u < p) : (j*p + u) % p = u := by
  rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hu

theorem gap_rect (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l) (hD : D = s*p+b)
    (h : XOK s b l p D N B T L R ρ) {U V : ℕ → ℕ → ℤ}
    (hW : WalkOK s b l p D N L R ρ U V) (i : ℕ) (hi : i < s) (j : ℕ) (hj : j ≤ s) :
    let F := rectF b l (decide (j = 0)) (decide (j = s)) (fun u => hbG ρ (2*i+1) (j*p+u))
      (fun u => htG ρ (2*i+1) (j*p+u)) (hLG ρ U p b (2*i+1)) (hRG ρ V p b D (2*i+1))
    (∀ u < b, ∀ v ≤ l, |F (u+1) v - F u v| = 1) ∧ (∀ u ≤ b, ∀ v < l, |F u (v+1) - F u v| = 1) ∧
    (∀ u ≤ b, F u 0 = hbG ρ (2*i+1) (j*p+u) ∧ F u l = htG ρ (2*i+1) (j*p+u)) ∧
    (decide (j = 0) = true → ∀ v ≤ l, F 0 v = hLG ρ U p b (2*i+1) v) ∧
    (decide (j = s) = true → ∀ v ≤ l, F b v = hRG ρ V p b D (2*i+1) v) := by
  intro F
  have hk : 2*i+1 < 2*s+1 := by omega
  have ho : (2*i+1) % 2 = 1 := by omega
  have hk1 : 2*i+1-1 = 2*i := by omega
  have hrs : row p b (2*i+1+1) = row p b (2*i+1) + l := by rw [row_succ p b l _ hp]; simp [hgt]
  obtain ⟨w1, w2, w3, w4, w5, _⟩ := hW (2*i+1) hk
  have ht1 := htB_facts h (2*i) (by omega) (by omega)
  have hg := htG_facts h (2*i+1) hk ho
  have hr := xok_ret h D le_rfl (2*i+1) hk
  have hjp : j*p ≤ s*p := Nat.mul_le_mul_right p hj
  have hmod : ∀ u < p, (j*p+u) % p = u := fun u hu => mod_lem j p u hu
  exact rect_ext b l _ _ _ _ _ _
    (fun u hu => by
      have := ht1.2 (j*p+u) (by omega)
      simpa [hbG, hk1, add_assoc] using this)
    (fun u hu => by
      have := hg.2 (j*p+u) (by omega) (by rw [hmod u (by omega)]; omega)
        (by rw [show j*p+u+1 = j*p+(u+1) by ring, hmod (u+1) (by omega)]; omega)
      simpa [add_assoc] using this)
    (fun _ v hv => by
      have := (w5 (row p b (2*i+1) + v) (by omega) (by omega)).1
      simp only [hLG]
      rw [show hbG ρ (2 * i + 1) 0 + U (2 * i + 1) (row p b (2 * i + 1) + (v + 1)) -
        (hbG ρ (2 * i + 1) 0 + U (2 * i + 1) (row p b (2 * i + 1) + v))
        = U (2 * i + 1) (row p b (2 * i + 1) + v + 1) - U (2 * i + 1) (row p b (2 * i + 1) + v) by ring_nf]
      exact this)
    (fun _ v hv => by
      have := (w5 (row p b (2*i+1) + v) (by omega) (by omega)).2.1
      simp only [hRG]
      rw [show hbG ρ (2 * i + 1) D + V (2 * i + 1) (row p b (2 * i + 1) + (v + 1)) -
        (hbG ρ (2 * i + 1) D + V (2 * i + 1) (row p b (2 * i + 1) + v))
        = V (2 * i + 1) (row p b (2 * i + 1) + v + 1) - V (2 * i + 1) (row p b (2 * i + 1) + v) by ring_nf]
      exact this)
    (fun u hu => by
      have := hg.1 (j*p+u) (by omega) (by rw [hmod u (by omega)]; omega)
      simp only [htG]
      rw [show hbG ρ (2 * i + 1) (j * p + u) + xd (ρ (j * p + u + 1)) (2 * i + 1) - hbG ρ (2 * i + 1) (j * p + u)
        = xd (ρ (j * p + u + 1)) (2 * i + 1) by ring]
      exact ⟨this.2.1, this.2.2⟩)
    (fun hj0 => by
      have hj0 : j = 0 := by simpa using hj0
      subst hj0
      refine ⟨?_, ?_⟩
      · simp [hLG, w1]
      · simp only [hLG, htG, zero_mul, add_zero]
        rw [← hrs, w3, hr.1])
    (fun hjs => by
      have hjs : j = s := by simpa using hjs
      subst hjs
      have hDD : j*p + b = D := by omega
      refine ⟨?_, ?_⟩
      · simp [hRG, w2, hDD]
      · simp only [hRG, htG, hDD]
        rw [← hrs, w4])
    (fun h1 h2 => by
      have : j = 0 := by simpa using h1
      have : j = s := by simpa using h2
      omega)

end bwd4

noncomputable def fcol (s b l p D : ℕ) {N : ℕ} (ρ : ℕ → SX s N) (U V : ℕ → ℕ → ℤ) (x y : ℕ) : Fin 3 :=
  if y % p ≤ b then
    col (rectF D b true true (hbB ρ (2*(y/p))) (htB ρ (2*(y/p))) (hLB ρ U p b (2*(y/p)))
      (hRB ρ V p b D (2*(y/p))) x (y % p))
  else
    col (rectF b l (decide (x/p = 0)) (decide (x/p = s)) (fun u => hbG ρ (2*(y/p)+1) (x/p*p+u))
      (fun u => htG ρ (2*(y/p)+1) (x/p*p+u)) (hLG ρ U p b (2*(y/p)+1)) (hRG ρ V p b D (2*(y/p)+1))
      (x % p) (y % p - b))

theorem col_of (z : ℤ) (c : Fin 3) (h : (z - cv c) % 3 = 0) : col z = c := by
  rw [← col_cv c]; exact (col_eq_iff _ _).2 h

theorem dmu {p n q r : ℕ} (hp : 0 < p) (h : r + p*q = n) (hr : r < p) : n / p = q ∧ n % p = r :=
  (Nat.div_mod_unique hp).2 ⟨h, hr⟩

theorem div_le_sb {s b p D z : ℕ} (hp : 0 < p) (hbp : b < p) (hD : D = s*p+b) (hz : z ≤ D) : z / p ≤ s := by
  have h1 : D / p = s := (dmu hp (by rw [hD]; ring) hbp).1
  rw [← h1]; exact Nat.div_le_div_right hz

theorem gap_lt_s {s b p D z : ℕ} (hp : 0 < p) (hD : D = s*p+b) (hz : z ≤ D) (hzb : b < z % p) : z / p < s := by
  by_contra hc
  have hc := Nat.le_of_not_lt hc
  have h1 := Nat.mod_add_div z p
  have h2 : p * s ≤ p * (z / p) := Nat.mul_le_mul_left p hc
  have h3 : s * p = p * s := Nat.mul_comm s p
  omega

theorem succ_dm {p z : ℕ} (hp : 0 < p) (h : z % p + 1 < p) : (z+1) / p = z / p ∧ (z+1) % p = z % p + 1 :=
  dmu hp (by have := Nat.mod_add_div z p; omega) h

theorem succ_dm' {p z : ℕ} (hp : 0 < p) (h : z % p + 1 = p) : (z+1) / p = z / p + 1 ∧ (z+1) % p = 0 :=
  dmu hp (by have := Nat.mod_add_div z p; rw [Nat.mul_succ]; omega) hp

theorem charac_bwd' (s b l p D N : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s * p + b) (B T L R : ℕ → Fin 3 → Bool) (ρ : ℕ → SX s N)
    (h : XOK s b l p D N B T L R ρ) (U V : ℕ → ℕ → ℤ) (hW : WalkOK s b l p D N L R ρ U V) :
    Good s b l p D B T L R (fcol s b l p D ρ U V) := by
  have hp0 : 0 < p := by omega
  have hbp : b < p := by omega
  have hDdm : D / p = s ∧ D % p = b := dmu hp0 (by rw [hD]; ring) hbp
  have dam : ∀ z : ℕ, z / p * p + z % p = z := fun z => Nat.div_add_mod' z p
  have hbG2 : ∀ i z, hbG ρ (2*i+1) z = htB ρ (2*i) z := fun i z => by simp [hbG]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hm
    have hmy := Nat.mod_lt y hp0
    have hmx := Nat.mod_lt x hp0
    constructor
    · intro hxD hm'
      by_cases hyb : y % p ≤ b
      · have Rb := band_rect hp hD h hW (y/p) (div_le_sb hp0 hbp hD hy)
        dsimp only at Rb
        simp only [fcol, if_pos hyb]
        apply col_ne_of
        rw [abs_sub_comm]; exact Rb.1 x hxD (y % p) hyb
      · have hx1 : x % p ≤ b := by unfold meshOK at hm; omega
        have hx2 : (x+1) % p ≤ b := by unfold meshOK at hm'; omega
        obtain ⟨e1, e2⟩ := succ_dm hp0 (z := x) (by omega)
        have Rg := gap_rect hs hb hl hp hD h hW (y/p) (gap_lt_s hp0 hD hy (by omega)) (x/p)
          (div_le_sb hp0 hbp hD hx)
        dsimp only at Rg
        simp only [fcol, if_neg hyb, e1, e2]
        apply col_ne_of
        rw [abs_sub_comm]; exact Rg.1 (x % p) (by omega) (y % p - b) (by omega)
    · intro hyD hm'
      have hiy := div_le_sb hp0 hbp hD hy
      rcases (show y % p < b ∨ y % p = b ∨ (b < y % p ∧ y % p + 1 < p) ∨ y % p + 1 = p by
          have := Nat.mod_lt y hp0; omega) with hc | hc | hc | hc
      · obtain ⟨e1, e2⟩ := succ_dm hp0 (z := y) (by omega)
        have Rb := band_rect hp hD h hW (y/p) hiy
        dsimp only at Rb
        simp only [fcol, e1, e2, if_pos (show y % p ≤ b by omega), if_pos (show y % p + 1 ≤ b by omega)]
        apply col_ne_of
        rw [abs_sub_comm]; exact Rb.2.1 x hx (y % p) hc
      · obtain ⟨e1, e2⟩ := succ_dm hp0 (z := y) (by omega)
        have hx1 : x % p ≤ b := by unfold meshOK at hm'; omega
        have Rb := band_rect hp hD h hW (y/p) hiy
        dsimp only at Rb
        have Rg := gap_rect hs hb hl hp hD h hW (y/p) (by rw [← e1]; exact gap_lt_s hp0 hD (by omega) (by omega))
          (x/p) (div_le_sb hp0 hbp hD hx)
        dsimp only at Rg
        simp only [fcol, e1, e2, if_pos (show y % p ≤ b by omega), if_neg (show ¬ (y % p + 1 ≤ b) by omega),
          show y % p + 1 - b = 0 + 1 by omega]
        rw [hc, (Rb.2.2.1 x hx).2]
        have g0 := (Rg.2.2.1 (x % p) hx1).1
        rw [hbG2, dam] at g0
        rw [← g0]
        apply col_ne_of
        rw [abs_sub_comm]; exact Rg.2.1 (x % p) hx1 0 (by omega)
      · obtain ⟨e1, e2⟩ := succ_dm hp0 (z := y) (by omega)
        have hx1 : x % p ≤ b := by unfold meshOK at hm; omega
        have Rg := gap_rect hs hb hl hp hD h hW (y/p) (gap_lt_s hp0 hD hy (by omega))
          (x/p) (div_le_sb hp0 hbp hD hx)
        dsimp only at Rg
        simp only [fcol, e1, e2, if_neg (show ¬ (y % p ≤ b) by omega), if_neg (show ¬ (y % p + 1 ≤ b) by omega),
          show y % p + 1 - b = (y % p - b) + 1 by omega]
        apply col_ne_of
        rw [abs_sub_comm]; exact Rg.2.1 (x % p) hx1 (y % p - b) (by omega)
      · obtain ⟨e1, e2⟩ := succ_dm' hp0 (z := y) hc
        have hx1 : x % p ≤ b := by unfold meshOK at hm; omega
        have hi1 : y / p + 1 ≤ s := by rw [← e1]; exact div_le_sb hp0 hbp hD (by omega)
        have Rb := band_rect hp hD h hW (y/p+1) hi1
        dsimp only at Rb
        have Rg := gap_rect hs hb hl hp hD h hW (y/p) (by omega) (x/p) (div_le_sb hp0 hbp hD hx)
        dsimp only at Rg
        simp only [fcol, e1, e2, if_neg (show ¬ (y % p ≤ b) by omega), if_pos (show 0 ≤ b by omega),
          show y % p - b = (l - 1) by omega]
        rw [(Rb.2.2.1 x hx).1]
        have hk2 : 2*(y/p+1) < 2*s+1 := by omega
        have c1 := col_of _ _ ((hbB_facts h (2*(y/p+1)) hk2 (by omega)).1 x hx)
        rw [c1]
        have g1 := (Rg.2.2.1 (x % p) hx1).2
        rw [dam] at g1
        have c2 := col_of _ _ ((htG_facts h (2*(y/p)+1) (by omega) (by omega)).1 x hx hx1).1
        rw [show 2*(y/p)+1+1 = 2*(y/p+1) by ring] at c2
        rw [← c2, ← g1]
        apply col_ne_of
        have := Rg.2.1 (x % p) hx1 (l-1) (by omega)
        rw [show l - 1 + 1 = l by omega] at this
        rw [abs_sub_comm]; exact this
  · intro j hj
    have hmj := Nat.mod_lt j hp0
    have h0 : (0:ℕ) % p = 0 := Nat.zero_mod p
    have h0' : (0:ℕ) / p = 0 := Nat.zero_div p
    refine ⟨?_, ?_, ?_, ?_⟩
    · have Rb := band_rect hp hD h hW 0 (by omega)
      dsimp only at Rb
      simp only [mul_zero] at Rb
      simp only [fcol, h0, h0', if_pos (Nat.zero_le b), mul_zero]
      rw [(Rb.2.2.1 j hj).1, col_of _ _ ((hbB_facts h 0 (by omega) (by omega)).1 j hj)]
      exact (xok_lab h j hj).1
    · have Rb := band_rect hp hD h hW s le_rfl
      dsimp only at Rb
      simp only [fcol, hDdm.1, hDdm.2, if_pos (le_refl b)]
      rw [(Rb.2.2.1 j hj).2, col_of _ _ ((htB_facts h (2*s) (by omega) (by omega)).1 j hj)]
      exact (xok_lab h j hj).2
    · by_cases hjb : j % p ≤ b
      · have hi := div_le_sb hp0 hbp hD hj
        have Rb := band_rect hp hD h hW (j/p) hi
        dsimp only at Rb
        simp only [fcol, if_pos hjb]
        rw [Rb.2.2.2.1 rfl (j % p) hjb]
        have hk : 2*(j/p) < 2*s+1 := by omega
        obtain ⟨_, _, _, _, _, w6⟩ := hW (2*(j/p)) hk
        have hrj : row p b (2*(j/p)) + j % p = j := by rw [row_evenb]; exact dam j
        have hr1 : row p b (2*(j/p)+1) = row p b (2*(j/p)) + b := by rw [row_succ p b l _ hp]; simp [hgt]
        have := (w6 j (by omega) (by omega)).1
        rw [(xok_ret h D le_rfl _ hk).2] at this
        simp only [hLB, hrj]; exact this
      · have hi := gap_lt_s hp0 hD hj (by omega)
        have Rg := gap_rect hs hb hl hp hD h hW (j/p) hi 0 (Nat.zero_le s)
        dsimp only at Rg
        simp only [fcol, if_neg hjb]
        rw [h0, h0', Rg.2.2.2.1 (by simp) (j % p - b) (by omega)]
        have hk : 2*(j/p)+1 < 2*s+1 := by omega
        obtain ⟨_, _, _, _, _, w6⟩ := hW (2*(j/p)+1) hk
        have hrj : row p b (2*(j/p)+1) + (j % p - b) = j := by rw [row_oddb]; have := dam j; omega
        have hr1 : row p b (2*(j/p)+1+1) = row p b (2*(j/p)+1) + l := by rw [row_succ p b l _ hp]; simp [hgt]
        have := (w6 j (by omega) (by omega)).1
        rw [(xok_ret h D le_rfl _ hk).2] at this
        simp only [hLG, hrj]
        have cc := col_of _ _ ((htB_facts h (2*(j/p)) (by omega) (by omega)).1 0 (Nat.zero_le _))
        rw [← hbG2] at cc
        rw [← col_add_cv _ _ _ cc]; exact this
    · by_cases hjb : j % p ≤ b
      · have hi := div_le_sb hp0 hbp hD hj
        have Rb := band_rect hp hD h hW (j/p) hi
        dsimp only at Rb
        simp only [fcol, if_pos hjb]
        rw [Rb.2.2.2.2 rfl (j % p) (by omega) hjb]
        have hk : 2*(j/p) < 2*s+1 := by omega
        obtain ⟨_, _, _, _, _, w6⟩ := hW (2*(j/p)) hk
        have hrj : row p b (2*(j/p)) + j % p = j := by rw [row_evenb]; exact dam j
        have hr1 : row p b (2*(j/p)+1) = row p b (2*(j/p)) + b := by rw [row_succ p b l _ hp]; simp [hgt]
        have := (w6 j (by omega) (by omega)).2
        simp only [hRB, hrj]
        have cc := col_of _ _ ((hbB_facts h (2*(j/p)) hk (by omega)).1 D le_rfl)
        simp only [hbB] at cc
        rw [← col_add_cv _ _ _ cc]; exact this
      · have hi := gap_lt_s hp0 hD hj (by omega)
        have Rg := gap_rect hs hb hl hp hD h hW (j/p) hi s le_rfl
        dsimp only at Rg
        simp only [fcol, if_neg hjb]
        rw [hDdm.1, hDdm.2, Rg.2.2.2.2 (by simp) (j % p - b) (by omega)]
        have hk : 2*(j/p)+1 < 2*s+1 := by omega
        obtain ⟨_, _, _, _, _, w6⟩ := hW (2*(j/p)+1) hk
        have hrj : row p b (2*(j/p)+1) + (j % p - b) = j := by rw [row_oddb]; have := dam j; omega
        have hr1 : row p b (2*(j/p)+1+1) = row p b (2*(j/p)+1) + l := by rw [row_succ p b l _ hp]; simp [hgt]
        have := (w6 j (by omega) (by omega)).2
        simp only [hRG, hrj]
        have cc := col_of _ _ ((htB_facts h (2*(j/p)) (by omega) (by omega)).1 D le_rfl)
        rw [← hbG2] at cc
        rw [← col_add_cv _ _ _ cc]; exact this

-- BWD-MAIN
theorem charac_bwd (s b l p D N : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s * p + b) (hN : N = D + 1) (B T L R : ℕ → Fin 3 → Bool) (ρ : ℕ → SX s N)
    (hρ : ∀ i ≤ D+1, okX s b l p D N i (ρ i) (ρ (i+1)) ∧ XLab s b l p D N B T L R i (ρ i) (ρ (i+1))) :
    ∃ f : ℕ → ℕ → Fin 3, Good s b l p D B T L R f := by
  obtain ⟨U, V, hW⟩ := walkok_exists (D := D) hp hρ
  exact ⟨_, charac_bwd' s b l p D N hs hb hl hp hD B T L R ρ hρ U V hW⟩


noncomputable def encP (s N : ℕ) : SP s N ≃ Fin (Fintype.card (SP s N)) := Fintype.equivFin _
noncomputable def decP (s N : ℕ) (q : ℕ) : SP s N :=
  if h : q < Fintype.card (SP s N) then (encP s N).symm ⟨q, h⟩ else default
noncomputable def encX (s N : ℕ) : SX s N ≃ Fin (Fintype.card (SX s N)) := Fintype.equivFin _
noncomputable def decX (s N : ℕ) (q : ℕ) : SX s N :=
  if h : q < Fintype.card (SX s N) then (encX s N).symm ⟨q, h⟩ else default

open Classical in
noncomputable def labP (s b l p D N : ℕ) (t q q' kk : ℕ) : ℕ :=
  if okP s b l p D N t (decP s N q) (decP s N q') then
    (if row p b (pk (decP s N q')) ≤ t ∧ t ≤ row p b (pk (decP s N q') + 1) then
      (if kk = 0 then 6*N + 3*t + (col (cv (pcL (decP s N q')) + pu (decP s N q'))).val
       else 9*N + 3*t + (col (cv (pcR (decP s N q')) + pv (decP s N q'))).val)
     else 12*N+1)
  else 12*N

open Classical in
noncomputable def labX (s b l p D N : ℕ) (t q q' kk : ℕ) : ℕ :=
  if okX s b l p D N t (decX s N q) (decX s N q') then
    (if t ≤ D then
      (if kk = 0 then 3*t + (xc (decX s N q') 0).val
       else if kk = 1 then 3*N + 3*t + (xc (decX s N q') (2*s+1)).val else 12*N+1)
     else (if kk < 2*s+1 then
        layerWire (12*N+2) (Fintype.card (SP s N)) 2 (row p b (kk+1)) (encP s N (pst (decX s N q) kk))
       else 12*N+1))
  else 12*N

noncomputable def sizeP (D N s : ℕ) : ℕ := (D+1) * Fintype.card (SP s N) * Fintype.card (SP s N) * (2+1)
noncomputable def sizeX (D N s : ℕ) : ℕ := (D+2) * Fintype.card (SX s N) * Fintype.card (SX s N) * (2*s+2+1)

noncomputable def theGate (s b l p D N : ℕ) (j : ℕ) : Gate :=
  if j < sizeP D N s then autoGate (12*N+2) (Fintype.card (SP s N)) 2 (fun _ => 12*N+1) (labP s b l p D N) j
  else autoGate (12*N+2 + sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (fun _ => 12*N+1) (labX s b l p D N)
    (j - sizeP D N s)

noncomputable def theCirc (s b l p D N : ℕ) : Circuit :=
  ⟨(List.range (sizeP D N s + sizeX D N s)).map (theGate s b l p D N),
   layerWire (12*N+2 + sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (D+1) 0⟩

theorem size_bound_auxP (s M : ℕ) (hsM : s + 1 ≤ M) :
    (2 * s + 1) * ((2 * M + 1) * (3 * (3 * ((2 * M + 1) * (2 * M + 1))))) ≤ 729 * M ^ 4 := by
  have h1 : 2 * s + 1 ≤ 3 * M := by omega
  have h2 : 2 * M + 1 ≤ 3 * M := by omega
  calc (2 * s + 1) * ((2 * M + 1) * (3 * (3 * ((2 * M + 1) * (2 * M + 1)))))
      ≤ (3 * M) * ((3 * M) * (3 * (3 * ((3 * M) * (3 * M))))) := by gcongr
    _ = 729 * M ^ 4 := by ring

theorem size_bound_auxX (s M : ℕ) (hsM : s + 1 ≤ M) :
    3 ^ (2 * s + 2) * ((2 * M + 1) * ((2 * M + 1) * (3 * (2 * M + 1)))) ^ (2 * s + 1)
      ≤ 3 * (243 * M ^ 3) ^ (2 * s + 1) := by
  have h2 : 2 * M + 1 ≤ 3 * M := by omega
  calc 3 ^ (2 * s + 2) * ((2 * M + 1) * ((2 * M + 1) * (3 * (2 * M + 1)))) ^ (2 * s + 1)
      ≤ 3 ^ (2 * s + 2) * ((3 * M) * ((3 * M) * (3 * (3 * M)))) ^ (2 * s + 1) := by gcongr
    _ = 3 * (3 * ((3 * M) * ((3 * M) * (3 * (3 * M))))) ^ (2 * s + 1) := by
        rw [show 2 * s + 2 = (2 * s + 1) + 1 by ring, pow_succ,
          mul_pow 3 ((3 * M) * ((3 * M) * (3 * (3 * M)))) (2 * s + 1)]
        generalize (3 : ℕ) ^ (2 * s + 1) = a
        generalize ((3 * M) * ((3 * M) * (3 * (3 * M)))) ^ (2 * s + 1) = c
        ring
    _ = 3 * (243 * M ^ 3) ^ (2 * s + 1) := by
        rw [show 3 * ((3 * M) * ((3 * M) * (3 * (3 * M)))) = 243 * M ^ 3 by ring]

theorem size_bound_auxF (s M P X : ℕ) (hM : 1 ≤ M) (hsM : s + 1 ≤ M)
    (hP : P ≤ 729 * M ^ 4) (hX : X ≤ 3 * (243 * M ^ 3) ^ (2 * s + 1)) :
    M * P * P * (2 + 1) + (M + 1) * X * X * (2 * s + 2 + 1) ≤ (32 * M) ^ (12 * (s + 1)) := by
  have hM1 : M + 1 ≤ 2 * M := by omega
  have hs3 : 2 * s + 2 + 1 ≤ 3 * M := by omega
  set Z := ((32 * M) ^ 3) ^ (4 * s) with hZ
  have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ (by positivity)
  have hY : (243 * M ^ 3) ^ (2 * s + 1) * (243 * M ^ 3) ^ (2 * s + 1) ≤ (243 * M ^ 3) ^ 2 * Z := by
    have e : (243 * M ^ 3) ^ (2 * s + 1) * (243 * M ^ 3) ^ (2 * s + 1)
        = (243 * M ^ 3) ^ 2 * (243 * M ^ 3) ^ (4 * s) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e, hZ]
    gcongr
    calc 243 * M ^ 3 ≤ 32768 * M ^ 3 := by gcongr; norm_num
      _ = (32 * M) ^ 3 := by ring
  have hT : (32 * M) ^ (12 * (s + 1)) = (32 * M) ^ 12 * Z := by
    rw [hZ, ← pow_mul, ← pow_add]; ring_nf
  have hM9 : M ^ 9 ≤ M ^ 12 := Nat.pow_le_pow_right hM (by norm_num)
  have hM8 : M ^ 8 ≤ M ^ 12 := Nat.pow_le_pow_right hM (by norm_num)
  calc M * P * P * (2 + 1) + (M + 1) * X * X * (2 * s + 2 + 1)
      ≤ M * (729 * M ^ 4) * (729 * M ^ 4) * 3
        + (2 * M) * (3 * (243 * M ^ 3) ^ (2 * s + 1)) * (3 * (243 * M ^ 3) ^ (2 * s + 1)) * (3 * M) := by
        gcongr
    _ = 3 * 729 * 729 * M ^ 9 + 54 * M ^ 2 * ((243 * M ^ 3) ^ (2 * s + 1) * (243 * M ^ 3) ^ (2 * s + 1)) := by
        ring
    _ ≤ 3 * 729 * 729 * M ^ 9 * Z + 54 * M ^ 2 * ((243 * M ^ 3) ^ 2 * Z) := by
        exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ hY)
    _ = (3 * 729 * 729 * M ^ 9 + 54 * 243 * 243 * M ^ 8) * Z := by ring
    _ ≤ (32 * M) ^ 12 * Z := by
        gcongr
        calc 3 * 729 * 729 * M ^ 9 + 54 * 243 * 243 * M ^ 8
            ≤ 3 * 729 * 729 * M ^ 12 + 54 * 243 * 243 * M ^ 12 := by gcongr
          _ ≤ 32 ^ 12 * M ^ 12 := by rw [← add_mul]; gcongr; norm_num
          _ = (32 * M) ^ 12 := by ring
    _ = (32 * M) ^ (12 * (s + 1)) := hT.symm

theorem size_bound (s b l p D N : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s * p + b) (hN : N = D + 1) :
    sizeP D N s + sizeX D N s ≤ (32*(D+1))^(12*(s+1)) := by
  simp only [sizeP, sizeX, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hsD : s + 1 ≤ D + 1 := by
    subst hD hp
    have : s ≤ s * (b + l) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  subst hN
  have h2 : D + 2 = (D + 1) + 1 := by ring
  rw [h2]
  exact size_bound_auxF s (D + 1) _ _ (by omega) hsD
    (size_bound_auxP s (D + 1) hsD) (size_bound_auxX s (D + 1) hsD)

theorem rowD (s b p D : ℕ) (hD : D = s*p+b) : ∀ kk < 2*s+1, row p b (kk+1) ≤ D := by
  intro kk hk
  unfold row
  have h1 : (kk+1)/2 ≤ s := by omega
  have h2 := Nat.mul_le_mul_right p h1
  rcases Nat.mod_two_eq_zero_or_one (kk+1) with h | h <;> rw [h] <;> omega

theorem decP_encP (s N : ℕ) (σ : SP s N) : decP s N (encP s N σ) = σ := by
  unfold decP; rw [dif_pos (encP s N σ).isLt]; simp

theorem decX_encX (s N : ℕ) (σ : SX s N) : decX s N (encX s N σ) = σ := by
  unfold decX; rw [dif_pos (encX s N σ).isLt]; simp

theorem cardP_pos (s N : ℕ) : 0 < Fintype.card (SP s N) := Fintype.card_pos
theorem cardX_pos (s N : ℕ) : 0 < Fintype.card (SX s N) := Fintype.card_pos

theorem labP_iff (s b l p D N : ℕ) (W : ℕ → Bool) (Ln Rn : ℕ → Fin 3 → Bool)
    (hW0 : W (12*N) = false) (hW1 : W (12*N+1) = true)
    (hL : ∀ t ≤ D, ∀ c : Fin 3, W (6*N+3*t+c.val) = Ln t c)
    (hR : ∀ t ≤ D, ∀ c : Fin 3, W (9*N+3*t+c.val) = Rn t c) :
    ∀ t ≤ D, ∀ q q', (∀ k < 2, W (labP s b l p D N t q q' k) = true) ↔
      okP s b l p D N t (decP s N q) (decP s N q') ∧ PLab p b Ln Rn t (decP s N q') := by
  intro t ht q q'
  unfold labP PLab
  by_cases hok : okP s b l p D N t (decP s N q) (decP s N q')
  · simp only [if_pos hok]
    by_cases hr : row p b (pk (decP s N q')) ≤ t ∧ t ≤ row p b (pk (decP s N q') + 1)
    · simp only [if_pos hr]
      constructor
      · intro h
        have h0 := h 0 (by norm_num)
        have h1 := h 1 (by norm_num)
        rw [if_pos rfl, hL t ht] at h0
        rw [if_neg (by norm_num), hR t ht] at h1
        exact ⟨hok, fun _ => ⟨h0, h1⟩⟩
      · rintro ⟨-, h⟩ k hk
        obtain ⟨h0, h1⟩ := h hr
        rcases k with _ | _ | k
        · rw [if_pos rfl, hL t ht]; exact h0
        · rw [if_neg (by norm_num), hR t ht]; exact h1
        · omega
    · simp only [if_neg hr, hW1]
      simp [hok, hr]
  · simp only [if_neg hok, hW0]
    constructor
    · intro h
      have := h 0 (by norm_num)
      simp at this
    · rintro ⟨h, -⟩
      exact absurd h hok

theorem P_sem (s b l p D N : ℕ) (W : ℕ → Bool) (Ln Rn : ℕ → Fin 3 → Bool)
    (hW0 : W (12*N) = false) (hW1 : W (12*N+1) = true)
    (hL : ∀ t ≤ D, ∀ c : Fin 3, W (6*N+3*t+c.val) = Ln t c)
    (hR : ∀ t ≤ D, ∀ c : Fin 3, W (9*N+3*t+c.val) = Rn t c)
    (hW : ∀ j < sizeP D N s, W (12*N+2+j) =
      evalG W (autoGate (12*N+2) (Fintype.card (SP s N)) 2 (fun _ => 12*N+1) (labP s b l p D N) j)) :
    ∀ y ≤ D, ∀ σ : SP s N, W (layerWire (12*N+2) (Fintype.card (SP s N)) 2 y (encP s N σ)) = true ↔
      PReach s b l p D N Ln Rn y σ := by
  intro y hy σ
  rw [auto_sem W (12*N+2) (Fintype.card (SP s N)) 2 (D+1) _ _ (cardP_pos s N) (by norm_num) hW y
    (by omega) _ (encP s N σ).isLt]
  rw [aval_run W _ 2 _ _ y _ (encP s N σ).isLt]
  have key := labP_iff s b l p D N W Ln Rn hW0 hW1 hL hR
  constructor
  · rintro ⟨ρ, -, hρ1, -, hρ⟩
    refine ⟨fun i => decP s N (ρ i), ?_, ?_⟩
    · simp only [hρ1, decP_encP]
    · intro i hi
      exact (key i (by omega) (ρ i) (ρ (i+1))).1 (hρ i hi)
  · rintro ⟨π, hπ1, hπ⟩
    refine ⟨fun i => encP s N (π i), fun i _ => (encP s N (π i)).isLt, by simp [hπ1], hW1, ?_⟩
    intro i hi
    rw [key i (by omega)]
    simp only [decP_encP]
    exact hπ i hi

theorem labX_iff (s b l p D N : ℕ) (hD : D = s*p+b) (W : ℕ → Bool) (Bn Tn Ln Rn : ℕ → Fin 3 → Bool)
    (hW0 : W (12*N) = false) (hW1 : W (12*N+1) = true)
    (hB : ∀ t ≤ D, ∀ c : Fin 3, W (3*t+c.val) = Bn t c)
    (hT : ∀ t ≤ D, ∀ c : Fin 3, W (3*N+3*t+c.val) = Tn t c)
    (hPs : ∀ y ≤ D, ∀ σ : SP s N, W (layerWire (12*N+2) (Fintype.card (SP s N)) 2 y (encP s N σ)) = true ↔
      PReach s b l p D N Ln Rn y σ) :
    ∀ t ≤ D+1, ∀ q q', (∀ k < 2*s+2, W (labX s b l p D N t q q' k) = true) ↔
      okX s b l p D N t (decX s N q) (decX s N q') ∧ XLab s b l p D N Bn Tn Ln Rn t (decX s N q) (decX s N q') := by
  intro t ht q q'
  unfold labX XLab
  by_cases hok : okX s b l p D N t (decX s N q) (decX s N q')
  · simp only [if_pos hok]
    by_cases htD : t ≤ D
    · simp only [if_pos htD]
      constructor
      · intro h
        have h0 := h 0 (by omega)
        have h1 := h 1 (by omega)
        rw [if_pos rfl, hB t htD] at h0
        rw [if_neg (by norm_num), if_pos rfl, hT t htD] at h1
        exact ⟨hok, h0, h1⟩
      · rintro ⟨-, h0, h1⟩ k hk
        rcases k with _ | _ | k
        · rw [if_pos rfl, hB t htD]; exact h0
        · rw [if_neg (by norm_num), if_pos rfl, hT t htD]; exact h1
        · rw [if_neg (by omega), if_neg (by omega)]; exact hW1
    · simp only [if_neg htD]
      constructor
      · intro h
        refine ⟨hok, fun k hk => ?_⟩
        have := h k (by omega)
        rw [if_pos hk] at this
        exact (hPs _ (rowD s b p D hD k hk) _).1 this
      · rintro ⟨-, hx⟩ k hk
        by_cases hk' : k < 2*s+1
        · rw [if_pos hk']
          exact (hPs _ (rowD s b p D hD k hk') _).2 (hx k hk')
        · rw [if_neg hk']; exact hW1
  · simp only [if_neg hok, hW0]
    constructor
    · intro h
      have := h 0 (by omega)
      simp at this
    · rintro ⟨h, -⟩
      exact absurd h hok

theorem X_sem (s b l p D N : ℕ) (hD : D = s*p+b) (W : ℕ → Bool) (Bn Tn Ln Rn : ℕ → Fin 3 → Bool)
    (hW0 : W (12*N) = false) (hW1 : W (12*N+1) = true)
    (hB : ∀ t ≤ D, ∀ c : Fin 3, W (3*t+c.val) = Bn t c)
    (hT : ∀ t ≤ D, ∀ c : Fin 3, W (3*N+3*t+c.val) = Tn t c)
    (hPs : ∀ y ≤ D, ∀ σ : SP s N, W (layerWire (12*N+2) (Fintype.card (SP s N)) 2 y (encP s N σ)) = true ↔
      PReach s b l p D N Ln Rn y σ)
    (hW : ∀ j < sizeX D N s, W (12*N+2+sizeP D N s+j) =
      evalG W (autoGate (12*N+2+sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (fun _ => 12*N+1)
        (labX s b l p D N) j)) :
    W (layerWire (12*N+2+sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (D+1) 0) = true ↔
      ∃ ρ : ℕ → SX s N, ∀ i ≤ D+1, okX s b l p D N i (ρ i) (ρ (i+1)) ∧
        XLab s b l p D N Bn Tn Ln Rn i (ρ i) (ρ (i+1)) := by
  rw [auto_sem W _ (Fintype.card (SX s N)) (2*s+2) (D+2) _ _ (cardX_pos s N) (by omega) hW (D+1)
    (by omega) 0 (cardX_pos s N)]
  rw [aval_run W _ (2*s+2) _ _ (D+1) 0 (cardX_pos s N)]
  have key := labX_iff s b l p D N hD W Bn Tn Ln Rn hW0 hW1 hB hT hPs
  constructor
  · rintro ⟨ρ, -, -, -, hρ⟩
    exact ⟨fun i => decX s N (ρ i), fun i hi => (key i hi (ρ i) (ρ (i+1))).1 (hρ i hi)⟩
  · rintro ⟨π, hπ⟩
    refine ⟨fun i => if i = D+2 then 0 else encX s N (π i), ?_, by simp, hW1, ?_⟩
    · intro i _
      show (if i = D+2 then 0 else ((encX s N (π i) : Fin _) : ℕ)) < _
      split_ifs
      · exact cardX_pos s N
      · exact (encX s N (π i)).isLt
    · intro i hi
      rw [key i hi]
      rcases Nat.lt_or_ge i (D+1) with h | h
      · simp only [if_neg (show i ≠ D+2 by omega), if_neg (show i+1 ≠ D+2 by omega), decX_encX]
        exact hπ i hi
      · obtain rfl : i = D+1 := by omega
        simp only [if_neg (show D+1 ≠ D+2 by omega), if_pos (show D+1+1 = D+2 by omega), decX_encX]
        obtain ⟨-, h2⟩ := hπ (D+1) le_rfl
        constructor
        · unfold okX
          rw [if_neg (by omega), if_neg (by omega)]
          trivial
        · unfold XLab at h2 ⊢
          rw [if_neg (by omega)] at h2 ⊢
          exact h2

theorem gate_ok (s b l p D N : ℕ) (hD : D = s*p+b) (hN : N = D+1) :
    ∀ j < sizeP D N s + sizeX D N s,
      (theGate s b l p D N j).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      (theGate s b l p D N j).inputs.length ≤ 2 ∧
      ∀ i ∈ (theGate s b l p D N j).inputs, i < 12*N+2+j := by
  intro j hj
  unfold theGate
  by_cases h : j < sizeP D N s
  · rw [if_pos h]
    refine autoGate_ok (12*N+2) (Fintype.card (SP s N)) 2 (D+1) (fun _ => 12*N+1) (labP s b l p D N)
      (cardP_pos s N) (by norm_num) (fun _ _ => by omega) ?_ j h
    intro t ht q _ q' _ k _
    unfold labP
    generalize col (cv (pcL (decP s N q')) + pu (decP s N q')) = c1
    generalize col (cv (pcR (decP s N q')) + pv (decP s N q')) = c2
    have := c1.isLt
    have := c2.isLt
    split_ifs <;> omega
  · rw [if_neg h]
    have hj' : j - sizeP D N s < sizeX D N s := by omega
    have hlab : ∀ t < D+2, ∀ q < Fintype.card (SX s N), ∀ q' < Fintype.card (SX s N), ∀ k < 2*s+2,
        labX s b l p D N t q q' k < 12*N+2+sizeP D N s := by
      intro t ht q _ q' _ k _
      unfold labX
      generalize xc (decX s N q') 0 = c1
      generalize xc (decX s N q') (2*s+1) = c2
      have := c1.isLt
      have := c2.isLt
      split_ifs with _ _ _ _ hk
      · omega
      · omega
      · omega
      · have hl := layerWire_lt (12*N+2) (Fintype.card (SP s N)) 2 (D+1) (cardP_pos s N)
          (row p b (k+1)) (by have := rowD s b p D hD k hk; omega) _ (encP s N (pst (decX s N q) k)).isLt
        have e : sizeP D N s = (D+1) * Fintype.card (SP s N) * Fintype.card (SP s N) * (2+1) := rfl
        omega
      · omega
      · omega
    obtain ⟨h1, h2, h3⟩ := autoGate_ok (12*N+2+sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (D+2)
      (fun _ => 12*N+1) (labX s b l p D N) (cardX_pos s N) (by omega) (fun _ _ => by omega) hlab _ hj'
    refine ⟨h1, h2, fun i hi => ?_⟩
    have := h3 i hi
    omega

theorem sem_core (s b l p D N : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s*p+b) (hN : N = D+1) (W : ℕ → Bool) (Bn Tn Ln Rn : ℕ → Fin 3 → Bool)
    (hW0 : W (12*N) = false) (hW1 : W (12*N+1) = true)
    (hB : ∀ t ≤ D, ∀ c : Fin 3, W (3*t+c.val) = Bn t c)
    (hT : ∀ t ≤ D, ∀ c : Fin 3, W (3*N+3*t+c.val) = Tn t c)
    (hL : ∀ t ≤ D, ∀ c : Fin 3, W (6*N+3*t+c.val) = Ln t c)
    (hR : ∀ t ≤ D, ∀ c : Fin 3, W (9*N+3*t+c.val) = Rn t c)
    (hg : ∀ j < sizeP D N s + sizeX D N s, W (12*N+2+j) = evalG W (theGate s b l p D N j)) :
    W (layerWire (12*N+2+sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (D+1) 0) = true ↔
      ∃ f : ℕ → ℕ → Fin 3, Good s b l p D Bn Tn Ln Rn f := by
  have hWP : ∀ j < sizeP D N s, W (12*N+2+j) =
      evalG W (autoGate (12*N+2) (Fintype.card (SP s N)) 2 (fun _ => 12*N+1) (labP s b l p D N) j) := by
    intro j hj
    rw [hg j (by omega)]
    unfold theGate
    rw [if_pos hj]
  have hWX : ∀ j < sizeX D N s, W (12*N+2+sizeP D N s+j) =
      evalG W (autoGate (12*N+2+sizeP D N s) (Fintype.card (SX s N)) (2*s+2) (fun _ => 12*N+1)
        (labX s b l p D N) j) := by
    intro j hj
    rw [add_assoc, hg (sizeP D N s + j) (by omega)]
    unfold theGate
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hPs := P_sem s b l p D N W Ln Rn hW0 hW1 hL hR hWP
  rw [X_sem s b l p D N hD W Bn Tn Ln Rn hW0 hW1 hB hT hPs hWX]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact charac_bwd s b l p D N hs hb hl hp hD hN Bn Tn Ln Rn ρ hρ
  · rintro ⟨f, hf⟩
    exact charac_fwd s b l p D N hs hb hl hp hD hN Bn Tn Ln Rn f hf

theorem sem_main (s b l p D : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (hp : p = b + l)
    (hD : D = s*p+b) (B T L R : Fin (D+1) → Fin 3 → Bool) :
    ((theCirc s b l p D (D+1)).wires (word (D+1) B ++ word (D+1) T ++ word (D+1) L ++ word (D+1) R ++
      [false, true])).getD (theCirc s b l p D (D+1)).output false = true ↔
    ∃ f : ℕ → ℕ → Fin 3, (∀ x ≤ D, ∀ y ≤ D, (x % p ≤ b ∨ y % p ≤ b) →
      (x < D → ((x+1) % p ≤ b ∨ y % p ≤ b) → f x y ≠ f (x+1) y) ∧
      (y < D → (x % p ≤ b ∨ (y+1) % p ≤ b) → f x y ≠ f x (y+1))) ∧
      ∀ j : Fin (D+1), B j (f j.val 0) = true ∧ T j (f j.val D) = true ∧
        L j (f 0 j.val) = true ∧ R j (f D j.val) = true := by
  obtain ⟨hlen, h0, h1, hbits⟩ := inputs_spec (D+1) B T L R
  have hG := gate_ok s b l p D (D+1) hD rfl
  obtain ⟨hin, hgt⟩ := wires_range (word (D+1) B ++ word (D+1) T ++ word (D+1) L ++ word (D+1) R ++
      [false, true]) (theGate s b l p D (D+1)) (sizeP D (D+1) s + sizeX D (D+1) s)
      (layerWire (12*(D+1)+2+sizeP D (D+1) s) (Fintype.card (SX s (D+1))) (2*s+2) (D+1) 0)
      (fun j hj => by rw [hlen]; exact (hG j hj).2.2)
  rw [hlen] at hin hgt
  let Bn : ℕ → Fin 3 → Bool := fun j c => if h : j < D+1 then B ⟨j, h⟩ c else false
  let Tn : ℕ → Fin 3 → Bool := fun j c => if h : j < D+1 then T ⟨j, h⟩ c else false
  let Ln : ℕ → Fin 3 → Bool := fun j c => if h : j < D+1 then L ⟨j, h⟩ c else false
  let Rn : ℕ → Fin 3 → Bool := fun j c => if h : j < D+1 then R ⟨j, h⟩ c else false
  have key := sem_core s b l p D (D+1) hs hb hl hp hD rfl
    (fun i => ((Circuit.mk ((List.range (sizeP D (D+1) s + sizeX D (D+1) s)).map (theGate s b l p D (D+1)))
      (layerWire (12*(D+1)+2+sizeP D (D+1) s) (Fintype.card (SX s (D+1))) (2*s+2) (D+1) 0)).wires
      (word (D+1) B ++ word (D+1) T ++ word (D+1) L ++ word (D+1) R ++ [false, true])).getD i false)
    Bn Tn Ln Rn
    (by beta_reduce; rw [hin _ (by omega)]; exact h0) (by beta_reduce; rw [hin _ (by omega)]; exact h1)
    (fun t ht c => by
      beta_reduce
      rw [hin _ (by omega)]
      simp only [Bn, dif_pos (show t < D+1 by omega)]
      exact (hbits ⟨t, by omega⟩ c).1)
    (fun t ht c => by
      beta_reduce
      rw [hin _ (by omega)]
      simp only [Tn, dif_pos (show t < D+1 by omega)]
      exact (hbits ⟨t, by omega⟩ c).2.1)
    (fun t ht c => by
      beta_reduce
      rw [hin _ (by omega)]
      simp only [Ln, dif_pos (show t < D+1 by omega)]
      exact (hbits ⟨t, by omega⟩ c).2.2.1)
    (fun t ht c => by
      beta_reduce
      rw [hin _ (by omega)]
      simp only [Rn, dif_pos (show t < D+1 by omega)]
      exact (hbits ⟨t, by omega⟩ c).2.2.2)
    hgt
  refine key.trans ?_
  constructor
  · rintro ⟨f, hf1, hf2⟩
    refine ⟨f, hf1, fun j => ?_⟩
    have := hf2 j.val (by omega)
    simp only [Bn, Tn, Ln, Rn, dif_pos j.isLt] at this
    exact this
  · rintro ⟨f, hf1, hf2⟩
    refine ⟨f, hf1, fun j hj => ?_⟩
    have := hf2 ⟨j, by omega⟩
    simp only [Bn, Tn, Ln, Rn, dif_pos (show j < D+1 by omega)]
    exact this

end PEqualNP.Outside.L_lib_1945

theorem PEqualNP.Outside.L_lib_1945 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (T : Nat → Nat → Prop) (f : Nat → Nat → Fin 3) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let k := s
  let J := Fin (D+1)
  let word := fun (A : J → Fin 3 → Bool) => (List.ofFn (fun j : J => List.ofFn (A j))).flatten
  let inputs := 12*(D+1)+2
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.output < inputs+C.size ∧ C.size ≤ (32*(D+1))^(12*(k+1)) ∧
    ∀ B T L R : J → Fin 3 → Bool,
      let ws := C.wires (word B ++ word T ++ word L ++ word R ++ [false,true])
      (ws.getD C.output false = true ↔ ∃ f : Nat → Nat → Fin 3, legal mesh f ∧
        ∀ j : J, B j (f j.val 0) = true ∧ T j (f j.val D) = true ∧
          L j (f 0 j.val) = true ∧ R j (f D j.val) = true) := by
  intro s b l hs hb hl p D mesh legal k J word inputs
  have hD : D = s*p+b := rfl
  have hG := PEqualNP.Outside.L_lib_1945.gate_ok s b l p D (D+1) hD rfl
  have hlen : (PEqualNP.Outside.L_lib_1945.theCirc s b l p D (D+1)).gates.length =
      PEqualNP.Outside.L_lib_1945.sizeP D (D+1) s + PEqualNP.Outside.L_lib_1945.sizeX D (D+1) s := by
    simp [PEqualNP.Outside.L_lib_1945.theCirc]
  refine ⟨PEqualNP.Outside.L_lib_1945.theCirc s b l p D (D+1), ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_lib_1945.theCirc, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    exact ⟨(hG j hj).1, (hG j hj).2.1⟩
  · intro j hj i hi
    rw [hlen] at hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt
        (PEqualNP.Outside.L_lib_1945.theCirc s b l p D (D+1)) j =
        PEqualNP.Outside.L_lib_1945.theGate s b l p D (D+1) j := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, PEqualNP.Outside.L_lib_1945.theCirc, hj]
    rw [e] at hi
    have := (hG j hj).2.2 i hi
    show i < 12*(D+1)+2+j
    exact this
  · have := PEqualNP.Outside.L_lib_1945.layerWire_lt
      (12*(D+1)+2+PEqualNP.Outside.L_lib_1945.sizeP D (D+1) s)
      (Fintype.card (PEqualNP.Outside.L_lib_1945.SX s (D+1))) (2*s+2) (D+2)
      (PEqualNP.Outside.L_lib_1945.cardX_pos s (D+1)) (D+1) (by omega) 0
      (PEqualNP.Outside.L_lib_1945.cardX_pos s (D+1))
    have e : PEqualNP.Outside.L_lib_1945.sizeX D (D+1) s = (D+2) *
      Fintype.card (PEqualNP.Outside.L_lib_1945.SX s (D+1)) *
      Fintype.card (PEqualNP.Outside.L_lib_1945.SX s (D+1)) * (2*s+2+1) := rfl
    show _ < 12*(D+1)+2 + (PEqualNP.Outside.L_lib_1945.theCirc s b l p D (D+1)).gates.length
    rw [hlen]
    exact lt_of_lt_of_le this (by omega)
  · show (PEqualNP.Outside.L_lib_1945.theCirc s b l p D (D+1)).gates.length ≤ (32*(D+1))^(12*(s+1))
    rw [hlen]
    exact PEqualNP.Outside.L_lib_1945.size_bound s b l p D (D+1) hs hb hl rfl hD rfl
  · intro B T L R ws
    exact PEqualNP.Outside.L_lib_1945.sem_main s b l p D hs hb hl rfl hD B T L R

