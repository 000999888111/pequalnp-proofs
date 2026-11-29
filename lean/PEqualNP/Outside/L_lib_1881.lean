import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1881

namespace P1


open PEqualNP.CircuitLowerBounds

-- =====================================================================
-- Section 1: Pure Nat Arithmetic Bounds
-- =====================================================================

private lemma fact_ge_pow2 : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := fact_ge_pow2 (k + 1) (by omega)
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ] at ih ⊢
    calc 2 ^ k * 2 ≤ ((k + 1) * k.factorial) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * ((k + 1) * k.factorial) := by ring
      _ ≤ (k + 1 + 1) * ((k + 1) * k.factorial) := Nat.mul_le_mul_right _ (by omega)

private lemma choose_mul_fact_le_pow (m k : ℕ) : m.choose k * k.factorial ≤ m ^ k := by
  have h1 : m.descFactorial k = k.factorial * m.choose k := Nat.descFactorial_eq_factorial_mul_choose m k
  have h2 : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
  rw [Nat.mul_comm, ← h1]; exact h2

private lemma sum_pow2_geom : ∀ s : ℕ, (∑ k ∈ Finset.range s, 2 ^ (k + 1)) + 2 = 2 ^ (s + 1)
  | 0 => by simp
  | s + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow2_geom s
    have hp : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by rw [pow_succ]; ring
    omega

private lemma succ_pow_le_three_mul_pow (s : ℕ) (hs : 1 ≤ s) : (s + 1) ^ s ≤ 3 * s ^ s := by
  have hmul : 2 ^ s * (s + 1) ^ s ≤ 2 ^ s * (3 * s ^ s) := by
    rw [add_comm s 1, add_pow]
    have hterm : ∀ k ∈ Finset.range (s + 1),
        2 ^ s * (1 ^ k * s ^ (s - k) * s.choose k) ≤
          (if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := by
      intro k hk
      have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [one_pow, one_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg hk0]
        have hf : 2 ^ (k - 1) ≤ k.factorial := fact_ge_pow2 k (by omega)
        have hc : s.choose k * k.factorial ≤ s ^ k := choose_mul_fact_le_pow s k
        have hstep : 2 ^ (k - 1) * (s ^ (s - k) * s.choose k) ≤ s ^ s := by
          calc 2 ^ (k - 1) * (s ^ (s - k) * s.choose k)
              = s ^ (s - k) * (s.choose k * 2 ^ (k - 1)) := by ring
            _ ≤ s ^ (s - k) * (s.choose k * k.factorial) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
            _ ≤ s ^ (s - k) * s ^ k := Nat.mul_le_mul_left _ hc
            _ = s ^ ((s - k) + k) := (pow_add s (s - k) k).symm
            _ = s ^ s := by rw [Nat.sub_add_cancel hks]
        have hpow : 2 ^ s = 2 ^ (s + 1 - k) * 2 ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc]
        exact Nat.mul_le_mul_left (2 ^ (s + 1 - k)) hstep
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    have hcoeff : (∑ k ∈ Finset.range (s + 1), if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) ≤ 3 * 2 ^ s := by
      rw [Finset.sum_range_succ']
      simp only [ite_true]
      have hrest : (∑ k ∈ Finset.range s, if k + 1 = 0 then 2 ^ s else 2 ^ (s + 1 - (k + 1))) =
          ∑ k ∈ Finset.range s, 2 ^ (s - k) :=
        Finset.sum_congr rfl fun k _ => by simp
      rw [hrest]
      have hrev : (∑ k ∈ Finset.range s, 2 ^ (s - k)) = ∑ k ∈ Finset.range s, 2 ^ (k + 1) := by
        have := Finset.sum_range_reflect (fun k => 2 ^ (k + 1)) s
        rw [← this]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt := Finset.mem_range.mp hk
        congr 1; omega
      rw [hrev]
      have hg := sum_pow2_geom s
      have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      omega
    calc 2 ^ s * ∑ k ∈ Finset.range (s + 1), 1 ^ k * s ^ (s - k) * s.choose k
        = ∑ k ∈ Finset.range (s + 1), 2 ^ s * (1 ^ k * s ^ (s - k) * s.choose k) := Finset.mul_sum ..
      _ ≤ (∑ k ∈ Finset.range (s + 1), if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := hsum
      _ ≤ (3 * 2 ^ s) * s ^ s := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ s * (3 * s ^ s) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma pow_self_le_three_pow_mul_fact : ∀ s : ℕ, s ^ s ≤ 3 ^ s * s.factorial
  | 0 => by simp
  | s + 1 => by
    by_cases hs : s = 0
    · subst hs; simp
    · have ih := pow_self_le_three_pow_mul_fact s
      have h3 := succ_pow_le_three_mul_pow s (by omega)
      calc (s + 1) ^ (s + 1) = (s + 1) * (s + 1) ^ s := by rw [pow_succ]; ring
        _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ h3
        _ ≤ (s + 1) * (3 * (3 ^ s * s.factorial)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (s + 1) * (s + 1).factorial := by rw [pow_succ, Nat.factorial_succ]; ring

private lemma choose_mul_le_pow (s E : ℕ) (hs : 1 ≤ s) : (s * E).choose s ≤ (3 * E) ^ s := by
  have hpos : 0 < s.factorial * s ^ s := Nat.mul_pos (Nat.factorial_pos s) (Nat.pow_pos (by omega))
  have h1 : (s * E).choose s * (s.factorial * s ^ s) ≤ (3 * E) ^ s * (s.factorial * s ^ s) := by
    calc (s * E).choose s * (s.factorial * s ^ s)
        = ((s * E).choose s * s.factorial) * s ^ s := by ring
      _ ≤ (s * E) ^ s * s ^ s := Nat.mul_le_mul_right _ (choose_mul_fact_le_pow (s * E) s)
      _ ≤ (s * E) ^ s * (3 ^ s * s.factorial) := Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_fact s)
      _ = (3 * E) ^ s * (s.factorial * s ^ s) := by rw [mul_pow, mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right h1 hpos

private lemma choose_mono_half (n : ℕ) : ∀ (a b : ℕ), a ≤ b → 2 * b ≤ n → n.choose a ≤ n.choose b := by
  intro a b hab h2b
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact le_refl _
    · have h1 := ih (by omega) (by omega)
      have hstep : n.choose k ≤ n.choose (k + 1) := by
        have heq := Nat.choose_succ_right_eq n k
        have hle : k + 1 ≤ n - k := by omega
        have hmul : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
          rw [heq]; exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
      exact le_trans h1 hstep

private lemma pow2_ge_cube (h : ℕ) (hh : 200 ≤ h) : h ^ 3 ≤ 2 ^ (h / 2) := by
  have haux : ∀ k : ℕ, 100 ≤ k → (2 * k + 1) ^ 3 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 100
      · have hm99 : m = 99 := by omega
        subst hm99
        have h1 : (2 * (99 + 1) + 1) ^ 3 ≤ 2 ^ 24 := by decide
        have h2 : 2 ^ 24 ≤ 2 ^ (99 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h1 h2
      · have hm' : 100 ≤ m := by omega
        have ihm := ih hm'
        have hstep : (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := by
          have e1 : (2 * (m + 1) + 1) ^ 3 = 8 * m ^ 3 + 36 * m ^ 2 + 54 * m + 27 := by ring
          have e2 : 2 * (2 * m + 1) ^ 3 = 16 * m ^ 3 + 24 * m ^ 2 + 12 * m + 2 := by ring
          have hsq : 100 * m ≤ m ^ 2 := by rw [pow_two]; nlinarith
          have hcu : 100 * m ^ 2 ≤ m ^ 3 := by rw [pow_succ m 2]; nlinarith
          omega
        calc (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := hstep
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ihm
          _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hk : 100 ≤ h / 2 := by omega
  have hle : h ≤ 2 * (h / 2) + 1 := by omega
  exact le_trans (Nat.pow_le_pow_left hle 3) (haux (h / 2) hk)

private lemma le_pow2_div8 (h : ℕ) (hh : 200 ≤ h) : h ≤ 2 ^ (h / 8) := by
  have haux : ∀ k : ℕ, 25 ≤ k → 8 * k + 7 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 25
      · have hm24 : m = 24 := by omega
        subst hm24
        have h1 : 8 * (24 + 1) + 7 ≤ 2 ^ 8 := by decide
        have h2 : 2 ^ 8 ≤ 2 ^ (24 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h1 h2
      · have ihm := ih (by omega)
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
  exact le_trans (by omega) (haux (h / 8) (by omega))

private lemma sum_div_pow2_le : ∀ a b : ℕ, (∑ i ∈ Finset.range a, b / 2 ^ (i + 1)) ≤ b
  | 0, _ => by simp
  | a + 1, b => by
    rw [Finset.sum_range_succ']
    have hshift : (∑ i ∈ Finset.range a, b / 2 ^ (i + 1 + 1)) =
        ∑ i ∈ Finset.range a, (b / 2) / 2 ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hshift]
    have ih := sum_div_pow2_le a (b / 2)
    simp only [zero_add, pow_one]
    omega

private lemma two_mul_add_two_le : ∀ m : ℕ, 2 * m + 2 ≤ 4 * 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_add_two_le m
    have hp : 4 * 2 ^ (m + 1) = 2 * (4 * 2 ^ m) := by rw [pow_succ]; ring
    omega

-- =====================================================================
-- Section 2: OR2 Circuit Semantics (Support & Level Tracking)
-- =====================================================================

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private def OR2Gate (bound : ℕ) (g : Gate) : Prop :=
  g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ u ∈ g.inputs, u < bound

private def OR2Good (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, OR2Gate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma or2Good_nil (m : ℕ) : OR2Good m [] := by
  intro j hj; simp at hj

private lemma or2Good_single {m u v : ℕ} (hu : u < m) (hv : v < m) :
    OR2Good m [⟨GateOp.or, [u, v]⟩] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  refine ⟨rfl, rfl, fun w hw => ?_⟩
  simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

private lemma or2Good_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : OR2Good m gs1) (h2 : OR2Good (m + gs1.length) gs2) :
    OR2Good m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]; exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private def suppStep {n : ℕ} (s : List (Finset (Fin (2 * n)))) (g : Gate) :
    List (Finset (Fin (2 * n))) :=
  s ++ [g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅]

private def suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    List (Finset (Fin (2 * n))) :=
  gs.foldl suppStep s

private def initSupp (n : ℕ) : List (Finset (Fin (2 * n))) :=
  List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n))))

private lemma suppFrom_append {n : ℕ} (gs1 gs2 : List Gate) (s : List (Finset (Fin (2 * n)))) :
    suppFrom (gs1 ++ gs2) s = suppFrom gs2 (suppFrom gs1 s) := by
  simp [suppFrom, List.foldl_append]

private lemma suppFrom_prefix {n : ℕ} (gs : List Gate) : ∀ s : List (Finset (Fin (2 * n))),
    ∃ t : List (Finset (Fin (2 * n))), suppFrom gs s = s ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro s; exact ⟨[], by simp [suppFrom], rfl⟩
  | cons g gs ih =>
    intro s
    obtain ⟨t, ht, hl⟩ := ih (suppStep s g)
    refine ⟨g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅ :: t, ?_, by simp [hl]⟩
    have hstep : suppFrom (g :: gs) s = suppFrom gs (suppStep s g) := rfl
    rw [hstep, ht]; simp [suppStep]

private lemma length_suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom gs s).length = s.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := suppFrom_prefix gs s
  rw [ht]; simp [hl]

private lemma getD_suppFrom_lt {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) (i : ℕ)
    (h : i < s.length) : (suppFrom gs s).getD i ∅ = s.getD i ∅ := by
  obtain ⟨t, ht, _⟩ := suppFrom_prefix gs s
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_suppFrom_or2 {n : ℕ} (u v : ℕ) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom [⟨GateOp.or, [u, v]⟩] s).getD s.length ∅ = s.getD u ∅ ∪ s.getD v ∅ := by
  have h : suppFrom [⟨GateOp.or, [u, v]⟩] s = s ++ [∅ ∪ s.getD u ∅ ∪ s.getD v ∅] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private def levelStep (lv : List ℕ) (g : Gate) : List ℕ :=
  lv ++ [(g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1]

private def levelFrom (gs : List Gate) (lv : List ℕ) : List ℕ :=
  gs.foldl levelStep lv

private def initLevel (n : ℕ) : List ℕ := List.replicate (2 * n) 0

private lemma levelFrom_append (gs1 gs2 : List Gate) (lv : List ℕ) :
    levelFrom (gs1 ++ gs2) lv = levelFrom gs2 (levelFrom gs1 lv) := by
  simp [levelFrom, List.foldl_append]

private lemma levelFrom_prefix (gs : List Gate) : ∀ lv : List ℕ,
    ∃ t : List ℕ, levelFrom gs lv = lv ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro lv; exact ⟨[], by simp [levelFrom], rfl⟩
  | cons g gs ih =>
    intro lv
    obtain ⟨t, ht, hl⟩ := ih (levelStep lv g)
    refine ⟨((g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1) :: t, ?_, by simp [hl]⟩
    have hstep : levelFrom (g :: gs) lv = levelFrom gs (levelStep lv g) := rfl
    rw [hstep, ht]; simp [levelStep]

private lemma length_levelFrom (gs : List Gate) (lv : List ℕ) :
    (levelFrom gs lv).length = lv.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := levelFrom_prefix gs lv
  rw [ht]; simp [hl]

private lemma getD_levelFrom_lt (gs : List Gate) (lv : List ℕ) (i : ℕ) (h : i < lv.length) :
    (levelFrom gs lv).getD i 0 = lv.getD i 0 := by
  obtain ⟨t, ht, _⟩ := levelFrom_prefix gs lv
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_levelFrom_or2 (u v : ℕ) (lv : List ℕ) :
    (levelFrom [⟨GateOp.or, [u, v]⟩] lv).getD lv.length 0 = max (lv.getD u 0) (lv.getD v 0) + 1 := by
  have h : levelFrom [⟨GateOp.or, [u, v]⟩] lv = lv ++ [max (max 0 (lv.getD u 0)) (lv.getD v 0) + 1] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma wiresFrom_unit_eq_supp_aux {n : ℕ} (l : Fin (2 * n)) :
    ∀ (gs : List Gate) (w : List Bool) (s : List (Finset (Fin (2 * n)))),
      w.length = s.length → OR2Good w.length gs →
      (∀ i < w.length, w.getD i false = decide (l ∈ s.getD i ∅)) →
      ∀ i < w.length + gs.length,
        (wiresFrom gs w).getD i false = decide (l ∈ (suppFrom gs s).getD i ∅)
  | [], w, s, _, _, hw, i, hi => by simp only [List.length_nil, add_zero] at hi; exact hw i hi
  | g :: gs, w, s, hlen, hgood, hw, i, hi => by
    have hg0 : OR2Gate w.length g := by
      have := hgood 0 (by simp); simpa using this
    obtain ⟨hop, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hu : u < w.length := hin u (by simp [huv])
    have hv : v < w.length := hin v (by simp [huv])
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, wiresFrom_append, suppFrom_append]
    set w1 := wiresFrom [g] w
    set s1 := suppFrom [g] s
    have hw1_len : w1.length = w.length + 1 := by rw [length_wiresFrom]; simp
    have hs1_len : s1.length = s.length + 1 := by rw [length_suppFrom]; simp
    have hgood2 : OR2Good w1.length gs := by
      intro j hj
      have := hgood (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      have hadd : w.length + (j + 1) = w1.length + j := by omega
      rw [← hadd]; exact this
    have hw1 : ∀ k < w1.length, w1.getD k false = decide (l ∈ s1.getD k ∅) := by
      intro k hk
      by_cases hlt : k < w.length
      · rw [getD_wiresFrom_lt [g] w k hlt, getD_suppFrom_lt [g] s k (by omega), hw k hlt]
      · have hkeq : k = w.length := by omega
        subst hkeq
        have hstepw : w1 = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
        have hsteps : s1 = s ++ [g.inputs.foldl (fun acc x => acc ∪ s.getD x ∅) ∅] := rfl
        rw [hstepw, getD_append_right _ _ _ _ (le_refl _)]
        rw [hsteps, getD_append_right _ _ _ _ (by omega)]
        have hsub : w.length - s.length = 0 := by omega
        rw [Nat.sub_self, hsub]
        simp only [List.getD_cons_zero, hop, huv, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, Bool.or_false, id_eq, List.foldl_cons, List.foldl_nil,
          Finset.empty_union, Finset.mem_union]
        rw [hw u hu, hw v hv]
        by_cases hdu : l ∈ s.getD u ∅ <;> by_cases hdv : l ∈ s.getD v ∅ <;> simp [hdu, hdv]
    exact wiresFrom_unit_eq_supp_aux l gs w1 s1 (by omega) hgood2 hw1 i (by simp at hi; omega)

private lemma wiresFrom_unit_eq_supp {n : ℕ} (gs : List Gate) (hgood : OR2Good (2 * n) gs)
    (l : Fin (2 * n)) (w : ℕ) (hw : w < 2 * n + gs.length) :
    (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
      decide (l ∈ (suppFrom gs (initSupp n)).getD w ∅) := by
  apply wiresFrom_unit_eq_supp_aux l gs _ (initSupp n) (by simp [initSupp]) (by simpa using hgood)
  · intro i hi
    simp only [List.length_ofFn] at hi
    rw [getD_ofFn _ i false hi]
    have hget : (initSupp n).getD i ∅ = {⟨i, hi⟩} := by
      dsimp only [initSupp]; exact getD_ofFn _ i ∅ hi
    rw [hget]
    simp only [Finset.mem_singleton]
    by_cases h : (⟨i, hi⟩ : Fin (2 * n)) = l
    · rw [h]
    · have h' : l ≠ ⟨i, hi⟩ := Ne.symm h
      simp [h, h']
  · simpa using hw

private lemma levelFrom_strict_aux : ∀ (gs : List Gate) (lv : List ℕ),
    OR2Good lv.length gs →
    ∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs,
      (levelFrom gs lv).getD w 0 < (levelFrom gs lv).getD (lv.length + j) 0
  | [], _, _, j, hj, _, _ => by simp at hj
  | g :: gs, lv, hgood, j, hj, w, hw => by
    have hg0 : OR2Gate lv.length g := by have := hgood 0 (by simp); simpa using this
    obtain ⟨_, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, levelFrom_append]
    set lv1 := levelFrom [g] lv
    have hlv1_len : lv1.length = lv.length + 1 := by rw [length_levelFrom]; simp
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, add_zero] at hw ⊢
      have hwlt : w < lv.length := hin w hw
      rw [getD_levelFrom_lt gs lv1 w (by omega), getD_levelFrom_lt [g] lv w hwlt,
        getD_levelFrom_lt gs lv1 lv.length (by omega)]
      have hstepl : lv1 = lv ++ [(g.inputs.foldl (fun acc x => max acc (lv.getD x 0)) 0) + 1] := rfl
      rw [hstepl, getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero, huv]
      simp only [huv, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.foldl_cons, List.foldl_nil]
      rcases hw with rfl | rfl <;> omega
    | succ k =>
      simp only [List.getD_cons_succ] at hw
      have hk : k < gs.length := by simp at hj; omega
      have hgood2 : OR2Good lv1.length gs := by
        intro j' hj'
        have := hgood (j' + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        have hadd : lv.length + (j' + 1) = lv1.length + j' := by omega
        rw [← hadd]; exact this
      have hadd : lv.length + (k + 1) = lv1.length + k := by omega
      rw [hadd]
      exact levelFrom_strict_aux gs lv1 hgood2 k hk w hw

private def AllLvLe (h : ℕ) (lv : List ℕ) : Prop :=
  ∀ w < lv.length, lv.getD w 0 ≤ h

private lemma allLvLe_init (n h : ℕ) : AllLvLe h (initLevel n) := by
  intro w hw
  simp only [initLevel, List.length_replicate] at hw
  simp [initLevel, List.getD, List.getElem?_replicate, hw]

private lemma allLvLe_or2 {h u v : ℕ} {lv : List ℕ}
    (hlv : AllLvLe h lv) (hu : lv.getD u 0 < h) (hv : lv.getD v 0 < h) :
    AllLvLe h (levelFrom [⟨GateOp.or, [u, v]⟩] lv) := by
  intro w hw
  rw [length_levelFrom] at hw; simp only [List.length_cons, List.length_nil] at hw
  by_cases hlt : w < lv.length
  · rw [getD_levelFrom_lt _ _ _ hlt]; exact hlv w hlt
  · have hweq : w = lv.length := by omega
    subst hweq; rw [getD_levelFrom_or2]; omega

-- =====================================================================
-- Section 3: Exact Carry-Pairing Combiner
-- =====================================================================

private def unionSupp {n : ℕ} (s : List (Finset (Fin (2 * n)))) (ws : List ℕ) : Finset (Fin (2 * n)) :=
  ws.foldl (fun acc w => acc ∪ s.getD w ∅) ∅

private lemma unionSupp_nil {n : ℕ} (s : List (Finset (Fin (2 * n)))) :
    unionSupp s [] = ∅ := rfl

private lemma unionSupp_cons {n : ℕ} (s : List (Finset (Fin (2 * n)))) (w : ℕ) (ws : List ℕ) :
    unionSupp s (w :: ws) = s.getD w ∅ ∪ unionSupp s ws := by
  have haux : ∀ (acc : Finset (Fin (2 * n))) (l : List ℕ),
      l.foldl (fun a x => a ∪ s.getD x ∅) acc = acc ∪ l.foldl (fun a x => a ∪ s.getD x ∅) ∅ := by
    intro acc l; induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Finset.empty_union]
      rw [ih (acc ∪ s.getD x ∅), ih (s.getD x ∅), Finset.union_assoc]
  dsimp only [unionSupp]
  simp only [List.foldl_cons, Finset.empty_union]
  exact haux (s.getD w ∅) ws

private lemma unionSupp_append {n : ℕ} (s : List (Finset (Fin (2 * n)))) (l1 l2 : List ℕ) :
    unionSupp s (l1 ++ l2) = unionSupp s l1 ∪ unionSupp s l2 := by
  induction l1 with
  | nil => simp [unionSupp_nil]
  | cons x xs ih => simp [unionSupp_cons, ih, Finset.union_assoc]

private lemma unionSupp_congr {n : ℕ} (s1 s2 : List (Finset (Fin (2 * n)))) (ws : List ℕ)
    (h : ∀ w ∈ ws, s1.getD w ∅ = s2.getD w ∅) : unionSupp s1 ws = unionSupp s2 ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [unionSupp_cons, unionSupp_cons, h x List.mem_cons_self,
      ih (fun w hw => h w (List.mem_cons_of_mem x hw))]

private def pairList : List ℕ → ℕ → (List Gate × List ℕ × List ℕ)
  | [], _ => ([], [], [])
  | [a], _ => ([], [], [a])
  | a :: b :: rest, m =>
      let r := pairList rest (m + 1)
      (⟨GateOp.or, [a, b]⟩ :: r.1, m :: r.2.1, r.2.2)

private lemma pairList_props {n : ℕ} (h k : ℕ) (hk : k < h) :
    ∀ (ws : List ℕ) (m : ℕ), (∀ u ∈ ws, u < m) →
      (pairList ws m).1.length = ws.length / 2 ∧
      (pairList ws m).2.1.length = ws.length / 2 ∧
      (pairList ws m).2.2.length = ws.length % 2 ∧
      OR2Good m (pairList ws m).1 ∧
      (∀ v ∈ (pairList ws m).2.1, v < m + (pairList ws m).1.length) ∧
      (∀ u ∈ (pairList ws m).2.2, u ∈ ws) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv → (∀ u ∈ ws, lv.getD u 0 ≤ k) →
        AllLvLe h (levelFrom (pairList ws m).1 lv) ∧
        (∀ v ∈ (pairList ws m).2.1, (levelFrom (pairList ws m).1 lv).getD v 0 ≤ k + 1) ∧
        unionSupp (suppFrom (pairList ws m).1 s) ((pairList ws m).2.1 ++ (pairList ws m).2.2) =
          unionSupp s ws
  | [], m, _ => ⟨rfl, rfl, rfl, or2Good_nil m, fun _ h1 => by simp [pairList] at h1,
      fun _ h1 => by simp [pairList] at h1,
      fun _ _ _ _ hlv _ => ⟨hlv, fun _ h1 => by simp [pairList] at h1, rfl⟩⟩
  | [a], m, _ => ⟨by simp [pairList], by simp [pairList], by simp [pairList], or2Good_nil m, fun _ h1 => by simp [pairList] at h1,
      fun _ h1 => by simpa [pairList] using h1,
      fun s _ _ _ hlv _ => ⟨hlv, fun _ h1 => by simp [pairList] at h1, by simp [pairList, suppFrom]⟩⟩
  | a :: b :: rest, m, hws => by
    have ha : a < m := hws a List.mem_cons_self
    have hb : b < m := hws b (List.mem_cons_of_mem a List.mem_cons_self)
    have hrest : ∀ u ∈ rest, u < m + 1 := fun u hu =>
      lt_trans (hws u (List.mem_cons_of_mem a (List.mem_cons_of_mem b hu))) (Nat.lt_succ_self m)
    have ih := pairList_props (n := n) h k hk rest (m + 1) hrest
    set r := pairList rest (m + 1)
    have hgs : (pairList (a :: b :: rest) m).1 = [⟨GateOp.or, [a, b]⟩] ++ r.1 := rfl
    have hp : (pairList (a :: b :: rest) m).2.1 = m :: r.2.1 := rfl
    have hl : (pairList (a :: b :: rest) m).2.2 = r.2.2 := rfl
    refine ⟨by rw [hgs]; simp [ih.1]; omega,
      by rw [hp]; simp [ih.2.1]; omega,
      by rw [hl]; simp [ih.2.2.1]; omega,
      by rw [hgs]; exact or2Good_append (or2Good_single ha hb) (by simpa using ih.2.2.2.1),
      ?_, ?_, ?_⟩
    · intro v hv
      rw [hp] at hv; rw [hgs, List.length_append]
      rcases List.mem_cons.mp hv with rfl | hvr
      · simp
      · have := ih.2.2.2.2.1 v hvr; simp at *; omega
    · intro u hu
      rw [hl] at hu
      exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (ih.2.2.2.2.2.1 u hu))
    · intro s lv hs hlv hAll hklv
      rw [hgs, hp, hl, levelFrom_append, suppFrom_append]
      set s1 := suppFrom [⟨GateOp.or, [a, b]⟩] s
      set lv1 := levelFrom [⟨GateOp.or, [a, b]⟩] lv
      have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
      have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
      have ha_lv : lv.getD a 0 ≤ k := hklv a List.mem_cons_self
      have hb_lv : lv.getD b 0 ≤ k := hklv b (List.mem_cons_of_mem a List.mem_cons_self)
      have hAll1 : AllLvLe h lv1 := allLvLe_or2 hAll (by omega) (by omega)
      have hklv1 : ∀ u ∈ rest, lv1.getD u 0 ≤ k := by
        intro u hu
        have hult : u < lv.length := by rw [hlv]; exact hws u (List.mem_cons_of_mem a (List.mem_cons_of_mem b hu))
        rw [getD_levelFrom_lt _ _ _ hult]
        exact hklv u (List.mem_cons_of_mem a (List.mem_cons_of_mem b hu))
      have ih2 := ih.2.2.2.2.2.2 s1 lv1 hs1_len hlv1_len hAll1 hklv1
      refine ⟨ih2.1, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with hv0 | hvr
        · rw [hv0, getD_levelFrom_lt r.1 lv1 m (by omega)]
          have hm : m = lv.length := hlv.symm
          rw [hm, getD_levelFrom_or2]; omega
        · exact ih2.2.1 v hvr
      · rw [List.cons_append, unionSupp_cons]
        have hm_lt : m < s1.length := by omega
        rw [getD_suppFrom_lt r.1 s1 m hm_lt]
        have hm : m = s.length := hs.symm
        rw [hm, getD_suppFrom_or2, ih2.2.2]
        have hcongr : unionSupp s1 rest = unionSupp s rest :=
          unionSupp_congr s1 s rest fun u hu =>
            getD_suppFrom_lt _ _ _ (by rw [hs]; exact hws u (List.mem_cons_of_mem a (List.mem_cons_of_mem b hu)))
        rw [hcongr, unionSupp_cons, unionSupp_cons, Finset.union_assoc]

private def kraftTail : List (List ℕ) → ℕ
  | [] => 0
  | b :: bs => b.length + 2 * kraftTail bs

private def kraft (cur : List ℕ) (rem : List (List ℕ)) : ℕ :=
  cur.length + 2 * kraftTail rem

private def totalWires (cur : List ℕ) (rem : List (List ℕ)) : ℕ :=
  cur.length + (rem.map List.length).sum

private def carryCombine : List ℕ → List (List ℕ) → ℕ → (List Gate × ℕ)
  | cur, [], _ => ([], cur.headD 0)
  | cur, next :: rest, m =>
      if cur.length = 1 ∧ (next :: rest).all List.isEmpty then
        ([], cur.headD 0)
      else
        let r := pairList cur m
        let m1 := m + r.1.length
        let nextCur := r.2.1 ++ r.2.2 ++ next
        let r2 := carryCombine nextCur rest m1
        (r.1 ++ r2.1, r2.2)

private lemma carryCombine_props {n : ℕ} (h : ℕ) :
    ∀ (rem : List (List ℕ)) (k : ℕ) (cur : List ℕ) (m : ℕ),
      k + rem.length = h →
      1 ≤ totalWires cur rem →
      kraft cur rem ≤ 2 ^ rem.length →
      (∀ u ∈ cur, u < m) →
      (∀ b ∈ rem, ∀ u ∈ b, u < m) →
      (carryCombine cur rem m).1.length ≤ totalWires cur rem ∧
      OR2Good m (carryCombine cur rem m).1 ∧
      (carryCombine cur rem m).2 < m + (carryCombine cur rem m).1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ u ∈ cur, lv.getD u 0 ≤ k) →
        (∀ idx : ℕ, (hidx : idx < rem.length) → ∀ u ∈ rem[idx], lv.getD u 0 ≤ k + idx + 1) →
        AllLvLe h (levelFrom (carryCombine cur rem m).1 lv) ∧
        (suppFrom (carryCombine cur rem m).1 s).getD (carryCombine cur rem m).2 ∅ =
          unionSupp s (cur ++ rem.flatten) ∧
        ∀ d : ℕ, kraft cur rem ≤ 2 ^ d →
          (levelFrom (carryCombine cur rem m).1 lv).getD (carryCombine cur rem m).2 0 ≤ k + d
  | [], k, cur, m, hkh, htot, hkr, hcur_lt, _ => by
    dsimp only [carryCombine, totalWires, kraft, kraftTail] at htot hkr ⊢
    simp only [List.map_nil, List.sum_nil, add_zero, mul_zero, List.length_nil, pow_zero] at htot hkr
    have hlen1 : cur.length = 1 := by omega
    cases cur with
    | nil => simp at hlen1
    | cons a tl =>
      have htl : tl = [] := by simpa using hlen1
      subst htl
      refine ⟨by simp, or2Good_nil m, by simpa using hcur_lt a List.mem_cons_self,
        fun s lv _ _ hAll hklv _ => ⟨hAll, by simp [suppFrom, unionSupp_cons, unionSupp_nil], fun d _ => ?_⟩⟩
      have := hklv a List.mem_cons_self
      simp only [levelFrom, List.foldl_nil, List.headD_cons]
      omega
  | next :: rest, k, cur, m, hkh, htot, hkr, hcur_lt, hrem_lt => by
    by_cases hstop : cur.length = 1 ∧ (next :: rest).all List.isEmpty
    · have hcc : carryCombine cur (next :: rest) m = ([], cur.headD 0) := by
        dsimp only [carryCombine]; rw [if_pos hstop]
      rw [hcc]
      cases cur with
      | nil => simp at hstop
      | cons a tl =>
        have htl : tl = [] := by simpa using hstop.1
        subst htl
        have hflat : (next :: rest).flatten = [] := by
          have hall := List.all_eq_true.mp hstop.2
          rw [List.flatten_eq_nil_iff]
          intro b hb
          exact List.isEmpty_iff.mp (hall b hb)
        refine ⟨by simp, or2Good_nil m, by simpa using hcur_lt a List.mem_cons_self,
          fun s lv _ _ hAll hklv _ => ⟨hAll, by simp [suppFrom, hflat, unionSupp_cons, unionSupp_nil], fun d _ => ?_⟩⟩
        have := hklv a List.mem_cons_self
        simp only [levelFrom, List.foldl_nil, List.headD_cons]
        omega
    · have hcc : carryCombine cur (next :: rest) m =
          let r := pairList cur m
          let m1 := m + r.1.length
          let nextCur := r.2.1 ++ r.2.2 ++ next
          let r2 := carryCombine nextCur rest m1
          (r.1 ++ r2.1, r2.2) := by
        dsimp only [carryCombine]; rw [if_neg hstop]
      rw [hcc]
      have hk_lt : k < h := by simp at hkh; omega
      have hp := pairList_props (n := n) h k hk_lt cur m hcur_lt
      set r := pairList cur m
      set m1 := m + r.1.length
      set nextCur := r.2.1 ++ r.2.2 ++ next
      have hnc_len : nextCur.length = (cur.length + 1) / 2 + next.length := by
        simp only [nextCur, List.length_append, hp.2.1, hp.2.2.1]; omega
      have htot_next : totalWires nextCur rest + r.1.length = totalWires cur (next :: rest) := by
        dsimp only [totalWires]; simp only [List.map_cons, List.sum_cons, hnc_len, hp.1]; omega
      have htot1 : 1 ≤ totalWires nextCur rest := by
        have : cur.length / 2 < cur.length ∨ cur.length = 0 := by omega
        dsimp only [totalWires] at htot ⊢
        simp only [List.map_cons, List.sum_cons] at htot
        omega
      have hkr_step : ∀ d : ℕ, 1 ≤ d → kraft cur (next :: rest) ≤ 2 ^ d → kraft nextCur rest ≤ 2 ^ (d - 1) := by
        intro d hd hkd
        have hp2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have hd1 : d = (d - 1) + 1 := by omega
          calc 2 ^ d = 2 ^ ((d - 1) + 1) := by rw [← hd1]
            _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
        dsimp only [kraft, kraftTail] at hkd ⊢
        rw [hnc_len]
        omega
      have hkr_next : kraft nextCur rest ≤ 2 ^ rest.length := by
        have := hkr_step (rest.length + 1) (by omega) (by simpa using hkr)
        simpa using this
      have hnc_lt : ∀ u ∈ nextCur, u < m1 := by
        intro u hu
        simp only [nextCur, List.mem_append] at hu
        rcases hu with (h1 | h2) | h3
        · exact hp.2.2.2.2.1 u h1
        · exact lt_of_lt_of_le (hcur_lt u (hp.2.2.2.2.2.1 u h2)) (Nat.le_add_right ..)
        · exact lt_of_lt_of_le (hrem_lt next List.mem_cons_self u h3) (Nat.le_add_right ..)
      have hrest_lt : ∀ b ∈ rest, ∀ u ∈ b, u < m1 := fun b hb u hu =>
        lt_of_lt_of_le (hrem_lt b (List.mem_cons_of_mem next hb) u hu) (Nat.le_add_right ..)
      have ih := carryCombine_props (n := n) h rest (k + 1) nextCur m1 (by simp at hkh; omega)
        htot1 hkr_next hnc_lt hrest_lt
      set r2 := carryCombine nextCur rest m1
      refine ⟨by change (r.1 ++ r2.1).length ≤ _; rw [List.length_append]; have := ih.1; omega,
        or2Good_append hp.2.2.2.1 ih.2.1,
        by rw [List.length_append, ← Nat.add_assoc]; exact ih.2.2.1, ?_⟩
      intro s lv hs hlv hAll hklv hremlv
      rw [levelFrom_append, suppFrom_append]
      have hp2 := hp.2.2.2.2.2.2 s lv hs hlv hAll hklv
      set s1 := suppFrom r.1 s
      set lv1 := levelFrom r.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hnc_lv : ∀ u ∈ nextCur, lv1.getD u 0 ≤ k + 1 := by
        intro u hu
        simp only [nextCur, List.mem_append] at hu
        rcases hu with (h1 | h2) | h3
        · exact hp2.2.1 u h1
        · have hu_cur := hp.2.2.2.2.2.1 u h2
          rw [getD_levelFrom_lt r.1 lv u (by rw [hlv]; exact hcur_lt u hu_cur)]
          have := hklv u hu_cur; omega
        · rw [getD_levelFrom_lt r.1 lv u (by rw [hlv]; exact hrem_lt next List.mem_cons_self u h3)]
          have := hremlv 0 (by simp) u h3
          simpa using this
      have hrest_lv : ∀ idx : ℕ, (hidx : idx < rest.length) → ∀ u ∈ rest[idx], lv1.getD u 0 ≤ k + 1 + idx + 1 := by
        intro idx hidx u hu
        have hmem_rest : rest[idx] ∈ rest := List.getElem_mem hidx
        rw [getD_levelFrom_lt r.1 lv u (by rw [hlv]; exact hrem_lt _ (List.mem_cons_of_mem next hmem_rest) u hu)]
        have := hremlv (idx + 1) (by simp; omega) u (by simpa using hu)
        omega
      have ih2 := ih.2.2.2 s1 lv1 hs1_len hlv1_len hp2.1 hnc_lv hrest_lv
      refine ⟨ih2.1, ?_, ?_⟩
      · rw [ih2.2.1]
        simp only [nextCur, List.flatten_cons, List.append_assoc]
        rw [unionSupp_append, unionSupp_append, unionSupp_append, unionSupp_append,
          ← Finset.union_assoc, ← unionSupp_append s1 r.2.1 r.2.2, hp2.2.2]
        have hc1 : unionSupp s1 next = unionSupp s next :=
          unionSupp_congr s1 s next fun u hu =>
            getD_suppFrom_lt r.1 s u (by rw [hs]; exact hrem_lt next List.mem_cons_self u hu)
        have hc2 : unionSupp s1 rest.flatten = unionSupp s rest.flatten :=
          unionSupp_congr s1 s rest.flatten fun u hu => by
            obtain ⟨b, hb, hub⟩ := List.mem_flatten.mp hu
            exact getD_suppFrom_lt r.1 s u (by rw [hs]; exact hrem_lt b (List.mem_cons_of_mem next hb) u hub)
        rw [hc1, hc2, unionSupp_append]
      · intro d hkd
        by_cases hd0 : d = 0
        · exfalso
          subst hd0
          simp only [pow_zero] at hkd
          dsimp only [kraft] at hkd
          have hkt0 : kraftTail (next :: rest) = 0 := by omega
          have hAllEmpty : ∀ l : List (List ℕ), kraftTail l = 0 → l.all List.isEmpty = true := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro h0
              dsimp only [kraftTail] at h0
              simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff]
              exact ⟨List.eq_nil_of_length_eq_zero (by omega), ihx (by omega)⟩
          have hempty := hAllEmpty (next :: rest) hkt0
          have hsum0 : ((next :: rest).map List.length).sum = 0 := by
            have hall := List.all_eq_true.mp hempty
            have hfn : ∀ l : List (List ℕ), (∀ b ∈ l, b.isEmpty = true) → (l.map List.length).sum = 0 := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ihx =>
                intro h1
                simp only [List.map_cons, List.sum_cons, List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp (h1 x List.mem_cons_self)),
                  zero_add]
                exact ihx (fun b hb => h1 b (List.mem_cons_of_mem x hb))
            exact hfn (next :: rest) hall
          dsimp only [totalWires] at htot
          have hcur1 : cur.length = 1 := by omega
          exact hstop ⟨hcur1, hempty⟩
        · have h1 := ih2.2.2 (d - 1) (hkr_step d (by omega) hkd)
          change (levelFrom r2.1 lv1).getD r2.2 0 ≤ k + d
          omega

-- =====================================================================
-- Section 4: Even-Wire Target Mapping & Naive Small-h Construction
-- =====================================================================

private def evenWire {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

private def targetWire {n : ℕ} (i j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + (if j = i then 1 else 0), by have := j.isLt; split_ifs <;> omega⟩

private def evenSet {n : ℕ} (X : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  X.image evenWire

private def targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (targetWire i)

private lemma evenSet_union {n : ℕ} (A B : Finset (Fin n)) :
    evenSet (A ∪ B) = evenSet A ∪ evenSet B := Finset.image_union A B

private lemma mem_targetSet_iff {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (l : Fin (2 * n)) :
    l ∈ targetSet i S ↔ ∃ j ∈ S, l.val = 2 * j.val + (if j = i then 1 else 0) := by
  simp only [targetSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, Fin.ext hl.symm⟩

private def buildTargetsFromBuckets {n : ℕ} (h : ℕ)
    (mkBuckets : Bool → Fin n → (List ℕ × List (List ℕ))) :
    List (Bool × Fin n) → ℕ → (List Gate × (Bool → Fin n → ℕ))
  | [], _ => ([], fun _ _ => 0)
  | (b, i) :: rest, m =>
      let bk := mkBuckets b i
      let r1 := carryCombine bk.1 bk.2 m
      let m1 := m + r1.1.length
      let r2 := buildTargetsFromBuckets h mkBuckets rest m1
      (r1.1 ++ r2.1, fun b0 i0 => if b0 = b ∧ i0 = i then r1.2 else r2.2 b0 i0)

private lemma buildTargetsFromBuckets_props {n : ℕ} (h cap : ℕ)
    (mkBuckets : Bool → Fin n → (List ℕ × List (List ℕ)))
    (M : Bool → Fin n → Finset (Fin n)) :
    ∀ (pairs : List (Bool × Fin n)) (m : ℕ),
      (∀ p ∈ pairs,
        (mkBuckets p.1 p.2).2.length = h ∧
        1 ≤ totalWires (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 ∧
        kraft (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 = (M p.1 p.2).card ∧
        (M p.1 p.2).card ≤ 2 ^ h ∧
        totalWires (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 ≤ cap ∧
        (∀ u ∈ (mkBuckets p.1 p.2).1, u < m) ∧
        (∀ b ∈ (mkBuckets p.1 p.2).2, ∀ u ∈ b, u < m)) →
      (buildTargetsFromBuckets h mkBuckets pairs m).1.length ≤ pairs.length * cap ∧
      OR2Good m (buildTargetsFromBuckets h mkBuckets pairs m).1 ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ p ∈ pairs,
          unionSupp s ((mkBuckets p.1 p.2).1 ++ (mkBuckets p.1 p.2).2.flatten) = targetSet p.2 (M p.1 p.2) ∧
          (∀ u ∈ (mkBuckets p.1 p.2).1, lv.getD u 0 ≤ 0) ∧
          (∀ idx : ℕ, (hidx : idx < (mkBuckets p.1 p.2).2.length) →
            ∀ u ∈ (mkBuckets p.1 p.2).2[idx], lv.getD u 0 ≤ idx + 1)) →
        AllLvLe h (levelFrom (buildTargetsFromBuckets h mkBuckets pairs m).1 lv) ∧
        ∀ p ∈ pairs,
          let w := (buildTargetsFromBuckets h mkBuckets pairs m).2 p.1 p.2
          w < m + (buildTargetsFromBuckets h mkBuckets pairs m).1.length ∧
          (suppFrom (buildTargetsFromBuckets h mkBuckets pairs m).1 s).getD w ∅ = targetSet p.2 (M p.1 p.2) ∧
          ∀ d : ℕ, (M p.1 p.2).card ≤ 2 ^ d →
            (levelFrom (buildTargetsFromBuckets h mkBuckets pairs m).1 lv).getD w 0 ≤ d
  | [], m, _ => ⟨by simp [buildTargetsFromBuckets], or2Good_nil m,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ hp => by simp at hp⟩⟩
  | (b, i) :: rest, m, hpairs => by
    have h0 := hpairs (b, i) List.mem_cons_self
    have hkr_h : kraft (mkBuckets b i).1 (mkBuckets b i).2 ≤ 2 ^ (mkBuckets b i).2.length := by
      rw [h0.1, h0.2.2.1]; exact h0.2.2.2.1
    have hc1 := carryCombine_props (n := n) h (mkBuckets b i).2 0 (mkBuckets b i).1 m
      (by rw [Nat.zero_add]; exact h0.1) h0.2.1 hkr_h h0.2.2.2.2.2.1 h0.2.2.2.2.2.2
    set r1 := carryCombine (mkBuckets b i).1 (mkBuckets b i).2 m
    set m1 := m + r1.1.length
    have hrest : ∀ p ∈ rest,
        (mkBuckets p.1 p.2).2.length = h ∧
        1 ≤ totalWires (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 ∧
        kraft (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 = (M p.1 p.2).card ∧
        (M p.1 p.2).card ≤ 2 ^ h ∧
        totalWires (mkBuckets p.1 p.2).1 (mkBuckets p.1 p.2).2 ≤ cap ∧
        (∀ u ∈ (mkBuckets p.1 p.2).1, u < m1) ∧
        (∀ bk ∈ (mkBuckets p.1 p.2).2, ∀ u ∈ bk, u < m1) := by
      intro p hp
      have hpp := hpairs p (List.mem_cons_of_mem (b, i) hp)
      exact ⟨hpp.1, hpp.2.1, hpp.2.2.1, hpp.2.2.2.1, hpp.2.2.2.2.1,
        fun u hu => lt_of_lt_of_le (hpp.2.2.2.2.2.1 u hu) (Nat.le_add_right ..),
        fun bk hbk u hu => lt_of_lt_of_le (hpp.2.2.2.2.2.2 bk hbk u hu) (Nat.le_add_right ..)⟩
    have ih := buildTargetsFromBuckets_props h cap mkBuckets M rest m1 hrest
    set r2 := buildTargetsFromBuckets h mkBuckets rest m1
    have hgs : (buildTargetsFromBuckets h mkBuckets ((b, i) :: rest) m).1 = r1.1 ++ r2.1 := rfl
    have hlk : (buildTargetsFromBuckets h mkBuckets ((b, i) :: rest) m).2 =
        fun b0 i0 => if b0 = b ∧ i0 = i then r1.2 else r2.2 b0 i0 := rfl
    refine ⟨?_, by rw [hgs]; exact or2Good_append hc1.2.1 ih.2.1, ?_⟩
    · rw [hgs, List.length_append, List.length_cons]
      have h1 := hc1.1; have h2 := h0.2.2.2.2.1; have h3 := ih.1
      nlinarith
    · intro s lv hs hlv hAll hsem
      rw [hgs, hlk, levelFrom_append, suppFrom_append]
      have hsem0 := hsem (b, i) List.mem_cons_self
      have hc1_sem := hc1.2.2.2 s lv hs hlv hAll hsem0.2.1 (fun idx hidx u hu => by simpa using hsem0.2.2 idx hidx u hu)
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hsem_rest : ∀ p ∈ rest,
          unionSupp s1 ((mkBuckets p.1 p.2).1 ++ (mkBuckets p.1 p.2).2.flatten) = targetSet p.2 (M p.1 p.2) ∧
          (∀ u ∈ (mkBuckets p.1 p.2).1, lv1.getD u 0 ≤ 0) ∧
          (∀ idx : ℕ, (hidx : idx < (mkBuckets p.1 p.2).2.length) →
            ∀ u ∈ (mkBuckets p.1 p.2).2[idx], lv1.getD u 0 ≤ idx + 1) := by
        intro p hp
        have hpp := hpairs p (List.mem_cons_of_mem (b, i) hp)
        have hsp := hsem p (List.mem_cons_of_mem (b, i) hp)
        refine ⟨?_, ?_, ?_⟩
        · rw [← hsp.1]
          refine unionSupp_congr s1 s _ fun u hu => ?_
          rw [List.mem_append] at hu
          rcases hu with h1 | h2
          · exact getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hpp.2.2.2.2.2.1 u h1)
          · obtain ⟨bk, hbk, hubk⟩ := List.mem_flatten.mp h2
            exact getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hpp.2.2.2.2.2.2 bk hbk u hubk)
        · intro u hu
          rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hpp.2.2.2.2.2.1 u hu)]
          exact hsp.2.1 u hu
        · intro idx hidx u hu
          have hbk : (mkBuckets p.1 p.2).2[idx] ∈ (mkBuckets p.1 p.2).2 := List.getElem_mem hidx
          rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hpp.2.2.2.2.2.2 _ hbk u hu)]
          exact hsp.2.2 idx hidx u hu
      have ih_sem := ih.2.2 s1 lv1 hs1_len hlv1_len hc1_sem.1 hsem_rest
      refine ⟨ih_sem.1, fun p hp => ?_⟩
      by_cases hpeq : p.1 = b ∧ p.2 = i
      · have hp_eq : p = (b, i) := Prod.ext hpeq.1 hpeq.2
        subst hp_eq
        simp only [and_self, ite_true]
        have hlt1 : r1.2 < m1 := hc1.2.2.1
        refine ⟨by rw [List.length_append]; omega,
          by rw [getD_suppFrom_lt r2.1 s1 r1.2 (by omega), hc1_sem.2.1, hsem0.1],
          fun d hd => ?_⟩
        rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by omega)]
        have := hc1_sem.2.2 d (by rw [h0.2.2.1]; exact hd)
        simpa using this
      · simp only [hpeq, ite_false]
        have hpr : p ∈ rest := by
          rcases List.mem_cons.mp hp with h1 | h2
          · exfalso; exact hpeq ⟨by rw [h1], by rw [h1]⟩
          · exact h2
        have h2 := ih_sem.2 p hpr
        refine ⟨by rw [List.length_append]; have := h2.1; omega, h2.2.1, h2.2.2⟩

-- =====================================================================
-- Section 5: Precomputation Bank for Large h (> 200)
-- =====================================================================

private def scaleW (h j : ℕ) : ℕ := 2 ^ j * 2 ^ (h / (4 * 2 ^ j))

private def blockOf (n W blk : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => blk * W ≤ x.val ∧ x.val < (blk + 1) * W)

private lemma card_blockOf_le (n W blk : ℕ) : (blockOf n W blk).card ≤ W := by
  have hmul : (blk + 1) * W = blk * W + W := by ring
  have hinj : Set.InjOn (fun x : Fin n => x.val - blk * W) (blockOf n W blk : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    dsimp only at hxy
    exact Fin.ext (by omega)
  have himg : (blockOf n W blk).image (fun x : Fin n => x.val - blk * W) ⊆ Finset.range W := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_range]; omega
  calc (blockOf n W blk).card
      = ((blockOf n W blk).image (fun x : Fin n => x.val - blk * W)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range W).card := Finset.card_le_card himg
    _ = W := Finset.card_range W

private def splitHalf {n : ℕ} (r : ℕ) (X : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let L := X.sort (· ≤ ·)
  ((L.take (2 ^ r)).toFinset, (L.drop (2 ^ r)).toFinset)

private lemma splitHalf_props {n : ℕ} (r : ℕ) (X : Finset (Fin n)) (hcard : X.card = 2 ^ (r + 1)) :
    (splitHalf r X).1 ⊆ X ∧ (splitHalf r X).2 ⊆ X ∧
    (splitHalf r X).1 ∪ (splitHalf r X).2 = X ∧
    (splitHalf r X).1.card = 2 ^ r ∧ (splitHalf r X).2.card = 2 ^ r := by
  set L := X.sort (· ≤ ·)
  have hL_nd : L.Nodup := Finset.sort_nodup X (· ≤ ·)
  have hL_len : L.length = 2 ^ (r + 1) := by rw [Finset.length_sort, hcard]
  have hL_tf : L.toFinset = X := by ext x; rw [List.mem_toFinset, Finset.mem_sort]
  have h2r : 2 ^ r ≤ L.length := by rw [hL_len, pow_succ]; omega
  have htd : L.take (2 ^ r) ++ L.drop (2 ^ r) = L := List.take_append_drop (2 ^ r) L
  have h1_nd : (L.take (2 ^ r)).Nodup := hL_nd.sublist (List.take_sublist _ _)
  have h2_nd : (L.drop (2 ^ r)).Nodup := hL_nd.sublist (List.drop_sublist _ _)
  have hunion : (L.take (2 ^ r)).toFinset ∪ (L.drop (2 ^ r)).toFinset = X := by
    rw [← List.toFinset_append, htd, hL_tf]
  dsimp only [splitHalf]
  refine ⟨?_, ?_, hunion, ?_, ?_⟩
  · exact Finset.subset_union_left.trans (le_of_eq hunion)
  · exact Finset.subset_union_right.trans (le_of_eq hunion)
  · rw [List.toFinset_card_of_nodup h1_nd, List.length_take, Nat.min_eq_left h2r]
  · rw [List.toFinset_card_of_nodup h2_nd, List.length_drop, hL_len, pow_succ]; omega

private def buildBlockLevel {n : ℕ} (r : ℕ) (prev : Finset (Fin n) → ℕ) :
    List (Finset (Fin n)) → ℕ → (List Gate × (Finset (Fin n) → ℕ))
  | [], _ => ([], fun _ => 0)
  | X :: rest, m =>
      let p := splitHalf r X
      let g : Gate := ⟨GateOp.or, [prev p.1, prev p.2]⟩
      let res := buildBlockLevel r prev rest (m + 1)
      (g :: res.1, fun Y => if Y = X then m else res.2 Y)

private lemma buildBlockLevel_props {n : ℕ} (h r : ℕ) (hr : r < h) (prev : Finset (Fin n) → ℕ) :
    ∀ (xs : List (Finset (Fin n))) (m : ℕ),
      (∀ X ∈ xs, X.card = 2 ^ (r + 1)) →
      (∀ X ∈ xs, prev (splitHalf r X).1 < m ∧ prev (splitHalf r X).2 < m) →
      (buildBlockLevel r prev xs m).1.length = xs.length ∧
      OR2Good m (buildBlockLevel r prev xs m).1 ∧
      (∀ X ∈ xs, (buildBlockLevel r prev xs m).2 X < m + (buildBlockLevel r prev xs m).1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ X ∈ xs,
          s.getD (prev (splitHalf r X).1) ∅ = evenSet (splitHalf r X).1 ∧
          s.getD (prev (splitHalf r X).2) ∅ = evenSet (splitHalf r X).2 ∧
          lv.getD (prev (splitHalf r X).1) 0 ≤ r ∧
          lv.getD (prev (splitHalf r X).2) 0 ≤ r) →
        AllLvLe h (levelFrom (buildBlockLevel r prev xs m).1 lv) ∧
        ∀ X ∈ xs,
          (suppFrom (buildBlockLevel r prev xs m).1 s).getD ((buildBlockLevel r prev xs m).2 X) ∅ = evenSet X ∧
          (levelFrom (buildBlockLevel r prev xs m).1 lv).getD ((buildBlockLevel r prev xs m).2 X) 0 ≤ r + 1
  | [], m, _, _ => ⟨rfl, or2Good_nil m, fun _ hx => by simp at hx,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ hx => by simp at hx⟩⟩
  | X :: rest, m, hcard, hlt => by
    have h0_lt := hlt X List.mem_cons_self
    have hrest_c : ∀ Y ∈ rest, Y.card = 2 ^ (r + 1) := fun Y hY => hcard Y (List.mem_cons_of_mem X hY)
    have hrest_lt : ∀ Y ∈ rest, prev (splitHalf r Y).1 < m + 1 ∧ prev (splitHalf r Y).2 < m + 1 := fun Y hY =>
      ⟨lt_trans (hlt Y (List.mem_cons_of_mem X hY)).1 (Nat.lt_succ_self m),
       lt_trans (hlt Y (List.mem_cons_of_mem X hY)).2 (Nat.lt_succ_self m)⟩
    have ih := buildBlockLevel_props h r hr prev rest (m + 1) hrest_c hrest_lt
    set g : Gate := ⟨GateOp.or, [prev (splitHalf r X).1, prev (splitHalf r X).2]⟩
    set res := buildBlockLevel r prev rest (m + 1)
    have hgs : (buildBlockLevel r prev (X :: rest) m).1 = [g] ++ res.1 := rfl
    have hlk : (buildBlockLevel r prev (X :: rest) m).2 = fun Y => if Y = X then m else res.2 Y := rfl
    refine ⟨by rw [hgs]; simp [ih.1],
      by rw [hgs]; exact or2Good_append (or2Good_single h0_lt.1 h0_lt.2) (by simpa using ih.2.1),
      ?_, ?_⟩
    · intro Y hY
      rw [hgs, hlk, List.length_append]; dsimp only; simp only [List.length_cons, List.length_nil]
      by_cases hYX : Y = X
      · rw [if_pos hYX]; omega
      · rw [if_neg hYX]
        have hYr : Y ∈ rest := (List.mem_cons.mp hY).resolve_left hYX
        have := ih.2.2.1 Y hYr; omega
    · intro s lv hs hlv hAll hsem
      rw [hgs, hlk, levelFrom_append, suppFrom_append]
      have hsem0 := hsem X List.mem_cons_self
      set s1 := suppFrom [g] s
      set lv1 := levelFrom [g] lv
      have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
      have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
      have hAll1 : AllLvLe h lv1 := allLvLe_or2 hAll (by omega) (by omega)
      have hsem_rest : ∀ Y ∈ rest,
          s1.getD (prev (splitHalf r Y).1) ∅ = evenSet (splitHalf r Y).1 ∧
          s1.getD (prev (splitHalf r Y).2) ∅ = evenSet (splitHalf r Y).2 ∧
          lv1.getD (prev (splitHalf r Y).1) 0 ≤ r ∧
          lv1.getD (prev (splitHalf r Y).2) 0 ≤ r := by
        intro Y hY
        have hYlt := hlt Y (List.mem_cons_of_mem X hY)
        have hYs := hsem Y (List.mem_cons_of_mem X hY)
        exact ⟨by rw [getD_suppFrom_lt [g] s _ (by omega)]; exact hYs.1,
          by rw [getD_suppFrom_lt [g] s _ (by omega)]; exact hYs.2.1,
          by rw [getD_levelFrom_lt [g] lv _ (by omega)]; exact hYs.2.2.1,
          by rw [getD_levelFrom_lt [g] lv _ (by omega)]; exact hYs.2.2.2⟩
      have ih2 := ih.2.2.2 s1 lv1 hs1_len hlv1_len hAll1 hsem_rest
      refine ⟨ih2.1, fun Y hY => ?_⟩
      dsimp only
      by_cases hYX : Y = X
      · subst hYX; rw [if_pos rfl]
        have hsh := splitHalf_props r Y (hcard Y List.mem_cons_self)
        constructor
        · rw [getD_suppFrom_lt res.1 s1 m (by omega)]
          have hm : m = s.length := hs.symm
          rw [hm, getD_suppFrom_or2, hsem0.1, hsem0.2.1, ← evenSet_union, hsh.2.2.1]
        · rw [getD_levelFrom_lt res.1 lv1 m (by omega)]
          have hm : m = lv.length := hlv.symm
          rw [hm, getD_levelFrom_or2]; omega
      · rw [if_neg hYX]
        have hYr : Y ∈ rest := (List.mem_cons.mp hY).resolve_left hYX
        exact ih2.2 Y hYr

private noncomputable def buildBlock {n : ℕ} (B : Finset (Fin n)) :
    ℕ → ℕ → (List Gate × (Finset (Fin n) → ℕ))
  | 0, _ => ([], fun X => match (X.sort (· ≤ ·)).head? with | some x => 2 * x.val | none => 0)
  | r + 1, m =>
      let rPrev := buildBlock B r m
      let m1 := m + rPrev.1.length
      let xs := (B.powersetCard (2 ^ (r + 1))).toList
      let rCur := buildBlockLevel r rPrev.2 xs m1
      (rPrev.1 ++ rCur.1, rCur.2)

private lemma buildBlock_props {n : ℕ} (h : ℕ) (B : Finset (Fin n)) :
    ∀ (j m : ℕ), j ≤ h → 2 * n ≤ m →
      (buildBlock B j m).1.length = ∑ r ∈ Finset.range j, B.card.choose (2 ^ (r + 1)) ∧
      OR2Good m (buildBlock B j m).1 ∧
      (∀ X ⊆ B, X.card = 2 ^ j → (buildBlock B j m).2 X < m + (buildBlock B j m).1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ x : Fin n, s.getD (2 * x.val) ∅ = {evenWire x} ∧ lv.getD (2 * x.val) 0 = 0) →
        AllLvLe h (levelFrom (buildBlock B j m).1 lv) ∧
        ∀ X ⊆ B, X.card = 2 ^ j →
          (suppFrom (buildBlock B j m).1 s).getD ((buildBlock B j m).2 X) ∅ = evenSet X ∧
          (levelFrom (buildBlock B j m).1 lv).getD ((buildBlock B j m).2 X) 0 ≤ j
  | 0, m, _, hm => by
    refine ⟨by simp [buildBlock], or2Good_nil m, ?_, ?_⟩
    · intro X _ hcard
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard)
      have hsort : ({x} : Finset (Fin n)).sort (· ≤ ·) = [x] := by simp
      dsimp only [buildBlock]
      rw [hsort]
      have hx := x.isLt; simp; omega
    · intro s lv _ _ hAll hinit
      refine ⟨hAll, fun X _ hcard => ?_⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard)
      have hsort : ({x} : Finset (Fin n)).sort (· ≤ ·) = [x] := by simp
      dsimp only [buildBlock, suppFrom, levelFrom]
      rw [hsort]
      simp only [List.foldl_nil, List.head?_cons, (hinit x).1, (hinit x).2, evenSet, Finset.image_singleton,
        le_refl, and_self]
  | r + 1, m, hr, hm => by
    have ih := buildBlock_props h B r m (by omega) hm
    set rPrev := buildBlock B r m
    set m1 := m + rPrev.1.length
    set xs := (B.powersetCard (2 ^ (r + 1))).toList
    have hxs_mem : ∀ X, X ∈ xs ↔ X ⊆ B ∧ X.card = 2 ^ (r + 1) := by
      intro X; simp [xs, Finset.mem_powersetCard]
    have hxs_card : ∀ X ∈ xs, X.card = 2 ^ (r + 1) := fun X hX => ((hxs_mem X).mp hX).2
    have hxs_lt : ∀ X ∈ xs, rPrev.2 (splitHalf r X).1 < m1 ∧ rPrev.2 (splitHalf r X).2 < m1 := by
      intro X hX
      have hXB := (hxs_mem X).mp hX
      have hsh := splitHalf_props r X hXB.2
      exact ⟨ih.2.2.1 _ (hsh.1.trans hXB.1) hsh.2.2.2.1,
        ih.2.2.1 _ (hsh.2.1.trans hXB.1) hsh.2.2.2.2⟩
    have hcur := buildBlockLevel_props (n := n) h r (by omega) rPrev.2 xs m1 hxs_card hxs_lt
    set rCur := buildBlockLevel r rPrev.2 xs m1
    have hgs : (buildBlock B (r + 1) m).1 = rPrev.1 ++ rCur.1 := rfl
    have hlk : (buildBlock B (r + 1) m).2 = rCur.2 := rfl
    refine ⟨?_, by rw [hgs]; exact or2Good_append ih.2.1 hcur.2.1, ?_, ?_⟩
    · rw [hgs, List.length_append, ih.1, hcur.1, Finset.sum_range_succ]
      simp [xs, Finset.card_powersetCard]
    · intro X hXB hXc
      rw [hgs, hlk, List.length_append, ← Nat.add_assoc]
      exact hcur.2.2.1 X ((hxs_mem X).mpr ⟨hXB, hXc⟩)
    · intro s lv hs hlv hAll hinit
      rw [hgs, hlk, levelFrom_append, suppFrom_append]
      have ih_sem := ih.2.2.2 s lv hs hlv hAll hinit
      set s1 := suppFrom rPrev.1 s
      set lv1 := levelFrom rPrev.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hcur_sem := hcur.2.2.2 s1 lv1 hs1_len hlv1_len ih_sem.1 (by
        intro X hX
        have hXB := (hxs_mem X).mp hX
        have hsh := splitHalf_props r X hXB.2
        have h1 := ih_sem.2 _ (hsh.1.trans hXB.1) hsh.2.2.2.1
        have h2 := ih_sem.2 _ (hsh.2.1.trans hXB.1) hsh.2.2.2.2
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩)
      exact ⟨hcur_sem.1, fun X hXB hXc => hcur_sem.2 X ((hxs_mem X).mpr ⟨hXB, hXc⟩)⟩

private noncomputable def buildScale (n j W : ℕ) : List ℕ → ℕ → (List Gate × (ℕ → Finset (Fin n) → ℕ))
  | [], _ => ([], fun _ _ => 0)
  | blk :: rest, m =>
      let r1 := buildBlock (blockOf n W blk) j m
      let m1 := m + r1.1.length
      let r2 := buildScale n j W rest m1
      (r1.1 ++ r2.1, fun b X => if b = blk then r1.2 X else r2.2 b X)

private lemma buildScale_props (n h j W : ℕ) (hj : j ≤ h) (hW : 2 * 2 ^ j ≤ W) :
    ∀ (blks : List ℕ) (m : ℕ), 2 * n ≤ m →
      (buildScale n j W blks m).1.length ≤ blks.length * (j * W.choose (2 ^ j)) ∧
      OR2Good m (buildScale n j W blks m).1 ∧
      (∀ blk ∈ blks, ∀ X ⊆ blockOf n W blk, X.card = 2 ^ j →
        (buildScale n j W blks m).2 blk X < m + (buildScale n j W blks m).1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ x : Fin n, s.getD (2 * x.val) ∅ = {evenWire x} ∧ lv.getD (2 * x.val) 0 = 0) →
        AllLvLe h (levelFrom (buildScale n j W blks m).1 lv) ∧
        ∀ blk ∈ blks, ∀ X ⊆ blockOf n W blk, X.card = 2 ^ j →
          (suppFrom (buildScale n j W blks m).1 s).getD ((buildScale n j W blks m).2 blk X) ∅ = evenSet X ∧
          (levelFrom (buildScale n j W blks m).1 lv).getD ((buildScale n j W blks m).2 blk X) 0 ≤ j
  | [], m, _ => ⟨by simp [buildScale], or2Good_nil m, fun _ h1 => by simp at h1,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h1 => by simp at h1⟩⟩
  | blk :: rest, m, hm => by
    have h1 := buildBlock_props h (blockOf n W blk) j m hj hm
    set r1 := buildBlock (blockOf n W blk) j m
    set m1 := m + r1.1.length
    have ih := buildScale_props n h j W hj hW rest m1 (by omega)
    set r2 := buildScale n j W rest m1
    have hgs : (buildScale n j W (blk :: rest) m).1 = r1.1 ++ r2.1 := rfl
    have hlk : (buildScale n j W (blk :: rest) m).2 = fun b X => if b = blk then r1.2 X else r2.2 b X := rfl
    have hlen1 : r1.1.length ≤ j * W.choose (2 ^ j) := by
      rw [h1.1]
      calc ∑ r ∈ Finset.range j, (blockOf n W blk).card.choose (2 ^ (r + 1))
          ≤ ∑ r ∈ Finset.range j, W.choose (2 ^ (r + 1)) :=
            Finset.sum_le_sum fun r _ => Nat.choose_le_choose _ (card_blockOf_le n W blk)
        _ ≤ ∑ _r ∈ Finset.range j, W.choose (2 ^ j) :=
            Finset.sum_le_sum fun r hr => choose_mono_half W (2 ^ (r + 1)) (2 ^ j)
              (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hr; omega)) hW
        _ = j * W.choose (2 ^ j) := by simp
    refine ⟨?_, by rw [hgs]; exact or2Good_append h1.2.1 ih.2.1, ?_, ?_⟩
    · rw [hgs, List.length_append, List.length_cons]
      have := ih.1; nlinarith
    · intro b hb X hXB hXc
      rw [hgs, hlk, List.length_append]; dsimp only
      by_cases hbb : b = blk
      · subst hbb; rw [if_pos rfl]; have := h1.2.2.1 X hXB hXc; omega
      · rw [if_neg hbb]
        have hbr : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbb
        have := ih.2.2.1 b hbr X hXB hXc; omega
    · intro s lv hs hlv hAll hinit
      rw [hgs, hlk, levelFrom_append, suppFrom_append]
      have h1_sem := h1.2.2.2 s lv hs hlv hAll hinit
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hinit1 : ∀ x : Fin n, s1.getD (2 * x.val) ∅ = {evenWire x} ∧ lv1.getD (2 * x.val) 0 = 0 := by
        intro x
        have hxlt : 2 * x.val < m := by have := x.isLt; omega
        exact ⟨by rw [getD_suppFrom_lt r1.1 s _ (by omega)]; exact (hinit x).1,
          by rw [getD_levelFrom_lt r1.1 lv _ (by omega)]; exact (hinit x).2⟩
      have ih_sem := ih.2.2.2 s1 lv1 hs1_len hlv1_len h1_sem.1 hinit1
      refine ⟨ih_sem.1, fun b hb X hXB hXc => ?_⟩
      dsimp only
      by_cases hbb : b = blk
      · subst hbb; rw [if_pos rfl]
        have hlt1 := h1.2.2.1 X hXB hXc
        have hsem1 := h1_sem.2 X hXB hXc
        exact ⟨by rw [getD_suppFrom_lt r2.1 s1 _ (by omega)]; exact hsem1.1,
          by rw [getD_levelFrom_lt r2.1 lv1 _ (by omega)]; exact hsem1.2⟩
      · rw [if_neg hbb]
        have hbr : b ∈ rest := (List.mem_cons.mp hb).resolve_left hbb
        exact ih_sem.2 b hbr X hXB hXc

private noncomputable def buildAllScales (n h : ℕ) : List ℕ → ℕ → (List Gate × (ℕ → ℕ → Finset (Fin n) → ℕ))
  | [], _ => ([], fun _ _ _ => 0)
  | j :: rest, m =>
      let W := scaleW h j
      let numBlk := n / W + 1
      let r1 := buildScale n j W (List.range numBlk) m
      let m1 := m + r1.1.length
      let r2 := buildAllScales n h rest m1
      (r1.1 ++ r2.1, fun j0 blk X => if j0 = j then r1.2 blk X else r2.2 j0 blk X)

private lemma scaleW_choose_le (h j : ℕ) (hj1 : 1 ≤ j) (hj : 2 ^ j ≤ h / 16) :
    (scaleW h j).choose (2 ^ j) ≤ 2 ^ (3 * h / 8) := by
  dsimp only [scaleW]
  have hs1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have h1 := choose_mul_le_pow (2 ^ j) (2 ^ (h / (4 * 2 ^ j))) hs1
  have h34 : (3 * 2 ^ (h / (4 * 2 ^ j))) ^ (2 ^ j) ≤ (4 * 2 ^ (h / (4 * 2 ^ j))) ^ (2 ^ j) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
  have h4eq : 4 * 2 ^ (h / (4 * 2 ^ j)) = 2 ^ (2 + h / (4 * 2 ^ j)) := by
    rw [pow_add]; norm_num
  have hpow : (2 ^ (2 + h / (4 * 2 ^ j))) ^ (2 ^ j) = 2 ^ ((2 + h / (4 * 2 ^ j)) * 2 ^ j) :=
    (pow_mul ..).symm
  have hexp : (2 + h / (4 * 2 ^ j)) * 2 ^ j ≤ 3 * h / 8 := by
    have hmul : (4 * 2 ^ j) * (h / (4 * 2 ^ j)) ≤ h := Nat.mul_div_le h (4 * 2 ^ j)
    have hd : 2 ^ j * (h / (4 * 2 ^ j)) ≤ h / 4 := by
      have : 4 * (2 ^ j * (h / (4 * 2 ^ j))) ≤ h := by
        calc 4 * (2 ^ j * (h / (4 * 2 ^ j))) = (4 * 2 ^ j) * (h / (4 * 2 ^ j)) := by ring
          _ ≤ h := hmul
      omega
    have h2j : 2 * 2 ^ j ≤ h / 8 := by omega
    have hdist : (2 + h / (4 * 2 ^ j)) * 2 ^ j = 2 * 2 ^ j + 2 ^ j * (h / (4 * 2 ^ j)) := by ring
    omega
  calc (2 ^ j * 2 ^ (h / (4 * 2 ^ j))).choose (2 ^ j)
      ≤ (3 * 2 ^ (h / (4 * 2 ^ j))) ^ (2 ^ j) := h1
    _ ≤ (4 * 2 ^ (h / (4 * 2 ^ j))) ^ (2 ^ j) := h34
    _ = 2 ^ ((2 + h / (4 * 2 ^ j)) * 2 ^ j) := by rw [h4eq, hpow]
    _ ≤ 2 ^ (3 * h / 8) := Nat.pow_le_pow_right (by omega) hexp

private lemma buildAllScales_props (n h : ℕ) (hn : 3 ≤ n) (hh : 200 < h) :
    ∀ (js : List ℕ) (m : ℕ), 2 * n ≤ m →
      (∀ j ∈ js, 1 ≤ j ∧ 2 ^ j ≤ h / 16) →
      (buildAllScales n h js m).1.length ≤ js.length * (n * (h * 2 ^ (3 * h / 8))) ∧
      OR2Good m (buildAllScales n h js m).1 ∧
      (∀ j ∈ js, ∀ blk < n / scaleW h j + 1, ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j →
        (buildAllScales n h js m).2 j blk X < m + (buildAllScales n h js m).1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ x : Fin n, s.getD (2 * x.val) ∅ = {evenWire x} ∧ lv.getD (2 * x.val) 0 = 0) →
        AllLvLe h (levelFrom (buildAllScales n h js m).1 lv) ∧
        ∀ j ∈ js, ∀ blk < n / scaleW h j + 1, ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j →
          (suppFrom (buildAllScales n h js m).1 s).getD ((buildAllScales n h js m).2 j blk X) ∅ = evenSet X ∧
          (levelFrom (buildAllScales n h js m).1 lv).getD ((buildAllScales n h js m).2 j blk X) 0 ≤ j
  | [], m, _, _ => ⟨by simp [buildAllScales], or2Good_nil m, fun _ h1 => by simp at h1,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h1 => by simp at h1⟩⟩
  | j :: rest, m, hm, hjs => by
    have hj0 := hjs j List.mem_cons_self
    have hj_le_h : j ≤ h := by
      have : j < 2 ^ j := Nat.lt_two_pow_self; omega
    have hE_ge : 16 ≤ 2 ^ (h / (4 * 2 ^ j)) := by
      have hd : 4 ≤ h / (4 * 2 ^ j) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]; omega
      exact le_trans (by decide) (Nat.pow_le_pow_right (by omega) hd)
    have hW_half : 2 * 2 ^ j ≤ scaleW h j := by
      dsimp only [scaleW]
      calc 2 * 2 ^ j = 2 ^ j * 2 := by ring
        _ ≤ 2 ^ j * 2 ^ (h / (4 * 2 ^ j)) := Nat.mul_le_mul_left _ (by omega)
    have hW_ge2 : 2 ≤ scaleW h j := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      omega
    have h1 := buildScale_props n h j (scaleW h j) hj_le_h hW_half (List.range (n / scaleW h j + 1)) m hm
    set r1 := buildScale n j (scaleW h j) (List.range (n / scaleW h j + 1)) m
    set m1 := m + r1.1.length
    have ih := buildAllScales_props n h hn hh rest m1 (by omega)
      (fun j' hj' => hjs j' (List.mem_cons_of_mem j hj'))
    set r2 := buildAllScales n h rest m1
    have hgs : (buildAllScales n h (j :: rest) m).1 = r1.1 ++ r2.1 := rfl
    have hlk : (buildAllScales n h (j :: rest) m).2 = fun j0 blk X => if j0 = j then r1.2 blk X else r2.2 j0 blk X := rfl
    have hnum_le : n / scaleW h j + 1 ≤ n := by
      have : n / scaleW h j ≤ n / 2 := Nat.div_le_div_left hW_ge2 (by omega)
      omega
    have hlen1 : r1.1.length ≤ n * (h * 2 ^ (3 * h / 8)) := by
      have hc := scaleW_choose_le h j hj0.1 hj0.2
      calc r1.1.length
          ≤ (List.range (n / scaleW h j + 1)).length * (j * (scaleW h j).choose (2 ^ j)) := h1.1
        _ = (n / scaleW h j + 1) * (j * (scaleW h j).choose (2 ^ j)) := by rw [List.length_range]
        _ ≤ n * (h * 2 ^ (3 * h / 8)) :=
            Nat.mul_le_mul hnum_le (Nat.mul_le_mul hj_le_h hc)
    refine ⟨?_, by rw [hgs]; exact or2Good_append h1.2.1 ih.2.1, ?_, ?_⟩
    · rw [hgs, List.length_append, List.length_cons]
      have := ih.1; nlinarith
    · intro j0 hj0m blk hblk X hXB hXc
      rw [hgs, hlk, List.length_append]; dsimp only
      by_cases hjj : j0 = j
      · subst hjj; rw [if_pos rfl]
        have := h1.2.2.1 blk (List.mem_range.mpr hblk) X hXB hXc; omega
      · rw [if_neg hjj]
        have hjr : j0 ∈ rest := (List.mem_cons.mp hj0m).resolve_left hjj
        have := ih.2.2.1 j0 hjr blk hblk X hXB hXc; omega
    · intro s lv hs hlv hAll hinit
      rw [hgs, hlk, levelFrom_append, suppFrom_append]
      have h1_sem := h1.2.2.2 s lv hs hlv hAll hinit
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hinit1 : ∀ x : Fin n, s1.getD (2 * x.val) ∅ = {evenWire x} ∧ lv1.getD (2 * x.val) 0 = 0 := by
        intro x
        have hxlt : 2 * x.val < m := by have := x.isLt; omega
        exact ⟨by rw [getD_suppFrom_lt r1.1 s _ (by omega)]; exact (hinit x).1,
          by rw [getD_levelFrom_lt r1.1 lv _ (by omega)]; exact (hinit x).2⟩
      have ih_sem := ih.2.2.2 s1 lv1 hs1_len hlv1_len h1_sem.1 hinit1
      refine ⟨ih_sem.1, fun j0 hj0m blk hblk X hXB hXc => ?_⟩
      dsimp only
      by_cases hjj : j0 = j
      · subst hjj; rw [if_pos rfl]
        have hlt1 := h1.2.2.1 blk (List.mem_range.mpr hblk) X hXB hXc
        have hsem1 := h1_sem.2 blk (List.mem_range.mpr hblk) X hXB hXc
        exact ⟨by rw [getD_suppFrom_lt r2.1 s1 _ (by omega)]; exact hsem1.1,
          by rw [getD_levelFrom_lt r2.1 lv1 _ (by omega)]; exact hsem1.2⟩
      · rw [if_neg hjj]
        have hjr : j0 ∈ rest := (List.mem_cons.mp hj0m).resolve_left hjj
        exact ih_sem.2 j0 hjr blk hblk X hXB hXc

-- =====================================================================
-- Section 6: Greedy Block-Chunk Peeling for Large h
-- =====================================================================

private def chunkListAux {n : ℕ} (sz : ℕ) : ℕ → List (Fin n) → List (Finset (Fin n)) × List (Fin n)
  | 0, xs => ([], xs)
  | fuel + 1, xs =>
      if sz ≤ xs.length then
        let res := chunkListAux sz fuel (xs.drop sz)
        ((xs.take sz).toFinset :: res.1, res.2)
      else ([], xs)

private lemma chunkListAux_props {n : ℕ} (sz : ℕ) (hsz : 0 < sz) :
    ∀ (fuel : ℕ) (xs : List (Fin n)), xs.Nodup → xs.length ≤ fuel →
      (∀ X ∈ (chunkListAux sz fuel xs).1, X.card = sz ∧ X ⊆ xs.toFinset) ∧
      (chunkListAux sz fuel xs).2.Nodup ∧
      (chunkListAux sz fuel xs).2.length < sz ∧
      (chunkListAux sz fuel xs).2.toFinset ⊆ xs.toFinset ∧
      ((chunkListAux sz fuel xs).1.foldl (· ∪ ·) ∅ ∪ (chunkListAux sz fuel xs).2.toFinset = xs.toFinset) ∧
      (chunkListAux sz fuel xs).1.length * sz + (chunkListAux sz fuel xs).2.length = xs.length
  | 0, xs, hnd, hlen => by
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨fun _ h => by simp [chunkListAux] at h, hnd, by simpa [chunkListAux] using hsz,
      Finset.Subset.refl _, by simp [chunkListAux], by simp [chunkListAux]⟩
  | fuel + 1, xs, hnd, hlen => by
    by_cases hge : sz ≤ xs.length
    · have heq : chunkListAux sz (fuel + 1) xs =
          let res := chunkListAux sz fuel (xs.drop sz)
          ((xs.take sz).toFinset :: res.1, res.2) := by
        dsimp only [chunkListAux]; rw [if_pos hge]
      rw [heq]
      have hdrop_nd : (xs.drop sz).Nodup := hnd.sublist (List.drop_sublist _ _)
      have hdrop_len : (xs.drop sz).length ≤ fuel := by rw [List.length_drop]; omega
      have ih := chunkListAux_props sz hsz fuel (xs.drop sz) hdrop_nd hdrop_len
      set res := chunkListAux sz fuel (xs.drop sz)
      have htake_nd : (xs.take sz).Nodup := hnd.sublist (List.take_sublist _ _)
      have htake_card : (xs.take sz).toFinset.card = sz := by
        rw [List.toFinset_card_of_nodup htake_nd, List.length_take, Nat.min_eq_left hge]
      have htd : (xs.take sz).toFinset ∪ (xs.drop sz).toFinset = xs.toFinset := by
        rw [← List.toFinset_append, List.take_append_drop]
      have htake_sub : (xs.take sz).toFinset ⊆ xs.toFinset := by rw [← htd]; exact Finset.subset_union_left
      have hdrop_sub : (xs.drop sz).toFinset ⊆ xs.toFinset := by rw [← htd]; exact Finset.subset_union_right
      have hfold_cons : ∀ (A : Finset (Fin n)) (l : List (Finset (Fin n))),
          (A :: l).foldl (· ∪ ·) ∅ = A ∪ l.foldl (· ∪ ·) ∅ := by
        have hgen : ∀ (acc : Finset (Fin n)) (l : List (Finset (Fin n))),
            l.foldl (· ∪ ·) acc = acc ∪ l.foldl (· ∪ ·) ∅ := by
          intro acc l; induction l generalizing acc with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldl_cons, Finset.empty_union]
            rw [ihy (acc ∪ y), ihy y, Finset.union_assoc]
        intro A l; simp only [List.foldl_cons, Finset.empty_union]; exact hgen A l
      refine ⟨?_, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans hdrop_sub, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hXr
        · exact ⟨htake_card, htake_sub⟩
        · exact ⟨(ih.1 X hXr).1, (ih.1 X hXr).2.trans hdrop_sub⟩
      · rw [hfold_cons, Finset.union_assoc, ih.2.2.2.2.1, htd]
      · simp only [List.length_cons]
        have hlen_d := ih.2.2.2.2.2
        rw [List.length_drop] at hlen_d
        have hmul : (res.1.length + 1) * sz = res.1.length * sz + sz := by ring
        omega
    · have heq : chunkListAux sz (fuel + 1) xs = ([], xs) := by
        dsimp only [chunkListAux]; rw [if_neg hge]
      rw [heq]
      refine ⟨fun _ h => by simp at h, hnd, by dsimp only; omega, Finset.Subset.refl _, by simp, by simp⟩

private def peelBlocks {n : ℕ} (sz W : ℕ) (S : Finset (Fin n)) :
    List ℕ → (List (ℕ × Finset (Fin n)) × Finset (Fin n))
  | [] => ([], ∅)
  | blk :: rest =>
      let Sblk := S ∩ blockOf n W blk
      let L := Sblk.sort (· ≤ ·)
      let ch := chunkListAux sz L.length L
      let r := peelBlocks sz W S rest
      (ch.1.map (fun X => (blk, X)) ++ r.1, ch.2.toFinset ∪ r.2)

private lemma peelBlocks_props {n : ℕ} (sz W : ℕ) (hsz : 0 < sz) (hW : 0 < W) (S : Finset (Fin n)) :
    ∀ (blks : List ℕ), blks.Nodup →
      (∀ p ∈ (peelBlocks sz W S blks).1, p.1 ∈ blks ∧ p.2 ⊆ blockOf n W p.1 ∧ p.2.card = sz) ∧
      ((peelBlocks sz W S blks).1.foldl (fun acc p => acc ∪ p.2) ∅ ∪ (peelBlocks sz W S blks).2 =
        S ∩ (blks.foldl (fun acc b => acc ∪ blockOf n W b) ∅)) ∧
      (peelBlocks sz W S blks).1.length * sz + (peelBlocks sz W S blks).2.card =
        (S ∩ (blks.foldl (fun acc b => acc ∪ blockOf n W b) ∅)).card ∧
      (peelBlocks sz W S blks).2.card ≤ blks.length * sz
  | [], _ => ⟨fun _ h => by simp [peelBlocks] at h, by simp [peelBlocks], by simp [peelBlocks], by simp [peelBlocks]⟩
  | blk :: rest, hnd => by
    have hnd_cons := List.nodup_cons.mp hnd
    have ih := peelBlocks_props sz W hsz hW S rest hnd_cons.2
    set Sblk := S ∩ blockOf n W blk
    set L := Sblk.sort (· ≤ ·)
    have hL_nd : L.Nodup := Finset.sort_nodup Sblk (· ≤ ·)
    have hL_tf : L.toFinset = Sblk := by ext x; rw [List.mem_toFinset, Finset.mem_sort]
    have hch := chunkListAux_props sz hsz L.length L hL_nd (le_refl _)
    set ch := chunkListAux sz L.length L
    set r := peelBlocks sz W S rest
    have hp1 : (peelBlocks sz W S (blk :: rest)).1 = ch.1.map (fun X => (blk, X)) ++ r.1 := rfl
    have hp2 : (peelBlocks sz W S (blk :: rest)).2 = ch.2.toFinset ∪ r.2 := rfl
    have hfold_blk : ∀ (b : ℕ) (l : List ℕ),
        (b :: l).foldl (fun acc x => acc ∪ blockOf n W x) ∅ =
          blockOf n W b ∪ l.foldl (fun acc x => acc ∪ blockOf n W x) ∅ := by
      have hgen : ∀ (acc : Finset (Fin n)) (l : List ℕ),
          l.foldl (fun a x => a ∪ blockOf n W x) acc =
            acc ∪ l.foldl (fun a x => a ∪ blockOf n W x) ∅ := by
        intro acc l; induction l generalizing acc with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.foldl_cons, Finset.empty_union]
          rw [ihy (acc ∪ blockOf n W y), ihy (blockOf n W y), Finset.union_assoc]
      intro b l; simp only [List.foldl_cons, Finset.empty_union]; exact hgen (blockOf n W b) l
    have hfold_p_append : ∀ (l1 l2 : List (ℕ × Finset (Fin n))),
        (l1 ++ l2).foldl (fun acc p => acc ∪ p.2) ∅ =
          l1.foldl (fun acc p => acc ∪ p.2) ∅ ∪ l2.foldl (fun acc p => acc ∪ p.2) ∅ := by
      have hgen : ∀ (acc : Finset (Fin n)) (l : List (ℕ × Finset (Fin n))),
          l.foldl (fun a p => a ∪ p.2) acc = acc ∪ l.foldl (fun a p => a ∪ p.2) ∅ := by
        intro acc l; induction l generalizing acc with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.foldl_cons, Finset.empty_union]
          rw [ihy (acc ∪ y.2), ihy y.2, Finset.union_assoc]
      intro l1 l2; rw [List.foldl_append]; exact hgen _ l2
    have hfold_map : ∀ (l : List (Finset (Fin n))),
        (l.map (fun X => (blk, X))).foldl (fun acc p => acc ∪ p.2) ∅ = l.foldl (· ∪ ·) ∅ := by
      intro l; rw [List.foldl_map]
    have hdisj_blk : Disjoint (blockOf n W blk) (rest.foldl (fun acc x => acc ∪ blockOf n W x) ∅) := by
      have hmem_fold : ∀ (l : List ℕ) (x : Fin n),
          x ∈ l.foldl (fun acc b => acc ∪ blockOf n W b) ∅ → ∃ b ∈ l, x ∈ blockOf n W b := by
        intro l; induction l with
        | nil => intro x hx; simp at hx
        | cons y ys ihy =>
          intro x hx
          rw [hfold_blk, Finset.mem_union] at hx
          rcases hx with h1 | h2
          · exact ⟨y, List.mem_cons_self, h1⟩
          · obtain ⟨b, hb, hxb⟩ := ihy x h2; exact ⟨b, List.mem_cons_of_mem y hb, hxb⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨b, hb, hxb⟩ := hmem_fold rest x hx2
      have hne : b ≠ blk := fun h => hnd_cons.1 (h ▸ hb)
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hxb
      have hm1 : (blk + 1) * W = blk * W + W := by ring
      have hm2 : W * blk = blk * W := by ring
      have hm3 : (b + 1) * W = b * W + W := by ring
      have hm4 : W * b = b * W := by ring
      have hd1 : x.val / W = blk := by
        have h1 : x.val = (x.val - blk * W) + W * blk := by omega
        rw [h1, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      have hd2 : x.val / W = b := by
        have h1 : x.val = (x.val - b * W) + W * b := by omega
        rw [h1, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      exact hne (hd2.symm.trans hd1)
    have hdisj_S : Disjoint Sblk (S ∩ rest.foldl (fun acc b => acc ∪ blockOf n W b) ∅) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_blk
    have hr2_sub : r.2 ⊆ S ∩ rest.foldl (fun acc b => acc ∪ blockOf n W b) ∅ := by
      rw [← ih.2.1]; exact Finset.subset_union_right
    have hch2_sub : ch.2.toFinset ⊆ Sblk := by rw [← hL_tf]; exact hch.2.2.2.1
    have hdisj_rem : Disjoint ch.2.toFinset r.2 := Disjoint.mono hch2_sub hr2_sub hdisj_S
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp1, List.mem_append] at hp
      rcases hp with hm | hr_m
      · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hm
        have hXc := hch.1 X hX
        rw [hL_tf] at hXc
        exact ⟨List.mem_cons_self, hXc.2.trans Finset.inter_subset_right, hXc.1⟩
      · have := ih.1 p hr_m
        exact ⟨List.mem_cons_of_mem blk this.1, this.2.1, this.2.2⟩
    · rw [hp1, hp2, hfold_p_append, hfold_map, hfold_blk, Finset.inter_union_distrib_left]
      have hU1 := hch.2.2.2.2.1
      rw [hL_tf] at hU1
      have hU2 := ih.2.1
      calc (ch.1.foldl (· ∪ ·) ∅ ∪ r.1.foldl (fun acc p => acc ∪ p.2) ∅) ∪ (ch.2.toFinset ∪ r.2)
          = (ch.1.foldl (· ∪ ·) ∅ ∪ ch.2.toFinset) ∪ (r.1.foldl (fun acc p => acc ∪ p.2) ∅ ∪ r.2) := by
            ext x; simp [or_left_comm, or_assoc, or_comm]
        _ = Sblk ∪ (S ∩ rest.foldl (fun acc b => acc ∪ blockOf n W b) ∅) := by rw [hU1, hU2]
    · rw [hp1, hp2, List.length_append, List.length_map, Finset.card_union_of_disjoint hdisj_rem,
        hfold_blk, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj_S]
      have hc1 := hch.2.2.2.2.2
      rw [Finset.length_sort] at hc1
      have hch2_card : ch.2.toFinset.card = ch.2.length := List.toFinset_card_of_nodup hch.2.1
      have hc2 := ih.2.2.1
      have hmul : (ch.1.length + r.1.length) * sz = ch.1.length * sz + r.1.length * sz := by ring
      omega
    · rw [hp2, Finset.card_union_of_disjoint hdisj_rem, List.length_cons]
      have hch2_card : ch.2.toFinset.card = ch.2.length := List.toFinset_card_of_nodup hch.2.1
      have hlt := hch.2.2.1
      have hih := ih.2.2.2
      have hmul : (rest.length + 1) * sz = rest.length * sz + sz := by ring
      omega

private lemma blocks_cover_univ (n W : ℕ) (hW : 0 < W) :
    (List.range (n / W + 1)).foldl (fun acc b => acc ∪ blockOf n W b) ∅ = Finset.univ := by
  have hmem : ∀ (l : List ℕ) (x : Fin n),
      (∃ b ∈ l, x ∈ blockOf n W b) → x ∈ l.foldl (fun acc b => acc ∪ blockOf n W b) ∅ := by
    have hgen : ∀ (acc : Finset (Fin n)) (l : List ℕ) (x : Fin n),
        (x ∈ acc ∨ ∃ b ∈ l, x ∈ blockOf n W b) → x ∈ l.foldl (fun a b => a ∪ blockOf n W b) acc := by
      intro acc l; induction l generalizing acc with
      | nil => intro x hx; rcases hx with h1 | ⟨_, h2, _⟩; exact h1; simp at h2
      | cons y ys ihy =>
        intro x hx
        simp only [List.foldl_cons]
        apply ihy (acc ∪ blockOf n W y)
        rcases hx with h1 | ⟨b, hb, hxb⟩
        · exact Or.inl (Finset.mem_union_left _ h1)
        · rcases List.mem_cons.mp hb with rfl | hbs
          · exact Or.inl (Finset.mem_union_right _ hxb)
          · exact Or.inr ⟨b, hbs, hxb⟩
    intro l x hx; exact hgen ∅ l x (Or.inr hx)
  ext x
  simp only [Finset.mem_univ, iff_true]
  apply hmem
  refine ⟨x.val / W, List.mem_range.mpr ?_, ?_⟩
  · have : x.val / W ≤ n / W := Nat.div_le_div_right (le_of_lt x.isLt)
    omega
  · simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdm := Nat.div_add_mod x.val W
    have hm := Nat.mod_lt x.val hW
    rw [Nat.mul_comm] at hdm
    have h1 : (x.val / W + 1) * W = x.val / W * W + W := by ring
    omega

private def peelTower {n : ℕ} (h : ℕ) (bank : ℕ → ℕ → Finset (Fin n) → ℕ) :
    ℕ → Finset (Fin n) → (List (List ℕ) × Finset (Fin n))
  | 0, S => ([], S)
  | j + 1, S =>
      let W := scaleW h (j + 1)
      let res := peelBlocks (2 ^ (j + 1)) W S (List.range (n / W + 1))
      let ws := res.1.map (fun p => bank (j + 1) p.1 p.2)
      let sub := peelTower h bank j res.2
      (sub.1 ++ [ws], sub.2)

private lemma kraftTail_append (l1 l2 : List (List ℕ)) :
    kraftTail (l1 ++ l2) = kraftTail l1 + 2 ^ l1.length * kraftTail l2 := by
  induction l1 with
  | nil => simp [kraftTail]
  | cons b bs ih =>
    simp only [List.cons_append, kraftTail, List.length_cons, ih, pow_succ]
    ring

private lemma peelTower_props {n : ℕ} (h L : ℕ) (hn : 3 ≤ n) (hh : 200 < h)
    (hL : 2 ^ L ≤ h / 16) (hL_hi : h < 32 * 2 ^ L)
    (bank : ℕ → ℕ → Finset (Fin n) → ℕ) (bankEnd : ℕ)
    (s : List (Finset (Fin (2 * n)))) (lv : List ℕ)
    (hbank_lt : ∀ j, 1 ≤ j → j ≤ L → ∀ blk < n / scaleW h j + 1,
      ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j → bank j blk X < bankEnd)
    (hbank_sem : ∀ j, 1 ≤ j → j ≤ L → ∀ blk < n / scaleW h j + 1,
      ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j →
        s.getD (bank j blk X) ∅ = evenSet X ∧ lv.getD (bank j blk X) 0 ≤ j) :
    ∀ (k : ℕ), k ≤ L → ∀ (S : Finset (Fin n)),
      let res := peelTower h bank k S
      res.1.length = k ∧
      (∀ b ∈ res.1, ∀ u ∈ b, u < bankEnd) ∧
      (∀ idx : ℕ, (hidx : idx < res.1.length) → ∀ u ∈ res.1[idx], lv.getD u 0 ≤ idx + 1) ∧
      unionSupp s res.1.flatten ∪ evenSet res.2 = evenSet S ∧
      2 * kraftTail res.1 + res.2.card = S.card ∧
      (k = 0 → res.2.card = S.card ∧ (res.1.map List.length).sum = 0) ∧
      (1 ≤ k →
        res.2.card ≤ (n / scaleW h 1 + 1) * 2 ∧
        h * (res.1.map List.length).sum ≤
          32 * 2 ^ (L - k) * S.card +
          32 * (∑ m ∈ Finset.range (k - 1), n / 2 ^ (L - k + m + 1)) +
          4 * h * (k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro _ S
    refine ⟨rfl, fun _ h1 => by simp [peelTower] at h1, fun _ h1 => by simp [peelTower] at h1,
      by simp [peelTower, unionSupp_nil], by simp [peelTower, kraftTail],
      fun _ => ⟨rfl, rfl⟩, fun h0 => by omega⟩
  | succ j ih =>
    intro hjL S
    have hj1 : 1 ≤ j + 1 := by omega
    have hW_pos : 0 < scaleW h (j + 1) := by dsimp only [scaleW]; positivity
    have hpb := peelBlocks_props (n := n) (2 ^ (j + 1)) (scaleW h (j + 1)) (by positivity) hW_pos S
      (List.range (n / scaleW h (j + 1) + 1)) List.nodup_range
    rw [blocks_cover_univ n (scaleW h (j + 1)) hW_pos, Finset.inter_univ] at hpb
    set resP := peelBlocks (2 ^ (j + 1)) (scaleW h (j + 1)) S (List.range (n / scaleW h (j + 1) + 1))
    set ws := resP.1.map (fun p => bank (j + 1) p.1 p.2)
    have hsub := ih (by omega) resP.2
    set sub := peelTower h bank j resP.2
    have hres1 : (peelTower h bank (j + 1) S).1 = sub.1 ++ [ws] := rfl
    have hres2 : (peelTower h bank (j + 1) S).2 = sub.2 := rfl
    have hws_lt : ∀ u ∈ ws, u < bankEnd := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hpp := hpb.1 p hp
      exact hbank_lt (j + 1) hj1 hjL p.1 (List.mem_range.mp hpp.1) p.2 hpp.2.1 hpp.2.2
    have hws_lv : ∀ u ∈ ws, lv.getD u 0 ≤ j + 1 := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hpp := hpb.1 p hp
      exact (hbank_sem (j + 1) hj1 hjL p.1 (List.mem_range.mp hpp.1) p.2 hpp.2.1 hpp.2.2).2
    have hws_supp : unionSupp s ws = evenSet (resP.1.foldl (fun acc p => acc ∪ p.2) ∅) := by
      have haux : ∀ (l : List (ℕ × Finset (Fin n))),
          (∀ p ∈ l, s.getD (bank (j + 1) p.1 p.2) ∅ = evenSet p.2) →
          unionSupp s (l.map (fun p => bank (j + 1) p.1 p.2)) =
            evenSet (l.foldl (fun acc p => acc ∪ p.2) ∅) := by
        intro l; induction l with
        | nil => intro _; simp [unionSupp_nil, evenSet]
        | cons p ps ihp =>
          intro hpl
          have hfold : ∀ (acc : Finset (Fin n)) (xs : List (ℕ × Finset (Fin n))),
              xs.foldl (fun a q => a ∪ q.2) acc = acc ∪ xs.foldl (fun a q => a ∪ q.2) ∅ := by
            intro acc xs; induction xs generalizing acc with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.foldl_cons, Finset.empty_union]
              rw [ihy (acc ∪ y.2), ihy y.2, Finset.union_assoc]
          simp only [List.map_cons, unionSupp_cons, List.foldl_cons, Finset.empty_union]
          rw [hpl p List.mem_cons_self, ihp (fun q hq => hpl q (List.mem_cons_of_mem p hq)),
            hfold p.2 ps, evenSet_union]
      exact haux resP.1 fun p hp => by
        have hpp := hpb.1 p hp
        exact (hbank_sem (j + 1) hj1 hjL p.1 (List.mem_range.mp hpp.1) p.2 hpp.2.1 hpp.2.2).1
    refine ⟨by rw [hres1, List.length_append, hsub.1]; simp, ?_, ?_, ?_, ?_, fun h0 => by omega, fun _ => ?_⟩
    · intro b hb u hu
      rw [hres1, List.mem_append] at hb
      rcases hb with h1 | h2
      · exact hsub.2.1 b h1 u hu
      · simp only [List.mem_singleton] at h2; subst h2; exact hws_lt u hu
    · intro idx hidx u hu
      dsimp only [peelTower] at hidx hu
      by_cases hlt : idx < sub.1.length
      · have heq : (sub.1 ++ [ws])[idx]'hidx = sub.1[idx]'hlt := List.getElem_append_left hlt
        rw [heq] at hu
        exact hsub.2.2.1 idx hlt u hu
      · have hidx_len : idx < sub.1.length + 1 := by simpa [sub] using hidx
        have hidx_eq : idx = sub.1.length := by omega
        have heq : (sub.1 ++ [ws])[idx]'hidx = ws := by
          rw [List.getElem_append_right (by omega)]; simp [hidx_eq]
        rw [heq] at hu
        have := hws_lv u hu
        have := hsub.1; omega
    · rw [hres1, hres2, List.flatten_append, List.flatten_singleton, unionSupp_append]
      calc (unionSupp s sub.1.flatten ∪ unionSupp s ws) ∪ evenSet sub.2
          = unionSupp s ws ∪ (unionSupp s sub.1.flatten ∪ evenSet sub.2) := by
            ext x; simp [or_left_comm, or_comm, or_assoc]
        _ = evenSet (resP.1.foldl (fun acc p => acc ∪ p.2) ∅) ∪ evenSet resP.2 := by
            rw [hws_supp, hsub.2.2.2.1]
        _ = evenSet S := by rw [← evenSet_union, hpb.2.1]
    · rw [hres1, hres2, kraftTail_append, hsub.1]
      have hkt_ws : kraftTail [ws] = resP.1.length := by simp [kraftTail, ws]
      rw [hkt_ws]
      have h1 := hsub.2.2.2.2.1
      have h2 := hpb.2.2.1
      have hp : 2 * (2 ^ j * resP.1.length) = resP.1.length * 2 ^ (j + 1) := by rw [pow_succ]; ring
      omega
    · have hresP_rem : resP.2.card ≤ (n / scaleW h (j + 1) + 1) * 2 ^ (j + 1) := by
        have := hpb.2.2.2; rwa [List.length_range] at this
      have hws_len : ws.length = resP.1.length := List.length_map ..
      have hws_bound : h * ws.length ≤ 32 * 2 ^ (L - (j + 1)) * S.card := by
        have h1 : ws.length * 2 ^ (j + 1) ≤ S.card := by rw [hws_len]; have := hpb.2.2.1; omega
        have hpL : 2 ^ L = 2 ^ (L - (j + 1)) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        calc h * ws.length ≤ (32 * 2 ^ L) * ws.length := Nat.mul_le_mul_right _ (le_of_lt hL_hi)
          _ = 32 * 2 ^ (L - (j + 1)) * (ws.length * 2 ^ (j + 1)) := by rw [hpL]; ring
          _ ≤ 32 * 2 ^ (L - (j + 1)) * S.card := Nat.mul_le_mul_left _ h1
      cases j with
      | zero =>
        have hsub0 := hsub.2.2.2.2.2.1 rfl
        refine ⟨by rw [hres2, hsub0.1]; simpa using hresP_rem, ?_⟩
        rw [hres1, List.map_append, List.sum_append, hsub0.2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
          Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero]
        exact hws_bound
      | succ j' =>
        have hsub1 := hsub.2.2.2.2.2.2 (by omega)
        refine ⟨by rw [hres2]; exact hsub1.1, ?_⟩
        rw [hres1, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hdist : h * ((sub.1.map List.length).sum + ws.length) =
            h * (sub.1.map List.length).sum + h * ws.length := by ring
        rw [hdist]
        -- Bound 32 * 2 ^ (L - (j' + 1)) * resP.2.card
        set m := L - (j' + 2)
        have hLm : L - (j' + 1) = m + 1 := by omega
        have hE_ge : 2 ^ (2 * m + 2) ≤ 2 ^ (h / (4 * 2 ^ (j' + 2))) := by
          have hdiv : 4 * 2 ^ m ≤ h / (4 * 2 ^ (j' + 2)) := by
            rw [Nat.le_div_iff_mul_le (by positivity)]
            have hp : 2 ^ m * 2 ^ (j' + 2) = 2 ^ L := by rw [← pow_add]; congr 1; omega
            calc 4 * 2 ^ m * (4 * 2 ^ (j' + 2)) = 16 * (2 ^ m * 2 ^ (j' + 2)) := by ring
              _ = 16 * 2 ^ L := by rw [hp]
              _ ≤ h := by omega
          exact Nat.pow_le_pow_right (by omega) (le_trans (two_mul_add_two_le m) hdiv)
        have hdiv_le : (n / scaleW h (j' + 2)) * 2 ^ (j' + 2) ≤ n / 2 ^ (h / (4 * 2 ^ (j' + 2))) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hmul := Nat.div_mul_le_self n (scaleW h (j' + 2))
          dsimp only [scaleW] at hmul ⊢
          calc n / (2 ^ (j' + 2) * 2 ^ (h / (4 * 2 ^ (j' + 2)))) * 2 ^ (j' + 2) * 2 ^ (h / (4 * 2 ^ (j' + 2)))
              = n / (2 ^ (j' + 2) * 2 ^ (h / (4 * 2 ^ (j' + 2)))) * (2 ^ (j' + 2) * 2 ^ (h / (4 * 2 ^ (j' + 2)))) := by ring
            _ ≤ n := hmul
        have hterm1 : 2 ^ (m + 1) * (n / 2 ^ (h / (4 * 2 ^ (j' + 2)))) ≤ n / 2 ^ (m + 1) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hmul := Nat.div_mul_le_self n (2 ^ (h / (4 * 2 ^ (j' + 2))))
          have hp : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
          calc 2 ^ (m + 1) * (n / 2 ^ (h / (4 * 2 ^ (j' + 2)))) * 2 ^ (m + 1)
              = (n / 2 ^ (h / (4 * 2 ^ (j' + 2)))) * 2 ^ (2 * m + 2) := by rw [← hp]; ring
            _ ≤ (n / 2 ^ (h / (4 * 2 ^ (j' + 2)))) * 2 ^ (h / (4 * 2 ^ (j' + 2))) :=
                Nat.mul_le_mul_left _ hE_ge
            _ ≤ n := hmul
        have hterm2 : 32 * 2 ^ (m + 1) * 2 ^ (j' + 2) ≤ 4 * h := by
          have hp : 2 ^ (m + 1) * 2 ^ (j' + 2) = 2 * 2 ^ L := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
          calc 32 * 2 ^ (m + 1) * 2 ^ (j' + 2) = 32 * (2 ^ (m + 1) * 2 ^ (j' + 2)) := by ring
            _ = 64 * 2 ^ L := by rw [hp]; ring
            _ ≤ 4 * h := by omega
        have hrem_bd : 32 * 2 ^ (L - (j' + 1)) * resP.2.card ≤ 32 * (n / 2 ^ (m + 1)) + 4 * h := by
          rw [hLm]
          calc 32 * 2 ^ (m + 1) * resP.2.card
              ≤ 32 * 2 ^ (m + 1) * ((n / scaleW h (j' + 2) + 1) * 2 ^ (j' + 2)) :=
                Nat.mul_le_mul_left _ hresP_rem
            _ = 32 * (2 ^ (m + 1) * ((n / scaleW h (j' + 2)) * 2 ^ (j' + 2))) +
                32 * 2 ^ (m + 1) * 2 ^ (j' + 2) := by ring
            _ ≤ 32 * (2 ^ (m + 1) * (n / 2 ^ (h / (4 * 2 ^ (j' + 2))))) + 4 * h :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdiv_le)) hterm2
            _ ≤ 32 * (n / 2 ^ (m + 1)) + 4 * h :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hterm1) (le_refl _)
        have hsum_eq : (∑ r ∈ Finset.range (j' + 1), n / 2 ^ (m + r + 1)) =
            n / 2 ^ (m + 1) + ∑ r ∈ Finset.range j', n / 2 ^ (L - (j' + 1) + r + 1) := by
          rw [Finset.sum_range_succ', add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 2; omega
        have hsub_bd := hsub1.2
        have hj'_sub : j' + 1 + 1 - 1 = j' + 1 := by omega
        have hj'_sub2 : j' + 1 - 1 = j' := by omega
        rw [hj'_sub2] at hsub_bd
        rw [hj'_sub, hsum_eq]
        have h4h : 4 * h * (j' + 1) = 4 * h * j' + 4 * h := by ring
        omega

-- =====================================================================
-- Section 7: Final Assembly (Small h ≤ 200 and Large h > 200)
-- =====================================================================

private def allPairs (n : ℕ) : List (Bool × Fin n) :=
  (List.finRange n).map (fun i => (false, i)) ++ (List.finRange n).map (fun i => (true, i))

private lemma mem_allPairs {n : ℕ} (b : Bool) (i : Fin n) : (b, i) ∈ allPairs n := by
  dsimp only [allPairs]
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private lemma length_allPairs (n : ℕ) : (allPairs n).length = 2 * n := by
  simp [allPairs]; ring

private lemma build_from_buckets_finish {n h cap : ℕ}
    (M : Bool → Fin n → Finset (Fin n))
    (hM : ∀ b i, (M b i).Nonempty ∧ (M b i).card ≤ 2 ^ h)
    (bankGs : List Gate)
    (hbank_good : OR2Good (2 * n) bankGs)
    (hbank_lv : AllLvLe h (levelFrom bankGs (initLevel n)))
    (mkBuckets : Bool → Fin n → (List ℕ × List (List ℕ)))
    (hcap_total : h * (bankGs.length + 2 * n * cap) ≤ 400 * n * n)
    (hmk : ∀ b i,
      (mkBuckets b i).2.length = h ∧
      1 ≤ totalWires (mkBuckets b i).1 (mkBuckets b i).2 ∧
      kraft (mkBuckets b i).1 (mkBuckets b i).2 = (M b i).card ∧
      totalWires (mkBuckets b i).1 (mkBuckets b i).2 ≤ cap ∧
      (∀ u ∈ (mkBuckets b i).1, u < 2 * n + bankGs.length) ∧
      (∀ bk ∈ (mkBuckets b i).2, ∀ u ∈ bk, u < 2 * n + bankGs.length) ∧
      unionSupp (suppFrom bankGs (initSupp n)) ((mkBuckets b i).1 ++ (mkBuckets b i).2.flatten) = targetSet i (M b i) ∧
      (∀ u ∈ (mkBuckets b i).1, (levelFrom bankGs (initLevel n)).getD u 0 ≤ 0) ∧
      (∀ idx : ℕ, (hidx : idx < (mkBuckets b i).2.length) →
        ∀ u ∈ (mkBuckets b i).2[idx], (levelFrom bankGs (initLevel n)).getD u 0 ≤ idx + 1)) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      h * C.size ≤ 400 * n * n ∧
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        (∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
        ∀ b i, ∃ w < 2 * n + C.size, (∀ d : ℕ, (M b i).card ≤ 2 ^ d → level w ≤ d) ∧
          ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
  set m0 := 2 * n + bankGs.length
  have hT := buildTargetsFromBuckets_props (n := n) h cap mkBuckets M (allPairs n) m0 (by
    intro p _
    have hm := hmk p.1 p.2
    exact ⟨hm.1, hm.2.1, hm.2.2.1, (hM p.1 p.2).2, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
  set rT := buildTargetsFromBuckets h mkBuckets (allPairs n) m0
  let gs : List Gate := bankGs ++ rT.1
  let C : Circuit := ⟨gs, 0⟩
  have hgood : OR2Good (2 * n) gs := or2Good_append hbank_good hT.2.1
  have hbank_s_len : (suppFrom bankGs (initSupp n)).length = m0 := by
    rw [length_suppFrom]; simp [initSupp, m0]
  have hbank_lv_len : (levelFrom bankGs (initLevel n)).length = m0 := by
    rw [length_levelFrom]; simp [initLevel, m0]
  have hT_sem := hT.2.2 (suppFrom bankGs (initSupp n)) (levelFrom bankGs (initLevel n))
    hbank_s_len hbank_lv_len hbank_lv (by
      intro p _
      have hm := hmk p.1 p.2
      exact ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩)
  have hAllLv : AllLvLe h (levelFrom gs (initLevel n)) := by
    rw [levelFrom_append]; exact hT_sem.1
  have hSize : h * C.size ≤ 400 * n * n := by
    have h1 : C.size ≤ bankGs.length + 2 * n * cap := by
      change (bankGs ++ rT.1).length ≤ _
      rw [List.length_append]
      have := hT.1; rw [length_allPairs] at this; omega
    exact le_trans (Nat.mul_le_mul_left h h1) hcap_total
  have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C := by
    intro j hj u hu; exact (hgood j hj).2.2 u hu
  have hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hgood j hj
    have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by simp [List.getD, List.getElem?_eq_getElem hj]
    change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧ (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
    rw [hget] at hgj
    exact ⟨hgj.1, hgj.2.1⟩
  let level : ℕ → ℕ := fun w => (levelFrom gs (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt gs (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, List.getElem?_replicate, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hAllLv (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux gs (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  have hwire_eval : ∀ b i, ∃ w < 2 * n + C.size, (∀ d : ℕ, (M b i).card ≤ 2 ^ d → level w ≤ d) ∧
      ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro b i
    have hpair := hT_sem.2 (b, i) (mem_allPairs b i)
    have hlt : rT.2 b i < 2 * n + gs.length := by
      have hp1 := hpair.1; dsimp only [m0] at hp1
      dsimp only [gs]; rw [List.length_append]; omega
    refine ⟨rT.2 b i, hlt,
      fun d hd => by dsimp only [level]; rw [levelFrom_append]; exact hpair.2.2 d hd, fun l => ?_⟩
    change (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD (rT.2 b i) false = _
    rw [wiresFrom_unit_eq_supp gs hgood l (rT.2 b i) hlt, suppFrom_append, hpair.2.1]
    by_cases hmem : l ∈ targetSet i (M b i)
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i (M b i) l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i (M b i) l).mpr hx))]
  refine ⟨C, ⟨hRB, hOr2, fun b i => ?_⟩, hSize, level, hlv0, hlv_gate, hwire_eval⟩
  obtain ⟨w, hw, _, hev⟩ := hwire_eval b i
  exact ⟨w, hw, hev⟩

private lemma L_lib_1860_core (n h : ℕ) (hn : 3 ≤ n) (hh : 8 ≤ h) (hlo : 2 ^ h ≤ n) (hhi : n < 2 ^ (h + 1))
    (M : Bool → Fin n → Finset (Fin n)) (hM : ∀ b i, (M b i).Nonempty ∧ (M b i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      h * C.size ≤ 400 * n * n ∧
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        (∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
        ∀ b i, ∃ w < 2 * n + C.size, (∀ d : ℕ, (M b i).card ≤ 2 ^ d → level w ≤ d) ∧
          ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
  by_cases hsmall : h ≤ 200
  · -- Case A: h ≤ 200, naive balanced carry-tree from input wires
    let mkBuckets : Bool → Fin n → (List ℕ × List (List ℕ)) := fun b i =>
      (((M b i).sort (· ≤ ·)).map (fun j => (targetWire i j).val), List.replicate h [])
    have hkt_nil : ∀ r : ℕ, kraftTail (List.replicate r []) = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, kraftTail, ih]
    have hsum_nil : ∀ r : ℕ, ((List.replicate r ([] : List ℕ)).map List.length).sum = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    have hflat_nil : ∀ r : ℕ, (List.replicate r ([] : List ℕ)).flatten = [] := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    apply build_from_buckets_finish M hM [] (or2Good_nil _) (allLvLe_init n h) mkBuckets (cap := n)
    · simp only [List.length_nil, zero_add]
      have h1 : h * (2 * n * n) ≤ 200 * (2 * n * n) := Nat.mul_le_mul_right _ hsmall
      linarith
    · intro b i
      have hne := (hM b i).1
      have hlen : ((mkBuckets b i).1).length = (M b i).card := by
        simp [mkBuckets, Finset.length_sort]
      have hcard_pos : 1 ≤ (M b i).card := Finset.card_pos.mpr hne
      have hcard_le : (M b i).card ≤ n := by
        have := Finset.card_le_univ (M b i); simpa using this
      refine ⟨by simp [mkBuckets],
        by dsimp only [totalWires, mkBuckets]; rw [hsum_nil]; simp [Finset.length_sort]; omega,
        by dsimp only [kraft, mkBuckets]; rw [hkt_nil]; simp [Finset.length_sort],
        by dsimp only [totalWires, mkBuckets]; rw [hsum_nil]; simp [Finset.length_sort]; exact hcard_le,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        simp only [mkBuckets, List.mem_map] at hu
        obtain ⟨j, _, rfl⟩ := hu
        have := (targetWire i j).isLt; omega
      · intro bk hbk
        have := List.eq_of_mem_replicate hbk; subst this; intro _ hu; simp at hu
      · simp only [mkBuckets, hflat_nil, List.append_nil, suppFrom, List.foldl_nil]
        have haux : ∀ (l : List (Fin n)),
            unionSupp (initSupp n) (l.map (fun j => (targetWire i j).val)) = targetSet i l.toFinset := by
          intro l; induction l with
          | nil => simp [unionSupp_nil, targetSet]
          | cons j js ih =>
            simp only [List.map_cons, unionSupp_cons, ih, List.toFinset_cons, targetSet, Finset.image_insert]
            have hget : (initSupp n).getD (targetWire i j).val ∅ = {targetWire i j} := by
              dsimp only [initSupp]
              rw [getD_ofFn _ _ ∅ (targetWire i j).isLt]
            rw [hget]; ext x; simp
        rw [haux]
        have htf : ((M b i).sort (· ≤ ·)).toFinset = M b i := by
          ext x; rw [List.mem_toFinset, Finset.mem_sort]
        rw [htf]
      · intro u hu
        simp only [mkBuckets, List.mem_map] at hu
        obtain ⟨j, _, rfl⟩ := hu
        have hlt := (targetWire i j).isLt
        simp [levelFrom, initLevel, List.getD, List.getElem?_replicate, hlt]
      · intro idx hidx u hu
        have heq : (mkBuckets b i).2[idx]'hidx = [] := by simp [mkBuckets]
        rw [heq] at hu; simp at hu
  · -- Case B: h > 200, multi-scale block tower
    have hh200 : 200 < h := by omega
    let L : ℕ := Nat.log 2 (h / 16)
    have hL_le : 2 ^ L ≤ h / 16 := Nat.pow_log_le_self 2 (by omega)
    have hL_lt : h / 16 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (h / 16)
    have hL_hi : h < 32 * 2 ^ L := by rw [pow_succ] at hL_lt; omega
    have hL_pos : 1 ≤ L := by
      have h2L : 2 ≤ 2 ^ L := by omega
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hL0] at h2L; simp at h2L
    have hL_le_h : L ≤ h := by
      have : L < 2 ^ L := Nat.lt_two_pow_self; omega
    let js : List ℕ := (List.range L).map (· + 1)
    have hjs_valid : ∀ j ∈ js, 1 ≤ j ∧ 2 ^ j ≤ h / 16 := by
      intro j hj
      simp only [js, List.mem_map, List.mem_range] at hj
      obtain ⟨r, hr, rfl⟩ := hj
      exact ⟨by omega, le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hL_le⟩
    have hbank := buildAllScales_props n h hn hh200 js (2 * n) (le_refl _) hjs_valid
    set rB := buildAllScales n h js (2 * n)
    have hbank_sem := hbank.2.2.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
      (allLvLe_init n h) (fun x => by
        have hx : 2 * x.val < 2 * n := by have := x.isLt; omega
        exact ⟨by dsimp only [initSupp]; rw [getD_ofFn _ _ ∅ hx]; rfl,
          by simp [initLevel, List.getD, List.getElem?_replicate, hx]⟩)
    set sB := suppFrom rB.1 (initSupp n)
    set lvB := levelFrom rB.1 (initLevel n)
    set mB := 2 * n + rB.1.length
    have hbank_lt' : ∀ j, 1 ≤ j → j ≤ L → ∀ blk < n / scaleW h j + 1,
        ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j → rB.2 j blk X < mB := by
      intro j hj1 hjL blk hblk X hXB hXc
      have hjm : j ∈ js := List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩
      exact hbank.2.2.1 j hjm blk hblk X hXB hXc
    have hbank_sem' : ∀ j, 1 ≤ j → j ≤ L → ∀ blk < n / scaleW h j + 1,
        ∀ X ⊆ blockOf n (scaleW h j) blk, X.card = 2 ^ j →
          sB.getD (rB.2 j blk X) ∅ = evenSet X ∧ lvB.getD (rB.2 j blk X) 0 ≤ j := by
      intro j hj1 hjL blk hblk X hXB hXc
      have hjm : j ∈ js := List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩
      exact hbank_sem.2 j hjm blk hblk X hXB hXc
    let mkBuckets : Bool → Fin n → (List ℕ × List (List ℕ)) := fun b i =>
      let S := (M b i).erase i
      let pt := peelTower h rB.2 L S
      let b0 := ((pt.2.sort (· ≤ ·)).map (fun j => 2 * j.val)) ++
        (if i ∈ M b i then [2 * i.val + 1] else [])
      (b0, pt.1 ++ List.replicate (h - L) [])
    have hkt_nil : ∀ r : ℕ, kraftTail (List.replicate r []) = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, kraftTail, ih]
    have hsum_nil : ∀ r : ℕ, ((List.replicate r ([] : List ℕ)).map List.length).sum = 0 := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    have hflat_nil : ∀ r : ℕ, (List.replicate r ([] : List ℕ)).flatten = [] := by
      intro r; induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, ih]
    -- Cube & exponential inequalities for h > 200
    have hcube : h ^ 3 ≤ 2 ^ (h / 2) := pow2_ge_cube h (by omega)
    have h3h8 : h ^ 3 * 2 ^ (3 * h / 8) ≤ n := by
      calc h ^ 3 * 2 ^ (3 * h / 8)
          ≤ 2 ^ (h / 2) * 2 ^ (3 * h / 8) := Nat.mul_le_mul_right _ hcube
        _ = 2 ^ (h / 2 + 3 * h / 8) := (pow_add ..).symm
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := hlo
    have hbank_cost : h * rB.1.length ≤ n * n := by
      have hjs_len : js.length = L := by simp [js]
      have h1 := hbank.1
      rw [hjs_len] at h1
      calc h * rB.1.length
          ≤ h * (L * (n * (h * 2 ^ (3 * h / 8)))) := Nat.mul_le_mul_left h h1
        _ ≤ h * (h * (n * (h * 2 ^ (3 * h / 8)))) :=
            Nat.mul_le_mul_left h (Nat.mul_le_mul_right _ hL_le_h)
        _ = n * (h ^ 3 * 2 ^ (3 * h / 8)) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n h3h8
    have hcap_def : ∀ b i, h * totalWires (mkBuckets b i).1 (mkBuckets b i).2 ≤ 68 * n := by
      intro b i
      set S := (M b i).erase i
      have hpt := peelTower_props h L hn hh200 hL_le hL_hi rB.2 mB sB lvB hbank_lt' hbank_sem' L (le_refl L) S
      set pt := peelTower h rB.2 L S
      have h1 := hpt.2.2.2.2.2.2 hL_pos
      have hS_le : S.card ≤ n := by have := Finset.card_le_univ S; simpa using this
      have hsum_pt : h * (pt.1.map List.length).sum ≤ 64 * n + 4 * h * L := by
        have hbd := h1.2
        rw [Nat.sub_self, pow_zero, mul_one] at hbd
        have hgeom : (∑ m ∈ Finset.range (L - 1), n / 2 ^ (0 + m + 1)) ≤ n := by
          have heq : (∑ m ∈ Finset.range (L - 1), n / 2 ^ (0 + m + 1)) =
              ∑ m ∈ Finset.range (L - 1), n / 2 ^ (m + 1) :=
            Finset.sum_congr rfl fun m _ => by simp
          rw [heq]; exact sum_div_pow2_le (L - 1) n
        have h4L : 4 * h * (L - 1) ≤ 4 * h * L := Nat.mul_le_mul_left _ (Nat.sub_le L 1)
        calc h * (pt.1.map List.length).sum
            ≤ 32 * S.card + 32 * (∑ m ∈ Finset.range (L - 1), n / 2 ^ (0 + m + 1)) + 4 * h * (L - 1) := hbd
          _ ≤ 32 * n + 32 * n + 4 * h * L := by nlinarith
          _ = 64 * n + 4 * h * L := by ring
      have hE1_ge : h ≤ 2 ^ (h / 8) := le_pow2_div8 h (by omega)
      have hrem_bd : h * pt.2.card ≤ n + 2 * h := by
        have hW1 : scaleW h 1 = 2 * 2 ^ (h / 8) := by
          dsimp only [scaleW]; congr 1
        have hr1 : pt.2.card ≤ (n / (2 * 2 ^ (h / 8)) + 1) * 2 := by
          rw [← hW1]; exact h1.1
        have hdiv1 : (n / (2 * 2 ^ (h / 8))) * 2 ≤ n / 2 ^ (h / 8) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have hm := Nat.div_mul_le_self n (2 * 2 ^ (h / 8))
          calc n / (2 * 2 ^ (h / 8)) * 2 * 2 ^ (h / 8)
              = n / (2 * 2 ^ (h / 8)) * (2 * 2 ^ (h / 8)) := by ring
            _ ≤ n := hm
        have hdiv2 : h * (n / 2 ^ (h / 8)) ≤ n := by
          calc h * (n / 2 ^ (h / 8)) ≤ 2 ^ (h / 8) * (n / 2 ^ (h / 8)) := Nat.mul_le_mul_right _ hE1_ge
            _ ≤ n := Nat.mul_div_le n (2 ^ (h / 8))
        calc h * pt.2.card ≤ h * ((n / (2 * 2 ^ (h / 8)) + 1) * 2) := Nat.mul_le_mul_left h hr1
          _ = h * ((n / (2 * 2 ^ (h / 8))) * 2) + 2 * h := by ring
          _ ≤ h * (n / 2 ^ (h / 8)) + 2 * h := Nat.add_le_add_right (Nat.mul_le_mul_left h hdiv1) _
          _ ≤ n + 2 * h := Nat.add_le_add_right hdiv2 _
      have hquad : 4 * h * L + 3 * h ≤ 3 * n := by
        have hh2 : h ^ 3 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h3h8
        have h4h2 : 4 * h * L ≤ 4 * h * h := Nat.mul_le_mul_left _ hL_le_h
        nlinarith
      have htot_eq : totalWires (mkBuckets b i).1 (mkBuckets b i).2 ≤
          pt.2.card + 1 + (pt.1.map List.length).sum := by
        dsimp only [totalWires, mkBuckets, pt, S]
        rw [List.map_append, List.sum_append, hsum_nil, add_zero, List.length_append,
          List.length_map, Finset.length_sort]
        by_cases hi : i ∈ M b i
        · simp [hi]
        · simp [hi]
      calc h * totalWires (mkBuckets b i).1 (mkBuckets b i).2
          ≤ h * (pt.2.card + 1 + (pt.1.map List.length).sum) := Nat.mul_le_mul_left h htot_eq
        _ = h * pt.2.card + h + h * (pt.1.map List.length).sum := by ring
        _ ≤ (n + 2 * h) + h + (64 * n + 4 * h * L) := by omega
        _ = 65 * n + (4 * h * L + 3 * h) := by ring
        _ ≤ 65 * n + 3 * n := by omega
        _ = 68 * n := by ring
    let cap := 68 * n / h
    have hcap_le : ∀ b i, totalWires (mkBuckets b i).1 (mkBuckets b i).2 ≤ cap := by
      intro b i
      dsimp only [cap]
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      exact hcap_def b i
    apply build_from_buckets_finish M hM rB.1 hbank.2.1 hbank_sem.1 mkBuckets (cap := cap)
    · have h1 : h * (2 * n * cap) ≤ 136 * n * n := by
        have hdiv : h * cap ≤ 68 * n := Nat.mul_div_le (68 * n) h
        calc h * (2 * n * cap) = 2 * n * (h * cap) := by ring
          _ ≤ 2 * n * (68 * n) := Nat.mul_le_mul_left _ hdiv
          _ = 136 * n * n := by ring
      calc h * (rB.1.length + 2 * n * cap) = h * rB.1.length + h * (2 * n * cap) := by ring
        _ ≤ n * n + 136 * n * n := Nat.add_le_add hbank_cost h1
        _ ≤ 400 * n * n := by nlinarith
    · intro b i
      set S := (M b i).erase i
      have hpt := peelTower_props h L hn hh200 hL_le hL_hi rB.2 mB sB lvB hbank_lt' hbank_sem' L (le_refl L) S
      set pt := peelTower h rB.2 L S
      have hkr_eq : kraft (mkBuckets b i).1 (mkBuckets b i).2 = (M b i).card := by
        dsimp only [kraft, mkBuckets]
        rw [kraftTail_append, hkt_nil, mul_zero, add_zero, List.length_append, List.length_map,
          Finset.length_sort]
        have h2 := hpt.2.2.2.2.1
        dsimp only [pt, S] at h2
        by_cases hi : i ∈ M b i
        · rw [if_pos hi]; simp only [List.length_cons, List.length_nil]
          have hce : (M b i).card = ((M b i).erase i).card + 1 := (Finset.card_erase_add_one hi).symm
          omega
        · rw [if_neg hi]; simp only [List.length_nil, add_zero]
          have hce : (M b i).erase i = M b i := Finset.erase_eq_of_notMem hi
          rw [hce] at h2 ⊢; omega
      have htot_pos : 1 ≤ totalWires (mkBuckets b i).1 (mkBuckets b i).2 := by
        by_contra h0
        have htot0 : totalWires (mkBuckets b i).1 (mkBuckets b i).2 = 0 := by omega
        dsimp only [totalWires] at htot0
        have hb0_0 : (mkBuckets b i).1.length = 0 := by omega
        have hsum0 : ((mkBuckets b i).2.map List.length).sum = 0 := by omega
        have hkt0 : ∀ l : List (List ℕ), (l.map List.length).sum = 0 → kraftTail l = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons x xs ihx =>
            intro hs0; simp only [List.map_cons, List.sum_cons] at hs0
            dsimp only [kraftTail]; rw [ihx (by omega)]; omega
        have hkr0 : kraft (mkBuckets b i).1 (mkBuckets b i).2 = 0 := by
          dsimp only [kraft]; rw [hb0_0, hkt0 _ hsum0]
        rw [hkr_eq] at hkr0
        have := Finset.card_pos.mpr (hM b i).1
        omega
      refine ⟨by dsimp only [mkBuckets]; rw [List.length_append, hpt.1, List.length_replicate]; omega,
        htot_pos, hkr_eq, hcap_le b i, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        dsimp only [mkBuckets] at hu
        rw [List.mem_append] at hu
        rcases hu with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
          have := j.isLt; omega
        · split_ifs at h2
          · simp only [List.mem_singleton] at h2; subst h2; have := i.isLt; omega
          · simp at h2
      · intro bk hbk u hu
        dsimp only [mkBuckets] at hbk
        rw [List.mem_append] at hbk
        rcases hbk with h1 | h2
        · exact hpt.2.1 bk h1 u hu
        · have := List.eq_of_mem_replicate h2; subst this; simp at hu
      · dsimp only [mkBuckets]
        rw [List.flatten_append, hflat_nil, List.append_nil, unionSupp_append, unionSupp_append]
        have hev_sort : unionSupp sB ((pt.2.sort (· ≤ ·)).map (fun j => 2 * j.val)) = evenSet pt.2 := by
          have haux : ∀ (l : List (Fin n)),
              unionSupp sB (l.map (fun j => 2 * j.val)) = evenSet l.toFinset := by
            intro l; induction l with
            | nil => simp [unionSupp_nil, evenSet]
            | cons j js ih =>
              simp only [List.map_cons, unionSupp_cons, ih, List.toFinset_cons, evenSet, Finset.image_insert]
              have hget : sB.getD (2 * j.val) ∅ = {evenWire j} := by
                have hjlt : 2 * j.val < 2 * n := by have := j.isLt; omega
                rw [getD_suppFrom_lt rB.1 (initSupp n) _ (by simp [initSupp, hjlt])]
                dsimp only [initSupp]; rw [getD_ofFn _ _ ∅ hjlt]; rfl
              rw [hget]; ext x; simp
          rw [haux]
          have htf : (pt.2.sort (· ≤ ·)).toFinset = pt.2 := by ext x; rw [List.mem_toFinset, Finset.mem_sort]
          rw [htf]
        rw [hev_sort]
        have hcomb : (evenSet pt.2 ∪ unionSupp sB (if i ∈ M b i then [2 * i.val + 1] else [])) ∪
            unionSupp sB pt.1.flatten =
            (unionSupp sB pt.1.flatten ∪ evenSet pt.2) ∪
            unionSupp sB (if i ∈ M b i then [2 * i.val + 1] else []) := by
          ext x; simp [or_comm, or_assoc, or_left_comm]
        rw [hcomb, hpt.2.2.2.1]
        have hS_target : evenSet S = targetSet i S := by
          ext l
          simp only [evenSet, targetSet, Finset.mem_image]
          constructor <;> rintro ⟨j, hj, rfl⟩
          · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            exact ⟨j, hj, Fin.ext (by simp [evenWire, targetWire, hji])⟩
          · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            exact ⟨j, hj, Fin.ext (by simp [evenWire, targetWire, hji])⟩
        rw [hS_target]
        by_cases hi : i ∈ M b i
        · rw [if_pos hi, unionSupp_cons, unionSupp_nil, Finset.union_empty]
          have hget : sB.getD (2 * i.val + 1) ∅ = {targetWire i i} := by
            have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
            rw [getD_suppFrom_lt rB.1 (initSupp n) _ (by simp [initSupp, hilt])]
            dsimp only [initSupp]; rw [getD_ofFn _ _ ∅ hilt]
            congr 1; exact Fin.ext (by simp [targetWire])
          rw [hget]
          have hM_eq : M b i = insert i S := (Finset.insert_erase hi).symm
          rw [hM_eq]; dsimp only [targetSet]; rw [Finset.image_insert]; ext x; simp [or_comm]
        · rw [if_neg hi, unionSupp_nil, Finset.union_empty]
          have hSe : S = M b i := Finset.erase_eq_of_notMem hi
          rw [hSe]
      · intro u hu
        dsimp only [mkBuckets] at hu
        rw [List.mem_append] at hu
        have hlt2n : u < 2 * n := by
          rcases hu with h1 | h2
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; have := j.isLt; omega
          · split_ifs at h2
            · simp only [List.mem_singleton] at h2; subst h2; have := i.isLt; omega
            · simp at h2
        rw [getD_levelFrom_lt rB.1 (initLevel n) u (by simp [initLevel, hlt2n])]
        simp [initLevel, List.getD, List.getElem?_replicate, hlt2n]
      · intro idx hidx u hu
        dsimp only [mkBuckets] at hidx hu
        by_cases hlt : idx < pt.1.length
        · have heq : (pt.1 ++ List.replicate (h - L) [])[idx]'hidx = pt.1[idx]'hlt :=
            List.getElem_append_left hlt
          rw [heq] at hu
          exact hpt.2.2.1 idx hlt u hu
        · have heq : (pt.1 ++ List.replicate (h - L) [])[idx]'hidx = [] := by
            rw [List.getElem_append_right (by omega)]; simp
          rw [heq] at hu; simp at hu


end P1

namespace P2


open PEqualNP.CircuitLowerBounds

-- =====================================================================
-- Section 1: Pure Nat Arithmetic Bounds (Exponential & Elementary Sym)
-- =====================================================================

private lemma two_mul_pred_pow_lt (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) ^ r < r ^ r := by
  match r with
  | 0 => omega
  | 1 => decide
  | t + 2 =>
    have hsub : t + 2 - 1 = t + 1 := by omega
    rw [hsub]
    have hexp : (t + 2) ^ (t + 2) = (1 + (t + 1)) ^ (t + 2) := by ring
    conv_rhs => rw [hexp, add_pow]
    simp only [Nat.cast_id]
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (t + 3) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun j => 1 ^ j * (t + 1) ^ (t + 2 - j) * (t + 2).choose j) h01
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one,
      pow_one, Nat.choose_one_right] at hsum
    have hsub1 : t + 2 - 1 = t + 1 := by omega
    rw [hsub1] at hsum
    have hpow : (t + 1) ^ (t + 2) = (t + 1) * (t + 1) ^ (t + 1) := by rw [pow_succ]; ring
    have hpos : 0 < (t + 1) ^ (t + 1) := by positivity
    have hlt_left : 2 * (t + 1) ^ (t + 2) < (t + 1) ^ (t + 2) + (t + 1) ^ (t + 1) * (t + 2) := by
      nlinarith
    exact lt_of_lt_of_le hlt_left hsum

private lemma two_mul_pred_pow_lt_of_le (r q : ℕ) (hr : 1 ≤ r) (hrq : r ≤ q) :
    2 * (r - 1) ^ q < r ^ q := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.sub_self, one_pow]
    have hq : 0 < q := by omega
    rw [zero_pow (by omega : q ≠ 0)]
    omega
  · have hlt := two_mul_pred_pow_lt r hr
    have hsplit1 : (r - 1) ^ q = (r - 1) ^ r * (r - 1) ^ (q - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrq]
    have hsplit2 : r ^ q = r ^ r * r ^ (q - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrq]
    have hpos : 0 < (r - 1) ^ (q - r) := Nat.pow_pos (by omega)
    have hle : (r - 1) ^ (q - r) ≤ r ^ (q - r) := Nat.pow_le_pow_left (by omega) _
    calc 2 * (r - 1) ^ q
        = (2 * (r - 1) ^ r) * (r - 1) ^ (q - r) := by rw [hsplit1]; ring
      _ < r ^ r * (r - 1) ^ (q - r) := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ ≤ r ^ r * r ^ (q - r) := Nat.mul_le_mul_left _ hle
      _ = r ^ q := hsplit2.symm

private lemma pow2_mul_sub_pow_le (q : ℕ) (hq : 1 ≤ q) :
    ∀ d : ℕ, d ≤ q → 2 ^ d * (q - d) ^ q ≤ q ^ q
  | 0, _ => by simp
  | d + 1, hd => by
    have ih := pow2_mul_sub_pow_le q hq d (by omega)
    have hr := two_mul_pred_pow_lt_of_le (q - d) q (by omega) (by omega)
    have hsub : q - d - 1 = q - (d + 1) := by omega
    rw [hsub] at hr
    calc 2 ^ (d + 1) * (q - (d + 1)) ^ q
        = 2 ^ d * (2 * (q - (d + 1)) ^ q) := by rw [pow_succ]; ring
      _ ≤ 2 ^ d * (q - d) ^ q := Nat.mul_le_mul_left _ (le_of_lt hr)
      _ ≤ q ^ q := ih

private lemma pow2_mul_sub_pow_lt (q d : ℕ) (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q) :
    2 ^ d * (q - d) ^ q < q ^ q := by
  have ih := pow2_mul_sub_pow_le q hq (d - 1) (by omega)
  have hr := two_mul_pred_pow_lt_of_le (q - (d - 1)) q (by omega) (by omega)
  have hsub : q - (d - 1) - 1 = q - d := by omega
  rw [hsub] at hr
  have hp2 : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  calc 2 ^ d * (q - d) ^ q
      = 2 ^ (d - 1) * (2 * (q - d) ^ q) := by rw [hp2]; ring
    _ < 2 ^ (d - 1) * (q - (d - 1)) ^ q := Nat.mul_lt_mul_of_pos_left hr (by positivity)
    _ ≤ q ^ q := ih

private lemma pow2_mul_sub_pow_k_lt (q d k B : ℕ) (hq : 1 ≤ q) (hdq : d ≤ q)
    (hB : q * B < k * d) : 2 ^ B * (q - d) ^ k < q ^ k := by
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hB
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; simp at hB
  have h1 := pow2_mul_sub_pow_lt q d hq hd1 hdq
  have h2 : (2 ^ d * (q - d) ^ q) ^ k < (q ^ q) ^ k :=
    Nat.pow_lt_pow_left h1 (by omega)
  have h3 : (2 ^ B * (q - d) ^ k) ^ q < (q ^ k) ^ q := by
    calc (2 ^ B * (q - d) ^ k) ^ q
        = 2 ^ (B * q) * (q - d) ^ (k * q) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (d * k) * (q - d) ^ (q * k) := by
          rw [mul_comm q k]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by nlinarith))
      _ = (2 ^ d * (q - d) ^ q) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ < (q ^ q) ^ k := h2
      _ = (q ^ k) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ q (Nat.zero_le _) h3

private lemma descFact_mul_pow_le (a E : ℕ) (haE : a ≤ E) :
    ∀ t : ℕ, a.descFactorial t * E ^ t ≤ E.descFactorial t * a ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := descFact_mul_pow_le a E haE t
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (a - t) * E ≤ (E - t) * a := by
      by_cases hat : a ≤ t
      · have : a - t = 0 := Nat.sub_eq_zero_of_le hat
        rw [this, zero_mul]; exact Nat.zero_le _
      · have hta : t ≤ a := by omega
        have hte : t ≤ E := by omega
        have h1 : (a - t) * E + t * E = a * E := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hta]
        have h2 : (E - t) * a + t * a = E * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hte]
        have h3 : t * a ≤ t * E := Nat.mul_le_mul_left t haE
        nlinarith
    calc (a - t) * a.descFactorial t * (E ^ t * E)
        = (a.descFactorial t * E ^ t) * ((a - t) * E) := by ring
      _ ≤ (E.descFactorial t * a ^ t) * ((E - t) * a) := Nat.mul_le_mul ih hstep
      _ = (E - t) * E.descFactorial t * (a ^ t * a) := by ring

private lemma choose_mul_pow_le (a E k : ℕ) (haE : a ≤ E) :
    a.choose k * E ^ k ≤ E.choose k * a ^ k := by
  have h1 := descFact_mul_pow_le a E haE k
  have ha : a.descFactorial k = k.factorial * a.choose k := Nat.descFactorial_eq_factorial_mul_choose a k
  have hE : E.descFactorial k = k.factorial * E.choose k := Nat.descFactorial_eq_factorial_mul_choose E k
  rw [ha, hE] at h1
  have h2 : k.factorial * (a.choose k * E ^ k) ≤ k.factorial * (E.choose k * a ^ k) := by
    calc k.factorial * (a.choose k * E ^ k)
        = k.factorial * a.choose k * E ^ k := by ring
      _ ≤ k.factorial * E.choose k * a ^ k := h1
      _ = k.factorial * (E.choose k * a ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos k)

private lemma descFactorial_mul_sub (E a : ℕ) :
    ∀ b : ℕ, E.descFactorial a * (E - a).descFactorial b = E.descFactorial (a + b)
  | 0 => by simp
  | b + 1 => by
    have ih := descFactorial_mul_sub E a b
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub : E - a - b = E - (a + b) := by omega
    rw [hsub]
    calc E.descFactorial a * ((E - (a + b)) * (E - a).descFactorial b)
        = (E - (a + b)) * (E.descFactorial a * (E - a).descFactorial b) := by ring
      _ = (E - (a + b)) * E.descFactorial (a + b) := by rw [ih]

private lemma choose_sub_desc_id (a E k t : ℕ) (htk : t ≤ k) (hkE : k ≤ E) :
    a.choose t * (E - t).choose (k - t) * E.descFactorial t =
      E.choose k * k.choose t * a.descFactorial t := by
  have hstep1 : (E - t).choose (k - t) * E.descFactorial t = E.choose k * k.choose t * t.factorial := by
    have hmul : (k - t).factorial * ((E - t).choose (k - t) * E.descFactorial t) =
        (k - t).factorial * (E.choose k * k.choose t * t.factorial) := by
      have hd1 : (k - t).factorial * (E - t).choose (k - t) = (E - t).descFactorial (k - t) :=
        (Nat.descFactorial_eq_factorial_mul_choose (E - t) (k - t)).symm
      have hd2 : E.descFactorial t * (E - t).descFactorial (k - t) = E.descFactorial k := by
        have := descFactorial_mul_sub E t (k - t)
        rwa [Nat.add_sub_cancel' htk] at this
      have hd3 : E.descFactorial k = k.factorial * E.choose k :=
        Nat.descFactorial_eq_factorial_mul_choose E k
      have hd4 : k.choose t * t.factorial * (k - t).factorial = k.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial htk
        linarith
      calc (k - t).factorial * ((E - t).choose (k - t) * E.descFactorial t)
          = E.descFactorial t * ((k - t).factorial * (E - t).choose (k - t)) := by ring
        _ = E.descFactorial t * (E - t).descFactorial (k - t) := by rw [hd1]
        _ = E.descFactorial k := hd2
        _ = k.factorial * E.choose k := hd3
        _ = (k.choose t * t.factorial * (k - t).factorial) * E.choose k := by rw [hd4]
        _ = (k - t).factorial * (E.choose k * k.choose t * t.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - t)) hmul
  calc a.choose t * (E - t).choose (k - t) * E.descFactorial t
      = a.choose t * ((E - t).choose (k - t) * E.descFactorial t) := by ring
    _ = a.choose t * (E.choose k * k.choose t * t.factorial) := by rw [hstep1]
    _ = E.choose k * k.choose t * (t.factorial * a.choose t) := by ring
    _ = E.choose k * k.choose t * a.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]

private lemma hypergeom_term_le (a E k t : ℕ) (haE : a ≤ E) (htk : t ≤ k) (hkE : k ≤ E) :
    a.choose t * (E - t).choose (k - t) * E ^ k ≤
      E.choose k * k.choose t * a ^ t * E ^ (k - t) := by
  have hpos : 0 < E.descFactorial t := by
    rw [Nat.descFactorial_pos]; omega
  have hpow : E ^ k = E ^ t * E ^ (k - t) := by
    rw [← pow_add, Nat.add_sub_cancel' htk]
  have hid := choose_sub_desc_id a E k t htk hkE
  have hdesc := descFact_mul_pow_le a E haE t
  have hmul : (a.choose t * (E - t).choose (k - t) * E ^ k) * E.descFactorial t ≤
      (E.choose k * k.choose t * a ^ t * E ^ (k - t)) * E.descFactorial t := by
    calc (a.choose t * (E - t).choose (k - t) * E ^ k) * E.descFactorial t
        = (a.choose t * (E - t).choose (k - t) * E.descFactorial t) * E ^ t * E ^ (k - t) := by
            rw [hpow]; ring
      _ = (E.choose k * k.choose t * a.descFactorial t) * E ^ t * E ^ (k - t) := by rw [hid]
      _ = E.choose k * k.choose t * (a.descFactorial t * E ^ t) * E ^ (k - t) := by ring
      _ ≤ E.choose k * k.choose t * (E.descFactorial t * a ^ t) * E ^ (k - t) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdesc)
      _ = (E.choose k * k.choose t * a ^ t * E ^ (k - t)) * E.descFactorial t := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private def elemSym {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) (f : α → ℕ) : ℕ :=
  (s.powersetCard k).sum (fun H => H.prod f)

private lemma elemSym_swap_zero_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (f : α → ℕ) (x y : α) (hx : x ∈ s) (hy : y ∈ s) (hfx : f x = 0) (hfy : f y = 2) :
    elemSym s k f ≤ elemSym s k (Function.update (Function.update f x 1) y 1) := by
  have hxy : x ≠ y := by intro h; subst h; omega
  set g := Function.update (Function.update f x 1) y 1
  have hgx : g x = 1 := by simp [g, hxy]
  have hgy : g y = 1 := by simp [g]
  have hgo : ∀ z, z ≠ x → z ≠ y → g z = f z := by
    intro z hzx hzy; simp [g, hzx, hzy]
  let P := s.powersetCard k
  let P00 := P.filter (fun H => x ∉ H ∧ y ∉ H)
  let P11 := P.filter (fun H => x ∈ H ∧ y ∈ H)
  let P10 := P.filter (fun H => x ∈ H ∧ y ∉ H)
  let P01 := P.filter (fun H => x ∉ H ∧ y ∈ H)
  have hsplit : ∀ h : α → ℕ, elemSym s k h =
      P00.sum (fun H => H.prod h) + P11.sum (fun H => H.prod h) +
      P10.sum (fun H => H.prod h) + P01.sum (fun H => H.prod h) := by
    intro h
    dsimp only [elemSym]
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun H => x ∈ H) (fun H => H.prod h)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun H => x ∈ H)) (fun H => y ∈ H) (fun H => H.prod h)).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun H => x ∉ H)) (fun H => y ∈ H) (fun H => H.prod h)).symm
    simp only [Finset.filter_filter] at h2 h3
    rw [h1, h2, h3]
    have hP00 : P.filter (fun H => x ∉ H ∧ y ∉ H) = P00 := rfl
    have hP11 : P.filter (fun H => x ∈ H ∧ y ∈ H) = P11 := rfl
    have hP10 : P.filter (fun H => x ∈ H ∧ y ∉ H) = P10 := rfl
    have hP01 : P.filter (fun H => x ∉ H ∧ y ∈ H) = P01 := rfl
    rw [hP00, hP11, hP10, hP01]; ring
  rw [hsplit f, hsplit g]
  have h00 : P00.sum (fun H => H.prod f) = P00.sum (fun H => H.prod g) := by
    refine Finset.sum_congr rfl fun H hH => Finset.prod_congr rfl fun z hz => ?_
    have hm := (Finset.mem_filter.mp hH).2
    exact (hgo z (fun h => hm.1 (h ▸ hz)) (fun h => hm.2 (h ▸ hz))).symm
  have h11 : P11.sum (fun H => H.prod f) ≤ P11.sum (fun H => H.prod g) := by
    refine Finset.sum_le_sum fun H hH => ?_
    have hm := (Finset.mem_filter.mp hH).2
    have hzero : H.prod f = 0 := Finset.prod_eq_zero hm.1 hfx
    rw [hzero]; exact Nat.zero_le _
  have hpair : P10.sum (fun H => H.prod f) + P01.sum (fun H => H.prod f) =
      P10.sum (fun H => H.prod g) + P01.sum (fun H => H.prod g) := by
    have hbij : ∀ h : α → ℕ, P01.sum (fun H => H.prod h) =
        P10.sum (fun H => (insert y (H.erase x)).prod h) := by
      intro h
      refine Finset.sum_nbij (fun H => insert x (H.erase y)) ?_ ?_ ?_ ?_
      · intro H hH
        rw [Finset.mem_filter] at hH ⊢
        obtain ⟨hP, hnx, hyH⟩ := hH
        rw [Finset.mem_powersetCard] at hP ⊢
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x _, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · exact hP.1 (Finset.mem_of_mem_erase hz')
        · rw [Finset.card_insert_of_notMem (fun hm => hnx (Finset.mem_of_mem_erase hm)),
            Finset.card_erase_of_mem hyH]
          have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨y, hyH⟩
          omega
        · intro hm
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hxy h1.symm
          · exact (Finset.mem_erase.mp h2).1 rfl
      · intro H1 h1 H2 h2 heq
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        ext z
        by_cases hzx : z = x
        · subst hzx; simp [hm1.1, hm2.1]
        · by_cases hzy : z = y
          · subst hzy; simp [hm1.2, hm2.2]
          · have hiff := congrArg (fun S => z ∈ S) heq
            simp only [Finset.mem_insert, Finset.mem_erase, hzx, hzy, false_or, ne_eq,
              not_false_eq_true, true_and] at hiff
            exact Iff.of_eq hiff
      · intro H hH
        change H ∈ P10 at hH
        dsimp only [P10] at hH
        rw [Finset.mem_filter] at hH
        obtain ⟨hP, hxH, hny⟩ := hH
        refine ⟨insert y (H.erase x), ?_, ?_⟩
        · change insert y (H.erase x) ∈ P01
          dsimp only [P01]
          rw [Finset.mem_filter]
          rw [Finset.mem_powersetCard] at hP ⊢
          refine ⟨⟨?_, ?_⟩, ?_, Finset.mem_insert_self y _⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hy
            · exact hP.1 (Finset.mem_of_mem_erase hz')
          · rw [Finset.card_insert_of_notMem (fun hm => hny (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem hxH]
            have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨x, hxH⟩
            omega
          · intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hxy h1
            · exact (Finset.mem_erase.mp h2).1 rfl
        · ext z
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hxH]
          · by_cases hzy : z = y
            · subst hzy; simp [hny, hxy.symm]
            · simp [hzx, hzy]
      · intro H hH
        have hm := (Finset.mem_filter.mp hH).2
        have hback : insert y ((insert x (H.erase y)).erase x) = H := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hzy : z = y
          · subst hzy; simp [hm.2]
          · by_cases hzx : z = x
            · subst hzx; simp [hm.1, hxy]
            · simp [hzx, hzy]
        rw [hback]
    rw [hbij f, hbij g, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hm := (Finset.mem_filter.mp hH).2
    have hnx : x ∉ H.erase x := Finset.notMem_erase x H
    have hny : y ∉ H.erase x := fun h => hm.2 (Finset.mem_of_mem_erase h)
    have hrest : (H.erase x).prod g = (H.erase x).prod f := by
      refine Finset.prod_congr rfl fun z hz => ?_
      exact hgo z (Finset.mem_erase.mp hz).1 (fun h => hny (h ▸ hz))
    have hf1 : H.prod f = 0 := Finset.prod_eq_zero hm.1 hfx
    have hf2 : (insert y (H.erase x)).prod f = 2 * (H.erase x).prod f := by
      rw [Finset.prod_insert hny, hfy]
    have hg1 : H.prod g = (H.erase x).prod f := by
      have h1 : H.prod g = g x * (H.erase x).prod g := by
        conv_lhs => rw [← Finset.insert_erase hm.1]
        exact Finset.prod_insert hnx
      rw [h1, hgx, one_mul, hrest]
    have hg2 : (insert y (H.erase x)).prod g = (H.erase x).prod f := by
      have h2 : (insert y (H.erase x)).prod g = g y * (H.erase x).prod g := Finset.prod_insert hny
      rw [h2, hgy, one_mul, hrest]
    rw [hf1, hf2, hg1, hg2]; ring
  omega

private lemma elemSym_bound_le_one {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (f : α → ℕ) (hf : ∀ x ∈ s, f x ≤ 1) :
    elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  let A := s.filter (fun x => f x = 1)
  have hsum : s.sum f = A.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := hf x hx
    by_cases h1 : f x = 1 <;> simp [h1] <;> omega
  have helem : elemSym s k f = A.card.choose k := by
    dsimp only [elemSym]
    have hcard : (A.powersetCard k).card = A.card.choose k := Finset.card_powersetCard k A
    rw [← hcard, Finset.card_eq_sum_ones]
    have hsub : A.powersetCard k ⊆ s.powersetCard k :=
      Finset.powersetCard_mono (Finset.filter_subset _ s)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun H hH => ?_
      have hHA : H ⊆ A := (Finset.mem_powersetCard.mp hH).1
      exact Finset.prod_eq_one fun x hx => (Finset.mem_filter.mp (hHA hx)).2
    · intro H hHs hHnA
      have hHs' := (Finset.mem_powersetCard.mp hHs).1
      have hcardH := (Finset.mem_powersetCard.mp hHs).2
      have hnot : ¬H ⊆ A := fun h => hHnA (Finset.mem_powersetCard.mpr ⟨h, hcardH⟩)
      rw [Finset.not_subset] at hnot
      obtain ⟨x, hxH, hxA⟩ := hnot
      have hx0 : f x = 0 := by
        have hxs := hHs' hxH
        have := hf x hxs
        have hne : f x ≠ 1 := fun h1 => hxA (Finset.mem_filter.mpr ⟨hxs, h1⟩)
        omega
      exact Finset.prod_eq_zero hxH hx0
  rw [hsum, helem]
  exact choose_mul_pow_le A.card s.card k (Finset.card_le_card (Finset.filter_subset _ s))

private lemma elemSym_bound_one_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x ∧ f x ≤ 2) :
    elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  let T := s.filter (fun x => f x = 2)
  have hTs : T ⊆ s := Finset.filter_subset _ s
  have hTa : T.card ≤ s.card := Finset.card_le_card hTs
  have hsum : s.sum f = T.card + s.card := by
    have hfx : ∀ x ∈ s, f x = (if f x = 2 then 1 else 0) + 1 := by
      intro x hx
      have := hf x hx
      by_cases h2 : f x = 2 <;> simp [h2] <;> omega
    calc s.sum f = s.sum (fun x => (if f x = 2 then 1 else 0) + 1) := Finset.sum_congr rfl hfx
      _ = s.sum (fun x => if f x = 2 then 1 else 0) + s.sum (fun _ => 1) := Finset.sum_add_distrib
      _ = T.card + s.card := by simp [T, Finset.sum_filter]
  have helem : elemSym s k f =
      ∑ t ∈ Finset.range (k + 1), T.card.choose t * (s.card - t).choose (k - t) := by
    dsimp only [elemSym]
    have hprod : ∀ H ∈ s.powersetCard k, H.prod f = ((H ∩ T).powerset).card := by
      intro H hH
      have hHs := (Finset.mem_powersetCard.mp hH).1
      rw [Finset.card_powerset]
      have hfx : ∀ x ∈ H, f x = if x ∈ H ∩ T then 2 else 1 := by
        intro x hx
        have hxs := hHs hx
        have := hf x hxs
        by_cases h2 : f x = 2
        · have hxT : x ∈ H ∩ T := Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨hxs, h2⟩⟩
          simp [hxT, h2]
        · have hxT : x ∉ H ∩ T := fun hm => h2 (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          simp [hxT]; omega
      calc H.prod f = H.prod (fun x => if x ∈ H ∩ T then 2 else 1) := Finset.prod_congr rfl hfx
        _ = (H.filter (fun x => x ∈ H ∩ T)).prod (fun _ => 2) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ = (H ∩ T).prod (fun _ => 2) := by
              congr 1; ext x; simp
        _ = 2 ^ (H ∩ T).card := by simp
    rw [Finset.sum_congr rfl hprod]
    have hswap : (s.powersetCard k).sum (fun H => ((H ∩ T).powerset).card) =
        T.powerset.sum (fun R => ((s.powersetCard k).filter (fun H => R ⊆ H)).card) := by
      have h1 : ∀ H ∈ s.powersetCard k, ((H ∩ T).powerset).card =
          T.powerset.sum (fun R => if R ⊆ H then 1 else 0) := by
        intro H _
        rw [Finset.card_eq_sum_ones]
        have hsub : (H ∩ T).powerset ⊆ T.powerset := Finset.powerset_mono.mpr Finset.inter_subset_right
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun R hR => ?_
          have hRH : R ⊆ H := Finset.Subset.trans (Finset.mem_powerset.mp hR) Finset.inter_subset_left
          simp [hRH]
        · intro R hRT hRnot
          have hnot : ¬R ⊆ H := fun hRH =>
            hRnot (Finset.mem_powerset.mpr (Finset.subset_inter hRH (Finset.mem_powerset.mp hRT)))
          simp [hnot]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp [Finset.sum_filter]
    rw [hswap]
    have hRcard : ∀ R ∈ T.powerset, ((s.powersetCard k).filter (fun H => R ⊆ H)).card =
        if R.card ≤ k then (s.card - R.card).choose (k - R.card) else 0 := by
      intro R hR
      have hRs : R ⊆ s := Finset.Subset.trans (Finset.mem_powerset.mp hR) hTs
      by_cases hRk : R.card ≤ k
      · rw [if_pos hRk]
        have hbij : ((s.powersetCard k).filter (fun H => R ⊆ H)).card =
            ((s \ R).powersetCard (k - R.card)).card := by
          refine Finset.card_bij (fun H _ => H \ R) ?_ ?_ ?_
          · intro H hH
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hH
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.sdiff_subset_sdiff hH.1.1 (Finset.Subset.refl R),
              by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH.2, hH.1.2]⟩
          · intro H1 h1 H2 h2 heq
            have hR1 := (Finset.mem_filter.mp h1).2
            have hR2 := (Finset.mem_filter.mp h2).2
            rw [← Finset.sdiff_union_of_subset hR1, ← Finset.sdiff_union_of_subset hR2, heq]
          · intro U hU
            rw [Finset.mem_powersetCard] at hU
            have hdisj : Disjoint U R := Finset.disjoint_of_subset_left hU.1 Finset.sdiff_disjoint
            refine ⟨U ∪ R, ?_, Finset.union_sdiff_cancel_right hdisj⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.union_subset (Finset.Subset.trans hU.1 Finset.sdiff_subset) hRs, ?_⟩,
              Finset.subset_union_right⟩
            rw [Finset.card_union_of_disjoint hdisj, hU.2, Nat.sub_add_cancel hRk]
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hRs]
      · rw [if_neg hRk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro H hH hRH
        have := Finset.card_le_card hRH
        rw [(Finset.mem_powersetCard.mp hH).2] at this
        omega
    rw [Finset.sum_congr rfl hRcard]
    have hgroup : T.powerset.sum (fun R => if R.card ≤ k then (s.card - R.card).choose (k - R.card) else 0) =
        ∑ t ∈ Finset.range (k + 1),
          (T.powerset.filter (fun R => R.card = t)).sum (fun _ => (s.card - t).choose (k - t)) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := T.powerset.filter (fun R => R.card ≤ k))
        (t := Finset.range (k + 1)) (g := Finset.card)
        (f := fun R => (s.card - R.card).choose (k - R.card))
        (fun R hR => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hR).2))
      rw [← Finset.sum_filter, ← h1]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hfeq : (T.powerset.filter (fun R => R.card ≤ k)).filter (fun R => R.card = t) =
          T.powerset.filter (fun R => R.card = t) := by
        ext R; simp only [Finset.mem_filter]; constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h; exact ⟨⟨h.1, h.2 ▸ htk⟩, h.2⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [(Finset.mem_filter.mp hR).2]
    rw [hgroup]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hpc : T.powerset.filter (fun R => R.card = t) = T.powersetCard t := by
      ext R; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hpc, Finset.card_powersetCard]
  rw [helem, hsum, Finset.sum_mul]
  calc ∑ t ∈ Finset.range (k + 1), T.card.choose t * (s.card - t).choose (k - t) * s.card ^ k
      ≤ ∑ t ∈ Finset.range (k + 1), s.card.choose k * k.choose t * T.card ^ t * s.card ^ (k - t) := by
        refine Finset.sum_le_sum fun t ht =>
          hypergeom_term_le T.card s.card k t hTa (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hk
    _ = s.card.choose k * ∑ t ∈ Finset.range (k + 1), T.card ^ t * s.card ^ (k - t) * k.choose t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
    _ = s.card.choose k * (T.card + s.card) ^ k := by rw [add_pow]; simp only [Nat.cast_id]

private lemma elemSym_bound_two {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) :
    ∀ (m : ℕ) (f : α → ℕ), (∀ x ∈ s, f x ≤ 2) → (s.filter (fun x => f x = 2)).card = m →
      elemSym s k f * s.card ^ k ≤ s.card.choose k * (s.sum f) ^ k := by
  intro m
  induction m with
  | zero =>
    intro f hf h0
    have hle1 : ∀ x ∈ s, f x ≤ 1 := by
      intro x hx
      have hne2 : f x ≠ 2 := by
        intro h2
        have hmem : x ∈ s.filter (fun z => f z = 2) := Finset.mem_filter.mpr ⟨hx, h2⟩
        have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      have := hf x hx; omega
    exact elemSym_bound_le_one s k f hle1
  | succ m ih =>
    intro f hf hm
    by_cases h0 : ∃ x ∈ s, f x = 0
    · obtain ⟨x, hx, hfx⟩ := h0
      have h2pos : (s.filter (fun z => f z = 2)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨y, hyF⟩ := h2pos
      obtain ⟨hy, hfy⟩ := Finset.mem_filter.mp hyF
      have hxy : x ≠ y := by intro h; subst h; omega
      set g := Function.update (Function.update f x 1) y 1
      have hg_le : ∀ z ∈ s, g z ≤ 2 := by
        intro z hz
        by_cases hzy : z = y
        · subst hzy; simp [g]
        · by_cases hzx : z = x
          · subst hzx; simp [g, hxy]
          · simp [g, hzy, hzx]; exact hf z hz
      have hg_sum : s.sum g = s.sum f := by
        have h1 : ∀ z ∈ s, g z = (if z = y then 1 else if z = x then 1 else f z) := by
          intro z _
          by_cases hzy : z = y
          · subst hzy; simp [g]
          · by_cases hzx : z = x
            · subst hzx; simp [g, hxy]
            · simp [g, hzy, hzx]
        rw [Finset.sum_congr rfl h1]
        have hxne : x ∈ s.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
        rw [← Finset.add_sum_erase s _ hy, ← Finset.add_sum_erase s f hy]
        rw [← Finset.add_sum_erase (s.erase y) _ hxne, ← Finset.add_sum_erase (s.erase y) f hxne]
        rw [if_pos rfl, if_neg hxy, if_pos rfl, hfx, hfy]
        have hrest : ((s.erase y).erase x).sum (fun z => if z = y then 1 else if z = x then 1 else f z) =
            ((s.erase y).erase x).sum f := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          simp [hzy, hzx]
        rw [hrest]
        ring
      have hg_card : (s.filter (fun z => g z = 2)).card = m := by
        have hfeq : s.filter (fun z => g z = 2) = (s.filter (fun z => f z = 2)).erase y := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hzy : z = y
          · subst hzy; simp [g]
          · by_cases hzx : z = x
            · subst hzx; simp [g, hxy, hfx]
            · simp [g, hzy, hzx]
        rw [hfeq, Finset.card_erase_of_mem hyF, hm]; omega
      have hstep := elemSym_swap_zero_two s k f x y hx hy hfx hfy
      calc elemSym s k f * s.card ^ k
          ≤ elemSym s k g * s.card ^ k := Nat.mul_le_mul_right _ hstep
        _ ≤ s.card.choose k * (s.sum g) ^ k := ih g hg_le hg_card
        _ = s.card.choose k * (s.sum f) ^ k := by rw [hg_sum]
    · push_neg at h0
      have h12 : ∀ x ∈ s, 1 ≤ f x ∧ f x ≤ 2 := fun x hx =>
        ⟨Nat.pos_of_ne_zero (h0 x hx), hf x hx⟩
      exact elemSym_bound_one_two s k hk f h12

private lemma sum_pow2_shift (E : ℕ) :
    (∑ s ∈ Finset.range E, 2 ^ (E - s)) < 2 ^ (E + 2) := by
  have haux : ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 ^ (j + 1)) + 2 = 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hp : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
  have hrev : (∑ s ∈ Finset.range E, 2 ^ (E - s)) = ∑ j ∈ Finset.range E, 2 ^ (j + 1) := by
    have := Finset.sum_range_reflect (fun j => 2 ^ (j + 1)) E
    rw [← this]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt := Finset.mem_range.mp hs
    congr 1; omega
  rw [hrev]
  have h1 := haux E
  have h2 : 2 ^ (E + 1) ≤ 2 ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

-- =====================================================================
-- Section 2: OR2 Circuit Semantics (Support & Level Tracking)
-- =====================================================================

private def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

private lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have hstep : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [hstep, ht]; simp

private lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma getD_wiresFrom_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, getD_append_left _ _ _ _ h]

private def OR2Gate (bound : ℕ) (g : Gate) : Prop :=
  g.op = GateOp.or ∧ g.inputs.length = 2 ∧ ∀ u ∈ g.inputs, u < bound

private def OR2Good (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, OR2Gate (m + j) (gs.getD j ⟨GateOp.or, []⟩)

private lemma or2Good_nil (m : ℕ) : OR2Good m [] := by
  intro j hj; simp at hj

private lemma or2Good_single {m u v : ℕ} (hu : u < m) (hv : v < m) :
    OR2Good m [⟨GateOp.or, [u, v]⟩] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  refine ⟨rfl, rfl, fun w hw => ?_⟩
  simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

private lemma or2Good_append {m : ℕ} {gs1 gs2 : List Gate}
    (h1 : OR2Good m gs1) (h2 : OR2Good (m + gs1.length) gs2) :
    OR2Good m (gs1 ++ gs2) := by
  intro j hj
  by_cases hj1 : j < gs1.length
  · rw [getD_append_left gs1 gs2 j _ hj1]; exact h1 j hj1
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hj1
    have hj2 : j - gs1.length < gs2.length := by simp at hj; omega
    rw [getD_append_right gs1 gs2 j _ hge]
    have hadd : m + gs1.length + (j - gs1.length) = m + j := by omega
    rw [← hadd]
    exact h2 (j - gs1.length) hj2

private def suppStep {n : ℕ} (s : List (Finset (Fin (2 * n)))) (g : Gate) :
    List (Finset (Fin (2 * n))) :=
  s ++ [g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅]

private def suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    List (Finset (Fin (2 * n))) :=
  gs.foldl suppStep s

private def initSupp (n : ℕ) : List (Finset (Fin (2 * n))) :=
  List.ofFn (fun l : Fin (2 * n) => ({l} : Finset (Fin (2 * n))))

private lemma suppFrom_append {n : ℕ} (gs1 gs2 : List Gate) (s : List (Finset (Fin (2 * n)))) :
    suppFrom (gs1 ++ gs2) s = suppFrom gs2 (suppFrom gs1 s) := by
  simp [suppFrom, List.foldl_append]

private lemma suppFrom_prefix {n : ℕ} (gs : List Gate) : ∀ s : List (Finset (Fin (2 * n))),
    ∃ t : List (Finset (Fin (2 * n))), suppFrom gs s = s ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro s; exact ⟨[], by simp [suppFrom], rfl⟩
  | cons g gs ih =>
    intro s
    obtain ⟨t, ht, hl⟩ := ih (suppStep s g)
    refine ⟨g.inputs.foldl (fun acc u => acc ∪ s.getD u ∅) ∅ :: t, ?_, by simp [hl]⟩
    have hstep : suppFrom (g :: gs) s = suppFrom gs (suppStep s g) := rfl
    rw [hstep, ht]; simp [suppStep]

private lemma length_suppFrom {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom gs s).length = s.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := suppFrom_prefix gs s
  rw [ht]; simp [hl]

private lemma getD_suppFrom_lt {n : ℕ} (gs : List Gate) (s : List (Finset (Fin (2 * n)))) (i : ℕ)
    (h : i < s.length) : (suppFrom gs s).getD i ∅ = s.getD i ∅ := by
  obtain ⟨t, ht, _⟩ := suppFrom_prefix gs s
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_suppFrom_or2 {n : ℕ} (u v : ℕ) (s : List (Finset (Fin (2 * n)))) :
    (suppFrom [⟨GateOp.or, [u, v]⟩] s).getD s.length ∅ = s.getD u ∅ ∪ s.getD v ∅ := by
  have h : suppFrom [⟨GateOp.or, [u, v]⟩] s = s ++ [∅ ∪ s.getD u ∅ ∪ s.getD v ∅] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma getD_suppFrom_gate {n : ℕ} : ∀ (gs : List Gate) (s : List (Finset (Fin (2 * n)))),
    OR2Good s.length gs →
    ∀ j < gs.length, ∃ u v, (gs.getD j ⟨GateOp.or, []⟩).inputs = [u, v] ∧
      u < s.length + j ∧ v < s.length + j ∧
      (suppFrom gs s).getD (s.length + j) ∅ =
        (suppFrom gs s).getD u ∅ ∪ (suppFrom gs s).getD v ∅
  | [], _, _, j, hj => by simp at hj
  | g :: gs, s, hgood, j, hj => by
    have hg0 : OR2Gate s.length g := by have := hgood 0 (by simp); simpa using this
    obtain ⟨hop, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hu : u < s.length := hin u (by simp [huv])
    have hv : v < s.length := hin v (by simp [huv])
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, suppFrom_append]
    set s1 := suppFrom [g] s
    have hs1_len : s1.length = s.length + 1 := by rw [length_suppFrom]; simp
    cases j with
    | zero =>
      refine ⟨u, v, by simpa using huv, by omega, by omega, ?_⟩
      rw [add_zero, getD_suppFrom_lt gs s1 s.length (by omega),
        getD_suppFrom_lt gs s1 u (by omega), getD_suppFrom_lt gs s1 v (by omega),
        getD_suppFrom_lt [g] s u hu, getD_suppFrom_lt [g] s v hv]
      have hge : g = ⟨GateOp.or, [u, v]⟩ := by cases g; simp at hop huv; simp [hop, huv]
      dsimp only [s1]; rw [hge, getD_suppFrom_or2]
    | succ k =>
      have hk : k < gs.length := by simp at hj; omega
      have hgood2 : OR2Good s1.length gs := by
        intro j' hj'
        have := hgood (j' + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        have hadd : s.length + (j' + 1) = s1.length + j' := by omega
        rw [← hadd]; exact this
      obtain ⟨u', v', huv', hu', hv', hsup⟩ := getD_suppFrom_gate gs s1 hgood2 k hk
      refine ⟨u', v', ?_, by omega, by omega, ?_⟩
      · simpa using huv'
      · have hadd : s.length + (k + 1) = s1.length + k := by omega
        rw [hadd]; exact hsup

private def levelStep (lv : List ℕ) (g : Gate) : List ℕ :=
  lv ++ [(g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1]

private def levelFrom (gs : List Gate) (lv : List ℕ) : List ℕ :=
  gs.foldl levelStep lv

private def initLevel (n : ℕ) : List ℕ := List.replicate (2 * n) 0

private lemma levelFrom_append (gs1 gs2 : List Gate) (lv : List ℕ) :
    levelFrom (gs1 ++ gs2) lv = levelFrom gs2 (levelFrom gs1 lv) := by
  simp [levelFrom, List.foldl_append]

private lemma levelFrom_prefix (gs : List Gate) : ∀ lv : List ℕ,
    ∃ t : List ℕ, levelFrom gs lv = lv ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro lv; exact ⟨[], by simp [levelFrom], rfl⟩
  | cons g gs ih =>
    intro lv
    obtain ⟨t, ht, hl⟩ := ih (levelStep lv g)
    refine ⟨((g.inputs.foldl (fun acc u => max acc (lv.getD u 0)) 0) + 1) :: t, ?_, by simp [hl]⟩
    have hstep : levelFrom (g :: gs) lv = levelFrom gs (levelStep lv g) := rfl
    rw [hstep, ht]; simp [levelStep]

private lemma length_levelFrom (gs : List Gate) (lv : List ℕ) :
    (levelFrom gs lv).length = lv.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := levelFrom_prefix gs lv
  rw [ht]; simp [hl]

private lemma getD_levelFrom_lt (gs : List Gate) (lv : List ℕ) (i : ℕ) (h : i < lv.length) :
    (levelFrom gs lv).getD i 0 = lv.getD i 0 := by
  obtain ⟨t, ht, _⟩ := levelFrom_prefix gs lv
  rw [ht, getD_append_left _ _ _ _ h]

private lemma getD_levelFrom_or2 (u v : ℕ) (lv : List ℕ) :
    (levelFrom [⟨GateOp.or, [u, v]⟩] lv).getD lv.length 0 = max (lv.getD u 0) (lv.getD v 0) + 1 := by
  have h : levelFrom [⟨GateOp.or, [u, v]⟩] lv = lv ++ [max (max 0 (lv.getD u 0)) (lv.getD v 0) + 1] := rfl
  rw [h, getD_append_right _ _ _ _ (le_refl _)]
  simp

private lemma wiresFrom_unit_eq_supp_aux {n : ℕ} (l : Fin (2 * n)) :
    ∀ (gs : List Gate) (w : List Bool) (s : List (Finset (Fin (2 * n)))),
      w.length = s.length → OR2Good w.length gs →
      (∀ i < w.length, w.getD i false = decide (l ∈ s.getD i ∅)) →
      ∀ i < w.length + gs.length,
        (wiresFrom gs w).getD i false = decide (l ∈ (suppFrom gs s).getD i ∅)
  | [], w, s, _, _, hw, i, hi => by simp only [List.length_nil, add_zero] at hi; exact hw i hi
  | g :: gs, w, s, hlen, hgood, hw, i, hi => by
    have hg0 : OR2Gate w.length g := by
      have := hgood 0 (by simp); simpa using this
    obtain ⟨hop, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hu : u < w.length := hin u (by simp [huv])
    have hv : v < w.length := hin v (by simp [huv])
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, wiresFrom_append, suppFrom_append]
    set w1 := wiresFrom [g] w
    set s1 := suppFrom [g] s
    have hw1_len : w1.length = w.length + 1 := by rw [length_wiresFrom]; simp
    have hs1_len : s1.length = s.length + 1 := by rw [length_suppFrom]; simp
    have hgood2 : OR2Good w1.length gs := by
      intro j hj
      have := hgood (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      have hadd : w.length + (j + 1) = w1.length + j := by omega
      rw [← hadd]; exact this
    have hw1 : ∀ k < w1.length, w1.getD k false = decide (l ∈ s1.getD k ∅) := by
      intro k hk
      by_cases hlt : k < w.length
      · rw [getD_wiresFrom_lt [g] w k hlt, getD_suppFrom_lt [g] s k (by omega), hw k hlt]
      · have hkeq : k = w.length := by omega
        subst hkeq
        have hstepw : w1 = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
        have hsteps : s1 = s ++ [g.inputs.foldl (fun acc x => acc ∪ s.getD x ∅) ∅] := rfl
        rw [hstepw, getD_append_right _ _ _ _ (le_refl _)]
        rw [hsteps, getD_append_right _ _ _ _ (by omega)]
        have hsub : w.length - s.length = 0 := by omega
        rw [Nat.sub_self, hsub]
        simp only [List.getD_cons_zero, hop, huv, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, Bool.or_false, id_eq, List.foldl_cons, List.foldl_nil,
          Finset.empty_union, Finset.mem_union]
        rw [hw u hu, hw v hv]
        by_cases hdu : l ∈ s.getD u ∅ <;> by_cases hdv : l ∈ s.getD v ∅ <;> simp [hdu, hdv]
    exact wiresFrom_unit_eq_supp_aux l gs w1 s1 (by omega) hgood2 hw1 i (by simp at hi; omega)

private lemma wiresFrom_unit_eq_supp {n : ℕ} (gs : List Gate) (hgood : OR2Good (2 * n) gs)
    (l : Fin (2 * n)) (w : ℕ) (hw : w < 2 * n + gs.length) :
    (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
      decide (l ∈ (suppFrom gs (initSupp n)).getD w ∅) := by
  apply wiresFrom_unit_eq_supp_aux l gs _ (initSupp n) (by simp [initSupp]) (by simpa using hgood)
  · intro i hi
    simp only [List.length_ofFn] at hi
    rw [getD_ofFn _ i false hi]
    have hget : (initSupp n).getD i ∅ = {⟨i, hi⟩} := by
      dsimp only [initSupp]; exact getD_ofFn _ i ∅ hi
    rw [hget]
    simp only [Finset.mem_singleton]
    by_cases h : (⟨i, hi⟩ : Fin (2 * n)) = l
    · rw [h]
    · have h' : l ≠ ⟨i, hi⟩ := Ne.symm h
      simp [h, h']
  · simpa using hw

private lemma levelFrom_strict_aux : ∀ (gs : List Gate) (lv : List ℕ),
    OR2Good lv.length gs →
    ∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs,
      (levelFrom gs lv).getD w 0 < (levelFrom gs lv).getD (lv.length + j) 0
  | [], _, _, j, hj, _, _ => by simp at hj
  | g :: gs, lv, hgood, j, hj, w, hw => by
    have hg0 : OR2Gate lv.length g := by have := hgood 0 (by simp); simpa using this
    obtain ⟨_, hilen, hin⟩ := hg0
    obtain ⟨u, v, huv⟩ : ∃ u v, g.inputs = [u, v] := by
      cases h1 : g.inputs with
      | nil => simp [h1] at hilen
      | cons a tl =>
        cases tl with
        | nil => simp [h1] at hilen
        | cons b tl2 =>
          cases tl2 with
          | nil => exact ⟨a, b, rfl⟩
          | cons _ _ => simp [h1] at hilen
    have hsp : g :: gs = [g] ++ gs := rfl
    rw [hsp, levelFrom_append]
    set lv1 := levelFrom [g] lv
    have hlv1_len : lv1.length = lv.length + 1 := by rw [length_levelFrom]; simp
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, add_zero] at hw ⊢
      have hwlt : w < lv.length := hin w hw
      rw [getD_levelFrom_lt gs lv1 w (by omega), getD_levelFrom_lt [g] lv w hwlt,
        getD_levelFrom_lt gs lv1 lv.length (by omega)]
      have hstepl : lv1 = lv ++ [(g.inputs.foldl (fun acc x => max acc (lv.getD x 0)) 0) + 1] := rfl
      rw [hstepl, getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero, huv]
      simp only [huv, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.foldl_cons, List.foldl_nil]
      rcases hw with rfl | rfl <;> omega
    | succ k =>
      simp only [List.getD_cons_succ] at hw
      have hk : k < gs.length := by simp at hj; omega
      have hgood2 : OR2Good lv1.length gs := by
        intro j' hj'
        have := hgood (j' + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        have hadd : lv.length + (j' + 1) = lv1.length + j' := by omega
        rw [← hadd]; exact this
      have hadd : lv.length + (k + 1) = lv1.length + k := by omega
      rw [hadd]
      exact levelFrom_strict_aux gs lv1 hgood2 k hk w hw

private def AllLvLe (h : ℕ) (lv : List ℕ) : Prop :=
  ∀ w < lv.length, lv.getD w 0 ≤ h

private lemma allLvLe_init (n h : ℕ) : AllLvLe h (initLevel n) := by
  intro w hw
  simp only [initLevel, List.length_replicate] at hw
  simp [initLevel, List.getD, hw]

private lemma allLvLe_or2 {h u v : ℕ} {lv : List ℕ}
    (hlv : AllLvLe h lv) (hu : lv.getD u 0 < h) (hv : lv.getD v 0 < h) :
    AllLvLe h (levelFrom [⟨GateOp.or, [u, v]⟩] lv) := by
  intro w hw
  rw [length_levelFrom] at hw; simp only [List.length_cons, List.length_nil] at hw
  by_cases hlt : w < lv.length
  · rw [getD_levelFrom_lt _ _ _ hlt]; exact hlv w hlt
  · have hweq : w = lv.length := by omega
    subst hweq; rw [getD_levelFrom_or2]; omega

private def targetWire {n : ℕ} (i j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + (if j = i then 1 else 0), by have := j.isLt; split_ifs <;> omega⟩

private lemma targetWire_injective {n : ℕ} (i : Fin n) : Function.Injective (targetWire i) := by
  intro j1 j2 heq
  have hv := congrArg Fin.val heq
  dsimp only [targetWire] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private def targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (targetWire i)

private lemma mem_targetSet_iff {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (l : Fin (2 * n)) :
    l ∈ targetSet i S ↔ ∃ j ∈ S, l.val = 2 * j.val + (if j = i then 1 else 0) := by
  simp only [targetSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, Fin.ext hv.symm⟩

private lemma card_targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    (targetSet i S).card = S.card :=
  Finset.card_image_of_injective S (targetWire_injective i)

private def oddWire {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private lemma oddWire_mem_targetSet {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∈ S) :
    oddWire i ∈ targetSet i S := by
  rw [mem_targetSet_iff]
  exact ⟨i, hi, by simp [oddWire]⟩

private lemma oddWire_mem_targetSet_eq {n : ℕ} (i i' : Fin n) (S : Finset (Fin n))
    (h : oddWire i ∈ targetSet i' S) : i = i' := by
  rw [mem_targetSet_iff] at h
  obtain ⟨j, _, hv⟩ := h
  dsimp only [oddWire] at hv
  by_cases hji : j = i'
  · subst hji; apply Fin.ext; simp at hv; omega
  · simp [hji] at hv; omega

private lemma or2Good_of_makes {n : ℕ} (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) :
    OR2Good (2 * n) C.gates := by
  intro j hj
  have hmem : C.gates[j] ∈ C.gates := List.getElem_mem hj
  have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [hget]
  have h1 := hOR2 C.gates[j] hmem
  refine ⟨h1.1, h1.2, fun u hu => ?_⟩
  have hrb := hRB j hj u
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
    change C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j]
    exact hget
  rw [hga] at hrb
  exact hrb hu

-- =====================================================================
-- Section 3: Balanced Binary OR-Tree Builder (Depth <= d for |ws| <= 2^d)
-- =====================================================================

private def unionSupp {n : ℕ} (s : List (Finset (Fin (2 * n)))) (ws : List ℕ) : Finset (Fin (2 * n)) :=
  ws.foldl (fun acc w => acc ∪ s.getD w ∅) ∅

private lemma unionSupp_nil {n : ℕ} (s : List (Finset (Fin (2 * n)))) :
    unionSupp s [] = ∅ := rfl

private lemma unionSupp_cons {n : ℕ} (s : List (Finset (Fin (2 * n)))) (w : ℕ) (ws : List ℕ) :
    unionSupp s (w :: ws) = s.getD w ∅ ∪ unionSupp s ws := by
  have haux : ∀ (acc : Finset (Fin (2 * n))) (l : List ℕ),
      l.foldl (fun a x => a ∪ s.getD x ∅) acc = acc ∪ l.foldl (fun a x => a ∪ s.getD x ∅) ∅ := by
    intro acc l; induction l generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Finset.empty_union]
      rw [ih (acc ∪ s.getD x ∅), ih (s.getD x ∅), Finset.union_assoc]
  dsimp only [unionSupp]
  simp only [List.foldl_cons, Finset.empty_union]
  exact haux (s.getD w ∅) ws

private lemma unionSupp_append {n : ℕ} (s : List (Finset (Fin (2 * n)))) (l1 l2 : List ℕ) :
    unionSupp s (l1 ++ l2) = unionSupp s l1 ∪ unionSupp s l2 := by
  induction l1 with
  | nil => simp [unionSupp_nil]
  | cons x xs ih => simp [unionSupp_cons, ih, Finset.union_assoc]

private lemma unionSupp_congr {n : ℕ} (s1 s2 : List (Finset (Fin (2 * n)))) (ws : List ℕ)
    (h : ∀ w ∈ ws, s1.getD w ∅ = s2.getD w ∅) : unionSupp s1 ws = unionSupp s2 ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [unionSupp_cons, unionSupp_cons, h x List.mem_cons_self,
      ih (fun w hw => h w (List.mem_cons_of_mem x hw))]

private def buildOrTree : ℕ → List ℕ → ℕ → List Gate × ℕ
  | 0, ws, _ => ([], ws.getD 0 0)
  | d + 1, ws, m =>
    if ws.length ≤ 1 then ([], ws.getD 0 0)
    else
      let half := ws.length / 2
      let l1 := ws.take half
      let l2 := ws.drop half
      let r1 := buildOrTree d l1 m
      let m1 := m + r1.1.length
      let r2 := buildOrTree d l2 m1
      let m2 := m1 + r2.1.length
      (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩], m2)

private lemma buildOrTree_props {n : ℕ} (h : ℕ) :
    ∀ (d : ℕ) (ws : List ℕ) (m : ℕ),
      d ≤ h → 1 ≤ ws.length → ws.length ≤ 2 ^ d → (∀ u ∈ ws, u < m) →
      let r := buildOrTree d ws m
      OR2Good m r.1 ∧ r.2 < m + r.1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv → (∀ u ∈ ws, lv.getD u 0 = 0) →
        AllLvLe h (levelFrom r.1 lv) ∧
        (levelFrom r.1 lv).getD r.2 0 ≤ d ∧
        (suppFrom r.1 s).getD r.2 ∅ = unionSupp s ws := by
  intro d
  induction d with
  | zero =>
    intro ws m _ h1 hle hlt
    have hlen1 : ws.length = 1 := by simp at hle; omega
    obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
      cases ws with
      | nil => simp at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at hlen1
    dsimp only [buildOrTree]
    refine ⟨or2Good_nil m, by simpa using hlt u List.mem_cons_self, fun s lv _ _ hAll h0 => ?_⟩
    refine ⟨hAll, ?_, ?_⟩
    · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
      have := h0 u List.mem_cons_self; omega
    · simp [suppFrom, unionSupp_cons, unionSupp_nil]
  | succ d ih =>
    intro ws m hdh h1 hle hlt
    dsimp only [buildOrTree]
    by_cases hle1 : ws.length ≤ 1
    · rw [if_pos hle1]
      have hlen1 : ws.length = 1 := by omega
      obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
        cases ws with
        | nil => simp at hlen1
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlen1
      refine ⟨or2Good_nil m, by simpa using hlt u List.mem_cons_self, fun s lv _ _ hAll h0 => ?_⟩
      refine ⟨hAll, ?_, ?_⟩
      · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
        have := h0 u List.mem_cons_self; omega
      · simp [suppFrom, unionSupp_cons, unionSupp_nil]
    · rw [if_neg hle1]
      set half := ws.length / 2
      set l1 := ws.take half
      set l2 := ws.drop half
      have hl1_len : l1.length = half := by
        dsimp only [l1]; rw [List.length_take]; omega
      have hl2_len : l2.length = ws.length - half := by
        dsimp only [l2]; rw [List.length_drop]
      have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hl1_pos : 1 ≤ l1.length := by omega
      have hl1_le : l1.length ≤ 2 ^ d := by omega
      have hl2_pos : 1 ≤ l2.length := by omega
      have hl2_le : l2.length ≤ 2 ^ d := by omega
      have hl1_lt : ∀ u ∈ l1, u < m := fun u hu => hlt u (List.mem_of_mem_take hu)
      have hl2_lt : ∀ u ∈ l2, u < m := fun u hu => hlt u (List.mem_of_mem_drop hu)
      have h1r := ih l1 m (by omega) hl1_pos hl1_le hl1_lt
      set r1 := buildOrTree d l1 m
      set m1 := m + r1.1.length
      have hl2_lt1 : ∀ u ∈ l2, u < m1 := fun u hu => by have := hl2_lt u hu; omega
      have h2r := ih l2 m1 (by omega) hl2_pos hl2_le hl2_lt1
      set r2 := buildOrTree d l2 m1
      set m2 := m1 + r2.1.length
      have hgood12 : OR2Good m (r1.1 ++ r2.1) := or2Good_append h1r.1 h2r.1
      have hgood_last : OR2Good (m + (r1.1 ++ r2.1).length) [⟨GateOp.or, [r1.2, r2.2]⟩] := by
        apply or2Good_single
        · rw [List.length_append]; have := h1r.2.1; omega
        · rw [List.length_append]; have := h2r.2.1; omega
      have hgood : OR2Good m (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2, r2.2]⟩]) :=
        or2Good_append hgood12 hgood_last
      have hm2_lt : m2 < m + (r1.1 ++ r2.1 ++ [(⟨GateOp.or, [r1.2, r2.2]⟩ : Gate)]).length := by
        simp [m2, m1]; omega
      refine ⟨hgood, hm2_lt, fun s lv hs hlv hAll h0 => ?_⟩
      have h1s := h1r.2.2 s lv hs hlv hAll (fun u hu => h0 u (List.mem_of_mem_take hu))
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hl2_0 : ∀ u ∈ l2, lv1.getD u 0 = 0 := by
        intro u hu
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hl2_lt u hu)]
        exact h0 u (List.mem_of_mem_drop hu)
      have h2s := h2r.2.2 s1 lv1 hs1_len hlv1_len h1s.1 hl2_0
      set s2 := suppFrom r2.1 s1
      set lv2 := levelFrom r2.1 lv1
      have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs1_len]
      have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv1_len]
      have hr1_lv : lv2.getD r1.2 0 ≤ d := by
        rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact h1r.2.1)]
        exact h1s.2.1
      have hr2_lv : lv2.getD r2.2 0 ≤ d := h2s.2.1
      rw [levelFrom_append, levelFrom_append, suppFrom_append, suppFrom_append]
      dsimp only [lv2, lv1] at hr1_lv hr2_lv
      refine ⟨allLvLe_or2 h2s.1 (by omega) (by omega), ?_, ?_⟩
      · have heq : m2 = lv2.length := hlv2_len.symm
        change (levelFrom [⟨GateOp.or, [r1.2, r2.2]⟩] lv2).getD m2 0 ≤ d + 1
        rw [heq, getD_levelFrom_or2]; dsimp only [lv2, lv1]; omega
      · have heq : m2 = s2.length := hs2_len.symm
        rw [heq, getD_suppFrom_or2]
        have hs1r : s2.getD r1.2 ∅ = unionSupp s l1 := by
          rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact h1r.2.1)]
          exact h1s.2.2
        have hs2r : s2.getD r2.2 ∅ = unionSupp s l2 := by
          rw [h2s.2.2]
          exact unionSupp_congr s1 s l2 (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u hu))
        rw [hs1r, hs2r, ← unionSupp_append, List.take_append_drop]

private noncomputable def buildRows {n : ℕ} (h : ℕ) (A : Fin n → Finset (Fin n)) :
    List (Fin n) → ℕ → List Gate × (Fin n → ℕ)
  | [], _ => ([], fun _ => 0)
  | i :: rest, m =>
    let ws := ((targetSet i (A i)).toList).map (fun l => l.val)
    let r1 := buildOrTree h ws m
    let r2 := buildRows h A rest (m + r1.1.length)
    (r1.1 ++ r2.1, fun x => if x = i then r1.2 else r2.2 x)

private lemma buildRows_props {n : ℕ} (h : ℕ) (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, (A i).Nonempty ∧ (A i).card ≤ 2 ^ h) :
    ∀ (is : List (Fin n)) (m : ℕ), 2 * n ≤ m →
      let r := buildRows h A is m
      OR2Good m r.1 ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe h lv →
        (∀ w < 2 * n, lv.getD w 0 = 0) →
        (∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩}) →
        AllLvLe h (levelFrom r.1 lv) ∧
        ∀ i ∈ is, r.2 i < m + r.1.length ∧
          (suppFrom r.1 s).getD (r.2 i) ∅ = targetSet i (A i) := by
  intro is
  induction is with
  | nil =>
    intro m _
    dsimp only [buildRows]
    exact ⟨or2Good_nil m, fun s lv _ _ hAll _ _ => ⟨hAll, fun i hi => by simp at hi⟩⟩
  | cons i rest ih =>
    intro m hm
    dsimp only [buildRows]
    set ws := ((targetSet i (A i)).toList).map (fun l => l.val)
    have hws_len : ws.length = (A i).card := by
      simp [ws, card_targetSet]
    have hws_pos : 1 ≤ ws.length := by
      rw [hws_len]; exact Finset.card_pos.mpr (hA i).1
    have hws_le : ws.length ≤ 2 ^ h := by
      rw [hws_len]; exact (hA i).2
    have hws_lt2n : ∀ u ∈ ws, u < 2 * n := by
      intro u hu
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hu
      exact l.isLt
    have hws_lt : ∀ u ∈ ws, u < m := fun u hu => lt_of_lt_of_le (hws_lt2n u hu) hm
    have hr1 := buildOrTree_props (n := n) h h ws m (le_refl h) hws_pos hws_le hws_lt
    set r1 := buildOrTree h ws m
    have hr2 := ih (m + r1.1.length) (by omega)
    set r2 := buildRows h A rest (m + r1.1.length)
    refine ⟨or2Good_append hr1.1 hr2.1, fun s lv hs hlv hAll hlv0 hs0 => ?_⟩
    have hr1_sem := hr1.2.2 s lv hs hlv hAll (fun u hu => hlv0 u (hws_lt2n u hu))
    set s1 := suppFrom r1.1 s
    set lv1 := levelFrom r1.1 lv
    have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
    have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
    have hlv1_0 : ∀ w < 2 * n, lv1.getD w 0 = 0 := fun w hw => by
      rw [getD_levelFrom_lt r1.1 lv w (by omega)]; exact hlv0 w hw
    have hs1_0 : ∀ (w : ℕ) (hw : w < 2 * n), s1.getD w ∅ = {⟨w, hw⟩} := fun w hw => by
      rw [getD_suppFrom_lt r1.1 s w (by omega)]; exact hs0 w hw
    have hr2_sem := hr2.2 s1 lv1 hs1_len hlv1_len hr1_sem.1 hlv1_0 hs1_0
    rw [levelFrom_append, suppFrom_append]
    refine ⟨hr2_sem.1, fun x hx => ?_⟩
    by_cases hxi : x = i
    · subst hxi
      simp only [ite_true]
      refine ⟨by rw [List.length_append]; have := hr1.2.1; omega, ?_⟩
      rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.1), hr1_sem.2.2]
      have hunion : ∀ l : List (Fin (2 * n)),
          unionSupp s (l.map (fun z => z.val)) = l.toFinset := by
        intro l; induction l with
        | nil => simp [unionSupp_nil]
        | cons z zs ihz =>
          simp only [List.map_cons, unionSupp_cons, ihz, List.toFinset_cons]
          rw [hs0 z.val z.isLt]
          ext y; simp
      dsimp only [ws]
      rw [hunion]
      ext y; simp
    · simp only [hxi, ite_false]
      have hxrest : x ∈ rest := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd rfl hxi
        · exact h'
      have hx2 := hr2_sem.2 x hxrest
      refine ⟨by rw [List.length_append]; omega, hx2.2⟩

private lemma exists_shallow_circuit {n h : ℕ} (A : Fin n → Finset (Fin n))
    (hA : ∀ i : Fin n, (A i).Nonempty ∧ (A i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
  have hr := buildRows_props (n := n) h A hA (List.finRange n) (2 * n) (le_refl _)
  set r := buildRows h A (List.finRange n) (2 * n)
  let C : Circuit := ⟨r.1, 0⟩
  have hgood : OR2Good (2 * n) r.1 := hr.1
  have hsem := hr.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
    (allLvLe_init n h)
    (fun w hw => by simp [initLevel, List.getD, hw])
    (fun w hw => by dsimp only [initSupp]; exact getD_ofFn _ w ∅ hw)
  have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C := by
    intro j hj u hu; exact (hgood j hj).2.2 u hu
  have hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hgood j hj
    have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
      simp [List.getD, List.getElem?_eq_getElem hj]
    change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
      (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
    rw [hget] at hgj
    exact ⟨hgj.1, hgj.2.1⟩
  have hwire : ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro _ i
    have hi := hsem.2 i (List.mem_finRange i)
    refine ⟨r.2 i, hi.1, fun l => ?_⟩
    change (wiresFrom r.1 (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD (r.2 i) false = _
    rw [wiresFrom_unit_eq_supp r.1 hgood l (r.2 i) hi.1, hi.2]
    by_cases hmem : l ∈ targetSet i (A i)
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i (A i) l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i (A i) l).mpr hx))]
  let level : ℕ → ℕ := fun w => (levelFrom r.1 (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt r.1 (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hsem.1 (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux r.1 (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  exact ⟨C, ⟨hRB, hOR2, hwire⟩, level, hlv0, hlv_gate⟩

-- =====================================================================
-- Section 4: Part B (Private Path Depth Lower Bound)
-- =====================================================================

private lemma pow2_spare_mono (r a b : ℕ) (hra : r ≤ a) (hab : a ≤ b) :
    2 ^ a + 2 ^ (b - r) ≤ 2 ^ b + 2 ^ (a - r) := by
  have ha : 2 ^ a = 2 ^ r * 2 ^ (a - r) := by rw [← pow_add, Nat.add_sub_cancel' hra]
  have hb : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← pow_add, Nat.add_sub_cancel' (le_trans hra hab)]
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have h2 : 2 ^ (a - r) ≤ 2 ^ (b - r) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [ha, hb]
  nlinarith

private lemma supp_card_le_pow_level {n : ℕ} (C : Circuit)
    (hgood : OR2Good (2 * n) C.gates) (level : ℕ → ℕ)
    (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_st : ∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
      level w < level (2 * n + j)) :
    ∀ w < 2 * n + C.size, ((suppFrom C.gates (initSupp n)).getD w ∅).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt, pow_zero]
      rw [getD_suppFrom_lt C.gates (initSupp n) w (by simp [initSupp, hlt])]
      have hget : (initSupp n).getD w ∅ = {⟨w, hlt⟩} := by
        dsimp only [initSupp]; exact getD_ofFn _ w ∅ hlt
      rw [hget]; simp
    · have hcs : C.size = C.gates.length := rfl
      have hj : w - 2 * n < C.gates.length := by omega
      have hw_eq : 2 * n + (w - 2 * n) = w := by omega
      obtain ⟨u, v, huv, hu, hv, hsup⟩ :=
        getD_suppFrom_gate C.gates (initSupp n) (by simpa [initSupp] using hgood) (w - 2 * n) hj
      rw [show (initSupp n).length = 2 * n by simp [initSupp]] at hu hv hsup
      rw [hw_eq] at hu hv hsup
      have hga : (PEqualNP.MetaComplexity.NestedCover.gateAt C (w - 2 * n)).inputs = [u, v] := huv
      have hlu : level u < level w := by
        have := hlv_st (w - 2 * n) hj u (by rw [hga]; simp)
        rwa [hw_eq] at this
      have hlv : level v < level w := by
        have := hlv_st (w - 2 * n) hj v (by rw [hga]; simp)
        rwa [hw_eq] at this
      have hcu := ih u hu (by omega)
      have hcv := ih v hv (by omega)
      have hpu : 2 ^ (level u) ≤ 2 ^ (level w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpv : 2 ^ (level v) ≤ 2 ^ (level w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2w : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
        have hpos : 1 ≤ level w := by omega
        have heq : level w = (level w - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ]
        ring
      rw [hsup]
      calc ((suppFrom C.gates (initSupp n)).getD u ∅ ∪ (suppFrom C.gates (initSupp n)).getD v ∅).card
          ≤ ((suppFrom C.gates (initSupp n)).getD u ∅).card +
            ((suppFrom C.gates (initSupp n)).getD v ∅).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (level u) + 2 ^ (level v) := Nat.add_le_add hcu hcv
        _ ≤ 2 ^ (level w - 1) + 2 ^ (level w - 1) := Nat.add_le_add hpu hpv
        _ = 2 ^ (level w) := h2w

private lemma private_path_bound {n : ℕ} (C : Circuit)
    (hgood : OR2Good (2 * n) C.gates) (level : ℕ → ℕ)
    (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_st : ∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
      level w < level (2 * n + j))
    (i : Fin n) (T : Finset (Fin (2 * n))) :
    ∀ w < 2 * n + C.size,
      oddWire i ∈ (suppFrom C.gates (initSupp n)).getD w ∅ →
      (suppFrom C.gates (initSupp n)).getD w ∅ ⊆ T →
      ∃ P : Finset ℕ,
        (∀ j ∈ P, j < C.size ∧ 2 * n + j ≤ w ∧
          oddWire i ∈ (suppFrom C.gates (initSupp n)).getD (2 * n + j) ∅ ∧
          (suppFrom C.gates (initSupp n)).getD (2 * n + j) ∅ ⊆ T) ∧
        P.card ≤ level w ∧
        ((suppFrom C.gates (initSupp n)).getD w ∅).card + 2 ^ (level w - P.card) ≤ 2 ^ (level w) + 1 := by
  set supp := suppFrom C.gates (initSupp n)
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hodd hsub
    by_cases hlt : w < 2 * n
    · refine ⟨∅, fun j hj => by simp at hj, by simp, ?_⟩
      rw [hlv0 w hlt]
      have hget : supp.getD w ∅ = {⟨w, hlt⟩} := by
        dsimp only [supp]
        rw [getD_suppFrom_lt C.gates (initSupp n) w (by simp [initSupp, hlt])]
        dsimp only [initSupp]; exact getD_ofFn _ w ∅ hlt
      rw [hget]; simp
    · have hcs : C.size = C.gates.length := rfl
      have hj : w - 2 * n < C.gates.length := by omega
      set j := w - 2 * n
      have hw_eq : 2 * n + j = w := by omega
      obtain ⟨u, v, huv, hu, hv, hsup⟩ :=
        getD_suppFrom_gate C.gates (initSupp n) (by simpa [initSupp] using hgood) j hj
      rw [show (initSupp n).length = 2 * n by simp [initSupp]] at hu hv hsup
      rw [hw_eq] at hu hv hsup
      have hga : (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs = [u, v] := huv
      have hlu : level u < level w := by
        have := hlv_st j hj u (by rw [hga]; simp); rwa [hw_eq] at this
      have hlv : level v < level w := by
        have := hlv_st j hj v (by rw [hga]; simp); rwa [hw_eq] at this
      have hL1 : 1 ≤ level w := by omega
      have hstep : ∀ a b, a < w → b < w → level a < level w → level b < level w →
          supp.getD w ∅ = supp.getD a ∅ ∪ supp.getD b ∅ →
          oddWire i ∈ supp.getD a ∅ →
          ∃ P : Finset ℕ,
            (∀ j' ∈ P, j' < C.size ∧ 2 * n + j' ≤ w ∧
              oddWire i ∈ supp.getD (2 * n + j') ∅ ∧ supp.getD (2 * n + j') ∅ ⊆ T) ∧
            P.card ≤ level w ∧
            (supp.getD w ∅).card + 2 ^ (level w - P.card) ≤ 2 ^ (level w) + 1 := by
        intro a b ha hb hla hlb hsu hoda
        have hsuba : supp.getD a ∅ ⊆ T :=
          Finset.Subset.trans (by rw [hsu]; exact Finset.subset_union_left) hsub
        obtain ⟨P', hP'm, hP'c, hP'b⟩ := ih a ha (by omega) hoda hsuba
        have hj_not : j ∉ P' := by
          intro hjm
          have := (hP'm j hjm).2.1
          omega
        refine ⟨insert j P', ?_, ?_, ?_⟩
        · intro j' hj'
          rcases Finset.mem_insert.mp hj' with rfl | h'
          · exact ⟨hj, by omega, by rw [hw_eq]; exact hodd, by rw [hw_eq]; exact hsub⟩
          · have h1 := hP'm j' h'
            exact ⟨h1.1, by omega, h1.2.2.1, h1.2.2.2⟩
        · rw [Finset.card_insert_of_notMem hj_not]; omega
        · rw [Finset.card_insert_of_notMem hj_not]
          have hcb : (supp.getD b ∅).card ≤ 2 ^ (level w - 1) :=
            le_trans (supp_card_le_pow_level C hgood level hlv0 hlv_st b (by omega))
              (Nat.pow_le_pow_right (by omega) (by omega))
          have hmono := pow2_spare_mono P'.card (level a) (level w - 1) hP'c (by omega)
          have hsub_eq : level w - (P'.card + 1) = (level w - 1) - P'.card := by omega
          rw [hsub_eq]
          have h2w : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
            have heq : level w = (level w - 1) + 1 := by omega
            conv_rhs => rw [heq, pow_succ]
            ring
          have hcard_u : (supp.getD w ∅).card ≤ (supp.getD a ∅).card + (supp.getD b ∅).card := by
            rw [hsu]; exact Finset.card_union_le _ _
          omega
      have hodd' : oddWire i ∈ supp.getD u ∅ ∪ supp.getD v ∅ := by rwa [← hsup]
      rcases Finset.mem_union.mp hodd' with hu_mem | hv_mem
      · exact hstep u v hu hv hlu hlv hsup hu_mem
      · exact hstep v u hv hu hlv hlu (by rw [hsup, Finset.union_comm]) hv_mem

private lemma partB_bound {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hdiag : ∀ i : Fin n, i ∈ M false i)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (d : ℕ) (level : ℕ → ℕ) (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ d ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) :
    2 ^ (n * d) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
  have hgood := or2Good_of_makes C hRB hOR2
  set supp := suppFrom C.gates (initSupp n)
  have hlv_le_d : ∀ w < 2 * n + C.size, level w ≤ d := by
    intro w hw
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt]; exact Nat.zero_le d
    · have hj : w - 2 * n < C.size := by omega
      have heq : 2 * n + (w - 2 * n) = w := by omega
      have := (hlv_gate (w - 2 * n) hj).1
      rwa [heq] at this
  have hex : ∀ i : Fin n, ∃ P : Finset ℕ,
      (∀ j ∈ P, j < C.size ∧ oddWire i ∈ supp.getD (2 * n + j) ∅ ∧
        supp.getD (2 * n + j) ∅ ⊆ targetSet i (M false i)) ∧
      2 ^ d ≤ 2 ^ P.card * (2 ^ d + 1 - (M false i).card) := by
    intro i
    obtain ⟨w, hw, hev⟩ := hwire false i
    have hsup_eq : supp.getD w ∅ = targetSet i (M false i) := by
      ext l
      have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
      have h2 := hev l
      change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
      rw [h1] at h2
      rw [mem_targetSet_iff]
      constructor
      · intro hl
        have ht : decide (l ∈ supp.getD w ∅) = true := decide_eq_true hl
        rw [ht] at h2
        exact of_decide_eq_true h2.symm
      · intro hr
        have ht : decide (∃ j ∈ M false i, l.val = 2 * j.val + if j = i then 1 else 0) = true :=
          decide_eq_true hr
        rw [ht] at h2
        exact of_decide_eq_true h2
    have hodd : oddWire i ∈ supp.getD w ∅ := by
      rw [hsup_eq]; exact oddWire_mem_targetSet i (M false i) (hdiag i)
    obtain ⟨P, hPm, hPc, hPb⟩ := private_path_bound C hgood level hlv0
      (fun j hj => (hlv_gate j hj).2) i (targetSet i (M false i)) w hw hodd (le_of_eq hsup_eq)
    refine ⟨P, fun j hj => ⟨(hPm j hj).1, (hPm j hj).2.2.1, (hPm j hj).2.2.2⟩, ?_⟩
    rw [hsup_eq, card_targetSet] at hPb
    have hmono := pow2_spare_mono P.card (level w) d hPc (hlv_le_d w hw)
    have hbd : (M false i).card + 2 ^ (d - P.card) ≤ 2 ^ d + 1 := by omega
    have hsub_le : 2 ^ (d - P.card) ≤ 2 ^ d + 1 - (M false i).card := by omega
    have hPcd : P.card ≤ d := le_trans hPc (hlv_le_d w hw)
    calc 2 ^ d = 2 ^ P.card * 2 ^ (d - P.card) := by rw [← pow_add, Nat.add_sub_cancel' hPcd]
      _ ≤ 2 ^ P.card * (2 ^ d + 1 - (M false i).card) := Nat.mul_le_mul_left _ hsub_le
  choose Pf hPfm hPfb using hex
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) Pf := by
    intro i1 _ i2 _ hne
    change Disjoint (Pf i1) (Pf i2)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := hPfm i1 j hj1
    have h2 := hPfm i2 j hj2
    exact hne (oddWire_mem_targetSet_eq i1 i2 (M false i2) (h2.2.2 h1.2.1))
  have hsum_le : Finset.univ.sum (fun i : Fin n => (Pf i).card) ≤ C.size := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : Finset.univ.biUnion Pf ⊆ Finset.range C.size := by
      intro j hj
      obtain ⟨i, _, hji⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_range.mpr (hPfm i j hji).1
    exact le_trans (Finset.card_le_card hsub) (by simp)
  calc 2 ^ (n * d)
      = Finset.univ.prod (fun _ : Fin n => 2 ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    _ ≤ Finset.univ.prod (fun i : Fin n => 2 ^ (Pf i).card * (2 ^ d + 1 - (M false i).card)) :=
          Finset.prod_le_prod' fun i _ => hPfb i
    _ = (Finset.univ.prod (fun i : Fin n => 2 ^ (Pf i).card)) *
          Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := Finset.prod_mul_distrib
    _ = 2 ^ (Finset.univ.sum (fun i : Fin n => (Pf i).card)) *
          Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hsum_le)

-- =====================================================================
-- Section 5: Pair Blocks, Prescriptions, and Shallow Fits Completion
-- =====================================================================

private def pairSet (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val)

private lemma card_pairSet (m : ℕ) : (pairSet m).card = m.choose 2 := by
  have hpc : ((Finset.univ : Finset (Fin m)).powersetCard 2).card = m.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpc]
  refine Finset.card_bij (fun e _ => ({e.1, e.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro e he
    have hlt := (Finset.mem_filter.mp he).2
    have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  · intro e1 h1 e2 h2 heq
    have hl1 := (Finset.mem_filter.mp h1).2
    have hl2 := (Finset.mem_filter.mp h2).2
    have hm11 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin m)) := by rw [← heq]; simp
    have hm12 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin m)) := by rw [← heq]; simp
    have hm21 : e2.1 ∈ ({e1.1, e1.2} : Finset (Fin m)) := by rw [heq]; simp
    have hm22 : e2.2 ∈ ({e1.1, e1.2} : Finset (Fin m)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21 hm22
    have h11 : e1.1.val = e2.1.val ∨ e1.1.val = e2.2.val := by
      rcases hm11 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h12 : e1.2.val = e2.1.val ∨ e1.2.val = e2.2.val := by
      rcases hm12 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h21 : e2.1.val = e1.1.val ∨ e2.1.val = e1.2.val := by
      rcases hm21 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    have h22 : e2.2.val = e1.1.val ∨ e2.2.val = e1.2.val := by
      rcases hm22 with h | h <;> [left; right] <;> exact congrArg Fin.val h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS.2
    by_cases hlt : a.val < b.val
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · have hgt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      ext x; simp [or_comm]

private def evVtx {n : ℕ} (p : Fin (n / 2)) : Fin n := ⟨2 * p.val, by have := p.isLt; omega⟩
private def odVtx {n : ℕ} (p : Fin (n / 2)) : Fin n := ⟨2 * p.val + 1, by have := p.isLt; omega⟩

private def blockEdges {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) : Finset (Fin n × Fin n) :=
  let p := e.1
  let q := e.2
  if b = false then
    {(evVtx p, evVtx q), (odVtx p, odVtx q), (evVtx q, odVtx p), (odVtx q, evVtx p)}
  else
    {(evVtx p, odVtx q), (odVtx p, evVtx q), (evVtx q, evVtx p), (odVtx q, odVtx p)}

private def crossEdges {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) : Finset (Fin n × Fin n) :=
  blockEdges e false ∪ blockEdges e true

private lemma blockEdges_props {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2)) :
    Disjoint (blockEdges (n := n) e false) (blockEdges (n := n) e true) ∧
    (blockEdges (n := n) e false).card = 4 ∧
    (blockEdges (n := n) e true).card = 4 ∧
    (crossEdges (n := n) e).card = 8 ∧
    ∀ ij ∈ crossEdges (n := n) e,
      ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧
      ((ij.1.val / 2 = e.1.val ∧ ij.2.val / 2 = e.2.val) ∨
       (ij.1.val / 2 = e.2.val ∧ ij.2.val / 2 = e.1.val)) := by
  have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he).2
  have hp : e.1.val < n / 2 := e.1.isLt
  have hq : e.2.val < n / 2 := e.2.isLt
  have hne_ev_ev : evVtx (n := n) e.1 ≠ evVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx] at this; omega
  have hne_ev_od1 : evVtx (n := n) e.1 ≠ odVtx e.1 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
  have hne_ev_od2 : evVtx (n := n) e.1 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
  have hne_od_ev : odVtx (n := n) e.1 ≠ evVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
  have hne_od_od : odVtx (n := n) e.1 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [odVtx] at this; omega
  have hne_ev2_od2 : evVtx (n := n) e.2 ≠ odVtx e.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
  have hdisj : Disjoint (blockEdges (n := n) e false) (blockEdges (n := n) e true) := by
    rw [Finset.disjoint_left]
    intro ij h0 h1
    simp only [blockEdges, ite_true, Bool.true_eq_false, ite_false,
      Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with rfl | rfl | rfl | rfl <;> rcases h1 with h | h | h | h <;>
      obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
      | exact hne_ev_ev hb | exact hne_ev_ev hb.symm
      | exact hne_ev_od1 hb | exact hne_ev_od1 hb.symm
      | exact hne_ev_od2 hb | exact hne_ev_od2 hb.symm
      | exact hne_od_ev hb | exact hne_od_ev hb.symm
      | exact hne_od_od hb | exact hne_od_od hb.symm
      | exact hne_ev2_od2 hb | exact hne_ev2_od2 hb.symm
  have hcard4 : ∀ a b c d : Fin n × Fin n,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset (Fin n × Fin n)).card = 4 := by
    intro a b c d hab hac had hbc hbd hcd
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hab, hac, had, hbc, hbd, hcd]
  have hc0 : (blockEdges (n := n) e false).card = 4 := by
    simp only [blockEdges, ite_true]
    apply hcard4 <;> intro h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
  have hc1 : (blockEdges (n := n) e true).card = 4 := by
    simp only [blockEdges, Bool.true_eq_false, ite_false]
    apply hcard4 <;> intro h <;> obtain ⟨ha, hb⟩ := Prod.mk.inj h <;>
      first
      | exact hne_ev_od1 ha | exact hne_ev_od1 ha.symm
      | exact hne_ev_ev ha | exact hne_ev_ev ha.symm
      | exact hne_ev_od2 ha | exact hne_ev_od2 ha.symm
      | exact hne_od_ev ha | exact hne_od_ev ha.symm
      | exact hne_od_od ha | exact hne_od_od ha.symm
      | exact hne_ev2_od2 ha | exact hne_ev2_od2 ha.symm
  have hcc : (crossEdges (n := n) e).card = 8 := by
    dsimp only [crossEdges]; rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
  refine ⟨hdisj, hc0, hc1, hcc, fun ij hij => ?_⟩
  dsimp only [crossEdges, blockEdges] at hij
  simp only [ite_true, Bool.true_eq_false, ite_false, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hij
  rcases hij with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp only [evVtx, odVtx] <;>
    refine ⟨by omega, by omega, ?_⟩ <;>
    first | left; omega | right; omega

private lemma mem_crossEdges_iff {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2))
    (ij : Fin n × Fin n) :
    ij ∈ crossEdges (n := n) e ↔
      ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧
      ((ij.1.val / 2 = e.1.val ∧ ij.2.val / 2 = e.2.val) ∨
       (ij.1.val / 2 = e.2.val ∧ ij.2.val / 2 = e.1.val)) := by
  rcases ij with ⟨i, j⟩
  constructor
  · exact (blockEdges_props e he).2.2.2.2 (i, j)
  · rintro ⟨h1, h2, hdir⟩
    dsimp only at h1 h2 hdir
    dsimp only [crossEdges, blockEdges]
    simp only [ite_true, Bool.true_eq_false, ite_false, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hdiv1 : i = evVtx ⟨i.val / 2, by omega⟩ ∨ i = odVtx ⟨i.val / 2, by omega⟩ := by
      by_cases hp : i.val % 2 = 0
      · left; exact Fin.ext (by dsimp [evVtx]; omega)
      · right; exact Fin.ext (by dsimp [odVtx]; omega)
    have hdiv2 : j = evVtx ⟨j.val / 2, by omega⟩ ∨ j = odVtx ⟨j.val / 2, by omega⟩ := by
      by_cases hp : j.val % 2 = 0
      · left; exact Fin.ext (by dsimp [evVtx]; omega)
      · right; exact Fin.ext (by dsimp [odVtx]; omega)
    rcases hdir with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext hd1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext hd2
      rw [hf1] at hdiv1; rw [hf2] at hdiv2
      rcases hdiv1 with rfl | rfl <;> rcases hdiv2 with rfl | rfl <;> simp
    · have hf1 : (⟨i.val / 2, by omega⟩ : Fin (n / 2)) = e.2 := Fin.ext hd1
      have hf2 : (⟨j.val / 2, by omega⟩ : Fin (n / 2)) = e.1 := Fin.ext hd2
      rw [hf1] at hdiv1; rw [hf2] at hdiv2
      rcases hdiv1 with rfl | rfl <;> rcases hdiv2 with rfl | rfl <;> simp

private lemma crossEdges_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (↑(pairSet (n / 2))) (crossEdges (n := n)) := by
  intro e1 h1 e2 h2 hne
  change Disjoint (crossEdges (n := n) e1) (crossEdges (n := n) e2)
  rw [Finset.disjoint_left]
  intro ij hm1 hm2
  have hp1 := (blockEdges_props e1 h1).2.2.2.2 ij hm1
  have hp2 := (blockEdges_props e2 h2).2.2.2.2 ij hm2
  have hl1 := (Finset.mem_filter.mp h1).2
  have hl2 := (Finset.mem_filter.mp h2).2
  apply hne
  ext <;> rcases hp1.2.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp2.2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega

private def omitCount {n : ℕ} (R : Fin n → Finset (Fin n)) : ℕ :=
  Finset.univ.sum (fun i : Fin n =>
    (Finset.univ.filter (fun j : Fin n =>
      i.val < 2 * (n / 2) ∧ j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ R i)).card)

private lemma omitCount_eq_sum_pairs {n : ℕ} (R : Fin n → Finset (Fin n)) :
    omitCount R = (pairSet (n / 2)).sum (fun e =>
      ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.1.val < 2 * (n / 2) ∧ ij.2.val < 2 * (n / 2) ∧ ij.1.val / 2 ≠ ij.2.val / 2 ∧ ij.2 ∉ R ij.1)
  have h1 : omitCount R = S.card := by
    dsimp only [omitCount]
    have hfib : S.card = Finset.univ.sum (fun i : Fin n => (S.filter (fun ij => ij.1 = i)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ij h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rcases hij with ⟨hS, rfl⟩
      exact ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩, rfl⟩
  have h2 : S = (pairSet (n / 2)).biUnion (fun e => (crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)) := by
    ext ij
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2, hne, hnot⟩
      by_cases hlt : ij.1.val / 2 < ij.2.val / 2
      · refine ⟨(⟨ij.1.val / 2, by omega⟩, ⟨ij.2.val / 2, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_, hnot⟩
        rw [mem_crossEdges_iff _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)]
        exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : ij.2.val / 2 < ij.1.val / 2 := by omega
        refine ⟨(⟨ij.2.val / 2, by omega⟩, ⟨ij.1.val / 2, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_, hnot⟩
        rw [mem_crossEdges_iff _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)]
        exact ⟨h1, h2, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨e, he, hij, hnot⟩
      have hp := (blockEdges_props e he).2.2.2.2 ij hij
      have hlt := (Finset.mem_filter.mp he).2
      refine ⟨hp.1, hp.2.1, ?_, hnot⟩
      rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  rw [h1, h2, Finset.card_biUnion]
  intro e1 h1 e2 h2 hne
  exact (crossEdges_pairwiseDisjoint n h1 h2 hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma omitCount_le (n : ℕ) (R : Fin n → Finset (Fin n)) :
    omitCount R ≤ 8 * (n / 2).choose 2 := by
  rw [omitCount_eq_sum_pairs]
  calc (pairSet (n / 2)).sum (fun e => ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card)
      ≤ (pairSet (n / 2)).sum (fun e => (crossEdges (n := n) e).card) :=
        Finset.sum_le_sum fun e _ => Finset.card_le_card (Finset.filter_subset _ _)
    _ = (pairSet (n / 2)).sum (fun _ => 8) :=
        Finset.sum_congr rfl fun e he => (blockEdges_props e he).2.2.2.1
    _ = 8 * (n / 2).choose 2 := by rw [Finset.sum_const, smul_eq_mul, card_pairSet, mul_comm]

private abbrev blockOk {n : ℕ} (R : Fin n → Finset (Fin n))
    (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) : Prop :=
  ∀ ij ∈ blockEdges (n := n) e b, ij.2 ∈ R ij.1

private def pairCap {n : ℕ} (R : Fin n → Finset (Fin n)) (e : Fin (n / 2) × Fin (n / 2)) : ℕ :=
  (if blockOk R e false then 1 else 0) + (if blockOk R e true then 1 else 0)

private lemma pairCap_le_two {n : ℕ} (R : Fin n → Finset (Fin n)) (e : Fin (n / 2) × Fin (n / 2)) :
    pairCap R e ≤ 2 := by
  dsimp only [pairCap]; split_ifs <;> omega

private lemma four_mul_pairCap_add_omit_le {n : ℕ} (R : Fin n → Finset (Fin n))
    (e : Fin (n / 2) × Fin (n / 2)) (he : e ∈ pairSet (n / 2)) :
    4 * pairCap R e + ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card ≤ 8 := by
  have hp := blockEdges_props (n := n) e he
  dsimp only [crossEdges]
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hp.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hpart : ∀ b : Bool,
      4 * (if blockOk R e b then 1 else 0) +
        ((blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1)).card ≤ 4 := by
    intro b
    have hcb : (blockEdges (n := n) e b).card = 4 := by cases b; exact hp.2.1; exact hp.2.2.1
    by_cases hok : blockOk R e b
    · rw [if_pos hok]
      have hempty : (blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ij hij hnot; exact hnot (hok ij hij)
      rw [hempty]; simp
    · rw [if_neg hok]
      have hle : ((blockEdges (n := n) e b).filter (fun ij => ij.2 ∉ R ij.1)).card ≤
          (blockEdges (n := n) e b).card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
  have h0 := hpart false
  have h1 := hpart true
  dsimp only [pairCap]
  omega

private lemma four_mul_sum_pairCap_add_omit_le {n : ℕ} (R : Fin n → Finset (Fin n)) :
    4 * (pairSet (n / 2)).sum (pairCap R) + omitCount R ≤ 8 * (n / 2).choose 2 := by
  rw [omitCount_eq_sum_pairs, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc (pairSet (n / 2)).sum (fun e => 4 * pairCap R e +
          ((crossEdges (n := n) e).filter (fun ij => ij.2 ∉ R ij.1)).card)
      ≤ (pairSet (n / 2)).sum (fun _ => 8) :=
        Finset.sum_le_sum fun e he => four_mul_pairCap_add_omit_le R e he
    _ = 8 * (n / 2).choose 2 := by rw [Finset.sum_const, smul_eq_mul, card_pairSet, mul_comm]

private def presc {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j : Fin n => ∃ e ∈ H, (i, j) ∈ blockEdges (n := n) e (σ e)))

private lemma presc_self {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : i ∈ presc H σ i :=
  Finset.mem_insert_self i _

private lemma presc_erase_sum {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (hH : H ⊆ pairSet (n / 2)) (σ : Fin (n / 2) × Fin (n / 2) → Bool) :
    Finset.univ.sum (fun i : Fin n => ((presc H σ i).erase i).card) = 4 * H.card := by
  let Eset : Finset (Fin n × Fin n) := H.biUnion (fun e => blockEdges (n := n) e (σ e))
  have hno_diag : ∀ i : Fin n, (i, i) ∉ Eset := by
    intro i hi
    obtain ⟨e, heH, hij⟩ := Finset.mem_biUnion.mp hi
    have he := hH heH
    have hlt := (Finset.mem_filter.mp he).2
    have hcr : (i, i) ∈ crossEdges (n := n) e := by
      dsimp only [crossEdges]; cases hσ : σ e
      · rw [hσ] at hij; exact Finset.mem_union_left _ hij
      · rw [hσ] at hij; exact Finset.mem_union_right _ hij
    have hp := (blockEdges_props e he).2.2.2.2 (i, i) hcr
    dsimp only at hp
    rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have h1 : Finset.univ.sum (fun i : Fin n => ((presc H σ i).erase i).card) = Eset.card := by
    have hfib : Eset.card = Finset.univ.sum (fun i : Fin n => (Eset.filter (fun ij => ij.1 = i)).card) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ij h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have her : (presc H σ i).erase i =
        Finset.univ.filter (fun j : Fin n => ∃ e ∈ H, (i, j) ∈ blockEdges (n := n) e (σ e)) := by
      rw [presc, Finset.erase_insert]
      intro hm
      rw [Finset.mem_filter] at hm
      exact hno_diag i (Finset.mem_biUnion.mpr hm.2)
    rw [her]
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_biUnion.mpr hj.2, rfl⟩
    · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
    · intro ij hij
      rw [Finset.mem_filter] at hij
      rcases hij with ⟨hE, rfl⟩
      exact ⟨ij.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mp hE⟩, rfl⟩
  rw [h1]
  dsimp only [Eset]
  rw [Finset.card_biUnion]
  · calc H.sum (fun e => (blockEdges (n := n) e (σ e)).card)
        = H.sum (fun _ => 4) := Finset.sum_congr rfl fun e he => by
            have hp := blockEdges_props (n := n) e (hH he)
            cases σ e; exact hp.2.1; exact hp.2.2.1
      _ = 4 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e1 h1 e2 h2 hne
    have hsub1 : blockEdges (n := n) e1 (σ e1) ⊆ crossEdges (n := n) e1 := by
      dsimp only [crossEdges]; cases σ e1
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hsub2 : blockEdges (n := n) e2 (σ e2) ⊆ crossEdges (n := n) e2 := by
      dsimp only [crossEdges]; cases σ e2
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    exact (crossEdges_pairwiseDisjoint n (hH h1) (hH h2) hne).mono hsub1 hsub2

private def compSet {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j : Fin n =>
    (∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e)) ∨
    (i.val < 2 * (n / 2) ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
    (i.val < 2 * (n / 2) ∧ i.val % 2 = 1 ∧ j.val = 2 * (n / 2)) ∨
    (i.val = 2 * (n / 2) ∧ j.val < 2 * (n / 2) ∧ j.val % 2 = 0)))

private lemma presc_subset_compSet {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (hH : H ⊆ pairSet (n / 2)) (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) :
    presc H σ i ⊆ compSet σ i := by
  intro j hj
  dsimp only [presc, compSet] at hj ⊢
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩)
    obtain ⟨e, he, hij⟩ := (Finset.mem_filter.mp hj').2
    exact ⟨e, hH he, hij⟩

private lemma compSet_fits {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) :
    ∀ i z : Fin n, i ≠ z → ∃ j ∈ compSet σ i, j ∈ compSet σ z ∧ (j = i ↔ j ≠ z) := by
  have hmem_self : ∀ x : Fin n, x ∈ compSet σ x := fun x => Finset.mem_insert_self x _
  have hpair_cover : ∀ (i z : Fin n), i ≠ z → (z ∈ compSet σ i ∨ i ∈ compSet σ z) →
      ∃ j ∈ compSet σ i, j ∈ compSet σ z ∧ (j = i ↔ j ≠ z) := by
    intro i z hne hor
    rcases hor with hz | hi
    · exact ⟨z, hz, hmem_self z, by simp [hne.symm]⟩
    · exact ⟨i, hmem_self i, hi, by simp [hne]⟩
  intro i z hne
  apply hpair_cover i z hne
  by_cases hi : i.val < 2 * (n / 2)
  · by_cases hz : z.val < 2 * (n / 2)
    · by_cases hsame : i.val / 2 = z.val / 2
      · by_cases hip : i.val % 2 = 0
        · left
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ?_)⟩)
          have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
          exact ⟨hi, hip, by omega⟩
        · right
          refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ?_)⟩)
          have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
          exact ⟨hz, by omega, by omega⟩
      · have hcross_dir : ∀ (a b : Fin n), a.val < 2 * (n / 2) → b.val < 2 * (n / 2) → a.val / 2 < b.val / 2 →
            (b ∈ compSet σ a ∨ a ∈ compSet σ b) := by
          intro a b ha hb hlt
          let p : Fin (n / 2) := ⟨a.val / 2, by omega⟩
          let q : Fin (n / 2) := ⟨b.val / 2, by omega⟩
          have hep : (p, q) ∈ pairSet (n / 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have ha_eq : a = evVtx p ∨ a = odVtx p := by
            by_cases h0 : a.val % 2 = 0
            · left; exact Fin.ext (by dsimp [evVtx, p]; omega)
            · right; exact Fin.ext (by dsimp [odVtx, p]; omega)
          have hb_eq : b = evVtx q ∨ b = odVtx q := by
            by_cases h0 : b.val % 2 = 0
            · left; exact Fin.ext (by dsimp [evVtx, q]; omega)
            · right; exact Fin.ext (by dsimp [odVtx, q]; omega)
          have hadd : ∀ (x y : Fin n), (x, y) ∈ blockEdges (n := n) (p, q) (σ (p, q)) →
              y ∈ compSet σ x := fun x y hxy =>
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(p, q), hep, hxy⟩⟩)
          rcases ha_eq with ha' | ha' <;> rcases hb_eq with hb' | hb' <;> rw [ha', hb'] <;> cases hbσ : σ (p, q)
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · left; exact hadd _ _ (by simp [blockEdges, hbσ])
          · right; exact hadd _ _ (by simp [blockEdges, hbσ])
        by_cases hlt : i.val / 2 < z.val / 2
        · exact hcross_dir i z hi hz hlt
        · have hgt : z.val / 2 < i.val / 2 := by omega
          exact (hcross_dir z i hz hi hgt).symm
    · have hzeq : z.val = 2 * (n / 2) := by have := z.isLt; omega
      by_cases hip : i.val % 2 = 0
      · right
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr ⟨hzeq, hi, hip⟩))⟩)
      · left
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨hi, by omega, hzeq⟩))⟩)
  · have hieq : i.val = 2 * (n / 2) := by have := i.isLt; omega
    have hz : z.val < 2 * (n / 2) := by
      have hne_val : i.val ≠ z.val := fun h => hne (Fin.ext h)
      have := z.isLt; omega
    by_cases hzp : z.val % 2 = 0
    · left
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr ⟨hieq, hz, hzp⟩))⟩)
    · right
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl ⟨hz, by omega, hieq⟩))⟩)

private lemma blockEdges_mem_cross {n : ℕ} (e : Fin (n / 2) × Fin (n / 2)) (b : Bool)
    (ij : Fin n × Fin n) (h : ij ∈ blockEdges (n := n) e b) : ij ∈ crossEdges (n := n) e := by
  dsimp only [crossEdges]
  cases b
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

private lemma compSet_card_le {n : ℕ} (σ : Fin (n / 2) × Fin (n / 2) → Bool) (i : Fin n) :
    (compSet σ i).card ≤ n / 2 + 1 := by
  have huniq : ∀ (q : Fin (n / 2)),
      (Finset.univ.filter (fun j : Fin n =>
        j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
        ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))).card ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro j1 h1 j2 h2
    obtain ⟨hj1_lt, hj1_d, e1, he1, hm1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hj2_lt, hj2_d, e2, he2, hm2⟩ := (Finset.mem_filter.mp h2).2
    have hcr1 := blockEdges_mem_cross e1 (σ e1) (i, j1) hm1
    have hcr2 := blockEdges_mem_cross e2 (σ e2) (i, j2) hm2
    have hp1 := (blockEdges_props e1 he1).2.2.2.2 (i, j1) hcr1
    have hp2 := (blockEdges_props e2 he2).2.2.2.2 (i, j2) hcr2
    dsimp only at hp1 hp2
    have hl1 := (Finset.mem_filter.mp he1).2
    have hl2 := (Finset.mem_filter.mp he2).2
    have heeq : e1 = e2 := by
      apply Prod.ext <;> apply Fin.ext <;>
        rcases hp1.2.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp2.2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
    subst heeq
    dsimp only [blockEdges] at hm1 hm2
    have hne_ev_ev : evVtx (n := n) e1.1 ≠ evVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx] at this; omega
    have hne_ev_od1 : evVtx (n := n) e1.1 ≠ odVtx e1.1 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    have hne_ev_od2 : evVtx (n := n) e1.1 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
    have hne_od_ev : odVtx (n := n) e1.1 ≠ evVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this; omega
    have hne_od_od : odVtx (n := n) e1.1 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [odVtx] at this; omega
    have hne_ev2_od2 : evVtx (n := n) e1.2 ≠ odVtx e1.2 := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    cases hσ : σ e1
    · rw [hσ] at hm1 hm2
      simp only [ite_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      rcases hm1 with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;>
        rcases hm2 with ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ <;>
        first
        | rfl
        | exact absurd (ha1.symm.trans ha2) hne_ev_od1
        | exact absurd (ha2.symm.trans ha1) hne_ev_od1
        | exact absurd (ha1.symm.trans ha2) hne_ev_ev
        | exact absurd (ha2.symm.trans ha1) hne_ev_ev
        | exact absurd (ha1.symm.trans ha2) hne_ev_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev_od2
        | exact absurd (ha1.symm.trans ha2) hne_od_ev
        | exact absurd (ha2.symm.trans ha1) hne_od_ev
        | exact absurd (ha1.symm.trans ha2) hne_od_od
        | exact absurd (ha2.symm.trans ha1) hne_od_od
        | exact absurd (ha1.symm.trans ha2) hne_ev2_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev2_od2
    · rw [hσ] at hm1 hm2
      simp only [Bool.true_eq_false, ite_false, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
      rcases hm1 with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;>
        rcases hm2 with ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩ <;>
        first
        | rfl
        | exact absurd (ha1.symm.trans ha2) hne_ev_od1
        | exact absurd (ha2.symm.trans ha1) hne_ev_od1
        | exact absurd (ha1.symm.trans ha2) hne_ev_ev
        | exact absurd (ha2.symm.trans ha1) hne_ev_ev
        | exact absurd (ha1.symm.trans ha2) hne_ev_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev_od2
        | exact absurd (ha1.symm.trans ha2) hne_od_ev
        | exact absurd (ha2.symm.trans ha1) hne_od_ev
        | exact absurd (ha1.symm.trans ha2) hne_od_od
        | exact absurd (ha2.symm.trans ha1) hne_od_od
        | exact absurd (ha1.symm.trans ha2) hne_ev2_od2
        | exact absurd (ha2.symm.trans ha1) hne_ev2_od2
  by_cases hi : i.val < 2 * (n / 2)
  · let p : Fin (n / 2) := ⟨i.val / 2, by omega⟩
    let Fcross : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))
    have hFcross_le : Fcross.card ≤ n / 2 - 1 := by
      have hsub : Fcross ⊆ ((Finset.univ : Finset (Fin (n / 2))).erase p).biUnion (fun q =>
          Finset.univ.filter (fun j : Fin n =>
            j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
            ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))) := by
        intro j hj
        obtain ⟨e, he, hm⟩ := (Finset.mem_filter.mp hj).2
        have hcr := blockEdges_mem_cross e (σ e) (i, j) hm
        have hp := (blockEdges_props e he).2.2.2.2 (i, j) hcr
        dsimp only at hp
        have hlt := (Finset.mem_filter.mp he).2
        let q : Fin (n / 2) := ⟨j.val / 2, by omega⟩
        have hqp : q ≠ p := by
          intro heq
          have hv : j.val / 2 = i.val / 2 := congrArg Fin.val heq
          rcases hp.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.2.1, rfl, e, he, hm⟩⟩
      calc Fcross.card
          ≤ (((Finset.univ : Finset (Fin (n / 2))).erase p).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Fin (n / 2))).erase p).sum (fun q =>
              (Finset.univ.filter (fun j : Fin n =>
                j.val < 2 * (n / 2) ∧ j.val / 2 = q.val ∧
                ∃ e ∈ pairSet (n / 2), (i, j) ∈ blockEdges (n := n) e (σ e))).card) :=
            Finset.card_biUnion_le
        _ ≤ ((Finset.univ : Finset (Fin (n / 2))).erase p).sum (fun _ => 1) :=
            Finset.sum_le_sum fun q _ => huniq q
        _ = n / 2 - 1 := by simp [Finset.card_erase_of_mem]
    let Fextra : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n =>
        (i.val < 2 * (n / 2) ∧ i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
        (i.val < 2 * (n / 2) ∧ i.val % 2 = 1 ∧ j.val = 2 * (n / 2)))
    have hFextra_le : Fextra.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j1 h1 j2 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      apply Fin.ext
      rcases hm1 with ⟨_, a1, b1⟩ | ⟨_, a1, b1⟩ <;> rcases hm2 with ⟨_, a2, b2⟩ | ⟨_, a2, b2⟩ <;> omega
    have hsub_all : compSet σ i ⊆ insert i (Fcross ∪ Fextra) := by
      intro j hj
      dsimp only [compSet] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rcases (Finset.mem_filter.mp hj').2 with h1 | h2 | h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h3⟩)
        · omega
    have hm1 : 1 ≤ n / 2 := by omega
    calc (compSet σ i).card
        ≤ (insert i (Fcross ∪ Fextra)).card := Finset.card_le_card hsub_all
      _ ≤ (Fcross ∪ Fextra).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fcross.card + Fextra.card + 1 := by linarith [Finset.card_union_le Fcross Fextra]
      _ ≤ (n / 2 - 1) + 1 + 1 := by omega
      _ = n / 2 + 1 := by omega
  · have hieq : i.val = 2 * (n / 2) := by have := i.isLt; omega
    have hsub : compSet σ i ⊆ insert i (Finset.univ.image (evVtx (n := n))) := by
      intro j hj
      dsimp only [compSet] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        rcases (Finset.mem_filter.mp hj').2 with ⟨e, he, hm⟩ | h2 | h3 | ⟨_, hjlt, hj0⟩
        · exfalso
          have hcr := blockEdges_mem_cross e (σ e) (i, j) hm
          have hp := (blockEdges_props e he).2.2.2.2 (i, j) hcr
          dsimp only at hp
          omega
        · omega
        · omega
        · exact Finset.mem_image.mpr ⟨⟨j.val / 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [evVtx]; omega)⟩
    calc (compSet σ i).card
        ≤ (insert i (Finset.univ.image (evVtx (n := n)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (evVtx (n := n))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n / 2))).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n / 2 + 1 := by simp

-- =====================================================================
-- Section 6: Part A (Probabilistic Selection of Prescription)
-- =====================================================================

private abbrev compat {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (R : Fin n → Finset (Fin n)) : Prop :=
  ∀ e ∈ H, blockOk R e (σ e)

private abbrev OmegaElem (n : ℕ) :=
  Finset (Fin (n / 2) × Fin (n / 2)) × (Fin (n / 2) × Fin (n / 2) → Bool)

private def omegaSet (n k : ℕ) : Finset (OmegaElem n) :=
  (pairSet (n / 2)).powersetCard k ×ˢ (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool))

private lemma compat_of_presc_subset {n : ℕ} (H : Finset (Fin (n / 2) × Fin (n / 2)))
    (σ : Fin (n / 2) × Fin (n / 2) → Bool) (R : Fin n → Finset (Fin n))
    (hsub : ∀ i : Fin n, presc H σ i ⊆ R i) : compat H σ R := by
  intro e he ij hij
  have hmem : ij.2 ∈ presc H σ ij.1 :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hij⟩)
  exact hsub ij.1 hmem

private lemma card_compat_eq {n k : ℕ} (hk : k ≤ (n / 2).choose 2)
    (R : Fin n → Finset (Fin n)) :
    ((omegaSet n k).filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card =
      2 ^ ((n / 2) * (n / 2) - k) * elemSym (pairSet (n / 2)) k (pairCap R) := by
  have hkm2 : k ≤ (n / 2) * (n / 2) := by
    have h1 : (n / 2).choose 2 ≤ (n / 2) * (n / 2) := by
      have h2 := Nat.choose_two_right (n / 2)
      rw [h2]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    exact le_trans hk h1
  have hfiber : ((omegaSet n k).filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card =
      ((pairSet (n / 2)).powersetCard k).sum (fun H =>
        ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).filter (fun σ => compat H σ R)).card) := by
    dsimp only [omegaSet]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  dsimp only [elemSym]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hHcard : H.card = k := (Finset.mem_powersetCard.mp hH).2
  have hprod : ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).filter (fun σ => compat H σ R)).card =
      (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2) → Bool)).sum (fun σ =>
        (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).prod (fun e =>
          if e ∈ H then (if blockOk R e (σ e) then 1 else 0) else 1)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hc : compat H σ R
    · rw [if_pos hc]
      symm
      refine Finset.prod_eq_one fun e _ => ?_
      by_cases he : e ∈ H
      · rw [if_pos he, if_pos (hc e he)]
      · rw [if_neg he]
    · rw [if_neg hc]
      dsimp only [compat] at hc
      push_neg at hc
      obtain ⟨e, he, hnot⟩ := hc
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      rw [if_pos he, if_neg hnot]
  rw [hprod]
  have hswap := (Fintype.prod_sum (fun (e : Fin (n / 2) × Fin (n / 2)) (b : Bool) =>
    if e ∈ H then (if blockOk R e b then (1 : ℕ) else 0) else 1)).symm
  rw [hswap]
  have hterm : ∀ e : Fin (n / 2) × Fin (n / 2),
      (∑ b : Bool, if e ∈ H then (if blockOk R e b then (1 : ℕ) else 0) else 1) =
        if e ∈ H then pairCap R e else 2 := by
    intro e
    by_cases he : e ∈ H
    · simp only [he, ite_true, Fintype.sum_bool, pairCap]; omega
    · simp only [he, ite_false, Fintype.sum_bool]
  simp_rw [hterm]
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∈ H) = H := by
    ext e; simp
  have hf2 : ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H)).card = (n / 2) * (n / 2) - k := by
    have hdisj : Disjoint H ((Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H)) := by
      rw [Finset.disjoint_left]; intro e he hm; exact (Finset.mem_filter.mp hm).2 he
    have hun : H ∪ (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).filter (fun e => e ∉ H) = Finset.univ := by
      ext e; simp [em]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hHcard] at hcard
    omega
  rw [hf1, Finset.prod_const, hf2, mul_comm]

private abbrev CircuitTuple (n s : ℕ) :=
  (Fin s → Fin (2 * n + s) × Fin (2 * n + s)) × (Fin n → Fin (2 * n + s))

private def gatesOfTuple {n s : ℕ} (t : CircuitTuple n s) : List Gate :=
  List.ofFn (fun j : Fin s => ⟨GateOp.or, [(t.1 j).1.val, (t.1 j).2.val]⟩)

private def rowOfTuple {n s : ℕ} (t : CircuitTuple n s) (i : Fin n) : Finset (Fin n) :=
  let supp := suppFrom (gatesOfTuple t) (initSupp n)
  Finset.univ.filter (fun j : Fin n => targetWire i j ∈ supp.getD (t.2 i).val ∅)

private lemma exists_tuple_of_makes {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) :
    ∃ t : CircuitTuple n C.size, rowOfTuple t = M false := by
  have hgood := or2Good_of_makes C hRB hOR2
  have hgate_pair : ∀ j : Fin C.size, ∃ p : Fin (2 * n + C.size) × Fin (2 * n + C.size),
      C.gates[j.val]'j.isLt = ⟨GateOp.or, [p.1.val, p.2.val]⟩ := by
    intro j
    have hgj := hgood j.val j.isLt
    have hget : C.gates.getD j.val ⟨GateOp.or, []⟩ = C.gates[j.val]'j.isLt := by
      simp [List.getD, List.getElem?_eq_getElem j.isLt]
    rw [hget] at hgj
    obtain ⟨hop, hilen, hin⟩ := hgj
    cases h0 : C.gates[j.val]'j.isLt with
    | mk op ins =>
      simp only [h0] at hop hilen hin
      subst hop
      cases ins with
      | nil => simp at hilen
      | cons u tl =>
        cases tl with
        | nil => simp at hilen
        | cons v tl2 =>
          cases tl2 with
          | nil =>
            have hu : u < 2 * n + C.size := lt_trans (hin u (by simp)) (by omega)
            have hv : v < 2 * n + C.size := lt_trans (hin v (by simp)) (by omega)
            exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
          | cons _ _ => simp at hilen
  choose f1 hf1 using hgate_pair
  have hrow_w : ∀ i : Fin n, ∃ w : Fin (2 * n + C.size),
      (suppFrom C.gates (initSupp n)).getD w.val ∅ = targetSet i (M false i) := by
    intro i
    obtain ⟨w, hw, hev⟩ := hwire false i
    refine ⟨⟨w, hw⟩, ?_⟩
    ext l
    have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
    have h2 := hev l
    change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
    rw [h1] at h2
    rw [mem_targetSet_iff]
    constructor
    · intro hl
      have ht := decide_eq_true hl
      rw [ht] at h2
      exact of_decide_eq_true h2.symm
    · intro hr
      have ht := decide_eq_true hr
      rw [ht] at h2
      exact of_decide_eq_true h2
  choose f2 hf2 using hrow_w
  refine ⟨(f1, f2), ?_⟩
  have hgs_eq : gatesOfTuple (f1, f2) = C.gates := by
    apply List.ext_getElem
    · simp [gatesOfTuple]; rfl
    · intro j hj1 hj2
      simp only [gatesOfTuple, List.getElem_ofFn]
      exact (hf1 ⟨j, hj2⟩).symm
  funext i
  ext j
  dsimp only [rowOfTuple]
  rw [hgs_eq, hf2 i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, targetSet, Finset.mem_image]
  constructor
  · rintro ⟨j', hj', heq⟩
    have := targetWire_injective i heq
    rwa [← this]
  · intro hj
    exact ⟨j, hj, rfl⟩

private lemma card_circuitTuple (n s : ℕ) :
    Fintype.card (CircuitTuple n s) = (2 * n + s) ^ (2 * s + n) := by
  simp only [CircuitTuple, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [pow_add, pow_mul, pow_two]

private lemma exists_good_prescription (n h k : ℕ) (hh : 2 ≤ h) (hhi : n < 2 ^ (h + 1))
    (hk : k ≤ (n / 2).choose 2) :
    ∃ H ∈ (pairSet (n / 2)).powersetCard k,
      ∃ σ : Fin (n / 2) × Fin (n / 2) → Bool,
        ∀ s < (n / 2).choose 2,
          ∀ t : CircuitTuple n s,
            compat H σ (rowOfTuple t) →
            k * omitCount (rowOfTuple t) ≤
              8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * s + n) + s + 2) := by
  set E := (n / 2).choose 2
  set Ω := omegaSet n k
  have hΩ_card : Ω.card = E.choose k * 2 ^ ((n / 2) * (n / 2)) := by
    dsimp only [Ω, omegaSet, E]
    rw [Finset.card_product, Finset.card_powersetCard, card_pairSet, Finset.card_univ,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hkm2 : k ≤ (n / 2) * (n / 2) := by
    have h1 : E ≤ (n / 2) * (n / 2) := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    exact le_trans hk h1
  let B : ℕ → ℕ := fun s => 2 * (h + 2) * (2 * s + n) + s + 2
  let Bad : ∀ s : ℕ, Finset (CircuitTuple n s) := fun s =>
    Finset.univ.filter (fun t => 8 * E * B s < k * omitCount (rowOfTuple t))
  have hE_le : E < 2 ^ (2 * h) := by
    have hm_le : n / 2 < 2 ^ h := by
      have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      omega
    have h1 : E ≤ (n / 2) * (n / 2) := by
      dsimp only [E]; rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left (n / 2) (Nat.sub_le (n / 2) 1))
    calc E ≤ (n / 2) * (n / 2) := h1
      _ < 2 ^ h * 2 ^ h := Nat.mul_lt_mul'' hm_le hm_le
      _ = 2 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
  have hper_s : ∀ s ∈ Finset.range E,
      2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card) ≤
        Ω.card := by
    intro s hs
    have hsE : s < E := Finset.mem_range.mp hs
    have h2ns : 2 * n + s ≤ 2 ^ (2 * (h + 2)) := by
      have h2n : 2 * n < 2 ^ (h + 2) := by
        have hp : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
        omega
      have h1 : 2 ^ (h + 2) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 * 2 ^ (2 * h) ≤ 2 ^ (2 * (h + 2)) := by
        have hp : 2 ^ (2 * (h + 2)) = 16 * 2 ^ (2 * h) := by
          have : 2 * (h + 2) = 2 * h + 4 := by omega
          rw [this, pow_add]; ring
        omega
      omega
    have hBad_card : (Bad s).card ≤ 2 ^ (2 * (h + 2) * (2 * s + n)) := by
      calc (Bad s).card ≤ (Finset.univ : Finset (CircuitTuple n s)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * n + s) ^ (2 * s + n) := by rw [Finset.card_univ, card_circuitTuple]
        _ ≤ (2 ^ (2 * (h + 2))) ^ (2 * s + n) := Nat.pow_le_pow_left h2ns _
        _ = 2 ^ (2 * (h + 2) * (2 * s + n)) := (pow_mul ..).symm
    have hper_t : ∀ t ∈ Bad s,
        2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card ≤ Ω.card := by
      intro t ht
      have hlt_ku : 8 * E * B s < k * omitCount (rowOfTuple t) := (Finset.mem_filter.mp ht).2
      have hEpos : 1 ≤ E := by
        by_contra hE0
        have : E = 0 := by omega
        omega
      set R := rowOfTuple t
      set S := (pairSet (n / 2)).sum (pairCap R)
      have h4S : 4 * S + omitCount R ≤ 8 * E := four_mul_sum_pairCap_add_omit_le R
      have hS_le : S ≤ 2 * E := by omega
      set d := 2 * E - S
      have hd_le : d ≤ 2 * E := Nat.sub_le _ _
      have hu_le : omitCount R ≤ 4 * d := by omega
      have hqB : (2 * E) * B s < k * d := by
        have h1 : 4 * ((2 * E) * B s) < 4 * (k * d) := by
          calc 4 * ((2 * E) * B s) = 8 * E * B s := by ring
            _ < k * omitCount R := hlt_ku
            _ ≤ k * (4 * d) := Nat.mul_le_mul_left k hu_le
            _ = 4 * (k * d) := by ring
        omega
      have hexp : 2 ^ (B s) * S ^ k < (2 * E) ^ k := by
        have hSeq : S = 2 * E - d := by omega
        rw [hSeq]
        exact pow2_mul_sub_pow_k_lt (2 * E) d k (B s) (by omega) hd_le hqB
      have helem : elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k ≤ E.choose k * S ^ k := by
        have hbase := elemSym_bound_two (pairSet (n / 2)) k (by rw [card_pairSet]; exact hk)
          ((pairSet (n / 2)).filter (fun e => pairCap R e = 2)).card (pairCap R)
          (fun e _ => pairCap_le_two R e) rfl
        rwa [card_pairSet] at hbase
      have hcc := card_compat_eq (n := n) hk R
      have hmul_pos : 0 < (2 * E) ^ k := Nat.pow_pos (by omega)
      have hpow_m : 2 ^ ((n / 2) * (n / 2) - k) * 2 ^ k = 2 ^ ((n / 2) * (n / 2)) := by
        rw [← pow_add, Nat.sub_add_cancel hkm2]
      have hbig : 2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 R)).card * (2 * E) ^ k ≤
          Ω.card * (2 * E) ^ k := by
        rw [hcc, hΩ_card]
        calc 2 ^ (B s) * (2 ^ ((n / 2) * (n / 2) - k) * elemSym (pairSet (n / 2)) k (pairCap R)) * (2 * E) ^ k
            = 2 ^ (B s) * (2 ^ ((n / 2) * (n / 2) - k) * 2 ^ k) * (elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k) := by
                rw [mul_pow]; ring
          _ = 2 ^ (B s) * 2 ^ ((n / 2) * (n / 2)) * (elemSym (pairSet (n / 2)) k (pairCap R) * E ^ k) := by rw [hpow_m]
          _ ≤ 2 ^ (B s) * 2 ^ ((n / 2) * (n / 2)) * (E.choose k * S ^ k) := Nat.mul_le_mul_left _ helem
          _ = E.choose k * 2 ^ ((n / 2) * (n / 2)) * (2 ^ (B s) * S ^ k) := by ring
          _ ≤ E.choose k * 2 ^ ((n / 2) * (n / 2)) * (2 * E) ^ k := Nat.mul_le_mul_left _ (le_of_lt hexp)
      exact Nat.le_of_mul_le_mul_right hbig hmul_pos
    have hsplitB : 2 ^ (B s) = 2 ^ (2 * (h + 2) * (2 * s + n)) * 2 ^ (s + 2) := by
      dsimp only [B]
      have : 2 * (h + 2) * (2 * s + n) + s + 2 = 2 * (h + 2) * (2 * s + n) + (s + 2) := by omega
      rw [this, pow_add]
    have hsum_bd : 2 ^ (2 * (h + 2) * (2 * s + n)) *
        (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) ≤
        2 ^ (2 * (h + 2) * (2 * s + n)) * Ω.card := by
      calc 2 ^ (2 * (h + 2) * (2 * s + n)) *
            (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))
          = (Bad s).sum (fun t => 2 ^ (B s) * (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by rw [hsplitB]; ring
        _ ≤ (Bad s).sum (fun _ => Ω.card) := Finset.sum_le_sum hper_t
        _ = (Bad s).card * Ω.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (2 * (h + 2) * (2 * s + n)) * Ω.card := Nat.mul_le_mul_right _ hBad_card
    exact Nat.le_of_mul_le_mul_left hsum_bd (by positivity)
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]
    exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have htotal : (Finset.range E).sum (fun s =>
      (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) < Ω.card := by
    have hmul : 2 ^ (E + 2) * (Finset.range E).sum (fun s =>
        (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) <
        2 ^ (E + 2) * Ω.card := by
      calc 2 ^ (E + 2) * (Finset.range E).sum (fun s =>
              (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))
          = (Finset.range E).sum (fun s => 2 ^ (E - s) *
              (2 ^ (s + 2) * (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hsE := Finset.mem_range.mp hs
              rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (Finset.range E).sum (fun s => 2 ^ (E - s) * Ω.card) :=
              Finset.sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hper_s s hs)
        _ = ((Finset.range E).sum (fun s => 2 ^ (E - s))) * Ω.card := (Finset.sum_mul ..).symm
        _ < 2 ^ (E + 2) * Ω.card := Nat.mul_lt_mul_of_pos_right (sum_pow2_shift E) hΩ_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hswap : Ω.sum (fun ω : OmegaElem n => (Finset.range E).sum (fun s =>
      ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) =
      (Finset.range E).sum (fun s =>
        (Bad s).sum (fun t => (Ω.filter (fun ω : OmegaElem n => compat ω.1 ω.2 (rowOfTuple t))).card)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∀ ω ∈ Ω, ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card =
        (Bad s).sum (fun t => if compat ω.1 ω.2 (rowOfTuple t) then 1 else 0) := fun ω _ => by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← hswap] at htotal
  have hex : ∃ ω ∈ Ω, (Finset.range E).sum (fun s =>
      ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card) = 0 := by
    by_contra hall
    push_neg at hall
    have hge : Ω.card ≤ Ω.sum (fun ω : OmegaElem n => (Finset.range E).sum (fun s =>
        ((Bad s).filter (fun t => compat ω.1 ω.2 (rowOfTuple t))).card)) := by
      calc Ω.card = Ω.sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun ω hω => Nat.pos_of_ne_zero (hall ω hω)
    omega
  obtain ⟨⟨H, σ⟩, hω, hzero⟩ := hex
  have hH : H ∈ (pairSet (n / 2)).powersetCard k := (Finset.mem_product.mp hω).1
  refine ⟨H, hH, σ, fun s hsE t hcomp => ?_⟩
  have hsz : ((Bad s).filter (fun t' => compat H σ (rowOfTuple t'))).card = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero) s (Finset.mem_range.mpr hsE)
  by_contra hgt
  push_neg at hgt
  have hmem : t ∈ (Bad s).filter (fun t' => compat H σ (rowOfTuple t')) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩, hcomp⟩
  have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
  omega

-- =====================================================================
-- Section 7: Core Theorem Assembly
-- =====================================================================

private lemma L_lib_1880_core (n h k : ℕ) (hh : 2 ≤ h) (hhi : n < 2 ^ (h + 1))
    (hk : k ≤ (n / 2).choose 2) :
    let E := (n / 2).choose 2
    ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4 * k ∧
      (∃ A : Fin n → Finset (Fin n), (∀ i, P i ⊆ A i) ∧
        (∀ i z, i ≠ z → ∃ j ∈ A i, j ∈ A z ∧ (j = i ↔ j ≠ z)) ∧
        ∃ C : Circuit,
          (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
            (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
            ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
              (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
                decide (∃ j ∈ A i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
          ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
            ∀ j < C.size, level (2 * n + j) ≤ h ∧
              ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      ∀ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) →
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
        k * omitCount (M false) ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) ∧
        ∀ d : ℕ,
          (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
            ∀ j < C.size, level (2 * n + j) ≤ d ∧
              ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) →
          2 ^ (n * d) ≤ 2 ^ C.size * Finset.univ.prod (fun i : Fin n => 2 ^ d + 1 - (M false i).card) := by
  dsimp only
  obtain ⟨H, hH, σ, hgood_presc⟩ := exists_good_prescription n h k hh hhi hk
  obtain ⟨hHsub, hHcard⟩ := Finset.mem_powersetCard.mp hH
  refine ⟨presc H σ, presc_self H σ, ?_, ?_, ?_⟩
  · rw [presc_erase_sum H hHsub σ, hHcard]
  · refine ⟨compSet σ, presc_subset_compSet H hHsub σ, compSet_fits σ, ?_⟩
    apply exists_shallow_circuit (compSet σ)
    intro i
    refine ⟨⟨i, Finset.mem_insert_self i _⟩, ?_⟩
    have hm_le : n / 2 + 1 ≤ 2 ^ h := by
      have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      omega
    exact le_trans (compSet_card_le σ i) hm_le
  · intro M C hP ⟨hRB, hOR2, hwire⟩
    constructor
    · by_cases hsE : C.size < (n / 2).choose 2
      · obtain ⟨t, ht⟩ := exists_tuple_of_makes M C hRB hOR2 hwire
        have hcomp : compat H σ (rowOfTuple t) := by
          rw [ht]; exact compat_of_presc_subset H σ (M false) hP
        have hbd := hgood_presc C.size hsE t hcomp
        rwa [ht] at hbd
      · have hle : k ≤ 2 * (h + 2) * (2 * C.size + n) + C.size + 2 := by omega
        have hu := omitCount_le n (M false)
        calc k * omitCount (M false)
            ≤ k * (8 * (n / 2).choose 2) := Nat.mul_le_mul_left k hu
          _ = 8 * (n / 2).choose 2 * k := by ring
          _ ≤ 8 * (n / 2).choose 2 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) :=
              Nat.mul_le_mul_left _ hle
    · intro d ⟨level, hlv0, hlv_gate⟩
      exact partB_bound M C (fun i => hP i (presc_self H σ i)) hRB hOR2 hwire d level hlv0 hlv_gate


end P2

namespace P3

open PEqualNP.CircuitLowerBounds
open P2

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hun : s.filter p ∪ s.filter (fun x => ¬p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem_of_lt l i d h]; exact List.getElem_mem h

private lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (da : α) (db : β)
    (h : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  rw [getD_eq_getElem_of_lt _ i db (by simp [h]), List.getElem_map, getD_eq_getElem_of_lt l i da h]

private lemma getD_range_of_lt (n i : ℕ) (h : i < n) : (List.range n).getD i 0 = i := by
  rw [getD_eq_getElem_of_lt _ i 0 (by simp [h]), List.getElem_range]

private lemma eraseIdx_map_eq {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, i + 1 => by simp [eraseIdx_map_eq f tl i]

-- Pure Nat AM-GM: m^m * prod a <= (sum a)^m
private lemma amgm_pow2 : ∀ (k : ℕ) (a : Fin (2 ^ k) → ℕ),
    (2 ^ k) ^ (2 ^ k) * Finset.univ.prod a ≤ (Finset.univ.sum a) ^ (2 ^ k)
  | 0, a => by simp
  | k + 1, a => by
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    let aL : Fin (2 ^ k) → ℕ := fun i => a ⟨i.val, by have := i.isLt; omega⟩
    let aR : Fin (2 ^ k) → ℕ := fun i => a ⟨2 ^ k + i.val, by have := i.isLt; omega⟩
    have ihL := amgm_pow2 k aL
    have ihR := amgm_pow2 k aR
    have hsplit_sum : Finset.univ.sum a = Finset.univ.sum aL + Finset.univ.sum aR := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin (2 ^ (k + 1)) => x.val < 2 ^ k) a).symm
      rw [h1]
      congr 1
      · refine Finset.sum_bij
          (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 _ x2 _ heq => Fin.ext (congrArg (fun z : Fin (2 ^ k) => z.val) heq))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij
          (fun x _ => (⟨x.val - 2 ^ k, by have := x.isLt; omega⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 h1 x2 h2 heq => by
            have hx1 : ¬x1.val < 2 ^ k := (Finset.mem_filter.mp h1).2
            have hx2 : ¬x2.val < 2 ^ k := (Finset.mem_filter.mp h2).2
            have hv : x1.val - 2 ^ k = x2.val - 2 ^ k := congrArg (fun z : Fin (2 ^ k) => z.val) heq
            exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 ^ k + i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun x hx => by
            have hge : ¬x.val < 2 ^ k := (Finset.mem_filter.mp hx).2
            dsimp only [aR]
            congr 1; exact Fin.ext (by dsimp only; omega))
    have hsplit_prod : Finset.univ.prod a = Finset.univ.prod aL * Finset.univ.prod aR := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun x : Fin (2 ^ (k + 1)) => x.val < 2 ^ k) a).symm
      rw [h1]
      congr 1
      · refine Finset.prod_bij
          (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 _ x2 _ heq => Fin.ext (congrArg (fun z : Fin (2 ^ k) => z.val) heq))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.prod_bij
          (fun x _ => (⟨x.val - 2 ^ k, by have := x.isLt; omega⟩ : Fin (2 ^ k)))
          (fun _ _ => Finset.mem_univ _)
          (fun x1 h1 x2 h2 heq => by
            have hx1 : ¬x1.val < 2 ^ k := (Finset.mem_filter.mp h1).2
            have hx2 : ¬x2.val < 2 ^ k := (Finset.mem_filter.mp h2).2
            have hv : x1.val - 2 ^ k = x2.val - 2 ^ k := congrArg (fun z : Fin (2 ^ k) => z.val) heq
            exact Fin.ext (by omega))
          (fun i _ => ⟨⟨2 ^ k + i.val, by have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun x hx => by
            have hge : ¬x.val < 2 ^ k := (Finset.mem_filter.mp hx).2
            dsimp only [aR]
            congr 1; exact Fin.ext (by dsimp only; omega))
    set SL := Finset.univ.sum aL
    set SR := Finset.univ.sum aR
    have h4 : 4 * (SL * SR) ≤ (SL + SR) ^ 2 := by
      by_cases h : SR ≤ SL
      · have hid : (SL + SR) ^ 2 = 4 * (SL * SR) + (SL - SR) ^ 2 := by zify [h]; ring
        omega
      · have h' : SL ≤ SR := by omega
        have hid : (SL + SR) ^ 2 = 4 * (SL * SR) + (SR - SL) ^ 2 := by zify [h']; ring
        omega
    have h4pow : 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k)) ≤ (SL + SR) ^ (2 ^ (k + 1)) := by
      calc 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k))
          = (4 * (SL * SR)) ^ (2 ^ k) := by rw [mul_pow, mul_pow]
        _ ≤ ((SL + SR) ^ 2) ^ (2 ^ k) := Nat.pow_le_pow_left h4 _
        _ = (SL + SR) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ, mul_comm]
    have hpow_id : (2 ^ (k + 1)) ^ (2 ^ (k + 1)) =
        4 ^ (2 ^ k) * ((2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k)) := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      conv_lhs => rw [hp, mul_pow]
      have h4e : (2 : ℕ) ^ (2 * 2 ^ k) = 4 ^ (2 ^ k) := by rw [pow_mul]; norm_num
      have h2e : (2 ^ k) ^ (2 * 2 ^ k) = (2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k) := by
        rw [mul_comm, pow_mul, pow_two]
      rw [h4e, h2e]
    rw [hsplit_sum, hsplit_prod, hpow_id]
    calc 4 ^ (2 ^ k) * ((2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (2 ^ k)) *
          (Finset.univ.prod aL * Finset.univ.prod aR)
        = 4 ^ (2 ^ k) * (((2 ^ k) ^ (2 ^ k) * Finset.univ.prod aL) *
            ((2 ^ k) ^ (2 ^ k) * Finset.univ.prod aR)) := by ring
      _ ≤ 4 ^ (2 ^ k) * (SL ^ (2 ^ k) * SR ^ (2 ^ k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ihL ihR)
      _ ≤ (SL + SR) ^ (2 ^ (k + 1)) := h4pow

private lemma amgm_nat (m : ℕ) (a : Fin m → ℕ) :
    m ^ m * Finset.univ.prod a ≤ (Finset.univ.sum a) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  set S := Finset.univ.sum a
  by_cases hS0 : S = 0
  · have hzero : ∃ i : Fin m, a i = 0 := by
      refine ⟨⟨0, by omega⟩, ?_⟩
      exact (Finset.sum_eq_zero_iff.mp hS0) ⟨0, by omega⟩ (Finset.mem_univ _)
    obtain ⟨i0, hi0⟩ := hzero
    have hp0 : Finset.univ.prod a = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hi0
    rw [hp0, mul_zero]; exact Nat.zero_le _
  have hm_le : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  let b : Fin (2 ^ m) → ℕ := fun i =>
    if h : i.val < m then m * a ⟨i.val, h⟩ else S
  have hcard_lt : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).card = 2 ^ m - m := by
    have htot := card_filter_add_not (Finset.univ : Finset (Fin (2 ^ m))) (fun i : Fin (2 ^ m) => i.val < m)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  have hsum_b : Finset.univ.sum b = 2 ^ m * S := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2 ^ m) => i.val < m) b).symm
    rw [h1]
    have hL : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).sum b = m * S := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).sum b =
          (Finset.univ : Finset (Fin m)).sum (fun j => m * a j) := by
        refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.val < m := (Finset.mem_filter.mp hi).2
            exact dif_pos hlt)
      rw [hbij, ← Finset.mul_sum]
    have hR : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum b = (2 ^ m - m) * S := by
      have hconst : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum b =
          (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).sum (fun _ => S) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge : ¬i.val < m := (Finset.mem_filter.mp hi).2
        dsimp only [b]; rw [dif_neg hge]
      rw [hconst, Finset.sum_const, smul_eq_mul, hcard_ge]
    rw [hL, hR, ← Nat.add_mul, Nat.add_sub_cancel' hm_le]
  have hprod_b : Finset.univ.prod b = m ^ m * Finset.univ.prod a * S ^ (2 ^ m - m) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (2 ^ m) => i.val < m) b).symm
    rw [h1]
    have hL : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).prod b =
        m ^ m * Finset.univ.prod a := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 ^ m) => i.val < m)).prod b =
          (Finset.univ : Finset (Fin m)).prod (fun j => m * a j) := by
        refine Finset.prod_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ heq => Fin.ext (congrArg (fun z : Fin m => z.val) heq))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.val < m := (Finset.mem_filter.mp hi).2
            exact dif_pos hlt)
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod b = S ^ (2 ^ m - m) := by
      have hconst : (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod b =
          (Finset.univ.filter (fun i : Fin (2 ^ m) => ¬i.val < m)).prod (fun _ => S) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hge : ¬i.val < m := (Finset.mem_filter.mp hi).2
        dsimp only [b]; rw [dif_neg hge]
      rw [hconst, Finset.prod_const, hcard_ge]
    rw [hL, hR]
  have ham := amgm_pow2 m b
  rw [hsum_b, hprod_b, mul_pow] at ham
  have hSsplit : S ^ (2 ^ m) = S ^ m * S ^ (2 ^ m - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm_le]
  rw [hSsplit] at ham
  have hmul : ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * (m ^ m * Finset.univ.prod a) ≤
      ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * S ^ m := by
    calc ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * (m ^ m * Finset.univ.prod a)
        = (2 ^ m) ^ (2 ^ m) * (m ^ m * Finset.univ.prod a * S ^ (2 ^ m - m)) := by ring
      _ ≤ (2 ^ m) ^ (2 ^ m) * (S ^ m * S ^ (2 ^ m - m)) := ham
      _ = ((2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m)) * S ^ m := by ring
  have hpos : 0 < (2 ^ m) ^ (2 ^ m) * S ^ (2 ^ m - m) :=
    Nat.mul_pos (by positivity) (Nat.pow_pos (Nat.pos_of_ne_zero hS0))
  exact Nat.le_of_mul_le_mul_left hmul hpos

-- =====================================================================
-- Section 9: Chain-OR and Binary Leave-One-Out Tree
-- =====================================================================

private def chainOr (acc : ℕ) : List ℕ → ℕ → List Gate × ℕ
  | [], _ => ([], acc)
  | u :: us, m =>
    let r := chainOr m us (m + 1)
    (⟨GateOp.or, [acc, u]⟩ :: r.1, r.2)

private lemma chainOr_append (acc : ℕ) : ∀ (xs ys : List ℕ) (m : ℕ),
    chainOr acc (xs ++ ys) m =
      let r1 := chainOr acc xs m
      let r2 := chainOr r1.2 ys (m + r1.1.length)
      (r1.1 ++ r2.1, r2.2)
  | [], ys, m => by simp [chainOr]
  | x :: xs, ys, m => by
    simp only [List.cons_append, chainOr]
    have ih := chainOr_append m xs ys (m + 1)
    rw [ih]
    have hlen : m + (⟨GateOp.or, [acc, x]⟩ :: (chainOr m xs (m + 1)).1).length =
        m + 1 + (chainOr m xs (m + 1)).1.length := by simp; omega
    rw [hlen]

private lemma chainOr_props {n : ℕ} :
    ∀ (us : List ℕ) (acc m : ℕ),
      acc < m → (∀ u ∈ us, u < m) →
      let r := chainOr acc us m
      r.1.length = us.length ∧ OR2Good m r.1 ∧ r.2 < m + r.1.length ∧
      ∀ (s : List (Finset (Fin (2 * n)))),
        s.length = m →
        (suppFrom r.1 s).getD r.2 ∅ = s.getD acc ∅ ∪ unionSupp s us := by
  intro us
  induction us with
  | nil =>
    intro acc m hacc _
    dsimp only [chainOr]
    exact ⟨rfl, or2Good_nil m, by simpa using hacc, fun s _ => by simp [suppFrom, unionSupp_nil]⟩
  | cons u us ih =>
    intro acc m hacc hus
    dsimp only [chainOr]
    have hu : u < m := hus u List.mem_cons_self
    have hus' : ∀ v ∈ us, v < m + 1 := fun v hv => lt_trans (hus v (List.mem_cons_of_mem u hv)) (by omega)
    have hr := ih m (m + 1) (by omega) hus'
    set r := chainOr m us (m + 1)
    have hsp : (⟨GateOp.or, [acc, u]⟩ :: r.1) = [⟨GateOp.or, [acc, u]⟩] ++ r.1 := rfl
    have hgood : OR2Good m (⟨GateOp.or, [acc, u]⟩ :: r.1) := by
      rw [hsp]; exact or2Good_append (or2Good_single hacc hu) (by simpa using hr.2.1)
    refine ⟨by simp [hr.1], hgood, by simp; have := hr.2.2.1; omega, fun s hs => ?_⟩
    rw [hsp, suppFrom_append]
    set s1 := suppFrom [⟨GateOp.or, [acc, u]⟩] s
    have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
    have h2 := hr.2.2.2 s1 hs1_len
    rw [h2]
    have hm_eq : s1.getD m ∅ = s.getD acc ∅ ∪ s.getD u ∅ := by
      dsimp only [s1]; rw [← hs, getD_suppFrom_or2]
    have hcongr : unionSupp s1 us = unionSupp s us :=
      unionSupp_congr s1 s us (fun v hv => getD_suppFrom_lt [⟨GateOp.or, [acc, u]⟩] s v
        (by rw [hs]; exact hus v (List.mem_cons_of_mem u hv)))
    rw [hm_eq, hcongr, unionSupp_cons, Finset.union_assoc]

private lemma chainOr_level_append_single (H acc y m : ℕ) (xs : List ℕ) (lv : List ℕ)
    (hlv : lv.length = m) (hy : y < m)
    (h1_all : AllLvLe H (levelFrom (chainOr acc xs m).1 lv))
    (h1_lv : (levelFrom (chainOr acc xs m).1 lv).getD (chainOr acc xs m).2 0 < H)
    (hy_lv : lv.getD y 0 < H) :
    let r := chainOr acc (xs ++ [y]) m
    AllLvLe H (levelFrom r.1 lv) ∧
    (levelFrom r.1 lv).getD r.2 0 =
      max ((levelFrom (chainOr acc xs m).1 lv).getD (chainOr acc xs m).2 0) (lv.getD y 0) + 1 := by
  dsimp only
  rw [chainOr_append]
  dsimp only
  set r1 := chainOr acc xs m
  have hr2 : chainOr r1.2 [y] (m + r1.1.length) = ([⟨GateOp.or, [r1.2, y]⟩], m + r1.1.length) := rfl
  rw [hr2, levelFrom_append]
  set lv1 := levelFrom r1.1 lv
  have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
  have hy_lv1 : lv1.getD y 0 = lv.getD y 0 := getD_levelFrom_lt r1.1 lv y (by rw [hlv]; exact hy)
  refine ⟨allLvLe_or2 h1_all h1_lv (by rw [hy_lv1]; exact hy_lv), ?_⟩
  rw [← hlv1_len, getD_levelFrom_or2, hy_lv1]

private def buildBinTree : ℕ → List ℕ → ℕ → List Gate × ℕ × List (List ℕ)
  | 0, ws, _ => ([], ws.getD 0 0, [[]])
  | d + 1, ws, m =>
    if ws.length ≤ 1 then ([], ws.getD 0 0, [[]])
    else
      let half := ws.length / 2
      let l1 := ws.take half
      let l2 := ws.drop half
      let r1 := buildBinTree d l1 m
      let m1 := m + r1.1.length
      let r2 := buildBinTree d l2 m1
      let m2 := m1 + r2.1.length
      (r1.1 ++ r2.1 ++ [⟨GateOp.or, [r1.2.1, r2.2.1]⟩], m2,
        r1.2.2.map (fun s => s ++ [r2.2.1]) ++ r2.2.2.map (fun s => s ++ [r1.2.1]))

private def SibOk (H base d : ℕ) (lv : List ℕ) (sib : List ℕ) (m : ℕ) : Prop :=
  sib.length ≤ d ∧ (∀ u ∈ sib, u < m) ∧
  (∀ (acc : ℕ) (lv' : List ℕ), lv'.length ≥ m → AllLvLe H lv' →
    (∀ u < m, lv'.getD u 0 = lv.getD u 0) →
    acc < lv'.length → lv'.getD acc 0 ≤ base →
    AllLvLe H (levelFrom (chainOr acc sib lv'.length).1 lv') ∧
    (levelFrom (chainOr acc sib lv'.length).1 lv').getD (chainOr acc sib lv'.length).2 0 ≤ base + d) ∧
  (∀ (u : ℕ) (us : List ℕ), sib = u :: us →
    ∀ (lv' : List ℕ), lv'.length ≥ m → AllLvLe H lv' →
    (∀ v < m, lv'.getD v 0 = lv.getD v 0) →
    AllLvLe H (levelFrom (chainOr u us lv'.length).1 lv') ∧
    (levelFrom (chainOr u us lv'.length).1 lv').getD (chainOr u us lv'.length).2 0 ≤ base + d)

private lemma sibOk_append_root {H base d : ℕ} {lv : List ℕ} {sib : List ℕ} {m m2 root : ℕ}
    (hsib : SibOk H base d lv sib m) (hm : m ≤ m2) (hroot : root < m2)
    (hbd : base + d < H)
    (lv2 : List ℕ) (hlv2_agree : ∀ u < m, lv2.getD u 0 = lv.getD u 0)
    (hroot_lv : lv2.getD root 0 ≤ base + d) :
    SibOk H base (d + 1) lv2 (sib ++ [root]) m2 := by
  refine ⟨by simp; have := hsib.1; omega, ?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with h1 | rfl
    · exact lt_of_lt_of_le (hsib.2.1 u h1) hm
    · exact hroot
  · intro acc lv' hlen hAll hagree hacc hacc_lv
    have hagree1 : ∀ u < m, lv'.getD u 0 = lv.getD u 0 := fun u hu => by
      rw [hagree u (lt_of_lt_of_le hu hm), hlv2_agree u hu]
    have h1 := hsib.2.2.1 acc lv' (le_trans hm hlen) hAll hagree1 hacc hacc_lv
    have hroot_lv' : lv'.getD root 0 ≤ base + d := by rw [hagree root hroot]; exact hroot_lv
    have hstep := chainOr_level_append_single H acc root lv'.length sib lv' rfl
      (lt_of_lt_of_le hroot hlen) h1.1 (by omega) (by omega)
    exact ⟨hstep.1, by rw [hstep.2]; omega⟩
  · intro u us heq lv' hlen hAll hagree
    cases hs : sib with
    | nil =>
      rw [hs] at heq
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      dsimp only [chainOr]
      refine ⟨hAll, ?_⟩
      simp only [levelFrom, List.foldl_nil]
      rw [hagree root hroot]; omega
    | cons u0 us0 =>
      rw [hs] at heq
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hagree1 : ∀ v < m, lv'.getD v 0 = lv.getD v 0 := fun v hv => by
        rw [hagree v (lt_of_lt_of_le hv hm), hlv2_agree v hv]
      have h1 := hsib.2.2.2 u0 us0 hs lv' (le_trans hm hlen) hAll hagree1
      have hroot_lv' : lv'.getD root 0 ≤ base + d := by rw [hagree root hroot]; exact hroot_lv
      have hstep := chainOr_level_append_single H u0 root lv'.length us0 lv' rfl
        (lt_of_lt_of_le hroot hlen) h1.1 (by omega) (by omega)
      exact ⟨hstep.1, by rw [hstep.2]; omega⟩

private lemma buildBinTree_props {n : ℕ} (H base : ℕ) :
    ∀ (d : ℕ) (ws : List ℕ) (m : ℕ),
      base + d ≤ H → 1 ≤ ws.length → ws.length ≤ 2 ^ d → (∀ u ∈ ws, u < m) →
      let r := buildBinTree d ws m
      r.1.length = ws.length - 1 ∧
      OR2Good m r.1 ∧
      r.2.1 < m + r.1.length ∧
      r.2.2.length = ws.length ∧
      (∀ idx < ws.length, 2 ≤ ws.length → r.2.2.getD idx [] ≠ []) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv → (∀ u ∈ ws, lv.getD u 0 ≤ base) →
        AllLvLe H (levelFrom r.1 lv) ∧
        (levelFrom r.1 lv).getD r.2.1 0 ≤ base + d ∧
        (suppFrom r.1 s).getD r.2.1 ∅ = unionSupp s ws ∧
        ∀ idx < ws.length,
          let sib := r.2.2.getD idx []
          SibOk H base d (levelFrom r.1 lv) sib (m + r.1.length) ∧
          unionSupp (suppFrom r.1 s) sib = unionSupp s (ws.eraseIdx idx) := by
  intro d
  induction d with
  | zero =>
    intro ws m hH h1 hle hlt
    have hlen1 : ws.length = 1 := by simp at hle; omega
    obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
      cases ws with
      | nil => simp at hlen1
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at hlen1
    dsimp only [buildBinTree]
    refine ⟨rfl, or2Good_nil m, by simpa using hlt u List.mem_cons_self, rfl,
      fun idx _ h2 => by simp at h2, fun s lv _ _ hAll hlv0 => ?_⟩
    refine ⟨hAll, ?_, ?_, fun idx hidx => ?_⟩
    · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
      have := hlv0 u List.mem_cons_self; omega
    · simp [suppFrom, unionSupp_cons, unionSupp_nil]
    · have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      refine ⟨⟨by simp, fun v hv => by simp at hv, ?_, fun a as h => by simp at h⟩, ?_⟩
      · intro acc lv' _ hAll' _ _ hacc_lv
        exact ⟨hAll', by simp only [List.getD_cons_zero, chainOr, levelFrom, List.foldl_nil]; omega⟩
      · simp [unionSupp_nil]
  | succ d ih =>
    intro ws m hH h1 hle hlt
    dsimp only [buildBinTree]
    by_cases hle1 : ws.length ≤ 1
    · rw [if_pos hle1]
      have hlen1 : ws.length = 1 := by omega
      obtain ⟨u, rfl⟩ : ∃ u, ws = [u] := by
        cases ws with
        | nil => simp at hlen1
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlen1
      refine ⟨rfl, or2Good_nil m, by simpa using hlt u List.mem_cons_self, rfl,
        fun idx _ h2 => by simp at h2, fun s lv _ _ hAll hlv0 => ?_⟩
      refine ⟨hAll, ?_, ?_, fun idx hidx => ?_⟩
      · simp only [levelFrom, List.foldl_nil, List.getD_cons_zero]
        have := hlv0 u List.mem_cons_self; omega
      · simp [suppFrom, unionSupp_cons, unionSupp_nil]
      · have hidx0 : idx = 0 := by simp at hidx; omega
        subst hidx0
        refine ⟨⟨by simp, fun v hv => by simp at hv, ?_, fun a as h => by simp at h⟩, ?_⟩
        · intro acc lv' _ hAll' _ _ hacc_lv
          exact ⟨hAll', by simp only [List.getD_cons_zero, chainOr, levelFrom, List.foldl_nil]; omega⟩
        · simp [unionSupp_nil]
    · rw [if_neg hle1]
      set half := ws.length / 2
      set l1 := ws.take half
      set l2 := ws.drop half
      have hl1_len : l1.length = half := by dsimp only [l1]; rw [List.length_take]; omega
      have hl2_len : l2.length = ws.length - half := by dsimp only [l2]; rw [List.length_drop]
      have hp2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hl1_pos : 1 ≤ l1.length := by omega
      have hl1_le : l1.length ≤ 2 ^ d := by omega
      have hl2_pos : 1 ≤ l2.length := by omega
      have hl2_le : l2.length ≤ 2 ^ d := by omega
      have hl1_lt : ∀ u ∈ l1, u < m := fun u hu => hlt u (List.mem_of_mem_take hu)
      have hl2_lt : ∀ u ∈ l2, u < m := fun u hu => hlt u (List.mem_of_mem_drop hu)
      have h1r := ih l1 m (by omega) hl1_pos hl1_le hl1_lt
      set r1 := buildBinTree d l1 m
      set m1 := m + r1.1.length
      have hl2_lt1 : ∀ u ∈ l2, u < m1 := fun u hu => by have := hl2_lt u hu; omega
      have h2r := ih l2 m1 (by omega) hl2_pos hl2_le hl2_lt1
      set r2 := buildBinTree d l2 m1
      set m2 := m1 + r2.1.length
      set gs := r1.1 ++ r2.1 ++ [(⟨GateOp.or, [r1.2.1, r2.2.1]⟩ : Gate)]
      set sibs := r1.2.2.map (fun s => s ++ [r2.2.1]) ++ r2.2.2.map (fun s => s ++ [r1.2.1])
      have hgs_len : gs.length = ws.length - 1 := by
        dsimp only [gs]; simp [h1r.1, h2r.1]; omega
      have hgood : OR2Good m gs := by
        dsimp only [gs]
        apply or2Good_append (or2Good_append h1r.2.1 h2r.2.1)
        apply or2Good_single
        · rw [List.length_append]; have := h1r.2.2.1; omega
        · rw [List.length_append]; have := h2r.2.2.1; omega
      have hm2_lt : m2 < m + gs.length := by
        dsimp only [gs, m2, m1]; simp; omega
      have hsibs_len : sibs.length = ws.length := by
        dsimp only [sibs]; simp [h1r.2.2.2.1, h2r.2.2.2.1]; omega
      have hsibs_ne : ∀ idx < ws.length, 2 ≤ ws.length → sibs.getD idx [] ≠ [] := by
        intro idx hidx _
        dsimp only [sibs]
        by_cases hlt1 : idx < l1.length
        · have hidx1 : idx < (r1.2.2.map (fun s => s ++ [r2.2.1])).length := by simp [h1r.2.2.2.1, hlt1]
          rw [getD_append_left _ _ _ _ hidx1, getD_map_of_lt _ _ _ [] [] (by rw [h1r.2.2.2.1]; exact hlt1)]
          simp
        · have hge1 : (r1.2.2.map (fun s => s ++ [r2.2.1])).length ≤ idx := by simp [h1r.2.2.2.1]; omega
          rw [getD_append_right _ _ _ _ hge1,
            getD_map_of_lt _ _ _ [] [] (by simp [h1r.2.2.2.1, h2r.2.2.2.1]; omega)]
          simp
      refine ⟨hgs_len, hgood, hm2_lt, hsibs_len, hsibs_ne, fun s lv hs hlv hAll hlv0 => ?_⟩
      have h1s := h1r.2.2.2.2.2 s lv hs hlv hAll (fun u hu => hlv0 u (List.mem_of_mem_take hu))
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
      have hl2_lv : ∀ u ∈ l2, lv1.getD u 0 ≤ base := fun u hu => by
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact hl2_lt u hu)]
        exact hlv0 u (List.mem_of_mem_drop hu)
      have h2s := h2r.2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1s.1 hl2_lv
      set s2 := suppFrom r2.1 s1
      set lv2 := levelFrom r2.1 lv1
      have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs1_len]
      have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv1_len]
      have hr1_lv : lv2.getD r1.2.1 0 ≤ base + d := by
        rw [getD_levelFrom_lt r2.1 lv1 r1.2.1 (by rw [hlv1_len]; exact h1r.2.2.1)]
        exact h1s.2.1
      have hr2_lv : lv2.getD r2.2.1 0 ≤ base + d := h2s.2.1
      set s3 := suppFrom gs s
      set lv3 := levelFrom gs lv
      have hs3_eq : s3 = suppFrom [⟨GateOp.or, [r1.2.1, r2.2.1]⟩] s2 := by
        dsimp only [s3, gs, s2, s1]; rw [suppFrom_append, suppFrom_append]
      have hlv3_eq : lv3 = levelFrom [⟨GateOp.or, [r1.2.1, r2.2.1]⟩] lv2 := by
        dsimp only [lv3, gs, lv2, lv1]; rw [levelFrom_append, levelFrom_append]
      have hAll3 : AllLvLe H lv3 := by
        rw [hlv3_eq]; exact allLvLe_or2 h2s.1 (by omega) (by omega)
      have hm2_lv : lv3.getD m2 0 ≤ base + (d + 1) := by
        rw [hlv3_eq, ← hlv2_len, getD_levelFrom_or2]; omega
      have hs1r : s2.getD r1.2.1 ∅ = unionSupp s l1 := by
        rw [getD_suppFrom_lt r2.1 s1 r1.2.1 (by rw [hs1_len]; exact h1r.2.2.1)]
        exact h1s.2.2.1
      have hs2r : s2.getD r2.2.1 ∅ = unionSupp s l2 := by
        rw [h2s.2.2.1]
        exact unionSupp_congr s1 s l2 (fun u hu =>
          getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u hu))
      have hm2_supp : s3.getD m2 ∅ = unionSupp s ws := by
        rw [hs3_eq, ← hs2_len, getD_suppFrom_or2, hs1r, hs2r, ← unionSupp_append, List.take_append_drop]
      have hlv3_m2 : ∀ u < m2, lv3.getD u 0 = lv2.getD u 0 := fun u hu => by
        rw [hlv3_eq, getD_levelFrom_lt _ _ _ (by rw [hlv2_len]; exact hu)]
      have hlv3_m1 : ∀ u < m1, lv3.getD u 0 = lv1.getD u 0 := fun u hu => by
        rw [hlv3_m2 u (by omega), getD_levelFrom_lt r2.1 lv1 u (by rw [hlv1_len]; exact hu)]
      have hs3_m2 : ∀ u < m2, s3.getD u ∅ = s2.getD u ∅ := fun u hu => by
        rw [hs3_eq, getD_suppFrom_lt _ _ _ (by rw [hs2_len]; exact hu)]
      have hs3_m1 : ∀ u < m1, s3.getD u ∅ = s1.getD u ∅ := fun u hu => by
        rw [hs3_m2 u (by omega), getD_suppFrom_lt r2.1 s1 u (by rw [hs1_len]; exact hu)]
      refine ⟨hAll3, hm2_lv, hm2_supp, fun idx hidx => ?_⟩
      by_cases hlt1 : idx < l1.length
      · have hsib_eq : sibs.getD idx [] = r1.2.2.getD idx [] ++ [r2.2.1] := by
          dsimp only [sibs]
          rw [getD_append_left _ _ _ _ (by simp [h1r.2.2.2.1, hlt1]),
            getD_map_of_lt _ _ _ [] [] (by rw [h1r.2.2.2.1]; exact hlt1)]
        dsimp only
        rw [hsib_eq]
        have h1idx := h1s.2.2.2 idx hlt1
        constructor
        · exact sibOk_append_root h1idx.1 (by dsimp only [gs, m1]; simp only [List.length_append, List.length_singleton]; omega)
            (by dsimp only [gs, m2, m1]; simp only [List.length_append, List.length_singleton]; have := h2r.2.2.1; omega)
            (by omega) lv3 hlv3_m1 (by rw [hlv3_m2 r2.2.1 h2r.2.2.1]; exact hr2_lv)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty]
          have hc1 : unionSupp s3 (r1.2.2.getD idx []) = unionSupp s1 (r1.2.2.getD idx []) :=
            unionSupp_congr s3 s1 _ (fun u hu => hs3_m1 u (h1idx.1.2.1 u hu))
          rw [hc1, h1idx.2, hs3_m2 r2.2.1 h2r.2.2.1, hs2r, ← unionSupp_append]
          have her : ws.eraseIdx idx = l1.eraseIdx idx ++ l2 := by
            conv_lhs => rw [← List.take_append_drop half ws]
            exact List.eraseIdx_append_of_lt_length hlt1 l2
          rw [her]
      · have hge1 : l1.length ≤ idx := Nat.le_of_not_lt hlt1
        have hidx2 : idx - l1.length < l2.length := by omega
        have hsib_eq : sibs.getD idx [] = r2.2.2.getD (idx - l1.length) [] ++ [r1.2.1] := by
          dsimp only [sibs]
          rw [getD_append_right _ _ _ _ (by simp [h1r.2.2.2.1]; omega)]
          have hsub : idx - (r1.2.2.map (fun s => s ++ [r2.2.1])).length = idx - l1.length := by
            simp [h1r.2.2.2.1]
          rw [hsub, getD_map_of_lt _ _ _ [] [] (by rw [h2r.2.2.2.1]; exact hidx2)]
        dsimp only
        rw [hsib_eq]
        have h2idx := h2s.2.2.2 (idx - l1.length) hidx2
        constructor
        · exact sibOk_append_root h2idx.1 (by dsimp only [gs, m2, m1]; simp; omega)
            (by dsimp only [gs, m2, m1]; simp; have := h1r.2.2.1; omega)
            (by omega) lv3 hlv3_m2 (by rw [hlv3_m2 r1.2.1 (by have := h1r.2.2.1; omega)]; exact hr1_lv)
        · rw [unionSupp_append, unionSupp_cons, unionSupp_nil, Finset.union_empty]
          have hc2 : unionSupp s3 (r2.2.2.getD (idx - l1.length) []) =
              unionSupp s2 (r2.2.2.getD (idx - l1.length) []) :=
            unionSupp_congr s3 s2 _ (fun u hu => hs3_m2 u (h2idx.1.2.1 u hu))
          have hcl2 : unionSupp s1 (l2.eraseIdx (idx - l1.length)) =
              unionSupp s (l2.eraseIdx (idx - l1.length)) :=
            unionSupp_congr s1 s _ (fun u hu =>
              getD_suppFrom_lt r1.1 s u (by rw [hs]; exact hl2_lt u (List.mem_of_mem_eraseIdx hu)))
          rw [hc2, h2idx.2, hcl2, hs3_m2 r1.2.1 (by have := h1r.2.2.1; omega), hs1r,
            Finset.union_comm, ← unionSupp_append]
          have her : ws.eraseIdx idx = l1 ++ l2.eraseIdx (idx - l1.length) := by
            conv_lhs => rw [← List.take_append_drop half ws]
            exact List.eraseIdx_append_of_length_le hge1 l2
          rw [her]

private def buildChainList : List (ℕ × List ℕ) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | (acc, sib) :: rest, m =>
    let r1 := chainOr acc sib m
    let r2 := buildChainList rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma buildChainList_props {n : ℕ} (H base d : ℕ) (m0 : ℕ) (lv0 : List ℕ) :
    ∀ (tasks : List (ℕ × List ℕ)) (m : ℕ),
      m0 ≤ m →
      (∀ p ∈ tasks, p.1 < m0 ∧ SibOk H base d lv0 p.2 m0) →
      let r := buildChainList tasks m
      r.1.length = (tasks.map (fun p => p.2.length)).sum ∧
      OR2Good m r.1 ∧
      r.2.length = tasks.length ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ u < m0, lv.getD u 0 = lv0.getD u 0) →
        (∀ p ∈ tasks, lv.getD p.1 0 ≤ base) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ idx < tasks.length,
          (levelFrom r.1 lv).getD (r.2.getD idx 0) 0 ≤ base + d ∧
          (suppFrom r.1 s).getD (r.2.getD idx 0) ∅ =
            s.getD (tasks.getD idx (0, [])).1 ∅ ∪ unionSupp s (tasks.getD idx (0, [])).2 := by
  intro tasks
  induction tasks with
  | nil =>
    intro m _ _
    dsimp only [buildChainList]
    exact ⟨rfl, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons p rest ih =>
    intro m hm htasks
    dsimp only [buildChainList]
    have hp := htasks p List.mem_cons_self
    have hr1 := chainOr_props (n := n) p.2 p.1 m (lt_of_lt_of_le hp.1 hm)
      (fun u hu => lt_of_lt_of_le (hp.2.2.1 u hu) hm)
    set r1 := chainOr p.1 p.2 m
    have hr2 := ih (m + r1.1.length) (by omega) (fun q hq => htasks q (List.mem_cons_of_mem p hq))
    set r2 := buildChainList rest (m + r1.1.length)
    refine ⟨by simp [hr1.1, hr2.1], or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
      fun s lv hs hlv hAll hagree hacc_lv => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [List.length_append]; have := hr1.2.2.1; omega
      · rw [List.length_append]; have := hr2.2.2.2.1 w hw'; omega
    · have h1_lv := hp.2.2.2.1 p.1 lv (by rw [hlv]; exact hm) hAll hagree
        (by rw [hlv]; exact lt_of_lt_of_le hp.1 hm) (hacc_lv p List.mem_cons_self)
      rw [hlv] at h1_lv
      have h1_s := hr1.2.2.2 s hs
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
      have hagree1 : ∀ u < m0, lv1.getD u 0 = lv0.getD u 0 := fun u hu => by
        rw [getD_levelFrom_lt r1.1 lv u (by rw [hlv]; exact lt_of_lt_of_le hu hm), hagree u hu]
      have hacc1 : ∀ q ∈ rest, lv1.getD q.1 0 ≤ base := fun q hq => by
        have hq0 := (htasks q (List.mem_cons_of_mem p hq)).1
        rw [getD_levelFrom_lt r1.1 lv q.1 (by rw [hlv]; exact lt_of_lt_of_le hq0 hm)]
        exact hacc_lv q (List.mem_cons_of_mem p hq)
      have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1_lv.1 hagree1 hacc1
      rw [levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        constructor
        · rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact hr1.2.2.1)]
          exact h1_lv.2
        · rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.2.1)]
          exact h1_s
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hidx; omega
        have h2k := h2.2 k hk
        refine ⟨h2k.1, ?_⟩
        rw [h2k.2]
        have hq := htasks (rest.getD k (0, [])) (List.mem_cons_of_mem p (getD_mem_of_lt rest k (0, []) hk))
        have hacc_s : s1.getD (rest.getD k (0, [])).1 ∅ = s.getD (rest.getD k (0, [])).1 ∅ :=
          getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact lt_of_lt_of_le hq.1 hm)
        have hsib_s : unionSupp s1 (rest.getD k (0, [])).2 = unionSupp s (rest.getD k (0, [])).2 :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (hq.2.2.1 u hu) hm))
        rw [hacc_s, hsib_s]

private def buildChainListHead : List (List ℕ) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | [] :: rest, m =>
    let r2 := buildChainListHead rest m
    (r2.1, 0 :: r2.2)
  | (u :: us) :: rest, m =>
    let r1 := chainOr u us m
    let r2 := buildChainListHead rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma buildChainListHead_props {n : ℕ} (H base d : ℕ) (m0 : ℕ) (lv0 : List ℕ) :
    ∀ (sibs : List (List ℕ)) (m : ℕ),
      m0 ≤ m →
      (∀ sib ∈ sibs, sib ≠ [] ∧ SibOk H base d lv0 sib m0) →
      let r := buildChainListHead sibs m
      r.1.length ≤ sibs.length * d ∧
      OR2Good m r.1 ∧
      r.2.length = sibs.length ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ u < m0, lv.getD u 0 = lv0.getD u 0) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ idx < sibs.length,
          (levelFrom r.1 lv).getD (r.2.getD idx 0) 0 ≤ base + d ∧
          (suppFrom r.1 s).getD (r.2.getD idx 0) ∅ = unionSupp s (sibs.getD idx []) := by
  intro sibs
  induction sibs with
  | nil =>
    intro m _ _
    dsimp only [buildChainListHead]
    exact ⟨by simp, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons sib rest ih =>
    intro m hm hsibs
    have hhead := hsibs sib List.mem_cons_self
    cases sib with
    | nil => exact absurd rfl hhead.1
    | cons u us =>
      dsimp only [buildChainListHead]
      have hu_lt : u < m := lt_of_lt_of_le (hhead.2.2.1 u List.mem_cons_self) hm
      have hus_lt : ∀ v ∈ us, v < m := fun v hv =>
        lt_of_lt_of_le (hhead.2.2.1 v (List.mem_cons_of_mem u hv)) hm
      have hr1 := chainOr_props (n := n) us u m hu_lt hus_lt
      set r1 := chainOr u us m
      have hr2 := ih (m + r1.1.length) (by omega)
        (fun x hx => hsibs x (List.mem_cons_of_mem _ hx))
      set r2 := buildChainListHead rest (m + r1.1.length)
      have hlen_le : (r1.1 ++ r2.1).length ≤ (rest.length + 1) * d := by
        rw [List.length_append, hr1.1]
        have hd1 : us.length + 1 ≤ d := hhead.2.1
        have h2 := hr2.1
        nlinarith
      refine ⟨hlen_le, or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
        fun s lv hs hlv hAll hagree => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [List.length_append]; have := hr1.2.2.1; omega
        · rw [List.length_append]; have := hr2.2.2.2.1 w hw'; omega
      · have h1_lv := hhead.2.2.2.2 u us rfl lv (by rw [hlv]; exact hm) hAll hagree
        rw [hlv] at h1_lv
        have h1_s := hr1.2.2.2 s hs
        set s1 := suppFrom r1.1 s
        set lv1 := levelFrom r1.1 lv
        have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
        have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
        have hagree1 : ∀ v < m0, lv1.getD v 0 = lv0.getD v 0 := fun v hv => by
          rw [getD_levelFrom_lt r1.1 lv v (by rw [hlv]; exact lt_of_lt_of_le hv hm), hagree v hv]
        have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1_lv.1 hagree1
        rw [levelFrom_append, suppFrom_append]
        refine ⟨h2.1, fun idx hidx => ?_⟩
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          constructor
          · rw [getD_levelFrom_lt r2.1 lv1 r1.2 (by rw [hlv1_len]; exact hr1.2.2.1)]
            exact h1_lv.2
          · rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.2.1), h1_s, unionSupp_cons]
        | succ k =>
          simp only [List.getD_cons_succ]
          have hk : k < rest.length := by simp at hidx; omega
          have h2k := h2.2 k hk
          refine ⟨h2k.1, ?_⟩
          rw [h2k.2]
          have hq := hsibs (rest.getD k []) (List.mem_cons_of_mem _ (getD_mem_of_lt rest k [] hk))
          exact unionSupp_congr s1 s _ (fun v hv =>
            getD_suppFrom_lt r1.1 s v (by rw [hs]; exact lt_of_lt_of_le (hq.2.2.1 v hv) hm))

private lemma unionSupp_evenWires_erase {n : ℕ} (s : List (Finset (Fin (2 * n))))
    (hs : ∀ (w : ℕ) (hw : w < 2 * n), s.getD w ∅ = {⟨w, hw⟩})
    (i : Fin n) :
    s.getD (2 * i.val + 1) ∅ ∪
      unionSupp s ((List.ofFn (fun j : Fin n => 2 * j.val)).eraseIdx i.val) =
    targetSet i Finset.univ := by
  have hodd : s.getD (2 * i.val + 1) ∅ = {oddWire i} := hs (2 * i.val + 1) (by have := i.isLt; omega)
  have hmem_erase : ∀ l : List (Fin n),
      unionSupp s (l.map (fun j => 2 * j.val)) =
        l.toFinset.image (fun j => (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (2 * n))) := by
    intro l; induction l with
    | nil => simp [unionSupp_nil]
    | cons a tl ih =>
      simp only [List.map_cons, unionSupp_cons, ih, List.toFinset_cons, Finset.image_insert]
      rw [hs (2 * a.val) (by have := a.isLt; omega)]
      ext x; simp
  have hofFn : List.ofFn (fun j : Fin n => 2 * j.val) = (List.finRange n).map (fun j => 2 * j.val) := by
    apply List.ext_getElem <;> simp
  rw [hofFn, eraseIdx_map_eq, hmem_erase, hodd]
  ext l
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, List.mem_toFinset, mem_targetSet_iff,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by simp [oddWire]⟩
    · have hne : j ≠ i := by
        intro heq; subst heq
        rw [List.eraseIdx_eq_take_drop_succ, List.mem_append] at hj
        rcases hj with h1 | h2
        · rw [List.mem_iff_getElem] at h1
          obtain ⟨k, hk, hkeq⟩ := h1
          rw [List.getElem_take, List.getElem_finRange] at hkeq
          have hlt : k < j.val := by rw [List.length_take] at hk; omega
          have := congrArg Fin.val hkeq; dsimp at this; omega
        · rw [List.mem_iff_getElem] at h2
          obtain ⟨k, hk, hkeq⟩ := h2
          rw [List.getElem_drop, List.getElem_finRange] at hkeq
          have := congrArg Fin.val hkeq; dsimp at this; omega
      exact ⟨j, by simp [hne]⟩
  · rintro ⟨j, hv⟩
    by_cases hji : j = i
    · subst hji; left; apply Fin.ext; simp [oddWire] at hv ⊢; exact hv
    · right
      refine ⟨j, ?_, Fin.ext (by simp [hji] at hv; exact hv.symm)⟩
      have hne_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
      by_cases hlt : j.val < i.val
      · left; rw [List.mem_iff_getElem]
        refine ⟨j.val, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
        rw [List.getElem_take, List.getElem_finRange]
        exact Fin.ext rfl
      · right; rw [List.mem_iff_getElem]
        refine ⟨j.val - (i.val + 1), by rw [List.length_drop, List.length_finRange]; omega, ?_⟩
        rw [List.getElem_drop, List.getElem_finRange]
        exact Fin.ext (by dsimp; omega)

-- Part 3: Full-word leave-one-out circuit at depth h + 1
private lemma fullword_depth_h1 (n h : ℕ) (hn : 3 ≤ n) (hhi : n < 2 ^ (h + 1)) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size + 2 ≤ n * (h + 1) + 2 ^ (h + 1) := by
  let xs : List ℕ := List.ofFn (fun j : Fin n => 2 * j.val)
  have hxs_len : xs.length = n := List.length_ofFn
  have hxs_lt : ∀ u ∈ xs, u < 2 * n := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    have := j.isLt; omega
  have hbt := buildBinTree_props (n := n) (h + 1) 0 (h + 1) xs (2 * n) (by omega)
    (by omega) (by omega) hxs_lt
  set rB := buildBinTree (h + 1) xs (2 * n)
  set mB := 2 * n + rB.1.length
  have hB_sem := hbt.2.2.2.2.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
    (allLvLe_init n (h + 1)) (fun u hu => by simp [initLevel, List.getD, hxs_lt u hu])
  set sB := suppFrom rB.1 (initSupp n)
  set lvB := levelFrom rB.1 (initLevel n)
  have hsB_len : sB.length = mB := by rw [length_suppFrom]; simp [initSupp, mB]
  have hlvB_len : lvB.length = mB := by rw [length_levelFrom]; simp [initLevel, mB]
  let tasks : List (ℕ × List ℕ) :=
    List.ofFn (fun i : Fin n => (2 * i.val + 1, rB.2.2.getD i.val []))
  have htasks_len : tasks.length = n := List.length_ofFn
  have htasks_ok : ∀ p ∈ tasks, p.1 < mB ∧ SibOk (h + 1) 0 (h + 1) lvB p.2 mB := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
    have hi_sem := hB_sem.2.2.2 i.val (by omega)
    exact ⟨by omega, hi_sem.1⟩
  have hcl := buildChainList_props (n := n) (h + 1) 0 (h + 1) mB lvB tasks mB (le_refl mB) htasks_ok
  set rC := buildChainList tasks mB
  have hC_sem := hcl.2.2.2.2 sB lvB hsB_len hlvB_len hB_sem.1 (fun _ _ => rfl) (by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
    dsimp only [lvB]
    rw [getD_levelFrom_lt rB.1 (initLevel n) (2 * i.val + 1) (by simp [initLevel, hilt])]
    simp [initLevel, List.getD, hilt])
  let gs := rB.1 ++ rC.1
  let C : Circuit := ⟨gs, 0⟩
  have hgood : OR2Good (2 * n) gs := or2Good_append hbt.2.1 hcl.2.1
  have hAllLv : AllLvLe (h + 1) (levelFrom gs (initLevel n)) := by
    dsimp only [gs]; rw [levelFrom_append]; exact hC_sem.1
  have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C := by
    intro j hj u hu; exact (hgood j hj).2.2 u hu
  have hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hgood j hj
    have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
      simp [List.getD, List.getElem?_eq_getElem hj]
    change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
      (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
    rw [hget] at hgj
    exact ⟨hgj.1, hgj.2.1⟩
  have hwire : ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro _ i
    have hidx : i.val < tasks.length := by rw [htasks_len]; exact i.isLt
    let w := rC.2.getD i.val 0
    have hw_lt : w < 2 * n + C.size := by
      have hm := hcl.2.2.2.1 w (getD_mem_of_lt rC.2 i.val 0 (by rw [hcl.2.2.1]; exact hidx))
      change w < 2 * n + (rB.1 ++ rC.1).length
      rw [List.length_append]; dsimp only [mB] at hm; omega
    refine ⟨w, hw_lt, fun l => ?_⟩
    change (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _
    rw [wiresFrom_unit_eq_supp gs hgood l w hw_lt]
    have hsupp_w : (suppFrom gs (initSupp n)).getD w ∅ = targetSet i Finset.univ := by
      dsimp only [gs]
      rw [suppFrom_append]
      have h2 := (hC_sem.2 i.val hidx).2
      rw [h2]
      have htask_i : tasks.getD i.val (0, []) = (2 * i.val + 1, rB.2.2.getD i.val []) := by
        dsimp only [tasks]; exact getD_ofFn _ i.val (0, []) i.isLt
      rw [htask_i]
      have hodd_s : sB.getD (2 * i.val + 1) ∅ = (initSupp n).getD (2 * i.val + 1) ∅ :=
        getD_suppFrom_lt rB.1 (initSupp n) _ (by simp [initSupp]; have := i.isLt; omega)
      have hsib_s := (hB_sem.2.2.2 i.val (by omega)).2
      rw [hodd_s, hsib_s]
      exact unionSupp_evenWires_erase (initSupp n)
        (fun u hu => by dsimp only [initSupp]; exact getD_ofFn _ u ∅ hu) i
    rw [hsupp_w]
    by_cases hmem : l ∈ targetSet i Finset.univ
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i Finset.univ l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i Finset.univ l).mpr hx))]
  let level : ℕ → ℕ := fun w => (levelFrom gs (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt gs (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hAllLv (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux gs (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  have hsize : C.size + 2 ≤ n * (h + 1) + 2 ^ (h + 1) := by
    have hsum_le : (tasks.map (fun p => p.2.length)).sum ≤ n * (h + 1) := by
      have hle_each : ∀ x ∈ tasks.map (fun p => p.2.length), x ≤ h + 1 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (htasks_ok p hp).2.1
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, x ≤ h + 1) → l.sum ≤ l.length * (h + 1) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hll
          have ha := hll a List.mem_cons_self
          have htl := ihl (fun x hx => hll x (List.mem_cons_of_mem a hx))
          simp only [List.sum_cons, List.length_cons]
          nlinarith
      have h2 := h1 _ hle_each
      rw [List.length_map, htasks_len] at h2
      exact h2
    have hcs : C.size = rB.1.length + rC.1.length := List.length_append
    rw [hcs, hbt.1, hxs_len, hcl.1]
    omega
  exact ⟨C, ⟨hRB, hOR2, hwire⟩, ⟨level, hlv0, hlv_gate⟩, hsize⟩

-- =====================================================================
-- Section 10: Depth-(h + 2) Linear-Size Blocked Leave-One-Out Circuit
-- =====================================================================

private def prefAux (acc : ℕ) : List ℕ → ℕ → List Gate × List ℕ
  | [], _ => ([], [acc])
  | y :: ys, m =>
    let r := prefAux m ys (m + 1)
    (⟨GateOp.or, [acc, y]⟩ :: r.1, acc :: r.2)

private lemma prefAux_props {n : ℕ} (H : ℕ) :
    ∀ (ys : List ℕ) (acc m : ℕ),
      acc < m → (∀ u ∈ ys, u < m) → ys.length ≤ H →
      let r := prefAux acc ys m
      r.1.length = ys.length ∧
      OR2Good m r.1 ∧
      r.2.length = ys.length + 1 ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ) (base : ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        lv.getD acc 0 ≤ base → (∀ u ∈ ys, lv.getD u 0 ≤ base) →
        base + ys.length ≤ H →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ idx < ys.length + 1,
          (levelFrom r.1 lv).getD (r.2.getD idx 0) 0 ≤ base + idx ∧
          (suppFrom r.1 s).getD (r.2.getD idx 0) ∅ =
            unionSupp s ((acc :: ys).take (idx + 1)) := by
  intro ys
  induction ys with
  | nil =>
    intro acc m hacc _ _
    dsimp only [prefAux]
    refine ⟨rfl, or2Good_nil m, rfl, fun w hw => by simp at hw; subst hw; omega,
      fun s lv base _ _ hAll hacc_lv _ _ => ⟨hAll, fun idx hidx => ?_⟩⟩
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    simp [levelFrom, suppFrom, unionSupp_cons, unionSupp_nil]
    exact hacc_lv
  | cons y rest ih =>
    intro acc m hacc hys hH
    dsimp only [prefAux]
    have hy : y < m := hys y List.mem_cons_self
    have hrest : ∀ u ∈ rest, u < m + 1 := fun u hu => lt_trans (hys u (List.mem_cons_of_mem y hu)) (by omega)
    have hr := ih m (m + 1) (by omega) hrest (by simp at hH; omega)
    set r := prefAux m rest (m + 1)
    have hsp : (⟨GateOp.or, [acc, y]⟩ :: r.1) = [⟨GateOp.or, [acc, y]⟩] ++ r.1 := rfl
    have hgood : OR2Good m (⟨GateOp.or, [acc, y]⟩ :: r.1) := by
      rw [hsp]; exact or2Good_append (or2Good_single hacc hy) (by simpa using hr.2.1)
    refine ⟨by simp [hr.1], hgood, by simp [hr.2.2.1], ?_,
      fun s lv base hs hlv hAll hacc_lv hys_lv hbase => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · simp; omega
      · have := hr.2.2.2.1 w hw'; simp; omega
    · have hAll1 : AllLvLe H (levelFrom [⟨GateOp.or, [acc, y]⟩] lv) :=
        allLvLe_or2 hAll (by simp at hbase; omega) (by have := hys_lv y List.mem_cons_self; simp at hbase; omega)
      set s1 := suppFrom [⟨GateOp.or, [acc, y]⟩] s
      set lv1 := levelFrom [⟨GateOp.or, [acc, y]⟩] lv
      have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
      have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
      have hm_lv : lv1.getD m 0 ≤ base + 1 := by
        dsimp only [lv1]; rw [← hlv, getD_levelFrom_or2]
        have := hys_lv y List.mem_cons_self; omega
      have hrest_lv : ∀ u ∈ rest, lv1.getD u 0 ≤ base + 1 := fun u hu => by
        rw [getD_levelFrom_lt _ lv u (by rw [hlv]; exact hys u (List.mem_cons_of_mem y hu))]
        have := hys_lv u (List.mem_cons_of_mem y hu); omega
      have h2 := hr.2.2.2.2 s1 lv1 (base + 1) hs1_len hlv1_len hAll1 hm_lv hrest_lv (by simp at hbase; omega)
      rw [hsp, levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        constructor
        · rw [getD_levelFrom_lt r.1 lv1 acc (by rw [hlv1_len]; omega),
            getD_levelFrom_lt _ lv acc (by rw [hlv]; exact hacc)]
          omega
        · rw [getD_suppFrom_lt r.1 s1 acc (by rw [hs1_len]; omega),
            getD_suppFrom_lt _ s acc (by rw [hs]; exact hacc)]
          simp [unionSupp_cons, unionSupp_nil]
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length + 1 := by simp at hidx; omega
        have h2k := h2.2 k hk
        refine ⟨by dsimp only [lv1] at h2k; omega, ?_⟩
        rw [h2k.2]
        have htake1 : (m :: rest).take (k + 1) = m :: rest.take k := rfl
        have htake2 : (acc :: y :: rest).take (k + 2) = acc :: y :: rest.take k := rfl
        rw [htake1, htake2, unionSupp_cons, unionSupp_cons, unionSupp_cons]
        have hm_s : s1.getD m ∅ = s.getD acc ∅ ∪ s.getD y ∅ := by
          dsimp only [s1]; rw [← hs, getD_suppFrom_or2]
        have hcongr : unionSupp s1 (rest.take k) = unionSupp s (rest.take k) :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt _ s u (by rw [hs]; exact hys u (List.mem_cons_of_mem y (List.mem_of_mem_take hu))))
        rw [hm_s, hcongr, Finset.union_assoc]

private lemma unionSupp_reverse {n : ℕ} (s : List (Finset (Fin (2 * n)))) :
    ∀ l : List ℕ, unionSupp s l.reverse = unionSupp s l
  | [] => rfl
  | a :: tl => by
    simp only [List.reverse_cons, unionSupp_append, unionSupp_cons, unionSupp_nil,
      Finset.union_empty, Finset.empty_union, unionSupp_reverse s tl, Finset.union_comm]

private def emitOneFinal (outBlk : ℕ) (prefs suffs odds : List ℕ) (L idx m : ℕ) : List Gate × ℕ :=
  let oddW := odds.getD idx 0
  if L ≤ 1 then
    ([⟨GateOp.or, [outBlk, oddW]⟩], m)
  else if idx = 0 then
    ([⟨GateOp.or, [suffs.getD 1 0, oddW]⟩, ⟨GateOp.or, [outBlk, m]⟩], m + 1)
  else if idx + 1 = L then
    ([⟨GateOp.or, [prefs.getD (L - 2) 0, oddW]⟩, ⟨GateOp.or, [outBlk, m]⟩], m + 1)
  else
    ([⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩,
      ⟨GateOp.or, [m, oddW]⟩,
      ⟨GateOp.or, [outBlk, m + 1]⟩], m + 2)

private lemma emitOneFinal_props {n : ℕ} (H : ℕ) (outBlk : ℕ) (evs prefs suffs odds : List ℕ)
    (L idx m : ℕ) (hL : evs.length = L) (hLp : prefs.length = L) (hLs : suffs.length = L)
    (hLo : odds.length = L) (hidx : idx < L) (hLH : L + 1 ≤ H)
    (hout_lt : outBlk < m) (hp_lt : ∀ w ∈ prefs, w < m) (hs_lt : ∀ w ∈ suffs, w < m)
    (ho_lt : ∀ w ∈ odds, w < m) :
    let r := emitOneFinal outBlk prefs suffs odds L idx m
    r.1.length ≤ 3 ∧ OR2Good m r.1 ∧ r.2 < m + r.1.length ∧
    ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
      s.length = m → lv.length = m → AllLvLe H lv →
      lv.getD outBlk 0 + 1 ≤ H →
      (∀ t < L, lv.getD (prefs.getD t 0) 0 ≤ t ∧ s.getD (prefs.getD t 0) ∅ = unionSupp s (evs.take (t + 1))) →
      (∀ t < L, lv.getD (suffs.getD t 0) 0 ≤ L - 1 - t ∧ s.getD (suffs.getD t 0) ∅ = unionSupp s (evs.drop t)) →
      lv.getD (odds.getD idx 0) 0 = 0 →
      AllLvLe H (levelFrom r.1 lv) ∧
      (suppFrom r.1 s).getD r.2 ∅ =
        s.getD outBlk ∅ ∪ (s.getD (odds.getD idx 0) ∅ ∪ unionSupp s (evs.eraseIdx idx)) := by
  have hp_mem : ∀ t < L, prefs.getD t 0 < m := fun t ht => hp_lt _ (getD_mem_of_lt prefs t 0 (by omega))
  have hs_mem : ∀ t < L, suffs.getD t 0 < m := fun t ht => hs_lt _ (getD_mem_of_lt suffs t 0 (by omega))
  have ho_mem : odds.getD idx 0 < m := ho_lt _ (getD_mem_of_lt odds idx 0 (by omega))
  dsimp only [emitOneFinal]
  by_cases hL1 : L ≤ 1
  · rw [if_pos hL1]
    have hidx0 : idx = 0 := by omega
    refine ⟨by simp, or2Good_single hout_lt ho_mem, by simp, fun s lv hs hlv hAll hout_lv _ _ ho_lv => ?_⟩
    refine ⟨allLvLe_or2 hAll (by omega) (by omega), ?_⟩
    rw [← hs, getD_suppFrom_or2]
    have her : evs.eraseIdx idx = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [List.length_eraseIdx_of_lt (by omega)]; omega
    rw [her, unionSupp_nil, Finset.union_empty]
  · rw [if_neg hL1]
    by_cases h0 : idx = 0
    · rw [if_pos h0]
      have hsp : ([⟨GateOp.or, [suffs.getD 1 0, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m]⟩] : List Gate) =
          [⟨GateOp.or, [suffs.getD 1 0, odds.getD idx 0]⟩] ++ [⟨GateOp.or, [outBlk, m]⟩] := rfl
      have hg : OR2Good m [⟨GateOp.or, [suffs.getD 1 0, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m]⟩] := by
        rw [hsp]
        exact or2Good_append (or2Good_single (hs_mem 1 (by omega)) ho_mem)
          (by simpa using or2Good_single (m := m + 1) (by omega) (by omega))
      refine ⟨by simp, hg, by simp, fun s lv hs hlv hAll hout_lv _ hs_sem ho_lv => ?_⟩
      rw [hsp, levelFrom_append, suppFrom_append]
      set lv1 := levelFrom [⟨GateOp.or, [suffs.getD 1 0, odds.getD idx 0]⟩] lv
      set s1 := suppFrom [⟨GateOp.or, [suffs.getD 1 0, odds.getD idx 0]⟩] s
      have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
      have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
      have hAll1 : AllLvLe H lv1 := allLvLe_or2 hAll (by have := (hs_sem 1 (by omega)).1; omega) (by omega)
      have hm_lv : lv1.getD m 0 < H := by
        dsimp only [lv1]; rw [← hlv, getD_levelFrom_or2]; have := (hs_sem 1 (by omega)).1; omega
      have hout_lv1 : lv1.getD outBlk 0 < H := by
        rw [getD_levelFrom_lt _ lv outBlk (by rw [hlv]; exact hout_lt)]; omega
      refine ⟨allLvLe_or2 hAll1 hout_lv1 hm_lv, ?_⟩
      rw [← hs1_len, getD_suppFrom_or2, getD_suppFrom_lt _ s outBlk (by rw [hs]; exact hout_lt)]
      have hm_s : s1.getD m ∅ = s.getD (suffs.getD 1 0) ∅ ∪ s.getD (odds.getD idx 0) ∅ := by
        dsimp only [s1]; rw [← hs, getD_suppFrom_or2]
      rw [hm_s, (hs_sem 1 (by omega)).2, Finset.union_comm (unionSupp s (evs.drop 1))]
      have her : evs.eraseIdx idx = evs.drop 1 := by
        subst h0; cases evs with
        | nil => simp at hL; omega
        | cons _ _ => rfl
      rw [her]
    · rw [if_neg h0]
      by_cases hlast : idx + 1 = L
      · rw [if_pos hlast]
        have hsp : ([⟨GateOp.or, [prefs.getD (L - 2) 0, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m]⟩] : List Gate) =
            [⟨GateOp.or, [prefs.getD (L - 2) 0, odds.getD idx 0]⟩] ++ [⟨GateOp.or, [outBlk, m]⟩] := rfl
        have hg : OR2Good m [⟨GateOp.or, [prefs.getD (L - 2) 0, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m]⟩] := by
          rw [hsp]
          exact or2Good_append (or2Good_single (hp_mem (L - 2) (by omega)) ho_mem)
            (by simpa using or2Good_single (m := m + 1) (by omega) (by omega))
        refine ⟨by simp, hg, by simp, fun s lv hs hlv hAll hout_lv hp_sem _ ho_lv => ?_⟩
        rw [hsp, levelFrom_append, suppFrom_append]
        set lv1 := levelFrom [⟨GateOp.or, [prefs.getD (L - 2) 0, odds.getD idx 0]⟩] lv
        set s1 := suppFrom [⟨GateOp.or, [prefs.getD (L - 2) 0, odds.getD idx 0]⟩] s
        have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
        have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
        have hAll1 : AllLvLe H lv1 := allLvLe_or2 hAll (by have := (hp_sem (L - 2) (by omega)).1; omega) (by omega)
        have hm_lv : lv1.getD m 0 < H := by
          dsimp only [lv1]; rw [← hlv, getD_levelFrom_or2]; have := (hp_sem (L - 2) (by omega)).1; omega
        have hout_lv1 : lv1.getD outBlk 0 < H := by
          rw [getD_levelFrom_lt _ lv outBlk (by rw [hlv]; exact hout_lt)]; omega
        refine ⟨allLvLe_or2 hAll1 hout_lv1 hm_lv, ?_⟩
        rw [← hs1_len, getD_suppFrom_or2, getD_suppFrom_lt _ s outBlk (by rw [hs]; exact hout_lt)]
        have hm_s : s1.getD m ∅ = s.getD (prefs.getD (L - 2) 0) ∅ ∪ s.getD (odds.getD idx 0) ∅ := by
          dsimp only [s1]; rw [← hs, getD_suppFrom_or2]
        rw [hm_s, (hp_sem (L - 2) (by omega)).2, Finset.union_comm (unionSupp s (evs.take (L - 2 + 1)))]
        have her : evs.eraseIdx idx = evs.take (L - 2 + 1) := by
          rw [List.eraseIdx_eq_take_drop_succ]
          have hdrop : evs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdrop, List.append_nil]; congr 1; omega
        rw [her]
      · rw [if_neg hlast]
        have hsp : ([⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩,
            ⟨GateOp.or, [m, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m + 1]⟩] : List Gate) =
            ([⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩] ++
             [⟨GateOp.or, [m, odds.getD idx 0]⟩]) ++ [⟨GateOp.or, [outBlk, m + 1]⟩] := rfl
        have hg : OR2Good m [⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩,
            ⟨GateOp.or, [m, odds.getD idx 0]⟩, ⟨GateOp.or, [outBlk, m + 1]⟩] := by
          rw [hsp]
          apply or2Good_append
          · have hg1 : OR2Good (m + 1) [⟨GateOp.or, [m, odds.getD idx 0]⟩] :=
              or2Good_single (by omega) (by omega)
            exact or2Good_append (or2Good_single (hp_mem (idx - 1) (by omega)) (hs_mem (idx + 1) (by omega)))
              (by simpa only [List.length_singleton] using hg1)
          · have hg2 : OR2Good (m + 2) [⟨GateOp.or, [outBlk, m + 1]⟩] :=
              or2Good_single (by omega) (by omega)
            simpa only [List.length_append, List.length_singleton, add_assoc] using hg2
        refine ⟨by simp, hg, by simp, fun s lv hs hlv hAll hout_lv hp_sem hs_sem ho_lv => ?_⟩
        rw [hsp, levelFrom_append, levelFrom_append, suppFrom_append, suppFrom_append]
        set lv1 := levelFrom [⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩] lv
        set s1 := suppFrom [⟨GateOp.or, [prefs.getD (idx - 1) 0, suffs.getD (idx + 1) 0]⟩] s
        have hs1_len : s1.length = m + 1 := by rw [length_suppFrom, hs]; simp
        have hlv1_len : lv1.length = m + 1 := by rw [length_levelFrom, hlv]; simp
        have hp_l := (hp_sem (idx - 1) (by omega)).1
        have hs_l := (hs_sem (idx + 1) (by omega)).1
        have hAll1 : AllLvLe H lv1 := allLvLe_or2 hAll (by omega) (by omega)
        have hm_lv : lv1.getD m 0 ≤ L - 1 := by
          dsimp only [lv1]; rw [← hlv, getD_levelFrom_or2]; omega
        have ho_lv1 : lv1.getD (odds.getD idx 0) 0 = 0 := by
          rw [getD_levelFrom_lt _ lv _ (by rw [hlv]; exact ho_mem)]; exact ho_lv
        set lv2 := levelFrom [⟨GateOp.or, [m, odds.getD idx 0]⟩] lv1
        set s2 := suppFrom [⟨GateOp.or, [m, odds.getD idx 0]⟩] s1
        have hs2_len : s2.length = m + 2 := by rw [length_suppFrom, hs1_len]; simp
        have hlv2_len : lv2.length = m + 2 := by rw [length_levelFrom, hlv1_len]; simp
        have hAll2 : AllLvLe H lv2 := allLvLe_or2 hAll1 (by omega) (by omega)
        have hm1_lv : lv2.getD (m + 1) 0 ≤ L := by
          dsimp only [lv2]; rw [← hlv1_len, getD_levelFrom_or2]; omega
        have hout_lv2 : lv2.getD outBlk 0 < H := by
          rw [getD_levelFrom_lt _ lv1 outBlk (by rw [hlv1_len]; omega),
            getD_levelFrom_lt _ lv outBlk (by rw [hlv]; exact hout_lt)]; omega
        refine ⟨allLvLe_or2 hAll2 hout_lv2 (by omega), ?_⟩
        rw [← hs2_len, getD_suppFrom_or2]
        have hout_s : s2.getD outBlk ∅ = s.getD outBlk ∅ := by
          rw [getD_suppFrom_lt _ s1 outBlk (by rw [hs1_len]; omega),
            getD_suppFrom_lt _ s outBlk (by rw [hs]; exact hout_lt)]
        have hm1_s : s2.getD (m + 1) ∅ =
            s.getD (odds.getD idx 0) ∅ ∪ unionSupp s (evs.eraseIdx idx) := by
          dsimp only [s2]; rw [← hs1_len, getD_suppFrom_or2]
          have hm_s : s1.getD m ∅ = unionSupp s (evs.take idx) ∪ unionSupp s (evs.drop (idx + 1)) := by
            dsimp only [s1]; rw [← hs, getD_suppFrom_or2,
              (hp_sem (idx - 1) (by omega)).2, (hs_sem (idx + 1) (by omega)).2]
            have : idx - 1 + 1 = idx := by omega
            rw [this]
          rw [hm_s, getD_suppFrom_lt _ s _ (by rw [hs]; exact ho_mem),
            ← unionSupp_append, ← List.eraseIdx_eq_take_drop_succ, Finset.union_comm]
        rw [hout_s, hm1_s]

private def emitBlockFinals (outBlk : ℕ) (prefs suffs odds : List ℕ) (L : ℕ) :
    List ℕ → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | idx :: rest, m =>
    let r1 := emitOneFinal outBlk prefs suffs odds L idx m
    let r2 := emitBlockFinals outBlk prefs suffs odds L rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma emitBlockFinals_props {n : ℕ} (H : ℕ) (outBlk : ℕ) (evs prefs suffs odds : List ℕ)
    (L : ℕ) (hL : evs.length = L) (hLp : prefs.length = L) (hLs : suffs.length = L)
    (hLo : odds.length = L) (hLH : L + 1 ≤ H) (m0 : ℕ)
    (hout_lt : outBlk < m0) (he_lt : ∀ w ∈ evs, w < m0) (hp_lt : ∀ w ∈ prefs, w < m0)
    (hs_lt : ∀ w ∈ suffs, w < m0) (ho_lt : ∀ w ∈ odds, w < m0) :
    ∀ (idxs : List ℕ) (m : ℕ), m0 ≤ m → (∀ idx ∈ idxs, idx < L) →
      let r := emitBlockFinals outBlk prefs suffs odds L idxs m
      r.1.length ≤ 3 * idxs.length ∧ OR2Good m r.1 ∧ r.2.length = idxs.length ∧
      (∀ w ∈ r.2, w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        lv.getD outBlk 0 + 1 ≤ H →
        (∀ t < L, lv.getD (prefs.getD t 0) 0 ≤ t ∧ s.getD (prefs.getD t 0) ∅ = unionSupp s (evs.take (t + 1))) →
        (∀ t < L, lv.getD (suffs.getD t 0) 0 ≤ L - 1 - t ∧ s.getD (suffs.getD t 0) ∅ = unionSupp s (evs.drop t)) →
        (∀ t < L, lv.getD (odds.getD t 0) 0 = 0) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ k < idxs.length,
          (suppFrom r.1 s).getD (r.2.getD k 0) ∅ =
            s.getD outBlk ∅ ∪ (s.getD (odds.getD (idxs.getD k 0) 0) ∅ ∪ unionSupp s (evs.eraseIdx (idxs.getD k 0))) := by
  intro idxs
  induction idxs with
  | nil =>
    intro m _ _
    dsimp only [emitBlockFinals]
    exact ⟨by simp, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ _ _ _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons idx rest ih =>
    intro m hm hidxs
    dsimp only [emitBlockFinals]
    have hidx : idx < L := hidxs idx List.mem_cons_self
    have hr1 := emitOneFinal_props (n := n) H outBlk evs prefs suffs odds L idx m
      hL hLp hLs hLo hidx hLH (lt_of_lt_of_le hout_lt hm)
      (fun w hw => lt_of_lt_of_le (hp_lt w hw) hm)
      (fun w hw => lt_of_lt_of_le (hs_lt w hw) hm)
      (fun w hw => lt_of_lt_of_le (ho_lt w hw) hm)
    set r1 := emitOneFinal outBlk prefs suffs odds L idx m
    have hr2 := ih (m + r1.1.length) (by omega) (fun x hx => hidxs x (List.mem_cons_of_mem idx hx))
    set r2 := emitBlockFinals outBlk prefs suffs odds L rest (m + r1.1.length)
    refine ⟨by simp; have := hr1.1; have := hr2.1; omega,
      or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
      fun s lv hs hlv hAll hout_lv hp_sem hs_sem ho_sem => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [List.length_append]; have := hr1.2.2.1; omega
      · rw [List.length_append]; have := hr2.2.2.2.1 w hw'; omega
    · have h1 := hr1.2.2.2 s lv hs hlv hAll hout_lv hp_sem hs_sem (ho_sem idx hidx)
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
      have hout1 : lv1.getD outBlk 0 + 1 ≤ H := by
        rw [getD_levelFrom_lt r1.1 lv outBlk (by rw [hlv]; exact lt_of_lt_of_le hout_lt hm)]; exact hout_lv
      have hp1 : ∀ t < L, lv1.getD (prefs.getD t 0) 0 ≤ t ∧
          s1.getD (prefs.getD t 0) ∅ = unionSupp s1 (evs.take (t + 1)) := fun t ht => by
        have hpm : prefs.getD t 0 < m := lt_of_lt_of_le (hp_lt _ (getD_mem_of_lt prefs t 0 (by omega))) hm
        rw [getD_levelFrom_lt r1.1 lv _ (by rw [hlv]; exact hpm),
          getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact hpm)]
        have hcongr : unionSupp s1 (evs.take (t + 1)) = unionSupp s (evs.take (t + 1)) :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (he_lt u (List.mem_of_mem_take hu)) hm))
        rw [hcongr]; exact hp_sem t ht
      have hs1_sem : ∀ t < L, lv1.getD (suffs.getD t 0) 0 ≤ L - 1 - t ∧
          s1.getD (suffs.getD t 0) ∅ = unionSupp s1 (evs.drop t) := fun t ht => by
        have hsm : suffs.getD t 0 < m := lt_of_lt_of_le (hs_lt _ (getD_mem_of_lt suffs t 0 (by omega))) hm
        rw [getD_levelFrom_lt r1.1 lv _ (by rw [hlv]; exact hsm),
          getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact hsm)]
        have hcongr : unionSupp s1 (evs.drop t) = unionSupp s (evs.drop t) :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (he_lt u (List.mem_of_mem_drop hu)) hm))
        rw [hcongr]; exact hs_sem t ht
      have ho1 : ∀ t < L, lv1.getD (odds.getD t 0) 0 = 0 := fun t ht => by
        have hom : odds.getD t 0 < m := lt_of_lt_of_le (ho_lt _ (getD_mem_of_lt odds t 0 (by omega))) hm
        rw [getD_levelFrom_lt r1.1 lv _ (by rw [hlv]; exact hom)]; exact ho_sem t ht
      have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1.1 hout1 hp1 hs1_sem ho1
      rw [levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [getD_suppFrom_lt r2.1 s1 r1.2 (by rw [hs1_len]; exact hr1.2.2.1)]
        exact h1.2
      | succ k' =>
        simp only [List.getD_cons_succ]
        have hk' : k' < rest.length := by simp at hk; omega
        rw [h2.2 k' hk']
        have hout_s : s1.getD outBlk ∅ = s.getD outBlk ∅ :=
          getD_suppFrom_lt r1.1 s outBlk (by rw [hs]; exact lt_of_lt_of_le hout_lt hm)
        have hodd_s : s1.getD (odds.getD (rest.getD k' 0) 0) ∅ = s.getD (odds.getD (rest.getD k' 0) 0) ∅ := by
          have hlt := hidxs (rest.getD k' 0) (List.mem_cons_of_mem idx (getD_mem_of_lt rest k' 0 hk'))
          have hom : odds.getD (rest.getD k' 0) 0 < m :=
            lt_of_lt_of_le (ho_lt _ (getD_mem_of_lt odds _ 0 (by omega))) hm
          exact getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact hom)
        have her_s : unionSupp s1 (evs.eraseIdx (rest.getD k' 0)) = unionSupp s (evs.eraseIdx (rest.getD k' 0)) :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (he_lt u (List.mem_of_mem_eraseIdx hu)) hm))
        rw [hout_s, hodd_s, her_s]

-- Build full block stage (scan + suffix + emitBlockFinals) for one block
private def buildOneBlockFull (outBlk : ℕ) (evs odds : List ℕ) (m : ℕ) : List Gate × List ℕ :=
  match evs with
  | [] => ([], [])
  | e0 :: etl =>
    let rP := prefAux e0 etl m
    let m1 := m + rP.1.length
    let rev := (e0 :: etl).reverse
    match rev with
    | [] => (rP.1, [])
    | s0 :: stl =>
      let rS := prefAux s0 stl m1
      let m2 := m1 + rS.1.length
      let suffs := rS.2.reverse
      let rF := emitBlockFinals outBlk rP.2 suffs odds (e0 :: etl).length (List.range (e0 :: etl).length) m2
      (rP.1 ++ rS.1 ++ rF.1, rF.2)

private lemma buildOneBlockFull_props {n : ℕ} (H : ℕ) (outBlk : ℕ) (evs odds : List ℕ) (m : ℕ)
    (hne : 1 ≤ evs.length) (hLo : odds.length = evs.length) (hLH : evs.length + 1 ≤ H)
    (hout_lt : outBlk < m) (he_lt : ∀ w ∈ evs, w < m) (ho_lt : ∀ w ∈ odds, w < m) :
    let r := buildOneBlockFull outBlk evs odds m
    r.1.length ≤ 5 * evs.length ∧ OR2Good m r.1 ∧ r.2.length = evs.length ∧
    (∀ w ∈ r.2, w < m + r.1.length) ∧
    ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
      s.length = m → lv.length = m → AllLvLe H lv →
      lv.getD outBlk 0 + 1 ≤ H →
      (∀ w ∈ evs, lv.getD w 0 = 0) →
      (∀ w ∈ odds, lv.getD w 0 = 0) →
      AllLvLe H (levelFrom r.1 lv) ∧
      ∀ t < evs.length,
        (suppFrom r.1 s).getD (r.2.getD t 0) ∅ =
          s.getD outBlk ∅ ∪ (s.getD (odds.getD t 0) ∅ ∪ unionSupp s (evs.eraseIdx t)) := by
  cases evs with
  | nil => simp at hne
  | cons e0 etl =>
    dsimp only [buildOneBlockFull]
    have he0_lt : e0 < m := he_lt e0 List.mem_cons_self
    have hetl_lt : ∀ u ∈ etl, u < m := fun u hu => he_lt u (List.mem_cons_of_mem e0 hu)
    have hrP := prefAux_props (n := n) H etl e0 m he0_lt hetl_lt (by simp at hLH; omega)
    set rP := prefAux e0 etl m
    set m1 := m + rP.1.length
    cases hrev : (e0 :: etl).reverse with
    | nil =>
      have := congrArg List.length hrev; simp at this
    | cons s0 stl =>
      have hrev_len : (s0 :: stl).length = (e0 :: etl).length := by
        rw [← hrev, List.length_reverse]
      have hstl_len : stl.length = etl.length := by simp at hrev_len; omega
      have hrev_mem : ∀ u ∈ s0 :: stl, u ∈ e0 :: etl := fun u hu => by
        rw [← hrev, List.mem_reverse] at hu; exact hu
      have hs0_lt : s0 < m1 := lt_of_lt_of_le (he_lt s0 (hrev_mem s0 List.mem_cons_self)) (by omega)
      have hstl_lt : ∀ u ∈ stl, u < m1 := fun u hu =>
        lt_of_lt_of_le (he_lt u (hrev_mem u (List.mem_cons_of_mem s0 hu))) (by omega)
      have hrS := prefAux_props (n := n) H stl s0 m1 hs0_lt hstl_lt (by simp at hLH; omega)
      set rS := prefAux s0 stl m1
      set m2 := m1 + rS.1.length
      set suffs := rS.2.reverse
      set L := (e0 :: etl).length
      have hLp : rP.2.length = L := by dsimp only [L]; simp [hrP.2.2.1]
      have hLs : suffs.length = L := by dsimp only [suffs, L]; rw [List.length_reverse, hrS.2.2.1]; omega
      have hrF := emitBlockFinals_props (n := n) H outBlk (e0 :: etl) rP.2 suffs odds L rfl hLp hLs hLo hLH
        m2 (by omega) (fun w hw => lt_of_lt_of_le (he_lt w hw) (by omega))
        (fun w hw => lt_of_lt_of_le (hrP.2.2.2.1 w hw) (by omega))
        (fun w hw => by dsimp only [suffs] at hw; rw [List.mem_reverse] at hw; exact hrS.2.2.2.1 w hw)
        (fun w hw => lt_of_lt_of_le (ho_lt w hw) (by omega))
        (List.range L) m2 (le_refl m2) (fun idx hidx => List.mem_range.mp hidx)
      set rF := emitBlockFinals outBlk rP.2 suffs odds L (List.range L) m2
      have hlen_le : (rP.1 ++ rS.1 ++ rF.1).length ≤ 5 * L := by
        rw [List.length_append, List.length_append, hrP.1, hrS.1]
        have hf := hrF.1; rw [List.length_range] at hf
        dsimp only [L] at hf ⊢; simp at hf ⊢; omega
      have hgood : OR2Good m (rP.1 ++ rS.1 ++ rF.1) :=
        or2Good_append (or2Good_append hrP.2.1 hrS.2.1) (by simpa [m2, m1, add_assoc] using hrF.2.1)
      have hr2_len : rF.2.length = L := by rw [hrF.2.2.1, List.length_range]
      refine ⟨hlen_le, hgood, hr2_len, ?_, fun s lv hs hlv hAll hout_lv he_lv ho_lv => ?_⟩
      · intro w hw
        have hw1 : w < m + rP.1.length + rS.1.length + rF.1.length := by
          simpa only [m2, m1, add_assoc] using hrF.2.2.2.1 w hw
        change w < m + (rP.1 ++ rS.1 ++ rF.1).length
        rw [List.length_append, List.length_append]
        omega
      · have hP_sem := hrP.2.2.2.2 s lv 0 hs hlv hAll (by rw [he_lv e0 List.mem_cons_self])
          (fun u hu => by rw [he_lv u (List.mem_cons_of_mem e0 hu)]) (by simp at hLH; omega)
        set s1 := suppFrom rP.1 s
        set lv1 := levelFrom rP.1 lv
        have hs1_len : s1.length = m1 := by rw [length_suppFrom, hs]
        have hlv1_len : lv1.length = m1 := by rw [length_levelFrom, hlv]
        have hrev_lv1 : ∀ u ∈ s0 :: stl, lv1.getD u 0 ≤ 0 := fun u hu => by
          have hum := hrev_mem u hu
          rw [getD_levelFrom_lt rP.1 lv u (by rw [hlv]; exact he_lt u hum), he_lv u hum]
        have hS_sem := hrS.2.2.2.2 s1 lv1 0 hs1_len hlv1_len hP_sem.1
          (hrev_lv1 s0 List.mem_cons_self) (fun u hu => hrev_lv1 u (List.mem_cons_of_mem s0 hu))
          (by simp at hLH; omega)
        set s2 := suppFrom rS.1 s1
        set lv2 := levelFrom rS.1 lv1
        have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs1_len]
        have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv1_len]
        have hout2 : lv2.getD outBlk 0 + 1 ≤ H := by
          rw [getD_levelFrom_lt rS.1 lv1 outBlk (by rw [hlv1_len]; omega),
            getD_levelFrom_lt rP.1 lv outBlk (by rw [hlv]; exact hout_lt)]; exact hout_lv
        have hp2 : ∀ t < L, lv2.getD (rP.2.getD t 0) 0 ≤ t ∧
            s2.getD (rP.2.getD t 0) ∅ = unionSupp s2 ((e0 :: etl).take (t + 1)) := fun t ht => by
          have ht' : t < etl.length + 1 := by dsimp only [L] at ht; simp at ht; omega
          have hw_lt : rP.2.getD t 0 < m1 := hrP.2.2.2.1 _ (getD_mem_of_lt rP.2 t 0 (by rw [hrP.2.2.1]; exact ht'))
          rw [getD_levelFrom_lt rS.1 lv1 _ (by rw [hlv1_len]; exact hw_lt),
            getD_suppFrom_lt rS.1 s1 _ (by rw [hs1_len]; exact hw_lt)]
          have h1 := hP_sem.2 t ht'
          refine ⟨by omega, ?_⟩
          rw [h1.2]
          exact (unionSupp_congr s2 s _ (fun u hu => by
            have hum := List.mem_of_mem_take hu
            rw [getD_suppFrom_lt rS.1 s1 u (by rw [hs1_len]; exact lt_of_lt_of_le (he_lt u hum) (by omega)),
              getD_suppFrom_lt rP.1 s u (by rw [hs]; exact he_lt u hum)])).symm
        have hs2_sem : ∀ t < L, lv2.getD (suffs.getD t 0) 0 ≤ L - 1 - t ∧
            s2.getD (suffs.getD t 0) ∅ = unionSupp s2 ((e0 :: etl).drop t) := fun t ht => by
          have ht' : L - 1 - t < stl.length + 1 := by dsimp only [L] at ht ⊢; simp at ht ⊢; omega
          have hget : suffs.getD t 0 = rS.2.getD (L - 1 - t) 0 := by
            rw [getD_eq_getElem_of_lt suffs t 0 (by rw [hLs]; exact ht),
              getD_eq_getElem_of_lt rS.2 (L - 1 - t) 0 (by rw [hrS.2.2.1]; exact ht')]
            dsimp only [suffs]
            rw [List.getElem_reverse]
            congr 1; rw [hrS.2.2.1]; dsimp only [L]; simp; omega
          rw [hget]
          have h2 := hS_sem.2 (L - 1 - t) ht'
          refine ⟨by omega, ?_⟩
          rw [h2.2]
          have hcongr1 : unionSupp s1 ((s0 :: stl).take (L - 1 - t + 1)) =
              unionSupp s ((s0 :: stl).take (L - 1 - t + 1)) :=
            unionSupp_congr s1 s _ (fun u hu =>
              getD_suppFrom_lt rP.1 s u (by rw [hs]; exact he_lt u (hrev_mem u (List.mem_of_mem_take hu))))
          have hcongr2 : unionSupp s2 ((e0 :: etl).drop t) = unionSupp s ((e0 :: etl).drop t) :=
            unionSupp_congr s2 s _ (fun u hu => by
              have hum := List.mem_of_mem_drop hu
              rw [getD_suppFrom_lt rS.1 s1 u (by rw [hs1_len]; exact lt_of_lt_of_le (he_lt u hum) (by omega)),
                getD_suppFrom_lt rP.1 s u (by rw [hs]; exact he_lt u hum)])
          rw [hcongr1, hcongr2, ← hrev]
          have htake_rev : ((e0 :: etl).reverse.take (L - 1 - t + 1)) = ((e0 :: etl).drop t).reverse := by
            rw [List.reverse_drop]
            congr 1; dsimp only [L]; omega
          rw [htake_rev, unionSupp_reverse]
        have ho2 : ∀ t < L, lv2.getD (odds.getD t 0) 0 = 0 := fun t ht => by
          have hmem : odds.getD t 0 ∈ odds := getD_mem_of_lt odds t 0 (by omega)
          rw [getD_levelFrom_lt rS.1 lv1 _ (by rw [hlv1_len]; exact lt_of_lt_of_le (ho_lt _ hmem) (by omega)),
            getD_levelFrom_lt rP.1 lv _ (by rw [hlv]; exact ho_lt _ hmem), ho_lv _ hmem]
        have hF_sem := hrF.2.2.2.2 s2 lv2 hs2_len hlv2_len hS_sem.1 hout2 hp2 hs2_sem ho2
        rw [levelFrom_append, levelFrom_append, suppFrom_append, suppFrom_append]
        refine ⟨hF_sem.1, fun t ht => ?_⟩
        have hF_t := hF_sem.2 t (by rw [List.length_range]; exact ht)
        rw [getD_range_of_lt L t ht] at hF_t
        rw [hF_t]
        have hout_s : s2.getD outBlk ∅ = s.getD outBlk ∅ := by
          rw [getD_suppFrom_lt rS.1 s1 outBlk (by rw [hs1_len]; omega),
            getD_suppFrom_lt rP.1 s outBlk (by rw [hs]; exact hout_lt)]
        have hodd_s : s2.getD (odds.getD t 0) ∅ = s.getD (odds.getD t 0) ∅ := by
          have hmem : odds.getD t 0 ∈ odds := getD_mem_of_lt odds t 0 (by omega)
          rw [getD_suppFrom_lt rS.1 s1 _ (by rw [hs1_len]; exact lt_of_lt_of_le (ho_lt _ hmem) (by omega)),
            getD_suppFrom_lt rP.1 s _ (by rw [hs]; exact ho_lt _ hmem)]
        have her_s : unionSupp s2 ((e0 :: etl).eraseIdx t) = unionSupp s ((e0 :: etl).eraseIdx t) :=
          unionSupp_congr s2 s _ (fun u hu => by
            have hum := List.mem_of_mem_eraseIdx hu
            rw [getD_suppFrom_lt rS.1 s1 u (by rw [hs1_len]; exact lt_of_lt_of_le (he_lt u hum) (by omega)),
              getD_suppFrom_lt rP.1 s u (by rw [hs]; exact he_lt u hum)])
        rw [hout_s, hodd_s, her_s]

private def buildBlkTotals (r : ℕ) : List (List ℕ) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | blk :: rest, m =>
    let t1 := buildBinTree r blk m
    let t2 := buildBlkTotals r rest (m + t1.1.length)
    (t1.1 ++ t2.1, t1.2.1 :: t2.2)

private lemma buildBlkTotals_props {n : ℕ} (H r : ℕ) (hrH : r ≤ H) :
    ∀ (blks : List (List ℕ)) (m : ℕ),
      (∀ b ∈ blks, 1 ≤ b.length ∧ b.length ≤ 2 ^ r ∧ ∀ u ∈ b, u < m) →
      let res := buildBlkTotals r blks m
      res.1.length ≤ (blks.map List.length).sum ∧
      OR2Good m res.1 ∧
      res.2.length = blks.length ∧
      (∀ w ∈ res.2, w < m + res.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ b ∈ blks, ∀ u ∈ b, lv.getD u 0 = 0) →
        AllLvLe H (levelFrom res.1 lv) ∧
        ∀ idx < blks.length,
          (levelFrom res.1 lv).getD (res.2.getD idx 0) 0 ≤ r ∧
          (suppFrom res.1 s).getD (res.2.getD idx 0) ∅ = unionSupp s (blks.getD idx []) := by
  intro blks
  induction blks with
  | nil =>
    intro m _
    dsimp only [buildBlkTotals]
    exact ⟨by simp, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons blk rest ih =>
    intro m hblks
    dsimp only [buildBlkTotals]
    have hb := hblks blk List.mem_cons_self
    have ht1 := buildBinTree_props (n := n) H 0 r blk m (by omega) hb.1 hb.2.1 hb.2.2
    set t1 := buildBinTree r blk m
    have ht2 := ih (m + t1.1.length) (fun b hbr => by
      have h1 := hblks b (List.mem_cons_of_mem blk hbr)
      exact ⟨h1.1, h1.2.1, fun u hu => lt_of_lt_of_le (h1.2.2 u hu) (by omega)⟩)
    set t2 := buildBlkTotals r rest (m + t1.1.length)
    refine ⟨by simp [ht1.1]; have := ht2.1; omega,
      or2Good_append ht1.2.1 ht2.2.1, by simp [ht2.2.2.1], ?_,
      fun s lv hs hlv hAll hlv0 => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [List.length_append]; have := ht1.2.2.1; omega
      · rw [List.length_append]; have := ht2.2.2.2.1 w hw'; omega
    · have h1 := ht1.2.2.2.2.2 s lv hs hlv hAll (fun u hu => by rw [hlv0 blk List.mem_cons_self u hu])
      set s1 := suppFrom t1.1 s
      set lv1 := levelFrom t1.1 lv
      have hs1_len : s1.length = m + t1.1.length := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m + t1.1.length := by rw [length_levelFrom, hlv]
      have hrest0 : ∀ b ∈ rest, ∀ u ∈ b, lv1.getD u 0 = 0 := fun b hbr u hu => by
        have hum := (hblks b (List.mem_cons_of_mem blk hbr)).2.2 u hu
        rw [getD_levelFrom_lt t1.1 lv u (by rw [hlv]; exact hum)]
        exact hlv0 b (List.mem_cons_of_mem blk hbr) u hu
      have h2 := ht2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1.1 hrest0
      rw [levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun idx hidx => ?_⟩
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        constructor
        · rw [getD_levelFrom_lt t2.1 lv1 t1.2.1 (by rw [hlv1_len]; exact ht1.2.2.1)]
          have := h1.2.1; omega
        · rw [getD_suppFrom_lt t2.1 s1 t1.2.1 (by rw [hs1_len]; exact ht1.2.2.1)]
          exact h1.2.2.1
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hidx; omega
        have h2k := h2.2 k hk
        refine ⟨h2k.1, ?_⟩
        rw [h2k.2]
        exact unionSupp_congr s1 s _ (fun u hu =>
          getD_suppFrom_lt t1.1 s u (by rw [hs]; exact (hblks _ (List.mem_cons_of_mem blk (getD_mem_of_lt rest k [] hk))).2.2 u hu))

private def buildAllBlocksFull : List (ℕ × List ℕ × List ℕ) → ℕ → List Gate × List (List ℕ)
  | [], _ => ([], [])
  | (outBlk, evs, odds) :: rest, m =>
    let r1 := buildOneBlockFull outBlk evs odds m
    let r2 := buildAllBlocksFull rest (m + r1.1.length)
    (r1.1 ++ r2.1, r1.2 :: r2.2)

private lemma buildAllBlocksFull_props {n : ℕ} (H : ℕ) (m0 : ℕ) :
    ∀ (items : List (ℕ × List ℕ × List ℕ)) (m : ℕ),
      m0 ≤ m →
      (∀ it ∈ items, 1 ≤ it.2.1.length ∧ it.2.2.length = it.2.1.length ∧
        it.2.1.length + 1 ≤ H ∧ it.1 < m0 ∧
        (∀ w ∈ it.2.1, w < m0) ∧ (∀ w ∈ it.2.2, w < m0)) →
      let r := buildAllBlocksFull items m
      r.1.length ≤ 5 * (items.map (fun it => it.2.1.length)).sum ∧
      OR2Good m r.1 ∧
      r.2.length = items.length ∧
      (∀ b < items.length, (r.2.getD b []).length = (items.getD b (0, [], [])).2.1.length ∧
        ∀ w ∈ r.2.getD b [], w < m + r.1.length) ∧
      ∀ (s : List (Finset (Fin (2 * n)))) (lv : List ℕ),
        s.length = m → lv.length = m → AllLvLe H lv →
        (∀ it ∈ items, lv.getD it.1 0 + 1 ≤ H ∧
          (∀ w ∈ it.2.1, lv.getD w 0 = 0) ∧ (∀ w ∈ it.2.2, lv.getD w 0 = 0)) →
        AllLvLe H (levelFrom r.1 lv) ∧
        ∀ b < items.length, ∀ t < (items.getD b (0, [], [])).2.1.length,
          (suppFrom r.1 s).getD ((r.2.getD b []).getD t 0) ∅ =
            s.getD (items.getD b (0, [], [])).1 ∅ ∪
              (s.getD ((items.getD b (0, [], [])).2.2.getD t 0) ∅ ∪
                unionSupp s ((items.getD b (0, [], [])).2.1.eraseIdx t)) := by
  intro items
  induction items with
  | nil =>
    intro m _ _
    dsimp only [buildAllBlocksFull]
    exact ⟨by simp, or2Good_nil m, rfl, fun _ h => by simp at h,
      fun _ _ _ _ hAll _ => ⟨hAll, fun _ h => by simp at h⟩⟩
  | cons it rest ih =>
    intro m hm hitems
    dsimp only [buildAllBlocksFull]
    have hit := hitems it List.mem_cons_self
    have hr1 := buildOneBlockFull_props (n := n) H it.1 it.2.1 it.2.2 m
      hit.1 hit.2.1 hit.2.2.1 (lt_of_lt_of_le hit.2.2.2.1 hm)
      (fun w hw => lt_of_lt_of_le (hit.2.2.2.2.1 w hw) hm)
      (fun w hw => lt_of_lt_of_le (hit.2.2.2.2.2 w hw) hm)
    set r1 := buildOneBlockFull it.1 it.2.1 it.2.2 m
    have hr2 := ih (m + r1.1.length) (by omega)
      (fun q hq => hitems q (List.mem_cons_of_mem it hq))
    set r2 := buildAllBlocksFull rest (m + r1.1.length)
    refine ⟨by simp; have := hr1.1; have := hr2.1; omega,
      or2Good_append hr1.2.1 hr2.2.1, by simp [hr2.2.2.1], ?_,
      fun s lv hs hlv hAll hsem => ?_⟩
    · intro b hb
      cases b with
      | zero =>
        simp only [List.getD_cons_zero]
        exact ⟨hr1.2.2.1, fun w hw => by rw [List.length_append]; have := hr1.2.2.2.1 w hw; omega⟩
      | succ k =>
        simp only [List.getD_cons_succ]
        have hk : k < rest.length := by simp at hb; omega
        have h2 := hr2.2.2.2.1 k hk
        exact ⟨h2.1, fun w hw => by rw [List.length_append]; have := h2.2 w hw; omega⟩
    · have hs0 := hsem it List.mem_cons_self
      have h1 := hr1.2.2.2.2 s lv hs hlv hAll hs0.1 hs0.2.1 hs0.2.2
      set s1 := suppFrom r1.1 s
      set lv1 := levelFrom r1.1 lv
      have hs1_len : s1.length = m + r1.1.length := by rw [length_suppFrom, hs]
      have hlv1_len : lv1.length = m + r1.1.length := by rw [length_levelFrom, hlv]
      have hsem1 : ∀ q ∈ rest, lv1.getD q.1 0 + 1 ≤ H ∧
          (∀ w ∈ q.2.1, lv1.getD w 0 = 0) ∧ (∀ w ∈ q.2.2, lv1.getD w 0 = 0) := fun q hq => by
        have hqi := hitems q (List.mem_cons_of_mem it hq)
        have hqs := hsem q (List.mem_cons_of_mem it hq)
        refine ⟨?_, fun w hw => ?_, fun w hw => ?_⟩
        · rw [getD_levelFrom_lt r1.1 lv q.1 (by rw [hlv]; exact lt_of_lt_of_le hqi.2.2.2.1 hm)]; exact hqs.1
        · rw [getD_levelFrom_lt r1.1 lv w (by rw [hlv]; exact lt_of_lt_of_le (hqi.2.2.2.2.1 w hw) hm)]; exact hqs.2.1 w hw
        · rw [getD_levelFrom_lt r1.1 lv w (by rw [hlv]; exact lt_of_lt_of_le (hqi.2.2.2.2.2 w hw) hm)]; exact hqs.2.2 w hw
      have h2 := hr2.2.2.2.2 s1 lv1 hs1_len hlv1_len h1.1 hsem1
      rw [levelFrom_append, suppFrom_append]
      refine ⟨h2.1, fun b hb t ht => ?_⟩
      cases b with
      | zero =>
        simp only [List.getD_cons_zero] at ht ⊢
        have hw_lt : r1.2.getD t 0 < m + r1.1.length :=
          hr1.2.2.2.1 _ (getD_mem_of_lt r1.2 t 0 (by rw [hr1.2.2.1]; exact ht))
        rw [getD_suppFrom_lt r2.1 s1 _ (by rw [hs1_len]; exact hw_lt)]
        exact h1.2 t ht
      | succ k =>
        simp only [List.getD_cons_succ] at ht ⊢
        have hk : k < rest.length := by simp at hb; omega
        rw [h2.2 k hk t ht]
        have hqi := hitems (rest.getD k (0, [], [])) (List.mem_cons_of_mem it (getD_mem_of_lt rest k (0, [], []) hk))
        have hout_s : s1.getD (rest.getD k (0, [], [])).1 ∅ = s.getD (rest.getD k (0, [], [])).1 ∅ :=
          getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact lt_of_lt_of_le hqi.2.2.2.1 hm)
        have hodd_s : s1.getD ((rest.getD k (0, [], [])).2.2.getD t 0) ∅ =
            s.getD ((rest.getD k (0, [], [])).2.2.getD t 0) ∅ := by
          have hmem : (rest.getD k (0, [], [])).2.2.getD t 0 ∈ (rest.getD k (0, [], [])).2.2 :=
            getD_mem_of_lt _ t 0 (by rw [hqi.2.1]; exact ht)
          exact getD_suppFrom_lt r1.1 s _ (by rw [hs]; exact lt_of_lt_of_le (hqi.2.2.2.2.2 _ hmem) hm)
        have her_s : unionSupp s1 ((rest.getD k (0, [], [])).2.1.eraseIdx t) =
            unionSupp s ((rest.getD k (0, [], [])).2.1.eraseIdx t) :=
          unionSupp_congr s1 s _ (fun u hu =>
            getD_suppFrom_lt r1.1 s u (by rw [hs]; exact lt_of_lt_of_le (hqi.2.2.2.2.1 u (List.mem_of_mem_eraseIdx hu)) hm))
        rw [hout_s, hodd_s, her_s]

-- Part 4: Depth-(h + 2) linear-size full-word circuit
private lemma fullword_depth_h2 (n h : ℕ) (hh : 10 ≤ h) (hlo : 3 * 2 ^ h ≤ 2 * n) (hhi : n < 2 ^ (h + 1)) :
    ∃ C : Circuit,
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h + 2 ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
      C.size ≤ 11 * 2 ^ (h + 1) := by
  set r := Nat.log 2 h
  set B := 2 ^ r
  have hB_le_h : B ≤ h := Nat.pow_log_le_self 2 (by omega)
  have hh_lt_2B : h < 2 * B := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) h
    dsimp only [B, r]; rw [pow_succ] at this; omega
  have hr_ge3 : 3 ≤ r := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hB_ge8 : 8 ≤ B := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge3
    simpa [B] using this
  have hr_lt_h : r < h := by
    have h1 : 2 ^ r < 2 ^ h := lt_of_le_of_lt hB_le_h Nat.lt_two_pow_self
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
  have h2h_le_n : 2 ^ h ≤ n := by omega
  have hn_gt_B : B < n := lt_of_le_of_lt hB_le_h (lt_of_lt_of_le Nat.lt_two_pow_self h2h_le_n)
  set M := (n + B - 1) / B
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hM_mul_ge : n ≤ M * B := by
    have hrem := Nat.div_add_mod (n + B - 1) B
    have hmod := Nat.mod_lt (n + B - 1) (by omega : 0 < B)
    have hmul : B * M = M * B := mul_comm B M
    dsimp only [M] at hmul ⊢; omega
  have hM_le_pow : M ≤ 2 ^ (h + 1 - r) := by
    have hprod : 2 ^ (h + 1 - r) * B = 2 ^ (h + 1) := by
      dsimp only [B]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
    dsimp only [M]
    have hlt : n + B - 1 < B * (2 ^ (h + 1 - r) + 1) := by
      rw [mul_add, mul_one, mul_comm B, hprod]; omega
    have hle : (n + B - 1) / B < 2 ^ (h + 1 - r) + 1 := Nat.div_lt_of_lt_mul hlt
    omega
  have hM_B_le : M * B ≤ 2 ^ (h + 1) := by
    calc M * B ≤ 2 ^ (h + 1 - r) * 2 ^ r := Nat.mul_le_mul_right B hM_le_pow
      _ = 2 ^ (h + 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  let blkLen : ℕ → ℕ := fun b => min n ((b + 1) * B) - b * B
  let blkEvs : ℕ → List ℕ := fun b => (List.range (blkLen b)).map (fun t => 2 * (b * B + t))
  let blkOdds : ℕ → List ℕ := fun b => (List.range (blkLen b)).map (fun t => 2 * (b * B + t) + 1)
  have hblk_lt_n : ∀ b < M, b * B < n := by
    intro b hb
    by_contra hge
    push_neg at hge
    have h1 : n + B - 1 < B * (b + 1) := by rw [mul_add, mul_one, mul_comm B b]; omega
    have h2 : M < b + 1 := Nat.div_lt_of_lt_mul h1
    omega
  have hblk_pos : ∀ b < M, 1 ≤ blkLen b ∧ blkLen b ≤ B := by
    intro b hb
    have hlt := hblk_lt_n b hb
    dsimp only [blkLen]
    have hstep : (b + 1) * B = b * B + B := by ring
    omega
  have hsum_blkLen : ((List.range M).map blkLen).sum = n := by
    have haux : ∀ k : ℕ, k ≤ M → ((List.range k).map blkLen).sum = min n (k * B) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        dsimp only [blkLen]
        have hlt := hblk_lt_n k (by omega)
        have hle : k * B ≤ (k + 1) * B := by nlinarith
        omega
    rw [haux M (le_refl M), Nat.min_eq_left hM_mul_ge]
  let blks : List (List ℕ) := (List.range M).map blkEvs
  have hblks_len : blks.length = M := by simp [blks]
  have hblks_sum : (blks.map List.length).sum = n := by
    dsimp only [blks]; rw [List.map_map]
    have heq : (List.length ∘ blkEvs) = blkLen := by funext b; simp [blkEvs]
    rw [heq]; exact hsum_blkLen
  have hblks_ok : ∀ blk ∈ blks, 1 ≤ blk.length ∧ blk.length ≤ 2 ^ r ∧ ∀ u ∈ blk, u < 2 * n := by
    intro blk hblk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hblk
    have hbM := List.mem_range.mp hb
    have hbp := hblk_pos b hbM
    refine ⟨by simp [blkEvs]; exact hbp.1, by simp [blkEvs]; exact hbp.2, fun u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have htL := List.mem_range.mp ht
    dsimp only [blkLen] at htL; omega
  -- Stage 1: block totals
  have hS1 := buildBlkTotals_props (n := n) (h + 2) r (by omega) blks (2 * n) hblks_ok
  set r1 := buildBlkTotals r blks (2 * n)
  set m1 := 2 * n + r1.1.length
  have hS1_sem := hS1.2.2.2.2 (initSupp n) (initLevel n) (by simp [initSupp]) (by simp [initLevel])
    (allLvLe_init n (h + 2)) (fun blk hblk u hu => by
      simp [initLevel, List.getD, (hblks_ok blk hblk).2.2 u hu])
  set s1 := suppFrom r1.1 (initSupp n)
  set lv1 := levelFrom r1.1 (initLevel n)
  have hs1_len : s1.length = m1 := by rw [length_suppFrom]; simp [initSupp, m1]
  have hlv1_len : lv1.length = m1 := by rw [length_levelFrom]; simp [initLevel, m1]
  -- Stage 2a: binary tree on the M block totals
  have hS2a := buildBinTree_props (n := n) (h + 2) r (h + 1 - r) r1.2 m1 (by omega)
    (by rw [hS1.2.2.1, hblks_len]; omega) (by rw [hS1.2.2.1, hblks_len]; exact hM_le_pow) hS1.2.2.2.1
  set r2a := buildBinTree (h + 1 - r) r1.2 m1
  set m2a := m1 + r2a.1.length
  have hS2a_sem := hS2a.2.2.2.2.2 s1 lv1 hs1_len hlv1_len hS1_sem.1 (fun u hu => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hget : r1.2[idx]'hidx = r1.2.getD idx 0 := (getD_eq_getElem_of_lt r1.2 idx 0 hidx).symm
    rw [hget]
    exact (hS1_sem.2 idx (by rw [← hS1.2.2.1]; exact hidx)).1)
  set s2a := suppFrom r2a.1 s1
  set lv2a := levelFrom r2a.1 lv1
  have hs2a_len : s2a.length = m2a := by rw [length_suppFrom, hs1_len]
  have hlv2a_len : lv2a.length = m2a := by rw [length_levelFrom, hlv1_len]
  -- Stage 2b: OutBlock chains for each block
  have hsibs_ok : ∀ sib ∈ r2a.2.2, sib ≠ [] ∧ SibOk (h + 2) r (h + 1 - r) lv2a sib m2a := by
    intro sib hsib
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hsib
    have hidx' : idx < r1.2.length := by rw [hS2a.2.2.2.1] at hidx; exact hidx
    have hget : r2a.2.2[idx]'hidx = r2a.2.2.getD idx [] := (getD_eq_getElem_of_lt r2a.2.2 idx [] hidx).symm
    rw [hget]
    exact ⟨hS2a.2.2.2.2.1 idx hidx' (by rw [hS1.2.2.1, hblks_len]; exact hM_ge2),
      (hS2a_sem.2.2.2 idx hidx').1⟩
  have hS2b := buildChainListHead_props (n := n) (h + 2) r (h + 1 - r) m2a lv2a r2a.2.2 m2a (le_refl m2a) hsibs_ok
  set r2b := buildChainListHead r2a.2.2 m2a
  set m2 := m2a + r2b.1.length
  have hS2b_sem := hS2b.2.2.2.2 s2a lv2a hs2a_len hlv2a_len hS2a_sem.1 (fun _ _ => rfl)
  set s2 := suppFrom r2b.1 s2a
  set lv2 := levelFrom r2b.1 lv2a
  have hs2_len : s2.length = m2 := by rw [length_suppFrom, hs2a_len]
  have hlv2_len : lv2.length = m2 := by rw [length_levelFrom, hlv2a_len]
  -- Stage 3+4: per-block scan/suffix/final OR with OutBlock
  have hout_len : r2b.2.length = M := by rw [hS2b.2.2.1, hS2a.2.2.2.1, hS1.2.2.1, hblks_len]
  let items : List (ℕ × List ℕ × List ℕ) :=
    (List.range M).map (fun b => (r2b.2.getD b 0, blkEvs b, blkOdds b))
  have hitems_len : items.length = M := by simp [items]
  have hitems_ok : ∀ it ∈ items, 1 ≤ it.2.1.length ∧ it.2.2.length = it.2.1.length ∧
      it.2.1.length + 1 ≤ h + 2 ∧ it.1 < m2 ∧
      (∀ w ∈ it.2.1, w < m2) ∧ (∀ w ∈ it.2.2, w < m2) := by
    intro it hit
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hit
    have hbM := List.mem_range.mp hb
    have hbp := hblk_pos b hbM
    refine ⟨by simp [blkEvs]; exact hbp.1, by simp [blkEvs, blkOdds], by simp [blkEvs]; omega,
      hS2b.2.2.2.1 _ (getD_mem_of_lt r2b.2 b 0 (by rw [hout_len]; exact hbM)), fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have htL := List.mem_range.mp ht; dsimp only [blkLen] at htL; omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have htL := List.mem_range.mp ht; dsimp only [blkLen] at htL; omega
  have hS3 := buildAllBlocksFull_props (n := n) (h + 2) m2 items m2 (le_refl m2) hitems_ok
  set r3 := buildAllBlocksFull items m2
  have hS3_sem := hS3.2.2.2.2 s2 lv2 hs2_len hlv2_len hS2b_sem.1 (by
    intro it hit
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hit
    have hbM := List.mem_range.mp hb
    have hb_sib : b < r2a.2.2.length := by rw [hS2a.2.2.2.1, hS1.2.2.1, hblks_len]; exact hbM
    have hlv_out := (hS2b_sem.2 b hb_sib).1
    dsimp only
    refine ⟨by omega, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have htL := List.mem_range.mp ht; dsimp only [blkLen] at htL
      have hlt2n : 2 * (b * B + t) < 2 * n := by omega
      rw [getD_levelFrom_lt r2b.1 lv2a _ (by rw [hlv2a_len]; omega),
        getD_levelFrom_lt r2a.1 lv1 _ (by rw [hlv1_len]; omega),
        getD_levelFrom_lt r1.1 (initLevel n) _ (by simp [initLevel, hlt2n])]
      simp [initLevel, List.getD, hlt2n]
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have htL := List.mem_range.mp ht; dsimp only [blkLen] at htL
      have hlt2n : 2 * (b * B + t) + 1 < 2 * n := by omega
      rw [getD_levelFrom_lt r2b.1 lv2a _ (by rw [hlv2a_len]; omega),
        getD_levelFrom_lt r2a.1 lv1 _ (by rw [hlv1_len]; omega),
        getD_levelFrom_lt r1.1 (initLevel n) _ (by simp [initLevel, hlt2n])]
      simp [initLevel, List.getD, hlt2n])
  -- Assemble circuit C
  let gs := r1.1 ++ r2a.1 ++ r2b.1 ++ r3.1
  let C : Circuit := ⟨gs, 0⟩
  have hgood : OR2Good (2 * n) gs := by
    dsimp only [gs]
    have g12a : OR2Good (2 * n) (r1.1 ++ r2a.1) := or2Good_append hS1.2.1 hS2a.2.1
    have g12 : OR2Good (2 * n) (r1.1 ++ r2a.1 ++ r2b.1) :=
      or2Good_append g12a (by simpa [m2a, m1, List.length_append, add_assoc] using hS2b.2.1)
    exact or2Good_append g12 (by simpa [m2, m2a, m1, List.length_append, add_assoc] using hS3.2.1)
  have hAllLv : AllLvLe (h + 2) (levelFrom gs (initLevel n)) := by
    dsimp only [gs]; rw [levelFrom_append, levelFrom_append, levelFrom_append]; exact hS3_sem.1
  have hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C := by
    intro j hj u hu; exact (hgood j hj).2.2 u hu
  have hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have hgj := hgood j hj
    have hget : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
      simp [List.getD, List.getElem?_eq_getElem hj]
    change (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or ∧
      (C.gates.getD j ⟨GateOp.or, []⟩).inputs.length = 2 ∧ _ at hgj
    rw [hget] at hgj
    exact ⟨hgj.1, hgj.2.1⟩
  have hitems_sum : (items.map (fun it => it.2.1.length)).sum = n := by
    dsimp only [items]
    rw [List.map_map]
    have heq : ((fun it : ℕ × List ℕ × List ℕ => it.2.1.length) ∘
        fun b => (r2b.2.getD b 0, blkEvs b, blkOdds b)) = blkLen := by
      funext b; simp [blkEvs]
    rw [heq]; exact hsum_blkLen
  have hsize : C.size ≤ 11 * 2 ^ (h + 1) := by
    have hcs : C.size = r1.1.length + r2a.1.length + r2b.1.length + r3.1.length := by
      change (r1.1 ++ r2a.1 ++ r2b.1 ++ r3.1).length = _
      simp [List.length_append]; omega
    have h1 : r1.1.length ≤ n := by rw [← hblks_sum]; exact hS1.1
    have h2a : r2a.1.length ≤ M := by rw [hS2a.1, hS1.2.2.1, hblks_len]; omega
    have h2b : r2b.1.length ≤ M * (h + 1) := by
      calc r2b.1.length ≤ r2a.2.2.length * (h + 1 - r) := hS2b.1
        _ = M * (h + 1 - r) := by rw [hS2a.2.2.2.1, hS1.2.2.1, hblks_len]
        _ ≤ M * (h + 1) := Nat.mul_le_mul_left M (by omega)
    have h3 : r3.1.length ≤ 5 * n := by rw [← hitems_sum]; exact hS3.1
    have hM_cost : M + M * (h + 1) ≤ 3 * 2 ^ (h + 1) := by
      have h3B : h + 2 ≤ 3 * B := by omega
      calc M + M * (h + 1) = M * (h + 2) := by ring
        _ ≤ M * (3 * B) := Nat.mul_le_mul_left M h3B
        _ = 3 * (M * B) := by ring
        _ ≤ 3 * 2 ^ (h + 1) := Nat.mul_le_mul_left 3 hM_B_le
    omega
  -- Support helper for blkEvs
  have hsupp_blk : ∀ (b : ℕ), b < M → ∀ l : Fin (2 * n),
      l ∈ unionSupp (initSupp n) (blkEvs b) ↔
        ∃ j : Fin n, j.val / B = b ∧ l.val = 2 * j.val := by
    intro b hb l
    have hmem_u : ∀ (xs : List ℕ), (∀ u ∈ xs, u < 2 * n) →
        (l ∈ unionSupp (initSupp n) xs ↔ l.val ∈ xs) := by
      intro xs; induction xs with
      | nil => intro _; simp [unionSupp_nil]
      | cons a tl iht =>
        intro hlt
        simp only [unionSupp_cons, Finset.mem_union, List.mem_cons]
        have ha := hlt a List.mem_cons_self
        have hget : (initSupp n).getD a ∅ = {⟨a, ha⟩} := by
          dsimp only [initSupp]; exact getD_ofFn _ a ∅ ha
        rw [hget, Finset.mem_singleton, iht (fun u hu => hlt u (List.mem_cons_of_mem a hu))]
        constructor
        · rintro (rfl | h); left; rfl; right; exact h
        · rintro (h | h); left; exact Fin.ext h; right; exact h
    rw [hmem_u (blkEvs b) (fun u hu => (hblks_ok (blkEvs b) (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)).2.2 u hu)]
    simp only [blkEvs, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, hv⟩
      have hbb : (b + 1) * B = b * B + B := by ring
      have htB : t < B := by dsimp only [blkLen] at ht; omega
      have hjn : b * B + t < n := by dsimp only [blkLen] at ht; omega
      refine ⟨⟨b * B + t, hjn⟩, ?_, hv.symm⟩
      dsimp only
      rw [Nat.mul_comm b B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt htB, add_zero]
    · rintro ⟨j, hdiv, hv⟩
      have hbb : (b + 1) * B = b * B + B := by ring
      refine ⟨j.val % B, ?_, ?_⟩
      · have hmod := Nat.mod_lt j.val (by omega : 0 < B)
        have hdm := Nat.div_add_mod j.val B
        rw [Nat.mul_comm B, hdiv] at hdm
        have hjn := j.isLt
        dsimp only [blkLen]; omega
      · have hdm := Nat.div_add_mod j.val B
        rw [Nat.mul_comm B, hdiv] at hdm; omega
  have hwire : ∀ b : Bool, ∀ i : Fin n, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro _ i
    set b := i.val / B
    set t := i.val % B
    have hbM : b < M :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (by rw [mul_comm]; exact hM_mul_ge))
    have hbit : b < items.length := by rw [hitems_len]; exact hbM
    have hit_eq : items.getD b (0, [], []) = (r2b.2.getD b 0, blkEvs b, blkOdds b) := by
      dsimp only [items]
      rw [getD_map_of_lt _ _ b 0 (0, [], []) (by simp [hbM]), getD_range_of_lt M b hbM]
    have hbb : (b + 1) * B = b * B + B := by ring
    have ht_lt : t < blkLen b := by
      have hmod := Nat.mod_lt i.val (by omega : 0 < B)
      have hdm := Nat.div_add_mod i.val B
      rw [Nat.mul_comm B] at hdm
      have hin := i.isLt
      dsimp only [blkLen, b, t] at *; omega
    have ht_it : t < (items.getD b (0, [], [])).2.1.length := by rw [hit_eq]; simp [blkEvs]; exact ht_lt
    let w := (r3.2.getD b []).getD t 0
    have hw_lt : w < 2 * n + C.size := by
      have hm := (hS3.2.2.2.1 b hbit).2 w (getD_mem_of_lt (r3.2.getD b []) t 0 (by rw [(hS3.2.2.2.1 b hbit).1]; exact ht_it))
      change w < 2 * n + (r1.1 ++ r2a.1 ++ r2b.1 ++ r3.1).length
      simp only [List.length_append]
      dsimp only [m2, m2a, m1] at hm; omega
    refine ⟨w, hw_lt, fun l => ?_⟩
    change (wiresFrom gs (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _
    rw [wiresFrom_unit_eq_supp gs hgood l w hw_lt]
    have hsupp_w : (suppFrom gs (initSupp n)).getD w ∅ = targetSet i Finset.univ := by
      dsimp only [gs]
      rw [suppFrom_append, suppFrom_append, suppFrom_append]
      have h3 := hS3_sem.2 b hbit t ht_it
      rw [h3, hit_eq]
      dsimp only
      have hout_eq : s2.getD (r2b.2.getD b 0) ∅ = unionSupp s1 (r1.2.eraseIdx b) := by
        have hb_sib : b < r2a.2.2.length := by rw [hS2a.2.2.2.1, hS1.2.2.1, hblks_len]; exact hbM
        have h2b_s := (hS2b_sem.2 b hb_sib).2
        have h2a_s := (hS2a_sem.2.2.2 b (by rw [hS1.2.2.1, hblks_len]; exact hbM)).2
        rw [h2b_s, h2a_s]
      have hodd_eq : s2.getD ((blkOdds b).getD t 0) ∅ = {oddWire i} := by
        have hval : (blkOdds b).getD t 0 = 2 * i.val + 1 := by
          dsimp only [blkOdds]
          rw [getD_map_of_lt _ _ t 0 0 (by simp [ht_lt]), getD_range_of_lt _ t ht_lt]
          have hdm := Nat.div_add_mod i.val B
          rw [Nat.mul_comm B] at hdm; dsimp only [b, t] at *; omega
        rw [hval]
        have hilt : 2 * i.val + 1 < 2 * n := by have := i.isLt; omega
        rw [getD_suppFrom_lt r2b.1 s2a _ (by rw [hs2a_len]; omega),
          getD_suppFrom_lt r2a.1 s1 _ (by rw [hs1_len]; omega),
          getD_suppFrom_lt r1.1 (initSupp n) _ (by simp [initSupp, hilt])]
        dsimp only [initSupp]; rw [getD_ofFn _ _ ∅ hilt]; rfl
      have her_eq : unionSupp s2 ((blkEvs b).eraseIdx t) = unionSupp (initSupp n) ((blkEvs b).eraseIdx t) :=
        unionSupp_congr s2 (initSupp n) _ (fun u hu => by
          have hum := (hblks_ok (blkEvs b) (List.mem_map.mpr ⟨b, List.mem_range.mpr hbM, rfl⟩)).2.2 u
            (List.mem_of_mem_eraseIdx hu)
          rw [getD_suppFrom_lt r2b.1 s2a u (by rw [hs2a_len]; omega),
            getD_suppFrom_lt r2a.1 s1 u (by rw [hs1_len]; omega),
            getD_suppFrom_lt r1.1 (initSupp n) u (by simp [initSupp, hum])])
      rw [hout_eq, hodd_eq, her_eq]
      have hmem_out : ∀ x : Fin (2 * n),
          x ∈ unionSupp s1 (r1.2.eraseIdx b) ↔
            ∃ b' < M, b' ≠ b ∧ x ∈ unionSupp (initSupp n) (blkEvs b') := by
        intro x
        have hmem_u : ∀ l : List ℕ, x ∈ unionSupp s1 l ↔ ∃ u ∈ l, x ∈ s1.getD u ∅ := by
          intro l; induction l with
          | nil => simp [unionSupp_nil]
          | cons a tl ihl => simp [unionSupp_cons, ihl]
        rw [hmem_u]
        have hr1_len : r1.2.length = M := by rw [hS1.2.2.1, hblks_len]
        have hblks_getD : ∀ b' < M, blks.getD b' [] = blkEvs b' := fun b' hb' => by
          dsimp only [blks]
          rw [getD_map_of_lt _ _ b' 0 [] (by simp [hb']), getD_range_of_lt M b' hb']
        constructor
        · rintro ⟨u, hu, hxu⟩
          rw [List.eraseIdx_eq_take_drop_succ, List.mem_append] at hu
          rcases hu with h1 | h2
          · rw [List.mem_iff_getElem] at h1
            obtain ⟨k, hk, rfl⟩ := h1
            have hk_lt : k < b := by rw [List.length_take, hr1_len] at hk; omega
            rw [List.getElem_take] at hxu
            have hget : r1.2[k]'(by omega) = r1.2.getD k 0 := (getD_eq_getElem_of_lt r1.2 k 0 (by omega)).symm
            rw [hget] at hxu
            refine ⟨k, by omega, by omega, ?_⟩
            have hs1k := (hS1_sem.2 k (by rw [hblks_len]; omega)).2
            rw [hs1k, hblks_getD k (by omega)] at hxu; exact hxu
          · rw [List.mem_iff_getElem] at h2
            obtain ⟨k, hk, rfl⟩ := h2
            have hk_lt : b + 1 + k < M := by rw [List.length_drop, hr1_len] at hk; omega
            rw [List.getElem_drop] at hxu
            have hget : r1.2[b + 1 + k]'(by omega) = r1.2.getD (b + 1 + k) 0 :=
              (getD_eq_getElem_of_lt r1.2 (b + 1 + k) 0 (by omega)).symm
            rw [hget] at hxu
            refine ⟨b + 1 + k, hk_lt, by omega, ?_⟩
            have hs1k := (hS1_sem.2 (b + 1 + k) (by rw [hblks_len]; exact hk_lt)).2
            rw [hs1k, hblks_getD (b + 1 + k) hk_lt] at hxu; exact hxu
        · rintro ⟨b', hb'M, hne, hxb⟩
          refine ⟨r1.2.getD b' 0, ?_, ?_⟩
          · rw [getD_eq_getElem_of_lt r1.2 b' 0 (by omega), List.eraseIdx_eq_take_drop_succ, List.mem_append]
            by_cases hlt : b' < b
            · left; rw [List.mem_iff_getElem]
              refine ⟨b', by rw [List.length_take, hr1_len]; omega, by rw [List.getElem_take]⟩
            · right; rw [List.mem_iff_getElem]
              refine ⟨b' - (b + 1), by rw [List.length_drop, hr1_len]; omega, ?_⟩
              rw [List.getElem_drop]; congr 1; omega
          · have hs1b := (hS1_sem.2 b' (by rw [hblks_len]; exact hb'M)).2
            rw [hs1b, hblks_getD b' hb'M]; exact hxb
      have hmem_in : ∀ x : Fin (2 * n),
          x ∈ unionSupp (initSupp n) ((blkEvs b).eraseIdx t) ↔
            ∃ j : Fin n, j.val / B = b ∧ j.val % B ≠ t ∧ x.val = 2 * j.val := by
        intro x
        have hmem_u : ∀ (xs : List ℕ), (∀ u ∈ xs, u < 2 * n) →
            (x ∈ unionSupp (initSupp n) xs ↔ x.val ∈ xs) := by
          intro xs; induction xs with
          | nil => intro _; simp [unionSupp_nil]
          | cons a tl iht =>
            intro hlt
            simp only [unionSupp_cons, Finset.mem_union, List.mem_cons]
            have ha := hlt a List.mem_cons_self
            have hget : (initSupp n).getD a ∅ = {⟨a, ha⟩} := by
              dsimp only [initSupp]; exact getD_ofFn _ a ∅ ha
            rw [hget, Finset.mem_singleton, iht (fun u hu => hlt u (List.mem_cons_of_mem a hu))]
            constructor
            · rintro (rfl | h); left; rfl; right; exact h
            · rintro (h | h); left; exact Fin.ext h; right; exact h
        rw [hmem_u _ (fun u hu => (hblks_ok (blkEvs b) (List.mem_map.mpr ⟨b, List.mem_range.mpr hbM, rfl⟩)).2.2 u
          (List.mem_of_mem_eraseIdx hu))]
        rw [List.eraseIdx_eq_take_drop_succ, List.mem_append]
        have hlen_b : (blkEvs b).length = blkLen b := by simp [blkEvs]
        constructor
        · rintro (h1 | h2)
          · rw [List.mem_iff_getElem] at h1
            obtain ⟨k, hk, hkeq⟩ := h1
            have hkt : k < t := by rw [List.length_take, hlen_b] at hk; omega
            rw [List.getElem_take] at hkeq
            simp only [blkEvs, List.getElem_map, List.getElem_range] at hkeq
            have hkB : k < B := by dsimp only [blkLen] at ht_lt; omega
            have hjn : b * B + k < n := by dsimp only [blkLen] at ht_lt; omega
            refine ⟨⟨b * B + k, hjn⟩, ?_, ?_, hkeq.symm⟩
            · dsimp only; rw [Nat.mul_comm b B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hkB, add_zero]
            · dsimp only; rw [Nat.mul_comm b B, Nat.mul_add_mod, Nat.mod_eq_of_lt hkB]; omega
          · rw [List.mem_iff_getElem] at h2
            obtain ⟨k, hk, hkeq⟩ := h2
            have hkL : t + 1 + k < blkLen b := by rw [List.length_drop, hlen_b] at hk; omega
            rw [List.getElem_drop] at hkeq
            simp only [blkEvs, List.getElem_map, List.getElem_range] at hkeq
            have hkB : t + 1 + k < B := by dsimp only [blkLen] at hkL; omega
            have hjn : b * B + (t + 1 + k) < n := by dsimp only [blkLen] at hkL; omega
            refine ⟨⟨b * B + (t + 1 + k), hjn⟩, ?_, ?_, hkeq.symm⟩
            · dsimp only; rw [Nat.mul_comm b B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hkB, add_zero]
            · dsimp only; rw [Nat.mul_comm b B, Nat.mul_add_mod, Nat.mod_eq_of_lt hkB]; omega
        · rintro ⟨j, hdiv, hmod_ne, hv⟩
          have hmod := Nat.mod_lt j.val (by omega : 0 < B)
          have hdm := Nat.div_add_mod j.val B
          rw [Nat.mul_comm B, hdiv] at hdm
          have hjn := j.isLt
          have hjL : j.val % B < blkLen b := by dsimp only [blkLen]; omega
          by_cases hlt : j.val % B < t
          · left; rw [List.mem_iff_getElem]
            refine ⟨j.val % B, by rw [List.length_take, hlen_b]; omega, ?_⟩
            rw [List.getElem_take]
            simp only [blkEvs, List.getElem_map, List.getElem_range]
            omega
          · right; rw [List.mem_iff_getElem]
            refine ⟨j.val % B - (t + 1), by rw [List.length_drop, hlen_b]; omega, ?_⟩
            rw [List.getElem_drop]
            simp only [blkEvs, List.getElem_map, List.getElem_range]
            omega
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, hmem_out, hmem_in, mem_targetSet_iff,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨b', hb'M, hne, hxb⟩ | rfl | ⟨j, hdiv, hmod_ne, hv⟩)
        · obtain ⟨j, hdiv, hv⟩ := (hsupp_blk b' hb'M x).mp hxb
          have hji : j ≠ i := by intro h; subst h; exact hne hdiv.symm
          exact ⟨j, by simp [hji, hv]⟩
        · exact ⟨i, by simp [oddWire]⟩
        · have hji : j ≠ i := by intro h; subst h; exact hmod_ne rfl
          exact ⟨j, by simp [hji, hv]⟩
      · rintro ⟨j, hv⟩
        by_cases hji : j = i
        · subst hji; right; left; apply Fin.ext; simp [oddWire] at hv ⊢; exact hv
        · simp [hji] at hv
          by_cases hsame : j.val / B = b
          · right; right
            refine ⟨j, hsame, ?_, hv⟩
            intro hmod
            apply hji; apply Fin.ext
            have hd1 := Nat.div_add_mod j.val B
            have hd2 := Nat.div_add_mod i.val B
            rw [hsame, hmod] at hd1
            dsimp only [b, t] at hd1 hd2; omega
          · left
            have hb'M : j.val / B < M :=
              Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.isLt (by rw [mul_comm]; exact hM_mul_ge))
            exact ⟨j.val / B, hb'M, hsame, (hsupp_blk (j.val / B) hb'M x).mpr ⟨j, rfl, hv⟩⟩
    rw [hsupp_w]
    by_cases hmem : l ∈ targetSet i Finset.univ
    · rw [decide_eq_true hmem, decide_eq_true ((mem_targetSet_iff i Finset.univ l).mp hmem)]
    · rw [decide_eq_false hmem, decide_eq_false (fun hx => hmem ((mem_targetSet_iff i Finset.univ l).mpr hx))]
  let level : ℕ → ℕ := fun w => (levelFrom gs (initLevel n)).getD w 0
  have hlv0 : ∀ w < 2 * n, level w = 0 := by
    intro w hw
    dsimp only [level]
    rw [getD_levelFrom_lt gs (initLevel n) w (by simp [initLevel, hw])]
    simp [initLevel, List.getD, hw]
  have hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ h + 2 ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j) := by
    intro j hj
    constructor
    · exact hAllLv (2 * n + j) (by rw [length_levelFrom]; simp [initLevel]; exact hj)
    · intro w hw
      have hst := levelFrom_strict_aux gs (initLevel n) (by simpa [initLevel] using hgood) j hj w hw
      simpa [level, initLevel] using hst
  exact ⟨C, ⟨hRB, hOR2, hwire⟩, ⟨level, hlv0, hlv_gate⟩, hsize⟩

-- =====================================================================
-- Section 11: Main L-lib-1881 Core Assembly
-- =====================================================================

private lemma card_row_le_pow_of_shallow {n d : ℕ} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C)
    (hOR2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hwire : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hlv0 : ∀ w < 2 * n, level w = 0)
    (hlv_gate : ∀ j < C.size, level (2 * n + j) ≤ d ∧
      ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j))
    (b : Bool) (i : Fin n) : (M b i).card ≤ 2 ^ d := by
  have hgood := or2Good_of_makes C hRB hOR2
  obtain ⟨w, hw, hev⟩ := hwire b i
  have hsup_eq : (suppFrom C.gates (initSupp n)).getD w ∅ = targetSet i (M b i) := by
    ext l
    have h1 := wiresFrom_unit_eq_supp C.gates hgood l w hw
    have h2 := hev l
    change (wiresFrom C.gates (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false = _ at h2
    rw [h1] at h2
    rw [mem_targetSet_iff]
    constructor
    · intro hl; have ht := decide_eq_true hl; rw [ht] at h2; exact of_decide_eq_true h2.symm
    · intro hr; have ht := decide_eq_true hr; rw [ht] at h2; exact of_decide_eq_true h2
  have hle_lv := supp_card_le_pow_level C hgood level hlv0 (fun j hj => (hlv_gate j hj).2) w hw
  have hlv_le : level w ≤ d := by
    by_cases hlt : w < 2 * n
    · rw [hlv0 w hlt]; exact Nat.zero_le d
    · have hj : w - 2 * n < C.size := by omega
      have heq : 2 * n + (w - 2 * n) = w := by omega
      have := (hlv_gate (w - 2 * n) hj).1
      rwa [heq] at this
  rw [hsup_eq, card_targetSet] at hle_lv
  exact le_trans hle_lv (Nat.pow_le_pow_right (by omega) hlv_le)

private lemma row_cross_card_eq {n : ℕ} (i : Fin n) (hi : i.val < 2 * (n / 2)) :
    (Finset.univ.filter (fun j : Fin n =>
      j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2)).card = 2 * (n / 2) - 2 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2))
  let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2) ∧ i.val / 2 = j.val / 2)
  have hA : A.card = 2 * (n / 2) := by
    have hbij : A.card = (Finset.univ : Finset (Fin (2 * (n / 2)))).card := by
      refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (2 * (n / 2))))
        (fun _ _ => Finset.mem_univ _)
        (fun j1 _ j2 _ h => Fin.ext (congrArg (fun z : Fin (2 * (n / 2)) => z.val) h))
        (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = 2 := by
    let p : Fin (n / 2) := ⟨i.val / 2, by omega⟩
    have hBeq : B = {evVtx p, odVtx p} := by
      ext j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hdiv⟩
        by_cases hp : j.val % 2 = 0
        · left; exact Fin.ext (by dsimp [evVtx, p]; omega)
        · right; exact Fin.ext (by dsimp [odVtx, p]; omega)
      · rintro (rfl | rfl) <;> simp [evVtx, odVtx, p] <;> omega
    have hne : evVtx (n := n) p ≠ odVtx p := by intro h; have := congrArg Fin.val h; simp [evVtx, odVtx] at this
    rw [hBeq, Finset.card_pair hne]
  have hpart := card_filter_add_not A (fun j : Fin n => i.val / 2 = j.val / 2)
  have h1 : A.filter (fun j : Fin n => i.val / 2 = j.val / 2) = B := by
    ext j; simp [A, B]
  have h2 : A.filter (fun j : Fin n => ¬i.val / 2 = j.val / 2) =
      Finset.univ.filter (fun j : Fin n => j.val < 2 * (n / 2) ∧ i.val / 2 ≠ j.val / 2) := by
    ext j; simp [A]
  rw [h1, h2, hA, hB] at hpart
  omega

private lemma L_lib_1881_core (n h k : ℕ) (hn : 3 ≤ n) (hh : 10 ≤ h)
    (hlo : 3 * 2 ^ h ≤ 2 * n) (hhi : n < 2 ^ (h + 1))
    (hk_lo : 32 * n * (h + 1) ≤ k) (hk_hi : k ≤ (n / 2).choose 2) :
    ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4 * k ∧
      (∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) ∧ M false = M true ∧
        (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
        (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
        h * C.size ≤ 400 * n * n) ∧
      (∀ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) →
        (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) →
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
        ((∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) →
          k < 128 * h * C.size) ∧
        ((∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) →
          (2 ^ (h + 1) * k) ^ n ≤ 2 ^ C.size * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) ^ n)) ∧
      (∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) ∧
        (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
        (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h + 1 ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
        C.size + 2 ≤ n * (h + 1) + 2 ^ (h + 1)) ∧
      (∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit), (∀ i, P i ⊆ M false i) ∧
        (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
        (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n) C ∧
          (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
          ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
        (∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
          ∀ j < C.size, level (2 * n + j) ≤ h + 2 ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) ∧
        C.size ≤ 11 * 2 ^ (h + 1)) := by
  obtain ⟨P, hP_self, hP_sum, ⟨A, hPA, hA_fits, ⟨CA, ⟨hCA_RB, hCA_OR2, hCA_w⟩, ⟨lvA, hlvA0, hlvAg⟩⟩⟩, hP_lb⟩ :=
    L_lib_1880_core n h k (by omega) hhi hk_hi
  have h2h_ge : 1024 ≤ 2 ^ h := by
    have : 2 ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have h2h_le_n : 2 ^ h ≤ n := by omega
  set m := n / 2
  set E := m.choose 2
  have h8E_eq : 8 * E = 4 * m * (m - 1) := by
    dsimp only [E]; rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
      · refine ⟨(2 * t + 1) * t, ?_⟩
        rw [ht, Nat.add_sub_cancel]; ring
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
    have : 4 * m * (m - 1) = 4 * (m * (m - 1)) := by ring
    rw [this, hq]; ring
  have hE_pos : 1 ≤ E := by
    have hm_ge : 100 ≤ m := by omega
    have h1 : 4 * 100 * 99 ≤ 4 * m * (m - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_ge) (by omega)
    omega
  have h8E_le_n2 : 8 * E ≤ n * n := by
    have hm2 : 2 * m ≤ n := by omega
    calc 8 * E = 4 * m * (m - 1) := h8E_eq
      _ ≤ 4 * m * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
      _ = (2 * m) * (2 * m) := by ring
      _ ≤ n * n := Nat.mul_le_mul hm2 hm2
  have hfits_univ : ∀ i z : Fin n, i ≠ z →
      ∃ j ∈ (Finset.univ : Finset (Fin n)), j ∈ (Finset.univ : Finset (Fin n)) ∧ (j = i ↔ j ≠ z) :=
    fun i z hne => ⟨i, Finset.mem_univ _, Finset.mem_univ _, by simp [hne]⟩
  refine ⟨P, hP_self, hP_sum, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: shallow depth-h circuit via P1.L_lib_1860_core
    have hA_card : ∀ b : Bool, ∀ i : Fin n, (A i).Nonempty ∧ (A i).card ≤ 2 ^ h := fun _ i =>
      ⟨⟨i, hPA i (hP_self i)⟩, card_row_le_pow_of_shallow (fun _ => A) CA hCA_RB hCA_OR2 hCA_w lvA hlvA0 hlvAg false i⟩
    obtain ⟨C0, hC0_makes, hC0_sz, lv0, hlv0_0, hlv0_g, _⟩ :=
      P1.L_lib_1860_core n h hn (by omega) h2h_le_n hhi (fun _ => A) hA_card
    exact ⟨fun _ => A, C0, hPA, rfl, hA_fits, hC0_makes, ⟨lv0, hlv0_0, fun j hj => hlv0_g j hj⟩, hC0_sz⟩
  · -- Clause 2: lower bounds at depth h and h + 1
    intro M C hPM _ hCmakes
    obtain ⟨hRB, hOR2, hwire⟩ := hCmakes
    have ⟨hPartA, hPartB⟩ := hP_lb M C hPM ⟨hRB, hOR2, hwire⟩
    constructor
    · -- Depth h: k < 128 * h * C.size
      rintro ⟨level, hlv0, hlvg⟩
      have hcard_le : ∀ i : Fin n, (M false i).card ≤ 2 ^ h := fun i =>
        card_row_le_pow_of_shallow M C hRB hOR2 hwire level hlv0 hlvg false i
      have hu_lb_i : ∀ i : Fin n, i.val < 2 * m →
          2 * m - 2 ^ h - 1 ≤ (Finset.univ.filter (fun j : Fin n =>
            i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card := by
        intro i hi
        let Cross := Finset.univ.filter (fun j : Fin n => j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2)
        have hCc : Cross.card = 2 * m - 2 := row_cross_card_eq i hi
        have hfeq : Finset.univ.filter (fun j : Fin n =>
            i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i) =
            Cross.filter (fun j => j ∉ M false i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cross, hi]; tauto
        rw [hfeq]
        have hpart := card_filter_add_not Cross (fun j => j ∈ M false i)
        have hin_le : (Cross.filter (fun j => j ∈ M false i)).card ≤ (M false i).card - 1 := by
          have hsub : Cross.filter (fun j => j ∈ M false i) ⊆ (M false i).erase i := by
            intro j hj
            have hm := Finset.mem_filter.mp hj
            have hne : j ≠ i := by
              intro heq; subst heq
              exact (Finset.mem_filter.mp hm.1).2.2 rfl
            exact Finset.mem_erase.mpr ⟨hne, hm.2⟩
          have hmem_i : i ∈ M false i := hPM i (hP_self i)
          calc (Cross.filter (fun j => j ∈ M false i)).card
              ≤ ((M false i).erase i).card := Finset.card_le_card hsub
            _ = (M false i).card - 1 := Finset.card_erase_of_mem hmem_i
        have hci := hcard_le i
        omega
      have hcard_lt2m : (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card = 2 * m := by
        have hbij : (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card =
            (Finset.univ : Finset (Fin (2 * m))).card := by
          refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (2 * m)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (fun z : Fin (2 * m) => z.val) h))
            (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hu_lb : 2 * m * (2 * m - 2 ^ h - 1) ≤ omitCount (M false) := by
        dsimp only [omitCount]
        have hsub : Finset.univ.filter (fun i : Fin n => i.val < 2 * m) ⊆ Finset.univ := Finset.subset_univ _
        calc 2 * m * (2 * m - 2 ^ h - 1)
            = (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun _ => 2 * m - 2 ^ h - 1) := by
                rw [Finset.sum_const, smul_eq_mul, hcard_lt2m]
          _ ≤ (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun i : Fin n =>
                (Finset.univ.filter (fun j : Fin n =>
                  i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card) :=
                Finset.sum_le_sum fun i hi => hu_lb_i i (Finset.mem_filter.mp hi).2
          _ ≤ Finset.univ.sum _ := Finset.sum_le_sum_of_subset hsub
      have h2E_le_u : 2 * E ≤ omitCount (M false) := by
        have hstep : 2 * m - 2 ≤ 4 * (2 * m - 2 ^ h - 1) := by omega
        have h4u : 8 * E ≤ 4 * omitCount (M false) := by
          calc 8 * E = 2 * m * (2 * m - 2) := by
                rw [h8E_eq]
                have h2m : 2 * m - 2 = 2 * (m - 1) := by omega
                rw [h2m]; ring
            _ ≤ 2 * m * (4 * (2 * m - 2 ^ h - 1)) := Nat.mul_le_mul_left _ hstep
            _ = 4 * (2 * m * (2 * m - 2 ^ h - 1)) := by ring
            _ ≤ 4 * omitCount (M false) := Nat.mul_le_mul_left 4 hu_lb
        omega
      have hk_le : k ≤ 4 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) := by
        have h1 : 2 * E * k ≤ 2 * E * (4 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2)) := by
          calc 2 * E * k = k * (2 * E) := by ring
            _ ≤ k * omitCount (M false) := Nat.mul_le_mul_left k h2E_le_u
            _ ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) := hPartA
            _ = 2 * E * (4 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hexp : 4 * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) =
          (16 * h + 36) * C.size + 8 * n * (h + 2) + 8 := by ring
      rw [hexp] at hk_le
      have h16_eq : 16 * n * (h + 1) = 2 * (8 * n * (h + 1)) := by ring
      have h32_eq : 32 * n * (h + 1) = 4 * (8 * n * (h + 1)) := by ring
      have hterm2 : 8 * n * (h + 2) + 8 < 16 * n * (h + 1) := by
        have h1 : 8 * n * (h + 2) + 8 = 8 * n * (h + 1) + 8 * n + 8 := by ring
        have h2 : 8 * n + 8 < 8 * n * (h + 1) := by
          have : 8 * n * 2 ≤ 8 * n * (h + 1) := Nat.mul_le_mul_left (8 * n) (by omega)
          omega
        omega
      have hk_lt_2 : k < 2 * ((16 * h + 36) * C.size) := by omega
      have hC_pos : 1 ≤ C.size := by
        by_contra hc0; have : C.size = 0 := by omega
        rw [this, mul_zero, mul_zero] at hk_lt_2; omega
      have hcoef : 2 * (16 * h + 36) < 128 * h := by omega
      calc k < (2 * (16 * h + 36)) * C.size := by rw [mul_assoc]; exact hk_lt_2
        _ ≤ (128 * h) * C.size := Nat.mul_le_mul_right C.size (le_of_lt hcoef)
    · -- Depth h + 1
      intro hsh
      by_cases hbig : n * (h + 1) ≤ C.size
      · have h1 : 2 ^ (n * (h + 1)) ≤ 2 ^ C.size := Nat.pow_le_pow_right (by omega) hbig
        have hk_n2 : k ≤ n ^ 2 := by
          calc k ≤ E := hk_hi
            _ ≤ 8 * E := by omega
            _ ≤ n * n := h8E_le_n2
            _ = n ^ 2 := (sq n).symm
        have h16 : n ^ 2 ≤ 16 * n ^ 2 * (h + 1) ^ 2 := by
          have h11 : 1 ≤ 16 * (h + 1) ^ 2 := by
            have : 1 ≤ (h + 1) ^ 2 := Nat.one_le_pow 2 (h + 1) (by omega)
            omega
          calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
            _ ≤ n ^ 2 * (16 * (h + 1) ^ 2) := Nat.mul_le_mul_left _ h11
            _ = 16 * n ^ 2 * (h + 1) ^ 2 := by ring
        have hk_le_rhs : k ≤ (2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2 := by omega
        calc (2 ^ (h + 1) * k) ^ n = 2 ^ (n * (h + 1)) * k ^ n := by rw [mul_pow, ← pow_mul, mul_comm (h + 1) n]
          _ ≤ 2 ^ C.size * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) ^ n :=
                Nat.mul_le_mul h1 (Nat.pow_le_pow_left hk_le_rhs n)
      · have hC_lt : C.size < n * (h + 1) := by omega
        have hku_bd : k * omitCount (M false) ≤ 6 * n ^ 3 * (h + 1) ^ 2 := by
          have hB_le : 2 * (h + 2) * (2 * C.size + n) + C.size + 2 ≤ 6 * n * (h + 1) ^ 2 := by
            have h1 : 2 * C.size + n ≤ n * (2 * h + 3) := by
              have : 2 * (n * (h + 1)) + n = n * (2 * h + 3) := by ring
              omega
            have h2 : 2 * (h + 2) * (2 * C.size + n) ≤ 2 * (h + 2) * (n * (2 * h + 3)) :=
              Nat.mul_le_mul_left _ h1
            have h3 : C.size + 2 ≤ n * (h + 2) := by
              have : n * (h + 2) = n * (h + 1) + n := by ring
              omega
            have h4 : 2 * (h + 2) * (2 * h + 3) + (h + 2) ≤ 6 * (h + 1) ^ 2 := by
              have hdiff : 6 * (h + 1) ^ 2 = (2 * (h + 2) * (2 * h + 3) + (h + 2)) + (2 * h * (h - 2) + h - 8) := by
                have hge : 2 ≤ h := by omega
                have h2h : 8 ≤ 2 * h * (h - 2) + h := by
                  have : 2 * 10 * 8 ≤ 2 * h * (h - 2) := Nat.mul_le_mul (by omega) (by omega)
                  omega
                zify [hge, h2h]; ring
              omega
            calc 2 * (h + 2) * (2 * C.size + n) + C.size + 2
                = 2 * (h + 2) * (2 * C.size + n) + (C.size + 2) := by omega
              _ ≤ 2 * (h + 2) * (n * (2 * h + 3)) + n * (h + 2) := Nat.add_le_add h2 h3
              _ = n * (2 * (h + 2) * (2 * h + 3) + (h + 2)) := by ring
              _ ≤ n * (6 * (h + 1) ^ 2) := Nat.mul_le_mul_left n h4
              _ = 6 * n * (h + 1) ^ 2 := by ring
          calc k * omitCount (M false)
              ≤ 8 * E * (2 * (h + 2) * (2 * C.size + n) + C.size + 2) := hPartA
            _ ≤ (n * n) * (6 * n * (h + 1) ^ 2) := Nat.mul_le_mul h8E_le_n2 hB_le
            _ = 6 * n ^ 3 * (h + 1) ^ 2 := by ring
        let spare : Fin n → ℕ := fun i => 2 ^ (h + 1) + 1 - (M false i).card
        have hspare_i : ∀ i : Fin n, i.val < 2 * m →
            spare i ≤ (2 ^ (h + 1) + 3 - n) +
              (Finset.univ.filter (fun j : Fin n =>
                i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card := by
          intro i hi
          let Cross := Finset.univ.filter (fun j : Fin n => j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2)
          have hCc : Cross.card = 2 * m - 2 := row_cross_card_eq i hi
          have hfeq : Finset.univ.filter (fun j : Fin n =>
              i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i) =
              Cross.filter (fun j => j ∉ M false i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cross, hi]; tauto
          rw [hfeq]
          have hpart := card_filter_add_not Cross (fun j => j ∈ M false i)
          have hin_le : (Cross.filter (fun j => j ∈ M false i)).card + 1 ≤ (M false i).card := by
            have hsub : insert i (Cross.filter (fun j => j ∈ M false i)) ⊆ M false i := by
              intro j hj
              rcases Finset.mem_insert.mp hj with hji | hj'
              · rw [hji]; exact hPM i (hP_self i)
              · exact (Finset.mem_filter.mp hj').2
            have hi_not : i ∉ Cross.filter (fun j => j ∈ M false i) := by
              intro hm; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2 rfl
            calc (Cross.filter (fun j => j ∈ M false i)).card + 1
                = (insert i (Cross.filter (fun j => j ∈ M false i))).card :=
                    (Finset.card_insert_of_notMem hi_not).symm
              _ ≤ (M false i).card := Finset.card_le_card hsub
          dsimp only [spare]; omega
        have hspare_hi : ∀ i : Fin n, ¬i.val < 2 * m → spare i ≤ 2 ^ (h + 1) := by
          intro i _
          have h1 : 1 ≤ (M false i).card := Finset.card_pos.mpr ⟨i, hPM i (hP_self i)⟩
          dsimp only [spare]; omega
        have hbad_card : (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          have ha1 := (Finset.mem_filter.mp ha).2
          have hb1 := (Finset.mem_filter.mp hb).2
          have ha2 := a.isLt; have hb2 := b.isLt
          exact Fin.ext (by omega)
        have hspare_sum : Finset.univ.sum spare ≤ n * (2 ^ (h + 1) + 4 - n) + omitCount (M false) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin n => i.val < 2 * m) spare).symm
          rw [h1]
          have hL : (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum spare ≤
              (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card * (2 ^ (h + 1) + 3 - n) +
                omitCount (M false) := by
            calc (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum spare
                ≤ (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun i : Fin n =>
                    (2 ^ (h + 1) + 3 - n) +
                    (Finset.univ.filter (fun j : Fin n =>
                      i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card) :=
                  Finset.sum_le_sum fun i hi => hspare_i i (Finset.mem_filter.mp hi).2
              _ = (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card * (2 ^ (h + 1) + 3 - n) +
                  (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum (fun i : Fin n =>
                    (Finset.univ.filter (fun j : Fin n =>
                      i.val < 2 * m ∧ j.val < 2 * m ∧ i.val / 2 ≠ j.val / 2 ∧ j ∉ M false i)).card) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
              _ ≤ (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card * (2 ^ (h + 1) + 3 - n) +
                  omitCount (M false) :=
                  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
          have hR : (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum spare ≤
              (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).card * 2 ^ (h + 1) := by
            calc _ ≤ (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum (fun _ => 2 ^ (h + 1)) :=
                  Finset.sum_le_sum fun i hi => hspare_hi i (Finset.mem_filter.mp hi).2
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          have htot := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i : Fin n => i.val < 2 * m)
          rw [Finset.card_univ, Fintype.card_fin] at htot
          set c1 := (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).card
          set c2 := (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).card
          have h2h1 : n ≤ 2 ^ (h + 1) := le_of_lt hhi
          have hlin : c1 * (2 ^ (h + 1) + 3 - n) + c2 * 2 ^ (h + 1) ≤ n * (2 ^ (h + 1) + 4 - n) := by
            by_cases hc2 : c2 = 0
            · have hc1 : c1 = n := by omega
              rw [hc2, hc1]; simp; exact Nat.mul_le_mul_left n (by omega)
            · have hc2_eq : c2 = 1 := by omega
              have hc1 : c1 = n - 1 := by omega
              rw [hc2_eq, hc1, one_mul]
              have hdiff : (n - 1) * (2 ^ (h + 1) + 3 - n) + 2 ^ (h + 1) + 3 = n * (2 ^ (h + 1) + 4 - n) := by
                zify [h2h1, (by omega : 1 ≤ n), (by omega : n ≤ 2 ^ (h + 1) + 3), (by omega : n ≤ 2 ^ (h + 1) + 4)]
                ring
              omega
          calc (Finset.univ.filter (fun i : Fin n => i.val < 2 * m)).sum spare +
                  (Finset.univ.filter (fun i : Fin n => ¬i.val < 2 * m)).sum spare
              ≤ (c1 * (2 ^ (h + 1) + 3 - n) + omitCount (M false)) + c2 * 2 ^ (h + 1) := Nat.add_le_add hL hR
            _ = (c1 * (2 ^ (h + 1) + 3 - n) + c2 * 2 ^ (h + 1)) + omitCount (M false) := by ring
            _ ≤ n * (2 ^ (h + 1) + 4 - n) + omitCount (M false) := Nat.add_le_add_right hlin _
        have hkS_le : k * Finset.univ.sum spare ≤
            n * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) := by
          have hk_n2 : k ≤ n ^ 2 := by
            calc k ≤ E := hk_hi
              _ ≤ 8 * E := by omega
              _ ≤ n * n := h8E_le_n2
              _ = n ^ 2 := (sq n).symm
          have hstep1 : k * Finset.univ.sum spare ≤ n * ((2 ^ (h + 1) + 4 - n) * k) + k * omitCount (M false) := by
            calc k * Finset.univ.sum spare
                ≤ k * (n * (2 ^ (h + 1) + 4 - n) + omitCount (M false)) := Nat.mul_le_mul_left k hspare_sum
              _ = n * ((2 ^ (h + 1) + 4 - n) * k) + k * omitCount (M false) := by ring
          have hsub_eq : 2 ^ (h + 1) + 4 - n = (2 ^ (h + 1) - 1 - n) + 5 := by omega
          rw [hsub_eq] at hstep1
          have h5 : 5 * n * n ^ 2 + 6 * n ^ 3 * (h + 1) ^ 2 ≤ n * (16 * n ^ 2 * (h + 1) ^ 2) := by
            have h11 : 1 ≤ (h + 1) ^ 2 := Nat.one_le_pow 2 (h + 1) (by omega)
            have h5a : 5 * n ^ 3 ≤ 5 * n ^ 3 * (h + 1) ^ 2 := by
              calc 5 * n ^ 3 = 5 * n ^ 3 * 1 := (mul_one _).symm
                _ ≤ 5 * n ^ 3 * (h + 1) ^ 2 := Nat.mul_le_mul_left _ h11
            have h5b : 5 * n * n ^ 2 = 5 * n ^ 3 := by ring
            have h16 : n * (16 * n ^ 2 * (h + 1) ^ 2) = 16 * (n ^ 3 * (h + 1) ^ 2) := by ring
            have h5c : 5 * n ^ 3 * (h + 1) ^ 2 = 5 * (n ^ 3 * (h + 1) ^ 2) := by ring
            have h6c : 6 * n ^ 3 * (h + 1) ^ 2 = 6 * (n ^ 3 * (h + 1) ^ 2) := by ring
            omega
          calc k * Finset.univ.sum spare
              ≤ n * (((2 ^ (h + 1) - 1 - n) + 5) * k) + 6 * n ^ 3 * (h + 1) ^ 2 :=
                le_trans hstep1 (Nat.add_le_add_left hku_bd _)
            _ = n * ((2 ^ (h + 1) - 1 - n) * k) + (5 * n * k + 6 * n ^ 3 * (h + 1) ^ 2) := by ring
            _ ≤ n * ((2 ^ (h + 1) - 1 - n) * k) + (5 * n * n ^ 2 + 6 * n ^ 3 * (h + 1) ^ 2) :=
                Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left (5 * n) hk_n2) _) _
            _ ≤ n * ((2 ^ (h + 1) - 1 - n) * k) + n * (16 * n ^ 2 * (h + 1) ^ 2) :=
                Nat.add_le_add_left h5 _
            _ = n * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) := by ring
        have hpb := hPartB (h + 1) hsh
        have ham := amgm_nat n spare
        have hmul : n ^ n * (2 ^ (h + 1) * k) ^ n ≤
            n ^ n * (2 ^ C.size * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) ^ n) := by
          calc n ^ n * (2 ^ (h + 1) * k) ^ n
              = (n * k) ^ n * 2 ^ (n * (h + 1)) := by
                  rw [mul_pow, mul_pow, ← pow_mul, mul_comm n (h + 1)]; ring
            _ ≤ (n * k) ^ n * (2 ^ C.size * Finset.univ.prod spare) := Nat.mul_le_mul_left _ hpb
            _ = 2 ^ C.size * (k ^ n * (n ^ n * Finset.univ.prod spare)) := by rw [mul_pow]; ring
            _ ≤ 2 ^ C.size * (k ^ n * (Finset.univ.sum spare) ^ n) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ham)
            _ = 2 ^ C.size * (k * Finset.univ.sum spare) ^ n := by rw [mul_pow]
            _ ≤ 2 ^ C.size * (n * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2)) ^ n :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkS_le n)
            _ = n ^ n * (2 ^ C.size * ((2 ^ (h + 1) - 1 - n) * k + 16 * n ^ 2 * (h + 1) ^ 2) ^ n) := by
                  rw [mul_pow]; ring
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  · -- Clause 3: depth h + 1 full-word circuit
    obtain ⟨C1, hC1_m, hC1_sh, hC1_sz⟩ := fullword_depth_h1 n h hn hhi
    exact ⟨fun _ _ => Finset.univ, C1, fun _ => Finset.subset_univ _, hfits_univ, hC1_m, hC1_sh, hC1_sz⟩
  · -- Clause 4: depth h + 2 full-word circuit
    obtain ⟨C2, hC2_m, hC2_sh, hC2_sz⟩ := fullword_depth_h2 n h hh hlo hhi
    exact ⟨fun _ _ => Finset.univ, C2, fun _ => Finset.subset_univ _, hfits_univ, hC2_m, hC2_sh, hC2_sz⟩

end P3
end PEqualNP.Outside.L_lib_1881

open PEqualNP.Outside.L_lib_1881.P3 in
theorem PEqualNP.Outside.L_lib_1881 : ∀ n : Nat, 3 ≤ n →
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
  ∀ h k : Nat, 10 ≤ h → 3*2^h ≤ 2*n → n < 2^(h+1) →
  32*n*(h+1) ≤ k → k ≤ (n/2).choose 2 →
  ∃ P : Fin n → Finset (Fin n), (∀ i, i ∈ P i) ∧
    Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) = 4*k ∧
    (∃ M C, (∀ i, P i ⊆ M false i) ∧ M false = M true ∧
      fits M ∧ makes M C ∧ shallow C h ∧ h*C.size ≤ 400*n*n) ∧
    (∀ M C, (∀ i, P i ⊆ M false i) → fits M → makes M C →
      (shallow C h → k < 128*h*C.size) ∧
      (shallow C (h+1) → (2^(h+1)*k)^n ≤ 2^C.size * ((2^(h+1)-1-n)*k + 16*n^2*(h+1)^2)^n)) ∧
    (∃ M C, (∀ i, P i ⊆ M false i) ∧ fits M ∧ makes M C ∧
      shallow C (h+1) ∧ C.size+2 ≤ n*(h+1)+2^(h+1)) ∧
    (∃ M C, (∀ i, P i ⊆ M false i) ∧ fits M ∧ makes M C ∧
      shallow C (h+2) ∧ C.size ≤ 11*2^(h+1)) := by
  intro n hn
  dsimp only
  intro h k hh hlo hhi hk_lo hk_hi
  exact L_lib_1881_core n h k hn hh hlo hhi hk_lo hk_hi
