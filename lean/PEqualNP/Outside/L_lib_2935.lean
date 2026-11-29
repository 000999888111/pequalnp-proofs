import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2935
open Finset

abbrev Wd (k : ℕ) := (Fin k → Bool) × Bool
def e (b : Bool) : ℤ := if b then -1 else 1
def SG {k : ℕ} (w w' : Wd k) : ℤ := e w.2 * e w'.2 * ∏ i, e (!(w.1 i) && w'.1 i)

theorem e_sq (b : Bool) : e b * e b = 1 := by cases b <;> simp [e]
theorem e_pm (b : Bool) : e b = 1 ∨ e b = -1 := by cases b <;> simp [e]

theorem SG_pm {k : ℕ} (w w' : Wd k) : SG w w' = 1 ∨ SG w w' = -1 := by
  have hp : (∏ i, e (!(w.1 i) && w'.1 i)) = 1 ∨ (∏ i, e (!(w.1 i) && w'.1 i)) = -1 := by
    refine prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) (fun i _ => e_pm _)
    rintro a b (h | h) (h' | h') <;> simp [h, h']
  unfold SG
  rcases e_pm w.2 with h1 | h1 <;> rcases e_pm w'.2 with h2 | h2 <;> rcases hp with h3 | h3 <;> simp [h1, h2, h3]

theorem prod_if {k : ℕ} (x y : Fin k → Bool) : (∏ i, (if x i = y i then (2 : ℤ) else 0)) = if x = y then 2 ^ k else 0 := by
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem gramCol {k : ℕ} (w1 w2 : Wd k) : ∑ w : Wd k, SG w w1 * SG w w2 = if w1.1 = w2.1 then 2 ^ (k + 1) * (e w1.2 * e w2.2) else 0 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ (x : Fin k → Bool) (σ : Bool), SG (x, σ) w1 * SG (x, σ) w2 = (e w1.2 * e w2.2) * ∏ i, (e (!(x i) && w1.1 i) * e (!(x i) && w2.1 i)) := by
    intro x σ
    unfold SG
    rw [prod_mul_distrib]
    have := e_sq σ
    linear_combination (e w1.2 * e w2.2 * (∏ i, e (!(x i) && w1.1 i)) * ∏ i, e (!(x i) && w2.1 i)) * this
  simp only [h, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  have h2 : ∑ x : Fin k → Bool, ∏ i, (e (!(x i) && w1.1 i) * e (!(x i) && w2.1 i)) = ∏ i, (if w1.1 i = w2.1 i then (2 : ℤ) else 0) := by
    have p := (prod_univ_sum (fun _ : Fin k => (univ : Finset Bool)) (fun i b => e (!b && w1.1 i) * e (!b && w2.1 i))).symm
    rw [Fintype.piFinset_univ] at p
    rw [p]
    refine prod_congr rfl fun i _ => ?_
    cases h1 : w1.1 i <;> cases h3 : w2.1 i <;> simp [e]
  rw [← mul_sum, ← mul_sum, h2, prod_if]
  split_ifs
  · push_cast; ring
  · simp

theorem gramRow {k : ℕ} (w1 w2 : Wd k) : ∑ w : Wd k, SG w1 w * SG w2 w = if w1.1 = w2.1 then 2 ^ (k + 1) * (e w1.2 * e w2.2) else 0 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ (x : Fin k → Bool) (σ : Bool), SG w1 (x, σ) * SG w2 (x, σ) = (e w1.2 * e w2.2) * ∏ i, (e (!(w1.1 i) && x i) * e (!(w2.1 i) && x i)) := by
    intro x σ
    unfold SG
    rw [prod_mul_distrib]
    have := e_sq σ
    linear_combination (e w1.2 * e w2.2 * (∏ i, e (!(w1.1 i) && x i)) * ∏ i, e (!(w2.1 i) && x i)) * this
  simp only [h, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
  have h2 : ∑ x : Fin k → Bool, ∏ i, (e (!(w1.1 i) && x i) * e (!(w2.1 i) && x i)) = ∏ i, (if w1.1 i = w2.1 i then (2 : ℤ) else 0) := by
    have p := (prod_univ_sum (fun _ : Fin k => (univ : Finset Bool)) (fun i b => e (!(w1.1 i) && b) * e (!(w2.1 i) && b))).symm
    rw [Fintype.piFinset_univ] at p
    rw [p]
    refine prod_congr rfl fun i _ => ?_
    cases h1 : w1.1 i <;> cases h3 : w2.1 i <;> simp [e]
  rw [← mul_sum, ← mul_sum, h2, prod_if]
  split_ifs
  · push_cast; ring
  · simp

theorem fiber {k : ℕ} (V : Finset (Wd k)) (w : Wd k) : (∑ w' ∈ V, if w.1 = w'.1 then (2 : ℤ) ^ (k + 1) * (e w.2 * e w'.2) else 0) ≤ 2 ^ (k + 2) := by
  calc (∑ w' ∈ V, if w.1 = w'.1 then (2 : ℤ) ^ (k + 1) * (e w.2 * e w'.2) else 0) ≤ ∑ w' ∈ V, if w.1 = w'.1 then (2 : ℤ) ^ (k + 1) else 0 := by
        refine sum_le_sum fun w' _ => ?_
        split_ifs
        · have : e w.2 * e w'.2 ≤ 1 := by rcases e_pm w.2 with h | h <;> rcases e_pm w'.2 with h' | h' <;> simp [h, h']
          have hp : (0 : ℤ) ≤ 2 ^ (k + 1) := by positivity
          nlinarith
        · exact le_rfl
    _ ≤ ∑ w' : Wd k, if w.1 = w'.1 then (2 : ℤ) ^ (k + 1) else 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w' _ _ => by split_ifs <;> positivity
    _ = 2 ^ (k + 2) := by
        rw [Fintype.sum_prod_type]
        have hh : ∀ x : Fin k → Bool, ∑ σ : Bool, (if w.1 = ((x, σ) : Wd k).1 then (2 : ℤ) ^ (k + 1) else 0) = if w.1 = x then 2 ^ (k + 2) else 0 := by
          intro x
          rw [Fintype.sum_bool]
          dsimp only
          split_ifs
          · ring
          · simp
        rw [sum_congr rfl fun x _ => hh x, sum_ite_eq univ w.1]
        simp

theorem rectRow {k : ℕ} (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w * SG w w') ^ 2 ≤ 2 ^ (k + 2) * (U.card * V.card) := by
  have h1 : ∀ w, ∑ w' ∈ V, g w * SG w w' = g w * ∑ w' ∈ V, SG w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq U g (fun w => ∑ w' ∈ V, SG w w')
  have gs : ∑ w ∈ U, g w ^ 2 = U.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w ∈ U, (∑ w' ∈ V, SG w w') ^ 2 ≤ V.card * 2 ^ (k + 2) := by
    calc ∑ w ∈ U, (∑ w' ∈ V, SG w w') ^ 2 ≤ ∑ w : Wd k, (∑ w' ∈ V, SG w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ V, ∑ b ∈ V, ∑ w : Wd k, SG w a * SG w b := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ V, 2 ^ (k + 2) := sum_le_sum fun a _ => by
          simp only [gramCol]; exact fiber V a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ U.card := by positivity
  nlinarith

theorem rectCol {k : ℕ} (U V : Finset (Wd k)) (g : Wd k → ℤ) (hg : ∀ w, g w = 1 ∨ g w = -1) :
    (∑ w ∈ U, ∑ w' ∈ V, g w' * SG w w') ^ 2 ≤ 2 ^ (k + 2) * (U.card * V.card) := by
  rw [sum_comm]
  have h1 : ∀ w', ∑ w ∈ U, g w' * SG w w' = g w' * ∑ w ∈ U, SG w w' := fun w => by rw [mul_sum]
  simp only [h1]
  have c := sum_mul_sq_le_sq_mul_sq V g (fun w' => ∑ w ∈ U, SG w w')
  have gs : ∑ w ∈ V, g w ^ 2 = V.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun w _ => by rcases hg w with h | h <;> simp [h]]; simp
  rw [gs] at c
  have s : ∑ w' ∈ V, (∑ w ∈ U, SG w w') ^ 2 ≤ U.card * 2 ^ (k + 2) := by
    calc ∑ w' ∈ V, (∑ w ∈ U, SG w w') ^ 2 ≤ ∑ w' : Wd k, (∑ w ∈ U, SG w w') ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = ∑ a ∈ U, ∑ b ∈ U, ∑ w : Wd k, SG a w * SG b w := by
          simp only [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ ≤ ∑ a ∈ U, 2 ^ (k + 2) := sum_le_sum fun a _ => by
          simp only [gramRow]; exact fiber U a
      _ = _ := by simp
  have hu : (0 : ℤ) ≤ V.card := by positivity
  nlinarith

section Proto
variable {E : Type} [DecidableEq E] {k N : ℕ} (A B H : Finset E) (X Y : Wd k → Finset E)
  (hX : ∀ w, X w ⊆ A) (hY : ∀ w, Y w ⊆ B)
  (op : Fin (N + 1) → E ⊕ (Fin (N + 1) × Fin (N + 1))) (region : Finset (Fin (N + 1))) (width : Fin (N + 1) → ℕ)
  (leaf : Fin (N + 1) → Bool → ℕ) (join : Fin (N + 1) → ℕ → ℕ → ℕ) (v : Finset E → Fin (N + 1) → ℕ)
  (h1 : ∀ j p q, op j = Sum.inr (p, q) → p.val < j.val ∧ q.val < j.val)
  (h2 : ∀ j x, op j = Sum.inl x → (x ∈ A → j ∈ region) ∧ (x ∈ B → j ∉ region))
  (h3 : ∀ D j, v D j < 2 ^ width j ∧ v D j = (op j).elim (fun x => leaf j (decide (x ∈ D))) (fun z => join j (v D z.1) (v D z.2)))
  (Cr : Finset (Fin (N + 1)))
  (hCr : ∀ i, i ∈ Cr ↔ ∃ j p q, op j = Sum.inr (p, q) ∧ (i = p ∨ i = q) ∧ (i ∈ region ↔ j ∉ region))

def DD (w w' : Wd k) : Finset E := H ∪ X w ∪ Y w'
def tra (w w' : Wd k) : Fin (N + 1) → ℕ := fun i => if i ∈ Cr then v (DD H X Y w w') i else 0

include hX hY h1 h2 h3 hCr in
theorem cut_paste (w a : Wd k) (w' a' : Wd k) (h : tra H X Y v Cr w a' = tra H X Y v Cr a w') : ∀ n, ∀ j : Fin (N + 1), j.val < n →
    (j ∈ region → v (DD H X Y w w') j = v (DD H X Y w a') j) ∧ (j ∉ region → v (DD H X Y w w') j = v (DD H X Y a w') j) := by
  have hc : ∀ i ∈ Cr, v (DD H X Y w a') i = v (DD H X Y a w') i := fun i hi => by
    have := congrFun h i
    unfold tra at this
    rwa [if_pos hi, if_pos hi] at this
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have e1 := (h3 (DD H X Y w w') j).2
    have e2 := (h3 (DD H X Y w a') j).2
    have e3 := (h3 (DD H X Y a w') j).2
    cases hop : op j with
    | inl x =>
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inl] at e1 e2 e3
      obtain ⟨hA, hB⟩ := h2 j x hop
      constructor
      · intro hj'
        have hxB : x ∉ B := fun hh => hB hh hj'
        rw [e1, e2]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y w a') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ Y w' := fun hh => hxB (hY _ hh)
          have y2 : x ∉ Y a' := fun hh => hxB (hY _ hh)
          tauto
        simp only [this]
      · intro hj'
        have hxA : x ∉ A := fun hh => hj' (hA hh)
        rw [e1, e3]
        have : (x ∈ DD H X Y w w') ↔ (x ∈ DD H X Y a w') := by
          unfold DD
          simp only [mem_union]
          have y1 : x ∉ X w := fun hh => hxA (hX _ hh)
          have y2 : x ∉ X a := fun hh => hxA (hX _ hh)
          tauto
        simp only [this]
    | inr z =>
      obtain ⟨p, q⟩ := z
      rw [hop] at e1 e2 e3
      simp only [Sum.elim_inr] at e1 e2 e3
      obtain ⟨hp, hq⟩ := h1 j p q hop
      have key : ∀ i : Fin (N + 1), (i = p ∨ i = q) → i.val < n → (j ∈ region → v (DD H X Y w w') i = v (DD H X Y w a') i) ∧ (j ∉ region → v (DD H X Y w w') i = v (DD H X Y a w') i) := by
        intro i hi hin
        obtain ⟨i1, i2⟩ := ih i hin
        constructor
        · intro hj'
          by_cases hir : i ∈ region
          · exact i1 hir
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i2 hir, hc i this]
        · intro hj'
          by_cases hir : i ∈ region
          · have : i ∈ Cr := (hCr i).2 ⟨j, p, q, hop, hi, by tauto⟩
            rw [i1 hir, hc i this]
          · exact i2 hir
      have kp := key p (Or.inl rfl) (by omega)
      have kq := key q (Or.inr rfl) (by omega)
      constructor
      · intro hj'; rw [e1, e2, kp.1 hj', kq.1 hj']
      · intro hj'; rw [e1, e3, kp.2 hj', kq.2 hj']

include hX hY h1 h2 h3 hCr in
theorem corr (out : ℕ → Bool) :
    (∑ w : Wd k, ∑ w' : Wd k, e (out (v (DD H X Y w w') (Fin.last N))) * SG w w') ^ 2 * 2 ^ k ≤
      2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2 * k + 2)) ^ 2 := by
  classical
  let Pi : Finset (Fin (N + 1) → ℕ) := Fintype.piFinset fun i => if i ∈ Cr then range (2 ^ width i) else {0}
  have hPi : (Pi.card : ℤ) = 2 ^ (∑ i ∈ Cr, width i) := by
    rw [Fintype.card_piFinset]
    have : ∀ i, (if i ∈ Cr then range (2 ^ width i) else {0}).card = if i ∈ Cr then 2 ^ width i else 1 := fun i => by split_ifs <;> simp
    rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]
    push_cast; rfl
  let t := tra H X Y v Cr
  have ht : ∀ w w', t w w' ∈ Pi := fun w w' => Fintype.mem_piFinset.2 fun i => by
    dsimp only [t, tra]
    split_ifs
    · exact mem_range.2 (h3 _ _).1
    · simp
  let U : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w => ∃ w', t w w' = π
  let V : (Fin (N + 1) → ℕ) → Finset (Wd k) := fun π => univ.filter fun w' => ∃ w, t w w' = π
  have rect : ∀ π w w', w ∈ U π → w' ∈ V π → t w w' = π := by
    intro π w w' hw hw'
    obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
    obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
    have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' a' (ha'.trans ha.symm) (N + 1)
    funext i
    have c := cp i i.isLt
    have r1 : t w a' i = π i := by rw [ha']
    have r2 : t a w' i = π i := by rw [ha]
    dsimp only [t, tra] at r1 r2 ⊢
    split_ifs at r1 r2 ⊢ with hi
    · by_cases hr : i ∈ region
      · rw [c.1 hr]; exact r1
      · rw [c.2 hr]; exact r2
    · exact r1
  have mem : ∀ π w w', (w ∈ U π ∧ w' ∈ V π) ↔ t w w' = π := fun π w w' =>
    ⟨fun h => rect π w w' h.1 h.2, fun h => ⟨mem_filter.2 ⟨mem_univ _, w', h⟩, mem_filter.2 ⟨mem_univ _, w, h⟩⟩⟩
  let F : Wd k → Wd k → ℤ := fun w w' => e (out (v (DD H X Y w w') (Fin.last N))) * SG w w'
  let Zz : (Fin (N + 1) → ℕ) → ℤ := fun π => ∑ w ∈ U π, ∑ w' ∈ V π, F w w'
  have split : ∀ f : Wd k → Wd k → ℤ, ∑ w, ∑ w', f w w' = ∑ π ∈ Pi, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' := by
    intro f
    have e1 : ∀ π, ∑ w ∈ U π, ∑ w' ∈ V π, f w w' = ∑ w, ∑ w', if t w w' = π then f w w' else 0 := by
      intro π
      rw [← sum_subset (subset_univ (U π))]
      · refine sum_congr rfl fun w hw => ?_
        rw [← sum_subset (subset_univ (V π))]
        · exact sum_congr rfl fun w' hw' => by rw [if_pos (rect π w w' hw hw')]
        · intro w' _ hn
          rw [if_neg fun h => hn ((mem π w w').2 h).2]
      · intro w _ hn
        exact sum_eq_zero fun w' _ => by rw [if_neg fun h => hn ((mem π w w').2 h).1]
    rw [sum_congr rfl fun π _ => e1 π, sum_comm (s := Pi)]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm (s := Pi)]
    refine sum_congr rfl fun w' _ => ?_
    rw [sum_ite_eq, if_pos (ht w w')]
  have hZ : ∀ π, Zz π ^ 2 ≤ 2 ^ (k + 2) * ((U π).card * (V π).card) := by
    intro π
    by_cases hl : Fin.last N ∈ region
    · let g : Wd k → ℤ := fun w => if h : ∃ w', t w w' = π then e (out (v (DD H X Y w h.choose) (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w * SG w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw).2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a, ha⟩ := (mem_filter.1 hw').2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w a w' hx.choose (hx.choose_spec.trans ha.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.1 hl]
      rw [this]; exact rectRow _ _ g hg
    · let g : Wd k → ℤ := fun w' => if h : ∃ w, t w w' = π then e (out (v (DD H X Y h.choose w') (Fin.last N))) else 1
      have hg : ∀ w, g w = 1 ∨ g w = -1 := fun w => by dsimp only [g]; split_ifs; exacts [e_pm _, Or.inl rfl]
      have : Zz π = ∑ w ∈ U π, ∑ w' ∈ V π, g w' * SG w w' := by
        refine sum_congr rfl fun w hw => sum_congr rfl fun w' hw' => ?_
        have hx := (mem_filter.1 hw').2
        dsimp only [F, g]
        rw [dif_pos hx]
        obtain ⟨a', ha'⟩ := (mem_filter.1 hw).2
        have cp := cut_paste A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr w hx.choose w' a' (ha'.trans hx.choose_spec.symm) (N + 1) (Fin.last N) (Fin.last N).isLt
        rw [cp.2 hl]
      rw [this]; exact rectCol _ _ g hg
  have hcs := sum_mul_sq_le_sq_mul_sq Pi (fun _ => (1 : ℤ)) Zz
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hPi] at hcs
  have hcount : ∑ π ∈ Pi, ((U π).card * (V π).card : ℤ) = 2 ^ (2 * k + 2) := by
    have := split (fun _ _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [← this]
    simp [Fintype.card_prod]
    ring
  have htot : ∑ w : Wd k, ∑ w' : Wd k, F w w' = ∑ π ∈ Pi, Zz π := split F
  change (∑ w : Wd k, ∑ w' : Wd k, F w w') ^ 2 * 2 ^ k ≤ _
  rw [htot]
  have hs : ∑ π ∈ Pi, Zz π ^ 2 ≤ 2 ^ (k + 2) * 2 ^ (2 * k + 2) := by
    rw [← hcount, mul_sum]; exact sum_le_sum fun π _ => hZ π
  have p1 : (0 : ℤ) ≤ 2 ^ (∑ i ∈ Cr, width i) := by positivity
  have p2 : (0 : ℤ) ≤ 2 ^ k := by positivity
  calc (∑ π ∈ Pi, Zz π) ^ 2 * 2 ^ k ≤ (2 ^ (∑ i ∈ Cr, width i) * ∑ π ∈ Pi, Zz π ^ 2) * 2 ^ k := mul_le_mul_of_nonneg_right hcs p2
    _ ≤ (2 ^ (∑ i ∈ Cr, width i) * (2 ^ (k + 2) * 2 ^ (2 * k + 2))) * 2 ^ k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs p1) p2
    _ = 2 ^ (∑ i ∈ Cr, width i) * (2 ^ (2 * k + 2)) ^ 2 := by ring

include hX hY h1 h2 h3 hCr in
theorem agree (out : ℕ → Bool) (a : ℕ) (ha : 0 < a) (hcost : 8 * a ^ 2 * 2 ^ (∑ i ∈ Cr, width i) < 2 ^ k) :
    4 * a * ((univ : Finset (Wd k × Wd k)).filter fun z => (out (v (DD H X Y z.1 z.2) (Fin.last N)) = true ↔ SG z.1 z.2 = -1)).card ≤ (2 * a + 1) * 2 ^ (2 * k + 2) := by
  have hc := corr A B H X Y hX hY op region width leaf join v h1 h2 h3 Cr hCr out
  have hS : ∑ w : Wd k, ∑ w' : Wd k, e (out (v (DD H X Y w w') (Fin.last N))) * SG w w' =
      2 * (((univ : Finset (Wd k × Wd k)).filter fun z => (out (v (DD H X Y z.1 z.2) (Fin.last N)) = true ↔ SG z.1 z.2 = -1)).card : ℤ) - 2 ^ (2 * k + 2) := by
    rw [← Fintype.sum_prod_type', card_filter]
    push_cast
    have hn : (2 : ℤ) ^ (2 * k + 2) = ∑ z : Wd k × Wd k, 1 := by simp [Fintype.card_prod]; ring
    rw [hn, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases SG_pm z.1 z.2 with hs | hs <;> cases ho : out (v (DD H X Y z.1 z.2) (Fin.last N)) <;> simp [hs, e]
  rw [hS] at hc
  set g := ((univ : Finset (Wd k × Wd k)).filter fun z => (out (v (DD H X Y z.1 z.2) (Fin.last N)) = true ↔ SG z.1 z.2 = -1)).card
  have hcost' : (8 * (a : ℤ) ^ 2 * 2 ^ (∑ i ∈ Cr, width i)) < 2 ^ k := by exact_mod_cast hcost
  have hpos : (0 : ℤ) < 2 ^ (∑ i ∈ Cr, width i) := by positivity
  have hT : (0 : ℤ) < 2 ^ (2 * k + 2) := by positivity
  set T : ℤ := 2 ^ (2 * k + 2)
  set c : ℤ := 2 ^ (∑ i ∈ Cr, width i)
  have h4 : (2 * (g : ℤ) - T) ^ 2 * (8 * (a : ℤ) ^ 2) ≤ T ^ 2 := by
    have : ((2 * (g : ℤ) - T) ^ 2 * (8 * (a : ℤ) ^ 2)) * c ≤ T ^ 2 * c := by
      have := mul_le_mul_of_nonneg_left hcost'.le (sq_nonneg (2 * (g : ℤ) - T))
      nlinarith
    exact le_of_mul_le_mul_right this hpos
  have h5 : 2 * (a : ℤ) * (2 * (g : ℤ) - T) ≤ T := by
    refine abs_le_of_sq_le_sq' ?_ hT.le |>.2
    nlinarith [sq_nonneg ((2 * (g : ℤ) - T) * a)]
  have hfin : (4 * a * g : ℤ) ≤ (2 * a + 1) * 2 ^ (2 * k + 2) := by change _ ≤ (2 * (a : ℤ) + 1) * T; nlinarith
  exact_mod_cast hfin

end Proto
end PEqualNP.Outside.L_lib_2935

namespace PEqualNP.Outside.L_lib_2935
open Finset

theorem c4_ex {n : ℕ} (hn : 1024 ≤ n) (A : Finset (Fin n × Fin n)) (hA : n * n ≤ 3 * A.card) (UL UR : Finset (Fin n))
    (hU : 50 * (UL.card + UR.card) ≤ n) :
    ∃ l1 l2 r1 r2 : Fin n, l1 ≠ l2 ∧ r1 ≠ r2 ∧ l1 ∉ UL ∧ l2 ∉ UL ∧ r1 ∉ UR ∧ r2 ∉ UR ∧
      (l1, r1) ∈ A ∧ (l1, r2) ∈ A ∧ (l2, r1) ∈ A ∧ (l2, r2) ∈ A := by
  classical
  let A' := A.filter fun x => x.1 ∉ UL ∧ x.2 ∉ UR
  have hA' : A.card ≤ A'.card + (UL.card + UR.card) * n := by
    have : A ⊆ A' ∪ (UL ×ˢ univ ∪ univ ×ˢ UR) := by
      intro x hx
      by_cases h1 : x.1 ∈ UL
      · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨h1, mem_univ _⟩))
      · by_cases h2 : x.2 ∈ UR
        · exact mem_union_right _ (mem_union_right _ (mem_product.2 ⟨mem_univ _, h2⟩))
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h1, h2⟩)
    have h := (card_le_card this).trans (card_union_le _ _)
    have h' := card_union_le (UL ×ˢ (univ : Finset (Fin n))) ((univ : Finset (Fin n)) ×ˢ UR)
    rw [card_product, card_product, card_univ, Fintype.card_fin] at h'
    nlinarith
  by_contra hno
  push Not at hno
  let d : Fin n → ℕ := fun l => (A'.filter fun x => x.1 = l).card
  have hsum : ∑ l, d l = A'.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  have hd : ∀ l, d l = (univ.filter fun r => (l, r) ∈ A').card := by
    intro l
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← h2]; exact h1
    · intro x hx y hy e
      exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e
    · intro r hr
      exact ⟨(l, r), mem_filter.2 ⟨(mem_filter.1 hr).2, rfl⟩, rfl⟩
  have hsq : ∑ l, d l ^ 2 ≤ A'.card + n * n := by
    have h1 : ∀ l, d l ^ 2 = ∑ z : Fin n × Fin n, if (l, z.1) ∈ A' ∧ (l, z.2) ∈ A' then 1 else 0 := by
      intro l
      rw [hd, sq, ← card_product, card_eq_sum_ones, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext z; simp
    rw [sum_congr rfl fun l _ => h1 l, sum_comm]
    have h2 : ∀ z : Fin n × Fin n, (∑ l, if (l, z.1) ∈ A' ∧ (l, z.2) ∈ A' then 1 else 0) ≤ (if z.1 = z.2 then ∑ l, (if (l, z.1) ∈ A' then 1 else 0) else 0) + 1 := by
      intro z
      by_cases hz : z.1 = z.2
      · rw [if_pos hz, ← hz]; simp
      · rw [if_neg hz, zero_add, ← card_filter]
        refine card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        obtain ⟨a1, a2⟩ := (mem_filter.1 ha).2
        obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
        have m1 := mem_filter.1 a1; have m2 := mem_filter.1 a2; have m3 := mem_filter.1 b1; have m4 := mem_filter.1 b2
        exact hno a b z.1 z.2 hab hz m1.2.1 m3.2.1 m1.2.2 m2.2.2 m1.1 m2.1 m3.1 m4.1
    refine (sum_le_sum fun z _ => h2 z).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ (by simp [Fintype.card_prod])
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [sum_comm, ← hsum]
    refine le_of_eq (sum_congr rfl fun l _ => ?_)
    rw [hd, card_filter]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℕ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hle : A'.card ≤ n * n := by
    have := card_le_univ A'; rwa [Fintype.card_prod, Fintype.card_fin] at this
  have e1 : n * n ≤ 4 * A'.card := by nlinarith
  have e2 : A'.card ^ 2 ≤ n * (2 * (n * n)) := hcs.trans (Nat.mul_le_mul_left _ (hsq.trans (by omega)))
  have e3 : (n * n) ^ 2 ≤ 16 * A'.card ^ 2 := by nlinarith
  have e4 : (n * n) ^ 2 ≤ 32 * (n * (n * n)) := by linarith
  have e5 : 1024 * (n * (n * n)) ≤ (n * n) ^ 2 := by
    have : (n * n) ^ 2 = n * (n * (n * n)) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hn
  have e6 : 0 < n * (n * n) := by positivity
  omega

theorem c4_family {n : ℕ} (hn : 1024 ≤ n) (Q : ℕ → Finset (Fin n × Fin n)) (hQ : ∀ T, n * n ≤ 3 * (Q T).card) (s t : Fin n) (M : ℕ)
    (hM : 200 * M ≤ n + 100) :
    ∃ lc rc : ℕ → Bool → Fin n, (∀ T < M, ∀ a b, (lc T a, rc T b) ∈ Q T) ∧
      (∀ T < M, ∀ a, lc T a ≠ s ∧ rc T a ≠ t) ∧
      (∀ T < M, ∀ T' < M, ∀ a b, lc T a = lc T' b → T = T' ∧ a = b) ∧
      (∀ T < M, ∀ T' < M, ∀ a b, rc T a = rc T' b → T = T' ∧ a = b) := by
  classical
  induction M with
  | zero => exact ⟨fun _ _ => s, fun _ _ => t, fun T h => by omega, fun T h => by omega, fun T h => by omega, fun T h => by omega⟩
  | succ M ih =>
    obtain ⟨lc, rc, i1, i2, i3, i4⟩ := ih (by omega)
    let UL : Finset (Fin n) := insert s ((range M ×ˢ univ).image fun z => lc z.1 z.2)
    let UR : Finset (Fin n) := insert t ((range M ×ˢ univ).image fun z => rc z.1 z.2)
    have cL : UL.card ≤ 2 * M + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
      rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_comm]
    have cR : UR.card ≤ 2 * M + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
      rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_comm]
    obtain ⟨l1, l2, r1, r2, hl, hr, a1, a2, a3, a4, b1, b2, b3, b4⟩ := c4_ex hn (Q M) (hQ M) UL UR (by omega)
    have nL : ∀ l, l ∉ UL → l ≠ s ∧ ∀ T < M, ∀ a, lc T a ≠ l := fun l h =>
      ⟨fun e => h (e ▸ mem_insert_self _ _), fun T hT a e => h (mem_insert_of_mem (mem_image.2 ⟨(T, a), by simpa using hT, e⟩))⟩
    have nR : ∀ l, l ∉ UR → l ≠ t ∧ ∀ T < M, ∀ a, rc T a ≠ l := fun l h =>
      ⟨fun e => h (e ▸ mem_insert_self _ _), fun T hT a e => h (mem_insert_of_mem (mem_image.2 ⟨(T, a), by simpa using hT, e⟩))⟩
    let L : Bool → Fin n := fun b => if b then l2 else l1
    let R : Bool → Fin n := fun b => if b then r2 else r1
    have Lm : ∀ b, L b ∉ UL := by intro b; cases b <;> simp [L, a1, a2]
    have Rm : ∀ b, R b ∉ UR := by intro b; cases b <;> simp [R, a3, a4]
    have Li : ∀ a b, L a = L b → a = b := by intro a b; cases a <;> cases b <;> simp [L, hl, hl.symm]
    have Ri : ∀ a b, R a = R b → a = b := by intro a b; cases a <;> cases b <;> simp [R, hr, hr.symm]
    refine ⟨Function.update lc M L, Function.update rc M R, fun T hT a b => ?_, fun T hT a => ?_, fun T hT T' hT' a b e => ?_, fun T hT T' hT' a b e => ?_⟩
    · by_cases h : T = M
      · subst h
        rw [Function.update_self, Function.update_self]
        cases a <;> cases b <;> simp [L, R, b1, b2, b3, b4]
      · rw [Function.update_of_ne h, Function.update_of_ne h]; exact i1 T (by omega) a b
    · by_cases h : T = M
      · subst h
        rw [Function.update_self, Function.update_self]
        exact ⟨(nL _ (Lm a)).1, (nR _ (Rm a)).1⟩
      · rw [Function.update_of_ne h, Function.update_of_ne h]; exact i2 T (by omega) a
    · by_cases h : T = M <;> by_cases h' : T' = M
      · subst h; subst h'
        rw [Function.update_self] at e
        exact ⟨rfl, Li _ _ e⟩
      · subst h
        rw [Function.update_self, Function.update_of_ne h'] at e
        exact absurd e.symm ((nL _ (Lm a)).2 T' (by omega) b)
      · subst h'
        rw [Function.update_self, Function.update_of_ne h] at e
        exact absurd e ((nL _ (Lm b)).2 T (by omega) a)
      · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
        exact i3 T (by omega) T' (by omega) a b e
    · by_cases h : T = M <;> by_cases h' : T' = M
      · subst h; subst h'
        rw [Function.update_self] at e
        exact ⟨rfl, Ri _ _ e⟩
      · subst h
        rw [Function.update_self, Function.update_of_ne h'] at e
        exact absurd e.symm ((nR _ (Rm a)).2 T' (by omega) b)
      · subst h'
        rw [Function.update_self, Function.update_of_ne h] at e
        exact absurd e ((nR _ (Rm b)).2 T (by omega) a)
      · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
        exact i4 T (by omega) T' (by omega) a b e

theorem ext_inj {n N : ℕ} (hN : N ≤ n) (C : Finset ℕ) (hC : C ⊆ range N) (g : ℕ → Fin n) (hg : Set.InjOn g C) :
    ∃ ψ : ℕ → Fin n, Set.InjOn ψ (range N) ∧ ∀ x ∈ C, ψ x = g x := by
  classical
  have key : ∀ F : Finset ℕ, F ⊆ range N → Disjoint F C → ∃ ψ : ℕ → Fin n, Set.InjOn ψ ((C ∪ F : Finset ℕ) : Set ℕ) ∧ ∀ x ∈ C, ψ x = g x := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _ _; exact ⟨g, by simpa using hg, fun _ _ => rfl⟩
    | @insert a F ha ih =>
      intro hF hd
      obtain ⟨ψ, h1, h2⟩ := ih (fun x hx => hF (mem_insert_of_mem hx)) (disjoint_of_subset_left (subset_insert _ _) hd)
      have haC : a ∉ C := disjoint_left.1 hd (mem_insert_self _ _)
      have haU : a ∉ C ∪ F := by rw [mem_union, not_or]; exact ⟨haC, ha⟩
      have hlt : ((C ∪ F).image ψ).card < Fintype.card (Fin n) := by
        refine lt_of_le_of_lt card_image_le ?_
        have : (insert a (C ∪ F)).card ≤ (range N).card := card_le_card (insert_subset (hF (mem_insert_self _ _)) (union_subset hC fun x hx => hF (mem_insert_of_mem hx)))
        rw [card_insert_of_notMem haU, card_range] at this
        rw [Fintype.card_fin]; omega
      obtain ⟨z, hz⟩ : ∃ z, z ∉ (C ∪ F).image ψ := by
        by_contra hall
        push Not at hall
        have : (univ : Finset (Fin n)).card ≤ _ := card_le_card fun z _ => hall z
        rw [card_univ] at this; omega
      refine ⟨Function.update ψ a z, ?_, fun x hx => ?_⟩
      · intro x hx y hy e
        have mx : x = a ∨ x ∈ C ∪ F := by
          have := mem_coe.1 hx
          rw [union_insert] at this; exact mem_insert.1 this
        have my : y = a ∨ y ∈ C ∪ F := by
          have := mem_coe.1 hy
          rw [union_insert] at this; exact mem_insert.1 this
        have ne : ∀ x ∈ C ∪ F, x ≠ a := fun x hx e => haU (e ▸ hx)
        rcases mx with mx | mx <;> rcases my with my | my
        · rw [mx, my]
        · rw [mx, Function.update_self, Function.update_of_ne (ne y my)] at e
          exact absurd (mem_image.2 ⟨y, my, e.symm⟩) hz
        · rw [my, Function.update_self, Function.update_of_ne (ne x mx)] at e
          exact absurd (mem_image.2 ⟨x, mx, e⟩) hz
        · rw [Function.update_of_ne (ne x mx), Function.update_of_ne (ne y my)] at e
          exact h1 (mem_coe.2 mx) (mem_coe.2 my) e
      · rw [Function.update_of_ne (fun e => haC (by rw [← e]; exact hx))]; exact h2 x hx
  obtain ⟨ψ, h1, h2⟩ := key (range N \ C) sdiff_subset sdiff_disjoint
  refine ⟨ψ, ?_, h2⟩
  rwa [union_sdiff_of_subset hC] at h1

theorem good_iff {n : ℕ} (D : Finset (Fin n × Fin n)) (s t : Fin n) (len : ℕ) (hodd : len % 2 = 1) (f : Bool → ℕ → Fin n ⊕ Fin n)
    (inj : ∀ j p j' p', p ≤ len → p' ≤ len → f j p = f j' p' → j = j' ∧ p = p')
    (hs : f false 0 = Sum.inl s) (jt : Bool) (ht : f jt len = Sum.inr t)
    (hadj : ∀ j p, p < len → ∃ x ∈ D, (f j p = Sum.inl x.1 ∧ f j (p + 1) = Sum.inr x.2) ∨ (f j p = Sum.inr x.2 ∧ f j (p + 1) = Sum.inl x.1))
    (hcard : D.card ≤ 2 * len) :
    (∃ (c p : Fin 3) (l r : Fin n → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧ (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ x ∈ D, l x.1 ≠ r x.2) ↔ jt = true := by
  classical
  haveI : Nonempty (Fin n × Fin n) := ⟨(s, t)⟩
  choose! ed hed1 hed2 using hadj
  constructor
  · rintro ⟨c, p0, l, r, hcp, hls, hrt, hc, hD⟩
    by_contra hj
    have hj : jt = false := by simpa using hj
    subst hj
    let col : Fin n ⊕ Fin n → Fin 3 := Sum.elim l r
    have hcol : ∀ p ≤ len, (col (f false p) = p0) ↔ p % 2 = 1 := by
      intro p
      induction p with
      | zero => intro _; rw [hs]; simp [col, hls]
      | succ p ih =>
        intro hp
        have h1 := ih (by omega)
        have hne : col (f false p) ≠ col (f false (p + 1)) := by
          rcases hed2 false p (by omega) with ⟨a, b⟩ | ⟨a, b⟩
          · rw [a, b]; exact hD _ (hed1 false p (by omega))
          · rw [a, b]; exact (hD _ (hed1 false p (by omega))).symm
        have nc : ∀ v, col v ≠ c := by intro v; cases v <;> simp [col, hc]
        have n1 := nc (f false p); have n2 := nc (f false (p + 1))
        generalize col (f false p) = a at *
        generalize col (f false (p + 1)) = b at *
        by_cases hpo : p % 2 = 1
        · have := h1.2 hpo
          subst this
          constructor
          · intro e; exact absurd e.symm hne
          · intro e; omega
        · have ha : a ≠ p0 := fun e => hpo (h1.1 e)
          have : b = p0 := by
            clear nc h1 ih hls hrt hc hD
            revert hcp hne n1 n2 ha
            revert a b c p0
            decide
          exact ⟨fun _ => by omega, fun _ => this⟩
    have := (hcol len le_rfl).2 hodd
    rw [ht] at this
    exact hrt this
  · intro hj
    subst hj
    let P1 : Finset (Fin n ⊕ Fin n) := ((range (len + 1)).filter fun p => p % 2 = 1).image (f false) ∪ ((range (len + 1)).filter fun p => p % 2 = 0).image (f true)
    have mP : ∀ j p, p ≤ len → (f j p ∈ P1 ↔ (p % 2 = 1 ↔ j = false)) := by
      intro j p hp
      simp only [P1, mem_union, mem_image, mem_filter, mem_range]
      constructor
      · rintro (⟨p', ⟨h1, h2⟩, e⟩ | ⟨p', ⟨h1, h2⟩, e⟩)
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) hp e
          subst e1; subst e2; simp [h2]
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) hp e
          subst e1; subst e2; simp [h2]
      · intro h
        cases j
        · left; exact ⟨p, ⟨by omega, by simpa using h⟩, rfl⟩
        · right; refine ⟨p, ⟨by omega, ?_⟩, rfl⟩
          have : ¬ p % 2 = 1 := by simpa using h
          omega
    have all : ∀ x ∈ D, ∃ j p, p < len ∧ ed j p = x := by
      let I : Finset (Bool × ℕ) := univ ×ˢ range len
      have hinj : Set.InjOn (fun z : Bool × ℕ => ed z.1 z.2) I := by
        rintro ⟨j, p⟩ hz ⟨j', p'⟩ hz' e
        have hp : p < len := by simpa [I] using hz
        have hp' : p' < len := by simpa [I] using hz'
        dsimp only at e
        have q1 := hed2 j p hp
        have q2 := hed2 j' p' hp'
        rw [← e] at q2
        rcases q1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q2 with ⟨a', b'⟩ | ⟨a', b'⟩
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
          rw [e1, e2]
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
          obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
          omega
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
          obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
          omega
        · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
          rw [e1, e2]
      have hsub : I.image (fun z => ed z.1 z.2) ⊆ D := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
        exact hed1 _ _ (by simpa [I] using hz)
      have hc : (I.image fun z => ed z.1 z.2).card = 2 * len := by
        rw [card_image_of_injOn hinj]; simp [I]
      have heq := eq_of_subset_of_card_le hsub (by rw [hc]; exact hcard)
      intro x hx
      rw [← heq] at hx
      obtain ⟨z, hz, e⟩ := mem_image.1 hx
      exact ⟨z.1, z.2, by simpa [I] using hz, e⟩
    refine ⟨2, 1, fun i => if Sum.inl i ∈ P1 then 1 else 0, fun i => if Sum.inr i ∈ P1 then 1 else 0, by decide, ?_, ?_, fun i => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · have := mP false 0 (by omega)
      rw [hs] at this
      dsimp only
      rw [if_neg (fun h => by have := this.1 h; simp at this)]; decide
    · have := mP true len le_rfl
      rw [ht] at this
      dsimp only
      rw [if_neg (fun h => by have := this.1 h; simp [hodd] at this)]; decide
    · dsimp only; split_ifs <;> decide
    · dsimp only; split_ifs <;> decide
    · obtain ⟨j, p, hp, rfl⟩ := all x hx
      have m1 := mP j p (by omega)
      have m2 := mP j (p + 1) (by omega)
      have hx : (f j p ∈ P1) ↔ ¬ (f j (p + 1) ∈ P1) := by
        rw [m1, m2]
        cases j <;> simp <;> omega
      rcases hed2 j p hp with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b] at hx
        dsimp only
        by_cases h : Sum.inl (ed j p).1 ∈ P1
        · rw [if_pos h, if_neg (hx.1 h)]; decide
        · rw [if_neg h, if_pos (by by_contra h'; exact h (hx.2 h'))]; decide
      · rw [a, b] at hx
        dsimp only
        by_cases h : Sum.inr (ed j p).2 ∈ P1
        · rw [if_pos h, if_neg (hx.1 h)]; decide
        · rw [if_neg h, if_pos (by by_contra h'; exact h (hx.2 h'))]; decide

end PEqualNP.Outside.L_lib_2935

namespace PEqualNP.Outside.L_lib_2935
open Finset

def sdB : List Bool := [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false]
def sdT : List Bool := [true, true, false, false, true, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true]
def hB : List (ℕ × ℕ) := [(0, 14), (15, 14), (15, 16), (4, 16), (1, 17), (8, 17), (9, 2), (19, 18), (19, 20), (21, 20), (21, 22), (23, 22), (23, 24), (25, 24), (25, 26), (27, 26), (27, 28), (29, 28), (29, 30), (31, 30), (31, 32), (33, 32), (33, 3), (5, 10), (35, 34), (35, 36), (37, 36), (37, 38), (39, 38), (39, 40), (41, 40), (41, 42), (43, 42), (43, 44), (45, 44), (45, 6), (12, 7), (46, 11), (46, 47), (13, 47)]
def hT : List (ℕ × ℕ) := [(0, 10), (1, 11), (4, 2), (5, 3), (12, 6), (12, 13), (14, 13), (14, 15), (16, 15), (16, 17), (18, 17), (18, 19), (20, 19), (20, 21), (22, 21), (22, 23), (24, 23), (24, 8), (25, 7), (25, 26), (27, 26), (27, 28), (29, 28), (29, 30), (31, 30), (31, 32), (33, 32), (33, 34), (35, 34), (35, 36), (37, 36), (37, 9)]
def enB (b : Bool) : ℕ := if b then 34 else 18
def enT (b : Bool) : ℕ := if b then 11 else 10
def sgB : Bool → Bool → Bool → List ℕ
  | false, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 10, 5, 7, 12]
  | false, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 11, 46, 47, 13]
  | false, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 1, 17, 8, 11, 46, 47, 13]
  | false, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 4, 16, 15, 14, 0, 2, 9, 10, 5, 7, 12]
  | true, false, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, false, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 8, 17, 1, 2, 9, 11, 46, 47, 13]
  | true, true, false => [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 3, 0, 14, 15, 16, 4, 7, 12]
  | true, true, true => [34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 6, 5, 10, 9, 2, 1, 17, 8, 11, 46, 47, 13]

def sgT : Bool → Bool → Bool → List ℕ
  | false, false, false => [10, 0, 2, 4, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 8]
  | false, false, true => [11, 1, 3, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 9]
  | false, true, false => [10, 0, 2, 4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 9]
  | false, true, true => [11, 1, 3, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 8]
  | true, false, false => [10, 0, 3, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 9]
  | true, false, true => [11, 1, 2, 4, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 8]
  | true, true, false => [10, 0, 3, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 8]
  | true, true, true => [11, 1, 2, 4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 9]

def nb (b : Bool) : ℕ := if b then 1 else 0
theorem nb_lt (b : Bool) : nb b < 2 := by cases b <;> decide
theorem nb_inj {a b : Bool} (h : nb a = nb b) : a = b := by revert h; cases a <;> cases b <;> decide

theorem B_len : ∀ x y b, (sgB x y b).length = 24 := by decide
theorem T_len : ∀ x y b, (sgT x y b).length = 19 := by decide
theorem B_lt : ∀ x y b, ∀ r < 24, (sgB x y b).getD r 0 < 48 := by decide
theorem T_lt : ∀ x y b, ∀ r < 19, (sgT x y b).getD r 0 < 38 := by decide
theorem B_inj : ∀ x y b b', ∀ r < 24, ∀ r' < 24, (sgB x y b).getD r 0 = (sgB x y b').getD r' 0 → b = b' ∧ r = r' := by decide +kernel
theorem T_inj : ∀ x y b b', ∀ r < 19, ∀ r' < 19, (sgT x y b).getD r 0 = (sgT x y b').getD r' 0 → b = b' ∧ r = r' := by decide +kernel
theorem B_first : ∀ x y b, (sgB x y b).getD 0 0 = enB b := by decide
theorem T_first : ∀ x y b, (sgT x y b).getD 0 0 = enT b := by decide
theorem B_last : ∀ x y b, (sgB x y b).getD 23 0 = 12 + nb (xor b (!x && y)) := by decide
theorem T_last : ∀ x y b, (sgT x y b).getD 18 0 = 8 + nb (xor b (xor x y)) := by decide
theorem B_adj : ∀ x y b, ∀ r < 23, let u := (sgB x y b).getD r 0; let v := (sgB x y b).getD (r + 1) 0
    sdB.getD v false = !(sdB.getD u false) ∧ let a := if sdB.getD u false then u else v; let c := if sdB.getD u false then v else u
    ((a, c) ∈ hB ∨ ∃ q < 3, ∃ ε : Bool, a = 4 * q + nb ε ∧ c = 4 * q + 2 + nb (xor ε (if q = 2 then y else x))) := by decide +kernel
theorem T_adj : ∀ x y b, ∀ r < 18, let u := (sgT x y b).getD r 0; let v := (sgT x y b).getD (r + 1) 0
    sdT.getD v false = !(sdT.getD u false) ∧ let a := if sdT.getD u false then u else v; let c := if sdT.getD u false then v else u
    ((a, c) ∈ hT ∨ ∃ q < 2, ∃ ε : Bool, a = 4 * q + nb ε ∧ c = 4 * q + 2 + nb (xor ε (if q = 1 then y else x))) := by decide +kernel
theorem hB_c : ∀ z ∈ hB, z.1 < 48 ∧ z.2 < 48 ∧ ¬ (z.1 < 12 ∧ z.2 < 12 ∧ z.1 / 4 = z.2 / 4) := by decide
theorem hT_c : ∀ z ∈ hT, z.1 < 38 ∧ z.2 < 38 ∧ ¬ (z.1 < 8 ∧ z.2 < 8 ∧ z.1 / 4 = z.2 / 4) := by decide
theorem enB_c : ∀ b, 12 ≤ enB b ∧ enB b < 48 ∧ sdB.getD (enB b) false = false := by decide
theorem enT_c : ∀ b, 8 ≤ enT b ∧ enT b < 38 ∧ sdT.getD (enT b) false = false := by decide
theorem sd_port : ∀ b, sdB.getD (12 + nb b) false = true := by decide
theorem sd_end : ∀ b, sdT.getD (8 + nb b) false = false := by decide

def off (i : ℕ) : ℕ := 2 + 48 * i
def pt (i : ℕ) (b : Bool) : ℕ := if i = 0 then nb b else off (i - 1) + (12 + nb b)

def hE (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k).biUnion fun i => hB.toFinset.image (fun z => (off i + z.1, off i + z.2)) ∪ univ.image fun b => (pt i b, off i + enB b)) ∪
  (hT.toFinset.image (fun z => (off k + z.1, off k + z.2)) ∪ univ.image fun b => (pt k b, off k + enT b))

theorem hE_card (k : ℕ) : (hE k).card ≤ 42 * k + 34 := by
  unfold hE
  have hb : hB.toFinset.card ≤ 40 := by decide
  have ht : hT.toFinset.card ≤ 32 := by decide
  have hu : ∀ g : Bool → ℕ × ℕ, ((univ : Finset Bool).image g).card ≤ 2 := fun g => card_image_le.trans (by rw [card_univ, Fintype.card_bool])
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    have : ∀ i ∈ range k, (hB.toFinset.image (fun z => (off i + z.1, off i + z.2)) ∪ univ.image fun b => (pt i b, off i + enB b)).card ≤ 42 := fun i _ =>
      (card_union_le _ _).trans (add_le_add (card_image_le.trans hb) (hu _))
    have := sum_le_sum this
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  · exact (card_union_le _ _).trans (add_le_add (card_image_le.trans ht) (hu _))

def own (k T : ℕ) : Prop := T % 3 = 2 ∨ T = 3 * k + 1
instance (k T : ℕ) : Decidable (own k T) := by unfold own; infer_instance
def lid (T : ℕ) (ε : Bool) : ℕ := off (T / 3) + (4 * (T % 3) + nb ε)
def rid (T : ℕ) (ε : Bool) : ℕ := off (T / 3) + (4 * (T % 3) + 2 + nb ε)

theorem hE_not (k : ℕ) (z : ℕ × ℕ) (hz : z ∈ hE k) (T : ℕ) (hT : T < 3 * k + 2) (a b : Bool) : z ≠ (lid T a, rid T b) := by
  intro e
  have na := nb_lt a; have nbb := nb_lt b
  have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e1 : z.1 = lid T a := by rw [e]
  have e2 : z.2 = rid T b := by rw [e]
  unfold lid rid off at *
  unfold hE at hz
  rcases mem_union.1 hz with h | h
  · obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
    rcases mem_union.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, c3⟩ := hB_c y (List.mem_toFinset.1 hy)
      unfold off at e1 e2
      dsimp only at e1 e2
      have : i = T / 3 := by omega
      subst this
      exact c3 (by omega)
    · obtain ⟨y, _, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, _⟩ := enB_c y
      unfold off at e2
      dsimp only at e2
      have : i = T / 3 := by omega
      omega
  · rcases mem_union.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, c3⟩ := hT_c y (List.mem_toFinset.1 hy)
      unfold off at e1 e2
      dsimp only at e1 e2
      have : k = T / 3 := by omega
      exact c3 (by omega)
    · obtain ⟨y, _, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, _⟩ := enT_c y
      unfold off at e2
      dsimp only at e2
      have : k = T / 3 := by omega
      omega

theorem hE_lt (k : ℕ) (z : ℕ × ℕ) (hz : z ∈ hE k) : z.1 < 48 * k + 40 ∧ z.2 < 48 * k + 40 := by
  have hpt : ∀ i ≤ k, ∀ b, pt i b < 48 * k + 40 := by
    intro i hi b
    have := nb_lt b
    unfold pt off; split_ifs <;> omega
  unfold hE at hz
  rcases mem_union.1 hz with h | h
  · obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
    rw [mem_range] at hi
    rcases mem_union.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, c3⟩ := hB_c y (List.mem_toFinset.1 hy)
      unfold off; dsimp only; omega
    · obtain ⟨y, _, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, _⟩ := enB_c y
      refine ⟨hpt i (by omega) y, ?_⟩
      unfold off; dsimp only; omega
  · rcases mem_union.1 h with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, c3⟩ := hT_c y (List.mem_toFinset.1 hy)
      unfold off; dsimp only; omega
    · obtain ⟨y, _, rfl⟩ := mem_image.1 h
      obtain ⟨c1, c2, _⟩ := enT_c y
      refine ⟨hpt k le_rfl y, ?_⟩
      unfold off; dsimp only; omega

section Path
variable (k : ℕ) (x y : ℕ → Bool) (σ τ : Bool)

def sw : ℕ → Bool
  | 0 => false
  | i + 1 => xor (sw i) (!(x i) && y i)

def gid (j : Bool) (p : ℕ) : ℕ :=
  if p = 0 then nb j else
    off ((p - 1) / 24) + (if (p - 1) / 24 < k then (sgB (x ((p - 1) / 24)) (y ((p - 1) / 24)) (xor j (sw x y ((p - 1) / 24)))).getD ((p - 1) % 24) 0
      else (sgT σ τ (xor j (sw x y k))).getD ((p - 1) % 24) 0)

def sdG (id : ℕ) : Bool := if id < 2 then true else if (id - 2) / 48 < k then sdB.getD ((id - 2) % 48) false else sdT.getD ((id - 2) % 48) false

theorem sdG_B (i v : ℕ) (hi : i < k) (hv : v < 48) : sdG k (off i + v) = sdB.getD v false := by
  unfold sdG off
  have h1 : (2 + 48 * i + v - 2) / 48 = i := by omega
  have h2 : (2 + 48 * i + v - 2) % 48 = v := by omega
  rw [h1, h2, if_neg (by omega), if_pos hi]

theorem sdG_T (v : ℕ) (hv : v < 48) : sdG k (off k + v) = sdT.getD v false := by
  unfold sdG off
  have h1 : (2 + 48 * k + v - 2) / 48 = k := by omega
  have h2 : (2 + 48 * k + v - 2) % 48 = v := by omega
  rw [h1, h2, if_neg (by omega), if_neg (by omega)]

theorem gid_B (j : Bool) (i r : ℕ) (hi : i < k) (hr : r < 24) : gid k x y σ τ j (1 + 24 * i + r) = off i + (sgB (x i) (y i) (xor j (sw x y i))).getD r 0 := by
  unfold gid
  have h1 : (1 + 24 * i + r - 1) / 24 = i := by omega
  have h2 : (1 + 24 * i + r - 1) % 24 = r := by omega
  rw [if_neg (by omega), h1, h2, if_pos hi]

theorem gid_T (j : Bool) (r : ℕ) (hr : r < 24) : gid k x y σ τ j (1 + 24 * k + r) = off k + (sgT σ τ (xor j (sw x y k))).getD r 0 := by
  unfold gid
  have h1 : (1 + 24 * k + r - 1) / 24 = k := by omega
  have h2 : (1 + 24 * k + r - 1) % 24 = r := by omega
  rw [if_neg (by omega), h1, h2, if_neg (by omega)]

theorem gid_0 (j : Bool) : gid k x y σ τ j 0 = nb j := by simp [gid]

theorem pos_cases (p : ℕ) (hp : p ≤ 24 * k + 19) : p = 0 ∨ (∃ i r, i < k ∧ r < 24 ∧ p = 1 + 24 * i + r) ∨ ∃ r < 19, p = 1 + 24 * k + r := by
  rcases Nat.eq_zero_or_pos p with h | h
  · exact Or.inl h
  · by_cases hk : (p - 1) / 24 < k
    · exact Or.inr (Or.inl ⟨(p - 1) / 24, (p - 1) % 24, hk, Nat.mod_lt _ (by norm_num), by omega⟩)
    · exact Or.inr (Or.inr ⟨p - 1 - 24 * k, by omega, by omega⟩)

theorem xor_cancel {a b c : Bool} (h : xor a c = xor b c) : a = b := by revert h; cases a <;> cases b <;> cases c <;> decide

theorem gid_lt (j : Bool) (p : ℕ) (hp : p ≤ 24 * k + 19) : gid k x y σ τ j p < 48 * k + 40 := by
  rcases pos_cases k p hp with h | ⟨i, r, hi, hr, h⟩ | ⟨r, hr, h⟩
  · rw [h, gid_0]; have := nb_lt j; omega
  · rw [h, gid_B k x y σ τ j i r hi hr]
    have := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    unfold off; omega
  · rw [h, gid_T k x y σ τ j r (by omega)]
    have := T_lt σ τ (xor j (sw x y k)) r hr
    unfold off; omega

theorem gid_inj (j j' : Bool) (p p' : ℕ) (hp : p ≤ 24 * k + 19) (hp' : p' ≤ 24 * k + 19) (h : gid k x y σ τ j p = gid k x y σ τ j' p') : j = j' ∧ p = p' := by
  have nj := nb_lt j; have nj' := nb_lt j'
  rcases pos_cases k p hp with a | ⟨i, r, hi, hr, a⟩ | ⟨r, hr, a⟩ <;> rcases pos_cases k p' hp' with a' | ⟨i', r', hi', hr', a'⟩ | ⟨r', hr', a'⟩
  · rw [a, a', gid_0, gid_0] at h; exact ⟨nb_inj h, a.trans a'.symm⟩
  · rw [a, a', gid_0, gid_B _ _ _ _ _ _ _ _ hi' hr'] at h; unfold off at h; omega
  · rw [a, a', gid_0, gid_T _ _ _ _ _ _ _ (by omega)] at h; unfold off at h; omega
  · rw [a, a', gid_0, gid_B _ _ _ _ _ _ _ _ hi hr] at h; unfold off at h; omega
  · rw [a, a', gid_B _ _ _ _ _ _ _ _ hi hr, gid_B _ _ _ _ _ _ _ _ hi' hr'] at h
    have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    have b2 := B_lt (x i') (y i') (xor j' (sw x y i')) r' hr'
    have hii : i = i' := by unfold off at h; omega
    subst hii
    obtain ⟨c1, c2⟩ := B_inj _ _ _ _ r hr r' hr' (Nat.add_left_cancel h)
    exact ⟨xor_cancel c1, by omega⟩
  · rw [a, a', gid_B _ _ _ _ _ _ _ _ hi hr, gid_T _ _ _ _ _ _ _ (by omega)] at h
    have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r hr
    unfold off at h; omega
  · rw [a, a', gid_0, gid_T _ _ _ _ _ _ _ (by omega)] at h; unfold off at h; omega
  · rw [a, a', gid_B _ _ _ _ _ _ _ _ hi' hr', gid_T _ _ _ _ _ _ _ (by omega)] at h
    have b1 := B_lt (x i') (y i') (xor j' (sw x y i')) r' hr'
    unfold off at h; omega
  · rw [a, a', gid_T _ _ _ _ _ _ _ (by omega), gid_T _ _ _ _ _ _ _ (by omega)] at h
    obtain ⟨c1, c2⟩ := T_inj _ _ _ _ r hr r' hr' (Nat.add_left_cancel h)
    exact ⟨xor_cancel c1, by omega⟩

def bt (T : ℕ) : Bool := if T / 3 < k then (if T % 3 = 2 then y (T / 3) else x (T / 3)) else (if T % 3 = 1 then τ else σ)

def Ed (a c : ℕ) : Prop := (a, c) ∈ hE k ∨ ∃ T < 3 * k + 2, ∃ ε : Bool, a = lid T ε ∧ c = rid T (xor ε (bt k x y σ τ T))

theorem gid_adj (hk : 0 < k) (j : Bool) (p : ℕ) (hp : p < 24 * k + 19) :
    sdG k (gid k x y σ τ j (p + 1)) = !(sdG k (gid k x y σ τ j p)) ∧
    Ed k x y σ τ (if sdG k (gid k x y σ τ j p) then gid k x y σ τ j p else gid k x y σ τ j (p + 1))
      (if sdG k (gid k x y σ τ j p) then gid k x y σ τ j (p + 1) else gid k x y σ τ j p) := by
  have entry : ∀ i, i ≤ k → gid k x y σ τ j (24 * i) = pt i (xor j (sw x y i)) ∧ sdG k (gid k x y σ τ j (24 * i)) = true := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [Nat.mul_zero, gid_0]
      refine ⟨by simp [pt, sw], ?_⟩
      unfold sdG; rw [if_pos (nb_lt j)]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e : 24 * (i' + 1) = 1 + 24 * i' + 23 := by omega
      rw [e, gid_B k x y σ τ j i' 23 (by omega) (by omega), B_last]
      have ex : xor (xor j (sw x y i')) (!(x i') && y i') = xor j (sw x y (i' + 1)) := by
        simp only [sw]; cases j <;> cases sw x y i' <;> cases (!(x i') && y i') <;> rfl
      rw [ex]
      refine ⟨by unfold pt; rw [if_neg (by omega), Nat.add_sub_cancel], ?_⟩
      have := nb_lt (xor j (sw x y (i' + 1)))
      rw [sdG_B k i' _ (by omega) (by omega)]
      exact sd_port _
  have first : ∀ i, i ≤ k → ∃ v, gid k x y σ τ j (24 * i + 1) = off i + v ∧ sdG k (off i + v) = false ∧ (pt i (xor j (sw x y i)), off i + v) ∈ hE k := by
    intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · refine ⟨enB (xor j (sw x y i)), ?_, ?_, ?_⟩
      · have := gid_B k x y σ τ j i 0 h (by omega)
        rw [B_first] at this
        rw [← this]; congr 1; omega
      · obtain ⟨_, c2, c3⟩ := enB_c (xor j (sw x y i))
        rw [sdG_B k i _ h c2]; exact c3
      · unfold hE
        exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_range.2 h, mem_union_right _ (mem_image.2 ⟨_, mem_univ _, rfl⟩)⟩)
    · subst h
      refine ⟨enT (xor j (sw x y i)), ?_, ?_, ?_⟩
      · have := gid_T i x y σ τ j 0 (by omega)
        rw [T_first] at this
        rw [← this]; congr 1; omega
      · obtain ⟨_, c2, c3⟩ := enT_c (xor j (sw x y i))
        rw [sdG_T i _ (by omega)]; exact c3
      · unfold hE
        exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨_, mem_univ _, rfl⟩))
  by_cases hm : p % 24 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, p = 24 * i := ⟨p / 24, by omega⟩
    have hi : i ≤ k := by omega
    obtain ⟨e1, e2⟩ := entry i hi
    obtain ⟨v, f1, f2, f3⟩ := first i hi
    rw [e2, if_pos rfl, if_pos rfl, f1, f2, e1]
    exact ⟨rfl, Or.inl f3⟩
  · by_cases hi : p / 24 < k
    · let i := p / 24
      let r := p % 24 - 1
      have hr : r < 23 := by have := Nat.mod_lt p (show 0 < 24 by norm_num); omega
      have e1 : p = 1 + 24 * i + r := by omega
      have e2 : p + 1 = 1 + 24 * i + (r + 1) := by omega
      have hi' : i < k := hi
      rw [e2, e1, gid_B k x y σ τ j i r hi' (by omega), gid_B k x y σ τ j i (r + 1) hi' (by omega)]
      have b1 := B_lt (x i) (y i) (xor j (sw x y i)) r (by omega)
      have b2 := B_lt (x i) (y i) (xor j (sw x y i)) (r + 1) (by omega)
      rw [sdG_B k i _ hi' b1, sdG_B k i _ hi' b2]
      obtain ⟨a1, a2⟩ := B_adj (x i) (y i) (xor j (sw x y i)) r hr
      generalize (sgB (x i) (y i) (xor j (sw x y i))).getD r 0 = u at *
      generalize (sgB (x i) (y i) (xor j (sw x y i))).getD (r + 1) 0 = v at *
      refine ⟨a1, ?_⟩
      have q1 : (if sdB.getD u false = true then off i + u else off i + v) = off i + (if sdB.getD u false = true then u else v) := by split_ifs <;> rfl
      have q2 : (if sdB.getD u false = true then off i + v else off i + u) = off i + (if sdB.getD u false = true then v else u) := by split_ifs <;> rfl
      rw [q1, q2]
      rcases a2 with h | ⟨q, hq, ε, h1, h2⟩
      · left
        unfold hE
        exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_range.2 hi', mem_union_left _ (mem_image.2 ⟨_, List.mem_toFinset.2 h, rfl⟩)⟩)
      · right
        have d1 : (3 * i + q) / 3 = i := by omega
        have d2 : (3 * i + q) % 3 = q := by omega
        refine ⟨3 * i + q, by omega, ε, ?_, ?_⟩
        · unfold lid; rw [d1, d2, h1]
        · unfold rid bt; rw [d1, d2, h2, if_pos hi']
    · have hi' : p / 24 = k := by omega
      let r := p % 24 - 1
      have hr : r < 18 := by omega
      have e1 : p = 1 + 24 * k + r := by omega
      have e2 : p + 1 = 1 + 24 * k + (r + 1) := by omega
      rw [e2, e1, gid_T k x y σ τ j r (by omega), gid_T k x y σ τ j (r + 1) (by omega)]
      have b1 := T_lt σ τ (xor j (sw x y k)) r (by omega)
      have b2 := T_lt σ τ (xor j (sw x y k)) (r + 1) (by omega)
      rw [sdG_T k _ (by omega), sdG_T k _ (by omega)]
      obtain ⟨a1, a2⟩ := T_adj σ τ (xor j (sw x y k)) r hr
      generalize (sgT σ τ (xor j (sw x y k))).getD r 0 = u at *
      generalize (sgT σ τ (xor j (sw x y k))).getD (r + 1) 0 = v at *
      refine ⟨a1, ?_⟩
      have q1 : (if sdT.getD u false = true then off k + u else off k + v) = off k + (if sdT.getD u false = true then u else v) := by split_ifs <;> rfl
      have q2 : (if sdT.getD u false = true then off k + v else off k + u) = off k + (if sdT.getD u false = true then v else u) := by split_ifs <;> rfl
      rw [q1, q2]
      rcases a2 with h | ⟨q, hq, ε, h1, h2⟩
      · left
        unfold hE
        exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨_, List.mem_toFinset.2 h, rfl⟩))
      · right
        have d1 : (3 * k + q) / 3 = k := by omega
        have d2 : (3 * k + q) % 3 = q := by omega
        refine ⟨3 * k + q, by omega, ε, ?_, ?_⟩
        · unfold lid; rw [d1, d2, h1]
        · unfold rid bt; rw [d1, d2, h2]; simp only [lt_irrefl, if_false]

theorem gid_end (j : Bool) : gid k x y σ τ j (24 * k + 19) = off k + (8 + nb (xor (xor j (sw x y k)) (xor σ τ))) := by
  have := gid_T k x y σ τ j 18 (by omega)
  rw [T_last] at this
  rw [← this]; congr 1; omega

end Path
end PEqualNP.Outside.L_lib_2935

namespace PEqualNP.Outside.L_lib_2935
open Finset

section Final
variable {n k : ℕ} (lc rc : ℕ → Bool → Fin n)

def IA (k : ℕ) : Finset ℕ := (range (3 * k + 2)).filter fun T => ¬ own k T
def IB (k : ℕ) : Finset ℕ := (range (3 * k + 2)).filter fun T => own k T

def exN (x : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then x ⟨i, h⟩ else false

def Ms (I : Finset ℕ) (β : ℕ → Bool) : Finset (Fin n × Fin n) :=
  (I ×ˢ (univ : Finset Bool)).image fun z => (lc z.1 z.2, rc z.1 (xor z.2 (β z.1)))

def XX (w : Wd k) : Finset (Fin n × Fin n) := Ms lc rc (IA k) (bt k (exN w.1) (fun _ => false) w.2 false)
def YY (w : Wd k) : Finset (Fin n × Fin n) := Ms lc rc (IB k) (bt k (fun _ => false) (exN w.1) false w.2)

theorem bt_A (x y : ℕ → Bool) (σ τ : Bool) (T : ℕ) (hT : T < 3 * k + 2) (h : ¬ own k T) : bt k x y σ τ T = bt k x (fun _ => false) σ false T := by
  unfold own at h; push Not at h
  unfold bt
  split_ifs with h1 h2 h3
  · exact absurd h2 h.1
  · rfl
  · exfalso; have := h.2; omega
  · rfl

theorem bt_B (x y : ℕ → Bool) (σ τ : Bool) (T : ℕ) (hT : T < 3 * k + 2) (h : own k T) : bt k x y σ τ T = bt k (fun _ => false) y false τ T := by
  unfold own at h
  unfold bt
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; omega
  · rfl
  · exfalso; omega

variable (hl : ∀ T < 3 * k + 2, ∀ T' < 3 * k + 2, ∀ a b, lc T a = lc T' b → T = T' ∧ a = b)
  (hr : ∀ T < 3 * k + 2, ∀ T' < 3 * k + 2, ∀ a b, rc T a = rc T' b → T = T' ∧ a = b)

theorem IA_lt {T : ℕ} (h : T ∈ IA k) : T < 3 * k + 2 := mem_range.1 (mem_filter.1 h).1
theorem IB_lt {T : ℕ} (h : T ∈ IB k) : T < 3 * k + 2 := mem_range.1 (mem_filter.1 h).1

theorem Ms_card (I : Finset ℕ) (β : ℕ → Bool) : (Ms lc rc I β).card ≤ 2 * I.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]

theorem I_card : (IA k).card + (IB k).card = 3 * k + 2 := by
  have := card_filter_add_card_filter_not (s := range (3 * k + 2)) (fun T => own k T)
  rw [card_range] at this
  unfold IA IB; omega

def dg (D : Finset (Fin n × Fin n)) (v : Fin n ⊕ Fin n) : ℕ := (D.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v).card

include hl in
theorem Ms_dg (I : Finset ℕ) (hI : ∀ T ∈ I, T < 3 * k + 2) (β β' : ℕ → Bool) (v : Fin n ⊕ Fin n) : dg (Ms lc rc I β) v = dg (Ms lc rc I β') v := by
  have key : ∀ β : ℕ → Bool, dg (Ms lc rc I β) v = ((I ×ˢ (univ : Finset Bool)).filter fun z => (Sum.inl (lc z.1 z.2) : Fin n ⊕ Fin n) = v).card +
      ((I ×ˢ (univ : Finset Bool)).filter fun z => (Sum.inr (rc z.1 z.2) : Fin n ⊕ Fin n) = v).card := by
    intro β
    unfold dg Ms
    rw [filter_image, card_image_of_injOn]
    · rw [filter_or, card_union_of_disjoint]
      · congr 1
        refine card_bij (fun z _ => (z.1, xor z.2 (β z.1))) ?_ ?_ ?_
        · intro z hz
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h1).1, mem_univ _⟩, h2⟩
        · rintro ⟨T, a⟩ _ ⟨T', a'⟩ _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          rw [xor_cancel h2]
        · intro z hz
          obtain ⟨h1, h2⟩ := mem_filter.1 hz
          refine ⟨(z.1, xor z.2 (β z.1)), mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h1).1, mem_univ _⟩, ?_⟩, ?_⟩
          · dsimp only; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]; exact h2
          · dsimp only; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [disjoint_left]
        intro z h1 h2
        have a := (mem_filter.1 h1).2
        have b := (mem_filter.1 h2).2
        rw [← b] at a; cases a
    · rintro ⟨T, a⟩ h ⟨T', a'⟩ h' heq
      simp only [Prod.mk.injEq] at heq
      have m := (mem_product.1 (mem_filter.1 (mem_coe.1 h)).1).1
      have m' := (mem_product.1 (mem_filter.1 (mem_coe.1 h')).1).1
      obtain ⟨e1, e2⟩ := hl T (hI T m) T' (hI T' m') a a' heq.1
      rw [e1, e2]
  rw [key, key]

theorem dg_union {D D' : Finset (Fin n × Fin n)} (h : Disjoint D D') (v : Fin n ⊕ Fin n) : dg (D ∪ D') v = dg D v + dg D' v := by
  unfold dg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

include hl hr in
theorem Ms_inj (I : Finset ℕ) (hI : ∀ T ∈ I, T < 3 * k + 2) (β β' : ℕ → Bool) (h : Ms lc rc I β = Ms lc rc I β') : ∀ T ∈ I, β T = β' T := by
  intro T hT
  have m : (lc T false, rc T (xor false (β T))) ∈ Ms lc rc I β := mem_image.2 ⟨(T, false), mem_product.2 ⟨hT, mem_univ _⟩, rfl⟩
  rw [h] at m
  obtain ⟨⟨T', a⟩, hz, e⟩ := mem_image.1 m
  simp only [Prod.mk.injEq] at e
  have hT' := (mem_product.1 hz).1
  obtain ⟨e1, e2⟩ := hl T' (hI _ hT') T (hI _ hT) a false e.1
  subst e1; subst e2
  have := (hr T' (hI _ hT') T' (hI _ hT') _ _ e.2).2
  simpa using this.symm

include hl hr in
theorem XX_inj : Function.Injective (XX (k := k) lc rc) := by
  rintro ⟨x, σ⟩ ⟨x', σ'⟩ h
  have key := Ms_inj lc rc hl hr (IA k) (fun T hT => IA_lt hT) _ _ h
  have hx : x = x' := by
    funext i
    have hi := i.isLt
    have := key (3 * i.val) (mem_filter.2 ⟨mem_range.2 (by omega), by unfold own; omega⟩)
    unfold bt exN at this
    rw [show 3 * i.val / 3 = i.val by omega, show 3 * i.val % 3 = 0 by omega] at this
    simpa [hi] using this
  have hσ : σ = σ' := by
    have := key (3 * k) (mem_filter.2 ⟨mem_range.2 (by omega), by unfold own; omega⟩)
    unfold bt at this
    rw [show 3 * k / 3 = k by omega, show 3 * k % 3 = 0 by omega] at this
    simpa using this
  rw [hx, hσ]

include hl hr in
theorem YY_inj : Function.Injective (YY (k := k) lc rc) := by
  rintro ⟨x, σ⟩ ⟨x', σ'⟩ h
  have key := Ms_inj lc rc hl hr (IB k) (fun T hT => IB_lt hT) _ _ h
  have hx : x = x' := by
    funext i
    have hi := i.isLt
    have := key (3 * i.val + 2) (mem_filter.2 ⟨mem_range.2 (by omega), by unfold own; omega⟩)
    unfold bt exN at this
    rw [show (3 * i.val + 2) / 3 = i.val by omega, show (3 * i.val + 2) % 3 = 2 by omega] at this
    simpa [hi] using this
  have hσ : σ = σ' := by
    have := key (3 * k + 1) (mem_filter.2 ⟨mem_range.2 (by omega), by unfold own; omega⟩)
    unfold bt at this
    rw [show (3 * k + 1) / 3 = k by omega, show (3 * k + 1) % 3 = 1 by omega] at this
    simpa using this
  rw [hx, hσ]

theorem sw_prod (x y : Fin k → Bool) : ∀ i ≤ k, e (sw (exN x) (exN y) i) = ∏ j ∈ range i, e (!(exN x j) && exN y j) := by
  intro i
  induction i with
  | zero => intro _; simp [sw, e]
  | succ i ih =>
    intro hi
    rw [prod_range_succ, ← ih (by omega)]
    simp only [sw]
    cases sw (exN x) (exN y) i <;> cases (!(exN x i) && exN y i) <;> simp [e]

theorem SG_sw (w w' : Wd k) : SG w w' = -1 ↔ xor (sw (exN w.1) (exN w'.1) k) (xor w.2 w'.2) = true := by
  have h := sw_prod w.1 w'.1 k le_rfl
  have h2 : ∏ i : Fin k, e (!(w.1 i) && w'.1 i) = ∏ j ∈ range k, e (!(exN w.1 j) && exN w'.1 j) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    unfold exN; rw [dif_pos i.isLt, dif_pos i.isLt]
  unfold SG
  rw [h2, ← h]
  cases w.2 <;> cases w'.2 <;> cases sw (exN w.1) (exN w'.1) k <;> simp [e]

end Final
end PEqualNP.Outside.L_lib_2935

namespace PEqualNP.Outside.L_lib_2935
open Finset

theorem path_card {n : ℕ} (D : Finset (Fin n × Fin n)) (s t : Fin n) (len : ℕ) (f : Bool → ℕ → Fin n ⊕ Fin n)
    (inj : ∀ j p j' p', p ≤ len → p' ≤ len → f j p = f j' p' → j = j' ∧ p = p')
    (hadj : ∀ j p, p < len → ∃ x ∈ D, (f j p = Sum.inl x.1 ∧ f j (p + 1) = Sum.inr x.2) ∨ (f j p = Sum.inr x.2 ∧ f j (p + 1) = Sum.inl x.1)) :
    2 * len ≤ D.card := by
  haveI : Nonempty (Fin n × Fin n) := ⟨(s, t)⟩
  choose! ed hed1 hed2 using hadj
  let I : Finset (Bool × ℕ) := univ ×ˢ range len
  have hinj : Set.InjOn (fun z : Bool × ℕ => ed z.1 z.2) I := by
    rintro ⟨j, p⟩ hz ⟨j', p'⟩ hz' e
    have hp : p < len := by simpa [I] using hz
    have hp' : p' < len := by simpa [I] using hz'
    dsimp only at e
    have q1 := hed2 j p hp
    have q2 := hed2 j' p' hp'
    rw [← e] at q2
    rcases q1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q2 with ⟨a', b'⟩ | ⟨a', b'⟩
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
      obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
      omega
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans b'.symm)
      obtain ⟨e3, e4⟩ := inj _ _ _ _ (by omega) (by omega) (b.trans a'.symm)
      omega
    · obtain ⟨e1, e2⟩ := inj _ _ _ _ (by omega) (by omega) (a.trans a'.symm)
      rw [e1, e2]
  have hc : (I.image fun z => ed z.1 z.2).card = 2 * len := by
    rw [card_image_of_injOn hinj]; simp [I]
  rw [← hc]
  refine card_le_card fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  exact hed1 _ _ (by simpa [I] using hz)

theorem half {k : ℕ} (w : Wd k) : 2 * (univ.filter fun w' : Wd k => SG w w' = -1).card = 2 ^ (k + 1) := by
  have h0 : ∑ w' : Wd k, SG w w' = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun y _ => ?_
    rw [Fintype.sum_bool]
    unfold SG
    simp [e]
  have h1 : ∑ w' : Wd k, SG w w' = ((2 : ℤ) ^ (k + 1)) - 2 * ((univ.filter fun w' : Wd k => SG w w' = -1).card : ℤ) := by
    rw [card_filter]
    push_cast
    have hn : (2 : ℤ) ^ (k + 1) = ∑ z : Wd k, 1 := by simp [Fintype.card_prod]; ring
    rw [hn, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases SG_pm w z with hs | hs <;> simp [hs]
  have : (2 * ((univ.filter fun w' : Wd k => SG w w' = -1).card : ℤ)) = 2 ^ (k + 1) := by linarith
  exact_mod_cast this

theorem half' {k : ℕ} (w' : Wd k) : 2 * (univ.filter fun w : Wd k => SG w w' = -1).card = 2 ^ (k + 1) := by
  have h0 : ∑ w : Wd k, SG w w' = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun y _ => ?_
    rw [Fintype.sum_bool]
    unfold SG
    simp [e]
    split_ifs <;> ring
  have h1 : ∑ w : Wd k, SG w w' = ((2 : ℤ) ^ (k + 1)) - 2 * ((univ.filter fun w : Wd k => SG w w' = -1).card : ℤ) := by
    rw [card_filter]
    push_cast
    have hn : (2 : ℤ) ^ (k + 1) = ∑ z : Wd k, 1 := by simp [Fintype.card_prod]; ring
    rw [hn, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases SG_pm z w' with hs | hs <;> simp [hs]
  have : (2 * ((univ.filter fun w : Wd k => SG w w' = -1).card : ℤ)) = 2 ^ (k + 1) := by linarith
  exact_mod_cast this

def dT (id : ℕ) : ℕ := 3 * ((id - 2) / 48) + ((id - 2) % 48) / 4

theorem dec_lid (T : ℕ) (a : Bool) : dT (lid T a) = T ∧ ((lid T a - 2) % 48) % 4 = nb a ∧ lid T a ≠ 0 := by
  have := nb_lt a
  have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold dT lid off
  refine ⟨by omega, by omega, by omega⟩
theorem dec_rid (T : ℕ) (a : Bool) : dT (rid T a) = T ∧ ((rid T a - 2) % 48) % 4 = 2 + nb a := by
  have := nb_lt a
  have hm : T % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold dT rid off
  exact ⟨by omega, by omega⟩
theorem lid_lt {k T : ℕ} (hT : T < 3 * k + 2) (a : Bool) : lid T a < 48 * k + 40 := by
  have := nb_lt a; unfold lid off; omega
theorem rid_lt {k T : ℕ} (hT : T < 3 * k + 2) (a : Bool) : rid T a < 48 * k + 40 ∧ rid T a ≠ off k + 8 := by
  have := nb_lt a; unfold rid off; omega

theorem gadget {n : ℕ} (s t : Fin n) (k : ℕ) (A B : Finset (Fin n × Fin n)) (hk : 0 < k) (hn : 1024 * k ≤ n) (hAB : Disjoint A B)
    (hA : n * n ≤ 3 * A.card) (hB : n * n ≤ 3 * B.card) :
    ∃ (H : Finset (Fin n × Fin n)) (X Y : Wd k → Finset (Fin n × Fin n)), Function.Injective X ∧ Function.Injective Y ∧
      (∀ w, X w ⊆ A ∧ Disjoint H (X w)) ∧ (∀ w, Y w ⊆ B ∧ Disjoint H (Y w)) ∧
      (∀ w w' v, dg (H ∪ X w ∪ Y w') v = dg (H ∪ X (fun _ => false, false) ∪ Y (fun _ => false, false)) v) ∧
      ∀ w w', (H ∪ X w ∪ Y w').card = 2 * (24 * k + 19) ∧
        (∃ f : Bool → ℕ → Fin n ⊕ Fin n, (∀ j p j' p', p ≤ 24 * k + 19 → p' ≤ 24 * k + 19 → f j p = f j' p' → j = j' ∧ p = p') ∧
          ∀ j p, p < 24 * k + 19 → ∃ x ∈ H ∪ X w ∪ Y w', (f j p = Sum.inl x.1 ∧ f j (p + 1) = Sum.inr x.2) ∨ (f j p = Sum.inr x.2 ∧ f j (p + 1) = Sum.inl x.1)) ∧
        ((∃ (c p : Fin 3) (l r : Fin n → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧ (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ x ∈ H ∪ X w ∪ Y w', l x.1 ≠ r x.2) ↔ SG w w' = -1) := by
  classical
  let Q : ℕ → Finset (Fin n × Fin n) := fun T => if own k T then B else A
  obtain ⟨lc, rc, c1, c2, hl, hr⟩ := c4_family (by omega) Q (fun T => by dsimp only [Q]; split_ifs <;> assumption) s t (3 * k + 2) (by omega)

  let CL : Finset ℕ := insert 0 ((range (3 * k + 2) ×ˢ (univ : Finset Bool)).image fun z => lid z.1 z.2)
  let gL : ℕ → Fin n := fun id => if id = 0 then s else lc (dT id) (decide (((id - 2) % 48) % 4 = 1))
  have gL1 : ∀ T a, gL (lid T a) = lc T a := by
    intro T a
    obtain ⟨d1, d2, d3⟩ := dec_lid T a
    dsimp only [gL]
    rw [if_neg d3, d1, d2]
    cases a <;> rfl
  obtain ⟨ψL, hψL, eL⟩ := ext_inj (n := n) (N := 48 * k + 40) (by omega) CL (fun z hz => by
      rcases mem_insert.1 hz with h | h
      · rw [h, mem_range]; omega
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        exact mem_range.2 (lid_lt (mem_range.1 (mem_product.1 hy).1) _)) gL (by
      intro a ha b hb e
      rcases mem_insert.1 (mem_coe.1 ha) with h | h <;> rcases mem_insert.1 (mem_coe.1 hb) with h' | h'
      · rw [h, h']
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h'
        rw [h, gL1] at e
        exact absurd e.symm (c2 _ (mem_range.1 (mem_product.1 hy).1) _).1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        rw [h', gL1] at e
        exact absurd e (c2 _ (mem_range.1 (mem_product.1 hy).1) _).1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        obtain ⟨y', hy', rfl⟩ := mem_image.1 h'
        rw [gL1, gL1] at e
        obtain ⟨e1, e2⟩ := hl _ (mem_range.1 (mem_product.1 hy).1) _ (mem_range.1 (mem_product.1 hy').1) _ _ e
        rw [e1, e2])
  have L1 : ∀ T < 3 * k + 2, ∀ a, ψL (lid T a) = lc T a := fun T hT a => by
    rw [eL _ (mem_insert_of_mem (mem_image.2 ⟨(T, a), mem_product.2 ⟨mem_range.2 hT, mem_univ _⟩, rfl⟩)), gL1]
  have L0 : ψL 0 = s := by rw [eL 0 (mem_insert_self _ _)]; simp [gL]

  let CR : Finset ℕ := insert (off k + 8) ((range (3 * k + 2) ×ˢ (univ : Finset Bool)).image fun z => rid z.1 z.2)
  let gR : ℕ → Fin n := fun id => if id = off k + 8 then t else rc (dT id) (decide (((id - 2) % 48) % 4 = 3))
  have gR1 : ∀ T < 3 * k + 2, ∀ a, gR (rid T a) = rc T a := by
    intro T hT a
    obtain ⟨d1, d2⟩ := dec_rid T a
    dsimp only [gR]
    rw [if_neg (rid_lt hT a).2, d1, d2]
    cases a <;> rfl
  have gR0 : gR (off k + 8) = t := by simp [gR]
  obtain ⟨ψR, hψR, eR⟩ := ext_inj (n := n) (N := 48 * k + 40) (by omega) CR (fun z hz => by
      rcases mem_insert.1 hz with h | h
      · rw [h, mem_range]; unfold off; omega
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        exact mem_range.2 (rid_lt (mem_range.1 (mem_product.1 hy).1) _).1) gR (by
      intro a ha b hb e
      rcases mem_insert.1 (mem_coe.1 ha) with h | h <;> rcases mem_insert.1 (mem_coe.1 hb) with h' | h'
      · rw [h, h']
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h'
        rw [h, gR0, gR1 _ (mem_range.1 (mem_product.1 hy).1)] at e
        exact absurd e.symm (c2 _ (mem_range.1 (mem_product.1 hy).1) _).2
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        rw [h', gR0, gR1 _ (mem_range.1 (mem_product.1 hy).1)] at e
        exact absurd e (c2 _ (mem_range.1 (mem_product.1 hy).1) _).2
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        obtain ⟨y', hy', rfl⟩ := mem_image.1 h'
        rw [gR1 _ (mem_range.1 (mem_product.1 hy).1), gR1 _ (mem_range.1 (mem_product.1 hy').1)] at e
        obtain ⟨e1, e2⟩ := hr _ (mem_range.1 (mem_product.1 hy).1) _ (mem_range.1 (mem_product.1 hy').1) _ _ e
        rw [e1, e2])
  have R1 : ∀ T < 3 * k + 2, ∀ a, ψR (rid T a) = rc T a := fun T hT a => by
    rw [eR _ (mem_insert_of_mem (mem_image.2 ⟨(T, a), mem_product.2 ⟨mem_range.2 hT, mem_univ _⟩, rfl⟩)), gR1 T hT]
  have R0 : ψR (off k + 8) = t := by rw [eR _ (mem_insert_self _ _)]; exact gR0
  let H : Finset (Fin n × Fin n) := (hE k).image fun z => (ψL z.1, ψR z.2)
  have Hdis : ∀ (I : Finset ℕ) (β : ℕ → Bool), (∀ T ∈ I, T < 3 * k + 2) → Disjoint H (Ms lc rc I β) := by
    intro I β hI
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
    obtain ⟨y', hy', e⟩ := mem_image.1 h2
    have hT := hI _ (mem_product.1 hy').1
    simp only [Prod.mk.injEq] at e
    rw [← L1 _ hT, ← R1 _ hT] at e
    obtain ⟨b1, b2⟩ := hE_lt k y hy
    have e1 := hψL (mem_coe.2 (mem_range.2 (lid_lt hT _))) (mem_coe.2 (mem_range.2 b1)) e.1
    have e2 := hψR (mem_coe.2 (mem_range.2 (rid_lt hT _).1)) (mem_coe.2 (mem_range.2 b2)) e.2
    exact hE_not k y hy _ hT _ _ (Prod.ext e1.symm e2.symm)
  have XA : ∀ w, XX (k := k) lc rc w ⊆ A := by
    intro w z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have hT := (mem_product.1 hy).1
    have := c1 _ (IA_lt hT) y.2 (xor y.2 (bt k (exN w.1) (fun _ => false) w.2 false y.1))
    dsimp only [Q] at this
    rwa [if_neg (mem_filter.1 hT).2] at this
  have YB : ∀ w, YY (k := k) lc rc w ⊆ B := by
    intro w z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have hT := (mem_product.1 hy).1
    have := c1 _ (IB_lt hT) y.2 (xor y.2 (bt k (fun _ => false) (exN w.1) false w.2 y.1))
    dsimp only [Q] at this
    rwa [if_pos (mem_filter.1 hT).2] at this
  have HX : ∀ w, Disjoint H (XX (k := k) lc rc w) := fun w => Hdis _ _ fun T hT => IA_lt hT
  have HY : ∀ w, Disjoint H (YY (k := k) lc rc w) := fun w => Hdis _ _ fun T hT => IB_lt hT
  have XYd : ∀ w w', Disjoint (H ∪ XX (k := k) lc rc w) (YY lc rc w') := fun w w' =>
    disjoint_union_left.2 ⟨HY w', disjoint_of_subset_left (XA w) (disjoint_of_subset_right (YB w') hAB)⟩
  refine ⟨H, XX lc rc, YY lc rc, XX_inj lc rc hl hr, YY_inj lc rc hl hr, fun w => ⟨XA w, HX w⟩, fun w => ⟨YB w, HY w⟩, fun w w' v => ?_, fun w w' => ?_⟩
  · rw [dg_union (XYd _ _), dg_union (HX _), dg_union (XYd _ _), dg_union (HX _)]
    congr 1
    · congr 1
      exact Ms_dg lc rc hl (IA k) (fun T hT => IA_lt hT) _ _ v
    · exact Ms_dg lc rc hl (IB k) (fun T hT => IB_lt hT) _ _ v
  · let x := exN w.1
    let y := exN w'.1
    let G := gid k x y w.2 w'.2
    let f : Bool → ℕ → Fin n ⊕ Fin n := fun j p => if sdG k (G j p) then Sum.inl (ψL (G j p)) else Sum.inr (ψR (G j p))
    have finj : ∀ j p j' p', p ≤ 24 * k + 19 → p' ≤ 24 * k + 19 → f j p = f j' p' → j = j' ∧ p = p' := by
      intro j p j' p' hp hp' h
      have g1 := gid_lt k x y w.2 w'.2 j p hp
      have g2 := gid_lt k x y w.2 w'.2 j' p' hp'
      refine gid_inj k x y w.2 w'.2 j j' p p' hp hp' ?_
      dsimp only [f] at h
      split_ifs at h
      · exact hψL (mem_coe.2 (mem_range.2 g1)) (mem_coe.2 (mem_range.2 g2)) (Sum.inl.inj h)
      · exact hψR (mem_coe.2 (mem_range.2 g1)) (mem_coe.2 (mem_range.2 g2)) (Sum.inr.inj h)
    have feq : ∀ j p id, G j p = id → f j p = if sdG k id then Sum.inl (ψL id) else Sum.inr (ψR id) := by
      intro j p id h; subst h; rfl
    have edD : ∀ a c, Ed k x y w.2 w'.2 a c → (ψL a, ψR c) ∈ H ∪ XX lc rc w ∪ YY lc rc w' := by
      intro a c h
      rcases h with h | ⟨T, hT, ε, rfl, rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(a, c), h, rfl⟩))
      · rw [L1 T hT, R1 T hT]
        by_cases ho : own k T
        · refine mem_union_right _ (mem_image.2 ⟨(T, ε), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hT, ho⟩, mem_univ _⟩, ?_⟩)
          dsimp only; rw [bt_B x y w.2 w'.2 T hT ho]
        · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(T, ε), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hT, ho⟩, mem_univ _⟩, ?_⟩))
          dsimp only; rw [bt_A x y w.2 w'.2 T hT ho]
    have fadj : ∀ j p, p < 24 * k + 19 → ∃ z ∈ H ∪ XX lc rc w ∪ YY lc rc w', (f j p = Sum.inl z.1 ∧ f j (p + 1) = Sum.inr z.2) ∨ (f j p = Sum.inr z.2 ∧ f j (p + 1) = Sum.inl z.1) := by
      intro j p hp
      obtain ⟨h1, h2⟩ := gid_adj k x y w.2 w'.2 hk j p hp
      have h3 := edD _ _ h2
      refine ⟨_, h3, ?_⟩
      dsimp only [f, G]
      cases hs : sdG k (gid k x y w.2 w'.2 j p)
      · right; rw [hs] at h1; simp [h1]
      · left; rw [hs] at h1; simp [h1]
    have hle : (H ∪ XX lc rc w ∪ YY lc rc w').card ≤ 2 * (24 * k + 19) := by
      have u1 := card_union_le (H ∪ XX (k := k) lc rc w) (YY lc rc w')
      have u2 := card_union_le H (XX (k := k) lc rc w)
      have u3 : H.card ≤ 42 * k + 34 := card_image_le.trans (hE_card k)
      have u4 : (XX (k := k) lc rc w).card ≤ 2 * (IA k).card := Ms_card lc rc _ _
      have u5 : (YY (k := k) lc rc w').card ≤ 2 * (IB k).card := Ms_card lc rc _ _
      have u6 := I_card (k := k)
      omega
    have hge := path_card _ s t (24 * k + 19) f finj fadj
    refine ⟨le_antisymm hle hge, ⟨f, finj, fadj⟩, ?_⟩
    rw [SG_sw]
    refine good_iff _ s t (24 * k + 19) (by omega) f finj ?_ _ ?_ fadj hle
    · rw [feq _ _ _ (gid_0 k x y w.2 w'.2 false)]
      have : sdG k (nb false) = true := by unfold sdG; rw [if_pos (nb_lt _)]
      rw [this, if_pos rfl]
      exact congrArg _ L0
    · rw [feq _ _ _ (gid_end k x y w.2 w'.2 _)]
      have hz : xor (xor (xor (sw x y k) (xor w.2 w'.2)) (sw x y k)) (xor w.2 w'.2) = false := by
        cases sw x y k <;> cases (xor w.2 w'.2) <;> rfl
      rw [hz, sdG_T k _ (by decide), sd_end]
      rw [if_neg (by decide)]
      exact congrArg Sum.inr R0

end PEqualNP.Outside.L_lib_2935

theorem PEqualNP.Outside.L_lib_2935 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  ∀ (k : ℕ) (A B : Finset E), 0 < k → 1024*k ≤ n → Disjoint A B →
    n*n ≤ 3*A.card → n*n ≤ 3*B.card →
    let len := 24*k+19
    let pair := fun D : Finset E =>
      D.card = 2*len ∧ ∃ f : Fin 2 × Fin (len+1) → V ⊕ V, Function.Injective f ∧
        ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
          (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
          (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)
    let deg := fun (D : Finset E) (v : V ⊕ V) =>
      (D.filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card
    ∃ (H : Finset E) (S T : Finset (Finset E)) (d : V ⊕ V → ℕ),
      S.card = 2^(k+1) ∧ T.card = 2^(k+1) ∧
      (∀ X ∈ S, X ⊆ A ∧ Disjoint H X) ∧ (∀ Y ∈ T, Y ⊆ B ∧ Disjoint H Y) ∧
      (∀ z ∈ S ×ˢ T, pair (H ∪ z.1 ∪ z.2) ∧ deg (H ∪ z.1 ∪ z.2) = d) ∧
      (∀ X ∈ S, 2*(T.filter (fun Y => good (H ∪ X ∪ Y))).card = T.card) ∧
      (∀ Y ∈ T, 2*(S.filter (fun X => good (H ∪ X ∪ Y))).card = S.card) ∧
      ∀ (a seeds N : ℕ), 0 < a → 0 < seeds →
        let U := Fin seeds
        let G := Fin (N+1)
        ∀ (op : U → G → E ⊕ (G × G)) (region : U → Finset G)
          (width : U → G → ℕ) (leaf : U → G → Bool → ℕ)
          (join : U → G → ℕ → ℕ → ℕ) (out : U → ℕ → Bool)
          (v : U → Finset E → G → ℕ),
          (∀ u j p q, op u j = Sum.inr (p,q) → p.val < j.val ∧ q.val < j.val) →
          (∀ u j e, op u j = Sum.inl e →
            (e ∈ A → j ∈ region u) ∧ (e ∈ B → j ∉ region u)) →
          (∀ u D j, v u D j < 2^(width u j) ∧ v u D j = (op u j).elim
            (fun e => leaf u j (decide (e ∈ D)))
            (fun z => join u j (v u D z.1) (v u D z.2))) →
          let cost := fun u : U => ∑ i ∈ Finset.univ.filter (fun i : G =>
            ∃ j p q, op u j = Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧
              (i ∈ region u ↔ j ∉ region u)), width u i
          let hits := ∑ u : U, ((S ×ˢ T).filter (fun z =>
            let D := H ∪ z.1 ∪ z.2
            out u (v u D (Fin.last N)) = true ↔ good D)).card
          (a+1)*(seeds*S.card*T.card) ≤ 2*a*hits →
            seeds ≤ 2*a*(Finset.univ.filter (fun u : U => 2^k ≤ 8*a^2*2^(cost u))).card) := by
  intro n V E s t good k A B hk hn hAB hA hB len pair deg
  obtain ⟨H, X, Y, iX, iY, hX, hY, hd, hm⟩ := PEqualNP.Outside.L_lib_2935.gadget s t k A B hk hn hAB hA hB
  have un : ∀ P Q : Finset (Fin n × Fin n), (@max (Finset (Fin n × Fin n)) (@Finset.instMax (Fin n × Fin n) (fun a b => Classical.propDecidable (a = b))) P Q) = P ∪ Q := by
    intro P Q; ext z
    rw [@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_union]
  have mfg : ∀ {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α}, a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := fun {_ _ _ _ _} => Finset.mem_filter
  have hdeg : ∀ D v, deg D v = PEqualNP.Outside.L_lib_2935.dg D v := by
    intro D v
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [mfg, mfg]
  have cW : Fintype.card (PEqualNP.Outside.L_lib_2935.Wd k) = 2 ^ (k + 1) := by simp [Fintype.card_prod]; ring
  have cS : (Finset.univ.image X).card = 2 ^ (k + 1) := by rw [Finset.card_image_of_injective _ iX, Finset.card_univ, cW]
  have cT : (Finset.univ.image Y).card = 2 ^ (k + 1) := by rw [Finset.card_image_of_injective _ iY, Finset.card_univ, cW]
  have hgood : ∀ w w', good (H ∪ X w ∪ Y w') ↔ PEqualNP.Outside.L_lib_2935.SG w w' = -1 := fun w w' => (hm w w').2.2
  refine ⟨H, Finset.univ.image X, Finset.univ.image Y, PEqualNP.Outside.L_lib_2935.dg (H ∪ X (fun _ => false, false) ∪ Y (fun _ => false, false)), cS, cT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hZ
    exact hX w
  · intro Z hZ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hZ
    exact hY w
  · rintro ⟨Z, Z'⟩ hZ
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hZ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.1 h2
    dsimp only
    rw [un, un]
    refine ⟨⟨(hm w w').1, ?_⟩, ?_⟩
    · obtain ⟨f, f1, f2⟩ := (hm w w').2.1
      refine ⟨fun z => f (decide (z.1 = 1)) z.2.val, ?_, fun j i => ?_⟩
      · rintro ⟨j, p⟩ ⟨j', p'⟩ h
        obtain ⟨e1, e2⟩ := f1 _ _ _ _ (Nat.lt_succ_iff.1 p.isLt) (Nat.lt_succ_iff.1 p'.isLt) h
        have e0 : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
        have e3 : j = j' := e0 j j' e1
        rw [e3, Fin.ext e2]
      · exact f2 (decide (j = 1)) i.val i.isLt
    · funext v
      rw [hdeg]; exact hd w w' v
  · intro Z hZ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hZ
    rw [cT, ← PEqualNP.Outside.L_lib_2935.half w]
    congr 1
    rw [← Finset.card_image_of_injective _ iY]
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [mfg]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w', rfl⟩, h⟩
      rw [un, un] at h
      exact ⟨w', (hgood w w').1 h, rfl⟩
    · rintro ⟨w', h, rfl⟩
      refine ⟨⟨w', rfl⟩, ?_⟩
      rw [un, un]; exact (hgood w w').2 h
  · intro Z hZ
    obtain ⟨w', _, rfl⟩ := Finset.mem_image.1 hZ
    rw [cS, ← PEqualNP.Outside.L_lib_2935.half' w']
    congr 1
    rw [← Finset.card_image_of_injective _ iX]
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [mfg]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      rw [un, un] at h
      exact ⟨w, (hgood w w').1 h, rfl⟩
    · rintro ⟨w, h, rfl⟩
      refine ⟨⟨w, rfl⟩, ?_⟩
      rw [un, un]; exact (hgood w w').2 h
  · intro a seeds N ha hseeds U G op region width leaf join out v h1 h2 h3 cost hits hhits
    rw [cS, cT] at hhits
    let Zt := 2 ^ (2 * k + 2)
    have eZ : 2 ^ (k + 1) * 2 ^ (k + 1) = Zt := by dsimp only [Zt]; ring
    let hu : U → ℕ := fun u => (@Finset.filter _ (fun z : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) => out u (v u (H ∪ z.1 ∪ z.2) (Fin.last N)) = true ↔ good (H ∪ z.1 ∪ z.2)) (fun _ => Classical.propDecidable _) ((Finset.univ.image X) ×ˢ (Finset.univ.image Y))).card
    have hhu : hits = ∑ u, hu u := by
      refine Finset.sum_congr rfl fun u _ => congrArg Finset.card (Finset.ext fun z => ?_)
      rw [mfg, mfg]
      refine and_congr_right fun _ => ?_
      rw [un, un]
    have hall : ∀ u, hu u ≤ Zt := by
      intro u
      refine (Finset.card_le_card (@Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) _)).trans (le_of_eq ?_)
      rw [Finset.card_product, cS, cT, eZ]
    have hag : ∀ u, hu u = ((Finset.univ : Finset (PEqualNP.Outside.L_lib_2935.Wd k × PEqualNP.Outside.L_lib_2935.Wd k)).filter
        fun z => (out u (v u (PEqualNP.Outside.L_lib_2935.DD H X Y z.1 z.2) (Fin.last N)) = true ↔ PEqualNP.Outside.L_lib_2935.SG z.1 z.2 = -1)).card := by
      intro u
      have iXY : Function.Injective (fun z : PEqualNP.Outside.L_lib_2935.Wd k × PEqualNP.Outside.L_lib_2935.Wd k => (X z.1, Y z.2)) := by
        rintro ⟨p, q⟩ ⟨p', q'⟩ h
        simp only [Prod.mk.injEq] at h
        rw [iX h.1, iY h.2]
      rw [← Finset.card_image_of_injective _ iXY]
      refine congrArg Finset.card (Finset.ext fun z => ?_)
      rw [mfg]
      simp only [Finset.mem_product, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨w, e1⟩, ⟨w', e2⟩⟩, h⟩
        refine ⟨(w, w'), ?_, Prod.ext e1 e2⟩
        rw [← e1, ← e2, hgood] at h
        exact h
      · rintro ⟨⟨w, w'⟩, h, rfl⟩
        refine ⟨⟨⟨w, rfl⟩, ⟨w', rfl⟩⟩, ?_⟩
        rw [hgood]; exact h
    have hbad : ∀ u, ¬ (2 ^ k ≤ 8 * a ^ 2 * 2 ^ (cost u)) → 4 * a * hu u ≤ (2 * a + 1) * Zt := by
      intro u hu'
      rw [hag]
      let Cr : Finset (Fin (N + 1)) := @Finset.filter _ (fun i : G => ∃ j p q, op u j = Sum.inr (p,q) ∧ (i=p ∨ i=q) ∧ (i ∈ region u ↔ j ∉ region u)) (fun _ => Classical.propDecidable _) Finset.univ
      refine PEqualNP.Outside.L_lib_2935.agree A B H X Y (fun w => (hX w).1) (fun w => (hY w).1) (op u) (region u) (width u) (leaf u) (join u) (v u)
        (h1 u) (h2 u) (fun D j => ?_) Cr (fun i => ?_) (out u) a ha (not_le.1 hu')
      · obtain ⟨p1, p2⟩ := h3 u D j
        refine ⟨p1, p2.trans ?_⟩
        cases op u j with
        | inl z => simp only [Sum.elim_inl]; congr!
        | inr z => rfl
      · rw [mfg]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    let Gd : Finset U := @Finset.filter _ (fun u : U => 2^k ≤ 8*a^2*2^(cost u)) (fun _ => Classical.propDecidable _) Finset.univ
    have hsum : 4 * a * hits ≤ Gd.card * (4 * a * Zt) + (seeds - Gd.card) * ((2 * a + 1) * Zt) := by
      rw [hhu, Finset.mul_sum, ← Finset.sum_add_sum_compl Gd]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_card_nsmul Gd _ _ fun u _ => Nat.mul_le_mul_left _ (hall u)
      · have : seeds - Gd.card = Gdᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [this]
        refine Finset.sum_le_card_nsmul Gdᶜ _ _ fun u hu' => hbad u fun h => ?_
        exact (Finset.mem_compl.1 hu') (mfg.2 ⟨Finset.mem_univ _, h⟩)
    have hg : Gd.card ≤ seeds := (Finset.card_le_univ Gd).trans (le_of_eq (Fintype.card_fin _))
    have hZ : 0 < Zt := by dsimp only [Zt]; positivity
    have hh : 2 * ((a + 1) * seeds) * Zt ≤ 4 * a * hits := by
      rw [mul_assoc seeds, eZ] at hhits
      have : 2 * ((a + 1) * seeds) * Zt = 2 * ((a + 1) * (seeds * Zt)) := by ring
      rw [this]
      have : 4 * a * hits = 2 * (2 * a * hits) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ hhits
    have hfin : 2 * ((a + 1) * seeds) ≤ Gd.card * (4 * a) + (seeds - Gd.card) * (2 * a + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ hZ
      refine (hh.trans hsum).trans (le_of_eq (by ring))
    change seeds ≤ 2 * a * Gd.card
    obtain ⟨r, hr⟩ : ∃ r, seeds = Gd.card + r := ⟨seeds - Gd.card, by omega⟩
    rw [hr, Nat.add_sub_cancel_left] at hfin
    rw [hr]
    nlinarith
