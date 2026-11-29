import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1860_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

noncomputable section

private lemma pow_add_one_le_three_mul (r : ℕ) : (r + 1) ^ r ≤ 3 * r ^ r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hfact : ∀ i : ℕ, 1 ≤ i → 2 ^ (i - 1) ≤ i.factorial := by
    intro i hi
    induction i with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have h1 := ih (by omega)
        simp only [Nat.succ_sub_one] at h1 ⊢
        rw [Nat.pow_succ, Nat.factorial_succ]
        have h2 : 2 ≤ m' + 2 := by omega
        calc 2 ^ m' * 2 ≤ (m' + 1).factorial * 2 := Nat.mul_le_mul_right 2 h1
          _ = 2 * (m' + 1).factorial := Nat.mul_comm _ _
          _ ≤ (m' + 2) * (m' + 1).factorial := Nat.mul_le_mul_right _ h2
  have hterm : ∀ i ∈ Finset.range r,
      2 ^ r * (r.choose (i + 1) * r ^ (r - (i + 1))) ≤ 2 ^ (r - i) * r ^ r := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    have h1 : 2 ^ i ≤ (i + 1).factorial := hfact (i + 1) (by omega)
    have h2 : r.choose (i + 1) * (i + 1).factorial ≤ r ^ (i + 1) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow r (i + 1)
    have h3 : 2 ^ i * r.choose (i + 1) ≤ r ^ (i + 1) :=
      le_trans (Nat.mul_le_mul_right _ h1) (by rw [Nat.mul_comm]; exact h2)
    have h4 : 2 ^ i * r.choose (i + 1) * r ^ (r - (i + 1)) ≤ r ^ r := by
      calc 2 ^ i * r.choose (i + 1) * r ^ (r - (i + 1))
          ≤ r ^ (i + 1) * r ^ (r - (i + 1)) := Nat.mul_le_mul_right _ h3
        _ = r ^ ((i + 1) + (r - (i + 1))) := (Nat.pow_add r _ _).symm
        _ = r ^ r := by congr 1; omega
    have hpow : 2 ^ r = 2 ^ (r - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 2 ^ r * (r.choose (i + 1) * r ^ (r - (i + 1)))
        = 2 ^ (r - i) * (2 ^ i * r.choose (i + 1) * r ^ (r - (i + 1))) := by
            rw [hpow]; ring
      _ ≤ 2 ^ (r - i) * r ^ r := Nat.mul_le_mul_left _ h4
  have hsum2 : ∑ i ∈ Finset.range r, 2 ^ (r - i) ≤ 2 * 2 ^ r := by
    have hsub : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ (m - i) = 2 ^ (m + 1) - 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : ∀ i ∈ Finset.range m, 2 ^ (m + 1 - i) = 2 * 2 ^ (m - i) := by
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          have heq : m + 1 - i = (m - i) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih]
        have h2p : 2 ≤ 2 ^ (m + 1) := by
          have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
          rw [Nat.pow_succ]; omega
        have h1 : m + 1 - m = 1 := by omega
        rw [h1, Nat.pow_one, Nat.pow_succ]
        omega
    rw [hsub r, Nat.pow_succ]
    omega
  have hbin : (r + 1) ^ r = r ^ r + ∑ i ∈ Finset.range r, r.choose (i + 1) * r ^ (r - (i + 1)) := by
    have h1 := add_pow (1 : ℕ) r r
    rw [add_comm 1 r] at h1
    rw [h1, Finset.sum_range_succ']
    simp only [one_pow, one_mul, Nat.choose_zero_right, Nat.sub_zero, mul_one, Nat.cast_id]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmul : 2 ^ r * (r + 1) ^ r ≤ 2 ^ r * (3 * r ^ r) := by
    rw [hbin, Nat.mul_add, Finset.mul_sum]
    have hsum_le : ∑ i ∈ Finset.range r, 2 ^ r * (r.choose (i + 1) * r ^ (r - (i + 1))) ≤
        (∑ i ∈ Finset.range r, 2 ^ (r - i)) * r ^ r := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hsum_le2 : (∑ i ∈ Finset.range r, 2 ^ (r - i)) * r ^ r ≤ 2 * 2 ^ r * r ^ r :=
      Nat.mul_le_mul_right _ hsum2
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < 2))

private lemma pow_le_three_mul_fact (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ m ih =>
    have h1 := pow_add_one_le_three_mul m
    rw [Nat.pow_succ, Nat.pow_succ, Nat.factorial_succ]
    calc (m + 1) ^ m * (m + 1)
        ≤ (3 * m ^ m) * (m + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ (3 * (3 ^ m * m.factorial)) * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
      _ = 3 ^ m * 3 * ((m + 1) * m.factorial) := by ring

private lemma choose_four_pow_mul_le (j r : ℕ) (hj : 1 ≤ j) :
    (4 ^ j * r).choose r ≤ 2 ^ (2 * (r * 2 ^ j)) := by
  by_cases hr : r = 0
  · subst hr; simp
  have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
  have h1 : (4 ^ j * r).choose r * r.factorial ≤ (4 ^ j * r) ^ r := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (4 ^ j * r) r
  have h2 : (4 ^ j * r) ^ r ≤ (3 * 4 ^ j) ^ r * r.factorial := by
    rw [Nat.mul_pow, Nat.mul_pow]
    calc (4 ^ j) ^ r * r ^ r
        ≤ (4 ^ j) ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul_left _ (pow_le_three_mul_fact r)
      _ = 3 ^ r * (4 ^ j) ^ r * r.factorial := by ring
  have h3 : (4 ^ j * r).choose r ≤ (3 * 4 ^ j) ^ r :=
    Nat.le_of_mul_le_mul_right (le_trans h1 h2) hfac_pos
  have hjle_all : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => intro h0; omega
    | succ m ih =>
      intro _
      cases m with
      | zero => decide
      | succ m' =>
        have h' : (m' + 1) + 1 ≤ 2 ^ (m' + 1) := ih (by omega)
        have h1p : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by omega)
        calc (m' + 1 + 1) + 1 ≤ 2 ^ (m' + 1) + 2 ^ (m' + 1) := by omega
          _ = 2 ^ (m' + 1) * 2 := by ring
          _ = 2 ^ (m' + 1 + 1) := (Nat.pow_succ 2 (m' + 1)).symm
  have hjle : j + 1 ≤ 2 ^ j := hjle_all j hj
  have h4 : 3 * 4 ^ j ≤ 4 ^ (2 ^ j) := by
    calc 3 * 4 ^ j ≤ 4 * 4 ^ j := Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 4 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) hjle
  calc (4 ^ j * r).choose r ≤ (3 * 4 ^ j) ^ r := h3
    _ ≤ (4 ^ (2 ^ j)) ^ r := Nat.pow_le_pow_left h4 r
    _ = 4 ^ (2 ^ j * r) := (Nat.pow_mul 4 _ _).symm
    _ = (2 ^ 2) ^ (r * 2 ^ j) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.mul_comm]
    _ = 2 ^ (2 * (r * 2 ^ j)) := (Nat.pow_mul 2 2 _).symm

private lemma hsq_mul_pow_quarter_le (h : ℕ) (hh : 8 ≤ h) :
    h * h * 2 ^ (h / 4) ≤ 2 ^ h := by
  have hstep : ∀ m : ℕ, 8 ≤ m → m * m * 2 ^ (m / 4) ≤ 2 ^ m →
      (m + 4) * (m + 4) * 2 ^ ((m + 4) / 4) ≤ 2 ^ (m + 4) := by
    intro m hm ih
    have hdiv : (m + 4) / 4 = m / 4 + 1 := by omega
    rw [hdiv, Nat.pow_succ, Nat.pow_add]
    have hsq : (m + 4) * (m + 4) ≤ 8 * (m * m) := by nlinarith
    calc (m + 4) * (m + 4) * (2 ^ (m / 4) * 2)
        = (m + 4) * (m + 4) * 2 * 2 ^ (m / 4) := by ring
      _ ≤ (8 * (m * m)) * 2 * 2 ^ (m / 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hsq)
      _ = (m * m * 2 ^ (m / 4)) * 16 := by ring
      _ ≤ 2 ^ m * 2 ^ 4 := Nat.mul_le_mul_right 16 ih
  have hbase : ∀ r < 4, (8 + r) * (8 + r) * 2 ^ ((8 + r) / 4) ≤ 2 ^ (8 + r) := by
    intro r hr
    interval_cases r <;> decide
  obtain ⟨q, r, hqr, hr4⟩ : ∃ q r, h = 8 + 4 * q + r ∧ r < 4 :=
    ⟨(h - 8) / 4, (h - 8) % 4, by omega, by omega⟩
  subst hqr
  induction q with
  | zero => simpa using hbase r hr4
  | succ q ih =>
    have heq : 8 + 4 * (q + 1) + r = (8 + 4 * q + r) + 4 := by omega
    rw [heq]
    exact hstep (8 + 4 * q + r) (by omega) (ih (by omega))

private lemma sum_div_two_pow_le (A m : ℕ) :
    ∑ j ∈ Finset.range m, A / 2 ^ (j + 1) ≤ A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∀ j ∈ Finset.range m, A / 2 ^ (j + 1 + 1) = (A / 2) / 2 ^ (j + 1) := by
      intro j _
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ (j + 1) = 2 ^ (j + 1 + 1) by rw [Nat.pow_succ]; ring]
    rw [Finset.sum_congr rfl h1]
    have h2 := ih (A / 2)
    simp only [Nat.zero_add, Nat.pow_one]
    omega

private lemma wires_append_one (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++
        [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

private lemma wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, List.length_append, List.length_nil]
    omega

private structure St (n h : ℕ) where
  gates : List Gate
  supp : ℕ → Finset (Fin (2 * n))
  lvl : ℕ → ℕ
  h_rb : ∀ j < gates.length, ∀ w ∈ (gates.getD j ⟨.or, []⟩).inputs, w < 2 * n + j
  h_or : ∀ g ∈ gates, g.op = .or ∧ g.inputs.length = 2
  h_lvl0 : ∀ w < 2 * n, lvl w = 0
  h_lvl_lt : ∀ j < gates.length, lvl (2 * n + j) ≤ h ∧
    ∀ w ∈ (gates.getD j ⟨.or, []⟩).inputs, lvl w < lvl (2 * n + j)
  h_eval : ∀ w < 2 * n + gates.length, ∀ l : Fin (2 * n),
    (Circuit.wires ⟨gates, 0⟩ (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
      decide (l ∈ supp w)

private def St.init (n h : ℕ) : St n h where
  gates := []
  supp w := if hw : w < 2 * n then {⟨w, hw⟩} else ∅
  lvl _ := 0
  h_rb j hj := by simp at hj
  h_or g hg := by simp at hg
  h_lvl0 _ _ := rfl
  h_lvl_lt j hj := by simp at hj
  h_eval w hw l := by
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [Circuit.wires, List.foldl_nil, dif_pos hw, Finset.mem_singleton]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hw, Option.getD_some]
    by_cases hEq : (⟨w, hw⟩ : Fin (2 * n)) = l
    · subst hEq; simp
    · have hNe : l ≠ ⟨w, hw⟩ := fun h => hEq h.symm
      simp [hEq, hNe]

private def St.Extends {n h : ℕ} (s1 s2 : St n h) : Prop :=
  s1.gates.length ≤ s2.gates.length ∧
  ∀ w < 2 * n + s1.gates.length, s2.supp w = s1.supp w ∧ s2.lvl w = s1.lvl w

private lemma St.Extends.refl {n h : ℕ} (s : St n h) : s.Extends s :=
  ⟨le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma getD_snoc {α : Type*} (l : List α) (x d : α) (m : ℕ) (h : l.length = m) :
    (l ++ [x]).getD m d = x := by
  subst h; simp

private lemma St.Extends.trans {n h : ℕ} {s1 s2 s3 : St n h}
    (h12 : s1.Extends s2) (h23 : s2.Extends s3) : s1.Extends s3 :=
  ⟨le_trans h12.1 h23.1, fun w hw => by
    have hlen12 := h12.1
    have ⟨hs1, hl1⟩ := h12.2 w hw
    have ⟨hs2, hl2⟩ := h23.2 w (by omega)
    exact ⟨hs2.trans hs1, hl2.trans hl1⟩⟩

private def St.addOr {n h : ℕ} (st : St n h) (u v : ℕ)
    (hu : u < 2 * n + st.gates.length) (hv : v < 2 * n + st.gates.length)
    (hlev : max (st.lvl u) (st.lvl v) + 1 ≤ h) : St n h where
  gates := st.gates ++ [⟨.or, [u, v]⟩]
  supp := Function.update st.supp (2 * n + st.gates.length) (st.supp u ∪ st.supp v)
  lvl := Function.update st.lvl (2 * n + st.gates.length) (max (st.lvl u) (st.lvl v) + 1)
  h_rb j hj w hw := by
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjlt : j < st.gates.length
    · rw [List.getD_append _ _ _ _ hjlt] at hw
      exact st.h_rb j hjlt w hw
    · have hjeq : j = st.gates.length := by omega
      subst hjeq
      rw [getD_snoc _ _ _ _ rfl] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
  h_or g hg := by
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact st.h_or g hg
    · exact ⟨rfl, rfl⟩
  h_lvl0 w hw := by
    rw [Function.update_of_ne (by omega)]
    exact st.h_lvl0 w hw
  h_lvl_lt j hj := by
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjlt : j < st.gates.length
    · rw [Function.update_of_ne (by omega), List.getD_append _ _ _ _ hjlt]
      refine ⟨(st.h_lvl_lt j hjlt).1, fun w hw => ?_⟩
      have hwlt : w < 2 * n + j := st.h_rb j hjlt w hw
      rw [Function.update_of_ne (by omega)]
      exact (st.h_lvl_lt j hjlt).2 w hw
    · have hjeq : j = st.gates.length := by omega
      subst hjeq
      rw [Function.update_self, getD_snoc _ _ _ _ rfl]
      refine ⟨hlev, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [Function.update_of_ne (by omega)]; omega
      · rw [Function.update_of_ne (by omega)]; omega
  h_eval w hw l := by
    rw [List.length_append, List.length_singleton] at hw
    rw [wires_append_one]
    have hlen : (Circuit.wires ⟨st.gates, 0⟩
        (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).length = 2 * n + st.gates.length := by
      rw [wires_length, List.length_ofFn]
    by_cases hwlt : w < 2 * n + st.gates.length
    · rw [List.getD_append _ _ _ _ (by omega), Function.update_of_ne (by omega)]
      exact st.h_eval w hwlt l
    · have hweq : w = 2 * n + st.gates.length := by omega
      subst hweq
      rw [Function.update_self, getD_snoc _ _ _ _ hlen]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        id_eq, Bool.or_false]
      rw [st.h_eval u hu l, st.h_eval v hv l]
      simp [Finset.mem_union]

private lemma St.addOr_extends {n h : ℕ} (st : St n h) (u v : ℕ)
    (hu : u < 2 * n + st.gates.length) (hv : v < 2 * n + st.gates.length)
    (hlev : max (st.lvl u) (st.lvl v) + 1 ≤ h) :
    st.Extends (st.addOr u v hu hv hlev) := by
  refine ⟨by simp [St.addOr], fun w hw => ?_⟩
  simp [St.addOr, Function.update_of_ne (by omega : w ≠ 2 * n + st.gates.length)]

private lemma St.addOr_len {n h : ℕ} (st : St n h) (u v : ℕ)
    (hu : u < 2 * n + st.gates.length) (hv : v < 2 * n + st.gates.length)
    (hlev : max (st.lvl u) (st.lvl v) + 1 ≤ h) :
    (st.addOr u v hu hv hlev).gates.length = st.gates.length + 1 := by
  simp [St.addOr]

private lemma St.addOr_supp_new {n h : ℕ} (st : St n h) (u v : ℕ)
    (hu : u < 2 * n + st.gates.length) (hv : v < 2 * n + st.gates.length)
    (hlev : max (st.lvl u) (st.lvl v) + 1 ≤ h) :
    (st.addOr u v hu hv hlev).supp (2 * n + st.gates.length) = st.supp u ∪ st.supp v := by
  simp [St.addOr]

private lemma St.addOr_lvl_new {n h : ℕ} (st : St n h) (u v : ℕ)
    (hu : u < 2 * n + st.gates.length) (hv : v < 2 * n + st.gates.length)
    (hlev : max (st.lvl u) (st.lvl v) + 1 ≤ h) :
    (st.addOr u v hu hv hlev).lvl (2 * n + st.gates.length) = max (st.lvl u) (st.lvl v) + 1 := by
  simp [St.addOr]

private def listUnion {α : Type*} [DecidableEq α] (f : ℕ → Finset α) : List ℕ → Finset α
  | [] => ∅
  | x :: xs => f x ∪ listUnion f xs

private lemma listUnion_append {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (l1 l2 : List ℕ) :
    listUnion f (l1 ++ l2) = listUnion f l1 ∪ listUnion f l2 := by
  induction l1 with
  | nil => simp [listUnion]
  | cons x xs ih => simp [listUnion, ih, Finset.union_assoc]

private lemma listUnion_congr {α : Type*} [DecidableEq α] {f g : ℕ → Finset α} {l : List ℕ}
    (h : ∀ x ∈ l, f x = g x) : listUnion f l = listUnion g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listUnion]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private lemma buildBalanced {n h : ℕ} :
    ∀ (e : ℕ), e ≤ h →
    ∀ (st : St n h) (xs : List ℕ),
      xs.length = 2 ^ e →
      (∀ x ∈ xs, x < 2 * n + st.gates.length ∧ st.lvl x = 0) →
      ∃ (st' : St n h) (w : ℕ),
        st.Extends st' ∧
        w < 2 * n + st'.gates.length ∧
        st'.gates.length ≤ st.gates.length + (2 ^ e - 1) ∧
        st'.lvl w ≤ e ∧
        st'.supp w = listUnion st.supp xs := by
  intro e
  induction e with
  | zero =>
    intro _ st xs hlen hxs
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      cases rest with
      | nil =>
        have hx := hxs x List.mem_cons_self
        refine ⟨st, x, St.Extends.refl st, hx.1, by simp, by omega, ?_⟩
        simp [listUnion]
      | cons _ _ => simp at hlen
  | succ e ih =>
    intro heh st xs hlen hxs
    have hsplit : xs.take (2 ^ e) ++ xs.drop (2 ^ e) = xs := List.take_append_drop _ _
    have hlen1 : (xs.take (2 ^ e)).length = 2 ^ e := by
      rw [List.length_take, hlen, Nat.pow_succ]; omega
    have hlen2 : (xs.drop (2 ^ e)).length = 2 ^ e := by
      rw [List.length_drop, hlen, Nat.pow_succ]; omega
    have hxs1 : ∀ x ∈ xs.take (2 ^ e), x < 2 * n + st.gates.length ∧ st.lvl x = 0 :=
      fun x hx => hxs x (List.mem_of_mem_take hx)
    obtain ⟨st1, w1, hext1, hw1, hsz1, hlvl1, hsupp1⟩ := ih (by omega) st (xs.take (2 ^ e)) hlen1 hxs1
    have hxs2 : ∀ x ∈ xs.drop (2 ^ e), x < 2 * n + st1.gates.length ∧ st1.lvl x = 0 := by
      intro x hx
      have h0 := hxs x (List.mem_of_mem_drop hx)
      exact ⟨by have := hext1.1; omega, (hext1.2 x h0.1).2.trans h0.2⟩
    obtain ⟨st2, w2, hext2, hw2, hsz2, hlvl2, hsupp2⟩ := ih (by omega) st1 (xs.drop (2 ^ e)) hlen2 hxs2
    have hw1' : w1 < 2 * n + st2.gates.length := by have := hext2.1; omega
    have hlvl1' : st2.lvl w1 ≤ e := by rw [(hext2.2 w1 hw1).2]; exact hlvl1
    have hlev : max (st2.lvl w1) (st2.lvl w2) + 1 ≤ h := by omega
    let st3 := st2.addOr w1 w2 hw1' hw2 hlev
    have hext3 : st2.Extends st3 := st2.addOr_extends w1 w2 hw1' hw2 hlev
    refine ⟨st3, 2 * n + st2.gates.length, hext1.trans (hext2.trans hext3), ?_, ?_, ?_, ?_⟩
    · rw [St.addOr_len]; omega
    · rw [St.addOr_len, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
      omega
    · rw [St.addOr_lvl_new]; omega
    · rw [St.addOr_supp_new, (hext2.2 w1 hw1).1, hsupp1, hsupp2]
      have hcongr2 : listUnion st1.supp (xs.drop (2 ^ e)) = listUnion st.supp (xs.drop (2 ^ e)) :=
        listUnion_congr (fun x hx => (hext1.2 x (hxs x (List.mem_of_mem_drop hx)).1).1)
      rw [hcongr2, ← listUnion_append, hsplit]

private def sliceChunks {α : Type*} (c : ℕ) (hc : 0 < c) (l : List α) :
    List (List α) × List α :=
  if h : c ≤ l.length then
    let res := sliceChunks c hc (l.drop c)
    (l.take c :: res.1, res.2)
  else
    ([], l)
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

private lemma sliceChunks_spec {α : Type*} (c : ℕ) (hc : 0 < c) :
    ∀ (l : List α),
      (∀ ch ∈ (sliceChunks c hc l).1, ch.length = c) ∧
      (sliceChunks c hc l).2.length < c ∧
      (sliceChunks c hc l).1.flatten ++ (sliceChunks c hc l).2 = l ∧
      (sliceChunks c hc l).1.length = l.length / c := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    subst hlen
    unfold sliceChunks
    by_cases h : c ≤ l.length
    · rw [dif_pos h]
      have hdrop : (l.drop c).length < l.length := by simp; omega
      obtain ⟨hch, hrem, hflat, hcnt⟩ := ih (l.drop c).length hdrop (l.drop c) rfl
      refine ⟨?_, hrem, ?_, ?_⟩
      · intro ch hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp [List.length_take]; omega
        · exact hch ch hmem
      · simp only [List.flatten_cons, List.append_assoc, hflat, List.take_append_drop]
      · simp only [List.length_cons, hcnt, List.length_drop]
        have : l.length = (l.length - c) + c := by omega
        conv_rhs => rw [this, Nat.add_div_right _ hc]
    · rw [dif_neg h]
      refine ⟨by simp, by dsimp only; omega, by simp, ?_⟩
      simp only [List.length_nil]
      exact (Nat.div_eq_of_lt (by omega)).symm

private lemma nodup_flatten_disjoint {α : Type*} [DecidableEq α] :
    ∀ (ls : List (List α)) (rem : List α),
      (ls.flatten ++ rem).Nodup →
      ls.Pairwise (fun a b => Disjoint a.toFinset b.toFinset) ∧
      (∀ a ∈ ls, Disjoint a.toFinset rem.toFinset) ∧
      (∀ a ∈ ls, a.Nodup) ∧ rem.Nodup := by
  intro ls
  induction ls with
  | nil =>
    intro rem hnd
    simpa using hnd
  | cons a rest ih =>
    intro rem hnd
    simp only [List.flatten_cons, List.append_assoc] at hnd
    rw [List.nodup_append] at hnd
    obtain ⟨ha_nd, hrest_nd, hdisj⟩ := hnd
    obtain ⟨hpw, hremd, hall_nd, hr_nd⟩ := ih rem hrest_nd
    refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_, ?_, hr_nd⟩
    · intro b hb
      rw [Finset.disjoint_left]
      intro x hxa hxb
      rw [List.mem_toFinset] at hxa hxb
      exact hdisj x hxa x (List.mem_append_left _ (List.mem_flatten.mpr ⟨b, hb, hxb⟩)) rfl
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [Finset.disjoint_left]
        intro x hxa hxr
        rw [List.mem_toFinset] at hxa hxr
        exact hdisj x hxa x (List.mem_append_right _ hxr) rfl
      · exact hremd b hb
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ha_nd
      · exact hall_nd b hb

private def listDisjUnion {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | s :: ss => s ∪ listDisjUnion ss

private lemma mem_listDisjUnion {α : Type*} [DecidableEq α] {x : α} {ls : List (Finset α)} :
    x ∈ listDisjUnion ls ↔ ∃ s ∈ ls, x ∈ s := by
  induction ls with
  | nil => simp [listDisjUnion]
  | cons s ss ih => simp [listDisjUnion, ih]

private lemma listDisjUnion_append {α : Type*} [DecidableEq α] (l1 l2 : List (Finset α)) :
    listDisjUnion (l1 ++ l2) = listDisjUnion l1 ∪ listDisjUnion l2 := by
  induction l1 with
  | nil => simp [listDisjUnion]
  | cons s ss ih => simp [listDisjUnion, ih, Finset.union_assoc]

private lemma listDisjUnion_toFinset_eq_flatten {α : Type*} [DecidableEq α] (ls : List (List α)) :
    listDisjUnion (ls.map List.toFinset) = ls.flatten.toFinset := by
  induction ls with
  | nil => simp [listDisjUnion]
  | cons a rest ih =>
    ext x
    simp [listDisjUnion, ih]

private lemma card_listDisjUnion {α : Type*} [DecidableEq α] :
    ∀ (ls : List (Finset α)), ls.Pairwise Disjoint →
      (listDisjUnion ls).card = (ls.map Finset.card).sum := by
  intro ls hpw
  induction ls with
  | nil => simp [listDisjUnion]
  | cons s ss ih =>
    rw [List.pairwise_cons] at hpw
    simp only [listDisjUnion, List.map_cons, List.sum_cons]
    have hdisj : Disjoint s (listDisjUnion ss) := by
      rw [Finset.disjoint_left]
      intro x hxs hxss
      rw [mem_listDisjUnion] at hxss
      obtain ⟨t, ht, hxt⟩ := hxss
      exact Finset.disjoint_left.mp (hpw.1 t ht) hxs hxt
    rw [Finset.card_union_of_disjoint hdisj, ih hpw.2]

private def ValidBag {n h : ℕ} (st : St n h) (cs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ cs, p.2 < 2 * n + st.gates.length ∧ st.lvl p.2 ≤ p.1 ∧ (st.supp p.2).card = 2 ^ p.1) ∧
  cs.Pairwise (fun p q => Disjoint (st.supp p.2) (st.supp q.2))

private def bagUnion {n h : ℕ} (st : St n h) (cs : List (ℕ × ℕ)) : Finset (Fin (2 * n)) :=
  listDisjUnion (cs.map (fun p => st.supp p.2))

private def bagPowSum (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map (fun p => 2 ^ p.1)).sum

private lemma validBag_card {n h : ℕ} {st : St n h} {cs : List (ℕ × ℕ)} (hv : ValidBag st cs) :
    (bagUnion st cs).card = bagPowSum cs := by
  unfold bagUnion bagPowSum
  have hpw : (cs.map (fun p => st.supp p.2)).Pairwise Disjoint :=
    List.pairwise_map.mpr hv.2
  rw [card_listDisjUnion _ hpw, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact (hv.1 p hp).2.2

private lemma validBag_extends {n h : ℕ} {st1 st2 : St n h} (hext : st1.Extends st2)
    {cs : List (ℕ × ℕ)} (hv : ValidBag st1 cs) :
    ValidBag st2 cs ∧ bagUnion st2 cs = bagUnion st1 cs := by
  have h1 : ∀ p ∈ cs, p.2 < 2 * n + st2.gates.length ∧ st2.lvl p.2 ≤ p.1 ∧
      (st2.supp p.2).card = 2 ^ p.1 := by
    intro p hp
    have h0 := hv.1 p hp
    have ⟨hs, hl⟩ := hext.2 p.2 h0.1
    exact ⟨by have := hext.1; omega, by rw [hl]; exact h0.2.1, by rw [hs]; exact h0.2.2⟩
  have hpw : cs.Pairwise (fun p q => Disjoint (st2.supp p.2) (st2.supp q.2)) := by
    have hsub : ∀ {a b : ℕ × ℕ}, a ∈ cs → b ∈ cs →
        Disjoint (st1.supp a.2) (st1.supp b.2) → Disjoint (st2.supp a.2) (st2.supp b.2) := by
      intro a b ha hb hd
      rw [(hext.2 a.2 (hv.1 a ha).1).1, (hext.2 b.2 (hv.1 b hb).1).1]
      exact hd
    exact List.Pairwise.imp_of_mem hsub hv.2
  have hun : bagUnion st2 cs = bagUnion st1 cs := by
    unfold bagUnion
    congr 1
    apply List.map_congr_left
    intro p hp
    exact (hext.2 p.2 (hv.1 p hp).1).1
  exact ⟨⟨h1, hpw⟩, hun⟩

private lemma insertCarry {n h : ℕ} :
    ∀ (acc : List (ℕ × ℕ)) (st : St n h) (e w : ℕ),
      ValidBag st acc →
      acc.Pairwise (fun p q => p.1 < q.1) →
      w < 2 * n + st.gates.length →
      st.lvl w ≤ e →
      (st.supp w).card = 2 ^ e →
      (∀ p ∈ acc, Disjoint (st.supp w) (st.supp p.2)) →
      2 ^ e + bagPowSum acc ≤ 2 ^ h →
      ∃ (st' : St n h) (acc' : List (ℕ × ℕ)),
        st.Extends st' ∧
        ValidBag st' acc' ∧
        acc'.Pairwise (fun p q => p.1 < q.1) ∧
        bagUnion st' acc' = st.supp w ∪ bagUnion st acc ∧
        bagPowSum acc' = 2 ^ e + bagPowSum acc ∧
        (st'.gates.length - st.gates.length) + acc'.length = acc.length + 1 ∧
        (∀ m : ℕ, m < e → (∀ p ∈ acc, m < p.1) → ∀ q ∈ acc', m < q.1) := by
  intro acc
  induction acc with
  | nil =>
    intro st e w _ _ hw hlv hcard _ _
    refine ⟨st, [(e, w)], St.Extends.refl st, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · exact ⟨by simpa using ⟨hw, hlv, hcard⟩, List.pairwise_singleton _ _⟩
    · simp [bagUnion, listDisjUnion]
    · simp [bagPowSum]
    · simp
    · intro m hm _ q hq
      simp only [List.mem_singleton] at hq
      subst hq; exact hm
  | cons p rest ih =>
    intro st e w hvb hinc hw hlv hcard hdisj hbound
    have hvb_rest : ValidBag st rest :=
      ⟨fun q hq => hvb.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hvb.2).2⟩
    have hinc_rest : rest.Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hinc).2
    have hinc_p : ∀ q ∈ rest, p.1 < q.1 := (List.pairwise_cons.mp hinc).1
    have hp0 := hvb.1 p List.mem_cons_self
    have hdisj_p : Disjoint (st.supp w) (st.supp p.2) := hdisj p List.mem_cons_self
    have hdisj_rest : ∀ q ∈ rest, Disjoint (st.supp w) (st.supp q.2) :=
      fun q hq => hdisj q (List.mem_cons_of_mem _ hq)
    have hdisj_pr : ∀ q ∈ rest, Disjoint (st.supp p.2) (st.supp q.2) :=
      (List.pairwise_cons.mp hvb.2).1
    by_cases hlt : e < p.1
    · refine ⟨st, (e, w) :: p :: rest, St.Extends.refl st, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, List.pairwise_cons.mpr ⟨hdisj, hvb.2⟩⟩
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hw, hlv, hcard⟩
        · exact hvb.1 q hq
      · refine List.pairwise_cons.mpr ⟨?_, hinc⟩
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hlt
        · exact lt_trans hlt (hinc_p q hq)
      · simp [bagUnion, listDisjUnion]
      · simp [bagPowSum]
      · simp
      · intro m hm hall q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hm
        · exact hall q hq
    · by_cases hgt : p.1 < e
      · have hbound_rest : 2 ^ e + bagPowSum rest ≤ 2 ^ h := by
          simp only [bagPowSum, List.map_cons, List.sum_cons] at hbound ⊢
          omega
        obtain ⟨st', rest', hext, hvb', hinc', hun', hsum', hcnt', hmin'⟩ :=
          ih st e w hvb_rest hinc_rest hw hlv hcard hdisj_rest hbound_rest
        have hp_ext := hext.2 p.2 hp0.1
        have hdisj_p_rest' : ∀ q ∈ rest', Disjoint (st'.supp p.2) (st'.supp q.2) := by
          intro q hq
          rw [Finset.disjoint_left]
          intro x hxp hxq
          have hmem : x ∈ bagUnion st' rest' := by
            unfold bagUnion
            rw [mem_listDisjUnion]
            exact ⟨st'.supp q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, hxq⟩
          rw [hun', Finset.mem_union] at hmem
          rw [hp_ext.1] at hxp
          rcases hmem with hxw | hxr
          · exact Finset.disjoint_left.mp hdisj_p hxw hxp
          · unfold bagUnion at hxr
            rw [mem_listDisjUnion] at hxr
            obtain ⟨S, hS, hxS⟩ := hxr
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
            exact Finset.disjoint_left.mp (hdisj_pr r hr) hxp hxS
        have hinc_p_rest' : ∀ q ∈ rest', p.1 < q.1 := hmin' p.1 hgt hinc_p
        refine ⟨st', p :: rest', hext, ?_, List.pairwise_cons.mpr ⟨hinc_p_rest', hinc'⟩, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, List.pairwise_cons.mpr ⟨hdisj_p_rest', hvb'.2⟩⟩
          intro q hq
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨by have := hext.1; omega, by rw [hp_ext.2]; exact hp0.2.1,
              by rw [hp_ext.1]; exact hp0.2.2⟩
          · exact hvb'.1 q hq
        · simp only [bagUnion, List.map_cons, listDisjUnion]
          rw [hp_ext.1, show listDisjUnion (rest'.map (fun q => st'.supp q.2)) = bagUnion st' rest' from rfl, hun']
          ext x; simp only [Finset.mem_union]; tauto
        · simp only [bagPowSum, List.map_cons, List.sum_cons] at hsum' ⊢
          omega
        · simp only [List.length_cons]; omega
        · intro m hm hall q hq
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hall q List.mem_cons_self
          · exact hmin' m hm (fun r hr => hall r (List.mem_cons_of_mem _ hr)) q hq
      · have heq : p.1 = e := by omega
        have hpow_le : 2 ^ (e + 1) ≤ 2 ^ h := by
          simp only [bagPowSum, List.map_cons, List.sum_cons] at hbound
          rw [heq] at hbound
          rw [Nat.pow_succ]; omega
        have heh : e + 1 ≤ h :=
          (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
        have hlev_new : max (st.lvl w) (st.lvl p.2) + 1 ≤ h := by
          have := hp0.2.1; omega
        let st1 := st.addOr w p.2 hw hp0.1 hlev_new
        have hext1 : st.Extends st1 := st.addOr_extends w p.2 hw hp0.1 hlev_new
        let w_new := 2 * n + st.gates.length
        have hw_new : w_new < 2 * n + st1.gates.length := by rw [St.addOr_len]; omega
        have hlv_new : st1.lvl w_new ≤ e + 1 := by
          rw [St.addOr_lvl_new]; have := hp0.2.1; omega
        have hsupp_new : st1.supp w_new = st.supp w ∪ st.supp p.2 :=
          st.addOr_supp_new w p.2 hw hp0.1 hlev_new
        have hcard_new : (st1.supp w_new).card = 2 ^ (e + 1) := by
          rw [hsupp_new, Finset.card_union_of_disjoint hdisj_p, hcard, hp0.2.2, heq, Nat.pow_succ]
          omega
        obtain ⟨hvb_rest1, hun_rest1⟩ := validBag_extends hext1 hvb_rest
        have hdisj_new : ∀ q ∈ rest, Disjoint (st1.supp w_new) (st1.supp q.2) := by
          intro q hq
          rw [hsupp_new, (hext1.2 q.2 (hvb_rest.1 q hq).1).1]
          exact Finset.disjoint_union_left.mpr ⟨hdisj_rest q hq, hdisj_pr q hq⟩
        have hbound_rest : 2 ^ (e + 1) + bagPowSum rest ≤ 2 ^ h := by
          simp only [bagPowSum, List.map_cons, List.sum_cons] at hbound ⊢
          rw [heq] at hbound
          rw [Nat.pow_succ]; omega
        obtain ⟨st', acc', hext2, hvb', hinc', hun', hsum', hcnt', hmin'⟩ :=
          ih st1 (e + 1) w_new hvb_rest1 hinc_rest hw_new hlv_new hcard_new hdisj_new hbound_rest
        refine ⟨st', acc', hext1.trans hext2, hvb', hinc', ?_, ?_, ?_, ?_⟩
        · rw [hun', hsupp_new, hun_rest1]
          simp [bagUnion, listDisjUnion, Finset.union_assoc]
        · rw [hsum']
          simp only [bagPowSum, List.map_cons, List.sum_cons]
          rw [heq, Nat.pow_succ]; omega
        · have hlen1 : st1.gates.length = st.gates.length + 1 := st.addOr_len w p.2 hw hp0.1 hlev_new
          have hle1 : st1.gates.length ≤ st'.gates.length := hext2.1
          simp only [List.length_cons]
          omega
        · intro m hm hall q hq
          exact hmin' m (by omega) (fun r hr => hall r (List.mem_cons_of_mem _ hr)) q hq

private lemma foldInsertCarry {n h : ℕ} :
    ∀ (cs acc : List (ℕ × ℕ)) (st : St n h),
      ValidBag st cs →
      ValidBag st acc →
      acc.Pairwise (fun p q => p.1 < q.1) →
      (∀ p ∈ cs, ∀ q ∈ acc, Disjoint (st.supp p.2) (st.supp q.2)) →
      bagPowSum cs + bagPowSum acc ≤ 2 ^ h →
      ∃ (st' : St n h) (acc' : List (ℕ × ℕ)),
        st.Extends st' ∧
        ValidBag st' acc' ∧
        acc'.Pairwise (fun p q => p.1 < q.1) ∧
        bagUnion st' acc' = bagUnion st cs ∪ bagUnion st acc ∧
        bagPowSum acc' = bagPowSum cs + bagPowSum acc ∧
        (st'.gates.length - st.gates.length) + acc'.length = cs.length + acc.length := by
  intro cs
  induction cs with
  | nil =>
    intro acc st _ hvb_acc hinc _ _
    refine ⟨st, acc, St.Extends.refl st, hvb_acc, hinc, ?_, ?_, ?_⟩
    · simp [bagUnion, listDisjUnion]
    · simp [bagPowSum]
    · simp
  | cons p rest ih =>
    intro acc st hvb_cs hvb_acc hinc hdisj hbound
    have hp := hvb_cs.1 p List.mem_cons_self
    have hvb_rest : ValidBag st rest :=
      ⟨fun q hq => hvb_cs.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hvb_cs.2).2⟩
    have hdisj_pr : ∀ q ∈ rest, Disjoint (st.supp p.2) (st.supp q.2) :=
      (List.pairwise_cons.mp hvb_cs.2).1
    have hdisj_pa : ∀ q ∈ acc, Disjoint (st.supp p.2) (st.supp q.2) :=
      fun q hq => hdisj p List.mem_cons_self q hq
    have hbound1 : 2 ^ p.1 + bagPowSum acc ≤ 2 ^ h := by
      simp only [bagPowSum, List.map_cons, List.sum_cons] at hbound ⊢
      omega
    obtain ⟨st1, acc1, hext1, hvb1, hinc1, hun1, hsum1, hcnt1, _⟩ :=
      insertCarry acc st p.1 p.2 hvb_acc hinc hp.1 hp.2.1 hp.2.2 hdisj_pa hbound1
    obtain ⟨hvb_rest1, hun_rest1⟩ := validBag_extends hext1 hvb_rest
    have hdisj_rest1 : ∀ r ∈ rest, ∀ q ∈ acc1, Disjoint (st1.supp r.2) (st1.supp q.2) := by
      intro r hr q hq
      rw [Finset.disjoint_left]
      intro x hxr hxq
      have hmem : x ∈ bagUnion st1 acc1 := by
        unfold bagUnion
        rw [mem_listDisjUnion]
        exact ⟨st1.supp q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, hxq⟩
      rw [hun1, Finset.mem_union] at hmem
      have hxr0 : x ∈ st.supp r.2 := by
        rw [(hext1.2 r.2 (hvb_rest.1 r hr).1).1] at hxr; exact hxr
      rcases hmem with hxp | hxa
      · exact Finset.disjoint_left.mp (hdisj_pr r hr) hxp hxr0
      · unfold bagUnion at hxa
        rw [mem_listDisjUnion] at hxa
        obtain ⟨S, hS, hxS⟩ := hxa
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hS
        exact Finset.disjoint_left.mp (hdisj r (List.mem_cons_of_mem _ hr) a ha) hxr0 hxS
    have hbound2 : bagPowSum rest + bagPowSum acc1 ≤ 2 ^ h := by
      rw [hsum1]
      simp only [bagPowSum, List.map_cons, List.sum_cons] at hbound ⊢
      omega
    obtain ⟨st2, acc2, hext2, hvb2, hinc2, hun2, hsum2, hcnt2⟩ :=
      ih acc1 st1 hvb_rest1 hvb1 hinc1 hdisj_rest1 hbound2
    refine ⟨st2, acc2, hext1.trans hext2, hvb2, hinc2, ?_, ?_, ?_⟩
    · rw [hun2, hun_rest1, hun1]
      simp only [bagUnion, List.map_cons, listDisjUnion]
      ext x; simp [or_left_comm, or_comm]
    · rw [hsum2, hsum1]
      simp only [bagPowSum, List.map_cons, List.sum_cons]
      omega
    · have h1 := hext1.1
      have h2 := hext2.1
      simp only [List.length_cons]
      omega

private lemma joinTail {n h : ℕ} :
    ∀ (tail : List (ℕ × ℕ)) (st : St n h) (eAcc wAcc : ℕ),
      tail ≠ [] →
      ValidBag st tail →
      tail.Pairwise (fun p q => p.1 < q.1) →
      wAcc < 2 * n + st.gates.length →
      st.lvl wAcc ≤ eAcc →
      (∀ q ∈ tail, eAcc ≤ q.1) →
      (∀ q ∈ tail, q.1 + 1 ≤ h) →
      ∃ (st' : St n h) (w : ℕ),
        st.Extends st' ∧
        w < 2 * n + st'.gates.length ∧
        st'.gates.length = st.gates.length + tail.length ∧
        st'.supp w = st.supp wAcc ∪ bagUnion st tail ∧
        (∀ d : ℕ, (∀ q ∈ tail, q.1 + 1 ≤ d) → st'.lvl w ≤ d) := by
  intro tail
  induction tail with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons p rest ih =>
    intro st eAcc wAcc _ hvb hinc hwAcc hlAcc heAcc hth
    have hp := hvb.1 p List.mem_cons_self
    have hpe : eAcc ≤ p.1 := heAcc p List.mem_cons_self
    have hph : p.1 + 1 ≤ h := hth p List.mem_cons_self
    have hlev : max (st.lvl wAcc) (st.lvl p.2) + 1 ≤ h := by
      have := hp.2.1; omega
    let st1 := st.addOr wAcc p.2 hwAcc hp.1 hlev
    have hext1 : st.Extends st1 := st.addOr_extends wAcc p.2 hwAcc hp.1 hlev
    let w1 := 2 * n + st.gates.length
    have hw1 : w1 < 2 * n + st1.gates.length := by rw [St.addOr_len]; omega
    have hlv1 : st1.lvl w1 ≤ p.1 + 1 := by
      rw [St.addOr_lvl_new]; have := hp.2.1; omega
    have hsupp1 : st1.supp w1 = st.supp wAcc ∪ st.supp p.2 :=
      st.addOr_supp_new wAcc p.2 hwAcc hp.1 hlev
    cases rest with
    | nil =>
      refine ⟨st1, w1, hext1, hw1, ?_, ?_, ?_⟩
      · rw [St.addOr_len]; simp
      · rw [hsupp1]; simp [bagUnion, listDisjUnion]
      · intro d hd
        have hpd := hd p List.mem_cons_self
        omega
    | cons q rest' =>
      have hvb_rest : ValidBag st (q :: rest') :=
        ⟨fun r hr => hvb.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hvb.2).2⟩
      obtain ⟨hvb_rest1, hun_rest1⟩ := validBag_extends hext1 hvb_rest
      have hinc_rest : (q :: rest').Pairwise (fun a b => a.1 < b.1) :=
        (List.pairwise_cons.mp hinc).2
      have hp_lt : ∀ r ∈ (q :: rest'), p.1 + 1 ≤ r.1 := fun r hr =>
        (List.pairwise_cons.mp hinc).1 r hr
      have hth_rest : ∀ r ∈ (q :: rest'), r.1 + 1 ≤ h :=
        fun r hr => hth r (List.mem_cons_of_mem _ hr)
      obtain ⟨st2, w2, hext2, hw2, hlen2, hsupp2, hlv2⟩ :=
        ih st1 (p.1 + 1) w1 (List.cons_ne_nil _ _) hvb_rest1 hinc_rest hw1 hlv1 hp_lt hth_rest
      refine ⟨st2, w2, hext1.trans hext2, hw2, ?_, ?_, ?_⟩
      · rw [hlen2, St.addOr_len]; simp; omega
      · rw [hsupp2, hsupp1, hun_rest1]
        simp [bagUnion, listDisjUnion, Finset.union_assoc]
      · intro d hd
        exact hlv2 d (fun r hr => hd r (List.mem_cons_of_mem _ hr))

private lemma pow_lt_bagPowSum_of_tail (e0 : ℕ) (tail : List (ℕ × ℕ)) (q : ℕ × ℕ) (hq : q ∈ tail) :
    2 ^ q.1 < bagPowSum ((e0, 0) :: tail) := by
  have h1 : 1 ≤ 2 ^ e0 := Nat.one_le_pow _ _ (by omega)
  have hmem : 2 ^ q.1 ≤ bagPowSum tail := by
    unfold bagPowSum
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  simp only [bagPowSum, List.map_cons, List.sum_cons] at hmem ⊢
  omega

private lemma combineBag {n h : ℕ} (st : St n h) (cs : List (ℕ × ℕ))
    (hne : cs ≠ []) (hvb : ValidBag st cs) (hbound : bagPowSum cs ≤ 2 ^ h) :
    ∃ (st' : St n h) (w : ℕ),
      st.Extends st' ∧
      w < 2 * n + st'.gates.length ∧
      st'.gates.length ≤ st.gates.length + cs.length ∧
      st'.supp w = bagUnion st cs ∧
      (∀ d : ℕ, bagPowSum cs ≤ 2 ^ d → st'.lvl w ≤ d) := by
  have hvb_nil : ValidBag st [] := ⟨by simp, List.Pairwise.nil⟩
  obtain ⟨st1, bin, hext1, hvb1, hinc1, hun1, hsum1, hcnt1⟩ :=
    foldInsertCarry cs [] st hvb hvb_nil List.Pairwise.nil (by simp) (by simpa [bagPowSum] using hbound)
  have hun1' : bagUnion st1 bin = bagUnion st cs := by
    simpa [bagUnion, listDisjUnion] using hun1
  have hsum1' : bagPowSum bin = bagPowSum cs := by
    simpa [bagPowSum] using hsum1
  cases bin with
  | nil =>
    exfalso
    cases cs with
    | nil => exact hne rfl
    | cons p rest =>
      have hpos : 1 ≤ bagPowSum (p :: rest) := by
        simp only [bagPowSum, List.map_cons, List.sum_cons]
        have := Nat.one_le_pow p.1 2 (by omega)
        omega
      simp [bagPowSum] at hsum1'
      omega
  | cons p rest =>
    cases rest with
    | nil =>
      have hp := hvb1.1 p List.mem_cons_self
      refine ⟨st1, p.2, hext1, hp.1, ?_, ?_, ?_⟩
      · simp only [List.length_nil, Nat.add_zero, List.length_singleton] at hcnt1
        have := hext1.1; omega
      · rw [← hun1']; simp [bagUnion, listDisjUnion]
      · intro d hd
        rw [← hsum1'] at hd
        simp only [bagPowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hd
        have hle : p.1 ≤ d := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hd
        exact le_trans hp.2.1 hle
    | cons q rest' =>
      have hp := hvb1.1 p List.mem_cons_self
      have hvb_tail : ValidBag st1 (q :: rest') :=
        ⟨fun r hr => hvb1.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hvb1.2).2⟩
      have hinc_tail : (q :: rest').Pairwise (fun a b => a.1 < b.1) :=
        (List.pairwise_cons.mp hinc1).2
      have he_le : ∀ r ∈ (q :: rest'), p.1 ≤ r.1 :=
        fun r hr => le_of_lt ((List.pairwise_cons.mp hinc1).1 r hr)
      have htail_lt : ∀ (d : ℕ), bagPowSum cs ≤ 2 ^ d → ∀ r ∈ (q :: rest'), r.1 + 1 ≤ d := by
        intro d hd r hr
        have hlt : 2 ^ r.1 < 2 ^ d := by
          have h1 : 2 ^ r.1 < bagPowSum ((p.1, 0) :: q :: rest') :=
            pow_lt_bagPowSum_of_tail p.1 (q :: rest') r hr
          have h2 : bagPowSum ((p.1, 0) :: q :: rest') = bagPowSum (p :: q :: rest') := by
            simp [bagPowSum]
          omega
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      obtain ⟨st2, w, hext2, hw, hlen2, hsupp2, hlv2⟩ :=
        joinTail (q :: rest') st1 p.1 p.2 (List.cons_ne_nil _ _) hvb_tail hinc_tail
          hp.1 hp.2.1 he_le (htail_lt h hbound)
      refine ⟨st2, w, hext1.trans hext2, hw, ?_, ?_, ?_⟩
      · simp only [List.length_nil, Nat.add_zero, List.length_cons] at hcnt1
        simp only [List.length_cons] at hlen2
        have := hext1.1
        omega
      · rw [hsupp2, ← hun1']
        simp [bagUnion, listDisjUnion]
      · intro d hd
        exact hlv2 d (htail_lt d hd)

private def evenWire (n : ℕ) (x : Fin n) : Fin (2 * n) :=
  ⟨2 * x.val, by omega⟩

private def oddWire (n : ℕ) (x : Fin n) : Fin (2 * n) :=
  ⟨2 * x.val + 1, by omega⟩

private lemma evenWire_inj (n : ℕ) : Function.Injective (evenWire n) := by
  intro a b h
  have hv : 2 * a.val = 2 * b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private def evenSupp {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  A.image (evenWire n)

private lemma card_evenSupp {n : ℕ} (A : Finset (Fin n)) :
    (evenSupp A).card = A.card :=
  Finset.card_image_of_injective A (evenWire_inj n)

private lemma disjoint_evenSupp {n : ℕ} {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (evenSupp A) (evenSupp B) := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  rcases Finset.mem_image.mp hyA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hyB with ⟨b, hb, hEq⟩
  have hab : a = b := evenWire_inj n hEq.symm
  subst hab
  exact Finset.disjoint_left.mp h ha hb

private lemma disjoint_odd_evenSupp {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    Disjoint ({oddWire n i} : Finset (Fin (2 * n))) (evenSupp A) := by
  rw [Finset.disjoint_singleton_left]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨a, _, hEq⟩
  have hv : 2 * a.val = 2 * i.val + 1 := congrArg Fin.val hEq
  omega

private lemma listUnion_evenWires {n h : ℕ} (st : St n h) (hext : (St.init n h).Extends st)
    (l : List (Fin n)) :
    listUnion st.supp (l.map (fun x : Fin n => 2 * x.val)) = evenSupp l.toFinset := by
  induction l with
  | nil => simp [listUnion, evenSupp]
  | cons a rest ih =>
    simp only [List.map_cons, listUnion, List.toFinset_cons, evenSupp, Finset.image_insert]
    rw [ih]
    have ha : 2 * a.val < 2 * n + (St.init n h).gates.length := by simp [St.init]
    have hsupp : st.supp (2 * a.val) = {evenWire n a} := by
      rw [(hext.2 (2 * a.val) ha).1]
      simp [St.init, evenWire, show 2 * a.val < 2 * n by omega]
    rw [hsupp]
    rfl

private lemma buildManyBalanced {n h : ℕ} :
    ∀ (items : List (ℕ × Finset (Fin n))) (st : St n h),
      (St.init n h).Extends st →
      (∀ p ∈ items, p.1 ≤ h ∧ p.2.card = 2 ^ p.1) →
      ∃ st' : St n h,
        st.Extends st' ∧
        st'.gates.length ≤ st.gates.length + (items.map (fun p => 2 ^ p.1)).sum ∧
        ∀ p ∈ items, ∃ w < 2 * n + st'.gates.length, st'.lvl w ≤ p.1 ∧ st'.supp w = evenSupp p.2 := by
  intro items
  induction items with
  | nil =>
    intro st _ _
    exact ⟨st, St.Extends.refl st, by simp, by simp⟩
  | cons p rest ih =>
    intro st hinit hall
    have hp := hall p List.mem_cons_self
    let xs := p.2.toList.map (fun x : Fin n => 2 * x.val)
    have hxs_len : xs.length = 2 ^ p.1 := by
      simp [xs, hp.2]
    have hxs_ok : ∀ x ∈ xs, x < 2 * n + st.gates.length ∧ st.lvl x = 0 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      exact ⟨by omega, st.h_lvl0 (2 * a.val) (by omega)⟩
    obtain ⟨st1, w1, hext1, hw1, hsz1, hlv1, hsupp1⟩ :=
      buildBalanced p.1 hp.1 st xs hxs_len hxs_ok
    have hsupp1' : st1.supp w1 = evenSupp p.2 := by
      rw [hsupp1, listUnion_evenWires st hinit p.2.toList]
      simp [evenSupp]
    obtain ⟨st2, hext2, hsz2, hall2⟩ :=
      ih st1 (hinit.trans hext1) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    refine ⟨st2, hext1.trans hext2, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine ⟨w1, by have := hext2.1; omega, ?_, ?_⟩
        · rw [(hext2.2 w1 hw1).2]; exact hlv1
        · rw [(hext2.2 w1 hw1).1]; exact hsupp1'
      · exact hall2 q hq

private lemma span_card_le (n L t : ℕ) (hL : 0 < L) :
    (Finset.univ.filter (fun x : Fin n => x.val / L = t)).card ≤ L := by
  let f : Fin n → Fin L := fun x => ⟨x.val % L, Nat.mod_lt _ hL⟩
  have hinj : Set.InjOn f (Finset.univ.filter (fun x : Fin n => x.val / L = t)) := by
    intro a ha b hb hEq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
    have hmod : a.val % L = b.val % L := congrArg Fin.val hEq
    have hval : a.val = b.val := by
      rw [← Nat.div_add_mod a.val L, ← Nat.div_add_mod b.val L, ha, hb, hmod]
    exact Fin.ext hval
  calc (Finset.univ.filter (fun x : Fin n => x.val / L = t)).card
      = ((Finset.univ.filter (fun x : Fin n => x.val / L = t)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

private lemma main_proof (n : ℕ) (_hn : 3 ≤ n) (h : ℕ) (hh : 8 ≤ h)
    (h2h : 2 ^ h ≤ n) (_hlt : n < 2 ^ (h + 1))
    (M : Bool → Fin n → Finset (Fin n))
    (hM : ∀ b i, (M b i).Nonempty ∧ (M b i).card ≤ 2 ^ h) :
    ∃ C : Circuit,
      (ReadsBack (2 * n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
          (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      h * C.size ≤ 400 * n * n ∧
      ∃ level : ℕ → ℕ,
        (∀ w < 2 * n, level w = 0) ∧
        (∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) ∧
        ∀ b i, ∃ w < 2 * n + C.size, (∀ d : ℕ, (M b i).card ≤ 2 ^ d → level w ≤ d) ∧
          ∀ l : Fin (2 * n),
            (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
  let k : ℕ := Nat.log 2 (h / 8)
  let b : ℕ := 2 ^ k
  have hb_pos : 1 ≤ b := Nat.one_le_pow k 2 (by omega)
  have hb_le : b ≤ h / 8 := Nat.pow_log_le_self 2 (by omega : h / 8 ≠ 0)
  have hb_gt : h / 8 < 2 * b := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (h / 8)
    rw [Nat.pow_succ, Nat.mul_comm] at this
    exact this
  have h_lt_16b : h < 16 * b := by omega
  have h2b_le : 2 * b ≤ h / 4 := by omega
  have hk_lt_b : k < b := Nat.lt_two_pow_self
  have hk_le_h : k ≤ h := by omega
  have hk1_le_h : k + 1 ≤ h := by omega
  let L : ℕ → ℕ := fun j => b * 2 ^ j
  let c : ℕ → ℕ := fun j => 2 ^ (k - j)
  have hL_pos : ∀ j, 0 < L j := fun j =>
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega : 0 < 2))
  have hc_pos : ∀ j, 0 < c j := fun j => Nat.pow_pos (by omega : 0 < 2)
  have hc_mul : ∀ j ≤ k, c j * 2 ^ j = b := by
    intro j hj
    dsimp only [c, b]
    rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  have hL_eq : ∀ j ≤ k, L j = 4 ^ j * c j := by
    intro j hj
    dsimp only [L]
    have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
    rw [h4, ← hc_mul j hj]
    ring
  let spanNat : ℕ → ℕ → Finset (Fin n) :=
    fun j t => Finset.univ.filter (fun x : Fin n => x.val / L j = t)
  have hspan_empty : ∀ j t, n / L j + 1 ≤ t → spanNat j t = ∅ := by
    intro j t ht
    ext x
    simp only [spanNat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hdiv : x.val / L j ≤ n / L j := Nat.div_le_div_right (le_of_lt x.isLt)
    omega
  have hspan_disj : ∀ j t1 t2, t1 ≠ t2 → Disjoint (spanNat j t1) (spanNat j t2) := by
    intro j t1 t2 hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [spanNat, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hspan_card : ∀ j t, (spanNat j t).card ≤ L j :=
    fun j t => span_card_le n (L j) t (hL_pos j)
  have hchoose_le : ∀ j ≤ k, ∀ t : ℕ, ((spanNat j t).powersetCard (c j)).card ≤ 2 ^ (2 * b) := by
    intro j hj t
    rw [Finset.card_powersetCard]
    have hmono : (spanNat j t).card.choose (c j) ≤ (L j).choose (c j) :=
      Nat.choose_le_choose (c j) (hspan_card j t)
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : L 0 = b := by simp [L]
      have h2 : c 0 = b := by simp [c, b]
      rw [h1, h2, Nat.choose_self] at hmono
      exact le_trans hmono (Nat.one_le_pow _ _ (by omega))
    · have hj1 : 1 ≤ j := by omega
      have hch := choose_four_pow_mul_le j (c j) hj1
      rw [← hL_eq j hj, hc_mul j hj] at hch
      exact le_trans hmono hch

  let scaleItems : Fin (k + 1) → List (ℕ × Finset (Fin n)) := fun j =>
    (List.finRange (n / L j.val + 1)).flatMap fun t =>
      ((spanNat j.val t.val).powersetCard (c j.val)).toList.map fun A => (k - j.val, A)
  let allItems : List (ℕ × Finset (Fin n)) :=
    (List.finRange (k + 1)).flatMap scaleItems
  have hallItems_ok : ∀ p ∈ allItems, p.1 ≤ h ∧ p.2.card = 2 ^ p.1 := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨j, _, hjp⟩
    rcases List.mem_flatMap.mp hjp with ⟨t, _, htp⟩
    rcases List.mem_map.mp htp with ⟨A, hA, rfl⟩
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hA
    exact ⟨by omega, hA.2⟩
  obtain ⟨stP, hinitP, hszP, hmemP⟩ :=
    buildManyBalanced allItems (St.init n h) (St.Extends.refl _) hallItems_ok
  have hprecomp_wire : ∀ j : Fin (k + 1), ∀ t : ℕ, ∀ A : Finset (Fin n),
      A ⊆ spanNat j.val t → A.card = c j.val →
      ∃ w < 2 * n + stP.gates.length, stP.lvl w ≤ k - j.val ∧ stP.supp w = evenSupp A := by
    intro j t A hsub hcard
    have htlt : t < n / L j.val + 1 := by
      by_contra hge
      have hemp := hspan_empty j.val t (by omega)
      rw [hemp, Finset.subset_empty] at hsub
      rw [hsub, Finset.card_empty] at hcard
      have := hc_pos j.val
      omega
    have hmem : (k - j.val, A) ∈ allItems := by
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨⟨t, htlt⟩, List.mem_finRange _, ?_⟩
      rw [List.mem_map]
      exact ⟨A, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩), rfl⟩
    exact hmemP (k - j.val, A) hmem
  have hszP_bound : stP.gates.length ≤ (k + 1) * (2 * n * 2 ^ (2 * b)) := by
    have hinit0 : (St.init n h).gates.length = 0 := rfl
    rw [hinit0, Nat.zero_add] at hszP
    have hsum_all : (allItems.map (fun p => 2 ^ p.1)).sum ≤ (k + 1) * (2 * n * 2 ^ (2 * b)) := by
      have hflat_sum : ∀ {α : Type} (l : List α) (f : α → List (ℕ × Finset (Fin n))),
          ((l.flatMap f).map (fun p => 2 ^ p.1)).sum =
            (l.map (fun a => ((f a).map (fun p => 2 ^ p.1)).sum)).sum := by
        intro α l f
        induction l with
        | nil => simp
        | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      dsimp only [allItems]
      rw [hflat_sum]
      have hscale_le : ∀ j ∈ List.finRange (k + 1),
          ((scaleItems j).map (fun p => 2 ^ p.1)).sum ≤ 2 * n * 2 ^ (2 * b) := by
        intro j _
        dsimp only [scaleItems]
        rw [hflat_sum]
        have ht_le : ∀ t ∈ List.finRange (n / L j.val + 1),
            ((((spanNat j.val t.val).powersetCard (c j.val)).toList.map
                (fun A => (k - j.val, A))).map (fun p => 2 ^ p.1)).sum ≤
              2 ^ (2 * b) * c j.val := by
          intro t _
          rw [List.map_map]
          have hconst : ((((spanNat j.val t.val).powersetCard (c j.val)).toList).map
              (fun _ => 2 ^ (k - j.val))).sum =
              ((spanNat j.val t.val).powersetCard (c j.val)).card * c j.val := by
            rw [List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul]
          change ((((spanNat j.val t.val).powersetCard (c j.val)).toList).map
              (fun _ => 2 ^ (k - j.val))).sum ≤ _
          rw [hconst]
          exact Nat.mul_le_mul_right _ (hchoose_le j.val (by omega) t.val)
        have hsum_t := List.sum_le_length_nsmul _ (2 ^ (2 * b) * c j.val)
          (fun x hx => by
            rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
            exact ht_le t ht)
        simp only [List.length_map, List.length_finRange, smul_eq_mul] at hsum_t
        have hmul_le : (n / L j.val + 1) * c j.val ≤ 2 * n := by
          have hc_le_L : c j.val ≤ L j.val := by
            dsimp only [c, L, b]
            have h1 : 2 ^ (k - j.val) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
            exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
          have h1 : (n / L j.val) * c j.val ≤ n := by
            calc (n / L j.val) * c j.val
                ≤ (n / L j.val) * L j.val := Nat.mul_le_mul_left _ hc_le_L
              _ ≤ n := Nat.div_mul_le_self n (L j.val)
          have h2 : c j.val ≤ n := by
            have hc_le_b : c j.val ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
            have hbh : b ≤ 2 ^ h := by
              have : h ≤ 2 ^ h := le_of_lt Nat.lt_two_pow_self
              omega
            omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
        calc _ ≤ (n / L j.val + 1) * (2 ^ (2 * b) * c j.val) := hsum_t
          _ = ((n / L j.val + 1) * c j.val) * 2 ^ (2 * b) := by ring
          _ ≤ (2 * n) * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hmul_le
      have hsum_j := List.sum_le_length_nsmul _ (2 * n * 2 ^ (2 * b))
        (fun x hx => by
          rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
          exact hscale_le j hj)
      simp only [List.length_map, List.length_finRange, smul_eq_mul] at hsum_j
      exact hsum_j
    exact le_trans hszP hsum_all

  have hdecomp_scale : ∀ (j : Fin (k + 1)) (R : Finset (Fin n)),
      ∃ (ext : List (Finset (Fin n))) (R' : Finset (Fin n)),
        (∀ A ∈ ext, (∃ t : ℕ, A ⊆ spanNat j.val t) ∧ A.card = c j.val) ∧
        ext.Pairwise Disjoint ∧
        (∀ A ∈ ext, Disjoint A R') ∧
        listDisjUnion ext ∪ R' = R ∧
        (∀ t : ℕ, (R' ∩ spanNat j.val t).card < c j.val) ∧
        ext.length = ((List.finRange (n / L j.val + 1)).map
          (fun t => (R ∩ spanNat j.val t.val).card / c j.val)).sum := by
    intro j R
    let piece : Fin (n / L j.val + 1) → List (List (Fin n)) × List (Fin n) := fun t =>
      sliceChunks (c j.val) (hc_pos j.val) (R ∩ spanNat j.val t.val).toList
    let ext : List (Finset (Fin n)) :=
      (List.finRange (n / L j.val + 1)).flatMap fun t => (piece t).1.map List.toFinset
    let R' : Finset (Fin n) :=
      listDisjUnion ((List.finRange (n / L j.val + 1)).map fun t => (piece t).2.toFinset)
    have hpiece_spec : ∀ t : Fin (n / L j.val + 1),
        (∀ ch ∈ (piece t).1, ch.length = c j.val) ∧
        (piece t).2.length < c j.val ∧
        (piece t).1.flatten ++ (piece t).2 = (R ∩ spanNat j.val t.val).toList ∧
        (piece t).1.length = (R ∩ spanNat j.val t.val).card / c j.val := by
      intro t
      have hs := sliceChunks_spec (c j.val) (hc_pos j.val) (R ∩ spanNat j.val t.val).toList
      rw [Finset.length_toList] at hs
      exact hs
    have hpiece_nd : ∀ t : Fin (n / L j.val + 1),
        (piece t).1.Pairwise (fun a b => Disjoint a.toFinset b.toFinset) ∧
        (∀ a ∈ (piece t).1, Disjoint a.toFinset (piece t).2.toFinset) ∧
        (∀ a ∈ (piece t).1, a.Nodup) ∧ (piece t).2.Nodup := by
      intro t
      apply nodup_flatten_disjoint
      rw [(hpiece_spec t).2.2.1]
      exact Finset.nodup_toList _
    have hch_sub : ∀ t : Fin (n / L j.val + 1), ∀ ch ∈ (piece t).1,
        ch.toFinset ⊆ R ∩ spanNat j.val t.val := by
      intro t ch hch x hx
      rw [List.mem_toFinset] at hx
      have hmem : x ∈ (R ∩ spanNat j.val t.val).toList := by
        rw [← (hpiece_spec t).2.2.1]
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨ch, hch, hx⟩)
      exact Finset.mem_toList.mp hmem
    have hrem_sub : ∀ t : Fin (n / L j.val + 1),
        (piece t).2.toFinset ⊆ R ∩ spanNat j.val t.val := by
      intro t x hx
      rw [List.mem_toFinset] at hx
      have hmem : x ∈ (R ∩ spanNat j.val t.val).toList := by
        rw [← (hpiece_spec t).2.2.1]
        exact List.mem_append_right _ hx
      exact Finset.mem_toList.mp hmem
    refine ⟨ext, R', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases List.mem_flatMap.mp hA with ⟨t, _, hAt⟩
      rcases List.mem_map.mp hAt with ⟨ch, hch, rfl⟩
      refine ⟨⟨t.val, Finset.Subset.trans (hch_sub t ch hch) Finset.inter_subset_right⟩, ?_⟩
      rw [List.toFinset_card_of_nodup ((hpiece_nd t).2.2.1 ch hch)]
      exact (hpiece_spec t).1 ch hch
    · have hpw_flat : ∀ (ts : List (Fin (n / L j.val + 1))), ts.Nodup →
          (ts.flatMap fun t => (piece t).1.map List.toFinset).Pairwise Disjoint := by
        intro ts hnd
        induction ts with
        | nil => simp
        | cons t rest ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨List.pairwise_map.mpr (hpiece_nd t).1, ih hnd.2, ?_⟩
          intro A hA B hB
          rcases List.mem_map.mp hA with ⟨chA, hchA, rfl⟩
          rcases List.mem_flatMap.mp hB with ⟨t2, ht2, hBt2⟩
          rcases List.mem_map.mp hBt2 with ⟨chB, hchB, rfl⟩
          have hne : t.val ≠ t2.val := fun hEq => hnd.1 (Fin.ext hEq ▸ ht2)
          exact Disjoint.mono
            (Finset.Subset.trans (hch_sub t chA hchA) Finset.inter_subset_right)
            (Finset.Subset.trans (hch_sub t2 chB hchB) Finset.inter_subset_right)
            (hspan_disj j.val t.val t2.val hne)
      exact hpw_flat (List.finRange _) (List.nodup_finRange _)
    · intro A hA
      rcases List.mem_flatMap.mp hA with ⟨t, _, hAt⟩
      rcases List.mem_map.mp hAt with ⟨ch, hch, rfl⟩
      rw [Finset.disjoint_left]
      intro x hxA hxR'
      dsimp only [R'] at hxR'
      rw [mem_listDisjUnion] at hxR'
      rcases hxR' with ⟨S, hS, hxS⟩
      rcases List.mem_map.mp hS with ⟨t2, _, rfl⟩
      by_cases hEq : t = t2
      · subst hEq
        exact Finset.disjoint_left.mp ((hpiece_nd t).2.1 ch hch) hxA hxS
      · have hne : t.val ≠ t2.val := fun h => hEq (Fin.ext h)
        exact Finset.disjoint_left.mp (hspan_disj j.val t.val t2.val hne)
          (Finset.mem_inter.mp (hch_sub t ch hch hxA)).2
          (Finset.mem_inter.mp (hrem_sub t2 hxS)).2
    · ext x
      dsimp only [R']
      simp only [Finset.mem_union, mem_listDisjUnion]
      constructor
      · rintro (⟨A, hA, hxA⟩ | ⟨S, hS, hxS⟩)
        · rcases List.mem_flatMap.mp hA with ⟨t, _, hAt⟩
          rcases List.mem_map.mp hAt with ⟨ch, hch, rfl⟩
          exact (Finset.mem_inter.mp (hch_sub t ch hch hxA)).1
        · rcases List.mem_map.mp hS with ⟨t, _, rfl⟩
          exact (Finset.mem_inter.mp (hrem_sub t hxS)).1
      · intro hxR
        have htlt : x.val / L j.val < n / L j.val + 1 := by
          have := Nat.div_le_div_right (le_of_lt x.isLt) (c := L j.val)
          omega
        let t : Fin (n / L j.val + 1) := ⟨x.val / L j.val, htlt⟩
        have hxmem : x ∈ (R ∩ spanNat j.val t.val).toList := by
          rw [Finset.mem_toList, Finset.mem_inter]
          exact ⟨hxR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        rw [← (hpiece_spec t).2.2.1, List.mem_append] at hxmem
        rcases hxmem with hflat | hrem
        · rcases List.mem_flatten.mp hflat with ⟨ch, hch, hxch⟩
          left
          refine ⟨ch.toFinset, ?_, List.mem_toFinset.mpr hxch⟩
          exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨ch, hch, rfl⟩⟩
        · right
          refine ⟨(piece t).2.toFinset, ?_, List.mem_toFinset.mpr hrem⟩
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
    · intro t
      by_cases htlt : t < n / L j.val + 1
      · let tf : Fin (n / L j.val + 1) := ⟨t, htlt⟩
        have hsub : R' ∩ spanNat j.val t ⊆ (piece tf).2.toFinset := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxR', hxSp⟩
          dsimp only [R'] at hxR'
          rw [mem_listDisjUnion] at hxR'
          rcases hxR' with ⟨S, hS, hxS⟩
          rcases List.mem_map.mp hS with ⟨t2, _, rfl⟩
          have hxSp2 := (Finset.mem_inter.mp (hrem_sub t2 hxS)).2
          simp only [spanNat, Finset.mem_filter, Finset.mem_univ, true_and] at hxSp hxSp2
          have hEq : t2 = tf := Fin.ext (hxSp2.symm.trans hxSp)
          subst hEq
          exact hxS
        calc (R' ∩ spanNat j.val t).card
            ≤ (piece tf).2.toFinset.card := Finset.card_le_card hsub
          _ ≤ (piece tf).2.length := List.toFinset_card_le _
          _ < c j.val := (hpiece_spec tf).2.1
      · rw [hspan_empty j.val t (by omega), Finset.inter_empty, Finset.card_empty]
        exact hc_pos j.val
    · dsimp only [ext]
      rw [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [List.length_map]
      exact (hpiece_spec t).2.2.2

  have hdecomp_full : ∀ (S0 : Finset (Fin n)),
      ∃ (chunks : List (ℕ × Finset (Fin n))),
        (∀ p ∈ chunks, p.1 ≤ k ∧
          (∃ w < 2 * n + stP.gates.length, stP.lvl w ≤ p.1 ∧ stP.supp w = evenSupp p.2) ∧
          p.2.card = 2 ^ p.1) ∧
        chunks.Pairwise (fun p q => Disjoint p.2 q.2) ∧
        listDisjUnion (chunks.map Prod.snd) = S0 ∧
        chunks.length ≤ 4 * (n / b) + 3 * k := by
    intro S0
    have hiter : ∀ (m : ℕ), m ≤ k + 1 →
        ∃ (chunks : List (ℕ × Finset (Fin n))) (R : Finset (Fin n)),
          (∀ p ∈ chunks, p.1 ≤ k ∧
            (∃ w < 2 * n + stP.gates.length, stP.lvl w ≤ p.1 ∧ stP.supp w = evenSupp p.2) ∧
            p.2.card = 2 ^ p.1) ∧
          chunks.Pairwise (fun p q => Disjoint p.2 q.2) ∧
          (∀ p ∈ chunks, Disjoint p.2 R) ∧
          listDisjUnion (chunks.map Prod.snd) ∪ R = S0 ∧
          (m = 0 ∨ ∀ t : ℕ, (R ∩ spanNat (m - 1) t).card < c (m - 1)) ∧
          chunks.length ≤
            (if m = 0 then 0 else n / b + ∑ j ∈ Finset.range (m - 1), 3 * (n / L (j + 1) + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨[], S0, by simp, List.Pairwise.nil, by simp, by simp [listDisjUnion], Or.inl rfl, by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨chunks0, R0, hok0, hpw0, hdisj0, hun0, hrem0, hlen0⟩ := ih (by omega)
        obtain ⟨ext, R1, hext_ok, hext_pw, hext_disj, hext_un, hrem1, hext_len⟩ :=
          hdecomp_scale ⟨m, by omega⟩ R0
        let newChunks : List (ℕ × Finset (Fin n)) := ext.map (fun A => (k - m, A))
        refine ⟨chunks0 ++ newChunks, R1, ?_, ?_, ?_, ?_, Or.inr hrem1, ?_⟩
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · exact hok0 p hp
          · rcases List.mem_map.mp hp with ⟨A, hA, rfl⟩
            obtain ⟨⟨t, hsub⟩, hcard⟩ := hext_ok A hA
            exact ⟨by omega, hprecomp_wire ⟨m, by omega⟩ t A hsub hcard, hcard⟩
        · rw [List.pairwise_append]
          refine ⟨hpw0, ?_, ?_⟩
          · exact List.pairwise_map.mpr hext_pw
          · intro p hp q hq
            rcases List.mem_map.mp hq with ⟨A, hA, rfl⟩
            have hAsub : A ⊆ R0 := by
              rw [← hext_un]
              intro x hx
              exact Finset.mem_union_left _ (mem_listDisjUnion.mpr ⟨A, hA, hx⟩)
            exact Disjoint.mono_right hAsub (hdisj0 p hp)
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · have hR1sub : R1 ⊆ R0 := by rw [← hext_un]; exact Finset.subset_union_right
            exact Disjoint.mono_right hR1sub (hdisj0 p hp)
          · rcases List.mem_map.mp hp with ⟨A, hA, rfl⟩
            exact hext_disj A hA
        · rw [List.map_append, listDisjUnion_append, Finset.union_assoc]
          have hmap : newChunks.map Prod.snd = ext := by
            simp [newChunks]
          rw [hmap, hext_un, hun0]
        · rw [List.length_append]
          have hnew_len : newChunks.length = ext.length := by simp [newChunks]
          rw [hnew_len]
          cases m with
          | zero =>
            simp only [Nat.succ_sub_one, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            simp only [↓reduceIte, Nat.le_zero] at hlen0
            rw [hlen0, Nat.zero_add]
            have hcard_ext : (listDisjUnion ext).card = ext.length * b := by
              rw [card_listDisjUnion ext hext_pw]
              have hmap_c : ext.map Finset.card = ext.map (fun _ => b) := by
                apply List.map_congr_left
                intro A hA
                have := (hext_ok A hA).2
                simpa [c, b] using this
              rw [hmap_c, List.map_const', List.sum_replicate, smul_eq_mul]
            have hle_n : (listDisjUnion ext).card ≤ n := by
              calc (listDisjUnion ext).card ≤ (Finset.univ : Finset (Fin n)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = n := by simp
            rw [hcard_ext] at hle_n
            exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hle_n
          | succ m' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hlen0 ⊢
            rw [Finset.sum_range_succ]
            have hrem_prev : ∀ t : ℕ, (R0 ∩ spanNat m' t).card < c m' := by
              rcases hrem0 with h0 | hprev
              · omega
              · exact hprev
            have hR0_span : ∀ t : ℕ, (R0 ∩ spanNat (m' + 1) t).card < 4 * c (m' + 1) := by
              intro t
              have hsub2 : spanNat (m' + 1) t ⊆ spanNat m' (2 * t) ∪ spanNat m' (2 * t + 1) := by
                intro x hx
                simp only [spanNat, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union] at hx ⊢
                have hL2 : L (m' + 1) = L m' * 2 := by
                  dsimp only [L]; rw [Nat.pow_succ]; ring
                rw [hL2, ← Nat.div_div_eq_div_mul] at hx
                omega
              have hcard_le : (R0 ∩ spanNat (m' + 1) t).card ≤
                  (R0 ∩ spanNat m' (2 * t)).card + (R0 ∩ spanNat m' (2 * t + 1)).card := by
                calc (R0 ∩ spanNat (m' + 1) t).card
                    ≤ (R0 ∩ (spanNat m' (2 * t) ∪ spanNat m' (2 * t + 1))).card :=
                        Finset.card_le_card (Finset.inter_subset_inter_left hsub2)
                  _ = ((R0 ∩ spanNat m' (2 * t)) ∪ (R0 ∩ spanNat m' (2 * t + 1))).card := by
                        rw [Finset.inter_union_distrib_left]
                  _ ≤ (R0 ∩ spanNat m' (2 * t)).card + (R0 ∩ spanNat m' (2 * t + 1)).card :=
                        Finset.card_union_le _ _
              have hc_double : c m' = 2 * c (m' + 1) := by
                dsimp only [c]
                have heq : k - m' = (k - (m' + 1)) + 1 := by omega
                rw [heq, Nat.pow_succ, Nat.mul_comm]
              have h1 := hrem_prev (2 * t)
              have h2 := hrem_prev (2 * t + 1)
              omega
            have hext_le : ext.length ≤ 3 * (n / L (m' + 1) + 1) := by
              rw [hext_len]
              have hle3 := List.sum_le_length_nsmul
                ((List.finRange (n / L (m' + 1) + 1)).map
                  (fun t : Fin (n / L (m' + 1) + 1) => (R0 ∩ spanNat (m' + 1) t.val).card / c (m' + 1)))
                3 (fun x hx => by
                rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
                have hlt4 := hR0_span t.val
                have hdiv_lt : (R0 ∩ spanNat (m' + 1) t.val).card / c (m' + 1) < 4 :=
                  (Nat.div_lt_iff_lt_mul (hc_pos (m' + 1))).mpr (by omega)
                omega)
              simp only [List.length_map, List.length_finRange, smul_eq_mul] at hle3
              calc _ ≤ (n / L (m' + 1) + 1) * 3 := hle3
                _ = 3 * (n / L (m' + 1) + 1) := by ring
            omega
    obtain ⟨chunks, R, hok, hpw, _, hun, hrem, hlen⟩ := hiter (k + 1) le_rfl
    have hR_empty : R = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hxR
      rcases hrem with h0 | hrem'
      · omega
      · simp only [Nat.succ_sub_one] at hrem'
        have hlt1 := hrem' (x.val / L k)
        have hck : c k = 1 := by simp [c]
        rw [hck] at hlt1
        have hxmem : x ∈ R ∩ spanNat k (x.val / L k) :=
          Finset.mem_inter.mpr ⟨hxR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hpos : 1 ≤ (R ∩ spanNat k (x.val / L k)).card := Finset.card_pos.mpr ⟨x, hxmem⟩
        omega
    rw [hR_empty, Finset.union_empty] at hun
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hlen
    have hsum_le : ∑ j ∈ Finset.range k, 3 * (n / L (j + 1) + 1) ≤ 3 * (n / b) + 3 * k := by
      have hrew : ∀ j ∈ Finset.range k, 3 * (n / L (j + 1) + 1) =
          3 * ((n / b) / 2 ^ (j + 1)) + 3 := by
        intro j _
        dsimp only [L]
        rw [← Nat.div_div_eq_div_mul]
        ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hgeo := sum_div_two_pow_le (n / b) k
      omega
    exact ⟨chunks, hok, hpw, hun, le_trans hlen (by omega)⟩

  let targetSupp : Bool → Fin n → Finset (Fin (2 * n)) := fun bFlag i =>
    (M bFlag i).image (fun j => ⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩)
  have htarget_card : ∀ bFlag i, (targetSupp bFlag i).card = (M bFlag i).card := by
    intro bFlag i
    apply Finset.card_image_of_injective
    intro a1 a2 hEq
    have hv : 2 * a1.val + (if a1 = i then 1 else 0) = 2 * a2.val + (if a2 = i then 1 else 0) :=
      congrArg Fin.val hEq
    split_ifs at hv <;> exact Fin.ext (by omega)
  have htarget_mem : ∀ bFlag i (l : Fin (2 * n)),
      (l ∈ targetSupp bFlag i) ↔ (∃ j ∈ M bFlag i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro bFlag i l
    simp only [targetSupp, Finset.mem_image, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj, hEq⟩; exact ⟨j, hj, hEq.symm⟩
    · rintro ⟨j, hj, hEq⟩; exact ⟨j, hj, hEq.symm⟩
  have hbuild_one : ∀ (st : St n h), stP.Extends st → ∀ (bFlag : Bool) (i : Fin n),
      ∃ (st' : St n h) (w : ℕ),
        st.Extends st' ∧
        w < 2 * n + st'.gates.length ∧
        st'.gates.length ≤ st.gates.length + (4 * (n / b) + 3 * k + 1) ∧
        st'.supp w = targetSupp bFlag i ∧
        (∀ d : ℕ, (M bFlag i).card ≤ 2 ^ d → st'.lvl w ≤ d) := by
    intro st hextP bFlag i
    obtain ⟨chunks, hok, hpw, hun, hlen⟩ := hdecomp_full ((M bFlag i).erase i)
    let rawBag : List (ℕ × ℕ) := chunks.map fun p =>
      (p.1, if hp : p ∈ chunks then Classical.choose (hok p hp).2.1 else 0)
    have hraw_wire : ∀ p (hp : p ∈ chunks),
        let w := Classical.choose (hok p hp).2.1
        w < 2 * n + st.gates.length ∧ st.lvl w ≤ p.1 ∧ st.supp w = evenSupp p.2 := by
      intro p hp
      have hspec := Classical.choose_spec (hok p hp).2.1
      have ⟨hs, hl⟩ := hextP.2 _ hspec.1
      exact ⟨by have := hextP.1; omega, by rw [hl]; exact hspec.2.1, by rw [hs]; exact hspec.2.2⟩
    have hraw_vb : ValidBag st rawBag := by
      constructor
      · intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        dsimp only
        rw [dif_pos hp]
        have hw := hraw_wire p hp
        refine ⟨hw.1, hw.2.1, ?_⟩
        rw [hw.2.2, card_evenSupp]
        exact (hok p hp).2.2
      · have hpw_sub : chunks.Pairwise (fun p1 p2 =>
            p1 ∈ chunks → p2 ∈ chunks →
            Disjoint (st.supp (if hp1 : p1 ∈ chunks then Classical.choose (hok p1 hp1).2.1 else 0))
                     (st.supp (if hp2 : p2 ∈ chunks then Classical.choose (hok p2 hp2).2.1 else 0))) := by
          refine List.Pairwise.imp_of_mem ?_ hpw
          intro p1 p2 hp1 hp2 hd _ _
          rw [dif_pos hp1, dif_pos hp2, (hraw_wire p1 hp1).2.2, (hraw_wire p2 hp2).2.2]
          exact disjoint_evenSupp hd
        have hpw_clean : chunks.Pairwise (fun p1 p2 =>
            Disjoint (st.supp (if hp1 : p1 ∈ chunks then Classical.choose (hok p1 hp1).2.1 else 0))
                     (st.supp (if hp2 : p2 ∈ chunks then Classical.choose (hok p2 hp2).2.1 else 0))) :=
          List.Pairwise.imp_of_mem (fun ha hb f => f ha hb) hpw_sub
        exact List.pairwise_map.mpr hpw_clean
    have hraw_un : bagUnion st rawBag = evenSupp ((M bFlag i).erase i) := by
      have hmap_eq : rawBag.map (fun q => st.supp q.2) = chunks.map (fun p => evenSupp p.2) := by
        dsimp only [rawBag]
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        dsimp only [Function.comp]
        rw [dif_pos hp]
        exact (hraw_wire p hp).2.2
      unfold bagUnion
      rw [hmap_eq]
      have hcomm : ∀ ls : List (Finset (Fin n)),
          listDisjUnion (ls.map evenSupp) = evenSupp (listDisjUnion ls) := by
        intro ls
        induction ls with
        | nil => simp [listDisjUnion, evenSupp]
        | cons A rest ih => simp [listDisjUnion, ih, evenSupp, Finset.image_union]
      have hmap2 : chunks.map (fun p => evenSupp p.2) = (chunks.map Prod.snd).map evenSupp := by
        simp [List.map_map]
      rw [hmap2, hcomm, hun]
    let fullBag : List (ℕ × ℕ) := if i ∈ M bFlag i then (0, 2 * i.val + 1) :: rawBag else rawBag
    have hodd_supp : st.supp (2 * i.val + 1) = {oddWire n i} := by
      have hinit_st : (St.init n h).Extends st := hinitP.trans hextP
      have hlt0 : 2 * i.val + 1 < 2 * n + (St.init n h).gates.length := by simp [St.init]; omega
      rw [(hinit_st.2 (2 * i.val + 1) hlt0).1]
      simp [St.init, oddWire, show 2 * i.val + 1 < 2 * n by omega]
    have hfull_vb : ValidBag st fullBag := by
      dsimp only [fullBag]
      split_ifs with hi
      · refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hraw_vb.2⟩⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨by omega, by rw [st.h_lvl0 (2 * i.val + 1) (by omega)], by rw [hodd_supp]; simp⟩
          · exact hraw_vb.1 q hq
        · intro q hq
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          dsimp only
          rw [dite_eq_left hp, (hraw_wire p hp).2.2, hodd_supp]
          exact disjoint_odd_evenSupp i p.2
      · exact hraw_vb
    have hfull_un : bagUnion st fullBag = targetSupp bFlag i := by
      dsimp only [fullBag]
      split_ifs with hi
      · simp only [bagUnion, List.map_cons, listDisjUnion]
        rw [hodd_supp, show listDisjUnion (rawBag.map (fun p => st.supp p.2)) = bagUnion st rawBag from rfl, hraw_un]
        ext l
        simp only [Finset.mem_union, Finset.mem_singleton, evenSupp, Finset.mem_image, htarget_mem]
        constructor
        · rintro (rfl | ⟨j, hj, hEq⟩)
          · exact ⟨i, hi, by simp [oddWire]⟩
          · have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hv : 2 * j.val = l.val := congrArg Fin.val hEq
            exact ⟨j, (Finset.mem_erase.mp hj).2, by simp [hne, hv]⟩
        · rintro ⟨j, hj, hEq⟩
          by_cases hji : j = i
          · subst hji; left; exact Fin.ext (by simpa [oddWire] using hEq)
          · right
            refine ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, Fin.ext ?_⟩
            simpa [evenWire, hji] using hEq.symm
      · rw [hraw_un]
        ext l
        simp only [evenSupp, Finset.mem_image, htarget_mem]
        constructor
        · rintro ⟨j, hj, hEq⟩
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hv : 2 * j.val = l.val := congrArg Fin.val hEq
          exact ⟨j, (Finset.mem_erase.mp hj).2, by simp [hne, hv]⟩
        · rintro ⟨j, hj, hEq⟩
          have hne : j ≠ i := fun hEq' => hi (hEq' ▸ hj)
          refine ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, Fin.ext ?_⟩
          simpa [evenWire, hne] using hEq.symm
    have hfull_sum : bagPowSum fullBag = (M bFlag i).card := by
      rw [← validBag_card hfull_vb, hfull_un, htarget_card]
    have hfull_ne : fullBag ≠ [] := by
      intro hemp
      rw [hemp] at hfull_sum
      simp only [bagPowSum, List.map_nil, List.sum_nil] at hfull_sum
      have hpos : 0 < (M bFlag i).card := Finset.card_pos.mpr (hM bFlag i).1
      omega
    have hfull_len : fullBag.length ≤ 4 * (n / b) + 3 * k + 1 := by
      have hraw_len : rawBag.length = chunks.length := by simp [rawBag]
      dsimp only [fullBag]
      split_ifs <;> simp only [List.length_cons, hraw_len] <;> omega
    have hfull_bound : bagPowSum fullBag ≤ 2 ^ h := by
      rw [hfull_sum]; exact (hM bFlag i).2
    obtain ⟨st', w, hext', hw, hsz', hsupp', hlv'⟩ :=
      combineBag st fullBag hfull_ne hfull_vb hfull_bound
    refine ⟨st', w, hext', hw, le_trans hsz' (by omega), hsupp'.trans hfull_un, ?_⟩
    intro d hd
    exact hlv' d (by rw [hfull_sum]; exact hd)

  let allPairs : List (Bool × Fin n) :=
    (List.finRange n).map (fun i => (false, i)) ++ (List.finRange n).map (fun i => (true, i))
  have hbuild_all : ∀ (ps : List (Bool × Fin n)) (st : St n h), stP.Extends st →
      ∃ st' : St n h,
        st.Extends st' ∧
        st'.gates.length ≤ st.gates.length + ps.length * (4 * (n / b) + 3 * k + 1) ∧
        ∀ p ∈ ps, ∃ w < 2 * n + st'.gates.length,
          st'.supp w = targetSupp p.1 p.2 ∧
          (∀ d : ℕ, (M p.1 p.2).card ≤ 2 ^ d → st'.lvl w ≤ d) := by
    intro ps
    induction ps with
    | nil =>
      intro st _
      exact ⟨st, St.Extends.refl st, by simp, by simp⟩
    | cons p rest ih =>
      intro st hextP
      obtain ⟨st1, w1, hext1, hw1, hsz1, hsupp1, hlv1⟩ := hbuild_one st hextP p.1 p.2
      obtain ⟨st2, hext2, hsz2, hall2⟩ := ih st1 (hextP.trans hext1)
      refine ⟨st2, hext1.trans hext2, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · refine ⟨w1, by have := hext2.1; omega, ?_, ?_⟩
          · rw [(hext2.2 w1 hw1).1]; exact hsupp1
          · intro d hd; rw [(hext2.2 w1 hw1).2]; exact hlv1 d hd
        · exact hall2 q hq
  obtain ⟨stF, hextF, hszF, hallF⟩ := hbuild_all allPairs stP (St.Extends.refl stP)

  let C : Circuit := ⟨stF.gates, 0⟩
  have hC_size : C.size = stF.gates.length := rfl
  have hpair_len : allPairs.length = 2 * n := by
    simp [allPairs]; omega
  have hsz_total : h * C.size ≤ 400 * n * n := by
    rw [hC_size]
    have hpre_mul : h * stP.gates.length ≤ 2 * n * n := by
      have hsq : h * h * 2 ^ (h / 4) ≤ 2 ^ h := hsq_mul_pow_quarter_le h hh
      have hpow2b : 2 ^ (2 * b) ≤ 2 ^ (h / 4) := Nat.pow_le_pow_right (by omega) h2b_le
      have hmid : h * (k + 1) * 2 ^ (2 * b) ≤ n := by
        calc h * (k + 1) * 2 ^ (2 * b)
            ≤ h * h * 2 ^ (h / 4) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left h hk1_le_h) hpow2b
          _ ≤ 2 ^ h := hsq
          _ ≤ n := h2h
      calc h * stP.gates.length
          ≤ h * ((k + 1) * (2 * n * 2 ^ (2 * b))) := Nat.mul_le_mul_left h hszP_bound
        _ = 2 * n * (h * (k + 1) * 2 ^ (2 * b)) := by ring
        _ ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) hmid
    have hout_mul : h * (2 * n * (4 * (n / b) + 3 * k + 1)) ≤ 130 * n * n := by
      have h1 : h * (n / b) ≤ 16 * n := by
        calc h * (n / b) ≤ (16 * b) * (n / b) := Nat.mul_le_mul_right _ (le_of_lt h_lt_16b)
          _ = 16 * (b * (n / b)) := by ring
          _ ≤ 16 * n := Nat.mul_le_mul_left 16 (Nat.mul_div_le n b)
      have h2 : h * (3 * k + 1) ≤ n := by
        have h3k : 3 * k + 1 ≤ h := by omega
        have hhh : h * h ≤ 2 ^ h := by
          have := hsq_mul_pow_quarter_le h hh
          have h1p : 1 ≤ 2 ^ (h / 4) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        calc h * (3 * k + 1) ≤ h * h := Nat.mul_le_mul_left h h3k
          _ ≤ 2 ^ h := hhh
          _ ≤ n := h2h
      calc h * (2 * n * (4 * (n / b) + 3 * k + 1))
          = 2 * n * (4 * (h * (n / b)) + h * (3 * k + 1)) := by ring
        _ ≤ 2 * n * (4 * (16 * n) + n) :=
            Nat.mul_le_mul_left (2 * n) (Nat.add_le_add (Nat.mul_le_mul_left 4 h1) h2)
        _ = 130 * n * n := by ring
    rw [hpair_len] at hszF
    calc h * stF.gates.length
        ≤ h * (stP.gates.length + 2 * n * (4 * (n / b) + 3 * k + 1)) :=
            Nat.mul_le_mul_left h hszF
      _ = h * stP.gates.length + h * (2 * n * (4 * (n / b) + 3 * k + 1)) := Nat.mul_add _ _ _
      _ ≤ 2 * n * n + 130 * n * n := Nat.add_le_add hpre_mul hout_mul
      _ ≤ 400 * n * n := by nlinarith
  have houtput_ok : ∀ bFlag i, ∃ w < 2 * n + C.size,
      (∀ d : ℕ, (M bFlag i).card ≤ 2 ^ d → stF.lvl w ≤ d) ∧
      ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun z : Fin (2 * n) => decide (z = l)))).getD w false =
          decide (∃ j ∈ M bFlag i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
    intro bFlag i
    have hmem_pair : (bFlag, i) ∈ allPairs := by
      dsimp only [allPairs]
      rw [List.mem_append]
      cases bFlag
      · left; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      · right; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨w, hw, hsupp, hlv⟩ := hallF (bFlag, i) hmem_pair
    refine ⟨w, hw, hlv, fun l => ?_⟩
    rw [stF.h_eval w hw l, hsupp]
    exact decide_eq_decide.mpr (htarget_mem bFlag i l)
  refine ⟨C, ⟨stF.h_rb, stF.h_or, fun bFlag i => ?_⟩, hsz_total,
    stF.lvl, stF.h_lvl0, stF.h_lvl_lt, houtput_ok⟩
  obtain ⟨w, hw, _, hev⟩ := houtput_ok bFlag i
  exact ⟨w, hw, hev⟩

end

end PEqualNP.Outside.L_lib_1860_aux

theorem PEqualNP.Outside.L_lib_1860 : (∀ n : Nat, 3 ≤ n →
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  ∀ h : Nat, 8 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  ∀ M : Bool → Fin n → Finset (Fin n),
    (∀ b i, (M b i).Nonempty ∧ (M b i).card ≤ 2^h) →
    ∃ C, makes M C ∧ h*C.size ≤ 400*n*n ∧
      ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        (∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)) ∧
        ∀ b i, ∃ w < 2*n+C.size, (∀ d : Nat, (M b i).card ≤ 2^d → level w ≤ d) ∧
          ∀ l : Fin (2*n),
            (C.wires (List.ofFn (fun z : Fin (2*n) => decide (z = l)))).getD w false =
              decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))) := by
  intro n hn makes h hh h2h hlt M hM
  exact PEqualNP.Outside.L_lib_1860_aux.main_proof n hn h hh h2h hlt M hM
