import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1841_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

lemma wires_append_gate (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++
        [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rcases C with ⟨gs, o⟩
  simp only [Circuit.wires]
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

lemma wires_prefix (gs1 gs2 : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs1.length) :
    (Circuit.wires ⟨gs1 ++ gs2, 0⟩ x).getD i false =
      (Circuit.wires ⟨gs1, 0⟩ x).getD i false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc, wires_append_gate]
    have hlen : (Circuit.wires ⟨gs1 ++ gs2, 0⟩ x).length = x.length + (gs1 ++ gs2).length :=
      wires_length ⟨gs1 ++ gs2, 0⟩ x
    have hi2 : i < (Circuit.wires ⟨gs1 ++ gs2, 0⟩ x).length := by
      rw [hlen, List.length_append]; omega
    rw [List.getD_append _ _ _ _ hi2]
    exact ih

lemma wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  have h := wires_prefix [] C.gates x i (by simpa using hi)
  simpa [Circuit.wires] using h

lemma wires_getD_gate_rb (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval
        ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]]) ++ C.gates.drop (j + 1) := by
    rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
  have hlen : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have h1 : (C.wires x).getD (x.length + j) false =
      (Circuit.wires ⟨C.gates.take j ++ [C.gates[j]], 0⟩ x).getD (x.length + j) false := by
    have hp := wires_prefix (C.gates.take j ++ [C.gates[j]]) (C.gates.drop (j + 1)) x
      (x.length + j) (by simp only [List.length_append, List.length_singleton, hlen]; omega)
    simpa only [Circuit.wires, ← hsplit] using hp
  rw [h1, wires_append_gate]
  have hwlen : (Circuit.wires ⟨C.gates.take j, 0⟩ x).length = x.length + j := by
    rw [wires_length, hlen]
  rw [List.getD_append_right _ _ _ _ (by omega), hwlen, Nat.sub_self, List.getD_cons_zero]
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  rw [← hgate]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < x.length + j := hRB j hj i hi
  have hsplit2 : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hp := wires_prefix (C.gates.take j) (C.gates.drop j) x i (by omega)
  simpa only [Circuit.wires, ← hsplit2] using hp.symm

def supp (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin (2 * n)) :=
  if hw : w < 2 * n then {⟨w, hw⟩}
  else if w < 2 * n + C.gates.length then
    ((gateAt C (w - 2 * n)).inputs.attach.map fun ⟨i, _⟩ =>
      if i < w then supp n C i else ∅).foldr (· ∪ ·) ∅
  else ∅
termination_by w

lemma supp_lt (n : ℕ) (C : Circuit) (w : ℕ) (hw : w < 2 * n) :
    supp n C w = {⟨w, hw⟩} := by
  rw [supp]; simp [hw]

lemma supp_gate_two (n : ℕ) (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (j : ℕ) (hj : j < C.gates.length) (w1 w2 : ℕ) (hinp : (gateAt C j).inputs = [w1, w2]) :
    supp n C (2 * n + j) = supp n C w1 ∪ supp n C w2 := by
  rw [supp]
  have h1 : ¬ (2 * n + j < 2 * n) := by omega
  have h2 : 2 * n + j < 2 * n + C.gates.length := by omega
  have hw1 : w1 < 2 * n + j := hRB j hj w1 (by rw [hinp]; simp)
  have hw2 : w2 < 2 * n + j := hRB j hj w2 (by rw [hinp]; simp)
  simp only [h1, dite_false, h2, ite_true]
  have heq : (gateAt C j).inputs.attach = [⟨w1, by rw [hinp]; simp⟩, ⟨w2, by rw [hinp]; simp⟩] := by
    apply List.ext_getElem
    · simp [hinp]
    · intro idx h1' h2'
      simp only [List.length_attach, hinp, List.length_cons, List.length_nil] at h1'
      interval_cases idx <;> simp [hinp]
  rw [Nat.add_sub_cancel_left, heq]
  simp [hw1, hw2]

lemma gate_or_two (C : Circuit) (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : ℕ) (hj : j < C.gates.length) :
    (gateAt C j).op = GateOp.or ∧ ∃ w1 w2, (gateAt C j).inputs = [w1, w2] := by
  have hgmem : gateAt C j ∈ C.gates := by
    have : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
    rw [this]; exact List.getElem_mem hj
  obtain ⟨hop, hlen⟩ := hOr (gateAt C j) hgmem
  rcases h : (gateAt C j).inputs with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> simp [h] at hlen
  exact ⟨hop, w1, w2, rfl⟩

lemma wires_one_hot (n : ℕ) (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) (l : Fin (2 * n)) :
    ∀ w < 2 * n + C.gates.length,
      (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
        decide (l ∈ supp n C w) := by
  let x := List.ofFn (fun h : Fin (2 * n) => decide (h = l))
  have hxlen : x.length = 2 * n := by simp [x]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 2 * n
    · rw [wires_getD_input C x w (by omega), supp_lt n C w hlt]
      simp only [x, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true,
        Option.getD_some, Finset.mem_singleton]
      apply Bool.eq_iff_iff.mpr; simp [eq_comm]
    · set j := w - 2 * n
      have hj : j < C.gates.length := by omega
      have hw_eq : w = 2 * n + j := by omega
      obtain ⟨hop, w1, w2, hinp⟩ := gate_or_two C hOr j hj
      have hw1 : w1 < w := by have := hRB j hj w1 (by rw [hinp]; simp); omega
      have hw2 : w2 < w := by have := hRB j hj w2 (by rw [hinp]; simp); omega
      have hget := wires_getD_gate_rb C x (by rw [hxlen]; exact hRB) j hj
      rw [hxlen] at hget
      dsimp only [x] at hget
      rw [hw_eq, hget, hop, hinp, supp_gate_two n C hRB j hj w1 w2 hinp]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
        Bool.or_false, ih w1 hw1 (by omega), ih w2 hw2 (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp [Finset.mem_union]

lemma supp_card_le_pow (n : ℕ) (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : ℕ → ℕ) (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevg : ∀ j < C.gates.length, ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) :
    ∀ w < 2 * n + C.gates.length, (supp n C w).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 2 * n
    · rw [supp_lt n C w hlt, hlev0 w hlt]; simp
    · set j := w - 2 * n
      have hj : j < C.gates.length := by omega
      have hw_eq : w = 2 * n + j := by omega
      obtain ⟨_, w1, w2, hinp⟩ := gate_or_two C hOr j hj
      have hw1 : w1 < w := by have := hRB j hj w1 (by rw [hinp]; simp); omega
      have hw2 : w2 < w := by have := hRB j hj w2 (by rw [hinp]; simp); omega
      have hl1 : level w1 < level (2 * n + j) := hlevg j hj w1 (by rw [hinp]; simp)
      have hl2 : level w2 < level (2 * n + j) := hlevg j hj w2 (by rw [hinp]; simp)
      rw [hw_eq, supp_gate_two n C hRB j hj w1 w2 hinp]
      have hc1 : (supp n C w1).card ≤ 2 ^ (level (2 * n + j) - 1) :=
        (ih w1 hw1 (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hc2 : (supp n C w2).card ≤ 2 ^ (level (2 * n + j) - 1) :=
        (ih w2 hw2 (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow : 2 ^ (level (2 * n + j) - 1) + 2 ^ (level (2 * n + j) - 1) = 2 ^ (level (2 * n + j)) := by
        have hpos : 1 ≤ level (2 * n + j) := by omega
        calc 2 ^ (level (2 * n + j) - 1) + 2 ^ (level (2 * n + j) - 1)
            = 2 ^ (level (2 * n + j) - 1) * 2 := by ring
          _ = 2 ^ (level (2 * n + j) - 1 + 1) := (pow_succ _ _).symm
          _ = 2 ^ (level (2 * n + j)) := by rw [Nat.sub_add_cancel hpos]
      exact (Finset.card_union_le _ _).trans (by omega)

lemma pow_step_arith (d d1 c c1 : ℕ) (hd : d1 + 1 ≤ d) (hc : c1 + 1 ≤ c) (hcd : c ≤ d) (hc1d : c1 ≤ d1) :
    2 ^ (d - c) + 2 ^ d1 ≤ 2 ^ (d - 1) + 2 ^ (d1 - c1) := by
  by_cases hc10 : c1 = 0
  · subst hc10; simp only [Nat.sub_zero]
    have : 2 ^ (d - c) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_cases hd1 : d1 = d - 1
    · subst hd1
      have : 2 ^ (d - c) ≤ 2 ^ (d - 1 - c1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have h1 : 2 ^ (d - c) ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ d1 ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (d - 2) + 2 ^ (d - 2) = 2 ^ (d - 1) := by
        calc 2 ^ (d - 2) + 2 ^ (d - 2) = 2 ^ (d - 2) * 2 := by ring
          _ = 2 ^ (d - 2 + 1) := (pow_succ _ _).symm
          _ = 2 ^ (d - 1) := by congr 1; omega
      exact (Nat.add_le_add h1 h2).trans (by rw [h3]; exact Nat.le_add_right _ _)

lemma supp_card_private_bound (n : ℕ) (C : Circuit) (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : ℕ → ℕ) (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevg : ∀ j < C.gates.length, ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j))
    (i : Fin n) :
    let p : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    let Gi : Finset ℕ := (Finset.range C.gates.length).filter fun j =>
      p ∈ supp n C (2 * n + j) ∧ ∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C (2 * n + j)
    let L : ℕ → Finset ℕ := fun w =>
      (Gi.filter fun j => level (2 * n + j) ≤ level w).image (fun j => level (2 * n + j))
    ∀ w < 2 * n + C.gates.length,
      p ∈ supp n C w →
      (∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C w) →
      (L w).card ≤ level w ∧ (supp n C w).card + 2 ^ (level w - (L w).card) ≤ 2 ^ (level w) + 1 := by
  intro p Gi L
  have hL_le : ∀ w, (L w).card ≤ level w := by
    intro w
    have hsub : L w ⊆ Finset.Icc 1 (level w) := by
      intro x hx
      simp only [L, Finset.mem_image, Finset.mem_filter] at hx
      obtain ⟨j, ⟨hjGi, hlj⟩, rfl⟩ := hx
      have hj : j < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hjGi).1
      obtain ⟨_, w1, _, hinp⟩ := gate_or_two C hOr j hj
      have hlpos : level w1 < level (2 * n + j) := hlevg j hj w1 (by rw [hinp]; simp)
      exact Finset.mem_Icc.mpr ⟨by omega, hlj⟩
    calc (L w).card ≤ (Finset.Icc 1 (level w)).card := Finset.card_le_card hsub
      _ = level w := by simp
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hp hno
    refine ⟨hL_le w, ?_⟩
    by_cases hlt : w < 2 * n
    · have hl0 : level w = 0 := hlev0 w hlt
      have hL0 : (L w).card = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hL_le w)
      rw [supp_lt n C w hlt, hl0, hL0]; simp
    · set j := w - 2 * n
      have hj : j < C.gates.length := by omega
      have hw_eq : w = 2 * n + j := by omega
      obtain ⟨_, w1, w2, hinp⟩ := gate_or_two C hOr j hj
      have hw1 : w1 < w := by have := hRB j hj w1 (by rw [hinp]; simp); omega
      have hw2 : w2 < w := by have := hRB j hj w2 (by rw [hinp]; simp); omega
      have hl1 : level w1 < level w := by rw [hw_eq]; exact hlevg j hj w1 (by rw [hinp]; simp)
      have hl2 : level w2 < level w := by rw [hw_eq]; exact hlevg j hj w2 (by rw [hinp]; simp)
      have hsupp : supp n C w = supp n C w1 ∪ supp n C w2 := by
        rw [hw_eq]; exact supp_gate_two n C hRB j hj w1 w2 hinp
      have hjGi : j ∈ Gi := by
        simp only [Gi, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, hw_eq ▸ hp, fun z hz => hw_eq ▸ hno z hz⟩
      have hlw_mem : level w ∈ L w := by
        simp only [L, Finset.mem_image, Finset.mem_filter]
        exact ⟨j, ⟨hjGi, by rw [← hw_eq]⟩, hw_eq.symm ▸ rfl⟩
      have hL_lt : ∀ w', level w' < level w → (L w').card + 1 ≤ (L w).card := by
        intro w' hlt'
        have hsub : L w' ⊆ (L w).erase (level w) := by
          intro x hx
          simp only [L, Finset.mem_image, Finset.mem_filter] at hx
          obtain ⟨j', ⟨hj'Gi, hlj'⟩, rfl⟩ := hx
          refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
          simp only [L, Finset.mem_image, Finset.mem_filter]
          exact ⟨j', ⟨hj'Gi, by omega⟩, rfl⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hlw_mem] at h1
        have hpos : 1 ≤ (L w).card := Finset.one_le_card.mpr ⟨level w, hlw_mem⟩
        omega
      have hno1 : ∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C w1 :=
        fun z hz h => hno z hz (hsupp ▸ Finset.mem_union_left _ h)
      have hno2 : ∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C w2 :=
        fun z hz h => hno z hz (hsupp ▸ Finset.mem_union_right _ h)
      rw [hsupp] at hp ⊢
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hih1 := (ih w1 hw1 (by omega) hp1 hno1).2
        have hsc2 : (supp n C w2).card ≤ 2 ^ (level w - 1) :=
          (supp_card_le_pow n C hRB hOr level hlev0 hlevg w2 (by omega)).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
        have harith := pow_step_arith (level w) (level w1) (L w).card (L w1).card
          (by omega) (hL_lt w1 hl1) (hL_le w) (hL_le w1)
        have hun := Finset.card_union_le (supp n C w1) (supp n C w2)
        have hpow : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
          calc 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w - 1) * 2 := by ring
            _ = 2 ^ (level w - 1 + 1) := (pow_succ _ _).symm
            _ = 2 ^ (level w) := by congr 1; omega
        omega
      · have hih2 := (ih w2 hw2 (by omega) hp2 hno2).2
        have hsc1 : (supp n C w1).card ≤ 2 ^ (level w - 1) :=
          (supp_card_le_pow n C hRB hOr level hlev0 hlevg w1 (by omega)).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
        have harith := pow_step_arith (level w) (level w2) (L w).card (L w2).card
          (by omega) (hL_lt w2 hl2) (hL_le w) (hL_le w2)
        have hun := Finset.card_union_le (supp n C w1) (supp n C w2)
        have hpow : 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w) := by
          calc 2 ^ (level w - 1) + 2 ^ (level w - 1) = 2 ^ (level w - 1) * 2 := by ring
            _ = 2 ^ (level w - 1 + 1) := (pow_succ _ _).symm
            _ = 2 ^ (level w) := by congr 1; omega
        omega

lemma nat_am_gm_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) :
    (∏ i : Fin n, x i) * n ^ n ≤ (∑ i : Fin n, x i) ^ n := by
  have hreal : ((∏ i : Fin n, (x i : ℝ)) : ℝ) * (n : ℝ) ^ n ≤ (∑ i : Fin n, (x i : ℝ)) ^ n := by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (x i : ℝ) := fun i _ => Nat.cast_nonneg _
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (1 : ℝ) / n := fun _ _ => by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / n) = 1 := by
      simp [Finset.sum_const, hn.ne']
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n) (fun i => (x i : ℝ))
      hw_nn hw_sum hnn
    have hpow := pow_le_pow_left₀ (by positivity) ham n
    have hlhs : (∏ i : Fin n, (x i : ℝ) ^ ((1 : ℝ) / n)) ^ n = ∏ i : Fin n, (x i : ℝ) := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl; intro i _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have : ((1 : ℝ) / n) * (n : ℝ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hrhs : (∑ i : Fin n, (1 : ℝ) / n * (x i : ℝ)) ^ n = (∑ i : Fin n, (x i : ℝ)) ^ n / (n : ℝ) ^ n := by
      rw [← Finset.mul_sum, mul_pow, one_div, inv_pow, div_eq_inv_mul]
    rw [hlhs, hrhs] at hpow
    have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    exact (le_div_iff₀ hnpos).mp hpow
  exact_mod_cast hreal

lemma main_1824 (n h : ℕ) (hn3 : 3 ≤ n) (hn1 : 2 ^ h + 1 < n) (hn2 : n < 2 ^ (h + 1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hFits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))
    (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hMakes : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevg : ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) :
    (∃ a : Fin n → ℕ, (∀ i, a i ≤ h) ∧ Finset.univ.sum a ≤ C.size ∧
      2 * (Finset.univ.sum (fun i : Fin n => 2 ^ (h - a i))) ≤ n * (2 ^ (h + 1) + 1 - n)) ∧
    2 ^ (n * (h + 1)) ≤ 2 ^ C.size * (2 ^ (h + 1) + 1 - n) ^ n := by
  have hlev_le : ∀ w < 2 * n + C.gates.length, level w ≤ h := by
    intro w hw
    by_cases hlt : w < 2 * n
    · rw [hlev0 w hlt]; exact Nat.zero_le h
    · have hj : w - 2 * n < C.gates.length := by omega
      have h1 := (hlevg (w - 2 * n) hj).1
      have : 2 * n + (w - 2 * n) = w := by omega
      rwa [this] at h1
  have hM_card_le : ∀ b i, (M b i).card ≤ 2 ^ h := by
    intro b i
    obtain ⟨w, hw, hwev⟩ := hMakes b i
    have hsupp_card : (M b i).card = (supp n C w).card := by
      have heq : supp n C w = (M b i).image (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
        ext l
        have hev := hwev l
        rw [wires_one_hot n C hRB hOr l w hw] at hev
        have hiff := decide_eq_decide.mp hev
        rw [hiff]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, Fin.ext hl.symm⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      intro j1 j2 h
      have hv := congrArg Fin.val h; simp only at hv
      ext; split_ifs at hv <;> omega
    rw [hsupp_card]
    exact (supp_card_le_pow n C hRB hOr level hlev0 (fun j hj => (hlevg j hj).2) w hw).trans
      (Nat.pow_le_pow_right (by omega) (hlev_le w hw))
  have hdiag : ∀ i : Fin n, i ∈ M false i ∧ i ∈ M true i := by
    intro i
    constructor
    · by_contra hni
      have hall : ∀ z : Fin n, z ≠ i → z ∈ M false i := by
        intro z hzi
        obtain ⟨j, hjf, _, hjiff⟩ := hFits i z (Ne.symm hzi)
        by_cases hji : j = i
        · subst hji; exact absurd hjf hni
        · have hjz : j = z := by by_contra hne; exact hji (hjiff.mpr hne)
          subst hjz; exact hjf
      have hsub : Finset.univ.erase i ⊆ M false i := by
        intro z hz; exact hall z (Finset.mem_erase.mp hz).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      have hle := hM_card_le false i
      omega
    · by_contra hni
      have hall : ∀ z : Fin n, z ≠ i → z ∈ M true i := by
        intro z hzi
        obtain ⟨j, _, hjt, hjiff⟩ := hFits z i hzi
        by_cases hji : j = i
        · subst hji; exact absurd hjt hni
        · have hjz : j = z := hjiff.mpr hji
          subst hjz; exact hjt
      have hsub : Finset.univ.erase i ⊆ M true i := by
        intro z hz; exact hall z (Finset.mem_erase.mp hz).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      have hle := hM_card_le true i
      omega
  let Gi : Fin n → Finset ℕ := fun i =>
    (Finset.range C.gates.length).filter fun j =>
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp n C (2 * n + j) ∧
      ∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C (2 * n + j)
  let a : Fin n → ℕ := fun i => min h (Gi i).card
  have ha_le : ∀ i, a i ≤ h := fun i => Nat.min_le_left _ _
  have hGi_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) Gi := by
    intro i1 _ i2 _ hne
    change Disjoint (Gi i1) (Gi i2)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    exact h1.2 i2 (Ne.symm hne) h2.1
  have ha_sum : Finset.univ.sum a ≤ C.size := by
    calc Finset.univ.sum a ≤ ∑ i : Fin n, (Gi i).card := Finset.sum_le_sum (fun i _ => Nat.min_le_right _ _)
      _ = ((Finset.univ : Finset (Fin n)).biUnion Gi).card := (Finset.card_biUnion (by simpa using hGi_disj)).symm
      _ ≤ (Finset.range C.gates.length).card := Finset.card_le_card (by
          intro j hj; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
          obtain ⟨i, hi⟩ := hj; exact (Finset.mem_filter.mp hi).1)
      _ = C.size := by simp [Circuit.size]
  have hM_priv : ∀ b i, (M b i).card + 2 ^ (h - a i) ≤ 2 ^ h + 1 := by
    intro b i
    obtain ⟨w, hw, hwev⟩ := hMakes b i
    have hsupp_eq : supp n C w = (M b i).image (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
      ext l
      have hev := hwev l
      rw [wires_one_hot n C hRB hOr l w hw] at hev
      rw [decide_eq_decide.mp hev]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, Fin.ext hl.symm⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    have hsupp_card : (M b i).card = (supp n C w).card := by
      rw [hsupp_eq, Finset.card_image_of_injective]
      intro j1 j2 h; have hv := congrArg Fin.val h; simp only at hv; ext; split_ifs at hv <;> omega
    have hp_in : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp n C w := by
      rw [hsupp_eq, Finset.mem_image]
      refine ⟨i, ?_, by ext; simp⟩
      cases b
      · exact (hdiag i).1
      · exact (hdiag i).2
    have hno_other : ∀ z : Fin n, z ≠ i → (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp n C w := by
      intro z hzi hmem
      rw [hsupp_eq, Finset.mem_image] at hmem
      obtain ⟨j, _, heq⟩ := hmem
      have hv := congrArg Fin.val heq; simp only at hv
      split_ifs at hv with hji
      · subst hji; exact hzi (Fin.ext (by omega))
      · omega
    have hpb := supp_card_private_bound n C hRB hOr level hlev0 (fun j hj => (hlevg j hj).2) i w hw hp_in hno_other
    let Lw := ((Gi i).filter fun j => level (2 * n + j) ≤ level w).image (fun j => level (2 * n + j))
    have hLw_le_a : Lw.card ≤ a i := by
      have h1 : Lw.card ≤ level w := hpb.1
      have h2 : Lw.card ≤ (Gi i).card := Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
      have h3 : level w ≤ h := hlev_le w hw
      exact Nat.le_min.mpr ⟨by omega, h2⟩
    have hmono : 2 ^ (level w) + 2 ^ (h - a i) ≤ 2 ^ h + 2 ^ (level w - Lw.card) := by
      have hlw_le_h : level w ≤ h := hlev_le w hw
      have h1 : 2 ^ (h - a i) ≤ 2 ^ (h - Lw.card) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (level w - Lw.card) * (2 ^ Lw.card - 1) ≤ 2 ^ (h - Lw.card) * (2 ^ Lw.card - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow_pos : 1 ≤ 2 ^ Lw.card := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 ^ (level w - Lw.card) * (2 ^ Lw.card - 1) + 2 ^ (level w - Lw.card) = 2 ^ (level w) := by
        calc 2 ^ (level w - Lw.card) * (2 ^ Lw.card - 1) + 2 ^ (level w - Lw.card)
            = 2 ^ (level w - Lw.card) * (2 ^ Lw.card - 1 + 1) := by ring
          _ = 2 ^ (level w - Lw.card) * 2 ^ Lw.card := by rw [Nat.sub_add_cancel hpow_pos]
          _ = 2 ^ (level w - Lw.card + Lw.card) := (pow_add _ _ _).symm
          _ = 2 ^ (level w) := by rw [Nat.sub_add_cancel hpb.1]
      have hLw_le_h : Lw.card ≤ h := hLw_le_a.trans (ha_le i)
      have h4 : 2 ^ (h - Lw.card) * (2 ^ Lw.card - 1) + 2 ^ (h - Lw.card) = 2 ^ h := by
        calc 2 ^ (h - Lw.card) * (2 ^ Lw.card - 1) + 2 ^ (h - Lw.card)
            = 2 ^ (h - Lw.card) * (2 ^ Lw.card - 1 + 1) := by ring
          _ = 2 ^ (h - Lw.card) * 2 ^ Lw.card := by rw [Nat.sub_add_cancel hpow_pos]
          _ = 2 ^ (h - Lw.card + Lw.card) := (pow_add _ _ _).symm
          _ = 2 ^ h := by rw [Nat.sub_add_cancel hLw_le_h]
      omega
    have hpb2 : (supp n C w).card + 2 ^ (level w - Lw.card) ≤ 2 ^ (level w) + 1 := hpb.2
    omega
  have hsum_lower : n * (n + 1) ≤ ∑ i : Fin n, ((M false i).card + (M true i).card) := by
    have hoff : ∀ i : Fin n, (M false i).card + (M true i).card =
        2 + (M false i \ {i}).card + (M true i \ {i}).card := by
      intro i
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr (hdiag i).1)
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr (hdiag i).2)
      simp only [Finset.card_singleton] at h1 h2; omega
    have hpair_sum : n * (n - 1) ≤ ∑ i : Fin n, ((M false i \ {i}).card + (M true i \ {i}).card) := by
      let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
      have hpairs_card : pairs.card = n * (n - 1) := by
        have h1 : pairs.card = ∑ i : Fin n, (Finset.univ.erase i).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [show (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product]
          apply Finset.sum_congr rfl; intro i _
          have : ∑ z : Fin n, (if i ≠ z then 1 else 0) = (Finset.univ.filter (fun z : Fin n => i ≠ z)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [this]; congr 1; ext z; simp [ne_comm]
        rw [h1]
        have : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i => by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp [this]
      let S1 := pairs.filter (fun p => p.2 ∈ M false p.1)
      let S2 := pairs.filter (fun p => p.1 ∈ M true p.2)
      have hcov : pairs ⊆ S1 ∪ S2 := by
        intro ⟨i, z⟩ hp
        have hne : i ≠ z := (Finset.mem_filter.mp hp).2
        obtain ⟨j, hjf, hjt, hjiff⟩ := hFits i z hne
        rw [Finset.mem_union]
        by_cases hji : j = i
        · subst hji; right; exact Finset.mem_filter.mpr ⟨hp, hjt⟩
        · have hjz : j = z := by by_contra hne'; exact hji (hjiff.mpr hne')
          subst hjz; left; exact Finset.mem_filter.mpr ⟨hp, hjf⟩
      have hS1_card : S1.card = ∑ i : Fin n, (M false i \ {i}).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have : ∑ p ∈ pairs, (if p.2 ∈ M false p.1 then 1 else 0) =
            ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 ∧ p.2 ∈ M false p.1 then 1 else 0) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; by_cases h : p.1 ≠ p.2 <;> simp [h]
        rw [this, show (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product]
        apply Finset.sum_congr rfl; intro i _
        have : ∑ z : Fin n, (if i ≠ z ∧ z ∈ M false i then 1 else 0) =
            (Finset.univ.filter (fun z : Fin n => i ≠ z ∧ z ∈ M false i)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [this]; congr 1; ext z; simp [ne_comm, and_comm]
      have hS2_card : S2.card = ∑ z : Fin n, (M true z \ {z}).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have : ∑ p ∈ pairs, (if p.1 ∈ M true p.2 then 1 else 0) =
            ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 ∧ p.1 ∈ M true p.2 then 1 else 0) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; by_cases h : p.1 ≠ p.2 <;> simp [h]
        rw [this, show (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ from rfl, Finset.sum_product_right]
        apply Finset.sum_congr rfl; intro z _
        have : ∑ i : Fin n, (if i ≠ z ∧ i ∈ M true z then 1 else 0) =
            (Finset.univ.filter (fun i : Fin n => i ≠ z ∧ i ∈ M true z)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [this]; congr 1; ext i; simp [and_comm]
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le S1 S2)
      rw [hpairs_card, hS1_card, hS2_card, ← Finset.sum_add_distrib] at hle
      exact hle
    have htot : ∑ i : Fin n, ((M false i).card + (M true i).card) =
        2 * n + ∑ i : Fin n, ((M false i \ {i}).card + (M true i \ {i}).card) := by
      calc ∑ i : Fin n, ((M false i).card + (M true i).card)
          = ∑ i : Fin n, (2 + ((M false i \ {i}).card + (M true i \ {i}).card)) :=
            Finset.sum_congr rfl (fun i _ => by rw [hoff i]; omega)
        _ = ∑ _i : Fin n, 2 + ∑ i : Fin n, ((M false i \ {i}).card + (M true i \ {i}).card) := Finset.sum_add_distrib
        _ = 2 * n + ∑ i : Fin n, ((M false i \ {i}).card + (M true i \ {i}).card) := by
            simp [Finset.sum_const, mul_comm]
    have hmul : n * (n + 1) = 2 * n + n * (n - 1) := by
      have : n - 1 + 1 = n := by omega
      calc n * (n + 1) = n * ((n - 1) + 2) := by congr 1; omega
        _ = 2 * n + n * (n - 1) := by ring
    omega
  have hsum_upper : ∑ i : Fin n, ((M false i).card + (M true i).card) +
      2 * (Finset.univ.sum (fun i : Fin n => 2 ^ (h - a i))) ≤ n * (2 ^ (h + 1) + 2) := by
    have h1 : ∀ i : Fin n, (M false i).card + (M true i).card + 2 * 2 ^ (h - a i) ≤ 2 ^ (h + 1) + 2 := by
      intro i
      have hf := hM_priv false i
      have ht := hM_priv true i
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      omega
    have h2 := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => h1 i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact h2
  have hpart1 : 2 * (Finset.univ.sum (fun i : Fin n => 2 ^ (h - a i))) ≤ n * (2 ^ (h + 1) + 1 - n) := by
    have hmul : n * (2 ^ (h + 1) + 1 - n) + n * (n + 1) = n * (2 ^ (h + 1) + 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  refine ⟨⟨a, ha_le, ha_sum, hpart1⟩, ?_⟩
  let x : Fin n → ℕ := fun i => 2 * 2 ^ (h - a i)
  have hx_pos : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have ham := nat_am_gm_pow (by omega : 0 < n) x hx_pos
  have hprod : ∏ i : Fin n, x i = 2 ^ (n * (h + 1) - Finset.univ.sum a) := by
    have hx_pow : ∀ i : Fin n, x i = 2 ^ (h + 1 - a i) := by
      intro i; dsimp [x]
      have h1 : h - a i + 1 = h + 1 - a i := by have := ha_le i; omega
      rw [mul_comm, ← pow_succ, h1]
    calc ∏ i : Fin n, x i = ∏ i : Fin n, 2 ^ (h + 1 - a i) := Finset.prod_congr rfl (fun i _ => hx_pow i)
      _ = 2 ^ (∑ i : Fin n, (h + 1 - a i)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ (n * (h + 1) - Finset.univ.sum a) := by
          congr 1
          have hadd : ∑ i : Fin n, (h + 1 - a i) + Finset.univ.sum a = n * (h + 1) := by
            rw [← Finset.sum_add_distrib]
            have : ∀ i : Fin n, h + 1 - a i + a i = h + 1 := fun i => Nat.sub_add_cancel (by have := ha_le i; omega)
            rw [Finset.sum_congr rfl (fun i _ => this i)]
            simp [Finset.sum_const]
          omega
  have hsum_x : ∑ i : Fin n, x i = 2 * Finset.univ.sum (fun i : Fin n => 2 ^ (h - a i)) := by
    simp [x, Finset.mul_sum]
  have hle_sum : (∑ i : Fin n, x i) ^ n ≤ (n * (2 ^ (h + 1) + 1 - n)) ^ n :=
    Nat.pow_le_pow_left (by rw [hsum_x]; exact hpart1) n
  have hmul_pow : 2 ^ (Finset.univ.sum a) * (∏ i : Fin n, x i) = 2 ^ (n * (h + 1)) := by
    rw [hprod, ← pow_add]
    have hle_nh : Finset.univ.sum a ≤ n * (h + 1) := by
      calc Finset.univ.sum a ≤ ∑ _i : Fin n, (h + 1) := Finset.sum_le_sum (fun i _ => by have := ha_le i; omega)
        _ = n * (h + 1) := by simp [Finset.sum_const]
    rw [Nat.add_sub_of_le hle_nh]
  have hstep : 2 ^ (n * (h + 1)) * n ^ n ≤ 2 ^ C.size * (2 ^ (h + 1) + 1 - n) ^ n * n ^ n := by
    calc 2 ^ (n * (h + 1)) * n ^ n
        = 2 ^ (Finset.univ.sum a) * ((∏ i : Fin n, x i) * n ^ n) := by rw [← hmul_pow]; ring
      _ ≤ 2 ^ (Finset.univ.sum a) * (∑ i : Fin n, x i) ^ n := Nat.mul_le_mul_left _ ham
      _ ≤ 2 ^ C.size * (n * (2 ^ (h + 1) + 1 - n)) ^ n :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha_sum) hle_sum
      _ = 2 ^ C.size * (2 ^ (h + 1) + 1 - n) ^ n * n ^ n := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hstep (Nat.pow_pos (by omega))


lemma lower_1841 (n h r : ℕ) (hn3 : 3 ≤ n) (hh2 : 2 ≤ h) (hn1 : 2 ^ h ≤ n) (hn2 : n < 2 ^ (h + 1))
    (hr1 : 2 ^ r ≤ 2 ^ (h + 1) - n) (hr2 : 2 ^ (h + 1) - n < 2 ^ (r + 1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hFits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))
    (hRB : ReadsBack (2 * n) C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hMakes : ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
      (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hlev0 : ∀ w < 2 * n, level w = 0)
    (hlevg : ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) :
    n * (h - r) ≤ C.size := by
  by_cases hneq0 : n = 2 ^ h
  · have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    have hrh : h ≤ r := by
      by_contra hlt
      have h1 : r + 1 ≤ h := by omega
      have h2 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) h1
      omega
    have : h - r = 0 := by omega
    rw [this, mul_zero]; exact Nat.zero_le _
  · by_cases hneq1 : n = 2 ^ h + 1
    · have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
      have hpow_h : 4 ≤ 2 ^ h := by
        have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh2
        omega
      have hrh : h - 1 ≤ r := by
        by_contra hlt
        have h1 : r + 1 ≤ h - 1 := by omega
        have h2 : 2 ^ (r + 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) h1
        have h3 : 2 * 2 ^ (h - 1) = 2 ^ h := by
          calc 2 * 2 ^ (h - 1) = 2 ^ (h - 1 + 1) := by rw [pow_succ]; ring
            _ = 2 ^ h := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hsub_le : h - r ≤ 1 := by omega
      suffices hns : n ≤ C.size by
        calc n * (h - r) ≤ n * 1 := Nat.mul_le_mul_left n hsub_le
          _ = n := mul_one n
          _ ≤ C.size := hns
      have hsupp_M : ∀ b i w, w < 2 * n + C.size →
          (∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
          supp n C w = (M b i).image (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
        intro b i w hw hwev
        ext l
        have hev := hwev l
        rw [wires_one_hot n C hRB hOr l w hw] at hev
        rw [decide_eq_decide.mp hev]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, Fin.ext hl.symm⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      have hcard_M : ∀ b i w, w < 2 * n + C.size →
          (∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
          (M b i).card = (supp n C w).card := by
        intro b i w hw hwev
        rw [hsupp_M b i w hw hwev, Finset.card_image_of_injective]
        intro j1 j2 h; have hv := congrArg Fin.val h; simp only at hv; ext; split_ifs at hv <;> omega
      have hnot_diag : ∀ b i, i ∉ M b i → M b i = Finset.univ.erase i := by
        intro b i hni
        ext z
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hz hzi; subst hzi; exact hni hz
        · intro hzi
          cases b
          · obtain ⟨j, hjf, _, hjiff⟩ := hFits i z (Ne.symm hzi)
            by_cases hji : j = i
            · subst hji; exact absurd hjf hni
            · have hjz : j = z := by by_contra hne; exact hji (hjiff.mpr hne)
              subst hjz; exact hjf
          · obtain ⟨j, _, hjt, hjiff⟩ := hFits z i hzi
            by_cases hji : j = i
            · subst hji; exact absurd hjt hni
            · have hjz : j = z := hjiff.mpr hji
              subst hjz; exact hjt
      have hsupp_ne : ∀ b1 b2 i1 i2 w1 w2, i1 ≠ i2 →
          w1 < 2 * n + C.size → w2 < 2 * n + C.size →
          (∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w1 false =
            decide (∃ j ∈ M b1 i1, l.val = 2 * j.val + (if j = i1 then 1 else 0))) →
          (∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w2 false =
            decide (∃ j ∈ M b2 i2, l.val = 2 * j.val + (if j = i2 then 1 else 0))) →
          w1 ≠ w2 := by
        intro b1 b2 i1 i2 w1 w2 hne hw1 hw2 hev1 hev2 hweq
        subst hweq
        have hs1 := hsupp_M b1 i1 w1 hw1 hev1
        have hs2 := hsupp_M b2 i2 w1 hw2 hev2
        rw [hs1] at hs2
        by_cases hi1 : i1 ∈ M b1 i1
        · have hmem : (⟨2 * i1.val + 1, by omega⟩ : Fin (2 * n)) ∈
              (M b1 i1).image (fun j : Fin n => (⟨2 * j.val + (if j = i1 then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) :=
            Finset.mem_image.mpr ⟨i1, hi1, by ext; simp⟩
          rw [hs2, Finset.mem_image] at hmem
          obtain ⟨j, _, hj⟩ := hmem
          have hv := congrArg Fin.val hj; simp only at hv
          split_ifs at hv with hj2
          · subst hj2; exact hne (Fin.ext (by omega))
          · omega
        · have hM1 := hnot_diag b1 i1 hi1
          by_cases hi2 : i2 ∈ M b2 i2
          · have hmem : (⟨2 * i2.val + 1, by omega⟩ : Fin (2 * n)) ∈
                (M b2 i2).image (fun j : Fin n => (⟨2 * j.val + (if j = i2 then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) :=
              Finset.mem_image.mpr ⟨i2, hi2, by ext; simp⟩
            rw [← hs2, Finset.mem_image] at hmem
            obtain ⟨j, _, hj⟩ := hmem
            have hv := congrArg Fin.val hj; simp only at hv
            split_ifs at hv with hj1
            · subst hj1; exact hne (Fin.ext (by omega))
            · omega
          · have hM2 := hnot_diag b2 i2 hi2
            have hmem : (⟨2 * i1.val, by omega⟩ : Fin (2 * n)) ∈
                (M b2 i2).image (fun j : Fin n => (⟨2 * j.val + (if j = i2 then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
              rw [hM2, Finset.mem_image]
              exact ⟨i1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩, by ext; simp [hne]⟩
            rw [← hs2, hM1, Finset.mem_image] at hmem
            obtain ⟨j, hj, hjeq⟩ := hmem
            have hji1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
            have hv := congrArg Fin.val hjeq; simp only [hji1, ite_false] at hv
            exact hji1 (Fin.ext (by omega))
      have hgate_of_ge2 : ∀ b i w, w < 2 * n + C.size → 2 ≤ (M b i).card →
          (∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) →
          2 * n ≤ w := by
        intro b i w hw hge hev
        by_contra hlt
        have hc := hcard_M b i w hw hev
        rw [supp_lt n C w (by omega), Finset.card_singleton] at hc
        omega
      by_cases hall : ∀ i : Fin n, 2 ≤ (M false i).card ∨ 2 ≤ (M true i).card
      · have hex : ∀ i : Fin n, ∃ g < C.size, ∃ b : Bool,
            ∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD (2 * n + g) false =
              decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0)) := by
          intro i
          rcases hall i with h2 | h2
          · obtain ⟨w, hw, hev⟩ := hMakes false i
            have hge := hgate_of_ge2 false i w hw h2 hev
            refine ⟨w - 2 * n, by omega, false, ?_⟩
            have : 2 * n + (w - 2 * n) = w := by omega
            rwa [this]
          · obtain ⟨w, hw, hev⟩ := hMakes true i
            have hge := hgate_of_ge2 true i w hw h2 hev
            refine ⟨w - 2 * n, by omega, true, ?_⟩
            have : 2 * n + (w - 2 * n) = w := by omega
            rwa [this]
        choose g hg b hb using hex
        have hinj : Function.Injective g := by
          intro i1 i2 heq
          by_contra hne
          have hg1 := hg i1; have hg2 := hg i2
          have := hsupp_ne (b i1) (b i2) i1 i2 (2 * n + g i1) (2 * n + g i2) hne
            (by omega) (by omega) (hb i1) (hb i2)
          exact this (by rw [heq])
        calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ = ((Finset.univ : Finset (Fin n)).image g).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.range C.size).card := Finset.card_le_card (by
              intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (hg i))
          _ = C.size := Finset.card_range C.size
      · push_neg at hall
        obtain ⟨i0, hf0, ht0⟩ := hall
        have hi0_f : i0 ∈ M false i0 := by
          by_contra hni; have h := hnot_diag false i0 hni
          have hc : (M false i0).card = n - 1 := by rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
          omega
        have hi0_t : i0 ∈ M true i0 := by
          by_contra hni; have h := hnot_diag true i0 hni
          have hc : (M true i0).card = n - 1 := by rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
          omega
        have hMf0 : M false i0 = {i0} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi0_f, fun x hx => Finset.card_le_one_iff.mp (by omega : (M false i0).card ≤ 1) hx hi0_f⟩
        have hMt0 : M true i0 = {i0} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi0_t, fun x hx => Finset.card_le_one_iff.mp (by omega : (M true i0).card ≤ 1) hx hi0_t⟩
        have hother_ge2 : ∀ b (z : Fin n), z ≠ i0 → 2 ≤ (M b z).card := by
          intro b z hne
          by_cases hz : z ∈ M b z
          · have hi0_in : i0 ∈ M b z := by
              cases b
              · obtain ⟨j, hjf, hjt, _⟩ := hFits z i0 hne
                rw [hMt0, Finset.mem_singleton] at hjt; subst hjt; exact hjf
              · obtain ⟨j, hjf, hjt, _⟩ := hFits i0 z hne.symm
                rw [hMf0, Finset.mem_singleton] at hjf; subst hjf; exact hjt
            have hsub : ({i0, z} : Finset (Fin n)) ⊆ M b z := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact hi0_in; exact hz
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne.symm] at hc; exact hc
          · have h := hnot_diag b z hz
            have hc : (M b z).card = n - 1 := by rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
            omega
        by_contra hlt_size
        have hC_le : C.size ≤ n - 1 := by omega
        have hex_f : ∀ z : Fin n, z ≠ i0 → ∃ g < C.size,
            ∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD (2 * n + g) false =
              decide (∃ j ∈ M false z, l.val = 2 * j.val + (if j = z then 1 else 0)) := by
          intro z hne
          obtain ⟨w, hw, hev⟩ := hMakes false z
          have hge := hgate_of_ge2 false z w hw (hother_ge2 false z hne) hev
          refine ⟨w - 2 * n, by omega, ?_⟩
          have : 2 * n + (w - 2 * n) = w := by omega
          rwa [this]
        have hall_gates_f : ∃ zof : ℕ → Fin n,
            (∀ g1 g2, g1 < C.size → g2 < C.size → zof g1 = zof g2 → g1 = g2) ∧
            ∀ g < C.size, zof g ≠ i0 ∧
              ∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD (2 * n + g) false =
                decide (∃ j ∈ M false (zof g), l.val = 2 * j.val + (if j = zof g then 1 else 0)) := by
          let U := (Finset.univ : Finset (Fin n)).erase i0
          have hU_card : U.card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          let gf : Fin n → ℕ := fun z => if h : z ≠ i0 then (hex_f z h).choose else 0
          have hgf_lt : ∀ z ∈ U, gf z < C.size := by
            intro z hz
            have hne : z ≠ i0 := (Finset.mem_erase.mp hz).1
            dsimp only [gf]; rw [dif_pos hne]; exact (hex_f z hne).choose_spec.1
          have hgf_ev : ∀ z (hne : z ≠ i0),
              ∀ l : Fin (2 * n), (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD (2 * n + gf z) false =
                decide (∃ j ∈ M false z, l.val = 2 * j.val + (if j = z then 1 else 0)) := by
            intro z hne; dsimp only [gf]; rw [dif_pos hne]; exact (hex_f z hne).choose_spec.2
          have hinj : Set.InjOn gf U := by
            intro z1 hz1 z2 hz2 heq
            have h1 : z1 ≠ i0 := (Finset.mem_erase.mp hz1).1
            have h2 : z2 ≠ i0 := (Finset.mem_erase.mp hz2).1
            by_contra hne
            have := hsupp_ne false false z1 z2 (2 * n + gf z1) (2 * n + gf z2) hne
              (by have := hgf_lt z1 hz1; omega) (by have := hgf_lt z2 hz2; omega) (hgf_ev z1 h1) (hgf_ev z2 h2)
            exact this (by rw [heq])
          have hsub : U.image gf ⊆ Finset.range C.size := by
            intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (hgf_lt z hz)
          have hCeq : (U.image gf).card = (Finset.range C.size).card := by
            have h1 : (U.image gf).card = n - 1 := by rw [Finset.card_image_of_injOn hinj, hU_card]
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_range] at h2 ⊢; omega
          have heq_set : U.image gf = Finset.range C.size := Finset.eq_of_subset_of_card_le hsub (by omega)
          have hpre : ∀ g < C.size, ∃ z ∈ U, gf z = g := by
            intro g hg
            have hmem : g ∈ U.image gf := by rw [heq_set]; exact Finset.mem_range.mpr hg
            exact Finset.mem_image.mp hmem
          let zof : ℕ → Fin n := fun g => if h : g < C.size then (hpre g h).choose else i0
          refine ⟨zof, ?_, ?_⟩
          · intro g1 g2 hg1 hg2 heq
            have h1 := (hpre g1 hg1).choose_spec.2
            have h2 := (hpre g2 hg2).choose_spec.2
            dsimp only [zof] at heq; rw [dif_pos hg1, dif_pos hg2] at heq
            rw [← h1, ← h2, heq]
          · intro g hg
            have hz := (hpre g hg).choose_spec
            simp only [zof, hg, dite_true]
            refine ⟨(Finset.mem_erase.mp hz.1).1, ?_⟩
            have hgf := hgf_ev _ (Finset.mem_erase.mp hz.1).1
            rw [hz.2] at hgf; exact hgf
        obtain ⟨zof, hzof_inj, hzof_spec⟩ := hall_gates_f
        have hall_le2 : ∀ g < C.size, (supp n C (2 * n + g)).card ≤ 2 := by
          intro g hg
          obtain ⟨hzne, hzev⟩ := hzof_spec g hg
          let z := zof g
          obtain ⟨_, w1, w2, hinp⟩ := gate_or_two C hOr g hg
          have hw1 : w1 < 2 * n + g := hRB g hg w1 (by rw [hinp]; simp)
          have hw2 : w2 < 2 * n + g := hRB g hg w2 (by rw [hinp]; simp)
          have hcard_le1 : ∀ w, w < 2 * n + g → supp n C w ⊆ supp n C (2 * n + g) → (supp n C w).card ≤ 1 := by
            intro w hw hsub_w
            by_cases hlt : w < 2 * n
            · rw [supp_lt n C w hlt]; simp
            · have hg' : w - 2 * n < C.size := by omega
              obtain ⟨hz'ne, hz'ev⟩ := hzof_spec (w - 2 * n) hg'
              let z' := zof (w - 2 * n)
              have hw_eq : 2 * n + (w - 2 * n) = w := by omega
              rw [hw_eq] at hz'ev
              have hz_ne_z' : z ≠ z' := fun heq => by
                have := hzof_inj g (w - 2 * n) hg hg' heq; omega
              have hsz := hsupp_M false z (2 * n + g) (by omega) hzev
              have hsz' := hsupp_M false z' w (by omega) hz'ev
              by_cases hz'_in : z' ∈ M false z'
              · have hmem : (⟨2 * z'.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp n C w := by
                  rw [hsz', Finset.mem_image]; exact ⟨z', hz'_in, by ext; simp⟩
                have hmem2 := hsub_w hmem
                rw [hsz, Finset.mem_image] at hmem2
                obtain ⟨j, _, hj⟩ := hmem2
                have hv := congrArg Fin.val hj; simp only at hv
                split_ifs at hv with hjz
                · subst hjz; exact absurd (Fin.ext (by omega)) hz_ne_z'.symm
                · omega
              · have hM' := hnot_diag false z' hz'_in
                have hc' : (supp n C w).card = n - 1 := by
                  rw [← hcard_M false z' w (by omega) hz'ev, hM', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
                have hc_le : (supp n C (2 * n + g)).card ≤ 2 ^ h := by
                  have hlev_g : level (2 * n + g) ≤ h := (hlevg g hg).1
                  exact (supp_card_le_pow n C hRB hOr level hlev0 (fun j hj => (hlevg j hj).2)
                    (2 * n + g) (Nat.add_lt_add_left hg (2 * n))).trans (Nat.pow_le_pow_right (by omega) hlev_g)
                have hsub_eq : supp n C w = supp n C (2 * n + g) :=
                  Finset.eq_of_subset_of_card_le hsub_w (by omega)
                exfalso
                by_cases hzin : z ∈ M false z
                · have hmem : (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp n C (2 * n + g) := by
                    rw [hsz, Finset.mem_image]; exact ⟨z, hzin, by ext; simp⟩
                  rw [← hsub_eq, hsz', hM', Finset.mem_image] at hmem
                  obtain ⟨j, hj, hjeq⟩ := hmem
                  have hne_jz' : j ≠ z' := (Finset.mem_erase.mp hj).1
                  have hv := congrArg Fin.val hjeq; simp only [hne_jz', ite_false] at hv; omega
                · have hMz := hnot_diag false z hzin
                  have hmem : (⟨2 * z.val, by omega⟩ : Fin (2 * n)) ∈ supp n C w := by
                    rw [hsz', hM', Finset.mem_image]
                    exact ⟨z, Finset.mem_erase.mpr ⟨hz_ne_z', Finset.mem_univ _⟩, by ext; simp [hz_ne_z']⟩
                  rw [hsub_eq, hsz, hMz, Finset.mem_image] at hmem
                  obtain ⟨j, hj, hjeq⟩ := hmem
                  have hne_jz : j ≠ z := (Finset.mem_erase.mp hj).1
                  have hv := congrArg Fin.val hjeq; simp only [hne_jz, ite_false] at hv
                  exact hne_jz (Fin.ext (by omega))
          rw [supp_gate_two n C hRB g hg w1 w2 hinp]
          have hc1 := hcard_le1 w1 hw1 (by rw [supp_gate_two n C hRB g hg w1 w2 hinp]; exact Finset.subset_union_left)
          have hc2 := hcard_le1 w2 hw2 (by rw [supp_gate_two n C hRB g hg w1 w2 hinp]; exact Finset.subset_union_right)
          exact (Finset.card_union_le _ _).trans (by omega)
        have hMf_eq2 : ∀ z : Fin n, z ≠ i0 → M false z = {i0, z} := by
          intro z hne
          obtain ⟨w, hw, hev⟩ := hMakes false z
          have hge := hgate_of_ge2 false z w hw (hother_ge2 false z hne) hev
          have hle2 : (M false z).card ≤ 2 := by
            rw [hcard_M false z w hw hev]
            have : 2 * n + (w - 2 * n) = w := by omega
            rw [← this]; exact hall_le2 (w - 2 * n) (by omega)
          have hz_in : z ∈ M false z := by
            by_contra hni; have h := hnot_diag false z hni
            have hc : (M false z).card = n - 1 := by rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
            omega
          have hi0_in : i0 ∈ M false z := by
            obtain ⟨j, hjf, hjt, _⟩ := hFits z i0 hne
            rw [hMt0, Finset.mem_singleton] at hjt; subst hjt; exact hjf
          have hsub : ({i0, z} : Finset (Fin n)) ⊆ M false z := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hi0_in; exact hz_in
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne.symm]; exact hle2)).symm
        obtain ⟨z1, hz1⟩ : ∃ z1 : Fin n, z1 ≠ i0 := by
          by_cases h0 : (⟨0, by omega⟩ : Fin n) = i0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        have hMt_sub : Finset.univ.erase z1 ⊆ M true z1 := by
          intro z hz
          have hzz1 : z ≠ z1 := (Finset.mem_erase.mp hz).1
          by_cases hzi0 : z = i0
          · subst z
            obtain ⟨j, hjf, hjt, _⟩ := hFits i0 z1 hz1.symm
            rw [hMf0, Finset.mem_singleton] at hjf; subst hjf; exact hjt
          · obtain ⟨j, hjf, hjt, hjiff⟩ := hFits z z1 hzz1
            rw [hMf_eq2 z hzi0] at hjf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjf
            rcases hjf with hj | hj
            · rw [hj] at hjiff
              have : i0 = z := hjiff.mpr hz1.symm
              exact absurd this.symm hzi0
            · rw [hj] at hjt; exact hjt
        have hMt_card : 4 ≤ (M true z1).card := by
          have hc := Finset.card_le_card hMt_sub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
          omega
        obtain ⟨w, hw, hev⟩ := hMakes true z1
        have hge := hgate_of_ge2 true z1 w hw (by omega) hev
        have hle2 : (M true z1).card ≤ 2 := by
          rw [hcard_M true z1 w hw hev]
          have : 2 * n + (w - 2 * n) = w := by omega
          rw [← this]; exact hall_le2 (w - 2 * n) (by omega)
        omega
    · have hn_gt : 2 ^ h + 1 < n := by omega
      have hmain := (main_1824 n h hn3 hn_gt hn2 M C hFits hRB hOr hMakes level hlev0 hlevg).2
      have hle_pow : 2 ^ (h + 1) + 1 - n ≤ 2 ^ (r + 1) := by omega
      have hpow_le : 2 ^ (n * (h + 1)) ≤ 2 ^ (C.size + n * (r + 1)) := by
        calc 2 ^ (n * (h + 1)) ≤ 2 ^ C.size * (2 ^ (h + 1) + 1 - n) ^ n := hmain
          _ ≤ 2 ^ C.size * (2 ^ (r + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_pow n)
          _ = 2 ^ C.size * 2 ^ ((r + 1) * n) := by rw [← pow_mul]
          _ = 2 ^ (C.size + n * (r + 1)) := by rw [← pow_add, mul_comm (r + 1) n]
      have hexp : n * (h + 1) ≤ C.size + n * (r + 1) :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
      have hmul : n * (h - r) + n * (r + 1) = n * (h + 1) ∨ h ≤ r := by
        by_cases hle : r ≤ h
        · left; rw [← Nat.mul_add]; congr 1; omega
        · right; omega
      rcases hmul with heq | hle
      · omega
      · have : h - r = 0 := by omega
        rw [this, mul_zero]; exact Nat.zero_le _

structure CState (n h : ℕ) where
  gs : List Gate
  lev : ℕ → ℕ
  rb : ReadsBack (2 * n) ⟨gs, 0⟩
  or2 : ∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2
  lev0 : ∀ w < 2 * n, lev w = 0
  levg : ∀ j < gs.length, lev (2 * n + j) ≤ h ∧
    ∀ w ∈ (gateAt ⟨gs, 0⟩ j).inputs, lev w < lev (2 * n + j)

def CState.empty (n h : ℕ) : CState n h where
  gs := []
  lev := fun _ => 0
  rb := fun j hj => by simp at hj
  or2 := fun g hg => by simp at hg
  lev0 := fun _ _ => rfl
  levg := fun j hj => by simp at hj

def CState.Ext {n h : ℕ} (S1 S2 : CState n h) : Prop :=
  (∃ ex, S2.gs = S1.gs ++ ex) ∧ (∀ w < 2 * n + S1.gs.length, S2.lev w = S1.lev w)

lemma CState.Ext.refl {n h : ℕ} (S : CState n h) : S.Ext S :=
  ⟨⟨[], by simp⟩, fun _ _ => rfl⟩

lemma CState.Ext.trans {n h : ℕ} {S1 S2 S3 : CState n h} (h12 : S1.Ext S2) (h23 : S2.Ext S3) :
    S1.Ext S3 := by
  rcases h12 with ⟨⟨ex1, hex1⟩, hl1⟩
  rcases h23 with ⟨⟨ex2, hex2⟩, hl2⟩
  refine ⟨⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩, fun w hw => ?_⟩
  rw [hl2 w (by rw [hex1, List.length_append]; omega), hl1 w hw]

lemma CState.Ext.lt {n h : ℕ} {S1 S2 : CState n h} (hext : S1.Ext S2) {w : ℕ}
    (hw : w < 2 * n + S1.gs.length) : w < 2 * n + S2.gs.length := by
  rcases hext.1 with ⟨ex, hex⟩; rw [hex, List.length_append]; omega

lemma CState.Ext.supp_eq {n h : ℕ} {S1 S2 : CState n h} (hext : S1.Ext S2) {w : ℕ}
    (hw : w < 2 * n + S1.gs.length) :
    supp n ⟨S2.gs, 0⟩ w = supp n ⟨S1.gs, 0⟩ w := by
  rcases hext.1 with ⟨ex, hex⟩
  ext l
  have h1 := wires_one_hot n ⟨S1.gs, 0⟩ S1.rb S1.or2 l w hw
  have h2 := wires_one_hot n ⟨S2.gs, 0⟩ S2.rb S2.or2 l w (hext.lt hw)
  have hp := wires_prefix S1.gs ex (List.ofFn (fun k : Fin (2 * n) => decide (k = l))) w (by simp; omega)
  rw [← hex] at hp
  rw [hp] at h2
  rw [h1] at h2
  exact decide_eq_decide.mp h2.symm

def CState.addOr {n h : ℕ} (S : CState n h) (w1 w2 : ℕ)
    (h1 : w1 < 2 * n + S.gs.length) (h2 : w2 < 2 * n + S.gs.length)
    (hl1 : S.lev w1 < h) (hl2 : S.lev w2 < h) : CState n h where
  gs := S.gs ++ [{ op := GateOp.or, inputs := [w1, w2] }]
  lev := fun x => if x = 2 * n + S.gs.length then max (S.lev w1) (S.lev w2) + 1 else S.lev x
  rb := by
    intro j hj w hw
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < S.gs.length
    · have hg : gateAt ⟨S.gs ++ [{ op := GateOp.or, inputs := [w1, w2] }], 0⟩ j = gateAt ⟨S.gs, 0⟩ j := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hg] at hw; exact S.rb j hlt w hw
    · have hjeq : j = S.gs.length := by omega
      subst hjeq
      have hg : gateAt ⟨S.gs ++ [{ op := GateOp.or, inputs := [w1, w2] }], 0⟩ S.gs.length =
          { op := GateOp.or, inputs := [w1, w2] } := by simp [gateAt, List.getD_eq_getElem?_getD]
      rw [hg] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  or2 := by
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact S.or2 g hg
    · simp
  lev0 := by
    intro w hw
    have : w ≠ 2 * n + S.gs.length := by omega
    simp only [this, ite_false]; exact S.lev0 w hw
  levg := by
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < S.gs.length
    · have hne : 2 * n + j ≠ 2 * n + S.gs.length := by omega
      have hg : gateAt ⟨S.gs ++ [{ op := GateOp.or, inputs := [w1, w2] }], 0⟩ j = gateAt ⟨S.gs, 0⟩ j := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hg]; simp only [hne, ite_false]
      refine ⟨(S.levg j hlt).1, fun w hw => ?_⟩
      have hw_lt : w < 2 * n + j := S.rb j hlt w hw
      have hne_w : w ≠ 2 * n + S.gs.length := by omega
      simp only [hne_w, ite_false]; exact (S.levg j hlt).2 w hw
    · have hjeq : j = S.gs.length := by omega
      subst hjeq
      have hg : gateAt ⟨S.gs ++ [{ op := GateOp.or, inputs := [w1, w2] }], 0⟩ S.gs.length =
          { op := GateOp.or, inputs := [w1, w2] } := by simp [gateAt, List.getD_eq_getElem?_getD]
      rw [hg]; simp only [ite_true]
      refine ⟨by omega, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw1 | hw2
      · rw [hw1]; have : w1 ≠ 2 * n + S.gs.length := by omega
        simp only [this, ite_false]; omega
      · rw [hw2]; have : w2 ≠ 2 * n + S.gs.length := by omega
        simp only [this, ite_false]; omega

lemma CState.addOr_ext {n h : ℕ} (S : CState n h) (w1 w2 : ℕ)
    (h1 : w1 < 2 * n + S.gs.length) (h2 : w2 < 2 * n + S.gs.length)
    (hl1 : S.lev w1 < h) (hl2 : S.lev w2 < h) :
    S.Ext (S.addOr w1 w2 h1 h2 hl1 hl2) :=
  ⟨⟨[{ op := GateOp.or, inputs := [w1, w2] }], rfl⟩,
    fun w hw => by dsimp only [CState.addOr]; rw [if_neg (by omega)]⟩

lemma CState.addOr_supp {n h : ℕ} (S : CState n h) (w1 w2 : ℕ)
    (h1 : w1 < 2 * n + S.gs.length) (h2 : w2 < 2 * n + S.gs.length)
    (hl1 : S.lev w1 < h) (hl2 : S.lev w2 < h) :
    supp n ⟨(S.addOr w1 w2 h1 h2 hl1 hl2).gs, 0⟩ (2 * n + S.gs.length) =
      supp n ⟨S.gs, 0⟩ w1 ∪ supp n ⟨S.gs, 0⟩ w2 := by
  let S' := S.addOr w1 w2 h1 h2 hl1 hl2
  have hg : (gateAt ⟨S'.gs, 0⟩ S.gs.length).inputs = [w1, w2] := by
    simp [S', CState.addOr, gateAt, List.getD_eq_getElem?_getD]
  have hgt := supp_gate_two n ⟨S'.gs, 0⟩ S'.rb S.gs.length (by simp [S', CState.addOr]) w1 w2 hg
  rw [hgt, (S.addOr_ext w1 w2 h1 h2 hl1 hl2).supp_eq h1, (S.addOr_ext w1 w2 h1 h2 hl1 hl2).supp_eq h2]

def optSupp {n h : ℕ} (S : CState n h) : Option ℕ → Finset (Fin (2 * n))
  | none => ∅
  | some w => supp n ⟨S.gs, 0⟩ w

lemma orOpt_exists {n h : ℕ} (S : CState n h) (o1 o2 : Option ℕ) (d1 d2 : ℕ)
    (h1 : ∀ w, o1 = some w → w < 2 * n + S.gs.length ∧ S.lev w ≤ d1)
    (h2 : ∀ w, o2 = some w → w < 2 * n + S.gs.length ∧ S.lev w ≤ d2)
    (hd : max d1 d2 + 1 ≤ h) :
    ∃ (S' : CState n h) (o : Option ℕ),
      S.Ext S' ∧
      S'.gs.length ≤ S.gs.length + 1 ∧
      (∀ w, o = some w → w < 2 * n + S'.gs.length ∧ S'.lev w ≤ max d1 d2 + 1) ∧
      optSupp S' o = optSupp S o1 ∪ optSupp S o2 := by
  cases o1 with
  | none =>
    cases o2 with
    | none => exact ⟨S, none, CState.Ext.refl S, by omega, fun _ h => by simp at h, by simp [optSupp]⟩
    | some w2 =>
      obtain ⟨hw2, hl2⟩ := h2 w2 rfl
      exact ⟨S, some w2, CState.Ext.refl S, by omega,
        fun w hw => by cases hw; exact ⟨hw2, by omega⟩, by simp [optSupp]⟩
  | some w1 =>
    cases o2 with
    | none =>
      obtain ⟨hw1, hl1⟩ := h1 w1 rfl
      exact ⟨S, some w1, CState.Ext.refl S, by omega,
        fun w hw => by cases hw; exact ⟨hw1, by omega⟩, by simp [optSupp]⟩
    | some w2 =>
      obtain ⟨hw1, hl1⟩ := h1 w1 rfl
      obtain ⟨hw2, hl2⟩ := h2 w2 rfl
      let S' := S.addOr w1 w2 hw1 hw2 (by omega) (by omega)
      refine ⟨S', some (2 * n + S.gs.length), S.addOr_ext w1 w2 hw1 hw2 (by omega) (by omega),
        by simp [S', CState.addOr], ?_, ?_⟩
      · intro w hw; cases hw
        refine ⟨by simp [S', CState.addOr], ?_⟩
        dsimp only [S', CState.addOr]; rw [if_pos rfl]; omega
      · simp only [optSupp]
        exact S.addOr_supp w1 w2 hw1 hw2 (by omega) (by omega)

def listSupp {n h : ℕ} (S : CState n h) (xs : List ℕ) : Finset (Fin (2 * n)) :=
  xs.foldr (fun w acc => supp n ⟨S.gs, 0⟩ w ∪ acc) ∅

lemma listSupp_append {n h : ℕ} (S : CState n h) (xs ys : List ℕ) :
    listSupp S (xs ++ ys) = listSupp S xs ∪ listSupp S ys := by
  induction xs with
  | nil => simp [listSupp]
  | cons a t ih =>
    simp only [List.cons_append, listSupp, List.foldr_cons]
    change supp n ⟨S.gs, 0⟩ a ∪ listSupp S (t ++ ys) = (supp n ⟨S.gs, 0⟩ a ∪ listSupp S t) ∪ listSupp S ys
    rw [ih, Finset.union_assoc]

lemma listSupp_ext {n h : ℕ} {S1 S2 : CState n h} (hext : S1.Ext S2) (xs : List ℕ)
    (hxs : ∀ w ∈ xs, w < 2 * n + S1.gs.length) :
    listSupp S2 xs = listSupp S1 xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [listSupp, List.foldr_cons]
    rw [hext.supp_eq (hxs a (by simp))]
    congr 1
    exact ih (fun w hw => hxs w (by simp [hw]))

lemma prefScan_exists (n h : ℕ) :
    ∀ (k : ℕ) (b : Bool) (S : CState n h) (d0 : ℕ) (xs : List ℕ),
      1 ≤ xs.length → xs.length ≤ 2 ^ k →
      d0 + k + (if b then 2 else 1) ≤ h →
      (∀ w ∈ xs, w < 2 * n + S.gs.length ∧ S.lev w ≤ d0) →
      ∃ (S' : CState n h) (prefs : List (Option ℕ)) (tot : ℕ),
        S.Ext S' ∧
        S'.gs.length ≤ S.gs.length + (if b then 3 else 4) * (xs.length - 1) ∧
        ∃ (_hplen : prefs.length = xs.length),
        tot < 2 * n + S'.gs.length ∧
        S'.lev tot ≤ d0 + k ∧
        supp n ⟨S'.gs, 0⟩ tot = listSupp S xs ∧
        (∀ i (hi : i < xs.length),
          (i = 0 → prefs[i]'(by omega) = none) ∧
          (0 < i → ∃ w, prefs[i]'(by omega) = some w ∧ w < 2 * n + S'.gs.length ∧
            S'.lev w ≤ d0 + k + (if b then 2 else 1) ∧
            supp n ⟨S'.gs, 0⟩ w = listSupp S (xs.take i))) := by
  intro k
  induction k with
  | zero =>
    intro b S d0 xs hne hlen hd hxs
    rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp at hne
    · obtain ⟨hx0, hl0⟩ := hxs x0 (by simp)
      refine ⟨S, [none], x0, CState.Ext.refl S, by simp, rfl, hx0, by omega, by simp [listSupp], ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨fun _ => rfl, fun h => by omega⟩
    · simp at hlen
  | succ k ih =>
    intro b S d0 xs hne hlen hd hxs
    cases b with
    | true =>
      simp only [↓reduceIte] at hd ⊢
      have hpair : ∀ (ys : List ℕ) (S0 : CState n h),
          (∀ w ∈ ys, w < 2 * n + S0.gs.length ∧ S0.lev w ≤ d0) →
          ∃ (S1 : CState n h) (ps : List ℕ),
            S0.Ext S1 ∧
            S1.gs.length ≤ S0.gs.length + ys.length / 2 ∧
            ps.length = (ys.length + 1) / 2 ∧
            (∀ w ∈ ps, w < 2 * n + S1.gs.length ∧ S1.lev w ≤ d0 + 1) ∧
            (∀ j (hj : j < ps.length),
              supp n ⟨S1.gs, 0⟩ (ps[j]'hj) = listSupp S0 ((ys.drop (2 * j)).take 2)) ∧
            listSupp S1 ps = listSupp S0 ys := by
        intro ys
        induction ys using List.twoStepInduction with
        | nil =>
          intro S0 _; exact ⟨S0, [], CState.Ext.refl S0, by simp, rfl, fun _ h => by simp at h,
            fun j hj => by simp at hj, rfl⟩
        | singleton a =>
          intro S0 hys
          obtain ⟨ha, hla⟩ := hys a (by simp)
          refine ⟨S0, [a], CState.Ext.refl S0, by simp, by simp, fun w hw => by simp at hw; subst hw; exact ⟨ha, by omega⟩,
            fun j hj => by simp at hj; subst hj; simp [listSupp], by simp [listSupp]⟩
        | cons_cons a b t ihp =>
          intro S0 hys
          obtain ⟨ha, hla⟩ := hys a (by simp)
          obtain ⟨hb, hlb⟩ := hys b (by simp)
          let S1 := S0.addOr a b ha hb (by omega) (by omega)
          have hext1 : S0.Ext S1 := S0.addOr_ext a b ha hb (by omega) (by omega)
          have ht_in : ∀ w ∈ t, w < 2 * n + S1.gs.length ∧ S1.lev w ≤ d0 := by
            intro w hw
            obtain ⟨hw0, hlw⟩ := hys w (by simp [hw])
            exact ⟨hext1.lt hw0, by rw [hext1.2 w hw0]; exact hlw⟩
          obtain ⟨S2, ps, hext2, hlen2, hplen2, hps_in, hps_sup, hps_tot⟩ := ihp S1 ht_in
          let nw := 2 * n + S0.gs.length
          have hnw_lt1 : nw < 2 * n + S1.gs.length := by simp [nw, S1, CState.addOr]
          have hnw_lev1 : S1.lev nw ≤ d0 + 1 := by dsimp only [nw, S1, CState.addOr]; simp only [ite_true]; omega
          refine ⟨S2, nw :: ps, hext1.trans hext2, ?_, ?_, ?_, ?_, ?_⟩
          · have : S1.gs.length = S0.gs.length + 1 := by simp [S1, CState.addOr]
            simp only [List.length_cons]; omega
          · simp only [List.length_cons, hplen2]; omega
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact ⟨hext2.lt hnw_lt1, by rw [hext2.2 nw hnw_lt1]; exact hnw_lev1⟩
            · exact hps_in w hw
          · intro j hj
            cases j with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.mul_zero, List.drop_zero, List.take_succ_cons, List.take_zero]
              rw [hext2.supp_eq hnw_lt1, S0.addOr_supp a b ha hb (by omega) (by omega)]
              simp [listSupp]
            | succ j =>
              simp only [List.getElem_cons_succ]
              have hdrop : (a :: b :: t).drop (2 * (j + 1)) = t.drop (2 * j) := by
                rw [show 2 * (j + 1) = (2 * j) + 2 by omega]; simp [List.drop_succ_cons]
              rw [hdrop, hps_sup j (by simp at hj; omega)]
              exact listSupp_ext hext1 _ (fun w hw => (hys w (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hw)])).1)
          · simp only [listSupp, List.foldr_cons]
            rw [hext2.supp_eq hnw_lt1, S0.addOr_supp a b ha hb (by omega) (by omega)]
            change supp n ⟨S0.gs, 0⟩ a ∪ supp n ⟨S0.gs, 0⟩ b ∪ listSupp S2 ps =
              supp n ⟨S0.gs, 0⟩ a ∪ (supp n ⟨S0.gs, 0⟩ b ∪ listSupp S0 t)
            rw [hps_tot, listSupp_ext hext1 t (fun w hw => (hys w (by simp [hw])).1), Finset.union_assoc]
      obtain ⟨S1, ps, hext1, hlen1, hplen1, hps_in, hps_sup, hps_tot⟩ := hpair xs S hxs
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      obtain ⟨S2, pps, tot, hext2, hlen2, hpplen2, htot_lt, htot_lev, htot_sup, hpps_spec⟩ :=
        ih false S1 (d0 + 1) ps (by omega) (by omega) (by simp only [Bool.false_eq_true, ite_false]; omega) hps_in
      simp only [Bool.false_eq_true, ite_false] at hlen2 hpps_spec
      have hext12 : S.Ext S2 := hext1.trans hext2
      have htake_even : ∀ j, j ≤ ps.length → listSupp S1 (ps.take j) = listSupp S (xs.take (2 * j)) := by
        intro j
        induction j with
        | zero => intro _; simp [listSupp]
        | succ j ihj =>
          intro hj
          have hj_lt : j < ps.length := by omega
          have h1 : ps.take (j + 1) = ps.take j ++ [ps[j]'hj_lt] := List.take_succ_eq_append_getElem hj_lt
          have h2 : xs.take (2 * (j + 1)) = xs.take (2 * j) ++ (xs.drop (2 * j)).take 2 := by
            rw [show 2 * (j + 1) = 2 * j + 2 by omega, List.take_add]
          rw [h1, h2, listSupp_append, listSupp_append, ihj (by omega)]
          congr 1
          simp only [listSupp, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          exact hps_sup j hj_lt
      have hbuild_out : ∀ (m : ℕ) (hm : m ≤ xs.length),
          ∃ (S3 : CState n h) (out : List (Option ℕ)),
            S2.Ext S3 ∧
            S3.gs.length ≤ S2.gs.length + (m / 2 - 1) ∧
            ∃ (_hout_len : out.length = m),
            (∀ i (hi : i < m),
              (i = 0 → out[i]'(by omega) = none) ∧
              (0 < i → ∃ w, out[i]'(by omega) = some w ∧ w < 2 * n + S3.gs.length ∧
                S3.lev w ≤ d0 + (k + 1) + 2 ∧
                supp n ⟨S3.gs, 0⟩ w = listSupp S (xs.take i))) := by
        intro m
        induction m with
        | zero =>
          intro _; exact ⟨S2, [], CState.Ext.refl S2, by omega, rfl, fun i hi => by omega⟩
        | succ m ihm =>
          intro hm
          obtain ⟨S3, out, hext3, hlen3, hout_len, hout_spec⟩ := ihm (by omega)
          have hext13 : S.Ext S3 := hext12.trans hext3
          by_cases hm0 : m = 0
          · subst hm0
            refine ⟨S3, out ++ [none], hext3, by omega, by simp [hout_len], ?_⟩
            intro i hi
            have hi0 : i = 0 := by omega
            subst hi0
            have h0 : out = [] := List.eq_nil_of_length_eq_zero hout_len
            subst h0
            exact ⟨fun _ => rfl, fun h => by omega⟩
          · by_cases heven : m % 2 = 0
            · let j := m / 2
              have hj_pos : 0 < j := by omega
              have hj_lt : j < ps.length := by omega
              obtain ⟨w, hw_eq, hw_lt, hw_lev, hw_sup⟩ := (hpps_spec j hj_lt).2 hj_pos
              refine ⟨S3, out ++ [some w], hext3, by omega, by simp [hout_len], ?_⟩
              intro i hi
              by_cases hilt : i < m
              · have hget : (out ++ [some w])[i]'(by simp [hout_len]; omega) = out[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                rw [hget]; exact hout_spec i hilt
              · have hieq : i = m := by omega
                subst i
                have hget : (out ++ [some w])[m]'(by simp [hout_len]) = some w := by
                  rw [List.getElem_append_right (by omega)]; simp [hout_len]
                rw [hget]
                refine ⟨fun h => absurd h hm0, fun _ => ⟨w, rfl, hext3.lt hw_lt,
                  by rw [hext3.2 w hw_lt]; omega, ?_⟩⟩
                rw [hext3.supp_eq hw_lt, hw_sup, htake_even j (by omega), show 2 * j = m by omega]
            · by_cases hm1 : m = 1
              · subst hm1
                have hx0_lt : 0 < xs.length := by omega
                let x0 := xs[0]'hx0_lt
                obtain ⟨hx0_w, hx0_l⟩ := hxs x0 (List.getElem_mem hx0_lt)
                refine ⟨S3, out ++ [some x0], hext3, by omega, by simp [hout_len], ?_⟩
                intro i hi
                by_cases hilt : i < 1
                · have hget : (out ++ [some x0])[i]'(by simp [hout_len]; omega) = out[i]'(by omega) :=
                    List.getElem_append_left (by omega)
                  rw [hget]; exact hout_spec i hilt
                · have hieq : i = 1 := by omega
                  subst hieq
                  have hget : (out ++ [some x0])[1]'(by simp [hout_len]) = some x0 := by
                    rw [List.getElem_append_right (by omega)]; simp [hout_len]
                  rw [hget]
                  refine ⟨fun h => by omega, fun _ => ⟨x0, rfl, hext13.lt hx0_w,
                    by rw [hext13.2 x0 hx0_w]; omega, ?_⟩⟩
                  rw [hext13.supp_eq hx0_w]
                  have ht1 : xs.take 1 = [x0] := by
                    have := List.take_succ_eq_append_getElem hx0_lt; simpa [x0] using this
                  rw [ht1]; simp [listSupp]
              · let j := m / 2
                have hj_pos : 0 < j := by omega
                have hj_lt : j < ps.length := by omega
                obtain ⟨w, hw_eq, hw_lt, hw_lev, hw_sup⟩ := (hpps_spec j hj_lt).2 hj_pos
                have h2j_lt : 2 * j < xs.length := by omega
                let x2j := xs[2 * j]'h2j_lt
                obtain ⟨hx_w, hx_l⟩ := hxs x2j (List.getElem_mem h2j_lt)
                have hw_lt3 : w < 2 * n + S3.gs.length := hext3.lt hw_lt
                have hx_lt3 : x2j < 2 * n + S3.gs.length := hext13.lt hx_w
                have hw_lev3 : S3.lev w < h := by rw [hext3.2 w hw_lt]; omega
                have hx_lev3 : S3.lev x2j < h := by rw [hext13.2 x2j hx_w]; omega
                let S4 := S3.addOr w x2j hw_lt3 hx_lt3 hw_lev3 hx_lev3
                have hext4 : S3.Ext S4 := S3.addOr_ext w x2j hw_lt3 hx_lt3 hw_lev3 hx_lev3
                let nw := 2 * n + S3.gs.length
                refine ⟨S4, out ++ [some nw], hext3.trans hext4, by simp [S4, CState.addOr]; omega,
                  by simp [hout_len], ?_⟩
                intro i hi
                by_cases hilt : i < m
                · have hget : (out ++ [some nw])[i]'(by simp [hout_len]; omega) = out[i]'(by omega) :=
                    List.getElem_append_left (by omega)
                  rw [hget]
                  refine ⟨(hout_spec i hilt).1, fun hpos => ?_⟩
                  obtain ⟨wi, hwi_eq, hwi_lt, hwi_lev, hwi_sup⟩ := (hout_spec i hilt).2 hpos
                  exact ⟨wi, hwi_eq, hext4.lt hwi_lt, by rw [hext4.2 wi hwi_lt]; exact hwi_lev,
                    by rw [hext4.supp_eq hwi_lt]; exact hwi_sup⟩
                · have hieq : i = m := by omega
                  subst i
                  have hget : (out ++ [some nw])[m]'(by simp [hout_len]) = some nw := by
                    rw [List.getElem_append_right (by omega)]; simp [hout_len]
                  rw [hget]
                  refine ⟨fun h => absurd h hm0, fun _ => ⟨nw, rfl, by simp [nw, S4, CState.addOr], ?_, ?_⟩⟩
                  · dsimp only [nw, S4, CState.addOr]; simp only [ite_true]
                    rw [hext3.2 w hw_lt, hext13.2 x2j hx_w]; omega
                  · rw [S3.addOr_supp w x2j hw_lt3 hx_lt3 hw_lev3 hx_lev3,
                      hext3.supp_eq hw_lt, hw_sup, htake_even j (by omega), hext13.supp_eq hx_w]
                    have htm : xs.take m = xs.take (2 * j) ++ [x2j] := by
                      rw [show m = 2 * j + 1 by omega]; exact List.take_succ_eq_append_getElem h2j_lt
                    rw [htm, listSupp_append]
                    simp [listSupp, x2j]
      obtain ⟨S3, out, hext3, hlen3, hout_len, hout_spec⟩ := hbuild_out xs.length (le_refl _)
      refine ⟨S3, out, tot, hext12.trans hext3, ?_, hout_len, hext3.lt htot_lt,
        by rw [hext3.2 tot htot_lt]; omega, by rw [hext3.supp_eq htot_lt, htot_sup, hps_tot], hout_spec⟩
      rw [hplen1] at hlen2
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hd ⊢
      by_cases hle : xs.length ≤ 2 ^ k
      · obtain ⟨S', prefs, tot, hext, hlen', hplen, htot_lt, htot_lev, htot_sup, hspec⟩ :=
          ih false S d0 xs hne hle (by simp only [Bool.false_eq_true, ite_false]; omega) hxs
        simp only [Bool.false_eq_true, ite_false] at hlen' hspec
        refine ⟨S', prefs, tot, hext, hlen', hplen, htot_lt, by omega, htot_sup, ?_⟩
        intro i hi
        refine ⟨(hspec i hi).1, fun hpos => ?_⟩
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := (hspec i hi).2 hpos
        exact ⟨w, hw1, hw2, by omega, hw4⟩
      · let m1 := 2 ^ k
        let xsL := xs.take m1
        let xsR := xs.drop m1
        have hm1_def : m1 = 2 ^ k := rfl
        have hm1_len : xsL.length = m1 := List.length_take_of_le (by omega)
        have hm2_len : xsR.length = xs.length - m1 := List.length_drop
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        have hm1_pos : 1 ≤ xsL.length := by rw [hm1_len]; exact Nat.one_le_pow _ _ (by omega)
        have hm2_pos : 1 ≤ xsR.length := by omega
        have hm2_le : xsR.length ≤ 2 ^ k := by omega
        have hxsL : ∀ w ∈ xsL, w < 2 * n + S.gs.length ∧ S.lev w ≤ d0 :=
          fun w hw => hxs w (List.mem_of_mem_take hw)
        obtain ⟨S1, pL, tL, hext1, hlen1, hpL_len, htL_lt, htL_lev, htL_sup, hpL_spec⟩ :=
          ih true S d0 xsL hm1_pos (by omega) (by simp only [↓reduceIte]; omega) hxsL
        simp only [↓reduceIte] at hlen1 hpL_spec
        have hxsR : ∀ w ∈ xsR, w < 2 * n + S1.gs.length ∧ S1.lev w ≤ d0 := by
          intro w hw
          obtain ⟨hw0, hlw⟩ := hxs w (List.mem_of_mem_drop hw)
          exact ⟨hext1.lt hw0, by rw [hext1.2 w hw0]; exact hlw⟩
        obtain ⟨S2, pR, tR, hext2, hlen2, hpR_len, htR_lt, htR_lev, htR_sup, hpR_spec⟩ :=
          ih false S1 d0 xsR hm2_pos hm2_le (by simp only [Bool.false_eq_true, ite_false]; omega) hxsR
        simp only [Bool.false_eq_true, ite_false] at hlen2 hpR_spec
        have hext12 : S.Ext S2 := hext1.trans hext2
        have htL_lt2 : tL < 2 * n + S2.gs.length := hext2.lt htL_lt
        have htL_lev2 : S2.lev tL < h := by rw [hext2.2 tL htL_lt]; omega
        have htR_lev2 : S2.lev tR < h := by omega
        let S3 := S2.addOr tL tR htL_lt2 htR_lt htL_lev2 htR_lev2
        have hext3 : S2.Ext S3 := S2.addOr_ext tL tR htL_lt2 htR_lt htL_lev2 htR_lev2
        let tot := 2 * n + S2.gs.length
        have htot_sup : supp n ⟨S3.gs, 0⟩ tot = listSupp S xs := by
          rw [S2.addOr_supp tL tR htL_lt2 htR_lt htL_lev2 htR_lev2,
            hext2.supp_eq htL_lt, htL_sup, htR_sup,
            listSupp_ext hext1 xsR (fun w hw => (hxs w (List.mem_of_mem_drop hw)).1),
            ← listSupp_append, List.take_append_drop]
        have hmergeR : ∀ (j : ℕ) (hj : j ≤ xsR.length),
            ∃ (S4 : CState n h) (pR' : List (Option ℕ)),
              S3.Ext S4 ∧
              S4.gs.length ≤ S3.gs.length + (j - 1) ∧
              ∃ (_hpR_len : pR'.length = j),
              (∀ t (ht : t < j), ∃ w, pR'[t]'(by omega) = some w ∧ w < 2 * n + S4.gs.length ∧
                S4.lev w ≤ d0 + (k + 1) + 1 ∧
                supp n ⟨S4.gs, 0⟩ w = listSupp S (xs.take (m1 + t))) := by
          intro j
          induction j with
          | zero =>
            intro _; exact ⟨S3, [], CState.Ext.refl S3, by omega, rfl, fun t ht => by omega⟩
          | succ j ihj =>
            intro hj
            obtain ⟨S4, pR', hext4, hlen4, hpR'_len, hpR'_spec⟩ := ihj (by omega)
            have hext24 : S2.Ext S4 := hext3.trans hext4
            have hext14 : S1.Ext S4 := hext2.trans hext24
            by_cases hj0 : j = 0
            · subst hj0
              refine ⟨S4, pR' ++ [some tL], hext4, by omega, by simp [hpR'_len], ?_⟩
              intro t ht
              have ht0 : t = 0 := by omega
              subst ht0
              have hnil : pR' = [] := List.eq_nil_of_length_eq_zero hpR'_len
              subst hnil
              refine ⟨tL, rfl, hext14.lt htL_lt, by rw [hext14.2 tL htL_lt]; omega, ?_⟩
              rw [hext14.supp_eq htL_lt, htL_sup]; simp [xsL]
            · obtain ⟨wR, hwR_eq, hwR_lt, hwR_lev, hwR_sup⟩ := (hpR_spec j (by omega)).2 (by omega)
              have htL_lt4 : tL < 2 * n + S4.gs.length := hext14.lt htL_lt
              have hwR_lt4 : wR < 2 * n + S4.gs.length := hext24.lt hwR_lt
              have htL_lev4 : S4.lev tL < h := by rw [hext14.2 tL htL_lt]; omega
              have hwR_lev4 : S4.lev wR < h := by
                rw [hext24.2 wR hwR_lt]; omega
              let S5 := S4.addOr tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4
              have hext5 : S4.Ext S5 := S4.addOr_ext tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4
              let nw := 2 * n + S4.gs.length
              refine ⟨S5, pR' ++ [some nw], hext4.trans hext5, by simp [S5, CState.addOr]; omega,
                by simp [hpR'_len], ?_⟩
              intro t ht
              by_cases hlt : t < j
              · have hget : (pR' ++ [some nw])[t]'(by simp [hpR'_len]; omega) = pR'[t]'(by omega) :=
                  List.getElem_append_left (by omega)
                rw [hget]
                obtain ⟨wt, hwt1, hwt2, hwt3, hwt4⟩ := hpR'_spec t hlt
                exact ⟨wt, hwt1, hext5.lt hwt2, by rw [hext5.2 wt hwt2]; exact hwt3,
                  by rw [hext5.supp_eq hwt2]; exact hwt4⟩
              · have hteq : t = j := by omega
                subst t
                have hget : (pR' ++ [some nw])[j]'(by simp [hpR'_len]) = some nw := by
                  rw [List.getElem_append_right (by omega)]; simp [hpR'_len]
                rw [hget]
                refine ⟨nw, rfl, by simp [nw, S5, CState.addOr], ?_, ?_⟩
                · dsimp only [nw, S5, CState.addOr]; simp only [ite_true]
                  rw [hext14.2 tL htL_lt, hext24.2 wR hwR_lt]; omega
                · rw [S4.addOr_supp tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4,
                    hext14.supp_eq htL_lt, htL_sup, hext24.supp_eq hwR_lt, hwR_sup,
                    listSupp_ext hext1 _ (fun w hw => (hxs w (List.mem_of_mem_drop (List.mem_of_mem_take hw))).1),
                    ← listSupp_append]
                  congr 1; exact (List.take_add (l := xs) (i := m1) (j := j)).symm
        obtain ⟨S4, pR', hext4, hlen4, hpR'_len, hpR'_spec⟩ := hmergeR xsR.length (le_refl _)
        have hext14 : S1.Ext S4 := hext2.trans (hext3.trans hext4)
        refine ⟨S4, pL ++ pR', tot, hext1.trans hext14, ?_, by simp [hpL_len, hpR'_len, hm1_len, hm2_len]; omega,
          hext4.lt (by simp [tot, S3, CState.addOr]), ?_, by rw [hext4.supp_eq (by simp [tot, S3, CState.addOr])]; exact htot_sup, ?_⟩
        · have hs3 : S3.gs.length = S2.gs.length + 1 := by simp [S3, CState.addOr]
          omega
        · rw [hext4.2 tot (by simp [tot, S3, CState.addOr])]
          dsimp only [tot, S3, CState.addOr]; simp only [ite_true]
          rw [hext2.2 tL htL_lt]; omega
        · intro i hi
          by_cases hil : i < m1
          · have hget : (pL ++ pR')[i]'(by simp [hpL_len, hpR'_len, hm1_len, hm2_len]; omega) =
                pL[i]'(by omega) := List.getElem_append_left (by omega)
            rw [hget]
            refine ⟨(hpL_spec i (by omega)).1, fun hpos => ?_⟩
            obtain ⟨w, hw1, hw2, hw3, hw4⟩ := (hpL_spec i (by omega)).2 hpos
            refine ⟨w, hw1, hext14.lt hw2, by rw [hext14.2 w hw2]; omega, ?_⟩
            rw [hext14.supp_eq hw2, hw4]
            have : xsL.take i = xs.take i := by dsimp only [xsL]; rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [this]
          · have hget : (pL ++ pR')[i]'(by simp [hpL_len, hpR'_len, hm1_len, hm2_len]; omega) =
                pR'[i - m1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]; simp [hpL_len, hm1_len]
            rw [hget]
            refine ⟨fun h => by omega, fun _ => ?_⟩
            obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hpR'_spec (i - m1) (by omega)
            refine ⟨w, hw1, hw2, hw3, ?_⟩
            rw [hw4, show m1 + (i - m1) = i by omega]

def itemNegSupp (n : ℕ) (items : List (Fin n)) : Finset (Fin (2 * n)) :=
  items.foldr (fun j acc => insert (⟨2 * j.val, by omega⟩ : Fin (2 * n)) acc) ∅

lemma itemNegSupp_append (n : ℕ) (xs ys : List (Fin n)) :
    itemNegSupp n (xs ++ ys) = itemNegSupp n xs ∪ itemNegSupp n ys := by
  induction xs with
  | nil => simp [itemNegSupp]
  | cons a t ih =>
    simp only [List.cons_append, itemNegSupp, List.foldr_cons]
    change insert _ (itemNegSupp n (t ++ ys)) = insert _ (itemNegSupp n t) ∪ itemNegSupp n ys
    rw [ih, Finset.insert_union]

lemma listSupp_map_neg {n h : ℕ} (S : CState n h) (items : List (Fin n)) :
    listSupp S (items.map (fun j : Fin n => 2 * j.val)) = itemNegSupp n items := by
  induction items with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, listSupp, List.foldr_cons, itemNegSupp]
    rw [supp_lt n ⟨S.gs, 0⟩ (2 * a.val) (by omega)]
    change {⟨2 * a.val, _⟩} ∪ listSupp S (t.map (fun j : Fin n => 2 * j.val)) =
      insert ⟨2 * a.val, _⟩ (itemNegSupp n t)
    rw [ih, Finset.singleton_union]

lemma chainSlack_exists (n h : ℕ) :
    ∀ (k : ℕ) (S : CState n h) (items : List (Fin n)),
      1 ≤ items.length → items.length ≤ 2 ^ k → k + 1 ≤ h →
      ∃ (S' : CState n h) (outs : List ℕ) (tot : ℕ),
        S.Ext S' ∧
        S'.gs.length ≤ S.gs.length + 6 * (items.length - 1) ∧
        ∃ (_holen : outs.length = items.length),
        tot < 2 * n + S'.gs.length ∧
        S'.lev tot ≤ k ∧
        supp n ⟨S'.gs, 0⟩ tot = itemNegSupp n items ∧
        (∀ i (hi : i < items.length),
          outs[i]'(by omega) < 2 * n + S'.gs.length ∧
          S'.lev (outs[i]'(by omega)) ≤ k + 1 ∧
          supp n ⟨S'.gs, 0⟩ (outs[i]'(by omega)) =
            insert (⟨2 * (items[i]'hi).val + 1, by omega⟩ : Fin (2 * n)) (itemNegSupp n (items.take i))) := by
  intro k
  induction k with
  | zero =>
    intro S items hne hlen _
    rcases items with _ | ⟨j0, _ | ⟨j1, rest⟩⟩
    · simp at hne
    · refine ⟨S, [2 * j0.val + 1], 2 * j0.val, CState.Ext.refl S, by simp, rfl, by omega,
        by rw [S.lev0 _ (by omega)],
        by rw [supp_lt n ⟨S.gs, 0⟩ _ (by omega)]; simp [itemNegSupp], ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      refine ⟨by simp; omega, by rw [List.getElem_cons_zero, S.lev0 _ (by omega)]; omega, ?_⟩
      simp only [List.getElem_cons_zero, List.take_zero]
      rw [supp_lt n ⟨S.gs, 0⟩ _ (by omega)]
      simp [itemNegSupp]
    · simp at hlen
  | succ k ih =>
    intro S items hne hlen hkh
    by_cases hle : items.length ≤ 2 ^ k
    · obtain ⟨S', outs, tot, hext, hlen', holen, htot_lt, htot_lev, htot_sup, hout_spec⟩ :=
        ih S items hne hle (by omega)
      refine ⟨S', outs, tot, hext, hlen', holen, htot_lt, by omega, htot_sup, ?_⟩
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hout_spec i hi
      exact ⟨h1, by omega, h3⟩
    · let m1 := 2 ^ k
      let itL := items.take m1
      let itR := items.drop m1
      have hm1_len : itL.length = m1 := List.length_take_of_le (by omega)
      have hm2_len : itR.length = items.length - m1 := List.length_drop
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hm1_pos : 1 ≤ itL.length := by rw [hm1_len]; exact Nat.one_le_pow _ _ (by omega)
      have hm2_pos : 1 ≤ itR.length := by omega
      have hm2_le : itR.length ≤ 2 ^ k := by omega
      let xsL := itL.map (fun j : Fin n => 2 * j.val)
      have hxsL_in : ∀ w ∈ xsL, w < 2 * n + S.gs.length ∧ S.lev w ≤ 0 := by
        intro w hw; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        exact ⟨by omega, by rw [S.lev0 _ (by omega)]⟩
      obtain ⟨S1, pL, tL, hext1, hlen1, hpL_len, htL_lt, htL_lev, htL_sup, hpL_spec⟩ :=
        prefScan_exists n h k false S 0 xsL (by simp [xsL]; exact hm1_pos) (by simp [xsL]; omega)
          (by simp only [Bool.false_eq_true, ite_false]; omega) hxsL_in
      simp only [Bool.false_eq_true, ite_false] at hlen1 hpL_spec
      have htL_sup' : supp n ⟨S1.gs, 0⟩ tL = itemNegSupp n itL := by
        rw [htL_sup, listSupp_map_neg]
      have hbuildL : ∀ (j : ℕ) (hj : j ≤ itL.length),
          ∃ (S2 : CState n h) (outsL : List ℕ),
            S1.Ext S2 ∧
            S2.gs.length ≤ S1.gs.length + (j - 1) ∧
            ∃ (_houtL_len : outsL.length = j),
            (∀ t (ht : t < j), outsL[t]'(by omega) < 2 * n + S2.gs.length ∧
              S2.lev (outsL[t]'(by omega)) ≤ k + 2 ∧
              supp n ⟨S2.gs, 0⟩ (outsL[t]'(by omega)) =
                insert (⟨2 * (itL[t]'(by omega)).val + 1, by omega⟩ : Fin (2 * n)) (itemNegSupp n (itL.take t))) := by
        intro j
        induction j with
        | zero => intro _; exact ⟨S1, [], CState.Ext.refl S1, by omega, rfl, fun t ht => by omega⟩
        | succ j ihj =>
          intro hj
          obtain ⟨S2, outsL, hext2, hlen2, hout_len, hout_spec⟩ := ihj (by omega)
          by_cases hj0 : j = 0
          · subst hj0
            let w0 := 2 * (itL[0]'(by omega)).val + 1
            refine ⟨S2, outsL ++ [w0], hext2, by omega, by simp [hout_len], ?_⟩
            intro t ht
            have ht0 : t = 0 := by omega
            subst ht0
            have hnil : outsL = [] := List.eq_nil_of_length_eq_zero hout_len
            subst hnil
            refine ⟨by simp [w0]; omega, by simp [w0]; rw [S2.lev0 _ (by omega)]; omega, ?_⟩
            simp only [List.nil_append, List.getElem_singleton, List.take_zero]
            rw [supp_lt n ⟨S2.gs, 0⟩ w0 (by omega)]; simp [w0, itemNegSupp]
          · obtain ⟨wP, hwP_eq, hwP_lt, hwP_lev, hwP_sup⟩ := (hpL_spec j (by simp [xsL]; omega)).2 (by omega)
            let wpos := 2 * (itL[j]'(by omega)).val + 1
            have hwP_lt2 : wP < 2 * n + S2.gs.length := hext2.lt hwP_lt
            have hwpos_lt2 : wpos < 2 * n + S2.gs.length := by omega
            have hwP_lev2 : S2.lev wP < h := by rw [hext2.2 wP hwP_lt]; omega
            have hwpos_lev2 : S2.lev wpos < h := by rw [S2.lev0 _ (by omega)]; omega
            let S3 := S2.addOr wP wpos hwP_lt2 hwpos_lt2 hwP_lev2 hwpos_lev2
            have hext3 : S2.Ext S3 := S2.addOr_ext wP wpos hwP_lt2 hwpos_lt2 hwP_lev2 hwpos_lev2
            let nw := 2 * n + S2.gs.length
            refine ⟨S3, outsL ++ [nw], hext2.trans hext3, by simp [S3, CState.addOr]; omega,
              by simp [hout_len], ?_⟩
            intro t ht
            by_cases hlt : t < j
            · have hget : (outsL ++ [nw])[t]'(by simp [hout_len]; omega) = outsL[t]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [hget]
              obtain ⟨h1, h2, h3⟩ := hout_spec t hlt
              exact ⟨hext3.lt h1, by rw [hext3.2 _ h1]; exact h2, by rw [hext3.supp_eq h1]; exact h3⟩
            · have hteq : t = j := by omega
              subst t
              have hget : (outsL ++ [nw])[j]'(by simp [hout_len]) = nw := by
                rw [List.getElem_append_right (by omega)]; simp [hout_len]
              rw [hget]
              refine ⟨by simp [nw, S3, CState.addOr], ?_, ?_⟩
              · dsimp only [nw, S3, CState.addOr]; simp only [ite_true]
                rw [hext2.2 wP hwP_lt, S2.lev0 _ (by omega)]; omega
              · rw [S2.addOr_supp wP wpos hwP_lt2 hwpos_lt2 hwP_lev2 hwpos_lev2,
                  hext2.supp_eq hwP_lt, hwP_sup, supp_lt n ⟨S2.gs, 0⟩ wpos (by omega)]
                have htk : xsL.take j = (itL.take j).map (fun x : Fin n => 2 * x.val) := by
                  simp [xsL, List.map_take]
                rw [htk, listSupp_map_neg, Finset.union_comm, Finset.singleton_union]
      obtain ⟨S2, outsL, hext2, hlen2, houtL_len, houtL_spec⟩ := hbuildL itL.length (le_refl _)
      obtain ⟨S3, outsR, tR, hext3, hlen3, houtR_len, htR_lt, htR_lev, htR_sup, houtR_spec⟩ :=
        ih S2 itR hm2_pos hm2_le (by omega)
      have hext13 : S1.Ext S3 := hext2.trans hext3
      have htL_lt3 : tL < 2 * n + S3.gs.length := hext13.lt htL_lt
      have htL_lev3 : S3.lev tL < h := by rw [hext13.2 tL htL_lt]; omega
      have htR_lev3 : S3.lev tR < h := by omega
      let S4 := S3.addOr tL tR htL_lt3 htR_lt htL_lev3 htR_lev3
      have hext4 : S3.Ext S4 := S3.addOr_ext tL tR htL_lt3 htR_lt htL_lev3 htR_lev3
      let tot := 2 * n + S3.gs.length
      have htot_sup : supp n ⟨S4.gs, 0⟩ tot = itemNegSupp n items := by
        rw [S3.addOr_supp tL tR htL_lt3 htR_lt htL_lev3 htR_lev3,
          hext13.supp_eq htL_lt, htL_sup', htR_sup, ← itemNegSupp_append, List.take_append_drop]
      have hbuildR : ∀ (j : ℕ) (hj : j ≤ itR.length),
          ∃ (S5 : CState n h) (outsR' : List ℕ),
            S4.Ext S5 ∧
            S5.gs.length ≤ S4.gs.length + j ∧
            ∃ (_houtR_len : outsR'.length = j),
            (∀ t (ht : t < j), outsR'[t]'(by omega) < 2 * n + S5.gs.length ∧
              S5.lev (outsR'[t]'(by omega)) ≤ k + 2 ∧
              supp n ⟨S5.gs, 0⟩ (outsR'[t]'(by omega)) =
                insert (⟨2 * (items[m1 + t]'(by omega)).val + 1, by omega⟩ : Fin (2 * n))
                  (itemNegSupp n (items.take (m1 + t)))) := by
        intro j
        induction j with
        | zero => intro _; exact ⟨S4, [], CState.Ext.refl S4, by omega, rfl, fun t ht => by omega⟩
        | succ j ihj =>
          intro hj
          obtain ⟨S5, outsR', hext5, hlen5, hout_len, hout_spec⟩ := ihj (by omega)
          have hext35 : S3.Ext S5 := hext4.trans hext5
          have hext15 : S1.Ext S5 := hext13.trans hext35
          obtain ⟨hR_lt, hR_lev, hR_sup⟩ := houtR_spec j (by omega)
          let wR := outsR[j]'(by omega)
          have htL_lt5 : tL < 2 * n + S5.gs.length := hext15.lt htL_lt
          have hwR_lt5 : wR < 2 * n + S5.gs.length := hext35.lt hR_lt
          have htL_lev5 : S5.lev tL < h := by rw [hext15.2 tL htL_lt]; omega
          have hwR_lev5 : S5.lev wR < h := by rw [hext35.2 wR hR_lt]; dsimp only [wR]; omega
          let S6 := S5.addOr tL wR htL_lt5 hwR_lt5 htL_lev5 hwR_lev5
          have hext6 : S5.Ext S6 := S5.addOr_ext tL wR htL_lt5 hwR_lt5 htL_lev5 hwR_lev5
          let nw := 2 * n + S5.gs.length
          refine ⟨S6, outsR' ++ [nw], hext5.trans hext6, by simp [S6, CState.addOr]; omega,
            by simp [hout_len], ?_⟩
          intro t ht
          by_cases hlt : t < j
          · have hget : (outsR' ++ [nw])[t]'(by simp [hout_len]; omega) = outsR'[t]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hget]
            obtain ⟨h1, h2, h3⟩ := hout_spec t hlt
            exact ⟨hext6.lt h1, by rw [hext6.2 _ h1]; exact h2, by rw [hext6.supp_eq h1]; exact h3⟩
          · have hteq : t = j := by omega
            subst t
            have hget : (outsR' ++ [nw])[j]'(by simp [hout_len]) = nw := by
              rw [List.getElem_append_right (by omega)]; simp [hout_len]
            rw [hget]
            refine ⟨by simp [nw, S6, CState.addOr], ?_, ?_⟩
            · dsimp only [nw, S6, CState.addOr]; simp only [ite_true]
              rw [hext15.2 tL htL_lt, hext35.2 wR hR_lt]; dsimp only [wR]; omega
            · rw [S5.addOr_supp tL wR htL_lt5 hwR_lt5 htL_lev5 hwR_lev5,
                hext15.supp_eq htL_lt, htL_sup', hext35.supp_eq hR_lt, hR_sup]
              have hget_it : itR[j]'(by omega) = items[m1 + j]'(by omega) := by simp [itR]
              simp only [hget_it]; rw [Finset.union_insert, ← itemNegSupp_append]
              congr 1; exact congrArg (itemNegSupp n) (List.take_add (l := items) (i := m1) (j := j)).symm
      obtain ⟨S5, outsR', hext5, hlen5, houtR'_len, houtR'_spec⟩ := hbuildR itR.length (le_refl _)
      have hext25 : S2.Ext S5 := hext3.trans (hext4.trans hext5)
      refine ⟨S5, outsL ++ outsR', tot, hext1.trans (hext2.trans hext25), ?_,
        by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega,
        hext5.lt (by simp [tot, S4, CState.addOr]), ?_,
        by rw [hext5.supp_eq (by simp [tot, S4, CState.addOr])]; exact htot_sup, ?_⟩
      · have hs4 : S4.gs.length = S3.gs.length + 1 := by simp [S4, CState.addOr]
        simp only [xsL, List.length_map] at hlen1
        omega
      · rw [hext5.2 tot (by simp [tot, S4, CState.addOr])]
        dsimp only [tot, S4, CState.addOr]; simp only [ite_true]
        rw [hext13.2 tL htL_lt]; omega
      · intro i hi
        by_cases hil : i < m1
        · have hget : (outsL ++ outsR')[i]'(by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega) =
              outsL[i]'(by omega) := List.getElem_append_left (by omega)
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := houtL_spec i (by omega)
          refine ⟨hext25.lt h1, by rw [hext25.2 _ h1]; exact h2, ?_⟩
          rw [hext25.supp_eq h1, h3]
          have htk : itL.take i = items.take i := by dsimp only [itL]; rw [List.take_take, Nat.min_eq_left (by omega)]
          have hgi : itL[i]'(by omega) = items[i]'hi := by simp [itL]
          simp only [htk, hgi]
        · have hget : (outsL ++ outsR')[i]'(by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega) =
              outsR'[i - m1]'(by omega) := by
            rw [List.getElem_append_right (by omega)]; simp [houtL_len, hm1_len]
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := houtR'_spec (i - m1) (by omega)
          refine ⟨h1, h2, ?_⟩
          rw [h3]
          have : m1 + (i - m1) = i := by omega
          simp only [this]

lemma chainExact_exists (n h : ℕ) :
    ∀ (r : ℕ) (S : CState n h) (items : List (Fin n)),
      1 ≤ items.length → items.length ≤ 2 ^ r → r ≤ h →
      ∃ (S' : CState n h) (outs : List ℕ) (tot : ℕ),
        S.Ext S' ∧
        S'.gs.length ≤ S.gs.length + 8 * (items.length - 1) ∧
        ∃ (_holen : outs.length = items.length),
        tot < 2 * n + S'.gs.length ∧
        S'.lev tot ≤ r ∧
        supp n ⟨S'.gs, 0⟩ tot = itemNegSupp n items ∧
        (∀ i (hi : i < items.length),
          outs[i]'(by omega) < 2 * n + S'.gs.length ∧
          S'.lev (outs[i]'(by omega)) ≤ r ∧
          supp n ⟨S'.gs, 0⟩ (outs[i]'(by omega)) =
            insert (⟨2 * (items[i]'hi).val + 1, by omega⟩ : Fin (2 * n)) (itemNegSupp n (items.take i))) := by
  intro r
  induction r with
  | zero =>
    intro S items hne hlen _
    rcases items with _ | ⟨j0, _ | ⟨j1, rest⟩⟩
    · simp at hne
    · refine ⟨S, [2 * j0.val + 1], 2 * j0.val, CState.Ext.refl S, by simp, rfl, by omega,
        by rw [S.lev0 _ (by omega)],
        by rw [supp_lt n ⟨S.gs, 0⟩ _ (by omega)]; simp [itemNegSupp], ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      refine ⟨by simp; omega, by rw [List.getElem_cons_zero, S.lev0 _ (by omega)], ?_⟩
      simp only [List.getElem_cons_zero, List.take_zero]
      rw [supp_lt n ⟨S.gs, 0⟩ _ (by omega)]
      simp [itemNegSupp]
    · simp at hlen
  | succ r ih =>
    intro S items hne hlen hrh
    by_cases hle : items.length ≤ 2 ^ r
    · obtain ⟨S', outs, tot, hext, hlen', holen, htot_lt, htot_lev, htot_sup, hout_spec⟩ :=
        ih S items hne hle (by omega)
      refine ⟨S', outs, tot, hext, hlen', holen, htot_lt, by omega, htot_sup, ?_⟩
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hout_spec i hi
      exact ⟨h1, by omega, h3⟩
    · let m1 := 2 ^ r
      let itL := items.take m1
      let itR := items.drop m1
      have hm1_len : itL.length = m1 := List.length_take_of_le (by omega)
      have hm2_len : itR.length = items.length - m1 := List.length_drop
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
      have hm1_pos : 1 ≤ itL.length := by rw [hm1_len]; exact Nat.one_le_pow _ _ (by omega)
      have hm2_pos : 1 ≤ itR.length := by omega
      have hm2_le : itR.length ≤ 2 ^ r := by omega
      obtain ⟨S1, outsL, tL, hext1, hlen1, houtL_len, htL_lt, htL_lev, htL_sup, houtL_spec⟩ :=
        chainSlack_exists n h r S itL hm1_pos (by omega) hrh
      obtain ⟨S2, outsR, tR, hext2, hlen2, houtR_len, htR_lt, htR_lev, htR_sup, houtR_spec⟩ :=
        ih S1 itR hm2_pos hm2_le (by omega)
      have htL_lt2 : tL < 2 * n + S2.gs.length := hext2.lt htL_lt
      have htL_lev2 : S2.lev tL < h := by rw [hext2.2 tL htL_lt]; omega
      have htR_lev2 : S2.lev tR < h := by omega
      let S3 := S2.addOr tL tR htL_lt2 htR_lt htL_lev2 htR_lev2
      have hext3 : S2.Ext S3 := S2.addOr_ext tL tR htL_lt2 htR_lt htL_lev2 htR_lev2
      let tot := 2 * n + S2.gs.length
      have htot_sup : supp n ⟨S3.gs, 0⟩ tot = itemNegSupp n items := by
        rw [S2.addOr_supp tL tR htL_lt2 htR_lt htL_lev2 htR_lev2,
          hext2.supp_eq htL_lt, htL_sup, htR_sup, ← itemNegSupp_append, List.take_append_drop]
      have hbuildR : ∀ (j : ℕ) (hj : j ≤ itR.length),
          ∃ (S4 : CState n h) (outsR' : List ℕ),
            S3.Ext S4 ∧
            S4.gs.length ≤ S3.gs.length + j ∧
            ∃ (_houtR_len : outsR'.length = j),
            (∀ t (ht : t < j), outsR'[t]'(by omega) < 2 * n + S4.gs.length ∧
              S4.lev (outsR'[t]'(by omega)) ≤ r + 1 ∧
              supp n ⟨S4.gs, 0⟩ (outsR'[t]'(by omega)) =
                insert (⟨2 * (items[m1 + t]'(by omega)).val + 1, by omega⟩ : Fin (2 * n))
                  (itemNegSupp n (items.take (m1 + t)))) := by
        intro j
        induction j with
        | zero => intro _; exact ⟨S3, [], CState.Ext.refl S3, by omega, rfl, fun t ht => by omega⟩
        | succ j ihj =>
          intro hj
          obtain ⟨S4, outsR', hext4, hlen4, hout_len, hout_spec⟩ := ihj (by omega)
          have hext24 : S2.Ext S4 := hext3.trans hext4
          have hext14 : S1.Ext S4 := hext2.trans hext24
          obtain ⟨hR_lt, hR_lev, hR_sup⟩ := houtR_spec j (by omega)
          let wR := outsR[j]'(by omega)
          have htL_lt4 : tL < 2 * n + S4.gs.length := hext14.lt htL_lt
          have hwR_lt4 : wR < 2 * n + S4.gs.length := hext24.lt hR_lt
          have htL_lev4 : S4.lev tL < h := by rw [hext14.2 tL htL_lt]; omega
          have hwR_lev4 : S4.lev wR < h := by rw [hext24.2 wR hR_lt]; dsimp only [wR]; omega
          let S5 := S4.addOr tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4
          have hext5 : S4.Ext S5 := S4.addOr_ext tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4
          let nw := 2 * n + S4.gs.length
          refine ⟨S5, outsR' ++ [nw], hext4.trans hext5, by simp [S5, CState.addOr]; omega,
            by simp [hout_len], ?_⟩
          intro t ht
          by_cases hlt : t < j
          · have hget : (outsR' ++ [nw])[t]'(by simp [hout_len]; omega) = outsR'[t]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hget]
            obtain ⟨h1, h2, h3⟩ := hout_spec t hlt
            exact ⟨hext5.lt h1, by rw [hext5.2 _ h1]; exact h2, by rw [hext5.supp_eq h1]; exact h3⟩
          · have hteq : t = j := by omega
            subst t
            have hget : (outsR' ++ [nw])[j]'(by simp [hout_len]) = nw := by
              rw [List.getElem_append_right (by omega)]; simp [hout_len]
            rw [hget]
            refine ⟨by simp [nw, S5, CState.addOr], ?_, ?_⟩
            · dsimp only [nw, S5, CState.addOr]; simp only [ite_true]
              rw [hext14.2 tL htL_lt, hext24.2 wR hR_lt]; dsimp only [wR]; omega
            · rw [S4.addOr_supp tL wR htL_lt4 hwR_lt4 htL_lev4 hwR_lev4,
                hext14.supp_eq htL_lt, htL_sup, hext24.supp_eq hR_lt, hR_sup]
              have hget_it : itR[j]'(by omega) = items[m1 + j]'(by omega) := by simp [itR]
              simp only [hget_it]; rw [Finset.union_insert, ← itemNegSupp_append]
              congr 1; exact congrArg (itemNegSupp n) (List.take_add (l := items) (i := m1) (j := j)).symm
      obtain ⟨S4, outsR', hext4, hlen4, houtR'_len, houtR'_spec⟩ := hbuildR itR.length (le_refl _)
      have hext14 : S1.Ext S4 := hext2.trans (hext3.trans hext4)
      refine ⟨S4, outsL ++ outsR', tot, hext1.trans hext14, ?_,
        by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega,
        hext4.lt (by simp [tot, S3, CState.addOr]), ?_,
        by rw [hext4.supp_eq (by simp [tot, S3, CState.addOr])]; exact htot_sup, ?_⟩
      · have hs3 : S3.gs.length = S2.gs.length + 1 := by simp [S3, CState.addOr]
        omega
      · rw [hext4.2 tot (by simp [tot, S3, CState.addOr])]
        dsimp only [tot, S3, CState.addOr]; simp only [ite_true]
        rw [hext2.2 tL htL_lt]; omega
      · intro i hi
        by_cases hil : i < m1
        · have hget : (outsL ++ outsR')[i]'(by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega) =
              outsL[i]'(by omega) := List.getElem_append_left (by omega)
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := houtL_spec i (by omega)
          refine ⟨hext14.lt h1, by rw [hext14.2 _ h1]; exact h2, ?_⟩
          rw [hext14.supp_eq h1, h3]
          have htk : itL.take i = items.take i := by dsimp only [itL]; rw [List.take_take, Nat.min_eq_left (by omega)]
          have hgi : itL[i]'(by omega) = items[i]'hi := by simp [itL]
          simp only [htk, hgi]
        · have hget : (outsL ++ outsR')[i]'(by simp [houtL_len, houtR'_len, hm1_len, hm2_len]; omega) =
              outsR'[i - m1]'(by omega) := by
            rw [List.getElem_append_right (by omega)]; simp [houtL_len, hm1_len]
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := houtR'_spec (i - m1) (by omega)
          refine ⟨h1, h2, ?_⟩
          rw [h3]
          have : m1 + (i - m1) = i := by omega
          simp only [this]

lemma dyadicTree_exists (n h r : ℕ) :
    ∀ (s : ℕ) (S : CState n h) (arr : ℕ → Option ℕ) (sup : ℕ → Finset (Fin (2 * n))),
      r + s ≤ h →
      (∀ a < 2 ^ s, (∀ w, arr a = some w → w < 2 * n + S.gs.length ∧ S.lev w ≤ r) ∧
        optSupp S (arr a) = sup a) →
      ∃ (S' : CState n h) (node : ℕ → ℕ → Option ℕ),
        S.Ext S' ∧
        S'.gs.length ≤ S.gs.length + 2 ^ s ∧
        (∀ p < s, ∀ a < 2 ^ (s - p),
          (∀ w, node p a = some w → w < 2 * n + S'.gs.length ∧ S'.lev w ≤ r + p) ∧
          optSupp S' (node p a) = (Finset.Ico (a * 2 ^ p) ((a + 1) * 2 ^ p)).biUnion sup) := by
  intro s S arr sup hrs harr
  have hbuild : ∀ (p : ℕ) (hp : p ≤ s),
      ∃ (S' : CState n h) (node : ℕ → ℕ → Option ℕ),
        S.Ext S' ∧
        S'.gs.length ≤ S.gs.length + (2 ^ s - 2 ^ (s - p)) ∧
        (∀ q ≤ p, q < s → ∀ a < 2 ^ (s - q),
          (∀ w, node q a = some w → w < 2 * n + S'.gs.length ∧ S'.lev w ≤ r + q) ∧
          optSupp S' (node q a) = (Finset.Ico (a * 2 ^ q) ((a + 1) * 2 ^ q)).biUnion sup) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨S, fun _ a => arr a, CState.Ext.refl S, by simp, ?_⟩
      intro q hq hqs a ha
      have hq0 : q = 0 := by omega
      subst hq0
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_zero] at ha ⊢
      refine ⟨(harr a ha).1, ?_⟩
      rw [(harr a ha).2]
      have : Finset.Ico a (a + 1) = {a} := by ext x; simp
      rw [this, Finset.singleton_biUnion]
    | succ p ihp =>
      intro hp
      obtain ⟨S1, node1, hext1, hlen1, hspec1⟩ := ihp (by omega)
      by_cases hps : p + 1 < s
      · have hrow : ∀ (m : ℕ) (hm : m ≤ 2 ^ (s - (p + 1))),
            ∃ (S2 : CState n h) (row : ℕ → Option ℕ),
              S1.Ext S2 ∧
              S2.gs.length ≤ S1.gs.length + m ∧
              (∀ a < m,
                (∀ w, row a = some w → w < 2 * n + S2.gs.length ∧ S2.lev w ≤ r + (p + 1)) ∧
                optSupp S2 (row a) = (Finset.Ico (a * 2 ^ (p + 1)) ((a + 1) * 2 ^ (p + 1))).biUnion sup) := by
          intro m
          induction m with
          | zero => intro _; exact ⟨S1, fun _ => none, CState.Ext.refl S1, by omega, fun a ha => by omega⟩
          | succ m ihm =>
            intro hm
            obtain ⟨S2, row, hext2, hlen2, hrow_spec⟩ := ihm (by omega)
            have hpow_sp : 2 ^ (s - p) = 2 * 2 ^ (s - (p + 1)) := by
              calc 2 ^ (s - p) = 2 ^ ((s - (p + 1)) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (s - (p + 1)) := by rw [pow_succ]; ring
            have h2m0 : 2 * m < 2 ^ (s - p) := by omega
            have h2m1 : 2 * m + 1 < 2 ^ (s - p) := by omega
            have hn0 := hspec1 p (le_refl p) (by omega) (2 * m) h2m0
            have hn1 := hspec1 p (le_refl p) (by omega) (2 * m + 1) h2m1
            obtain ⟨S3, o, hext3, hlen3, ho_spec, ho_sup⟩ :=
              orOpt_exists S2 (node1 p (2 * m)) (node1 p (2 * m + 1)) (r + p) (r + p)
                (fun w hw => ⟨hext2.lt (hn0.1 w hw).1, by rw [hext2.2 w (hn0.1 w hw).1]; exact (hn0.1 w hw).2⟩)
                (fun w hw => ⟨hext2.lt (hn1.1 w hw).1, by rw [hext2.2 w (hn1.1 w hw).1]; exact (hn1.1 w hw).2⟩)
                (by omega)
            refine ⟨S3, fun a => if a = m then o else row a, hext2.trans hext3, by omega, ?_⟩
            intro a ha
            by_cases ham : a = m
            · subst a; simp only [ite_true]
              refine ⟨fun w hw => ⟨(ho_spec w hw).1, by have := (ho_spec w hw).2; omega⟩, ?_⟩
              rw [ho_sup]
              have hs0 : optSupp S2 (node1 p (2 * m)) = optSupp S1 (node1 p (2 * m)) := by
                cases h : node1 p (2 * m) with
                | none => rfl
                | some w => exact hext2.supp_eq (hn0.1 w h).1
              have hs1 : optSupp S2 (node1 p (2 * m + 1)) = optSupp S1 (node1 p (2 * m + 1)) := by
                cases h : node1 p (2 * m + 1) with
                | none => rfl
                | some w => exact hext2.supp_eq (hn1.1 w h).1
              rw [hs0, hs1, hn0.2, hn1.2, ← Finset.union_biUnion]
              congr 1; ext x
              have hpow_p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
              simp only [Finset.mem_union, Finset.mem_Ico]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by nlinarith, by nlinarith⟩
              · rintro ⟨h1, h2⟩
                by_cases hlt : x < (2 * m + 1) * 2 ^ p
                · left; exact ⟨by nlinarith, hlt⟩
                · right; exact ⟨by omega, by nlinarith⟩
            · simp only [ham, ite_false]
              have hr := hrow_spec a (by omega)
              refine ⟨fun w hw => ⟨hext3.lt (hr.1 w hw).1, by rw [hext3.2 w (hr.1 w hw).1]; exact (hr.1 w hw).2⟩, ?_⟩
              have hse : optSupp S3 (row a) = optSupp S2 (row a) := by
                cases h : row a with
                | none => rfl
                | some w => exact hext3.supp_eq (hr.1 w h).1
              rw [hse, hr.2]
        obtain ⟨S2, row, hext2, hlen2, hrow_spec⟩ := hrow (2 ^ (s - (p + 1))) (le_refl _)
        have hpow_sp : 2 ^ (s - p) = 2 * 2 ^ (s - (p + 1)) := by
          calc 2 ^ (s - p) = 2 ^ ((s - (p + 1)) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (s - (p + 1)) := by rw [pow_succ]; ring
        have hpow_le : 2 ^ (s - p) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        refine ⟨S2, fun q a => if q = p + 1 then row a else node1 q a, hext1.trans hext2, by omega, ?_⟩
        intro q hq hqs a ha
        by_cases hqp : q = p + 1
        · subst hqp; simp only [ite_true]; exact hrow_spec a ha
        · simp only [hqp, ite_false]
          have h1 := hspec1 q (by omega) hqs a ha
          refine ⟨fun w hw => ⟨hext2.lt (h1.1 w hw).1, by rw [hext2.2 w (h1.1 w hw).1]; exact (h1.1 w hw).2⟩, ?_⟩
          have hse : optSupp S2 (node1 q a) = optSupp S1 (node1 q a) := by
            cases h : node1 q a with
            | none => rfl
            | some w => exact hext2.supp_eq (h1.1 w h).1
          rw [hse, h1.2]
      · have hpow_le : 2 ^ (s - (p + 1)) ≤ 2 ^ (s - p) := Nat.pow_le_pow_right (by omega) (by omega)
        refine ⟨S1, node1, hext1, by omega, ?_⟩
        intro q hq hqs a ha
        exact hspec1 q (by omega) hqs a ha
  obtain ⟨S', node, hext, hlen, hspec⟩ := hbuild s (le_refl s)
  exact ⟨S', node, hext, hlen.trans (Nat.add_le_add_left (Nat.sub_le _ _) _), fun p hp a ha => hspec p (le_of_lt hp) hp a ha⟩

lemma dyadic_prefix_iff (s t x : ℕ) (ht : t < 2 ^ s) (hx : x < 2 ^ s) :
    x < t ↔ ∃ p < s, t.testBit p = true ∧ (t / 2 ^ p - 1) * 2 ^ p ≤ x ∧ x < (t / 2 ^ p) * 2 ^ p := by
  induction s generalizing t x with
  | zero => simp at ht; omega
  | succ s ih =>
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    have hts : t / 2 < 2 ^ s := by omega
    have hxs : x / 2 < 2 ^ s := by omega
    constructor
    · intro hlt
      by_cases hdiv : x / 2 < t / 2
      · obtain ⟨p, hps, hbit, hlo, hhi⟩ := (ih (t / 2) (x / 2) hts hxs).mp hdiv
        refine ⟨p + 1, by omega, ?_, ?_, ?_⟩
        · rw [Nat.testBit_succ]; exact hbit
        · have htd : t / 2 ^ (p + 1) = (t / 2) / 2 ^ p := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
          have hxm := Nat.div_add_mod x 2
          rw [htd, hp2]
          have : (t / 2 / 2 ^ p - 1) * (2 * 2 ^ p) = 2 * ((t / 2 / 2 ^ p - 1) * 2 ^ p) := by ring
          omega
        · have htd : t / 2 ^ (p + 1) = (t / 2) / 2 ^ p := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
          have hxm := Nat.div_add_mod x 2
          have hxm2 : x % 2 < 2 := Nat.mod_lt x (by omega)
          rw [htd, hp2]; nlinarith
      · have hdeq : x / 2 = t / 2 := by omega
        have hx0 : x % 2 = 0 := by omega
        have ht1 : t % 2 = 1 := by omega
        refine ⟨0, by omega, ?_, by simp; omega, by simp; omega⟩
        simp [Nat.testBit_zero, ht1]
    · rintro ⟨p, hps, hbit, hlo, hhi⟩
      have hle_t : (t / 2 ^ p) * 2 ^ p ≤ t := Nat.div_mul_le_self t (2 ^ p)
      omega

lemma dyadic_suffix_iff (s t x : ℕ) (ht : t < 2 ^ s) (hx : x < 2 ^ s) :
    t < x ↔ ∃ p < s, t.testBit p = false ∧ (t / 2 ^ p + 1) * 2 ^ p ≤ x ∧ x < (t / 2 ^ p + 2) * 2 ^ p := by
  induction s generalizing t x with
  | zero => simp at ht; omega
  | succ s ih =>
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
    have hts : t / 2 < 2 ^ s := by omega
    have hxs : x / 2 < 2 ^ s := by omega
    constructor
    · intro hlt
      by_cases hdiv : t / 2 < x / 2
      · obtain ⟨p, hps, hbit, hlo, hhi⟩ := (ih (t / 2) (x / 2) hts hxs).mp hdiv
        refine ⟨p + 1, by omega, ?_, ?_, ?_⟩
        · rw [Nat.testBit_succ]; exact hbit
        · have htd : t / 2 ^ (p + 1) = (t / 2) / 2 ^ p := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
          have hxm := Nat.div_add_mod x 2
          rw [htd, hp2]
          have : (t / 2 / 2 ^ p + 1) * (2 * 2 ^ p) = 2 * ((t / 2 / 2 ^ p + 1) * 2 ^ p) := by ring
          omega
        · have htd : t / 2 ^ (p + 1) = (t / 2) / 2 ^ p := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hp2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
          have hxm := Nat.div_add_mod x 2
          have hxm2 : x % 2 < 2 := Nat.mod_lt x (by omega)
          rw [htd, hp2]; nlinarith
      · have hdeq : x / 2 = t / 2 := by omega
        have ht0 : t % 2 = 0 := by omega
        have hx1 : x % 2 = 1 := by omega
        refine ⟨0, by omega, ?_, by simp; omega, by simp; omega⟩
        simp [Nat.testBit_zero, ht0]
    · rintro ⟨p, hps, hbit, hlo, hhi⟩
      have hlt_t : t < (t / 2 ^ p + 1) * 2 ^ p := by
        have := Nat.div_add_mod t (2 ^ p)
        have hmod : t % 2 ^ p < 2 ^ p := Nat.mod_lt t (Nat.pos_of_ne_zero (by positivity))
        nlinarith
      omega

lemma upper_1841 (n h r : ℕ) (hn3 : 3 ≤ n) (hh2 : 2 ≤ h) (hn1 : 2 ^ h ≤ n) (hn2 : n < 2 ^ (h + 1))
    (hr1 : 2 ^ r ≤ 2 ^ (h + 1) - n) :
    let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
      ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) =>
      ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn (fun k : Fin (2 * n) => decide (k = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))
    let shallow := fun (C : Circuit) (d : ℕ) =>
      ∃ level : ℕ → ℕ, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ d ∧
          ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)
    ∃ M C, M false = M true ∧ fits M ∧ makes M C ∧ shallow C h ∧
      C.size ≤ n * (h - r) + 16 * n := by
  have hrh : r ≤ h := by
    have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    by_contra hgt
    have : 2 ^ (h + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let B := 2 ^ r
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  let s := h - r
  have hrs : r + s = h := by omega
  have hBs : B * 2 ^ s = 2 ^ h := by dsimp only [B, s]; rw [← pow_add, hrs]
  let q := (n + B - 1) / B
  have hq_le : q ≤ 2 ^ (s + 1) - 1 := by
    have h1 : n + B ≤ 2 ^ (h + 1) := by omega
    have h2 : 2 ^ (h + 1) = 2 ^ (s + 1) * B := by
      have : h + 1 = (s + 1) + r := by omega
      rw [this, pow_add]
    have h3 : n + B - 1 < 2 ^ (s + 1) * B := by omega
    have h4 : (n + B - 1) / B < 2 ^ (s + 1) := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h3)
    omega
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : B ≤ n + B - 1 := by omega
    exact Nat.div_pos this hB_pos
  have hq_cover : ∀ i : Fin n, i.val / B < q := by
    intro i
    dsimp only [q]
    have h1 : i.val / B < (n + B - 1) / B + 1 := by
      have : i.val ≤ n + B - 1 := by omega
      have := Nat.div_le_div_right (c := B) this
      omega
    have h2 : i.val / B * B ≤ i.val := Nat.div_mul_le_self i.val B
    have h3 : B * q + (n + B - 1) % B = n + B - 1 := Nat.div_add_mod _ _
    have h4 : (n + B - 1) % B < B := Nat.mod_lt _ hB_pos
    by_contra hge
    have h5 : q ≤ i.val / B := by omega
    have h6 : q * B ≤ i.val / B * B := Nat.mul_le_mul_right B h5
    have h6' : B * q ≤ i.val := by rw [mul_comm]; exact le_trans h6 h2
    have hi_lt : i.val < n := i.isLt
    omega
  let blkItems : ℕ → List (Fin n) := fun t =>
    (List.range (min B (n - t * B))).pmap (fun k hk => (⟨t * B + k, by
      have : k < min B (n - t * B) := List.mem_range.mp hk
      omega⟩ : Fin n)) (fun _ h => h)
  have hblk_len : ∀ t < q, (blkItems t).length = min B (n - t * B) := by
    intro t _; simp [blkItems]
  have hblk_pos : ∀ t < q, 1 ≤ (blkItems t).length := by
    intro t ht
    rw [hblk_len t ht]
    have h1 : t * B < n := by
      by_contra hge
      have h2 : n + B - 1 < (t + 1) * B := by
        have : (t + 1) * B = t * B + B := by ring
        omega
      have h3 : (n + B - 1) / B < t + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
      dsimp only [q] at ht; omega
    omega
  have hblk_mem : ∀ t < q, ∀ x : Fin n, x ∈ blkItems t ↔ x.val / B = t := by
    intro t ht x
    simp only [blkItems, List.mem_pmap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hxeq⟩
      have hv := congrArg Fin.val hxeq; simp only at hv
      have hkB : k < B := by omega
      rw [← hv, mul_comm t B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hkB, add_zero]
    · intro hdiv
      have h1 : t * B ≤ x.val := by rw [← hdiv]; exact Nat.div_mul_le_self x.val B
      have h2 : x.val < (t + 1) * B := by
        have := Nat.div_add_mod x.val B
        have hm := Nat.mod_lt x.val hB_pos
        rw [hdiv] at this; nlinarith
      have h3 : (t + 1) * B = t * B + B := by ring
      refine ⟨x.val - t * B, by omega, Fin.ext (by simp; omega)⟩
  have hblk_get : ∀ t < q, ∀ k (hk : k < (blkItems t).length),
      ((blkItems t)[k]'hk).val = t * B + k := by
    intro t ht k hk; simp [blkItems]
  have hblk_negSupp : ∀ t < q, itemNegSupp n (blkItems t) =
      (Finset.univ.filter (fun x : Fin n => x.val / B = t)).image (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) := by
    intro t ht
    ext l
    have hmem_ins : ∀ (L : List (Fin n)), l ∈ itemNegSupp n L ↔ ∃ j ∈ L, l = ⟨2 * j.val, by omega⟩ := by
      intro L; induction L with
      | nil => simp [itemNegSupp]
      | cons a rest ihL =>
        simp only [itemNegSupp, List.foldr_cons, Finset.mem_insert, List.mem_cons]
        change l = ⟨2 * a.val, _⟩ ∨ l ∈ itemNegSupp n rest ↔ _
        rw [ihL]; constructor
        · rintro (rfl | ⟨j, hj, rfl⟩); exact ⟨a, Or.inl rfl, rfl⟩; exact ⟨j, Or.inr hj, rfl⟩
        · rintro ⟨j, rfl | hj, rfl⟩; left; rfl; right; exact ⟨j, hj, rfl⟩
    rw [hmem_ins, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hblk_mem t ht j).mp hj⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, (hblk_mem t ht j).mpr (Finset.mem_filter.mp hj).2, rfl⟩
  let blkRel : ℕ → ℕ → Prop := fun t t' =>
    if t < 2 ^ s then (t' < t) ∨ (2 ^ s + t ≤ t' ∧ t' < q)
    else (2 ^ s ≤ t' ∧ t' < t) ∨ (t - 2 ^ s < t' ∧ t' < 2 ^ s)
  let M : Bool → Fin n → Finset (Fin n) := fun _ i =>
    Finset.univ.filter (fun j : Fin n =>
      (j.val / B = i.val / B ∧ j ≤ i) ∨ blkRel (i.val / B) (j.val / B))
  have hM_fits : ∀ i z : Fin n, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z) := by
    intro i z hiz
    have hself : ∀ b (x : Fin n), x ∈ M b x := fun b x =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl ⟨rfl, le_refl x⟩⟩
    by_cases hsame : i.val / B = z.val / B
    · by_cases hlt : z < i
      · refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inl ⟨hsame.symm, le_of_lt hlt⟩⟩,
          hself true z, by simp [hiz.symm]⟩
      · refine ⟨i, hself false i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ⟨hsame, by omega⟩⟩, by simp [hiz]⟩
    · have hiq := hq_cover i
      have hzq := hq_cover z
      have htot : blkRel (i.val / B) (z.val / B) ∨ blkRel (z.val / B) (i.val / B) := by
        have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
        dsimp only [blkRel]
        by_cases hiL : i.val / B < 2 ^ s <;> by_cases hzL : z.val / B < 2 ^ s
        · simp only [hiL, hzL, ite_true]; by_cases hlt : z.val / B < i.val / B
          · left; left; exact hlt
          · right; left; omega
        · simp only [hiL, hzL, ite_true, ite_false]; by_cases hlt : z.val / B - 2 ^ s < i.val / B
          · right; right; exact ⟨hlt, trivial⟩
          · left; right; exact ⟨by omega, hzq⟩
        · simp only [hiL, hzL, ite_true, ite_false]; by_cases hlt : i.val / B - 2 ^ s < z.val / B
          · left; right; exact ⟨hlt, trivial⟩
          · right; right; exact ⟨by omega, hiq⟩
        · simp only [hiL, hzL, ite_false]; by_cases hlt : z.val / B < i.val / B
          · left; left; exact ⟨by omega, hlt⟩
          · right; left; exact ⟨by omega, by omega⟩
      rcases htot with h1 | h2
      · refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inr h1⟩, hself true z, by simp [hiz.symm]⟩
      · refine ⟨i, hself false i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h2⟩, by simp [hiz]⟩
  have hbuild_blks : ∀ (t : ℕ) (ht : t ≤ q),
      ∃ (S1 : CState n h) (innerW : Fin n → ℕ) (blkW : ℕ → ℕ),
        S1.gs.length ≤ 8 * min (t * B) n ∧
        (∀ b < t, blkW b < 2 * n + S1.gs.length ∧ S1.lev (blkW b) ≤ r ∧
          supp n ⟨S1.gs, 0⟩ (blkW b) = itemNegSupp n (blkItems b)) ∧
        (∀ i : Fin n, i.val / B < t → innerW i < 2 * n + S1.gs.length ∧ S1.lev (innerW i) ≤ r ∧
          supp n ⟨S1.gs, 0⟩ (innerW i) =
            insert (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))
              ((Finset.univ.filter (fun j : Fin n => j.val / B = i.val / B ∧ j < i)).image
                (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n))))) := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨CState.empty n h, fun _ => 0, fun _ => 0, by simp [CState.empty],
        fun b hb => absurd hb (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t iht =>
      intro ht
      obtain ⟨S1, innerW, blkW, hlen1, hblk1, hinner1⟩ := iht (by omega)
      obtain ⟨S2, outs, tot, hext2, hlen2, hout_len, htot_lt, htot_lev, htot_sup, hout_spec⟩ :=
        chainExact_exists n h r S1 (blkItems t) (hblk_pos t (by omega))
          (by rw [hblk_len t (by omega)]; exact Nat.min_le_left _ _) hrh
      have hlen_sum : min (t * B) n + (blkItems t).length = min ((t + 1) * B) n := by
        rw [hblk_len t (by omega)]
        have hmul_eq : (t + 1) * B = t * B + B := by ring
        have htB : t * B < n := by
          by_contra hge
          have h2 : n + B - 1 < (t + 1) * B := by omega
          have h3 : (n + B - 1) / B < t + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
          dsimp only [q] at ht; omega
        omega
      refine ⟨S2,
        fun i => if i.val / B = t then outs.getD (i.val - t * B) 0 else innerW i,
        fun b => if b = t then tot else blkW b,
        by omega, ?_, ?_⟩
      · intro b hb
        by_cases hbt : b = t
        · subst hbt; simp only [ite_true]; exact ⟨htot_lt, htot_lev, htot_sup⟩
        · simp only [hbt, ite_false]
          obtain ⟨h1, h2, h3⟩ := hblk1 b (by omega)
          exact ⟨hext2.lt h1, by rw [hext2.2 _ h1]; exact h2, by rw [hext2.supp_eq h1]; exact h3⟩
      · intro i hi
        by_cases hit : i.val / B = t
        · simp only [hit, ite_true]
          have h1 : t * B ≤ i.val := by rw [← hit]; exact Nat.div_mul_le_self i.val B
          have hmul_eq : (t + 1) * B = t * B + B := by ring
          have h2 : i.val < (t + 1) * B := by
            have := Nat.div_add_mod i.val B; have hm := Nat.mod_lt i.val hB_pos
            rw [hit] at this; nlinarith
          have hk_lt : i.val - t * B < (blkItems t).length := by rw [hblk_len t (by omega)]; omega
          have hgetD : outs.getD (i.val - t * B) 0 = outs[i.val - t * B]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hgetD]
          obtain ⟨ho1, ho2, ho3⟩ := hout_spec (i.val - t * B) hk_lt
          refine ⟨ho1, ho2, ?_⟩
          rw [ho3]
          have hit_eq : (blkItems t)[i.val - t * B]'hk_lt = i := by
            ext; rw [hblk_get t (by omega) (i.val - t * B) hk_lt]; omega
          simp only [hit_eq]
          congr 1
          ext l
          have hmem_ins : ∀ (L : List (Fin n)), l ∈ itemNegSupp n L ↔ ∃ j ∈ L, l = ⟨2 * j.val, by omega⟩ := by
            intro L; induction L with
            | nil => simp [itemNegSupp]
            | cons a rest ihL =>
              simp only [itemNegSupp, List.foldr_cons, Finset.mem_insert, List.mem_cons]
              change l = ⟨2 * a.val, _⟩ ∨ l ∈ itemNegSupp n rest ↔ _
              rw [ihL]; constructor
              · rintro (rfl | ⟨j, hj, rfl⟩); exact ⟨a, Or.inl rfl, rfl⟩; exact ⟨j, Or.inr hj, rfl⟩
              · rintro ⟨j, rfl | hj, rfl⟩; left; rfl; right; exact ⟨j, hj, rfl⟩
          rw [hmem_ins, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, rfl⟩
            obtain ⟨k, hk, hjeq⟩ := List.mem_iff_getElem.mp hj
            rw [List.length_take] at hk
            have hkt : k < (blkItems t).length := by omega
            rw [List.getElem_take] at hjeq
            have hjv : j.val = t * B + k := by rw [← hjeq]; exact hblk_get t (by omega) k hkt
            have hjdiv : j.val / B = t := by
              rw [hjv, mul_comm t B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (by omega), add_zero]
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv, Fin.lt_def.mpr (by omega)⟩, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hjf := (Finset.mem_filter.mp hj).2
            have hjdiv : j.val / B = t := hjf.1
            have hjge : t * B ≤ j.val := by rw [← hjdiv]; exact Nat.div_mul_le_self j.val B
            have hjlt : j.val < i.val := hjf.2
            have hk_lt2 : j.val - t * B < ((blkItems t).take (i.val - t * B)).length := by
              rw [List.length_take]; omega
            refine ⟨j, List.mem_iff_getElem.mpr ⟨j.val - t * B, hk_lt2, ?_⟩, rfl⟩
            rw [List.getElem_take]
            ext; rw [hblk_get t (by omega) (j.val - t * B) (by omega)]; omega
        · simp only [hit, ite_false]
          obtain ⟨h1, h2, h3⟩ := hinner1 i (by omega)
          exact ⟨hext2.lt h1, by rw [hext2.2 _ h1]; exact h2, by rw [hext2.supp_eq h1]; exact h3⟩
  obtain ⟨S1, innerW, blkW, hlen1, hblk1, hinner1⟩ := hbuild_blks q (le_refl q)
  have h2s_le_n : 2 ^ s ≤ n := by
    have : 2 ^ s ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let supL : ℕ → Finset (Fin (2 * n)) := fun a =>
    if a < q then itemNegSupp n (blkItems a) else ∅
  let arrL : ℕ → Option ℕ := fun a => if a < q then some (blkW a) else none
  obtain ⟨S2, nodeL, hext2, hlen2, hnodeL⟩ := dyadicTree_exists n h r s S1 arrL supL (by omega) (by
    intro a ha; dsimp only [arrL, supL]
    split_ifs with hlt
    · exact ⟨fun w hw => by cases hw; exact ⟨(hblk1 a hlt).1, (hblk1 a hlt).2.1⟩,
        (hblk1 a hlt).2.2⟩
    · exact ⟨fun _ h => by simp at h, rfl⟩)
  let supR1 : ℕ → Finset (Fin (2 * n)) := fun a =>
    if 0 < a ∧ 2 ^ s + (a - 1) < q then itemNegSupp n (blkItems (2 ^ s + (a - 1))) else ∅
  let arrR1 : ℕ → Option ℕ := fun a =>
    if 0 < a ∧ 2 ^ s + (a - 1) < q then some (blkW (2 ^ s + (a - 1))) else none
  obtain ⟨S3, nodeR1, hext3, hlen3, hnodeR1⟩ := dyadicTree_exists n h r s S2 arrR1 supR1 (by omega) (by
    intro a ha; dsimp only [arrR1, supR1]
    split_ifs with hlt
    · exact ⟨fun w hw => by
          cases hw
          have hb := hblk1 (2 ^ s + (a - 1)) hlt.2
          exact ⟨hext2.lt hb.1, by rw [hext2.2 _ hb.1]; exact hb.2.1⟩,
        by simp only [optSupp]; rw [hext2.supp_eq (hblk1 _ hlt.2).1]; exact (hblk1 _ hlt.2).2.2⟩
    · exact ⟨fun _ h => by simp at h, rfl⟩)
  let supR2 : ℕ → Finset (Fin (2 * n)) := fun a =>
    if 2 ^ s + a < q then itemNegSupp n (blkItems (2 ^ s + a)) else ∅
  let arrR2 : ℕ → Option ℕ := fun a =>
    if 2 ^ s + a < q then some (blkW (2 ^ s + a)) else none
  have hext13 : S1.Ext S3 := hext2.trans hext3
  obtain ⟨S4, nodeR2, hext4, hlen4, hnodeR2⟩ := dyadicTree_exists n h r s S3 arrR2 supR2 (by omega) (by
    intro a ha; dsimp only [arrR2, supR2]
    split_ifs with hlt
    · exact ⟨fun w hw => by
          cases hw
          have hb := hblk1 (2 ^ s + a) hlt
          exact ⟨hext13.lt hb.1, by rw [hext13.2 _ hb.1]; exact hb.2.1⟩,
        by simp only [optSupp]; rw [hext13.supp_eq (hblk1 _ hlt).1]; exact (hblk1 _ hlt).2.2⟩
    · exact ⟨fun _ h => by simp at h, rfl⟩)
  have hext14 : S1.Ext S4 := hext13.trans hext4
  have hext24 : S2.Ext S4 := hext3.trans hext4
  have hmerge_one : ∀ (Scur : CState n h) (i : Fin n),
      S4.Ext Scur →
      ∃ (Snext : CState n h) (w : ℕ),
        Scur.Ext Snext ∧
        Snext.gs.length ≤ Scur.gs.length + s ∧
        w < 2 * n + Snext.gs.length ∧
        supp n ⟨Snext.gs, 0⟩ w =
          (M false i).image (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
    intro Scur i hext_cur
    have hext1c : S1.Ext Scur := hext14.trans hext_cur
    have hext2c : S2.Ext Scur := hext24.trans hext_cur
    have hext3c : S3.Ext Scur := hext4.trans hext_cur
    let t := i.val / B
    have htq : t < q := hq_cover i
    let piece : ℕ → Option ℕ := fun p =>
      if t < 2 ^ s then
        if t.testBit p then nodeL p (t / 2 ^ p - 1) else nodeR1 p (t / 2 ^ p + 1)
      else
        let u := t - 2 ^ s
        if u.testBit p then nodeR2 p (u / 2 ^ p - 1) else nodeL p (u / 2 ^ p + 1)
    let pieceSupp : ℕ → Finset (Fin (2 * n)) := fun p =>
      if t < 2 ^ s then
        if t.testBit p then (Finset.Ico ((t / 2 ^ p - 1) * 2 ^ p) ((t / 2 ^ p) * 2 ^ p)).biUnion supL
        else (Finset.Ico ((t / 2 ^ p + 1) * 2 ^ p) ((t / 2 ^ p + 2) * 2 ^ p)).biUnion supR1
      else
        let u := t - 2 ^ s
        if u.testBit p then (Finset.Ico ((u / 2 ^ p - 1) * 2 ^ p) ((u / 2 ^ p) * 2 ^ p)).biUnion supR2
        else (Finset.Ico ((u / 2 ^ p + 1) * 2 ^ p) ((u / 2 ^ p + 2) * 2 ^ p)).biUnion supL
    have hpiece_spec : ∀ p < s,
        (∀ w, piece p = some w → w < 2 * n + Scur.gs.length ∧ Scur.lev w ≤ r + p) ∧
        optSupp Scur (piece p) = pieceSupp p := by
      intro p hp
      have hpow_split : 2 ^ s = 2 ^ (s - p) * 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv_lt : ∀ x < 2 ^ s, x / 2 ^ p < 2 ^ (s - p) := fun x hx =>
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow_split]; exact hx)
      have hbit_odd : ∀ x, x.testBit p = true → (x / 2 ^ p) % 2 = 1 := by
        intro x hb; rw [Nat.testBit_eq_decide_div_mod_eq] at hb; simpa using hb
      have hbit_even : ∀ x, x.testBit p = false → (x / 2 ^ p) % 2 = 0 := by
        intro x hb; rw [Nat.testBit_eq_decide_div_mod_eq] at hb; simp at hb; omega
      have h2sp_pos : 0 < 2 ^ (s - p) := Nat.pos_of_ne_zero (by positivity)
      have h2sp_even : 2 ^ (s - p) % 2 = 0 := by
        have : 2 ^ (s - p) = 2 * 2 ^ (s - p - 1) := by
          calc 2 ^ (s - p) = 2 ^ ((s - p - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (s - p - 1) := by rw [pow_succ]; ring
        omega
      dsimp only [piece, pieceSupp]
      split_ifs with htL hbit hbit2
      · have hd := hdiv_lt t htL
        have hodd := hbit_odd t hbit
        have ha : t / 2 ^ p - 1 < 2 ^ (s - p) := by omega
        have hn := hnodeL p hp (t / 2 ^ p - 1) ha
        refine ⟨fun w hw => ⟨hext2c.lt (hn.1 w hw).1, by rw [hext2c.2 w (hn.1 w hw).1]; exact (hn.1 w hw).2⟩, ?_⟩
        have hse : optSupp Scur (nodeL p (t / 2 ^ p - 1)) = optSupp S2 (nodeL p (t / 2 ^ p - 1)) := by
          cases h : nodeL p (t / 2 ^ p - 1) with
          | none => rfl
          | some w => exact hext2c.supp_eq (hn.1 w h).1
        have hpos : 1 ≤ t / 2 ^ p := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hodd; simp at hodd)
        rw [hse, hn.2, Nat.sub_add_cancel hpos]
      · have hd := hdiv_lt t htL
        have hev := hbit_even t (Bool.eq_false_iff.mpr hbit)
        have ha : t / 2 ^ p + 1 < 2 ^ (s - p) := by omega
        have hn := hnodeR1 p hp (t / 2 ^ p + 1) ha
        refine ⟨fun w hw => ⟨hext3c.lt (hn.1 w hw).1, by rw [hext3c.2 w (hn.1 w hw).1]; exact (hn.1 w hw).2⟩, ?_⟩
        have hse : optSupp Scur (nodeR1 p (t / 2 ^ p + 1)) = optSupp S3 (nodeR1 p (t / 2 ^ p + 1)) := by
          cases h : nodeR1 p (t / 2 ^ p + 1) with
          | none => rfl
          | some w => exact hext3c.supp_eq (hn.1 w h).1
        rw [hse, hn.2]
      · have hu_lt : t - 2 ^ s < 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        have hd := hdiv_lt (t - 2 ^ s) hu_lt
        have hodd := hbit_odd (t - 2 ^ s) hbit2
        have ha : (t - 2 ^ s) / 2 ^ p - 1 < 2 ^ (s - p) := by omega
        have hn := hnodeR2 p hp ((t - 2 ^ s) / 2 ^ p - 1) ha
        refine ⟨fun w hw => ⟨hext_cur.lt (hn.1 w hw).1, by rw [hext_cur.2 w (hn.1 w hw).1]; exact (hn.1 w hw).2⟩, ?_⟩
        have hse : optSupp Scur (nodeR2 p ((t - 2 ^ s) / 2 ^ p - 1)) = optSupp S4 (nodeR2 p ((t - 2 ^ s) / 2 ^ p - 1)) := by
          cases h : nodeR2 p ((t - 2 ^ s) / 2 ^ p - 1) with
          | none => rfl
          | some w => exact hext_cur.supp_eq (hn.1 w h).1
        have hpos : 1 ≤ (t - 2 ^ s) / 2 ^ p := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hodd; simp at hodd)
        rw [hse, hn.2, Nat.sub_add_cancel hpos]
      · have hu_lt : t - 2 ^ s < 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        have hd := hdiv_lt (t - 2 ^ s) hu_lt
        have hev := hbit_even (t - 2 ^ s) (Bool.eq_false_iff.mpr hbit2)
        have ha : (t - 2 ^ s) / 2 ^ p + 1 < 2 ^ (s - p) := by omega
        have hn := hnodeL p hp ((t - 2 ^ s) / 2 ^ p + 1) ha
        refine ⟨fun w hw => ⟨hext2c.lt (hn.1 w hw).1, by rw [hext2c.2 w (hn.1 w hw).1]; exact (hn.1 w hw).2⟩, ?_⟩
        have hse : optSupp Scur (nodeL p ((t - 2 ^ s) / 2 ^ p + 1)) = optSupp S2 (nodeL p ((t - 2 ^ s) / 2 ^ p + 1)) := by
          cases h : nodeL p ((t - 2 ^ s) / 2 ^ p + 1) with
          | none => rfl
          | some w => exact hext2c.supp_eq (hn.1 w h).1
        rw [hse, hn.2]
    have hloop : ∀ (k : ℕ) (hk : k ≤ s),
        ∃ (Sk : CState n h) (wk : ℕ),
          Scur.Ext Sk ∧
          Sk.gs.length ≤ Scur.gs.length + k ∧
          wk < 2 * n + Sk.gs.length ∧
          Sk.lev wk ≤ r + k ∧
          supp n ⟨Sk.gs, 0⟩ wk =
            supp n ⟨S1.gs, 0⟩ (innerW i) ∪ (Finset.range k).biUnion pieceSupp := by
      intro k
      induction k with
      | zero =>
        intro _
        have hi1 := hinner1 i htq
        refine ⟨Scur, innerW i, CState.Ext.refl Scur, by omega, hext1c.lt hi1.1,
          by rw [hext1c.2 _ hi1.1]; omega, by rw [hext1c.supp_eq hi1.1]; simp⟩
      | succ k ihk =>
        intro hk
        obtain ⟨Sk, wk, hextk, hlenk, hwk_lt, hwk_lev, hwk_sup⟩ := ihk (by omega)
        have hp := hpiece_spec k (by omega)
        cases hpk : piece k with
        | none =>
          refine ⟨Sk, wk, hextk, by omega, hwk_lt, by omega, ?_⟩
          have hemp : pieceSupp k = ∅ := by rw [← hp.2, hpk]; rfl
          rw [hwk_sup, Finset.range_add_one, Finset.biUnion_insert, hemp, Finset.empty_union]
        | some wp =>
          obtain ⟨hwp_lt, hwp_lev⟩ := hp.1 wp hpk
          have hwp_ltk : wp < 2 * n + Sk.gs.length := hextk.lt hwp_lt
          have hwp_levk : Sk.lev wp < h := by rw [hextk.2 wp hwp_lt]; omega
          have hwk_levk : Sk.lev wk < h := by omega
          let Sk1 := Sk.addOr wk wp hwk_lt hwp_ltk hwk_levk hwp_levk
          have hextk1 : Sk.Ext Sk1 := Sk.addOr_ext wk wp hwk_lt hwp_ltk hwk_levk hwp_levk
          refine ⟨Sk1, 2 * n + Sk.gs.length, hextk.trans hextk1, by simp [Sk1, CState.addOr]; omega,
            by simp [Sk1, CState.addOr], ?_, ?_⟩
          · dsimp only [Sk1, CState.addOr]; simp only [ite_true]
            rw [hextk.2 wp hwp_lt]; omega
          · rw [Sk.addOr_supp wk wp hwk_lt hwp_ltk hwk_levk hwp_levk, hwk_sup, hextk.supp_eq hwp_lt]
            have hps : supp n ⟨Scur.gs, 0⟩ wp = pieceSupp k := by
              have := hp.2; rw [hpk] at this; exact this
            rw [hps, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm (pieceSupp k), Finset.union_assoc]
    obtain ⟨Snext, w, hext_n, hlen_n, hw_lt, _, hw_sup⟩ := hloop s (le_refl s)
    refine ⟨Snext, w, hext_n, hlen_n, hw_lt, ?_⟩
    rw [hw_sup, (hinner1 i htq).2.2]
    ext l
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    have hpiece_mem : l ∈ (Finset.range s).biUnion pieceSupp ↔
        ∃ j : Fin n, blkRel t (j.val / B) ∧ l = ⟨2 * j.val, by omega⟩ := by
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨p, hp, hl⟩
        dsimp only [pieceSupp] at hl
        split_ifs at hl with htL hbit hbit2
        · obtain ⟨a, ha, hla⟩ := Finset.mem_biUnion.mp hl
          have ha_ico := Finset.mem_Ico.mp ha
          dsimp only [supL] at hla
          split_ifs at hla with haq
          · rw [hblk_negSupp a haq] at hla
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hla
            have hjdiv : j.val / B = a := (Finset.mem_filter.mp hj).2
            have hat : a < t := by
              have := (dyadic_prefix_iff s t a htL (by
                have hle : (t / 2 ^ p) * 2 ^ p ≤ t := Nat.div_mul_le_self t (2 ^ p)
                omega)).mpr ⟨p, hp, hbit, ha_ico.1, ha_ico.2⟩
              exact this
            exact ⟨j, by dsimp only [blkRel]; rw [if_pos htL]; left; rw [hjdiv]; exact hat, rfl⟩
          · simp at hla
        · obtain ⟨a, ha, hla⟩ := Finset.mem_biUnion.mp hl
          have ha_ico := Finset.mem_Ico.mp ha
          dsimp only [supR1] at hla
          split_ifs at hla with haq
          · rw [hblk_negSupp _ haq.2] at hla
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hla
            have hjdiv : j.val / B = 2 ^ s + (a - 1) := (Finset.mem_filter.mp hj).2
            have hta : t < a := by
              have ha_lt : a < 2 ^ s := by
                have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
                omega
              exact (dyadic_suffix_iff s t a htL ha_lt).mpr ⟨p, hp, Bool.eq_false_iff.mpr hbit, ha_ico.1, ha_ico.2⟩
            exact ⟨j, by dsimp only [blkRel]; rw [if_pos htL]; right; rw [hjdiv]; exact ⟨by omega, haq.2⟩, rfl⟩
          · simp at hla
        · obtain ⟨a, ha, hla⟩ := Finset.mem_biUnion.mp hl
          have ha_ico := Finset.mem_Ico.mp ha
          dsimp only [supR2] at hla
          split_ifs at hla with haq
          · rw [hblk_negSupp _ haq] at hla
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hla
            have hjdiv : j.val / B = 2 ^ s + a := (Finset.mem_filter.mp hj).2
            have hu_lt : t - 2 ^ s < 2 ^ s := by
              have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
              omega
            have hau : a < t - 2 ^ s := (dyadic_prefix_iff s (t - 2 ^ s) a hu_lt (by
              have hle := Nat.div_mul_le_self (t - 2 ^ s) (2 ^ p); omega)).mpr ⟨p, hp, hbit2, ha_ico.1, ha_ico.2⟩
            exact ⟨j, by dsimp only [blkRel]; rw [if_neg htL]; left; rw [hjdiv]; omega, rfl⟩
          · simp at hla
        · obtain ⟨a, ha, hla⟩ := Finset.mem_biUnion.mp hl
          have ha_ico := Finset.mem_Ico.mp ha
          dsimp only [supL] at hla
          split_ifs at hla with haq
          · rw [hblk_negSupp a haq] at hla
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hla
            have hjdiv : j.val / B = a := (Finset.mem_filter.mp hj).2
            have hu_lt : t - 2 ^ s < 2 ^ s := by
              have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
              omega
            have ha_lt : a < 2 ^ s := by
              have hpow_split : 2 ^ s = 2 ^ (s - p) * 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have hd : (t - 2 ^ s) / 2 ^ p < 2 ^ (s - p) :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow_split]; exact hu_lt)
              have hev : ((t - 2 ^ s) / 2 ^ p) % 2 = 0 := by
                have hb := Bool.eq_false_iff.mpr hbit2
                rw [Nat.testBit_eq_decide_div_mod_eq] at hb; simp at hb; omega
              have h2e : 2 ^ (s - p) % 2 = 0 := by
                have : 2 ^ (s - p) = 2 * 2 ^ (s - p - 1) := by
                  calc 2 ^ (s - p) = 2 ^ ((s - p - 1) + 1) := by congr 1; omega
                    _ = 2 * 2 ^ (s - p - 1) := by rw [pow_succ]; ring
                omega
              have hle2 : (t - 2 ^ s) / 2 ^ p + 2 ≤ 2 ^ (s - p) := by omega
              have := Nat.mul_le_mul_right (2 ^ p) hle2
              rw [← hpow_split] at this; omega
            have hua : t - 2 ^ s < a := (dyadic_suffix_iff s (t - 2 ^ s) a hu_lt ha_lt).mpr
              ⟨p, hp, Bool.eq_false_iff.mpr hbit2, ha_ico.1, ha_ico.2⟩
            exact ⟨j, by dsimp only [blkRel]; rw [if_neg htL]; right; rw [hjdiv]; exact ⟨hua, ha_lt⟩, rfl⟩
          · simp at hla
      · rintro ⟨j, hrel, rfl⟩
        have hjq := hq_cover j
        dsimp only [blkRel] at hrel
        by_cases htL : t < 2 ^ s
        · rw [if_pos htL] at hrel
          rcases hrel with hlt | ⟨hge, hjlt⟩
          · obtain ⟨p, hp, hbit, hlo, hhi⟩ := (dyadic_prefix_iff s t (j.val / B) htL (by omega)).mp hlt
            refine ⟨p, hp, ?_⟩
            dsimp only [pieceSupp]; rw [if_pos htL, if_pos hbit]
            refine Finset.mem_biUnion.mpr ⟨j.val / B, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
            dsimp only [supL]; rw [if_pos hjq, hblk_negSupp _ hjq]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, rfl⟩
          · let a := j.val / B - 2 ^ s + 1
            have hjge : 2 ^ s ≤ j.val / B := Nat.le_trans (Nat.le_add_right _ _) hge
            have ha_lt : a < 2 ^ s := by
              have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
              dsimp only [a]; omega
            obtain ⟨p, hp, hbit, hlo, hhi⟩ := (dyadic_suffix_iff s t a htL ha_lt).mp (by dsimp only [a]; omega)
            refine ⟨p, hp, ?_⟩
            dsimp only [pieceSupp]; rw [if_pos htL, if_neg (by rw [hbit]; simp)]
            refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
            dsimp only [supR1]
            have ha_eq : 2 ^ s + (a - 1) = j.val / B := by dsimp only [a]; omega
            rw [if_pos ⟨by omega, by omega⟩, ha_eq, hblk_negSupp _ hjq]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, rfl⟩
        · rw [if_neg htL] at hrel
          have hu_lt : t - 2 ^ s < 2 ^ s := by
            have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
            omega
          rcases hrel with ⟨hge, hlt⟩ | ⟨hgt, hjL⟩
          · let a := j.val / B - 2 ^ s
            obtain ⟨p, hp, hbit, hlo, hhi⟩ := (dyadic_prefix_iff s (t - 2 ^ s) a hu_lt (by omega)).mp (by omega)
            refine ⟨p, hp, ?_⟩
            dsimp only [pieceSupp]; rw [if_neg htL, if_pos hbit]
            refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
            dsimp only [supR2]
            have ha_eq : 2 ^ s + a = j.val / B := by omega
            rw [if_pos (by omega), ha_eq, hblk_negSupp _ hjq]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, rfl⟩
          · obtain ⟨p, hp, hbit, hlo, hhi⟩ := (dyadic_suffix_iff s (t - 2 ^ s) (j.val / B) hu_lt hjL).mp hgt
            refine ⟨p, hp, ?_⟩
            dsimp only [pieceSupp]; rw [if_neg htL, if_neg (by rw [hbit]; simp)]
            refine Finset.mem_biUnion.mpr ⟨j.val / B, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
            dsimp only [supL]; rw [if_pos hjq, hblk_negSupp _ hjq]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, rfl⟩
    rw [show (∃ p < s, l ∈ pieceSupp p) ↔ l ∈ (Finset.range s).biUnion pieceSupp by simp, hpiece_mem]
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((rfl | ⟨j, ⟨hjdiv, hjlt⟩, rfl⟩) | ⟨j, hrel, rfl⟩)
      · exact ⟨i, Or.inl ⟨rfl, le_refl i⟩, by simp⟩
      · have hne : j ≠ i := ne_of_lt hjlt
        exact ⟨j, Or.inl ⟨hjdiv, le_of_lt hjlt⟩, by simp [hne]⟩
      · have hne : j ≠ i := by
          intro heq; subst heq; dsimp only [blkRel, t] at hrel; split_ifs at hrel <;> omega
        exact ⟨j, Or.inr hrel, by simp [hne]⟩
    · rintro ⟨j, hjM, rfl⟩
      by_cases hji : j = i
      · subst hji; left; left; simp
      · simp only [hji, ite_false]
        rcases hjM with ⟨hjdiv, hjle⟩ | hrel
        · left; right; exact ⟨j, ⟨hjdiv, lt_of_le_of_ne hjle hji⟩, rfl⟩
        · right; exact ⟨j, hrel, rfl⟩
  have hmerge_all : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (Sfin : CState n h) (outW : Fin n → ℕ),
        S4.Ext Sfin ∧
        Sfin.gs.length ≤ S4.gs.length + k * s ∧
        ∀ i : Fin n, i.val < k → outW i < 2 * n + Sfin.gs.length ∧
          supp n ⟨Sfin.gs, 0⟩ (outW i) =
            (M false i).image (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨S4, fun _ => 0, CState.Ext.refl S4, by simp, fun i hi => by omega⟩
    | succ k ihk =>
      intro hk
      obtain ⟨Scur, outW, hext_c, hlen_c, hout_c⟩ := ihk (by omega)
      let i0 : Fin n := ⟨k, by omega⟩
      obtain ⟨Snext, w, hext_n, hlen_n, hw_lt, hw_sup⟩ := hmerge_one Scur i0 hext_c
      refine ⟨Snext, fun i => if i = i0 then w else outW i, hext_c.trans hext_n, by
        have : (k + 1) * s = k * s + s := by ring
        omega, ?_⟩
      intro i hi
      by_cases hi0 : i = i0
      · subst hi0; simp only [ite_true]; exact ⟨hw_lt, hw_sup⟩
      · simp only [hi0, ite_false]
        have hilt : i.val < k := by
          have : i.val ≠ k := fun h => hi0 (Fin.ext h)
          omega
        obtain ⟨h1, h2⟩ := hout_c i hilt
        exact ⟨hext_n.lt h1, by rw [hext_n.supp_eq h1]; exact h2⟩
  obtain ⟨Sfin, outW, _, hlen_fin, hout_fin⟩ := hmerge_all n (le_refl n)
  refine ⟨M, ⟨Sfin.gs, 0⟩, rfl, hM_fits, ⟨Sfin.rb, Sfin.or2, ?_⟩, ⟨Sfin.lev, Sfin.lev0, Sfin.levg⟩, ?_⟩
  · intro b i
    obtain ⟨hw_lt, hw_sup⟩ := hout_fin i i.isLt
    refine ⟨outW i, hw_lt, fun l => ?_⟩
    rw [wires_one_hot n ⟨Sfin.gs, 0⟩ Sfin.rb Sfin.or2 l (outW i) hw_lt, hw_sup]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, (congrArg Fin.val hl).symm⟩
    · rintro ⟨j, hj, hl⟩; exact ⟨j, hj, Fin.ext hl.symm⟩
  · change Sfin.gs.length ≤ n * (h - r) + 16 * n
    have hns : n * s = n * (h - r) := rfl
    have h1 : S1.gs.length ≤ 8 * n := by
      have : min (q * B) n ≤ n := Nat.min_le_right _ _
      omega
    omega

end PEqualNP.Outside.L_lib_1841_aux

theorem PEqualNP.Outside.L_lib_1841 : (∀ n : Nat, 3 ≤ n →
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
  ∀ h r : Nat, 2 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  2^r ≤ 2^(h+1)-n → 2^(h+1)-n < 2^(r+1) →
  (∀ M C, fits M → makes M C → shallow C h → n*(h-r) ≤ C.size) ∧
  ∃ M C, M false = M true ∧ fits M ∧ makes M C ∧ shallow C h ∧
    C.size ≤ n*(h-r)+16*n) := by
  intro n hn3 fits makes shallow h r hh2 hn1 hn2 hr1 hr2
  constructor
  · intro M C hFits ⟨hRB, hOr, hMakes⟩ ⟨level, hlev0, hlevg⟩
    exact PEqualNP.Outside.L_lib_1841_aux.lower_1841 n h r hn3 hh2 hn1 hn2 hr1 hr2 M C hFits hRB hOr hMakes level hlev0 hlevg
  · exact PEqualNP.Outside.L_lib_1841_aux.upper_1841 n h r hn3 hh2 hn1 hn2 hr1
