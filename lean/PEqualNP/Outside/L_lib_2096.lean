import PEqualNP.Defs

-- L-lib-2096. Forward: three renamed copies of the edge circuit on the cyclic pairs
-- (i,j), (j,k), (k,i) and two XOR gadgets of four gates; a triple error needs a pair error,
-- and each pair error is counted d-2 times in each of the three positions.
-- Backward: pick a pivot r with the fewest triple errors, feed block 0 of Q the constant
-- indicator of r (two constant gates), mask with NOT(x_r) AND (y_r OR NOT(answer)), then
-- undo the switch with two OR chains for the colour class of r and two XOR gadgets.

namespace PEqualNP.Outside.L_lib_2096

open PEqualNP.CircuitLowerBounds

-- One evaluation step: append the value of gate g to the wire list w.
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

-- Running a gate list from start wires w.
def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (step w g) := rfl

theorem run_append (gs1 gs2 : List Gate) (w : List Bool) :
    run (gs1 ++ gs2) w = run gs2 (run gs1 w) := List.foldl_append

theorem length_step (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem length_run : ∀ (gs : List Gate) (w : List Bool), (run gs w).length = w.length + gs.length
  | [], w => rfl
  | g :: gs, w => by
    rw [run_cons, length_run gs, length_step]; simp; omega

theorem getD_step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step]
  rw [List.getD_append _ _ _ _ h]

theorem getD_step_eq (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp only [step]
  rw [List.getD_append_right _ _ _ _ (le_refl _)]
  simp

theorem getD_run_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (run gs w).getD i false = w.getD i false
  | [], _, _, _ => rfl
  | g :: gs, w, i, h => by
    rw [run_cons, getD_run_lt gs _ i (by rw [length_step]; omega), getD_step_lt _ _ _ h]

-- Gates that read only earlier wires, from start length n.
def RB : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => (∀ i ∈ g.inputs, i < n) ∧ RB (n+1) gs

theorem rb_iff : ∀ (gs : List Gate) (n : ℕ), RB n gs ↔
    ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + j
  | [], n => by simp [RB]
  | g :: gs, n => by
    simp only [RB, rb_iff gs (n+1), List.length_cons]
    constructor
    · rintro ⟨h0, h1⟩ j hj i hi
      cases j with
      | zero => simpa using h0 i (by simpa using hi)
      | succ j =>
        have := h1 j (by omega) i (by simpa using hi)
        omega
    · intro h
      refine ⟨fun i hi => ?_, fun j hj i hi => ?_⟩
      · simpa using h 0 (by omega) i (by simpa using hi)
      · have := h (j+1) (by omega) i (by simpa using hi)
        omega

theorem readsBack_iff (n : ℕ) (C : Circuit) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ↔ RB n C.gates := by
  rw [rb_iff]; rfl

theorem rb_append : ∀ (gs1 gs2 : List Gate) (n : ℕ), RB n gs1 → RB (n + gs1.length) gs2 →
    RB n (gs1 ++ gs2)
  | [], gs2, n, _, h2 => by simpa using h2
  | g :: gs, gs2, n, h1, h2 => by
    refine ⟨h1.1, rb_append gs gs2 (n+1) h1.2 ?_⟩
    simp only [List.length_cons] at h2
    rwa [show n + 1 + gs.length = n + (gs.length + 1) by omega]

-- A gate with its wire references mapped by σ.
def rel (σ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map σ⟩

-- The wire map of a copy: source inputs below n go by τ, source gate wires shift to base.
def emb (n base : ℕ) (τ : ℕ → ℕ) (i : ℕ) : ℕ := if i < n then τ i else base + (i - n)

theorem rb_map (σ : ℕ → ℕ) : ∀ (gs : List Gate) (n m : ℕ), RB n gs →
    (∀ i < n, σ i < m) → (∀ i, n ≤ i → σ i = m + (i - n)) → RB m (gs.map (rel σ))
  | [], _, _, _, _, _ => trivial
  | g :: gs, n, m, h, h1, h2 => by
    refine ⟨?_, rb_map σ gs (n+1) (m+1) h.2 ?_ ?_⟩
    · intro i hi
      simp only [rel, List.mem_map] at hi
      obtain ⟨a, ha, rfl⟩ := hi
      exact h1 a (h.1 a ha)
    · intro i hi
      by_cases hin : i < n
      · have := h1 i hin; omega
      · have := h2 i (by omega); omega
    · intro i hi
      have := h2 i (by omega); omega

-- The simulation of a copy with renamed wires, for gate lists that read back.
theorem sim (σ : ℕ → ℕ) : ∀ (gs : List Gate) (w v : List Bool), RB w.length gs →
    (∀ i < w.length, σ i < v.length ∧ v.getD (σ i) false = w.getD i false) →
    (∀ i, w.length ≤ i → σ i = v.length + (i - w.length)) →
    ∀ i < w.length + gs.length,
      (run (gs.map (rel σ)) v).getD (σ i) false = (run gs w).getD i false
  | [], w, v, _, h1, _, i, hi => by
    simpa [run] using (h1 i (by simpa using hi)).2
  | g :: gs, w, v, hrb, h1, h2, i, hi => by
    have hval : (rel σ g).op.eval ((rel σ g).inputs.map fun i => v.getD i false)
        = g.op.eval (g.inputs.map fun i => w.getD i false) := by
      simp only [rel, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact (h1 j (hrb.1 j hj)).2
    rw [List.map_cons, run_cons, run_cons]
    have hs : step v (rel σ g) = v ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
      simp only [step]; rw [hval]
    rw [hs]
    have hs' : step w g = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl
    rw [hs']
    apply sim σ gs
    · simpa using hrb.2
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj ⊢
      by_cases hjw : j < w.length
      · have := h1 j hjw
        refine ⟨by omega, ?_⟩
        rw [List.getD_append _ _ _ _ this.1, List.getD_append _ _ _ _ hjw]
        exact this.2
      · have hj' : j = w.length := by omega
        subst hj'
        have := h2 w.length (le_refl _)
        simp only [Nat.sub_self, Nat.add_zero] at this
        rw [this]
        refine ⟨by omega, ?_⟩
        rw [List.getD_append_right _ _ _ _ (le_refl _),
          List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj ⊢
      have := h2 j (by omega); omega
    · simp only [List.length_append, List.length_cons] at hi ⊢; omega

-- A copy of a circuit with n inputs, placed on start wires v and fed by τ.
theorem copy_val (C : Circuit) (n m : ℕ) (hC : RB n C.gates) (hout : C.output < n + C.size)
    (w v : List Bool) (hw : w.length = n) (hm : v.length = m) (τ : ℕ → ℕ)
    (h1 : ∀ p < n, τ p < m ∧ v.getD (τ p) false = w.getD p false) :
    (run (C.gates.map (rel (emb n m τ))) v).getD (emb n m τ C.output) false
      = C.eval w ∧ emb n m τ C.output < m + C.size := by
  subst hw hm
  constructor
  · rw [Circuit.eval, wires_eq]
    apply sim _ C.gates w v hC
    · intro i hi; simp only [emb, if_pos hi]; exact h1 i hi
    · intro i hi; simp only [emb, if_neg (show ¬ i < w.length by omega)]
    · exact hout
  · unfold emb
    split_ifs with h
    · have := (h1 _ h).1; omega
    · unfold Circuit.size at hout ⊢; omega

theorem rb_copy (C : Circuit) (n m : ℕ) (hC : RB n C.gates) (τ : ℕ → ℕ)
    (hτ : ∀ p < n, τ p < m) : RB m (C.gates.map (rel (emb n m τ))) := by
  apply rb_map _ C.gates n m hC
  · intro i hi; simp only [emb, if_pos hi]; exact hτ i hi
  · intro i hi; simp only [emb, if_neg (show ¬ i < n by omega)]

-- XOR of wires a and b with four gates, at start length n; the value is wire n+3.
def xorG (a b n : ℕ) : List Gate :=
  [⟨GateOp.or, [a, b]⟩, ⟨GateOp.and, [a, b]⟩, ⟨GateOp.not, [n+1]⟩, ⟨GateOp.and, [n, n+2]⟩]

-- The final mask of the converse, at start length n: NOT(a) AND (c OR NOT(b)), wire n+3.
def finG (a b c n : ℕ) : List Gate :=
  [⟨GateOp.not, [a]⟩, ⟨GateOp.not, [b]⟩, ⟨GateOp.or, [c, n+1]⟩, ⟨GateOp.and, [n, n+2]⟩]

theorem run_xorG (w : List Bool) (a b : ℕ) (ha : a < w.length) (hb : b < w.length) :
    run (xorG a b w.length) w = w ++ [w.getD a false || w.getD b false,
      w.getD a false && w.getD b false, !(w.getD a false && w.getD b false),
      (w.getD a false || w.getD b false) && !(w.getD a false && w.getD b false)] := by
  simp [xorG, run, step, List.getElem?_append_left ha, List.getElem?_append_left hb,
    List.getD_eq_getElem?_getD, GateOp.eval]

theorem xorG_val (w : List Bool) (a b : ℕ) (ha : a < w.length) (hb : b < w.length) :
    (run (xorG a b w.length) w).getD (w.length + 3) false
      = Bool.xor (w.getD a false) (w.getD b false) := by
  rw [run_xorG w a b ha hb, List.getD_append_right _ _ _ _ (by omega)]
  simp only [show w.length + 3 - w.length = 3 by omega]
  cases w.getD a false <;> cases w.getD b false <;> rfl

theorem length_xorG (a b n : ℕ) : (xorG a b n).length = 4 := rfl
theorem length_finG (a b c n : ℕ) : (finG a b c n).length = 4 := rfl

theorem rb_xorG (a b n : ℕ) (ha : a < n) (hb : b < n) : RB n (xorG a b n) := by
  simp [xorG, RB]; omega

theorem rb_finG (a b c n : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : RB n (finG a b c n) := by
  simp [finG, RB]; omega

theorem finG_val (w : List Bool) (a b c : ℕ) (ha : a < w.length) (hb : b < w.length)
    (hc : c < w.length) :
    (run (finG a b c w.length) w).getD (w.length + 3) false
      = (!(w.getD a false) && (w.getD c false || !(w.getD b false))) := by
  have : run (finG a b c w.length) w = w ++ [!(w.getD a false), !(w.getD b false),
      w.getD c false || !(w.getD b false),
      !(w.getD a false) && (w.getD c false || !(w.getD b false))] := by
    simp [finG, run, step, List.getElem?_append_left ha, List.getElem?_append_left hb,
      List.getElem?_append_left hc, List.getD_eq_getElem?_getD, GateOp.eval]
  rw [this, List.getD_append_right _ _ _ _ (by omega)]
  simp only [show w.length + 3 - w.length = 3 by omega]
  rfl

-- An OR chain over the wires o+v with f v true, v < u, started at length n; the last
-- gate (wire n+u-1) holds the OR.
def chain (o : ℕ) (f : ℕ → Bool) (n : ℕ) : ℕ → List Gate
  | 0 => []
  | u+1 => chain o f n u ++
      [⟨GateOp.or, (if u = 0 then [] else [n + u - 1]) ++ (if f u then [o + u] else [])⟩]

theorem length_chain (o : ℕ) (f : ℕ → Bool) (n : ℕ) : ∀ u, (chain o f n u).length = u
  | 0 => rfl
  | u+1 => by simp [chain, length_chain o f n u]

theorem rb_chain (o : ℕ) (f : ℕ → Bool) (n : ℕ) (ho : o < n) : ∀ u, RB n (chain o f n u)
  | 0 => trivial
  | u+1 => by
    simp only [chain]
    apply rb_append _ _ _ (rb_chain o f n ho u)
    rw [length_chain]
    refine ⟨?_, trivial⟩
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi
    · split_ifs at hi with h
      · simp at hi
      · simp at hi; omega
    · split_ifs at hi with h
      · simp at hi; omega
      · simp at hi

theorem getD_run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    (run (gs ++ [g]) w).getD (w.length + gs.length) false
      = g.op.eval (g.inputs.map fun i => (run gs w).getD i false) := by
  rw [run_append, show w.length + gs.length = (run gs w).length by rw [length_run]]
  exact getD_step_eq _ _

theorem chain_val (o : ℕ) (f : ℕ → Bool) (w : List Bool) : ∀ u, o + (u+1) ≤ w.length →
    (run (chain o f w.length (u+1)) w).getD (w.length + u) false
      = (List.range (u+1)).any (fun v => f v && w.getD (o + v) false)
  | 0, h => by
    have := getD_run_snoc (chain o f w.length 0) ⟨GateOp.or,
      (if 0 = 0 then [] else [w.length + 0 - 1]) ++ (if f 0 then [o + 0] else [])⟩ w
    rw [length_chain] at this
    rw [show chain o f w.length (0+1) = chain o f w.length 0 ++ [⟨GateOp.or,
      (if 0 = 0 then [] else [w.length + 0 - 1]) ++ (if f 0 then [o + 0] else [])⟩] from rfl, this]
    cases hf : f 0 <;> simp [GateOp.eval, hf, chain, run]
  | u+1, h => by
    have ih := chain_val o f w u (by omega)
    have := getD_run_snoc (chain o f w.length (u+1)) ⟨GateOp.or,
      (if u+1 = 0 then [] else [w.length + (u+1) - 1]) ++
        (if f (u+1) then [o + (u+1)] else [])⟩ w
    rw [length_chain] at this
    rw [show chain o f w.length (u+1+1) = chain o f w.length (u+1) ++ [⟨GateOp.or,
      (if u+1 = 0 then [] else [w.length + (u+1) - 1]) ++
        (if f (u+1) then [o + (u+1)] else [])⟩] from rfl, this]
    rw [List.range_succ, List.any_append]
    simp only [show w.length + (u + 1) - 1 = w.length + u by omega, if_neg (Nat.succ_ne_zero u)]
    have hlt : o + (u+1) < w.length := by omega
    have h2 := getD_run_lt (chain o f w.length (u+1)) w (o + (u+1)) hlt
    simp only [List.getD_eq_getElem?_getD] at h2 ih
    cases hf : f (u+1) <;> simp [GateOp.eval, hf, ih, h2]

-- Counting.

theorem card_two_off {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    (Finset.univ.filter (fun k : Fin d => k ≠ a ∧ k ≠ b)).card = d - 2 := by
  have : Finset.univ.filter (fun k : Fin d => k ≠ a ∧ k ≠ b) = ({a, b} : Finset (Fin d))ᶜ := by
    ext k; simp
  rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]

theorem sum_two_off {d : ℕ} (E : Fin d → Fin d → Prop) [∀ i j, Decidable (E i j)]
    (hE : ∀ i j, E i j → i ≠ j) (a b : Fin d) :
    (∑ k : Fin d, if (E a b ∧ k ≠ a ∧ k ≠ b) then 1 else 0)
      = (d - 2) * (if E a b then 1 else 0) := by
  by_cases h : E a b
  · simp only [h, true_and, if_true, mul_one]
    rw [← Finset.card_filter, card_two_off a b (hE a b h)]
  · simp [h]

theorem count3 {d : ℕ} (E : Fin d → Fin d → Prop) [∀ i j, Decidable (E i j)]
    (P : Fin d → Fin d → Fin d → Prop) [∀ i j k, Decidable (P i j k)]
    (hE : ∀ i j, E i j → i ≠ j)
    (hP : ∀ i j k, P i j k →
      (E i j ∧ k ≠ i ∧ k ≠ j) ∨ (E j k ∧ i ≠ j ∧ i ≠ k) ∨ (E k i ∧ j ≠ k ∧ j ≠ i)) :
    (∑ i : Fin d, ∑ j : Fin d, (Finset.univ.filter (fun k => P i j k)).card)
      ≤ 3 * (d - 2) * ∑ i : Fin d, (Finset.univ.filter (fun j => E i j)).card := by
  simp only [Finset.card_filter]
  have hle : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if P i j k then 1 else 0)
      ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        ((if (E i j ∧ k ≠ i ∧ k ≠ j) then 1 else 0) + (if (E j k ∧ i ≠ j ∧ i ≠ k) then 1 else 0)
          + (if (E k i ∧ j ≠ k ∧ j ≠ i) then 1 else 0)) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    by_cases hp : P i j k
    · rcases hP i j k hp with h | h | h <;> simp [hp, h] <;> split_ifs <;> omega
    · simp [hp]
  refine le_trans hle (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  have t2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if (E j k ∧ i ≠ j ∧ i ≠ k) then 1 else 0)
      = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, if (E j k ∧ i ≠ j ∧ i ≠ k) then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
  have t3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, if (E k i ∧ j ≠ k ∧ j ≠ i) then 1 else 0)
      = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, if (E k i ∧ j ≠ k ∧ j ≠ i) then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [t2, t3]
  have key : ∀ a b : Fin d, (∑ k : Fin d, if (E a b ∧ k ≠ a ∧ k ≠ b) then 1 else 0)
      = (d - 2) * (if E a b then 1 else 0) := sum_two_off E hE
  simp only [key, ← Finset.mul_sum]
  ring

theorem exists_pivot {d : ℕ} (hd : 0 < d) (E : Fin d → ℕ) : ∃ r, d * E r ≤ ∑ r', E r' := by
  obtain ⟨r, -, hr⟩ := Finset.exists_min_image Finset.univ E
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  refine ⟨r, ?_⟩
  have := Finset.sum_le_sum (fun r' (_ : r' ∈ Finset.univ) => hr r' (Finset.mem_univ _))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this

theorem xorG_val' (w : List Bool) (a b n : ℕ) (hn : w.length = n) (ha : a < n) (hb : b < n) :
    (run (xorG a b n) w).getD (n + 3) false = Bool.xor (w.getD a false) (w.getD b false) := by
  subst hn; exact xorG_val w a b ha hb

theorem finG_val' (w : List Bool) (a b c n : ℕ) (hn : w.length = n) (ha : a < n) (hb : b < n)
    (hc : c < n) : (run (finG a b c n) w).getD (n + 3) false
      = (!(w.getD a false) && (w.getD c false || !(w.getD b false))) := by
  subst hn; exact finG_val w a b c ha hb hc

theorem chain_val' (o : ℕ) (f : ℕ → Bool) (w : List Bool) (n u : ℕ) (hn : w.length = n)
    (hu : 1 ≤ u) (h : o + u ≤ n) : (run (chain o f n u) w).getD (n + u - 1) false
      = (List.range u).any (fun v => f v && w.getD (o + v) false) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
  subst hn
  simpa using chain_val o f w k h

theorem any_pick (d : ℕ) (f g : ℕ → Bool) (i : ℕ) (hi : i < d)
    (hg : ∀ v < d, g v = decide (v = i)) :
    (List.range d).any (fun v => f v && g v) = f i := by
  cases h : f i
  · rw [List.any_eq_false]
    intro v hv
    have hv' := List.mem_range.mp hv
    rw [hg v hv']
    by_cases hvi : v = i
    · subst hvi; simp [h]
    · simp [hvi]
  · rw [List.any_eq_true]
    exact ⟨i, List.mem_range.mpr hi, by simp [h, hg i hi]⟩

theorem chain_fan (o : ℕ) (f : ℕ → Bool) (n : ℕ) : ∀ u, ∀ g ∈ chain o f n u,
    g.op = GateOp.or ∧ g.inputs.length ≤ 2
  | 0 => by simp [chain]
  | u+1 => by
    intro g hg
    simp only [chain, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact chain_fan o f n u g hg
    · refine ⟨rfl, ?_⟩
      simp only [List.length_append]
      split_ifs <;> simp

-- The test inputs.
def t2 (d : ℕ) (i j : Fin d) : List Bool :=
  List.ofFn (fun x : Fin (2*d) => decide (x.val = i.val ∨ x.val = d+j.val))

def t3 (d : ℕ) (i j k : Fin d) : List Bool :=
  List.ofFn (fun x : Fin (3*d) => decide (x.val = i.val ∨ x.val = d+j.val ∨ x.val = 2*d+k.val))

theorem length_t2 (d : ℕ) (i j : Fin d) : (t2 d i j).length = 2*d := by simp [t2]
theorem length_t3 (d : ℕ) (i j k : Fin d) : (t3 d i j k).length = 3*d := by simp [t3]

theorem t2_getD (d : ℕ) (i j : Fin d) (q : ℕ) (hq : q < 2*d) :
    (t2 d i j).getD q false = decide (q = i.val ∨ q = d + j.val) := by
  simp [t2, List.getD_eq_getElem?_getD, hq]

theorem t3_getD (d : ℕ) (i j k : Fin d) (q : ℕ) (hq : q < 3*d) :
    (t3 d i j k).getD q false = decide (q = i.val ∨ q = d + j.val ∨ q = 2*d + k.val) := by
  simp [t3, List.getD_eq_getElem?_getD, hq]


theorem emb_lt (n m s : ℕ) (τ : ℕ → ℕ) (hτ : ∀ p < n, τ p < m) (o : ℕ) (ho : o < n + s) :
    emb n m τ o < m + s := by
  unfold emb; split_ifs with h
  · have := hτ o h; omega
  · omega

abbrev OkOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem ok_xorG (a b n : ℕ) : ∀ g ∈ xorG a b n, OkOp g := by simp [xorG, OkOp]
theorem ok_finG (a b c n : ℕ) : ∀ g ∈ finG a b c n, OkOp g := by simp [finG, OkOp]
theorem ok_chain (o : ℕ) (f : ℕ → Bool) (n u : ℕ) : ∀ g ∈ chain o f n u, OkOp g := by
  intro g hg
  obtain ⟨h1, h2⟩ := chain_fan o f n u g hg
  exact ⟨by simp [h1], h2⟩
theorem ok_rel (σ : ℕ → ℕ) (gs : List Gate) (h : ∀ g ∈ gs, OkOp g) :
    ∀ g ∈ gs.map (rel σ), OkOp g := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  simpa [rel, OkOp] using h a ha
theorem len_rel (σ : ℕ → ℕ) (gs : List Gate) (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ g ∈ gs.map (rel σ), g.inputs.length ≤ 2 := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  simpa [rel] using h a ha

def tau3 (d : ℕ) (p : ℕ) : ℕ := if p < d then p + 2*d else p - d

theorem part1 (d : ℕ) (C : Circuit) (hrb : RB (2*d) C.gates)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hout : C.output < 2*d + C.size) :
    ∃ Q : Circuit, RB (3*d) Q.gates ∧ (∀ g ∈ Q.gates, g.inputs.length ≤ 2) ∧
      Q.output < 3*d + Q.size ∧ Q.size ≤ 3*C.size + 8 ∧
      (PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.FanInTwo Q) ∧
      ∀ i j k : Fin d, Q.eval (t3 d i j k) =
        Bool.xor (Bool.xor (C.eval (t2 d i j)) (C.eval (t2 d j k))) (C.eval (t2 d k i)) := by
  have hτ1 : ∀ p < 2*d, (fun p => p) p < 3*d := by intro p hp; simp; omega
  have hτ2 : ∀ p < 2*d, (fun p => p + d) p < 3*d + C.size := by intro p hp; simp; omega
  have hτ3 : ∀ p < 2*d, tau3 d p < 3*d + C.size + C.size := by
    intro p hp; unfold tau3; split_ifs <;> omega
  have l1 := emb_lt _ _ _ _ hτ1 C.output hout
  have l2 := emb_lt _ _ _ _ hτ2 C.output hout
  have l3 := emb_lt _ _ _ _ hτ3 C.output hout
  have hs : C.gates.length = C.size := rfl
  refine ⟨⟨C.gates.map (rel (emb (2*d) (3*d) (fun p => p))) ++
    (C.gates.map (rel (emb (2*d) (3*d + C.size) (fun p => p + d))) ++
    (C.gates.map (rel (emb (2*d) (3*d + C.size + C.size) (tau3 d))) ++
    (xorG (emb (2*d) (3*d) (fun p => p) C.output)
      (emb (2*d) (3*d + C.size) (fun p => p + d) C.output) (3*d + C.size + C.size + C.size) ++
     xorG (3*d + C.size + C.size + C.size + 3) (emb (2*d) (3*d + C.size + C.size) (tau3 d) C.output)
      (3*d + C.size + C.size + C.size + 4)))),
    3*d + C.size + C.size + C.size + 4 + 3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply rb_append _ _ _ (rb_copy C _ _ hrb _ hτ1)
    rw [List.length_map]
    apply rb_append _ _ _ (rb_copy C _ _ hrb _ hτ2)
    rw [List.length_map]
    apply rb_append _ _ _ (rb_copy C _ _ hrb _ hτ3)
    rw [List.length_map]
    apply rb_append _ _ _ (rb_xorG _ _ _ (by omega) (by omega))
    rw [length_xorG]
    exact rb_xorG _ _ _ (by omega) (by omega)
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg | hg | hg | hg
    · exact len_rel _ _ hfan g hg
    · exact len_rel _ _ hfan g hg
    · exact len_rel _ _ hfan g hg
    · exact (ok_xorG _ _ _ g hg).2
    · exact (ok_xorG _ _ _ g hg).2
  · simp only [Circuit.size, List.length_append, List.length_map, length_xorG]
    omega
  · simp only [Circuit.size, List.length_append, List.length_map, length_xorG]
    omega
  · intro hF g hg
    simp only [List.mem_append] at hg
    rcases hg with hg | hg | hg | hg | hg
    · exact ok_rel _ _ hF g hg
    · exact ok_rel _ _ hF g hg
    · exact ok_rel _ _ hF g hg
    · exact ok_xorG _ _ _ g hg
    · exact ok_xorG _ _ _ g hg
  · intro i j k
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hx := length_t3 d i j k
    obtain ⟨e1, -⟩ := copy_val C (2*d) (3*d) hrb hout (t2 d i j) (t3 d i j k)
      (length_t2 d i j) hx (fun p => p) (by
        intro p hp
        refine ⟨hτ1 p hp, ?_⟩
        rw [t3_getD _ _ _ _ _ (by omega), t2_getD _ _ _ _ hp, decide_eq_decide]
        omega)
    have hV1 : (run (C.gates.map (rel (emb (2*d) (3*d) (fun p => p)))) (t3 d i j k)).length
        = 3*d + C.size := by rw [length_run, List.length_map, hx]; rfl
    obtain ⟨e2, -⟩ := copy_val C (2*d) (3*d + C.size) hrb hout (t2 d j k) _
      (length_t2 d j k) hV1 (fun p => p + d) (by
        intro p hp
        refine ⟨hτ2 p hp, ?_⟩
        rw [getD_run_lt _ _ _ (by omega), t3_getD _ _ _ _ _ (by omega), t2_getD _ _ _ _ hp,
          decide_eq_decide]
        omega)
    have hV2 : (run (C.gates.map (rel (emb (2*d) (3*d + C.size) (fun p => p + d))))
        (run (C.gates.map (rel (emb (2*d) (3*d) (fun p => p)))) (t3 d i j k))).length
        = 3*d + C.size + C.size := by rw [length_run, List.length_map, hV1]; rfl
    obtain ⟨e3, -⟩ := copy_val C (2*d) (3*d + C.size + C.size) hrb hout (t2 d k i) _
      (length_t2 d k i) hV2 (tau3 d) (by
        intro p hp
        refine ⟨hτ3 p hp, ?_⟩
        have h3 : tau3 d p < 3*d := by unfold tau3; split_ifs <;> omega
        rw [getD_run_lt _ _ _ (by omega), getD_run_lt _ _ _ (by omega),
          t3_getD _ _ _ _ _ h3, t2_getD _ _ _ _ hp, decide_eq_decide]
        unfold tau3; split_ifs <;> omega)
    have hV3 := length_run (C.gates.map (rel (emb (2*d) (3*d + C.size + C.size) (tau3 d))))
      (run (C.gates.map (rel (emb (2*d) (3*d + C.size) (fun p => p + d))))
        (run (C.gates.map (rel (emb (2*d) (3*d) (fun p => p)))) (t3 d i j k)))
    rw [hV2, List.length_map, hs] at hV3
    rw [Circuit.eval, wires_eq]
    simp only [run_append]
    set V1 := run (C.gates.map (rel (emb (2*d) (3*d) (fun p => p)))) (t3 d i j k)
    set V2 := run (C.gates.map (rel (emb (2*d) (3*d + C.size) (fun p => p + d)))) V1
    set V3 := run (C.gates.map (rel (emb (2*d) (3*d + C.size + C.size) (tau3 d)))) V2
    set X1 := xorG (emb (2*d) (3*d) (fun p => p) C.output)
      (emb (2*d) (3*d + C.size) (fun p => p + d) C.output) (3*d + C.size + C.size + C.size)
    have hV4 : (run X1 V3).length = 3*d + C.size + C.size + C.size + 4 := by
      rw [length_run, hV3, length_xorG]
    rw [xorG_val' _ _ _ _ hV4 (by omega) (by omega),
      getD_run_lt X1 V3 (emb (2*d) (3*d + C.size + C.size) (tau3 d) C.output) (by omega), e3,
      xorG_val' _ _ _ _ hV3 (by omega) (by omega),
      getD_run_lt _ V2 (emb (2*d) (3*d + C.size) (fun p => p + d) C.output) (by omega), e2,
      getD_run_lt _ V2 (emb (2*d) (3*d) (fun p => p) C.output) (by omega),
      getD_run_lt _ V1 (emb (2*d) (3*d) (fun p => p) C.output) (by omega), e1]

def tauP (d r : ℕ) (p : ℕ) : ℕ := if p < d then (if p = r then 2*d+1 else 2*d) else p - d

def pre2 : List Gate := [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]

theorem run_pre2 (w : List Bool) : run pre2 w = w ++ [false, true] := by
  simp [pre2, run, step, GateOp.eval]

theorem part2 (d : ℕ) (hd : 3 ≤ d) (Q : Circuit) (hrb : RB (3*d) Q.gates)
    (hfan : ∀ g ∈ Q.gates, g.inputs.length ≤ 2) (hout : Q.output < 3*d + Q.size) (r : Fin d)
    (f : ℕ → Bool) :
    ∃ D C : Circuit,
      (RB (2*d) D.gates ∧ (∀ g ∈ D.gates, g.inputs.length ≤ 2) ∧ D.output < 2*d + D.size) ∧
      (RB (2*d) C.gates ∧ (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.output < 2*d + C.size) ∧
      D.size ≤ Q.size + 6 ∧ C.size ≤ D.size + 2*d + 8 ∧
      (PEqualNP.MetaComplexity.FanInTwo Q →
        PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.FanInTwo C) ∧
      (∀ i j : Fin d, D.eval (t2 d i j) = (!(decide (r.val = i.val)) &&
        (decide (r.val = j.val) || !(Q.eval (t3 d r i j))))) ∧
      ∀ i j : Fin d, C.eval (t2 d i j) = Bool.xor (Bool.xor (D.eval (t2 d i j)) (f i.val)) (f j.val) := by
  have hr := r.isLt
  have hs : Q.gates.length = Q.size := rfl
  have hτ : ∀ p < 3*d, tauP d r.val p < 2*d + 2 := by
    intro p hp; unfold tauP; split_ifs <;> omega
  have lo := emb_lt _ _ _ _ hτ Q.output hout
  -- the edge circuit D
  let Dg := pre2 ++ (Q.gates.map (rel (emb (3*d) (2*d+2) (tauP d r.val))) ++
    finG r.val (emb (3*d) (2*d+2) (tauP d r.val) Q.output) (d + r.val) (2*d + 2 + Q.size))
  have hDg : Dg.length = Q.size + 6 := by
    simp only [Dg, List.length_append, List.length_map, length_finG, pre2]; simp; omega
  let D : Circuit := ⟨Dg, 2*d + 2 + Q.size + 3⟩
  have hDs : D.size = Q.size + 6 := hDg
  let M := 2*d + 2 + Q.size + 4
  let Cg := Dg ++ (chain 0 f M d ++ (chain d f (M+d) d ++
    (xorG (2*d + 2 + Q.size + 3) (M+d-1) (M+d+d) ++ xorG (M+d+d+3) (M+d+d-1) (M+d+d+4))))
  have hCg : Cg.length = Q.size + 6 + 2*d + 8 := by
    simp only [Cg, List.length_append, length_chain, length_xorG, hDg]; omega
  let C : Circuit := ⟨Cg, M+d+d+4+3⟩
  have hCs : C.size = Q.size + 6 + 2*d + 8 := hCg
  have rbD : RB (2*d) Dg := by
    apply rb_append _ _ _ (by simp [pre2, RB])
    apply rb_append _ _ _ (rb_copy Q _ _ hrb _ hτ)
    rw [List.length_map, hs]
    exact rb_finG _ _ _ _ (by omega) (by omega) (by omega)
  have okD : ∀ g ∈ Dg, g.inputs.length ≤ 2 := by
    intro g hg
    simp only [Dg, List.mem_append] at hg
    rcases hg with hg | hg | hg
    · simp [pre2] at hg; rcases hg with rfl | rfl <;> simp
    · exact len_rel _ _ hfan g hg
    · exact (ok_finG _ _ _ _ g hg).2
  refine ⟨D, C, ⟨rbD, okD, ?_⟩, ⟨?_, ?_, ?_⟩, by omega, by omega, ?_, ?_, ?_⟩
  · show 2*d + 2 + Q.size + 3 < 2*d + D.size; omega
  · apply rb_append _ _ _ rbD
    rw [hDg, show 2*d + (Q.size+6) = M by simp only [M]; omega]
    apply rb_append _ _ _ (rb_chain _ _ _ (by omega) _)
    rw [length_chain]
    apply rb_append _ _ _ (rb_chain _ _ _ (by omega) _)
    rw [length_chain]
    apply rb_append _ _ _ (rb_xorG _ _ _ (by omega) (by omega))
    rw [length_xorG]
    exact rb_xorG _ _ _ (by omega) (by omega)
  · intro g hg
    change g ∈ Cg at hg
    simp only [Cg, List.mem_append] at hg
    rcases hg with hg | hg | hg | hg | hg
    · exact okD g hg
    · exact (ok_chain _ _ _ _ g hg).2
    · exact (ok_chain _ _ _ _ g hg).2
    · exact (ok_xorG _ _ _ g hg).2
    · exact (ok_xorG _ _ _ g hg).2
  · show M+d+d+4+3 < 2*d + C.size; omega
  · intro hF
    have okD' : ∀ g ∈ Dg, OkOp g := by
      intro g hg
      simp only [Dg, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · simp [pre2] at hg; rcases hg with rfl | rfl <;> simp [OkOp]
      · exact ok_rel _ _ hF g hg
      · exact ok_finG _ _ _ _ g hg
    refine ⟨okD', ?_⟩
    intro g hg
    change g ∈ Cg at hg
    simp only [Cg, List.mem_append] at hg
    rcases hg with hg | hg | hg | hg | hg
    · exact okD' g hg
    · exact ok_chain _ _ _ _ g hg
    · exact ok_chain _ _ _ _ g hg
    · exact ok_xorG _ _ _ g hg
    · exact ok_xorG _ _ _ g hg
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    have hx := length_t2 d i j
    have hx2 : (t2 d i j ++ [false, true]).length = 2*d+2 := by simp [hx]
    obtain ⟨e, -⟩ := copy_val Q (3*d) (2*d+2) hrb hout (t3 d r i j) _ (length_t3 d r i j) hx2
      (tauP d r.val) (by
        intro p hp
        refine ⟨hτ p hp, ?_⟩
        rw [t3_getD _ _ _ _ _ hp]
        unfold tauP
        split_ifs with h1 h2
        · rw [List.getD_append_right _ _ _ _ (by omega), hx, show 2*d+1-2*d = 1 by omega]
          simp [h2]
        · rw [List.getD_append_right _ _ _ _ (by omega), hx, show 2*d-2*d = 0 by omega]
          simp; omega
        · rw [List.getD_append _ _ _ _ (by omega), t2_getD _ _ _ _ (by omega), decide_eq_decide]
          omega)
    rw [Circuit.eval, wires_eq]
    show (run Dg (t2 d i j)).getD (2*d+2+Q.size+3) false = _
    simp only [Dg, run_append, run_pre2]
    set V1 := run (Q.gates.map (rel (emb (3*d) (2*d+2) (tauP d r.val)))) (t2 d i j ++ [false, true])
    have hV1 : V1.length = 2*d+2+Q.size := by rw [length_run, hx2, List.length_map]; rfl
    rw [finG_val' V1 _ _ _ _ hV1 (by omega) (by omega) (by omega), e,
      getD_run_lt _ _ r.val (by omega), getD_run_lt _ _ (d + r.val) (by omega),
      List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
      t2_getD _ _ _ _ (by omega), t2_getD _ _ _ _ (by omega)]
    have a1 : decide (r.val = i.val ∨ r.val = d + j.val) = decide (r.val = i.val) := by
      rw [decide_eq_decide]; omega
    have a2 : decide (d + r.val = i.val ∨ d + r.val = d + j.val) = decide (r.val = j.val) := by
      rw [decide_eq_decide]; omega
    rw [a1, a2]
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    have hx := length_t2 d i j
    rw [Circuit.eval, wires_eq]
    show (run Cg (t2 d i j)).getD (M+d+d+4+3) false = _
    simp only [Cg]
    rw [run_append Dg]
    have hDe : D.eval (t2 d i j) = (run Dg (t2 d i j)).getD (2*d+2+Q.size+3) false := rfl
    rw [hDe]
    set W0 := run Dg (t2 d i j) with hW0d
    have hW0 : W0.length = M := by rw [hW0d, length_run, hx, hDg]; simp only [M]; omega
    simp only [run_append]
    set W1 := run (chain 0 f M d) W0 with hW1d
    have hW1 : W1.length = M + d := by rw [hW1d, length_run, hW0, length_chain]
    have c1 := chain_val' 0 f W0 M d hW0 (by omega) (by omega)
    set W2 := run (chain d f (M+d) d) W1 with hW2d
    have hW2 : W2.length = M + d + d := by rw [hW2d, length_run, hW1, length_chain]
    have c2 := chain_val' d f W1 (M+d) d hW1 (by omega) (by omega)
    set W3 := run (xorG (2*d + 2 + Q.size + 3) (M+d-1) (M+d+d)) W2 with hW3d
    have hW3 : W3.length = M + d + d + 4 := by rw [hW3d, length_run, hW2, length_xorG]
    rw [xorG_val' W3 _ _ _ hW3 (by omega) (by omega),
      getD_run_lt _ W2 (M+d+d-1) (by omega), c2,
      xorG_val' W2 _ _ _ hW2 (by omega) (by omega),
      getD_run_lt _ W1 (2*d+2+Q.size+3) (by omega), getD_run_lt _ W0 (2*d+2+Q.size+3) (by omega),
      getD_run_lt _ W1 (M+d-1) (by omega), c1]
    rw [any_pick d f _ i.val hi (fun v hv => by
        rw [show W0.getD (0+v) false = (t2 d i j).getD (0+v) false from
          getD_run_lt _ _ _ (by omega), t2_getD _ _ _ _ (by omega), decide_eq_decide]
        omega),
      any_pick d f _ j.val hj (fun v hv => by
        rw [show W1.getD (d+v) false = W0.getD (d+v) false from getD_run_lt _ _ _ (by omega),
          show W0.getD (d+v) false = (t2 d i j).getD (d+v) false from
          getD_run_lt _ _ _ (by omega), t2_getD _ _ _ _ (by omega), decide_eq_decide]
        omega)]

theorem tri_id (a b c x y z : Bool) :
    Bool.xor (Bool.xor (Bool.xor a (Bool.xor x y)) (Bool.xor b (Bool.xor y z)))
      (Bool.xor c (Bool.xor z x)) = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

end PEqualNP.Outside.L_lib_2096

theorem PEqualNP.Outside.L_lib_2096 : ∀ d : Nat, 3 ≤ d →
  ∀ H : Fin d → Fin d → Bool,
  (∀ i, H i i = false) → (∀ i j, i ≠ j → H j i = !(H i j)) →
  let sw := fun (c : Fin d → Bool) (i j : Fin d) => Bool.xor (H i j) (Bool.xor (c i) (c j))
  let tri := fun (i j k : Fin d) => Bool.xor (H i j) (Bool.xor (H j k) (H k i))
  let legal := fun (blocks : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (blocks*d) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.output < blocks*d + C.size
  let tests2 := fun (i j : Fin d) => List.ofFn (fun x : Fin (2*d) =>
    decide (x.val = i.val ∨ x.val = d+j.val))
  let tests3 := fun (i j k : Fin d) => List.ofFn (fun x : Fin (3*d) =>
    decide (x.val = i.val ∨ x.val = d+j.val ∨ x.val = 2*d+k.val))
  let err2 := fun (G : Fin d → Fin d → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    Finset.univ.sum (fun i : Fin d => (Finset.univ.filter (fun j : Fin d =>
      i ≠ j ∧ C.eval (tests2 i j) ≠ G i j)).card)
  let err3 := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
      (Finset.univ.filter (fun k : Fin d => i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        C.eval (tests3 i j k) ≠ tri i j k)).card))
  (∀ c C, legal 2 C → ∃ Q, legal 3 Q ∧ Q.size ≤ 3*C.size+8 ∧
    (PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.FanInTwo Q) ∧
    err3 Q ≤ 3*(d-2)*err2 (sw c) C) ∧
  (∀ Q, legal 3 Q → ∃ r : Fin d, ∃ D C, legal 2 D ∧ legal 2 C ∧
    D.size ≤ Q.size+6 ∧ C.size ≤ D.size+2*d+8 ∧
    (PEqualNP.MetaComplexity.FanInTwo Q →
      PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.FanInTwo C) ∧
    d*err2 (sw (H r)) D ≤ err3 Q ∧ err2 H C = err2 (sw (H r)) D) := by
  intro d hd H hdiag htour sw tri legal tests2 tests3 err2 err3
  refine ⟨fun c C hC => ?_, fun Q hQ => ?_⟩
  · obtain ⟨hrb, hfan, hout⟩ := hC
    have hrb' := (PEqualNP.Outside.L_lib_2096.readsBack_iff _ _).1 hrb
    obtain ⟨Q, hQrb, hQfan, hQout, hQsize, hQF, hQe⟩ :=
      PEqualNP.Outside.L_lib_2096.part1 d C hrb' hfan hout
    refine ⟨Q, ⟨(PEqualNP.Outside.L_lib_2096.readsBack_iff _ _).2 hQrb, hQfan, hQout⟩,
      hQsize, hQF, ?_⟩
    have hQe' : ∀ i j k : Fin d, Q.eval (tests3 i j k) = Bool.xor (Bool.xor
        (C.eval (tests2 i j)) (C.eval (tests2 j k))) (C.eval (tests2 k i)) := hQe
    exact PEqualNP.Outside.L_lib_2096.count3
      (fun i j => i ≠ j ∧ C.eval (tests2 i j) ≠ sw c i j)
      (fun i j k => i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ Q.eval (tests3 i j k) ≠ tri i j k)
      (fun i j h => h.1) (by
        rintro i j k ⟨hij, hjk, hki, hne⟩
        by_cases e1 : C.eval (tests2 i j) = sw c i j
        · by_cases e2 : C.eval (tests2 j k) = sw c j k
          · by_cases e3 : C.eval (tests2 k i) = sw c k i
            · exfalso; apply hne; rw [hQe', e1, e2, e3]
              exact PEqualNP.Outside.L_lib_2096.tri_id _ _ _ _ _ _
            · exact Or.inr (Or.inr ⟨⟨hki, e3⟩, hjk, Ne.symm hij⟩)
          · exact Or.inr (Or.inl ⟨⟨hjk, e2⟩, hij, Ne.symm hki⟩)
        · exact Or.inl ⟨⟨hij, e1⟩, hki, Ne.symm hjk⟩)
  · obtain ⟨hrb, hfan, hout⟩ := hQ
    have hrb' := (PEqualNP.Outside.L_lib_2096.readsBack_iff _ _).1 hrb
    let Er : Fin d → ℕ := fun r => Finset.univ.sum (fun j : Fin d =>
      (Finset.univ.filter (fun k : Fin d => r ≠ j ∧ j ≠ k ∧ k ≠ r ∧
        Q.eval (tests3 r j k) ≠ tri r j k)).card)
    obtain ⟨r, hr⟩ := PEqualNP.Outside.L_lib_2096.exists_pivot (by omega) Er
    obtain ⟨D, C, ⟨hD1, hD2, hD3⟩, ⟨hC1, hC2, hC3⟩, hDs, hCs, hF, hDe, hCe⟩ :=
      PEqualNP.Outside.L_lib_2096.part2 d hd Q hrb' hfan hout r
        (fun v => if h : v < d then H r ⟨v, h⟩ else false)
    have hDe' : ∀ i j : Fin d, D.eval (tests2 i j) = (!(decide (r.val = i.val)) &&
        (decide (r.val = j.val) || !(Q.eval (tests3 r i j)))) := hDe
    have hCe' : ∀ i j : Fin d, C.eval (tests2 i j) =
        Bool.xor (Bool.xor (D.eval (tests2 i j)) (H r i)) (H r j) := by
      intro i j
      have := hCe i j
      simp only [i.isLt, j.isLt, dif_pos] at this
      exact this
    have herr : err2 (sw (H r)) D = Er r := by
      apply Finset.sum_congr rfl; intro i _
      congr 1; apply Finset.filter_congr; intro j _
      rw [hDe' i j]
      show (i ≠ j ∧ _ ≠ Bool.xor (H i j) (Bool.xor (H r i) (H r j))) ↔
        (r ≠ i ∧ i ≠ j ∧ j ≠ r ∧ Q.eval (tests3 r i j) ≠ Bool.xor (H r i) (Bool.xor (H i j) (H j r)))
      by_cases hri : r = i
      · subst hri; simp [hdiag]
      · by_cases hrj : r = j
        · subst hrj
          have h1 := htour r i hri
          simp [hdiag, h1, hri, Fin.val_inj]
        · by_cases hij : i = j
          · subst hij; simp
          · have h1 := htour r j hrj
            have hjr : ¬ j = r := fun h => hrj h.symm
            simp only [h1, Fin.val_inj, hri, hrj, hij, hjr, decide_false, Bool.not_false, Bool.true_and,
              Bool.false_or, ne_eq, not_false_eq_true, true_and]
            cases Q.eval (tests3 r i j) <;> cases H i j <;> cases H r i <;> cases H r j <;> simp
    have herr2 : err2 H C = err2 (sw (H r)) D := by
      apply Finset.sum_congr rfl; intro i _
      congr 1; apply Finset.filter_congr; intro j _
      rw [hCe' i j]
      show (i ≠ j ∧ _ ≠ H i j) ↔
        (i ≠ j ∧ D.eval (tests2 i j) ≠ Bool.xor (H i j) (Bool.xor (H r i) (H r j)))
      cases D.eval (tests2 i j) <;> cases H i j <;> cases H r i <;> cases H r j <;> simp
    refine ⟨r, D, C, ⟨(PEqualNP.Outside.L_lib_2096.readsBack_iff _ _).2 hD1, hD2, hD3⟩,
      ⟨(PEqualNP.Outside.L_lib_2096.readsBack_iff _ _).2 hC1, hC2, hC3⟩, hDs, hCs, hF, ?_, herr2⟩
    rw [herr]; exact hr
