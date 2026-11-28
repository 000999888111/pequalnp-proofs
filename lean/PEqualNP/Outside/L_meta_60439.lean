import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60439

open PEqualNP.CircuitLowerBounds

def tg : List ℕ := [34, 42, 46]

def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

def pt (S v : ℕ) : ℕ := Nat.lor S (Nat.shiftLeft 1 v)

def miss (S : ℕ) : ℕ :=
  Nat.add (cond (tb S 34) 0 1) (Nat.add (cond (tb S 42) 0 1) (cond (tb S 46) 0 1))

def upd (v : ℕ) : List ℕ → ℕ → ℕ
  | [], M => M
  | a :: s, M => upd v s (pt (pt M (Nat.land v a)) (Nat.lor v a))

def anyN (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | a :: l => cond (f a) true (anyN f l)

def univ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]

def can : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, S, _, _ => Nat.beq (miss S) 0
  | g + 1, s, S, M, n =>
    cond (Nat.beq (miss S) 0) true
     (cond (Nat.ble (miss S) (g + 1))
      (anyN (fun v =>
        cond (tb S v) false
          (cond (Nat.ble (miss (pt S v)) g)
            (cond (tb M v)
              (can g (v :: s) (pt S v) (upd v (v :: s) M) n)
              (cond (tb S (Nat.xor 63 v))
                (cond (Nat.beq n 0) false (can g (v :: s) (pt S v) (upd v (v :: s) M) (Nat.pred n)))
                false))
            false)) univ)
      false)

def gateN (V : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => 63
  | .and, [a] => V.getD a 0
  | .and, a :: b :: _ => V.getD a 0 &&& V.getD b 0
  | .or, [] => 0
  | .or, [a] => V.getD a 0
  | .or, a :: b :: _ => V.getD a 0 ||| V.getD b 0
  | .not, [] => 63
  | .not, a :: _ => 63 ^^^ V.getD a 0
  | _, _ => 0

def stepN (V : List ℕ) (g : Gate) : List ℕ := V ++ [gateN V g]

def okG (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def nc (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

theorem nc_le (g : Gate) (gs : List Gate) : nc gs ≤ nc (g :: gs) := by
  unfold nc PEqualNP.NotBracket.notCount
  simp only [List.filter_cons]; split <;> simp

theorem nc_not (g : Gate) (gs : List Gate) (h : g.op = .not) : nc (g :: gs) = nc gs + 1 := by
  unfold nc PEqualNP.NotBracket.notCount
  simp only [List.filter_cons]
  rw [ite_eq_left (by simpa using h)]; simp

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h : Nat.land (Nat.shiftRight m i) 1 = m / 2 ^ i % 2 := by
    change (m >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold tb
  rw [h, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem tb_pt (S v i : ℕ) : tb (pt S v) i = (tb S i || decide (v = i)) := by
  rw [tb_eq, tb_eq]
  change (S ||| 1 <<< v).testBit i = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem miss_cons (S v : ℕ) : miss S ≤ miss (pt S v) + 1 := by
  change (cond (tb S 34) 0 1) + ((cond (tb S 42) 0 1) + (cond (tb S 46) 0 1)) ≤
    (cond (tb (pt S v) 34) 0 1) + ((cond (tb (pt S v) 42) 0 1) + (cond (tb (pt S v) 46) 0 1)) + 1
  rw [tb_pt, tb_pt, tb_pt]
  by_cases h1 : v = 34
  · subst h1; cases tb S 34 <;> cases tb S 42 <;> cases tb S 46 <;> simp
  by_cases h2 : v = 42
  · subst h2; cases tb S 34 <;> cases tb S 42 <;> cases tb S 46 <;> simp
  by_cases h3 : v = 46
  · subst h3; cases tb S 34 <;> cases tb S 42 <;> cases tb S 46 <;> simp
  simp [h1, h2, h3]

theorem miss_zero (S : ℕ) (h : ∀ x ∈ tg, tb S x = true) : miss S = 0 := by
  unfold miss
  rw [h 34 (by simp [tg]), h 42 (by simp [tg]), h 46 (by simp [tg])]
  rfl

theorem iff_pt (s : List ℕ) (S v : ℕ) (h : ∀ a, tb S a = true ↔ a ∈ s) :
    ∀ a, tb (pt S v) a = true ↔ a ∈ v :: s := by
  intro a
  rw [tb_pt, Bool.or_eq_true, decide_eq_true_eq, h a, List.mem_cons]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

theorem step_sub (V s : List ℕ) (g : Gate) (hV : ∀ v ∈ V, v ∈ s) :
    ∀ v ∈ stepN V g, v ∈ gateN V g :: s := by
  intro v hv
  simp only [stepN, List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | hv
  · exact List.mem_cons_of_mem _ (hV v hv)
  · simp [hv]

theorem miss_le (gs : List Gate) : ∀ (V s : List ℕ) (S : ℕ), (∀ v ∈ V, v ∈ s) →
    (∀ a, tb S a = true ↔ a ∈ s) →
    (∀ x ∈ tg, x ∈ gs.foldl stepN V) → miss S ≤ gs.length := by
  induction gs with
  | nil =>
    intro V s S hV hS h
    rw [miss_zero S (fun x hx => (hS x).2 (hV x (h x hx)))]; simp
  | cons g gs ih =>
    intro V s S hV hS h
    have := ih (stepN V g) (gateN V g :: s) (pt S (gateN V g)) (step_sub V s g hV)
      (iff_pt s S _ hS) h
    have h2 := miss_cons S (gateN V g)
    simp only [List.length_cons]; omega

theorem upd_mono (v : ℕ) (s : List ℕ) : ∀ (M i : ℕ), tb M i = true → tb (upd v s M) i = true := by
  induction s with
  | nil => intro M i h; exact h
  | cons a s ih =>
    intro M i h
    refine ih _ i ?_
    rw [tb_pt, tb_pt, h]; simp

theorem upd_mem (v : ℕ) (s : List ℕ) : ∀ (M a : ℕ), a ∈ s →
    tb (upd v s M) (v &&& a) = true ∧ tb (upd v s M) (v ||| a) = true := by
  induction s with
  | nil => intro M a h; simp at h
  | cons b s ih =>
    intro M a h
    rcases List.mem_cons.1 h with h | h
    · subst h
      constructor
      · refine upd_mono v s _ _ ?_
        rw [tb_pt, tb_pt]
        change (tb M (v &&& a) || decide (v &&& a = v &&& a) || decide (v ||| a = v &&& a)) = true
        simp
      · refine upd_mono v s _ _ ?_
        rw [tb_pt, tb_pt]
        change (tb M (v ||| a) || decide (v &&& a = v ||| a) || decide (v ||| a = v ||| a)) = true
        simp
    · exact ih _ a h

theorem upd_inv (v : ℕ) (s : List ℕ) (M : ℕ)
    (hM : ∀ a ∈ s, ∀ b ∈ s, tb M (a &&& b) = true ∧ tb M (a ||| b) = true) :
    ∀ a ∈ v :: s, ∀ b ∈ v :: s,
      tb (upd v (v :: s) M) (a &&& b) = true ∧ tb (upd v (v :: s) M) (a ||| b) = true := by
  intro a ha b hb
  rcases List.mem_cons.1 ha with h | h
  · subst h; exact upd_mem a (a :: s) M b hb
  · rcases List.mem_cons.1 hb with h' | h'
    · subst h'
      rw [Nat.and_comm, Nat.or_comm]
      exact upd_mem b (b :: s) M a ha
    · exact ⟨upd_mono _ _ _ _ (hM a h b h').1, upd_mono _ _ _ _ (hM a h b h').2⟩

theorem anyN_true (f : ℕ → Bool) (l : List ℕ) (v : ℕ) (hv : v ∈ l) (h : f v = true) :
    anyN f l = true := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [anyN]
    rcases List.mem_cons.1 hv with h' | h'
    · subst h'; rw [h]; rfl
    · rw [ih h']; cases f a <;> rfl

theorem mem_univ (v : ℕ) (h : v < 64) : v ∈ univ := by
  unfold univ; interval_cases v <;> simp

theorem getD_mem (V s : List ℕ) (h0 : 0 ∈ s) (hV : ∀ v ∈ V, v ∈ s) (a : ℕ) : V.getD a 0 ∈ s := by
  by_cases h : a < V.length
  · rw [List.getD_eq_getElem _ _ h]; exact hV _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

theorem gate_cases (V s : List ℕ) (g : Gate) (hg : okG g) (h0 : 0 ∈ s) (h63 : 63 ∈ s)
    (hV : ∀ v ∈ V, v ∈ s) :
    gateN V g ∈ s ∨ (∃ a ∈ s, ∃ b ∈ s, gateN V g = a &&& b ∨ gateN V g = a ||| b) ∨
      (g.op = .not ∧ ∃ a ∈ s, gateN V g = 63 ^^^ a) := by
  obtain ⟨op, l⟩ := g
  obtain ⟨h, -⟩ := hg
  have m := getD_mem V s h0 hV
  simp only at h
  rcases h with h | h | h <;> subst h
  · match l with
    | [] => exact Or.inl h63
    | [a] => exact Or.inl (m a)
    | a :: b :: _ => exact Or.inr (Or.inl ⟨_, m a, _, m b, Or.inl rfl⟩)
  · match l with
    | [] => exact Or.inl h0
    | [a] => exact Or.inl (m a)
    | a :: b :: _ => exact Or.inr (Or.inl ⟨_, m a, _, m b, Or.inr rfl⟩)
  · match l with
    | [] => exact Or.inl h63
    | a :: _ => exact Or.inr (Or.inr ⟨rfl, _, m a, rfl⟩)

theorem lt64 (gs : List Gate) : ∀ (V : List ℕ), (∀ v ∈ V, v < 2 ^ 6) →
    ∀ v ∈ gs.foldl stepN V, v < 2 ^ 6 := by
  induction gs with
  | nil => intro V h; exact h
  | cons g gs ih =>
    intro V h
    refine ih (stepN V g) ?_
    intro v hv
    simp only [stepN, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · exact h v hv
    have m : ∀ a, V.getD a 0 < 2 ^ 6 := by
      intro a
      by_cases ha : a < V.length
      · rw [List.getD_eq_getElem _ _ ha]; exact h _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (by omega)]; norm_num
    rw [hv]
    unfold gateN
    split
    · norm_num
    · exact m _
    · exact Nat.and_lt_two_pow _ (m _)
    · norm_num
    · exact m _
    · exact Nat.or_lt_two_pow (m _) (m _)
    · norm_num
    · exact Nat.xor_lt_two_pow (by norm_num) (m _)
    · norm_num

theorem sound (gs : List Gate) : ∀ (g n : ℕ) (s V : List ℕ) (S M : ℕ), 0 ∈ s → 63 ∈ s →
    (∀ v ∈ V, v ∈ s) → (∀ v ∈ s, v < 2 ^ 6) → (∀ a, tb S a = true ↔ a ∈ s) →
    (∀ a ∈ s, ∀ b ∈ s, tb M (a &&& b) = true ∧ tb M (a ||| b) = true) →
    (∀ x ∈ gs, okG x) → gs.length ≤ g → nc gs ≤ n → (∀ x ∈ tg, x ∈ gs.foldl stepN V) →
    can g s S M n = true := by
  induction gs with
  | nil =>
    intro g n s V S M _ _ hV _ hS _ _ _ _ h
    have hm := miss_zero S (fun x hx => (hS x).2 (hV x (h x hx)))
    cases g <;> (rw [can, hm]; rfl)
  | cons gt gs ih =>
    intro g n s V S M h0 h63 hV hlt hS hM hok hlen hn h
    have hml := miss_le (gt :: gs) V s S hV hS h
    obtain _ | g := g
    · simp at hlen
    have hok' : ∀ x ∈ gs, okG x := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    have hlen' : gs.length ≤ g := by simpa using hlen
    have hncle : nc gs ≤ nc (gt :: gs) := nc_le gt gs
    by_cases hin : gateN V gt ∈ s
    · refine ih (g + 1) n s (stepN V gt) S M h0 h63 ?_ hlt hS hM hok' (by omega) (by omega) h
      intro v hv
      rcases List.mem_cons.1 (step_sub V s gt hV v hv) with h' | h'
      · rw [h']; exact hin
      · exact h'
    have hvlt : gateN V gt < 2 ^ 6 := by
      have hg : ∀ v ∈ V, v < 2 ^ 6 := fun v hv => hlt v (hV v hv)
      refine lt64 [gt] V hg _ ?_
      simp [stepN]
    have hlt' : ∀ v ∈ gateN V gt :: s, v < 2 ^ 6 := by
      intro v hv
      rcases List.mem_cons.1 hv with h' | h'
      · rw [h']; exact hvlt
      · exact hlt v h'
    have hrec : ∀ n', nc gs ≤ n' → can g (gateN V gt :: s) (pt S (gateN V gt))
        (upd (gateN V gt) (gateN V gt :: s) M) n' = true := fun n' hn' =>
      ih g n' _ (stepN V gt) _ _ (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h63)
        (step_sub V s gt hV) hlt' (iff_pt s S _ hS) (upd_inv _ s M hM) hok' hlen' hn' h
    have hmch : miss (pt S (gateN V gt)) ≤ g :=
      le_trans (miss_le gs (stepN V gt) (gateN V gt :: s) _ (step_sub V s gt hV)
        (iff_pt s S _ hS) h) hlen'
    have hSv : tb S (gateN V gt) = false := by
      rw [← Bool.not_eq_true, hS]; exact hin
    rw [can, Nat.ble_eq_true_of_le (le_trans hml hlen)]
    cases hz : Nat.beq (miss S) 0
    swap
    · rfl
    rw [cond_false, cond_true]
    refine anyN_true _ _ (gateN V gt) (mem_univ _ (by simpa using hvlt)) ?_
    simp only [hSv, Nat.ble_eq_true_of_le hmch, cond_false, cond_true]
    rcases gate_cases V s gt (hok gt (List.mem_cons_self ..)) h0 h63 hV with hc | hc | hc
    · exact absurd hc hin
    · obtain ⟨a, ha, b, hb, hab⟩ := hc
      have hMv : tb M (gateN V gt) = true := by
        rcases hab with hab | hab <;> rw [hab]
        · exact (hM a ha b hb).1
        · exact (hM a ha b hb).2
      rw [hMv, cond_true]
      exact hrec n (by omega)
    · obtain ⟨hop, a, ha, hab⟩ := hc
      have hnc : nc (gt :: gs) = nc gs + 1 := nc_not gt gs hop
      have hx : tb S (Nat.xor 63 (gateN V gt)) = true := by
        rw [hS, hab]
        change 63 ^^^ (63 ^^^ a) ∈ s
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; exact ha
      have hn0 : Nat.beq n 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      rw [hx, hn0, cond_true, cond_false]
      cases tb M (gateN V gt)
      · rw [cond_false]; exact hrec _ (by rw [Nat.pred_eq_sub_one]; omega)
      · rw [cond_true]; exact hrec n (by omega)

theorem getD_map (V : List ℕ) (t i : ℕ) :
    (V.map (fun v => v.testBit t)).getD i false = (V.getD i 0).testBit t := by
  by_cases h : i < V.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]; simp

theorem t63 (t : ℕ) (ht : t < 6) : (63 : ℕ).testBit t = true := by
  interval_cases t <;> decide

theorem gate_eval (V : List ℕ) (g : Gate) (hg : okG g) (t : ℕ) (ht : t < 6) :
    g.op.eval (g.inputs.map fun i => (V.map (fun v => v.testBit t)).getD i false) =
      (gateN V g).testBit t := by
  obtain ⟨op, l⟩ := g
  obtain ⟨h, hl⟩ := hg
  have e := t63 t ht
  simp only at h hl
  simp only [getD_map]
  rcases h with h | h | h <;> subst h
  · match l, hl with
    | [], _ => simp [GateOp.eval, gateN, e]
    | [a], _ => simp [GateOp.eval, gateN]
    | [a, b], _ => simp [GateOp.eval, gateN]
  · match l, hl with
    | [], _ => simp [GateOp.eval, gateN]
    | [a], _ => simp [GateOp.eval, gateN]
    | [a, b], _ => simp [GateOp.eval, gateN]
  · match l, hl with
    | [], _ => simp [GateOp.eval, gateN, e]
    | [a], _ => simp [GateOp.eval, gateN, e]
    | [a, b], _ => simp [GateOp.eval, gateN, e]

theorem wires_eq (t : ℕ) (ht : t < 6) (gs : List Gate) : ∀ (V : List ℕ), (∀ x ∈ gs, okG x) →
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (V.map (fun v => v.testBit t)) = (gs.foldl stepN V).map (fun v => v.testBit t) := by
  induction gs with
  | nil => intro V _; rfl
  | cons g gs ih =>
    intro V hok
    rw [List.foldl_cons, List.foldl_cons, gate_eval V g (hok g (List.mem_cons_self ..)) t ht,
      ← ih (stepN V g) (fun x hx => hok x (List.mem_cons_of_mem _ hx))]
    simp [stepN]

def V0 : List ℕ := [62, 60, 56, 48, 32, 0, 63]

set_option maxRecDepth 100000 in
theorem search_false : can 7 V0 15060318633198616577 15060318633198616577 2 = false := by decide +kernel

theorem start_iff (a : ℕ) : tb 15060318633198616577 a = true ↔ a ∈ V0 := by
  by_cases h : a < 64
  · revert a; decide +kernel
  · have h1 : tb 15060318633198616577 a = false := by
      rw [tb_eq]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 15060318633198616577 < 2 ^ 64)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1]
    simp only [Bool.false_eq_true, false_iff, V0, List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem start_M : ∀ a ∈ V0, ∀ b ∈ V0, tb 15060318633198616577 (a &&& b) = true ∧
    tb 15060318633198616577 (a ||| b) = true := by decide +kernel

theorem start_eq (t : Fin 6) :
    (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false, true] =
      V0.map (fun v => v.testBit t.val) := by
  revert t; decide +kernel

theorem target_mem (gs : List Gate) (p y : ℕ) (hy : y < 2 ^ 6) (hy0 : y ≠ 0)
    (h : ∀ t < 6, ((gs.foldl stepN V0).getD p 0).testBit t = y.testBit t) :
    y ∈ gs.foldl stepN V0 := by
  have hlt := lt64 gs V0 (by decide)
  have hx : (gs.foldl stepN V0).getD p 0 = y := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < 6
    · exact h t ht
    have hp : 2 ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hxl : (gs.foldl stepN V0).getD p 0 < 2 ^ 6 := by
      by_cases ha : p < (gs.foldl stepN V0).length
      · rw [List.getD_eq_getElem _ _ ha]; exact hlt _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (by omega)]; norm_num
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hxl hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hp)]
  by_cases ha : p < (gs.foldl stepN V0).length
  · rw [List.getD_eq_getElem _ _ ha] at hx; rw [← hx]; exact List.getElem_mem ha
  · rw [List.getD_eq_default _ _ (by omega)] at hx; exact absurd hx.symm hy0

end PEqualNP.Outside.L_meta_60439

open PEqualNP.Outside.L_meta_60439 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_60439 : (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (34 : Nat).testBit t.val ∧
    w.getD q.val false = (42 : Nat).testBit t.val ∧
    w.getD r.val false = (46 : Nat).testBit t.val)) := by
  rintro ⟨D, p, q, r, hF, -, hn, hs, hw⟩
  have hok : ∀ x ∈ D.gates, okG x := by
    intro x hx
    have := hF x hx
    simpa [okG] using this
  have hval : ∀ (t : ℕ) (ht : t < 6),
      (((D.gates.foldl stepN V0).getD p.val 0).testBit t = (34 : ℕ).testBit t) ∧
      (((D.gates.foldl stepN V0).getD q.val 0).testBit t = (42 : ℕ).testBit t) ∧
      (((D.gates.foldl stepN V0).getD r.val 0).testBit t = (46 : ℕ).testBit t) := by
    intro t ht
    have h := hw ⟨t, ht⟩
    simp only [start_eq ⟨t, ht⟩, Circuit.wires, wires_eq t ht D.gates V0 hok, getD_map] at h
    exact h
  have hc := sound D.gates 7 2 V0 V0 15060318633198616577 15060318633198616577 (by decide) (by decide)
    (fun _ h => h) (by decide) start_iff start_M hok hs hn (by
    intro x hx
    simp only [tg, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx <;> subst hx
    · exact target_mem D.gates p.val 34 (by norm_num) (by norm_num) (fun t ht => (hval t ht).1)
    · exact target_mem D.gates q.val 42 (by norm_num) (by norm_num) (fun t ht => (hval t ht).2.1)
    · exact target_mem D.gates r.val 46 (by norm_num) (by norm_num) (fun t ht => (hval t ht).2.2))
  rw [search_false] at hc
  exact absurd hc (by decide)
