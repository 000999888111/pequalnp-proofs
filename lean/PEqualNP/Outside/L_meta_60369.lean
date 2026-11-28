import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60369_aux

open PEqualNP.CircuitLowerBounds

def setOf (l : List Nat) : Nat := l.foldr (fun v acc => acc ||| 1 <<< v) 0

def vals (m : Nat) : List Nat := (List.range 64).filter m.testBit

def bin (m : Nat) : Nat :=
  setOf (63 :: (vals m).flatMap fun a => (vals m).flatMap fun b => [a &&& b, a ||| b])

def neg (m : Nat) : Nat := setOf ((vals m).map fun a => 63 ^^^ a)

def miss (tg : List Nat) (m : Nat) : Nat := (tg.filter fun c => !m.testBit c).length

def search (tg : List Nat) : Nat → Nat → Nat → Bool
  | 0, m, _ => decide (miss tg m ≤ 0)
  | l+1, m, nots => decide (miss tg m ≤ l+1) && (search tg l m nots ||
      (List.range 64).any fun v => !m.testBit v &&
        (((bin m).testBit v && search tg l (m ||| 1 <<< v) nots) ||
         (decide (0 < nots) && (neg m).testBit v && search tg l (m ||| 1 <<< v) (nots - 1))))

def m0 : Nat := setOf [62, 60, 56, 48, 32, 0, 63]

theorem bit_or (m v c : Nat) : (m ||| 1 <<< v).testBit c = (m.testBit c || decide (v = c)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_setOf (l : List Nat) (c : Nat) : (setOf l).testBit c = decide (c ∈ l) := by
  induction l with
  | nil => simp [setOf]
  | cons a t ih =>
    have : setOf (a :: t) = setOf t ||| 1 <<< a := rfl
    rw [this, bit_or, ih]
    by_cases h2 : a = c
    · subst h2; simp
    · by_cases h1 : c ∈ t <;> simp [h1, h2, show ¬ c = a from fun h => h2 h.symm]

theorem mem_vals {m a : Nat} (ha : a < 64) (h : m.testBit a = true) : a ∈ vals m := by
  simp [vals, ha, h]

theorem miss_le (tg : List Nat) (hn : tg.Nodup) (m v : Nat) :
    miss tg m ≤ miss tg (m ||| 1 <<< v) + 1 := by
  have key : ∀ l : List Nat, miss l m ≤ miss l (m ||| 1 <<< v) + l.count v := by
    intro l
    induction l with
    | nil => simp [miss]
    | cons a t ih =>
      simp only [miss, List.filter_cons, List.count_cons, bit_or] at ih ⊢
      cases h1 : m.testBit a <;> by_cases h2 : v = a <;>
        simp [h2, Ne.symm (a := v)] at ih ⊢ <;> omega
  have := key tg
  have := List.nodup_iff_count_le_one.mp hn v
  omega

theorem search_miss (tg : List Nat) : ∀ (l m n : Nat), search tg l m n = true → miss tg m ≤ l
  | 0, m, n, h => by simpa [search] using h
  | l+1, m, n, h => by
    simp only [search, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

theorem search_of_done (tg : List Nat) (m n : Nat) (h : miss tg m = 0) :
    ∀ l, search tg l m n = true
  | 0 => by simp [search, h]
  | l+1 => by simp [search, h, search_of_done tg m n h l]

def enc (f : Fin 6 → Bool) : Nat :=
  (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat + 16 * (f 4).toNat + 32 * (f 5).toNat

theorem enc_lt (f : Fin 6 → Bool) : enc f < 64 := by
  unfold enc
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> decide

theorem enc_and (f g : Fin 6 → Bool) : enc (fun t => f t && g t) = enc f &&& enc g := by
  simp only [enc]
  generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3
  generalize f 4 = a4; generalize f 5 = a5; generalize g 0 = b0; generalize g 1 = b1; generalize g 2 = b2
  generalize g 3 = b3; generalize g 4 = b4; generalize g 5 = b5
  revert a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5; decide

theorem enc_or (f g : Fin 6 → Bool) : enc (fun t => f t || g t) = enc f ||| enc g := by
  simp only [enc]
  generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3
  generalize f 4 = a4; generalize f 5 = a5; generalize g 0 = b0; generalize g 1 = b1; generalize g 2 = b2
  generalize g 3 = b3; generalize g 4 = b4; generalize g 5 = b5
  revert a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5; decide

theorem enc_not (f : Fin 6 → Bool) : enc (fun t => !f t) = 63 ^^^ enc f := by
  simp only [enc]
  generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3
  generalize f 4 = a4; generalize f 5 = a5
  revert a0 a1 a2 a3 a4 a5; decide

def col (W : Fin 6 → List Bool) (i : Nat) : Nat := enc fun t => (W t).getD i false

theorem gate_col (op : GateOp) (inputs : List Nat) (X : Fin 6 → Nat → Bool)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : inputs.length ≤ 2) :
    (enc fun t => op.eval (inputs.map (X t))) = 63 ∨
    (enc fun t => op.eval (inputs.map (X t))) = 0 ∨
    (∃ a b, (enc fun t => op.eval (inputs.map (X t))) = (enc fun t => X t a) &&& (enc fun t => X t b) ∨
      (enc fun t => op.eval (inputs.map (X t))) = (enc fun t => X t a) ||| (enc fun t => X t b)) ∨
      (op = GateOp.not ∧ ∃ a, (enc fun t => op.eval (inputs.map (X t))) = 63 ^^^ (enc fun t => X t a)) := by
  match inputs, hlen with
  | [], _ =>
    rcases hop with h | h | h <;> subst h
    · left; simp [GateOp.eval, enc]
    · right; left; simp [GateOp.eval, enc]
    · left; simp [GateOp.eval, enc]
  | [a], _ =>
    rcases hop with h | h | h <;> subst h
    · right; right; left; refine ⟨a, a, Or.inl ?_⟩
      simp [GateOp.eval]
    · right; right; left; refine ⟨a, a, Or.inl ?_⟩
      simp [GateOp.eval]
    · right; right; right; refine ⟨rfl, a, ?_⟩
      have : (fun t => GateOp.not.eval (List.map (X t) [a])) = fun t => !X t a := by
        funext t; simp [GateOp.eval]
      rw [this]; exact enc_not _
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h
    · right; right; left; refine ⟨a, b, Or.inl ?_⟩
      have : (fun t => GateOp.and.eval (List.map (X t) [a, b])) = fun t => X t a && X t b := by
        funext t; simp [GateOp.eval]
      rw [this]; exact enc_and _ _
    · right; right; left; refine ⟨a, b, Or.inr ?_⟩
      have : (fun t => GateOp.or.eval (List.map (X t) [a, b])) = fun t => X t a || X t b := by
        funext t; simp [GateOp.eval]
      rw [this]; exact enc_or _ _
    · right; right; right; refine ⟨rfl, a, ?_⟩
      have : (fun t => GateOp.not.eval (List.map (X t) [a, b])) = fun t => !X t a := by
        funext t; simp [GateOp.eval]
      rw [this]; exact enc_not _

def isNot (g : Gate) : Bool :=
  @decide (g.op = GateOp.not) (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem main (tg : List Nat) (hn : tg.Nodup) (gs : List Gate) :
    ∀ (left nots m : Nat) (W : Fin 6 → List Bool) (L : Nat), (∀ t, (W t).length = L) →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2) →
    (gs.filter isNot).length ≤ nots → gs.length ≤ left →
    (∀ i, m.testBit (col W i) = true) →
    (∀ c ∈ tg, ∃ p, col (fun t => gs.foldl stepW (W t)) p = c) →
    search tg left m nots = true := by
  induction gs with
  | nil =>
    intro left nots m W L _ _ _ _ hinv htg
    apply search_of_done
    simp only [miss, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨p, hp⟩ := htg c hc
    have := hinv p
    simp only [List.foldl_nil] at hp
    simp [← hp, this]
  | cons g gs ih =>
    intro left nots m W L hL hg hnot hlen hinv htg
    obtain ⟨l, rfl⟩ : ∃ l, left = l + 1 := ⟨left - 1, by simp at hlen; omega⟩
    have hlen' : gs.length ≤ l := by simpa using hlen
    have hg' := fun g' (h : g' ∈ gs) => hg g' (List.mem_cons_of_mem _ h)
    obtain ⟨hop, hil⟩ := hg g List.mem_cons_self
    let W1 : Fin 6 → List Bool := fun t => stepW (W t) g
    have hL1 : ∀ t, (W1 t).length = L + 1 := by intro t; simp [W1, stepW, hL t]
    have htg1 : ∀ c ∈ tg, ∃ p, col (fun t => gs.foldl stepW (W1 t)) p = c := htg
    let v := col W1 L
    have hv32 : v < 64 := enc_lt _
    have hcol : ∀ i, col W1 i = if i = L then v else col W i := by
      intro i
      by_cases hi : i = L
      · simp [hi, v]
      · simp only [hi, ite_false, col, W1, stepW]
        congr 1; funext t
        rcases Nat.lt_or_gt_of_ne hi with h | h
        · rw [List.getD_append _ _ _ _ (by rw [hL t]; exact h)]
        · rw [List.getD_eq_default _ _ (by simp [hL t]; omega),
            List.getD_eq_default _ _ (by rw [hL t]; omega)]
    have hzero : m.testBit 0 = true := by
      have := hinv L
      have h0 : col W L = 0 := by
        have e : ∀ t, (W t).getD L false = false :=
          fun t => List.getD_eq_default _ _ (by rw [hL t])
        have e' : (fun t => (W t).getD L false) = fun _ => false := funext e
        show enc (fun t => (W t).getD L false) = 0
        rw [e']; rfl
      rwa [h0] at this
    have hnot_le : (gs.filter isNot).length ≤ nots := by
      refine le_trans ?_ hnot
      simp only [List.filter_cons]; split <;> simp
    by_cases hin : m.testBit v = true
    · have h1 : search tg l m nots = true := by
        refine ih l nots m W1 (L + 1) hL1 hg' hnot_le hlen' ?_ htg1
        intro i; rw [hcol]; split
        · exact hin
        · exact hinv i
      have := search_miss tg _ _ _ h1
      simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      exact ⟨by omega, Or.inl h1⟩
    · have hinv1 : ∀ i, (m ||| 1 <<< v).testBit (col W1 i) = true := by
        intro i; rw [hcol, bit_or]; split
        · simp
        · simp [hinv i]
      have hmiss := miss_le tg hn m v
      have hv : v = enc fun t => g.op.eval (g.inputs.map fun i => (W t).getD i false) := by
        simp only [v, col, W1, stepW]
        congr 1; funext t
        rw [← hL t]; simp
      have hcl := gate_col g.op g.inputs (fun t i => (W t).getD i false) hop hil
      beta_reduce at hcl
      rw [← hv] at hcl
      have hbin : ∀ a b, (bin m).testBit (col W a &&& col W b) = true ∧
          (bin m).testBit (col W a ||| col W b) = true := by
        intro a b
        have ha : col W a ∈ vals m := mem_vals (enc_lt _) (hinv a)
        have hb : col W b ∈ vals m := mem_vals (enc_lt _) (hinv b)
        simp only [bin, testBit_setOf, decide_eq_true_eq, List.mem_cons, List.mem_flatMap]
        exact ⟨Or.inr ⟨_, ha, _, hb, Or.inl rfl⟩,
          Or.inr ⟨_, ha, _, hb, Or.inr (Or.inl rfl)⟩⟩
      have finish_bin : (bin m).testBit v = true → search tg (l + 1) m nots = true := by
        intro hb
        have h1 := ih l nots _ W1 (L + 1) hL1 hg' hnot_le hlen' hinv1 htg1
        have := search_miss tg _ _ _ h1
        simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
          List.mem_range]
        refine ⟨by omega, Or.inr ⟨v, hv32, ?_, Or.inl ⟨hb, h1⟩⟩⟩
        simpa using hin
      rcases hcl with h | h | ⟨a, b, h | h⟩ | ⟨hopn, a, h⟩
      · apply finish_bin; rw [h]; simp [bin, testBit_setOf]
      · rw [h] at hin; exact absurd hzero hin
      · apply finish_bin; change v = col W a &&& col W b at h; rw [h]; exact (hbin a b).1
      · apply finish_bin; change v = col W a ||| col W b at h; rw [h]; exact (hbin a b).2
      · change v = 63 ^^^ col W a at h
        have hnots : (gs.filter isNot).length ≤ nots - 1 ∧
            0 < nots := by
          have : isNot g = true := by simp [isNot, hopn]
          simp only [List.filter_cons, this, ite_true, List.length_cons] at hnot
          omega
        have h1 := ih l (nots - 1) _ W1 (L + 1) hL1 hg' hnots.1 hlen' hinv1 htg1
        have := search_miss tg _ _ _ h1
        have hneg : (neg m).testBit v = true := by
          simp only [neg, testBit_setOf, decide_eq_true_eq, List.mem_map]
          exact ⟨_, mem_vals (enc_lt _) (hinv a), h.symm⟩
        simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
          List.mem_range]
        refine ⟨by omega, Or.inr ⟨v, hv32, ?_, Or.inr ⟨⟨hnots.2, hneg⟩, h1⟩⟩⟩
        simpa using hin

def xs (t : Fin 6) : List Bool :=
  (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false, true]

theorem inv0 : ∀ i, m0.testBit (col xs i) = true := by
  intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | n + 7 =>
    have : col xs (n + 7) = 0 := by
      simp [col, enc, xs]
    rw [this]; decide

theorem no_circuit (tg : List Nat) (hn : tg.Nodup) (k nots : Nat)
    (hs : search tg k m0 nots = false) (D : Circuit)
    (hF : PEqualNP.MetaComplexity.FanInTwo D) (hN : PEqualNP.NotBracket.notCount D ≤ nots)
    (hk : D.size ≤ k) (htg : ∀ c ∈ tg, ∃ p, col (fun t => D.wires (xs t)) p = c) : False := by
  have := main tg hn D.gates k nots m0 xs 7 (by intro t; simp [xs]) ?_ hN hk inv0 htg
  · rw [hs] at this; exact absurd this (by decide)
  · intro g hg
    obtain ⟨h1, h2⟩ := hF g hg
    refine ⟨?_, h2⟩
    simpa using h1

theorem col_eq (W : Fin 6 → List Bool) (p c : Nat)
    (h : ∀ t : Fin 6, (W t).getD p false = c.testBit t.val) (hc : c < 64) : col W p = c := by
  have : col W p = enc fun t => c.testBit t.val := by
    simp only [col]; congr 1; funext t; exact h t
  rw [this]
  have : ∀ c < 64, (enc fun t => c.testBit t.val) = c := by decide
  exact this c hc

def br (tg : List Nat) (l m n v : Nat) : Bool := !m.testBit v &&
  (((bin m).testBit v && search tg l (m ||| 1 <<< v) n) ||
    (decide (0 < n) && (neg m).testBit v && search tg l (m ||| 1 <<< v) (n - 1)))

theorem br_off (tg : List Nat) (l m n v : Nat)
    (a : (bin m).testBit v = true → search tg l (m ||| 1 <<< v) n = false)
    (b : (decide (0 < n) && (neg m).testBit v) = true → search tg l (m ||| 1 <<< v) (n - 1) = false) :
    br tg l m n v = false := by
  unfold br
  cases h1 : (bin m).testBit v <;> cases h2 : (decide (0 < n) && (neg m).testBit v) <;> simp_all

theorem node (tg : List Nat) (l m n : Nat) (L : List Nat)
    (rest : ((List.range 64).all fun v => L.contains v || m.testBit v ||
      (!(bin m).testBit v && !(decide (0 < n) && (neg m).testBit v))) = true)
    (h0 : search tg l m n = false) (hL : ∀ v ∈ L, br tg l m n v = false) : search tg (l + 1) m n = false := by
  have h : ((List.range 64).any (br tg l m n)) = false := by
    rw [List.any_eq_false]
    intro v hv
    by_cases hm : v ∈ L
    · simp [hL v hm]
    · have r := List.all_eq_true.mp rest v hv
      have c : L.contains v = false := by simpa using hm
      rw [c, Bool.false_or] at r
      unfold br
      cases h1 : m.testBit v <;> cases h2 : (bin m).testBit v <;>
        cases h3 : (decide (0 < n) && (neg m).testBit v) <;> simp_all
  have e : search tg (l + 1) m n = (decide (miss tg m ≤ l + 1) && (search tg l m n || (List.range 64).any (br tg l m n))) := rfl
  rw [e, h0, h]
  simp

theorem s0 : search [9, 14, 45] 4 15060318633198616577 2 = false := by decide +kernel

theorem s1 : search [9, 14, 45] 4 15060318633198616579 1 = false := by decide +kernel

theorem s2 : search [9, 14, 45] 4 15060318633198616585 1 = false := by decide +kernel

theorem s3 : search [9, 14, 45] 4 15060318633198616705 1 = false := by decide +kernel

theorem s4 : search [9, 14, 45] 4 15060318633198649345 1 = false := by decide +kernel

theorem s5 : search [9, 14, 45] 4 15060318635346100225 1 = false := by decide +kernel

theorem s6 : search [9, 14, 45] 5 15060318633198616577 2 = false := node [9, 14, 45] 4 15060318633198616577 2 [1, 3, 7, 15, 31] (by decide +kernel) s0
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616577 2 1 (fun h => absurd h (by decide +kernel)) (fun _ => s1), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616577 2 3 (fun h => absurd h (by decide +kernel)) (fun _ => s2), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616577 2 7 (fun h => absurd h (by decide +kernel)) (fun _ => s3), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616577 2 15 (fun h => absurd h (by decide +kernel)) (fun _ => s4), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616577 2 31 (fun h => absurd h (by decide +kernel)) (fun _ => s5), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)

theorem s7 : search [9, 14, 45] 4 15060318633198616587 0 = false := by decide +kernel

theorem s8 : search [9, 14, 45] 4 15060318633198616707 0 = false := by decide +kernel

theorem s9 : search [9, 14, 45] 4 15060318633198649347 0 = false := by decide +kernel

theorem s10 : search [9, 14, 45] 4 15060318635346100227 0 = false := by decide +kernel

theorem s11 : search [9, 14, 45] 4 15060318641788551171 1 = false := by decide +kernel

theorem s12 : search [9, 14, 45] 4 15060881583152037891 1 = false := by decide +kernel

theorem s13 : search [9, 14, 45] 4 15204433821274472451 1 = false := by decide +kernel

theorem s14 : search [9, 14, 45] 4 17366161642412310531 1 = false := by decide +kernel

theorem s15 : search [9, 14, 45] 5 15060318633198616579 1 = false := node [9, 14, 45] 4 15060318633198616579 1 [3, 7, 15, 31, 33, 49, 57, 61] (by decide +kernel) s1
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s7), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s8), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s9), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s10), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 33 (fun _ => s11) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 49 (fun _ => s12) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 57 (fun _ => s13) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616579 1 61 (fun _ => s14) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s16 : search [9, 14, 45] 4 15060318633198616589 1 = false := by decide +kernel

theorem s17 : search [9, 14, 45] 4 15060318633198616713 0 = false := by decide +kernel

theorem s18 : search [9, 14, 45] 4 15060318633198649353 0 = false := by decide +kernel

theorem s19 : search [9, 14, 45] 4 15060318635346100233 0 = false := by decide +kernel

theorem s20 : search [9, 14, 45] 4 15060318667558354953 1 = false := by decide +kernel

theorem s21 : search [9, 14, 45] 4 15062570433012301833 1 = false := by decide +kernel

theorem s22 : search [9, 14, 45] 4 15636779385502040073 1 = false := by decide +kernel

theorem s23 : search [9, 14, 45] 5 15060318633198616585 1 = false := node [9, 14, 45] 4 15060318633198616585 1 [1, 2, 7, 15, 31, 35, 51, 59] (by decide +kernel) s2
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s7), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 2 (fun _ => s16) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s17), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s18), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s19), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 35 (fun _ => s20) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 51 (fun _ => s21) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616585 1 59 (fun _ => s22) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s24 : search [9, 14, 45] 4 15060318633198616721 1 = false := by decide +kernel

theorem s25 : search [9, 14, 45] 4 15060318633198616769 1 = false := by decide +kernel

theorem s26 : search [9, 14, 45] 4 15060318633198649473 0 = false := by decide +kernel

theorem s27 : search [9, 14, 45] 4 15060318635346100353 0 = false := by decide +kernel

theorem s28 : search [9, 14, 45] 4 15060319182954430593 1 = false := by decide +kernel

theorem s29 : search [9, 14, 45] 4 15096347430217580673 1 = false := by decide +kernel

theorem s30 : search [9, 14, 45] 5 15060318633198616705 1 = false := node [9, 14, 45] 4 15060318633198616705 1 [1, 3, 4, 6, 15, 31, 39, 55] (by decide +kernel) s3
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s8), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s17), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 4 (fun _ => s24) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 6 (fun _ => s25) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s26), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s27), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 39 (fun _ => s28) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616705 1 55 (fun _ => s29) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s31 : search [9, 14, 45] 4 15060318633198649601 1 = false := by decide +kernel

theorem s32 : search [9, 14, 45] 4 15060318633198653441 1 = false := by decide +kernel

theorem s33 : search [9, 14, 45] 4 15060318633198665729 1 = false := by decide +kernel

theorem s34 : search [9, 14, 45] 4 15060318635346132993 0 = false := by decide +kernel

theorem s35 : search [9, 14, 45] 4 15060459370687004673 1 = false := by decide +kernel

theorem s36 : search [9, 14, 45] 5 15060318633198649345 1 = false := node [9, 14, 45] 4 15060318633198649345 1 [1, 3, 7, 8, 12, 14, 31, 47] (by decide +kernel) s4
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s9), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s18), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s26), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 8 (fun _ => s31) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 12 (fun _ => s32) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 14 (fun _ => s33) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s34), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649345 1 47 (fun _ => s35) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s37 : search [9, 14, 45] 4 15060318635346165761 1 = false := by decide +kernel

theorem s38 : search [9, 14, 45] 4 15060318635362877441 1 = false := by decide +kernel

theorem s39 : search [9, 14, 45] 4 15060318635614535681 1 = false := by decide +kernel

theorem s40 : search [9, 14, 45] 4 15060318636419842049 1 = false := by decide +kernel

theorem s41 : search [9, 14, 45] 5 15060318635346100225 1 = false := node [9, 14, 45] 4 15060318635346100225 1 [1, 3, 7, 15, 16, 24, 28, 30] (by decide +kernel) s5
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s10), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s19), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s27), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s34), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 16 (fun _ => s37) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 24 (fun _ => s38) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 28 (fun _ => s39) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100225 1 30 (fun _ => s40) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s42 : search [9, 14, 45] 6 15060318633198616577 2 = false := node [9, 14, 45] 5 15060318633198616577 2 [1, 3, 7, 15, 31] (by decide +kernel) s6
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616577 2 1 (fun h => absurd h (by decide +kernel)) (fun _ => s15), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616577 2 3 (fun h => absurd h (by decide +kernel)) (fun _ => s23), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616577 2 7 (fun h => absurd h (by decide +kernel)) (fun _ => s30), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616577 2 15 (fun h => absurd h (by decide +kernel)) (fun _ => s36), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616577 2 31 (fun h => absurd h (by decide +kernel)) (fun _ => s41), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)

theorem s43 : search [9, 14, 45] 4 15060318633198616591 0 = false := by decide +kernel

theorem s44 : search [9, 14, 45] 4 15060318641788551179 0 = false := by decide +kernel

theorem s45 : search [9, 14, 45] 4 15060318667558354955 0 = false := by decide +kernel

theorem s46 : search [9, 14, 45] 4 15060881583152037899 0 = false := by decide +kernel

theorem s47 : search [9, 14, 45] 4 15062570433012301835 0 = false := by decide +kernel

theorem s48 : search [9, 14, 45] 4 15204433821274472459 0 = false := by decide +kernel

theorem s49 : search [9, 14, 45] 4 15636779385502040075 0 = false := by decide +kernel

theorem s50 : search [9, 14, 45] 4 17366161642412310539 0 = false := by decide +kernel

theorem s51 : search [9, 14, 45] 5 15060318633198616587 0 = false := node [9, 14, 45] 4 15060318633198616587 0 [2, 33, 35, 49, 51, 57, 59, 61] (by decide +kernel) s7
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 2 (fun _ => s43) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 33 (fun _ => s44) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 35 (fun _ => s45) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 49 (fun _ => s46) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 51 (fun _ => s47) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 57 (fun _ => s48) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 59 (fun _ => s49) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616587 0 61 (fun _ => s50) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s52 : search [9, 14, 45] 4 15060318633198616723 0 = false := by decide +kernel

theorem s53 : search [9, 14, 45] 4 15060318633198616771 0 = false := by decide +kernel

theorem s54 : search [9, 14, 45] 4 15060318641788551299 0 = false := by decide +kernel

theorem s55 : search [9, 14, 45] 4 15060319182954430595 0 = false := by decide +kernel

theorem s56 : search [9, 14, 45] 4 15060881583152038019 0 = false := by decide +kernel

theorem s57 : search [9, 14, 45] 4 15096347430217580675 0 = false := by decide +kernel

theorem s58 : search [9, 14, 45] 4 15204433821274472579 0 = false := by decide +kernel

theorem s59 : search [9, 14, 45] 4 17366161642412310659 0 = false := by decide +kernel

theorem s60 : search [9, 14, 45] 5 15060318633198616707 0 = false := node [9, 14, 45] 4 15060318633198616707 0 [4, 6, 33, 39, 49, 55, 57, 61] (by decide +kernel) s8
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 4 (fun _ => s52) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 6 (fun _ => s53) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 33 (fun _ => s54) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 39 (fun _ => s55) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 49 (fun _ => s56) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 55 (fun _ => s57) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 57 (fun _ => s58) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616707 0 61 (fun _ => s59) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s61 : search [9, 14, 45] 4 15060318633198649603 0 = false := by decide +kernel

theorem s62 : search [9, 14, 45] 4 15060318633198653443 0 = false := by decide +kernel

theorem s63 : search [9, 14, 45] 4 15060318633198665731 0 = false := by decide +kernel

theorem s64 : search [9, 14, 45] 4 15060318641788583939 0 = false := by decide +kernel

theorem s65 : search [9, 14, 45] 4 15060459370687004675 0 = false := by decide +kernel

theorem s66 : search [9, 14, 45] 4 15060881583152070659 0 = false := by decide +kernel

theorem s67 : search [9, 14, 45] 4 15204433821274505219 0 = false := by decide +kernel

theorem s68 : search [9, 14, 45] 4 17366161642412343299 0 = false := by decide +kernel

theorem s69 : search [9, 14, 45] 5 15060318633198649347 0 = false := node [9, 14, 45] 4 15060318633198649347 0 [8, 12, 14, 33, 47, 49, 57, 61] (by decide +kernel) s9
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 8 (fun _ => s61) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 12 (fun _ => s62) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 14 (fun _ => s63) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 33 (fun _ => s64) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 47 (fun _ => s65) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 49 (fun _ => s66) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 57 (fun _ => s67) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649347 0 61 (fun _ => s68) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s70 : search [9, 14, 45] 4 15060318635346165763 0 = false := by decide +kernel

theorem s71 : search [9, 14, 45] 4 15060318635362877443 0 = false := by decide +kernel

theorem s72 : search [9, 14, 45] 4 15060318635614535683 0 = false := by decide +kernel

theorem s73 : search [9, 14, 45] 4 15060318636419842051 0 = false := by decide +kernel

theorem s74 : search [9, 14, 45] 4 15060318643936034819 0 = false := by decide +kernel

theorem s75 : search [9, 14, 45] 4 15060881585299521539 0 = false := by decide +kernel

theorem s76 : search [9, 14, 45] 4 15204433823421956099 0 = false := by decide +kernel

theorem s77 : search [9, 14, 45] 4 17366161644559794179 0 = false := by decide +kernel

theorem s78 : search [9, 14, 45] 5 15060318635346100227 0 = false := node [9, 14, 45] 4 15060318635346100227 0 [16, 24, 28, 30, 33, 49, 57, 61] (by decide +kernel) s10
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 16 (fun _ => s70) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 24 (fun _ => s71) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 28 (fun _ => s72) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 30 (fun _ => s73) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 33 (fun _ => s74) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 49 (fun _ => s75) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 57 (fun _ => s76) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100227 0 61 (fun _ => s77) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s79 : search [9, 14, 45] 4 15060318642862292995 0 = false := by decide +kernel

theorem s80 : search [9, 14, 45] 4 15060881591741972483 1 = false := by decide +kernel

theorem s81 : search [9, 14, 45] 4 15204433829864407043 1 = false := by decide +kernel

theorem s82 : search [9, 14, 45] 4 17366161651002245123 1 = false := by decide +kernel

theorem s83 : search [9, 14, 45] 5 15060318641788551171 1 = false := node [9, 14, 45] 4 15060318641788551171 1 [3, 7, 15, 30, 31, 49, 57, 61] (by decide +kernel) s11
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s44), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s54), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s64), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 30 (fun h => absurd h (by decide +kernel)) (fun _ => s79), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s74), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 49 (fun _ => s80) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 57 (fun _ => s81) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318641788551171 1 61 (fun _ => s82) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s84 : search [9, 14, 45] 4 15060881583152054275 0 = false := by decide +kernel

theorem s85 : search [9, 14, 45] 4 15204996771227893763 1 = false := by decide +kernel

theorem s86 : search [9, 14, 45] 4 17366724592365731843 1 = false := by decide +kernel

theorem s87 : search [9, 14, 45] 5 15060881583152037891 1 = false := node [9, 14, 45] 4 15060881583152037891 1 [3, 7, 14, 15, 31, 33, 57, 61] (by decide +kernel) s12
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s46), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s56), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 14 (fun h => absurd h (by decide +kernel)) (fun _ => s84), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s66), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s75), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 33 (fun _ => s80) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 57 (fun _ => s85) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060881583152037891 1 61 (fun _ => s86) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s88 : search [9, 14, 45] 4 15204433821274472515 0 = false := by decide +kernel

theorem s89 : search [9, 14, 45] 4 17510276830488166403 1 = false := by decide +kernel

theorem s90 : search [9, 14, 45] 5 15204433821274472451 1 = false := node [9, 14, 45] 4 15204433821274472451 1 [3, 6, 7, 15, 31, 33, 49, 61] (by decide +kernel) s13
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s48), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 6 (fun h => absurd h (by decide +kernel)) (fun _ => s88), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s58), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s67), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s76), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 33 (fun _ => s81) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 49 (fun _ => s85) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15204433821274472451 1 61 (fun _ => s89) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s91 : search [9, 14, 45] 4 17366161642412310535 0 = false := by decide +kernel

theorem s92 : search [9, 14, 45] 5 17366161642412310531 1 = false := node [9, 14, 45] 4 17366161642412310531 1 [2, 3, 7, 15, 31, 33, 49, 57] (by decide +kernel) s14
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 2 (fun h => absurd h (by decide +kernel)) (fun _ => s91), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s50), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s59), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s68), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s77), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 33 (fun _ => s82) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 49 (fun _ => s86) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 17366161642412310531 1 57 (fun _ => s89) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s93 : search [9, 14, 45] 6 15060318633198616579 1 = false := node [9, 14, 45] 5 15060318633198616579 1 [3, 7, 15, 31, 33, 49, 57, 61] (by decide +kernel) s15
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s51), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s60), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s69), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s78), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 33 (fun _ => s83) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 49 (fun _ => s87) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 57 (fun _ => s90) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616579 1 61 (fun _ => s92) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s94 : search [9, 14, 45] 4 15060318633198616717 0 = false := by decide +kernel

theorem s95 : search [9, 14, 45] 4 15060318633198649357 0 = false := by decide +kernel

theorem s96 : search [9, 14, 45] 4 15060318635346100237 0 = false := by decide +kernel

theorem s97 : search [9, 14, 45] 4 15060318650378485773 1 = false := by decide +kernel

theorem s98 : search [9, 14, 45] 4 15060318667558354957 1 = false := by decide +kernel

theorem s99 : search [9, 14, 45] 4 15061444533105459213 1 = false := by decide +kernel

theorem s100 : search [9, 14, 45] 4 15062570433012301837 1 = false := by decide +kernel

theorem s101 : search [9, 14, 45] 4 15348549009350328333 1 = false := by decide +kernel

theorem s102 : search [9, 14, 45] 4 15636779385502040077 1 = false := by decide +kernel

theorem s103 : search [9, 14, 45] 4 17366161642412310541 0 = false := by decide +kernel

theorem s104 : search [9, 14, 45] 5 15060318633198616589 1 = false := node [9, 14, 45] 4 15060318633198616589 1 [1, 7, 15, 31, 34, 35, 50, 51, 58, 59, 61] (by decide +kernel) s16
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s43), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s94), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s95), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s96), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 34 (fun _ => s97) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 35 (fun _ => s98) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 50 (fun _ => s99) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 51 (fun _ => s100) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 58 (fun _ => s101) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 59 (fun _ => s102) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616589 1 61 (fun h => absurd h (by decide +kernel)) (fun _ => s103), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s105 : search [9, 14, 45] 4 15060318633198616729 0 = false := by decide +kernel

theorem s106 : search [9, 14, 45] 4 15060318633198616777 0 = false := by decide +kernel

theorem s107 : search [9, 14, 45] 4 15060318667558355081 0 = false := by decide +kernel

theorem s108 : search [9, 14, 45] 4 15060319182954430601 0 = false := by decide +kernel

theorem s109 : search [9, 14, 45] 4 15062570433012301961 0 = false := by decide +kernel

theorem s110 : search [9, 14, 45] 4 15096347430217580681 0 = false := by decide +kernel

theorem s111 : search [9, 14, 45] 4 15636779385502040201 0 = false := by decide +kernel

theorem s112 : search [9, 14, 45] 5 15060318633198616713 0 = false := node [9, 14, 45] 4 15060318633198616713 0 [2, 4, 6, 35, 39, 51, 55, 59] (by decide +kernel) s17
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 2 (fun _ => s94) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 4 (fun _ => s105) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 6 (fun _ => s106) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 35 (fun _ => s107) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 39 (fun _ => s108) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 51 (fun _ => s109) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 55 (fun _ => s110) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616713 0 59 (fun _ => s111) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s113 : search [9, 14, 45] 4 15060318633198649609 0 = false := by decide +kernel

theorem s114 : search [9, 14, 45] 4 15060318633198653449 0 = false := by decide +kernel

theorem s115 : search [9, 14, 45] 4 15060318633198665737 0 = false := by decide +kernel

theorem s116 : search [9, 14, 45] 4 15060318667558387721 0 = false := by decide +kernel

theorem s117 : search [9, 14, 45] 4 15060459370687004681 0 = false := by decide +kernel

theorem s118 : search [9, 14, 45] 4 15062570433012334601 0 = false := by decide +kernel

theorem s119 : search [9, 14, 45] 4 15636779385502072841 0 = false := by decide +kernel

theorem s120 : search [9, 14, 45] 5 15060318633198649353 0 = false := node [9, 14, 45] 4 15060318633198649353 0 [2, 8, 12, 14, 35, 47, 51, 59] (by decide +kernel) s18
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 2 (fun _ => s95) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 8 (fun _ => s113) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 12 (fun _ => s114) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 14 (fun _ => s115) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 35 (fun _ => s116) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 47 (fun _ => s117) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 51 (fun _ => s118) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649353 0 59 (fun _ => s119) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s121 : search [9, 14, 45] 4 15060318635346165769 0 = false := by decide +kernel

theorem s122 : search [9, 14, 45] 4 15060318635362877449 0 = false := by decide +kernel

theorem s123 : search [9, 14, 45] 4 15060318635614535689 0 = false := by decide +kernel

theorem s124 : search [9, 14, 45] 4 15060318636419842057 0 = false := by decide +kernel

theorem s125 : search [9, 14, 45] 4 15060318669705838601 0 = false := by decide +kernel

theorem s126 : search [9, 14, 45] 4 15062570435159785481 0 = false := by decide +kernel

theorem s127 : search [9, 14, 45] 4 15636779387649523721 0 = false := by decide +kernel

theorem s128 : search [9, 14, 45] 5 15060318635346100233 0 = false := node [9, 14, 45] 4 15060318635346100233 0 [2, 16, 24, 28, 30, 35, 51, 59] (by decide +kernel) s19
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 2 (fun _ => s96) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 16 (fun _ => s121) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 24 (fun _ => s122) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 28 (fun _ => s123) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 30 (fun _ => s124) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 35 (fun _ => s125) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 51 (fun _ => s126) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100233 0 59 (fun _ => s127) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s129 : search [9, 14, 45] 4 15060318667826790409 0 = false := by decide +kernel

theorem s130 : search [9, 14, 45] 4 15060318684738224137 1 = false := by decide +kernel

theorem s131 : search [9, 14, 45] 4 15062570467372040201 1 = false := by decide +kernel

theorem s132 : search [9, 14, 45] 4 15636779419861778441 1 = false := by decide +kernel

theorem s133 : search [9, 14, 45] 5 15060318667558354953 1 = false := node [9, 14, 45] 4 15060318667558354953 1 [1, 2, 7, 15, 28, 31, 34, 51, 59] (by decide +kernel) s20
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s45), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 2 (fun _ => s98) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s107), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s116), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 28 (fun h => absurd h (by decide +kernel)) (fun _ => s129), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s125), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 34 (fun _ => s130) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 51 (fun _ => s131) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318667558354953 1 59 (fun _ => s132) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s134 : search [9, 14, 45] 4 15062570433012305929 0 = false := by decide +kernel

theorem s135 : search [9, 14, 45] 4 15063696332919144457 1 = false := by decide +kernel

theorem s136 : search [9, 14, 45] 4 15639031185315725321 1 = false := by decide +kernel

theorem s137 : search [9, 14, 45] 5 15062570433012301833 1 = false := node [9, 14, 45] 4 15062570433012301833 1 [1, 2, 7, 12, 15, 31, 35, 50, 59] (by decide +kernel) s21
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s47), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 2 (fun _ => s100) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s109), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 12 (fun h => absurd h (by decide +kernel)) (fun _ => s134), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s118), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s126), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 35 (fun _ => s131) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 50 (fun _ => s135) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15062570433012301833 1 59 (fun _ => s136) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s138 : search [9, 14, 45] 4 15636779385502040089 0 = false := by decide +kernel

theorem s139 : search [9, 14, 45] 4 15925009761653751817 1 = false := by decide +kernel

theorem s140 : search [9, 14, 45] 5 15636779385502040073 1 = false := node [9, 14, 45] 4 15636779385502040073 1 [1, 2, 4, 7, 15, 31, 35, 51, 58] (by decide +kernel) s22
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s49), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 2 (fun _ => s102) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 4 (fun h => absurd h (by decide +kernel)) (fun _ => s138), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s111), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s119), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s127), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 35 (fun _ => s132) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 51 (fun _ => s136) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15636779385502040073 1 58 (fun _ => s139) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s141 : search [9, 14, 45] 6 15060318633198616585 1 = false := node [9, 14, 45] 5 15060318633198616585 1 [1, 2, 7, 15, 31, 35, 51, 59] (by decide +kernel) s23
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s51), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 2 (fun _ => s104) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s112), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s120), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s128), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 35 (fun _ => s133) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 51 (fun _ => s137) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616585 1 59 (fun _ => s140) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s142 : search [9, 14, 45] 4 15060318633198616785 1 = false := by decide +kernel

theorem s143 : search [9, 14, 45] 4 15060318633198649489 0 = false := by decide +kernel

theorem s144 : search [9, 14, 45] 4 15060318635346100369 0 = false := by decide +kernel

theorem s145 : search [9, 14, 45] 4 15060318701918093457 1 = false := by decide +kernel

theorem s146 : search [9, 14, 45] 4 15060319182954430609 1 = false := by decide +kernel

theorem s147 : search [9, 14, 45] 4 15064822232825987217 1 = false := by decide +kernel

theorem s148 : search [9, 14, 45] 4 15096347430217580689 1 = false := by decide +kernel

theorem s149 : search [9, 14, 45] 4 15636779385502040209 0 = false := by decide +kernel

theorem s150 : search [9, 14, 45] 5 15060318633198616721 1 = false := node [9, 14, 45] 4 15060318633198616721 1 [1, 3, 6, 15, 31, 36, 39, 52, 55, 59] (by decide +kernel) s24
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s52), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s105), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 6 (fun _ => s142) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s143), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s144), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 36 (fun _ => s145) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 39 (fun _ => s146) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 52 (fun _ => s147) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 55 (fun _ => s148) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616721 1 59 (fun h => absurd h (by decide +kernel)) (fun _ => s149), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s151 : search [9, 14, 45] 4 15060318633198649537 0 = false := by decide +kernel

theorem s152 : search [9, 14, 45] 4 15060318635346100417 0 = false := by decide +kernel

theorem s153 : search [9, 14, 45] 4 15060318908076523713 1 = false := by decide +kernel

theorem s154 : search [9, 14, 45] 4 15060319182954430657 1 = false := by decide +kernel

theorem s155 : search [9, 14, 45] 4 15078333031708098753 1 = false := by decide +kernel

theorem s156 : search [9, 14, 45] 4 15096347430217580737 1 = false := by decide +kernel

theorem s157 : search [9, 14, 45] 4 15204433821274472641 0 = false := by decide +kernel

theorem s158 : search [9, 14, 45] 5 15060318633198616769 1 = false := node [9, 14, 45] 4 15060318633198616769 1 [1, 3, 4, 15, 31, 38, 39, 54, 55, 57] (by decide +kernel) s25
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s53), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s106), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 4 (fun _ => s142) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s151), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s152), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 38 (fun _ => s153) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 39 (fun _ => s154) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 54 (fun _ => s155) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 55 (fun _ => s156) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198616769 1 57 (fun h => absurd h (by decide +kernel)) (fun _ => s157), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s159 : search [9, 14, 45] 4 15060318633198649729 0 = false := by decide +kernel

theorem s160 : search [9, 14, 45] 4 15060318633198653569 0 = false := by decide +kernel

theorem s161 : search [9, 14, 45] 4 15060318633198665857 0 = false := by decide +kernel

theorem s162 : search [9, 14, 45] 4 15060319182954463361 0 = false := by decide +kernel

theorem s163 : search [9, 14, 45] 4 15060459370687004801 0 = false := by decide +kernel

theorem s164 : search [9, 14, 45] 4 15096347430217613441 0 = false := by decide +kernel

theorem s165 : search [9, 14, 45] 5 15060318633198649473 0 = false := node [9, 14, 45] 4 15060318633198649473 0 [4, 6, 8, 12, 14, 39, 47, 55] (by decide +kernel) s26
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 4 (fun _ => s143) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 6 (fun _ => s151) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 8 (fun _ => s159) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 12 (fun _ => s160) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 14 (fun _ => s161) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 39 (fun _ => s162) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 47 (fun _ => s163) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649473 0 55 (fun _ => s164) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s166 : search [9, 14, 45] 4 15060318635346165889 0 = false := by decide +kernel

theorem s167 : search [9, 14, 45] 4 15060318635362877569 0 = false := by decide +kernel

theorem s168 : search [9, 14, 45] 4 15060318635614535809 0 = false := by decide +kernel

theorem s169 : search [9, 14, 45] 4 15060318636419842177 0 = false := by decide +kernel

theorem s170 : search [9, 14, 45] 4 15060319185101914241 0 = false := by decide +kernel

theorem s171 : search [9, 14, 45] 4 15096347432365064321 0 = false := by decide +kernel

theorem s172 : search [9, 14, 45] 5 15060318635346100353 0 = false := node [9, 14, 45] 4 15060318635346100353 0 [4, 6, 16, 24, 28, 30, 39, 55] (by decide +kernel) s27
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 4 (fun _ => s144) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 6 (fun _ => s152) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 16 (fun _ => s166) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 24 (fun _ => s167) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 28 (fun _ => s168) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 30 (fun _ => s169) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 39 (fun _ => s170) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346100353 0 55 (fun _ => s171) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s173 : search [9, 14, 45] 4 15060319182971207809 0 = false := by decide +kernel

theorem s174 : search [9, 14, 45] 4 15060319251673907329 1 = false := by decide +kernel

theorem s175 : search [9, 14, 45] 4 15060319457832337537 1 = false := by decide +kernel

theorem s176 : search [9, 14, 45] 4 15096347979973394561 1 = false := by decide +kernel

theorem s177 : search [9, 14, 45] 5 15060319182954430593 1 = false := node [9, 14, 45] 4 15060319182954430593 1 [1, 3, 4, 6, 15, 24, 31, 36, 38, 55] (by decide +kernel) s28
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s55), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s108), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 4 (fun _ => s146) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 6 (fun _ => s154) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s162), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 24 (fun h => absurd h (by decide +kernel)) (fun _ => s173), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s170), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 36 (fun _ => s174) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 38 (fun _ => s175) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060319182954430593 1 55 (fun _ => s176) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s178 : search [9, 14, 45] 4 15096347430217580929 0 = false := by decide +kernel

theorem s179 : search [9, 14, 45] 4 15100851029844951169 1 = false := by decide +kernel

theorem s180 : search [9, 14, 45] 4 15114361828727062657 1 = false := by decide +kernel

theorem s181 : search [9, 14, 45] 5 15096347430217580673 1 = false := node [9, 14, 45] 4 15096347430217580673 1 [1, 3, 4, 6, 8, 15, 31, 39, 52, 54] (by decide +kernel) s29
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s57), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s110), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 4 (fun _ => s148) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 6 (fun _ => s156) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 8 (fun h => absurd h (by decide +kernel)) (fun _ => s178), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s164), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s171), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 39 (fun _ => s176) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 52 (fun _ => s179) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15096347430217580673 1 54 (fun _ => s180) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s182 : search [9, 14, 45] 6 15060318633198616705 1 = false := node [9, 14, 45] 5 15060318633198616705 1 [1, 3, 4, 6, 15, 31, 39, 55] (by decide +kernel) s30
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s60), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s112), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 4 (fun _ => s150) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 6 (fun _ => s158) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s165), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s172), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 39 (fun _ => s177) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198616705 1 55 (fun _ => s181) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s183 : search [9, 14, 45] 4 15060318633198653697 1 = false := by decide +kernel

theorem s184 : search [9, 14, 45] 4 15060318633198665985 1 = false := by decide +kernel

theorem s185 : search [9, 14, 45] 4 15060318635346133249 0 = false := by decide +kernel

theorem s186 : search [9, 14, 45] 4 15060319732710277377 1 = false := by decide +kernel

theorem s187 : search [9, 14, 45] 4 15060459370687004929 1 = false := by decide +kernel

theorem s188 : search [9, 14, 45] 4 15096347430217613569 0 = false := by decide +kernel

theorem s189 : search [9, 14, 45] 5 15060318633198649601 1 = false := node [9, 14, 45] 4 15060318633198649601 1 [1, 3, 7, 12, 14, 31, 40, 47, 55] (by decide +kernel) s31
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s61), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s113), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s159), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 12 (fun _ => s183) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 14 (fun _ => s184) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s185), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 40 (fun _ => s186) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 47 (fun _ => s187) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198649601 1 55 (fun h => absurd h (by decide +kernel)) (fun _ => s188), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s190 : search [9, 14, 45] 4 15060318633198669825 1 = false := by decide +kernel

theorem s191 : search [9, 14, 45] 4 15060318635346137089 0 = false := by decide +kernel

theorem s192 : search [9, 14, 45] 4 15060336225384697857 1 = false := by decide +kernel

theorem s193 : search [9, 14, 45] 4 15060459370687008769 1 = false := by decide +kernel

theorem s194 : search [9, 14, 45] 4 15062570433012338689 0 = false := by decide +kernel

theorem s195 : search [9, 14, 45] 5 15060318633198653441 1 = false := node [9, 14, 45] 4 15060318633198653441 1 [1, 3, 7, 8, 14, 31, 44, 47, 51] (by decide +kernel) s32
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s62), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s114), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s160), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 8 (fun _ => s183) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 14 (fun _ => s190) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s191), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 44 (fun _ => s192) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 47 (fun _ => s193) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198653441 1 51 (fun h => absurd h (by decide +kernel)) (fun _ => s194), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s196 : search [9, 14, 45] 4 15060318635346149377 0 = false := by decide +kernel

theorem s197 : search [9, 14, 45] 4 15060389001942843393 1 = false := by decide +kernel

theorem s198 : search [9, 14, 45] 4 15060459370687021057 1 = false := by decide +kernel

theorem s199 : search [9, 14, 45] 4 15060881583152087041 0 = false := by decide +kernel

theorem s200 : search [9, 14, 45] 5 15060318633198665729 1 = false := node [9, 14, 45] 4 15060318633198665729 1 [1, 3, 7, 8, 12, 31, 46, 47, 49] (by decide +kernel) s33
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s63), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s115), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s161), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 8 (fun _ => s184) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 12 (fun _ => s190) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s196), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 46 (fun _ => s197) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 47 (fun _ => s198) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318633198665729 1 49 (fun h => absurd h (by decide +kernel)) (fun _ => s199), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s201 : search [9, 14, 45] 4 15060318635346198529 0 = false := by decide +kernel

theorem s202 : search [9, 14, 45] 4 15060318635362910209 0 = false := by decide +kernel

theorem s203 : search [9, 14, 45] 4 15060318635614568449 0 = false := by decide +kernel

theorem s204 : search [9, 14, 45] 4 15060318636419874817 0 = false := by decide +kernel

theorem s205 : search [9, 14, 45] 4 15060459372834488321 0 = false := by decide +kernel

theorem s206 : search [9, 14, 45] 5 15060318635346132993 0 = false := node [9, 14, 45] 4 15060318635346132993 0 [8, 12, 14, 16, 24, 28, 30, 47] (by decide +kernel) s34
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 8 (fun _ => s185) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 12 (fun _ => s191) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 14 (fun _ => s196) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 16 (fun _ => s201) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 24 (fun _ => s202) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 28 (fun _ => s203) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 30 (fun _ => s204) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346132993 0 47 (fun _ => s205) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s207 : search [9, 14, 45] 4 15060459370687070209 0 = false := by decide +kernel

theorem s208 : search [9, 14, 45] 4 15060460470198632449 1 = false := by decide +kernel

theorem s209 : search [9, 14, 45] 4 15060476962873049089 1 = false := by decide +kernel

theorem s210 : search [9, 14, 45] 4 15060529739431182337 1 = false := by decide +kernel

theorem s211 : search [9, 14, 45] 5 15060459370687004673 1 = false := node [9, 14, 45] 4 15060459370687004673 1 [1, 3, 7, 8, 12, 14, 16, 31, 40, 44, 46] (by decide +kernel) s35
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s65), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s117), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s163), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 8 (fun _ => s187) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 12 (fun _ => s193) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 14 (fun _ => s198) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 16 (fun h => absurd h (by decide +kernel)) (fun _ => s207), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s205), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 40 (fun _ => s208) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 44 (fun _ => s209) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060459370687004673 1 46 (fun _ => s210) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s212 : search [9, 14, 45] 6 15060318633198649345 1 = false := node [9, 14, 45] 5 15060318633198649345 1 [1, 3, 7, 8, 12, 14, 31, 47] (by decide +kernel) s36
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s69), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s120), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s165), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 8 (fun _ => s189) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 12 (fun _ => s195) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 14 (fun _ => s200) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 31 (fun h => absurd h (by decide +kernel)) (fun _ => s206), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318633198649345 1 47 (fun _ => s211) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s213 : search [9, 14, 45] 4 15060318635362942977 1 = false := by decide +kernel

theorem s214 : search [9, 14, 45] 4 15060318635614601217 1 = false := by decide +kernel

theorem s215 : search [9, 14, 45] 4 15060318636419907585 1 = false := by decide +kernel

theorem s216 : search [9, 14, 45] 4 15060459372834521089 0 = false := by decide +kernel

theorem s217 : search [9, 14, 45] 5 15060318635346165761 1 = false := node [9, 14, 45] 4 15060318635346165761 1 [1, 3, 7, 15, 24, 28, 30, 47] (by decide +kernel) s37
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s70), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s121), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s166), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s201), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 24 (fun _ => s213) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 28 (fun _ => s214) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 30 (fun _ => s215) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635346165761 1 47 (fun h => absurd h (by decide +kernel)) (fun _ => s216), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s218 : search [9, 14, 45] 4 15060318635631312897 1 = false := by decide +kernel

theorem s219 : search [9, 14, 45] 4 15060318636436619265 1 = false := by decide +kernel

theorem s220 : search [9, 14, 45] 4 15060319185118691329 0 = false := by decide +kernel

theorem s221 : search [9, 14, 45] 5 15060318635362877441 1 = false := node [9, 14, 45] 4 15060318635362877441 1 [1, 3, 7, 15, 16, 28, 30, 39] (by decide +kernel) s38
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s71), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s122), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s167), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s202), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 16 (fun _ => s213) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 28 (fun _ => s218) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 30 (fun _ => s219) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635362877441 1 39 (fun h => absurd h (by decide +kernel)) (fun _ => s220), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s222 : search [9, 14, 45] 4 15060318636688277505 1 = false := by decide +kernel

theorem s223 : search [9, 14, 45] 4 15060318669974274049 0 = false := by decide +kernel

theorem s224 : search [9, 14, 45] 5 15060318635614535681 1 = false := node [9, 14, 45] 4 15060318635614535681 1 [1, 3, 7, 15, 16, 24, 30, 35] (by decide +kernel) s39
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s72), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s123), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s168), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s203), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 16 (fun _ => s214) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 24 (fun _ => s218) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 30 (fun _ => s222) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318635614535681 1 35 (fun h => absurd h (by decide +kernel)) (fun _ => s223), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s225 : search [9, 14, 45] 4 15060318645009776641 0 = false := by decide +kernel

theorem s226 : search [9, 14, 45] 5 15060318636419842049 1 = false := node [9, 14, 45] 4 15060318636419842049 1 [1, 3, 7, 15, 16, 24, 28, 33] (by decide +kernel) s40
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s73), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s124), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s169), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s204), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 16 (fun _ => s215) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 24 (fun _ => s219) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 28 (fun _ => s222) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 4 15060318636419842049 1 33 (fun h => absurd h (by decide +kernel)) (fun _ => s225), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s227 : search [9, 14, 45] 6 15060318635346100225 1 = false := node [9, 14, 45] 5 15060318635346100225 1 [1, 3, 7, 15, 16, 24, 28, 30] (by decide +kernel) s41
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 1 (fun h => absurd h (by decide +kernel)) (fun _ => s78), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 3 (fun h => absurd h (by decide +kernel)) (fun _ => s128), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 7 (fun h => absurd h (by decide +kernel)) (fun _ => s172), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 15 (fun h => absurd h (by decide +kernel)) (fun _ => s206), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 16 (fun _ => s217) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 24 (fun _ => s221) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 28 (fun _ => s224) (fun h => absurd h (by decide +kernel)), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 5 15060318635346100225 1 30 (fun _ => s226) (fun h => absurd h (by decide +kernel)), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem s228 : search [9, 14, 45] 7 15060318633198616577 2 = false := node [9, 14, 45] 6 15060318633198616577 2 [1, 3, 7, 15, 31] (by decide +kernel) s42
  (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 6 15060318633198616577 2 1 (fun h => absurd h (by decide +kernel)) (fun _ => s93), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 6 15060318633198616577 2 3 (fun h => absurd h (by decide +kernel)) (fun _ => s141), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 6 15060318633198616577 2 7 (fun h => absurd h (by decide +kernel)) (fun _ => s182), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 6 15060318633198616577 2 15 (fun h => absurd h (by decide +kernel)) (fun _ => s212), (List.forall_mem_cons.mpr ⟨br_off [9, 14, 45] 6 15060318633198616577 2 31 (fun h => absurd h (by decide +kernel)) (fun _ => s227), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)

theorem search_false : search [9, 14, 45] 7 m0 2 = false := by
  have e : m0 = 15060318633198616577 := by decide +kernel
  rw [e]; exact s228

end PEqualNP.Outside.L_meta_60369_aux

open PEqualNP.Outside.L_meta_60369_aux in
theorem PEqualNP.Outside.L_meta_60369 : (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (9 : Nat).testBit t.val ∧
    w.getD q.val false = (14 : Nat).testBit t.val ∧
    w.getD r.val false = (45 : Nat).testBit t.val)) := by
  rintro ⟨D, p, q, r, hF, -, hN, hk, h⟩
  refine no_circuit [9, 14, 45] (by decide) 7 2 search_false D hF hN hk ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨p, col_eq _ _ _ (fun t => (h t).1) (by decide)⟩
  · exact ⟨q, col_eq _ _ _ (fun t => (h t).2.1) (by decide)⟩
  · exact ⟨r, col_eq _ _ _ (fun t => (h t).2.2) (by decide)⟩
