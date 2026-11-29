import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1913

open PEqualNP.CircuitLowerBounds

-- Wire semantics and the support bound below are copied from the merged file
-- lean/PEqualNP/Outside/L_lib_1825.lean (step L-lib-1825), with credit.
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_length (gs : List Gate) : ∀ x : List Bool,
    (gs.foldl stp x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [stp]
    omega

theorem fold_prefix (gs : List Gate) : ∀ (x : List Bool) (i : ℕ), i < x.length →
    (gs.foldl stp x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; rfl
  | cons g gs ih =>
    intro x i hi
    simp only [List.foldl_cons]
    rw [ih _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem fold_gate (pre post : List Gate) (g : Gate) (x : List Bool)
    (hr : ∀ i ∈ g.inputs, i < x.length + pre.length) :
    ((pre ++ g :: post).foldl stp x).getD (x.length + pre.length) false
      = g.op.eval (g.inputs.map fun i => ((pre ++ g :: post).foldl stp x).getD i false) := by
  have hlen := fold_length pre x
  simp only [List.foldl_append, List.foldl_cons]
  have hA : ∀ i, i < x.length + pre.length →
      (post.foldl stp (stp (pre.foldl stp x) g)).getD i false = (pre.foldl stp x).getD i false := by
    intro i hi
    rw [fold_prefix post _ i (by simp [stp]; omega)]
    exact List.getD_append _ _ _ _ (by omega)
  have hm : (g.inputs.map fun i => (post.foldl stp (stp (pre.foldl stp x) g)).getD i false)
      = (g.inputs.map fun i => (pre.foldl stp x).getD i false) :=
    List.map_congr_left (fun i hi => hA i (hr i hi))
  rw [hm, fold_prefix post _ _ (by simp [stp]; omega), ← hlen]
  simp [stp, List.getD_eq_getElem?_getD]

def V (C : Circuit) (n w l : ℕ) : Bool :=
  (C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))).getD w false

def S (C : Circuit) (n w : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter (fun l => V C n w l = true)

theorem mem_S (C : Circuit) (n w l : ℕ) : l ∈ S C n w ↔ l < 2*n ∧ V C n w l = true := by
  simp [S]

theorem V_input (C : Circuit) (n w l : ℕ) (hw : w < 2*n) : V C n w l = decide (w = l) := by
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = C.gates.foldl stp (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := rfl
  unfold V
  rw [e, fold_prefix _ _ _ (by simpa using hw)]
  simp [List.getD_eq_getElem?_getD, hw]

theorem V_gate (C : Circuit) (n j l a b : ℕ) (hj : j < C.gates.length)
    (hop : (C.gates[j]).op = GateOp.or) (hin : (C.gates[j]).inputs = [a, b])
    (ha : a < 2*n+j) (hb : b < 2*n+j) :
    V C n (2*n+j) l = (V C n a l || V C n b l) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hpl : (C.gates.take j).length = j := by
    rw [List.length_take]; omega
  have e : C.wires (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
      = (C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1)).foldl stp
          (List.ofFn (fun i : Fin (2*n) => decide (i.val = l))) := by
    rw [← hsplit]; rfl
  have h := fold_gate (C.gates.take j) (C.gates.drop (j+1)) (C.gates[j])
    (List.ofFn (fun i : Fin (2*n) => decide (i.val = l)))
    (by
      intro i hi
      rw [hin] at hi
      simp only [List.length_ofFn, hpl]
      simp at hi
      omega)
  rw [← e] at h
  simp only [List.length_ofFn, hpl] at h
  unfold V
  rw [h, hop, hin]
  simp [GateOp.eval]

theorem S_input (C : Circuit) (n w : ℕ) (hw : w < 2*n) : S C n w = {w} := by
  ext l
  rw [mem_S, V_input C n w l hw, Finset.mem_singleton, decide_eq_true_iff]
  constructor
  · intro h; exact h.2.symm
  · intro h; subst h; exact ⟨hw, rfl⟩

def Good (C : Circuit) (n : ℕ) (level : ℕ → ℕ) : Prop :=
  (∀ w < 2*n, level w = 0) ∧
  ∀ j < C.gates.length, ∃ a b, a < 2*n+j ∧ b < 2*n+j ∧ level a < level (2*n+j) ∧
    level b < level (2*n+j) ∧ S C n (2*n+j) = S C n a ∪ S C n b

theorem card_le (C : Circuit) (n : ℕ) (level : ℕ → ℕ) (G : Good C n level) :
    ∀ w, w < 2*n+C.gates.length → (S C n w).card ≤ 2^(level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h : w < 2*n
    · rw [S_input C n w h, Finset.card_singleton]
      exact Nat.one_le_two_pow
    · obtain ⟨j, rfl⟩ : ∃ j, w = 2*n+j := ⟨w - 2*n, by omega⟩
      obtain ⟨a, b, ha, hb, la, lb, hS⟩ := G.2 j (by omega)
      have h1 := ih a ha (by omega)
      have h2 := ih b hb (by omega)
      obtain ⟨k, hk⟩ : ∃ k, level (2*n+j) = k+1 := ⟨level (2*n+j) - 1, by omega⟩
      have p1 : 2^(level a) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have p2 : 2^(level b) ≤ 2^k := Nat.pow_le_pow_right (by omega) (by omega)
      have := Finset.card_union_le (S C n a) (S C n b)
      rw [hS, hk, pow_succ]
      omega

-- the necessity half: a word made at depth h has at most 2^h letters
-- (adapted from the proof of L_lib_1825)
theorem need (n h : ℕ) (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hword : ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)))
    (level : ℕ → ℕ) (hl0 : ∀ w < 2*n, level w = 0)
    (hlev : ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)) :
    ∀ b i, (M b i).card ≤ 2^h := by
  have hsize : C.size = C.gates.length := rfl
  have G : Good C n level := by
    refine ⟨hl0, fun j hj => ?_⟩
    have hg : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    have ho := hor _ (List.getElem_mem hj)
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ho.2
    have hr := hrb j hj
    have hlv := (hlev j hj).2
    rw [hg, hab] at hr hlv
    have ha : a < 2*n+j := hr a (by simp)
    have hb : b < 2*n+j := hr b (by simp)
    refine ⟨a, b, ha, hb, hlv a (by simp), hlv b (by simp), ?_⟩
    ext l
    rw [Finset.mem_union, mem_S, mem_S, mem_S, V_gate C n j l a b hj ho.1 hab ha hb,
      Bool.or_eq_true]
    tauto
  have hlevh : ∀ w, w < 2*n+C.gates.length → level w ≤ h := by
    intro w hw
    by_cases hw2 : w < 2*n
    · rw [hl0 w hw2]; omega
    · have := (hlev (w - 2*n) (by omega)).1
      have e : 2*n+(w-2*n) = w := by omega
      rwa [e] at this
  let lit : Fin n → Fin n → ℕ := fun i j => 2*j.val + (if j = i then 1 else 0)
  have lit_inj : ∀ i, Function.Injective (lit i) := by
    intro i x y e
    apply Fin.ext
    simp only [lit] at e
    split_ifs at e <;> omega
  choose W hW hWon using hword
  have hWS : ∀ b i, S C n (W b i) = (M b i).image (lit i) := by
    intro b i
    ext l
    rw [mem_S, Finset.mem_image]
    have key : ∀ hl : l < 2*n, V C n (W b i) l
        = decide (∃ j ∈ M b i, l = 2*j.val + (if j = i then 1 else 0)) := by
      intro hl
      have := hWon b i ⟨l, hl⟩
      have e : (fun h : Fin (2*n) => decide (h = ⟨l, hl⟩))
          = (fun h : Fin (2*n) => decide (h.val = l)) := by
        funext x
        simp [Fin.ext_iff]
      rw [e] at this
      exact this
    constructor
    · rintro ⟨hl, hv⟩
      rw [key hl, decide_eq_true_iff] at hv
      obtain ⟨j, hj, e⟩ := hv
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩
      have hl : l < 2*n := by
        have := j.isLt
        simp only [lit] at e
        split_ifs at e <;> omega
      refine ⟨hl, ?_⟩
      rw [key hl, decide_eq_true_iff]
      exact ⟨j, hj, e.symm⟩
  intro b i
  have hWc : (S C n (W b i)).card = (M b i).card := by
    rw [hWS, Finset.card_image_of_injective _ (lit_inj i)]
  rw [← hWc]
  exact (card_le C n level G _ (hW b i)).trans
    (Nat.pow_le_pow_right (by omega) (hlevh _ (hW b i)))

-- the construction half: every word with at most 2^h letters is made at depth h

theorem V_append (gs t : List Gate) (n w l : ℕ) (hw : w < 2*n + gs.length) :
    V ⟨gs ++ t, 0⟩ n w l = V ⟨gs, 0⟩ n w l := by
  unfold V
  have e1 : ∀ (G : List Gate) x, (Circuit.wires ⟨G, 0⟩ x) = G.foldl stp x := fun _ _ => rfl
  rw [e1, e1, List.foldl_append, fold_prefix t _ _ (by rw [fold_length]; simpa using hw)]

theorem V_new (gs : List Gate) (n a b l : ℕ) (ha : a < 2*n + gs.length)
    (hb : b < 2*n + gs.length) :
    V ⟨gs ++ [⟨GateOp.or, [a, b]⟩], 0⟩ n (2*n + gs.length) l
      = (V ⟨gs, 0⟩ n a l || V ⟨gs, 0⟩ n b l) := by
  have hj : gs.length < (gs ++ [(⟨GateOp.or, [a, b]⟩ : Gate)]).length := by simp
  have hg : (gs ++ [(⟨GateOp.or, [a, b]⟩ : Gate)])[gs.length] = ⟨GateOp.or, [a, b]⟩ := by simp
  have key := V_gate (⟨gs ++ [⟨GateOp.or, [a, b]⟩], 0⟩ : Circuit) n gs.length l a b hj
    (by rw [hg]) (by rw [hg]) ha hb
  rw [key, V_append gs _ n a l ha, V_append gs _ n b l hb]

def Inv (n h : ℕ) (gs : List Gate) (level : ℕ → ℕ) : Prop :=
  (∀ w < 2*n, level w = 0) ∧ ∀ j < gs.length, ∃ a b, gs[j]? = some ⟨GateOp.or, [a, b]⟩ ∧
    a < 2*n+j ∧ b < 2*n+j ∧ level a < level (2*n+j) ∧ level b < level (2*n+j) ∧
    level (2*n+j) ≤ h

theorem inv_snoc (n h : ℕ) (gs : List Gate) (level : ℕ → ℕ) (hI : Inv n h gs level)
    (a b : ℕ) (ha : a < 2*n + gs.length) (hb : b < 2*n + gs.length)
    (hl : max (level a) (level b) + 1 ≤ h) :
    Inv n h (gs ++ [⟨GateOp.or, [a, b]⟩])
      (fun w => if w = 2*n + gs.length then max (level a) (level b) + 1 else level w) := by
  refine ⟨fun w hw => ?_, fun j hj => ?_⟩
  · have : w ≠ 2*n + gs.length := by omega
    simp only [this, ite_false]; exact hI.1 w hw
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with hj' | hj'
    · obtain ⟨a', b', hg, ha', hb', la, lb, lh⟩ := hI.2 j hj'
      refine ⟨a', b', ?_, ha', hb', ?_⟩
      · rw [List.getElem?_append_left hj']; exact hg
      · have e1 : a' ≠ 2*n + gs.length := by omega
        have e2 : b' ≠ 2*n + gs.length := by omega
        have e3 : 2*n+j ≠ 2*n + gs.length := by omega
        simp only [e1, e2, e3, ite_false]
        exact ⟨la, lb, lh⟩
    · have ej : j = gs.length := by omega
      subst ej
      refine ⟨a, b, by simp, ha, hb, ?_⟩
      have e1 : a ≠ 2*n + gs.length := by omega
      have e2 : b ≠ 2*n + gs.length := by omega
      simp only [e1, e2, ite_true, ite_false]
      refine ⟨?_, ?_, hl⟩ <;> omega

theorem tree (n h : ℕ) : ∀ k, k ≤ h → ∀ (S : Finset ℕ), S.Nonempty → (∀ l ∈ S, l < 2*n) →
    S.card ≤ 2^k → ∀ gs level, Inv n h gs level → ∃ t level', Inv n h (gs ++ t) level' ∧
    (∀ w < 2*n + gs.length, level' w = level w) ∧
    ∃ w < 2*n + (gs ++ t).length, level' w ≤ k ∧
      ∀ l, V ⟨gs ++ t, 0⟩ n w l = decide (l ∈ S) := by
  intro k
  induction k with
  | zero =>
    intro _ S hne hS hc gs level hI
    obtain ⟨l0, hl0⟩ := hne
    have hone : ∀ x ∈ S, x = l0 := fun x hx => Finset.card_le_one.mp (by simpa using hc) x hx l0 hl0
    refine ⟨[], level, by simpa using hI, fun _ _ => rfl, l0, by have := hS l0 hl0; simp; omega,
      by rw [hI.1 l0 (hS l0 hl0)], fun l => ?_⟩
    rw [V_input _ n l0 l (hS l0 hl0)]
    congr 1
    apply propext
    constructor
    · intro e; subst e; exact hl0
    · intro hx; exact (hone l hx).symm
  | succ k ih =>
    intro hk S hne hS hc gs level hI
    by_cases hsm : S.card ≤ 2^k
    · obtain ⟨t, l', h1, h2, w, hw, hlw, hv⟩ := ih (by omega) S hne hS hsm gs level hI
      exact ⟨t, l', h1, h2, w, hw, by omega, hv⟩
    · obtain ⟨S1, hS1, hc1⟩ := Finset.exists_subset_card_eq (s := S) (n := 2^k) (by omega)
      have hp : 0 < 2^k := Nat.two_pow_pos k
      have hc2 : (S \ S1).card = S.card - 2^k := by rw [Finset.card_sdiff_of_subset hS1, hc1]
      have hpow : 2^(k+1) = 2*2^k := by rw [pow_succ]; ring
      obtain ⟨t1, l1, i1, p1, w1, hw1, lw1, v1⟩ := ih (by omega) S1
        (Finset.card_pos.mp (by omega)) (fun l hl => hS l (hS1 hl)) (by omega) gs level hI
      obtain ⟨t2, l2, i2, p2, w2, hw2, lw2, v2⟩ := ih (by omega) (S \ S1)
        (Finset.card_pos.mp (by omega)) (fun l hl => hS l (Finset.sdiff_subset hl))
        (by omega) (gs ++ t1) l1 i1
      have hw1' : w1 < 2*n + (gs ++ t1 ++ t2).length := by simp at hw1 ⊢; omega
      have hw2' : w2 < 2*n + (gs ++ t1 ++ t2).length := by simpa using hw2
      have lw1' : l2 w1 ≤ k := by rw [p2 w1 hw1]; exact lw1
      have hI3 := inv_snoc n h (gs ++ t1 ++ t2) l2 i2 w1 w2 hw1' hw2' (by omega)
      refine ⟨t1 ++ t2 ++ [⟨GateOp.or, [w1, w2]⟩],
        (fun w => if w = 2*n + (gs ++ t1 ++ t2).length then max (l2 w1) (l2 w2) + 1 else l2 w),
        by simpa using hI3, ?_,
        2*n + (gs ++ t1 ++ t2).length, by simp, by dsimp only; rw [if_pos rfl]; omega, ?_⟩
      · intro w hw
        have e : w ≠ 2*n + (gs ++ t1 ++ t2).length := by simp; omega
        dsimp only; rw [if_neg e]
        rw [p2 w (by simp; omega), p1 w hw]
      · intro l
        have e : gs ++ (t1 ++ t2 ++ [(⟨GateOp.or, [w1, w2]⟩ : Gate)])
            = gs ++ t1 ++ t2 ++ [⟨GateOp.or, [w1, w2]⟩] := by simp
        rw [e, V_new _ n w1 w2 l hw1' hw2', V_append (gs ++ t1) t2 n w1 l hw1, v1, v2]
        by_cases h1 : l ∈ S1
        · simp [h1, hS1 h1]
        · by_cases h2 : l ∈ S <;> simp [h1, h2]

theorem many (n h : ℕ) (L : List (Finset ℕ))
    (hL : ∀ S ∈ L, S.Nonempty ∧ (∀ l ∈ S, l < 2*n) ∧ S.card ≤ 2^h) :
    ∃ gs level, Inv n h gs level ∧
      ∀ S ∈ L, ∃ w < 2*n + gs.length, ∀ l, V ⟨gs, 0⟩ n w l = decide (l ∈ S) := by
  induction L with
  | nil => exact ⟨[], fun _ => 0, ⟨fun _ _ => rfl, fun j hj => by simp at hj⟩, by simp⟩
  | cons S L ih =>
    obtain ⟨gs, level, hI, hold⟩ := ih (fun S' hS' => hL S' (List.mem_cons_of_mem _ hS'))
    obtain ⟨hne, hS, hc⟩ := hL S (by simp)
    obtain ⟨t, l', hI', -, w, hw, -, hv⟩ := tree n h h le_rfl S hne hS hc gs level hI
    refine ⟨gs ++ t, l', hI', ?_⟩
    intro S' hS'
    rcases List.mem_cons.mp hS' with e | e
    · subst e; exact ⟨w, hw, hv⟩
    · obtain ⟨w', hw', hv'⟩ := hold S' e
      exact ⟨w', by simp; omega, fun l => by rw [V_append gs t n w' l hw', hv']⟩

theorem build (n h : ℕ) (M : Bool → Fin n → Finset (Fin n))
    (hM : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ 2^h) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j) := by
  let lit : Fin n → Fin n → ℕ := fun i j => 2*j.val + (if j = i then 1 else 0)
  let L : List (Finset ℕ) :=
    (Finset.univ : Finset (Bool × Fin n)).toList.map (fun p => (M p.1 p.2).image (lit p.2))
  have hL : ∀ S ∈ L, S.Nonempty ∧ (∀ l ∈ S, l < 2*n) ∧ S.card ≤ 2^h := by
    intro S hS
    obtain ⟨⟨b, i⟩, -, rfl⟩ := List.mem_map.mp hS
    refine ⟨⟨lit i i, Finset.mem_image_of_mem _ (hM b i).1⟩, ?_, ?_⟩
    · intro l hl
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
      have := j.isLt
      simp only [lit]; split_ifs <;> omega
    · exact (Finset.card_image_le).trans (hM b i).2
  obtain ⟨gs, level, hI, hw⟩ := many n h L hL
  have hgate : ∀ j < gs.length, ∃ a b,
      PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, 0⟩ j = ⟨GateOp.or, [a, b]⟩ ∧
      a < 2*n+j ∧ b < 2*n+j ∧ level a < level (2*n+j) ∧ level b < level (2*n+j) ∧
      level (2*n+j) ≤ h := by
    intro j hj
    obtain ⟨a, b, hg, r⟩ := hI.2 j hj
    refine ⟨a, b, ?_, r⟩
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    rw [List.getD_eq_getElem?_getD, hg]
    rfl
  refine ⟨⟨gs, 0⟩, ⟨?_, ?_, ?_⟩, level, hI.1, ?_⟩
  · intro j hj i hi
    obtain ⟨a, b, hg, ha, hb, -⟩ := hgate j hj
    rw [hg] at hi
    simp at hi
    rcases hi with rfl | rfl <;> assumption
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨a, b, hg', -⟩ := hI.2 j hj
    rw [List.getElem?_eq_getElem hj] at hg'
    have hg2 := Option.some.inj hg'
    rw [show (⟨gs, 0⟩ : Circuit).gates = gs from rfl] at *
    simp only [hg2]
    simp
  · intro b i
    have hS : (M b i).image (lit i) ∈ L := by
      apply List.mem_map.mpr
      exact ⟨(b, i), by simp, rfl⟩
    obtain ⟨w, hwl, hv⟩ := hw _ hS
    refine ⟨w, hwl, fun l => ?_⟩
    have e : (fun h : Fin (2*n) => decide (h = l)) = (fun h : Fin (2*n) => decide (h.val = l.val)) := by
      funext x
      simp [Fin.ext_iff]
    have := hv l.val
    unfold V at this
    rw [e, this]
    simp only [Finset.mem_image, lit]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, e⟩; exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩; exact ⟨j, hj, e.symm⟩
  · intro j hj
    obtain ⟨a, b, hg, -, -, la, lb, lh⟩ := hgate j hj
    refine ⟨lh, fun w hw => ?_⟩
    rw [hg] at hw
    simp at hw
    rcases hw with rfl | rfl <;> assumption


section comb
variable {n : ℕ}

def pairsIn (W : Finset (Fin n)) : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun p => p.1 < p.2)

def covIn (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsIn W).filter (fun p => p.2 ∈ F p.1 ∨ p.1 ∈ F p.2)

def uncIn (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairsIn W).filter (fun p => ¬ (p.2 ∈ F p.1 ∨ p.1 ∈ F p.2))

def arcsIn (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (W ×ˢ W).filter (fun p => p.2 ∈ F p.1)

theorem pairs_card (W : Finset (Fin n)) :
    2 * (pairsIn W).card + W.card = W.card * W.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := W ×ˢ W) (fun p : Fin n × Fin n => p.1 < p.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (W ×ˢ W).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)) (fun p : Fin n × Fin n => p.1 = p.2)
  have h3 : ((W ×ˢ W).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
      (fun p : Fin n × Fin n => p.1 = p.2) = W.diag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
    constructor
    · rintro ⟨⟨⟨a, -⟩, -⟩, e⟩; exact ⟨a, e⟩
    · rintro ⟨a, e⟩; exact ⟨⟨⟨a, e ▸ a⟩, by rw [e]; exact lt_irrefl _⟩, e⟩
  have h4 : ((W ×ˢ W).filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
      (fun p : Fin n × Fin n => ¬ p.1 = p.2) = (pairsIn W).map (Equiv.prodComm _ _).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv, pairsIn,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
      exact ⟨⟨b, a⟩, lt_of_le_of_ne (not_lt.mp c) (Ne.symm e)⟩
    · rintro ⟨⟨b, a⟩, c⟩
      exact ⟨⟨⟨a, b⟩, not_lt.mpr c.le⟩, fun e => (ne_of_lt c) e.symm⟩
  rw [h3, h4, Finset.card_map, Finset.diag_card] at h2
  rw [Finset.card_product] at h1
  simp only [pairsIn] at h2 ⊢
  omega

theorem cov_add_unc (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) :
    (covIn F W).card + (uncIn F W).card = (pairsIn W).card :=
  Finset.card_filter_add_card_filter_not _

theorem sum_split (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) :
    ∑ v ∈ W, (F v).card = (arcsIn F W).card + ∑ v ∈ W, (F v \ W).card := by
  have e1 : (arcsIn F W).card = ∑ v ∈ W, (F v ∩ W).card := by
    unfold arcsIn
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [and_comm]
  rw [e1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.card_inter_add_card_sdiff]

def mm (p : Fin n × Fin n) : Fin n × Fin n := if p.1 < p.2 then p else (p.2, p.1)

theorem mm_maps (F : Fin n → Finset (Fin n)) (hF : ∀ i, i ∉ F i) (W : Finset (Fin n)) :
    ∀ p ∈ arcsIn F W, mm p ∈ covIn F W := by
  intro p hp
  simp only [arcsIn, Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hne : p.1 ≠ p.2 := fun e => hF p.1 (by rw [e] at h3 ⊢; exact e ▸ h3)
  simp only [covIn, pairsIn, mm, Finset.mem_filter, Finset.mem_product]
  split_ifs with hl
  · exact ⟨⟨⟨h1, h2⟩, hl⟩, Or.inl h3⟩
  · exact ⟨⟨⟨h2, h1⟩, lt_of_le_of_ne (not_lt.mp hl) (Ne.symm hne)⟩, Or.inr h3⟩

theorem mm_fiber (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (a : Fin n × Fin n) :
    (arcsIn F W).filter (fun p => mm p = a) ⊆ {a, (a.2, a.1)} := by
  intro p hp
  rw [Finset.mem_filter] at hp
  simp only [mm] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨-, e⟩ := hp
  split_ifs at e with hl
  · exact Or.inl e
  · right; rw [← e]

theorem arcs_le (F : Fin n → Finset (Fin n)) (hF : ∀ i, i ∉ F i) (W : Finset (Fin n)) :
    (arcsIn F W).card ≤ 2 * (covIn F W).card := by
  apply Finset.card_le_mul_card_image_of_maps_to (mm_maps F hF W)
  intro a _
  exact (Finset.card_le_card (mm_fiber F W a)).trans Finset.card_le_two

theorem arcs_le_one (F : Fin n → Finset (Fin n)) (hF : ∀ i, i ∉ F i) (W : Finset (Fin n))
    (hnd : ∀ i j, j ∈ F i → i ∈ F j → False) :
    (arcsIn F W).card ≤ (covIn F W).card := by
  have := Finset.card_le_mul_card_image_of_maps_to (mm_maps F hF W) 1 ?_
  · simpa using this
  intro a _
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hp' := mm_fiber F W a hp
  have hq' := mm_fiber F W a hq
  simp only [Finset.mem_filter, arcsIn, Finset.mem_product] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
  rcases hp' with rfl | rfl <;> rcases hq' with e | e
  · exact e.symm
  · exfalso; rw [e] at hq; exact hnd _ _ hp.1.2 hq.1.2
  · exfalso; rw [e] at hq; exact hnd _ _ hp.1.2 hq.1.2
  · exact e.symm

theorem cov_lt (F : Fin n → Finset (Fin n)) (hF : ∀ i, i ∉ F i) (W : Finset (Fin n))
    (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hxy : x < y) (h1 : y ∈ F x) (h2 : x ∈ F y) :
    (covIn F W).card + 1 ≤ (arcsIn F W).card := by
  have hmem : (y, x) ∈ arcsIn F W := by
    simp [arcsIn, hx, hy, h2]
  have hsub : covIn F W ⊆ ((arcsIn F W).erase (y, x)).image mm := by
    intro a ha
    simp only [covIn, pairsIn, Finset.mem_filter, Finset.mem_product] at ha
    obtain ⟨⟨⟨ha1, ha2⟩, hlt⟩, hc⟩ := ha
    rw [Finset.mem_image]
    by_cases hc1 : a.2 ∈ F a.1
    · refine ⟨a, ?_, by simp [mm, hlt]⟩
      refine Finset.mem_erase.mpr ⟨?_, by simp [arcsIn, ha1, ha2, hc1]⟩
      intro e
      have : a.1 = y := by rw [e]
      have : a.2 = x := by rw [e]
      exact absurd hlt (by rw [‹a.1 = y›, ‹a.2 = x›]; exact not_lt.mpr hxy.le)
    · have hc2 : a.1 ∈ F a.2 := hc.resolve_left hc1
      by_cases hax : a = (x, y)
      · refine ⟨(x, y), ?_, by simp [mm, hxy, hax]⟩
        refine Finset.mem_erase.mpr ⟨?_, by simp [arcsIn, hx, hy, h1]⟩
        intro e; simp at e; exact absurd e.1 (ne_of_lt hxy)
      · refine ⟨(a.2, a.1), ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, by simp [arcsIn, ha1, ha2, hc2]⟩
          intro e
          apply hax
          simp only [Prod.mk.injEq] at e
          exact Prod.ext e.2 e.1
        · simp [mm, not_lt.mpr hlt.le]
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem hmem] at this
  have hpos : 0 < (arcsIn F W).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

theorem ext_le (F : Fin n → Finset (Fin n)) (W : Finset (Fin n)) :
    ∑ v ∈ W, (F v \ W).card ≤ W.card * (n - W.card) := by
  have : ∀ v ∈ W, (F v \ W).card ≤ n - W.card := by
    intro v _
    have h1 : F v \ W ⊆ Finset.univ \ W := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have := Finset.sum_le_card_nsmul W (fun v => (F v \ W).card) (n - W.card) this
  simpa using this

theorem suff (d : ℕ) (F : Fin n → Finset (Fin n)) (hd : ∀ i, (F i).card ≤ d)
    (hW : ∀ W : Finset (Fin n), (uncIn F W).card + ∑ v ∈ W, (F v).card ≤ d * W.card) :
    ∃ N : Fin n → Finset (Fin n), (∀ i, F i ⊆ N i ∧ (N i).card ≤ d) ∧
      ∀ i z, i ≠ z → z ∈ N i ∨ i ∈ N z := by
  classical
  let ι := {p : Fin n × Fin n // p ∈ uncIn F Finset.univ}
  let cap : Fin n → ℕ := fun v => d - (F v).card
  let slots : Fin n → Finset (Fin n × ℕ) := fun v => {v} ×ˢ Finset.range (cap v)
  have mem_slots : ∀ v q, q ∈ slots v ↔ q.1 = v ∧ q.2 < cap v := by
    intro v q
    simp only [slots, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  let t : ι → Finset (Fin n × ℕ) := fun p => slots p.1.1 ∪ slots p.1.2
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    let W : Finset (Fin n) := s.biUnion (fun p => {p.1.1, p.1.2})
    have e1 : s.biUnion t = W.biUnion slots := by
      ext q
      simp only [Finset.mem_biUnion, t, W, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp, hq | hq⟩
        · exact ⟨p.1.1, ⟨p, hp, Or.inl rfl⟩, hq⟩
        · exact ⟨p.1.2, ⟨p, hp, Or.inr rfl⟩, hq⟩
      · rintro ⟨v, ⟨p, hp, rfl | rfl⟩, hq⟩
        · exact ⟨p, hp, Or.inl hq⟩
        · exact ⟨p, hp, Or.inr hq⟩
    have e2 : (W.biUnion slots).card = ∑ v ∈ W, cap v := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        simp [slots]
      · intro x _ y _ hxy
        show Disjoint (slots x) (slots y)
        rw [Finset.disjoint_left]
        intro q hx hy
        rw [mem_slots] at hx hy
        exact hxy (hx.1.symm.trans hy.1)
    have e3 : s.card ≤ (uncIn F W).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      apply Finset.card_le_card
      intro q hq
      rw [Finset.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hp2 := p.2
      simp only [uncIn, pairsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp2 ⊢
      refine ⟨⟨⟨?_, ?_⟩, hp2.1⟩, hp2.2⟩
      · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have e4 : ∑ v ∈ W, cap v + ∑ v ∈ W, (F v).card = d * W.card := by
      rw [← Finset.sum_add_distrib]
      have : ∀ v ∈ W, cap v + (F v).card = d := fun v _ => Nat.sub_add_cancel (hd v)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have := hW W
    rw [e1, e2]
    omega
  obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let E : Fin n → Finset ι := fun v => Finset.univ.filter (fun p => (f p).1 = v)
  let oth : Fin n → ι → Fin n := fun v p => if p.1.1 = v then p.1.2 else p.1.1
  let N : Fin n → Finset (Fin n) := fun v => F v ∪ (E v).image (oth v)
  have key : ∀ a b : Fin n, a < b → ¬ (b ∈ F a ∨ a ∈ F b) → b ∈ N a ∨ a ∈ N b := by
    intro a b hab hc
    have hp : (a, b) ∈ uncIn F Finset.univ := by
      simp [uncIn, pairsIn, hab]
      tauto
    let p : ι := ⟨(a, b), hp⟩
    have hf := hft p
    simp only [t, Finset.mem_union, mem_slots] at hf
    rcases hf with hf | hf
    · left
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, ?_⟩)
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; exact hf.1
      · simp [oth, p]
    · right
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, ?_, ?_⟩)
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; exact hf.1
      · simp [oth, p, (ne_of_lt hab)]
  refine ⟨N, fun i => ⟨Finset.subset_union_left, ?_⟩, ?_⟩
  · have h1 : (N i).card ≤ (F i).card + (E i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h2 : (E i).card ≤ cap i := by
      rw [← Finset.card_image_of_injective _ hfi]
      have : (E i).image f ⊆ slots i := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hf := hft p
        simp only [t, Finset.mem_union, mem_slots] at hf
        rw [mem_slots]
        rcases hf with hf | hf
        · exact ⟨hp, by rw [← hp, hf.1]; exact hf.2⟩
        · exact ⟨hp, by rw [← hp, hf.1]; exact hf.2⟩
      refine (Finset.card_le_card this).trans ?_
      simp [slots]
    have := hd i
    simp only [cap] at h2
    omega
  · intro i z hiz
    by_cases hc : z ∈ F i ∨ i ∈ F z
    · rcases hc with hc | hc
      · exact Or.inl (Finset.mem_union_left _ hc)
      · exact Or.inr (Finset.mem_union_left _ hc)
    · rcases lt_or_gt_of_ne hiz with hlt | hlt
      · exact key i z hlt hc
      · exact (key z i hlt (by tauto)).symm

theorem facts (F : Fin n → Finset (Fin n)) (hF : ∀ i, i ∉ F i) (W : Finset (Fin n)) :
    2 * (pairsIn W).card + W.card = W.card * W.card ∧
    (covIn F W).card + (uncIn F W).card = (pairsIn W).card ∧
    ∑ v ∈ W, (F v).card = (arcsIn F W).card + ∑ v ∈ W, (F v \ W).card ∧
    (arcsIn F W).card ≤ 2 * (covIn F W).card ∧
    ∑ v ∈ W, (F v \ W).card ≤ W.card * (n - W.card) ∧
    W.card ≤ n ∧
    ∑ v ∈ W, (F v).card ≤ ∑ v, (F v).card := by
  refine ⟨pairs_card W, cov_add_unc F W, sum_split F W, arcs_le F hF W, ext_le F W, ?_, ?_⟩
  · have := Finset.card_le_univ W; simpa using this
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ W)

theorem sum_le_d (F : Fin n → Finset (Fin n)) (d : ℕ) (hd : ∀ i, (F i).card ≤ d)
    (W : Finset (Fin n)) : ∑ v ∈ W, (F v).card ≤ d * W.card := by
  have := Finset.sum_le_card_nsmul W (fun v => (F v).card) d (fun v _ => hd v)
  simpa [mul_comm] using this

theorem empty_case (F : Fin n → Finset (Fin n)) (d : ℕ) (W : Finset (Fin n)) (hk : W.card = 0) :
    (uncIn F W).card + ∑ v ∈ W, (F v).card ≤ d * W.card := by
  rw [Finset.card_eq_zero] at hk
  subst hk
  simp [uncIn, pairsIn]

theorem hallA (d : ℕ) (hn : n = 2*d+1) (hd3 : 3 ≤ d) (F : Fin n → Finset (Fin n))
    (hF : ∀ i, i ∉ F i) (hcost : ∑ v, (F v).card ≤ 2)
    (hnd : ∀ i j, j ∈ F i → i ∈ F j → False) :
    ∀ W : Finset (Fin n), (uncIn F W).card + ∑ v ∈ W, (F v).card ≤ d * W.card := by
  intro W
  obtain ⟨f1, f2, f3, -, f5, f6, f7⟩ := facts F hF W
  have f4 := arcs_le_one F hF W hnd
  by_cases hk : W.card = n
  · have e0 : W.card * (n - W.card) = 0 := by rw [hk]; simp
    have e1 : W.card * W.card = 2 * (d * W.card) + W.card := by rw [hk, hn]; ring
    omega
  · rcases Nat.eq_zero_or_pos W.card with h0 | h0
    · exact empty_case F d W h0
    · have hP : (uncIn F W).card ≤ (pairsIn W).card := by omega
      have hS : ∑ v ∈ W, (F v).card ≤ 2 := le_trans f7 hcost
      have hk2 : W.card ≤ 2*d := by omega
      nlinarith

theorem hallB (d : ℕ) (hn : n ≤ 2*d) (hd3 : 3 ≤ d) (F : Fin n → Finset (Fin n))
    (hF : ∀ i, i ∉ F i) (hd : ∀ i, (F i).card ≤ d) (hcost : ∑ v, (F v).card ≤ d+1) :
    ∀ W : Finset (Fin n), (uncIn F W).card + ∑ v ∈ W, (F v).card ≤ d * W.card := by
  intro W
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := facts F hF W
  have f8 := sum_le_d F d hd W
  have hS : ∑ v ∈ W, (F v).card ≤ d+1 := le_trans f7 hcost
  rcases Nat.eq_zero_or_pos W.card with h0 | h0
  · exact empty_case F d W h0
  by_cases h1 : W.card = 1
  · have : (pairsIn W).card = 0 := by rw [h1] at f1; omega
    omega
  by_cases h2 : W.card = 2*d
  · have e0 : W.card * (n - W.card) = 0 := by
      have : n - W.card = 0 := by omega
      rw [this]; simp
    have e1 : W.card * W.card = 2 * (d * W.card) := by rw [h2]; ring
    omega
  · have hP : (uncIn F W).card ≤ (pairsIn W).card := by omega
    have hk2 : W.card + 1 ≤ 2*d := by omega
    have hk1 : 2 ≤ W.card := by omega
    nlinarith

theorem hallC (d : ℕ) (hn : n ≤ 2*d) (hd3 : 3 ≤ d) (F : Fin n → Finset (Fin n))
    (hF : ∀ i, i ∉ F i) (hd : ∀ i, (F i).card ≤ d) (hcost : ∑ v, (F v).card ≤ 2*d)
    (hob : ∀ i j, i ≠ j → (F i).card = d → (F j).card = d → j ∈ F i ∨ i ∈ F j) :
    ∀ W : Finset (Fin n), (uncIn F W).card + ∑ v ∈ W, (F v).card ≤ d * W.card := by
  intro W
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := facts F hF W
  have f8 := sum_le_d F d hd W
  have hS : ∑ v ∈ W, (F v).card ≤ 2*d := le_trans f7 hcost
  rcases Nat.eq_zero_or_pos W.card with h0 | h0
  · exact empty_case F d W h0
  by_cases h1 : W.card = 1
  · have : (pairsIn W).card = 0 := by rw [h1] at f1; omega
    omega
  by_cases h2 : W.card = 2
  · have hP1 : (pairsIn W).card = 1 := by rw [h2] at f1; omega
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair huv] at hS f8 f3 ⊢
    rw [h2]
    by_cases hfull : (F u).card + (F v).card ≤ 2*d - 1
    · omega
    · have hu : (F u).card = d := by have := hd u; have := hd v; omega
      have hv : (F v).card = d := by have := hd u; have := hd v; omega
      have harc : 0 < (arcsIn F {u, v}).card := by
        rcases hob u v huv hu hv with h | h
        · exact Finset.card_pos.mpr ⟨(u, v), by simp [arcsIn, h]⟩
        · exact Finset.card_pos.mpr ⟨(v, u), by simp [arcsIn, h]⟩
      omega
  by_cases h3 : W.card + 1 = 2*d
  · have e0 : W.card * (n - W.card) ≤ W.card := by
      have : n - W.card ≤ 1 := by omega
      calc W.card * (n - W.card) ≤ W.card * 1 := Nat.mul_le_mul_left _ this
        _ = W.card := by ring
    have e1 : W.card * W.card + W.card = 2 * (d * W.card) := by
      have : W.card * W.card + W.card = W.card * (W.card + 1) := by ring
      rw [this, h3]; ring
    omega
  by_cases h4 : W.card = 2*d
  · have e0 : W.card * (n - W.card) = 0 := by
      have : n - W.card = 0 := by omega
      rw [this]; simp
    have e1 : W.card * W.card = 2 * (d * W.card) := by rw [h4]; ring
    omega
  · have hP : (uncIn F W).card ≤ (pairsIn W).card := by omega
    have hk2 : W.card + 2 ≤ 2*d := by omega
    have hk1 : 3 ≤ W.card := by omega
    nlinarith

def OKC (n d : ℕ) (P : Bool → Fin n → Finset (Fin n)) (common : Bool) : Prop :=
  ∃ M : Bool → Fin n → Finset (Fin n), (∀ b i, i ∈ M b i ∧ P b i ⊆ M b i ∧ (M b i).card ≤ d+1) ∧
    (common = true → M false = M true) ∧ ∀ i z, i ≠ z → i ∈ M true z ∨ z ∈ M false i

def FP (P : Bool → Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (P false i ∪ P true i).erase i

theorem FP_irr (P : Bool → Fin n → Finset (Fin n)) : ∀ i, i ∉ FP P i := by
  intro i h; simp [FP] at h

theorem okT_N (d : ℕ) (P : Bool → Fin n → Finset (Fin n)) (h : OKC n d P true) :
    ∃ N : Fin n → Finset (Fin n), (∀ i, FP P i ⊆ N i ∧ (N i).card ≤ d ∧ i ∉ N i) ∧
      ∀ i z, i ≠ z → z ∈ N i ∨ i ∈ N z := by
  obtain ⟨M, hM, hc, hcov⟩ := h
  have he := hc rfl
  refine ⟨fun i => (M false i).erase i, fun i => ⟨?_, ?_, by simp⟩, ?_⟩
  · intro x hx
    simp only [FP, Finset.mem_erase, Finset.mem_union] at hx
    refine Finset.mem_erase.mpr ⟨hx.1, ?_⟩
    rcases hx.2 with h1 | h1
    · exact (hM false i).2.1 h1
    · rw [he]; exact (hM true i).2.1 h1
  · rw [Finset.card_erase_of_mem (hM false i).1]
    have := (hM false i).2.2
    omega
  · intro i z hiz
    rcases hcov i z hiz with h1 | h1
    · right; rw [← he] at h1; exact Finset.mem_erase.mpr ⟨hiz, h1⟩
    · left; exact Finset.mem_erase.mpr ⟨Ne.symm hiz, h1⟩

theorem mkT (d : ℕ) (P : Bool → Fin n → Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (hN : ∀ i, FP P i ⊆ N i ∧ (N i).card ≤ d) (hcov : ∀ i z, i ≠ z → z ∈ N i ∨ i ∈ N z) :
    OKC n d P true := by
  refine ⟨fun _ i => insert i (N i), fun b i => ⟨Finset.mem_insert_self _ _, ?_, ?_⟩,
    fun _ => rfl, ?_⟩
  · intro x hx
    by_cases e : x = i
    · rw [e]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply (hN i).1
      simp only [FP, Finset.mem_erase, Finset.mem_union]
      refine ⟨e, ?_⟩
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
  · exact (Finset.card_insert_le _ _).trans (by have := (hN i).2; omega)
  · intro i z hiz
    rcases hcov i z hiz with h1 | h1
    · right; exact Finset.mem_insert_of_mem h1
    · left; exact Finset.mem_insert_of_mem h1

theorem unc_zero (N : Fin n → Finset (Fin n)) (hcov : ∀ i z, i ≠ z → z ∈ N i ∨ i ∈ N z)
    (W : Finset (Fin n)) : (uncIn N W).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [uncIn, pairsIn, Finset.mem_filter] at hp
  exact hp.2 (hcov p.1 p.2 (ne_of_lt hp.1.2))

theorem obsA (d : ℕ) (hn : n = 2*d+1) (P : Bool → Fin n → Finset (Fin n))
    (h : ∃ i j, i ≠ j ∧ j ∈ FP P i ∧ i ∈ FP P j) : ¬ OKC n d P true := by
  intro hok
  obtain ⟨N, hN, hcov⟩ := okT_N d P hok
  obtain ⟨i, j, hij, h1, h2⟩ := h
  have hNi : ∀ i, i ∉ N i := fun i => (hN i).2.2
  obtain ⟨f1, f2, f3, -, f5, f6, -⟩ := facts N hNi Finset.univ
  have hu := unc_zero N hcov Finset.univ
  have hsum := sum_le_d N d (fun i => (hN i).2.1) Finset.univ
  have hlt : (covIn N Finset.univ).card + 1 ≤ (arcsIn N Finset.univ).card := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact cov_lt N hNi _ i j (Finset.mem_univ _) (Finset.mem_univ _) hl ((hN i).1 h1) ((hN j).1 h2)
    · exact cov_lt N hNi _ j i (Finset.mem_univ _) (Finset.mem_univ _) hl ((hN j).1 h2) ((hN i).1 h1)
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hc] at f1 f5 hsum
  have e0 : n * (n - n) = 0 := by simp
  have e1 : n * n = 2 * (d * n) + n := by rw [hn]; ring
  omega

theorem obsB (d : ℕ) (P : Bool → Fin n → Finset (Fin n))
    (h : ∃ i, d < (FP P i).card) : ¬ OKC n d P true := by
  intro hok
  obtain ⟨N, hN, -⟩ := okT_N d P hok
  obtain ⟨i, hi⟩ := h
  have := (Finset.card_le_card (hN i).1).trans (hN i).2.1
  omega

theorem obsC (d : ℕ) (P : Bool → Fin n → Finset (Fin n))
    (h : ∃ i j, i ≠ j ∧ (FP P i).card = d ∧ (FP P j).card = d ∧ j ∉ FP P i ∧ i ∉ FP P j) :
    ¬ OKC n d P true := by
  intro hok
  obtain ⟨N, hN, hcov⟩ := okT_N d P hok
  obtain ⟨i, j, hij, h1, h2, h3, h4⟩ := h
  have ei : FP P i = N i := Finset.eq_of_subset_of_card_le (hN i).1 (by rw [h1]; exact (hN i).2.1)
  have ej : FP P j = N j := Finset.eq_of_subset_of_card_le (hN j).1 (by rw [h2]; exact (hN j).2.1)
  rcases hcov i j hij with c | c
  · rw [← ei] at c; exact h3 c
  · rw [← ej] at c; exact h4 c

theorem rowBound (d : ℕ) (P : Bool → Fin n → Finset (Fin n))
    (hel : ∀ i, (P true i).erase i = ∅) (h : OKC n d P false) : ∀ i, (FP P i).card ≤ d := by
  obtain ⟨M, hM, -, -⟩ := h
  intro i
  have hsub : FP P i ⊆ (M false i).erase i := by
    intro x hx
    simp only [FP, Finset.mem_erase, Finset.mem_union] at hx
    refine Finset.mem_erase.mpr ⟨hx.1, ?_⟩
    rcases hx.2 with h1 | h1
    · exact (hM false i).2.1 h1
    · exfalso
      have : x ∈ (P true i).erase i := Finset.mem_erase.mpr ⟨hx.1, h1⟩
      rw [hel i] at this
      simp at this
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (hM false i).1] at this
  have := (hM false i).2.2
  omega

theorem modfix (x y n : ℕ) (hy : y < n) (h : x = y ∨ x = y + n) : x % n = y := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hy
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem winOK (d : ℕ) (hn : 0 < n) (P : Bool → Fin n → Finset (Fin n)) (G : Bool → ℕ → ℕ → ℕ)
    (h0 : ∀ b (i : Fin n), G b i.val 0 % n = i.val)
    (hP : ∀ b (i x : Fin n), x ∈ P b i → ∃ a < d+1, G b i.val a % n = x.val)
    (hcov : ∀ i z : ℕ, i < n → z < n → i ≠ z →
      (∃ a < d+1, G true z a % n = i) ∨ (∃ a < d+1, G false i a % n = z)) :
    OKC n d P false := by
  let M : Bool → Fin n → Finset (Fin n) := fun b i =>
    (Finset.range (d+1)).image (fun a => (⟨G b i.val a % n, Nat.mod_lt _ hn⟩ : Fin n))
  have mem : ∀ b i x, x ∈ M b i ↔ ∃ a < d+1, G b i.val a % n = x.val := by
    intro b i x
    simp only [M, Finset.mem_image, Finset.mem_range, Fin.ext_iff]
  refine ⟨M, fun b i => ⟨?_, ?_, ?_⟩, fun h => absurd h (by simp), ?_⟩
  · rw [mem]; exact ⟨0, by omega, h0 b i⟩
  · intro x hx; rw [mem]; exact hP b i x hx
  · exact Finset.card_image_le.trans (by simp)
  · intro i z hiz
    rcases hcov i.val z.val i.isLt z.isLt (fun e => hiz (Fin.ext e)) with h | h
    · left; rw [mem]; exact h
    · right; rw [mem]; exact h

theorem card_int (a b : ℕ) (hb : b < n) :
    (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ b)).card = b + 1 - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ b)).map Fin.valEmbedding
      = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, Nat.card_Icc]

-- the existence witnesses

def PA (n : ℕ) : Bool → Fin n → Finset (Fin n) := fun b i =>
  Finset.univ.filter (fun j : Fin n =>
    b = false ∧ ((i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 1) ∨ (i.val = 1 ∧ 0 ≤ j.val ∧ j.val ≤ 0)))

theorem PA_ok (d : ℕ) (hn : n = 2*d+1) (hd3 : 3 ≤ d) : OKC n d (PA n) false := by
  refine winOK d (by omega) (PA n)
    (fun b i a => if b = false then i + (if a = d then 2*d else a)
      else i + (if a = 0 then 0 else a+1)) ?_ ?_ ?_
  · intro b i
    cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false] <;>
      (apply modfix _ _ _ i.isLt; (try split_ifs) <;> omega)
  · intro b i x hx
    simp only [PA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨rfl, hx⟩ := hx
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
    rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨1, by omega, modfix _ _ _ x.isLt (by split_ifs <;> omega)⟩
    · exact ⟨d, by omega, modfix _ _ _ x.isLt (by split_ifs <;> omega)⟩
  · intro i z hi hz hiz
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
    rcases le_or_gt i z with hl | hl
    · by_cases r1 : z - i ≤ d - 1
      · right; exact ⟨z - i, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
      · by_cases r2 : z - i = 2*d
        · right; exact ⟨d, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
        · left; exact ⟨n - (z - i) - 1, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
    · by_cases r1 : z + n - i ≤ d - 1
      · right; exact ⟨z + n - i, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
      · by_cases r2 : z + n - i = 2*d
        · right; exact ⟨d, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
        · left; exact ⟨i - z - 1, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩

def PB (n d : ℕ) : Bool → Fin n → Finset (Fin n) := fun b i =>
  Finset.univ.filter (fun j : Fin n => i.val = 0 ∧
    ((b = false ∧ 1 ≤ j.val ∧ j.val ≤ d) ∨ (b = true ∧ d+1 ≤ j.val ∧ j.val ≤ d+1)))

theorem PB_ok (d : ℕ) (hn : n ≤ 2*d) (hn2 : d+2 ≤ n) (hd3 : 3 ≤ d) : OKC n d (PB n d) false := by
  refine winOK d (by omega) (PB n d)
    (fun b i a => if b = false then i + a else i + (if a = d then d+1 else a)) ?_ ?_ ?_
  · intro b i
    cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false] <;>
      (apply modfix _ _ _ i.isLt; (try split_ifs) <;> omega)
  · intro b i x hx
    simp only [PB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h0, hx⟩ := hx
    rcases hx with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
    · simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
      exact ⟨x.val, by omega, modfix _ _ _ x.isLt (by omega)⟩
    · simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
      exact ⟨d, by omega, modfix _ _ _ x.isLt (by split_ifs <;> omega)⟩
  · intro i z hi hz hiz
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
    rcases le_or_gt i z with hl | hl
    · by_cases r1 : z - i ≤ d
      · right; exact ⟨z - i, by omega, modfix _ _ _ hz (by omega)⟩
      · left; exact ⟨n - (z - i), by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
    · by_cases r1 : z + n - i ≤ d
      · right; exact ⟨z + n - i, by omega, modfix _ _ _ hz (by omega)⟩
      · left; exact ⟨i - z, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩

def PC (n d : ℕ) : Bool → Fin n → Finset (Fin n) := fun b i =>
  Finset.univ.filter (fun j : Fin n => b = false ∧ (i.val = 0 ∨ i.val = 1) ∧
    2 ≤ j.val ∧ j.val ≤ d+1)

theorem PC_ok (d : ℕ) (hn : n ≤ 2*d) (hn2 : d+2 ≤ n) (hd3 : 3 ≤ d) : OKC n d (PC n d) false := by
  refine winOK d (by omega) (PC n d)
    (fun b i a => if b = false then (if i = 0 then (if a = 0 then 0 else a+1) else i + a)
      else (if i = 1 then (if a = d then 0 else a+1) else i + a)) ?_ ?_ ?_
  · intro b i
    cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false] <;>
      (apply modfix _ _ _ i.isLt; (try split_ifs) <;> omega)
  · intro b i x hx
    simp only [PC, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨rfl, hi, h2, h3⟩ := hx
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
    exact ⟨x.val - 1, by omega, modfix _ _ _ x.isLt (by split_ifs <;> omega)⟩
  · intro i z hi hz hiz
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ite_true, ite_false]
    by_cases ei : i = 0
    · by_cases ez : z = 1
      · left; exact ⟨d, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
      · by_cases zs : z ≤ d+1
        · right; exact ⟨z - 1, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
        · left; exact ⟨n - z, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
    · by_cases ez : z = 1
      · by_cases is : i ≤ d
        · left; exact ⟨i - 1, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
        · right; exact ⟨n + 1 - i, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
      · rcases le_or_gt i z with hl | hl
        · by_cases r1 : z - i ≤ d
          · right; exact ⟨z - i, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
          · left; exact ⟨n - (z - i), by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩
        · by_cases r1 : z + n - i ≤ d
          · right; exact ⟨z + n - i, by omega, modfix _ _ _ hz (by split_ifs <;> omega)⟩
          · left; exact ⟨i - z, by omega, modfix _ _ _ hi (by split_ifs <;> omega)⟩

theorem FP_PA (i : Fin n) : FP (PA n) i = if i.val = 0 then
    Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ 1) else if i.val = 1 then
    Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ 0) else ∅ := by
  ext j
  simp only [FP, PA, Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.true_eq_false, false_and, or_false]
  have hij : j = i ↔ j.val = i.val := Fin.ext_iff
  split_ifs with h1 h2 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty] <;> rw [ne_eq, hij] <;> constructor <;> intro hh
  all_goals first
    | omega
    | (rcases hh with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega)
    | (rcases hh with ⟨-, h | h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, h' | h'⟩ <;> omega)

theorem FP_PB (d : ℕ) (i : Fin n) : FP (PB n d) i = if i.val = 0 then
    Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ d+1) else ∅ := by
  ext j
  simp only [FP, PB, Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.true_eq_false, Bool.false_eq_true, false_and, true_and, or_false, false_or]
  have hij : j = i ↔ j.val = i.val := Fin.ext_iff
  split_ifs with h1 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty] <;> rw [ne_eq, hij] <;> constructor <;> intro hh
  all_goals first
    | omega
    | (rcases hh with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega)
    | (rcases hh with ⟨-, h | h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, h' | h'⟩ <;> omega)

theorem FP_PC (d : ℕ) (i : Fin n) : FP (PC n d) i = if i.val = 0 ∨ i.val = 1 then
    Finset.univ.filter (fun j : Fin n => 2 ≤ j.val ∧ j.val ≤ d+1) else ∅ := by
  ext j
  simp only [FP, PC, Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.true_eq_false, false_and, or_false]
  have hij : j = i ↔ j.val = i.val := Fin.ext_iff
  split_ifs with h1 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty] <;> rw [ne_eq, hij] <;> constructor <;> intro hh
  all_goals first
    | omega
    | (rcases hh with ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega)
    | (rcases hh with ⟨-, h | h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, -⟩ <;> omega)
    | (rcases hh with ⟨-, h, h' | h'⟩ <;> omega)

theorem exA (d : ℕ) (hn : n = 2*d+1) (hd3 : 3 ≤ d) :
    (∀ i, (PA n true i).erase i = ∅) ∧ ∑ i, (FP (PA n) i).card = 2 ∧
      OKC n d (PA n) false ∧ ¬ OKC n d (PA n) true := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  refine ⟨fun i => by ext j; simp [PA], ?_, PA_ok d hn hd3, ?_⟩
  · rw [Fintype.sum_eq_add (⟨0, h0⟩ : Fin n) ⟨1, h1⟩ (by simp [Fin.ext_iff])]
    · rw [FP_PA, FP_PA]
      simp only [ite_true, one_ne_zero, ite_false]
      rw [card_int 1 1 h1, card_int 0 0 h0]
    · intro x hx
      rw [FP_PA]
      have a : x.val ≠ 0 := fun e => hx.1 (Fin.ext e)
      have b : x.val ≠ 1 := fun e => hx.2 (Fin.ext e)
      simp [a, b]
  · apply obsA d hn
    refine ⟨⟨0, h0⟩, ⟨1, h1⟩, by simp [Fin.ext_iff], ?_, ?_⟩
    · rw [FP_PA]; simp
    · rw [FP_PA]; simp

theorem exB (d : ℕ) (hn : n ≤ 2*d) (hn2 : d+2 ≤ n) (hd3 : 3 ≤ d) :
    ∑ i, (FP (PB n d) i).card = d+1 ∧ OKC n d (PB n d) false ∧ ¬ OKC n d (PB n d) true := by
  have h0 : (0 : ℕ) < n := by omega
  have hc : (FP (PB n d) ⟨0, h0⟩).card = d+1 := by
    rw [FP_PB]; simp only [ite_true]; rw [card_int 1 (d+1) (by omega)]; omega
  refine ⟨?_, PB_ok d hn hn2 hd3, obsB d _ ⟨⟨0, h0⟩, by omega⟩⟩
  rw [Fintype.sum_eq_single (⟨0, h0⟩ : Fin n)]
  · exact hc
  · intro x hx
    rw [FP_PB]
    have a : x.val ≠ 0 := fun e => hx (Fin.ext e)
    simp [a]

theorem exC (d : ℕ) (hn : n ≤ 2*d) (hn2 : d+2 ≤ n) (hd3 : 3 ≤ d) :
    (∀ i, (PC n d true i).erase i = ∅) ∧ ∑ i, (FP (PC n d) i).card = 2*d ∧
      OKC n d (PC n d) false ∧ ¬ OKC n d (PC n d) true := by
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  have hc : ∀ i : Fin n, i.val = 0 ∨ i.val = 1 → (FP (PC n d) i).card = d := by
    intro i hi
    rw [FP_PC]; simp only [hi, ite_true]; rw [card_int 2 (d+1) (by omega)]; omega
  refine ⟨fun i => by ext j; simp [PC], ?_, PC_ok d hn hn2 hd3, ?_⟩
  · rw [Fintype.sum_eq_add (⟨0, h0⟩ : Fin n) ⟨1, h1⟩ (by simp [Fin.ext_iff])]
    · rw [hc _ (Or.inl rfl), hc _ (Or.inr rfl)]; ring
    · intro x hx
      rw [FP_PC]
      have a : x.val ≠ 0 := fun e => hx.1 (Fin.ext e)
      have b : x.val ≠ 1 := fun e => hx.2 (Fin.ext e)
      simp [a, b]
  · apply obsC d
    refine ⟨⟨0, h0⟩, ⟨1, h1⟩, by simp [Fin.ext_iff], hc _ (Or.inl rfl), hc _ (Or.inr rfl), ?_, ?_⟩
    · rw [FP_PC]; simp
    · rw [FP_PC]; simp

theorem single_le (P : Bool → Fin n → Finset (Fin n)) (i : Fin n) :
    (FP P i).card ≤ ∑ v, (FP P v).card :=
  Finset.single_le_sum (f := fun v => (FP P v).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem comb (d : ℕ) (hd3 : 3 ≤ d) (h1 : d+2 ≤ n) (h2 : n ≤ 2*d+1) (rowOnly : Bool) :
    (∀ P : Bool → Fin n → Finset (Fin n), (rowOnly = true → ∀ i, (P true i).erase i = ∅) →
      OKC n d P false →
      ∑ i, (FP P i).card ≤ (if n = 2*d+1 then 2 else if rowOnly then 2*d else d+1) →
      (¬ OKC n d P true ↔
        if n = 2*d+1 then ∃ i j, i ≠ j ∧ j ∈ FP P i ∧ i ∈ FP P j
        else if rowOnly then ∃ i j, i ≠ j ∧ (FP P i).card = d ∧ (FP P j).card = d ∧
          j ∉ FP P i ∧ i ∉ FP P j
        else ∃ i, d < (FP P i).card)) ∧
    ∃ P : Bool → Fin n → Finset (Fin n), (rowOnly = true → ∀ i, (P true i).erase i = ∅) ∧
      ∑ i, (FP P i).card = (if n = 2*d+1 then 2 else if rowOnly then 2*d else d+1) ∧
      OKC n d P false ∧ ¬ OKC n d P true := by
  by_cases hA : n = 2*d+1
  · simp only [hA, if_true]
    subst hA
    refine ⟨fun P _ _ hcost => ⟨fun hno => ?_, obsA d rfl P⟩, ?_⟩
    · by_contra hcon
      apply hno
      have hd : ∀ i, (FP P i).card ≤ d := fun i => by have := single_le P i; omega
      have hnd : ∀ i j, j ∈ FP P i → i ∈ FP P j → False := by
        intro i j a b
        have hij : i ≠ j := fun e => FP_irr P i (by rw [e] at a ⊢; exact e ▸ a)
        exact hcon ⟨i, j, hij, a, b⟩
      obtain ⟨N, hN, hcov⟩ := suff d (FP P) hd (hallA d rfl hd3 (FP P) (FP_irr P) hcost hnd)
      exact mkT d P N hN hcov
    · obtain ⟨e1, e2, e3, e4⟩ := exA (n := 2*d+1) d rfl hd3
      exact ⟨PA (2*d+1), fun _ => e1, e2, e3, e4⟩
  · simp only [hA, if_false]
    have hn : n ≤ 2*d := by omega
    cases rowOnly with
    | true =>
      simp only [if_true]
      refine ⟨fun P hel hok hcost => ⟨fun hno => ?_, obsC d P⟩, ?_⟩
      · by_contra hcon
        apply hno
        have hd := rowBound d P (hel (by simp)) hok
        have hob : ∀ i j, i ≠ j → (FP P i).card = d → (FP P j).card = d →
            j ∈ FP P i ∨ i ∈ FP P j := by
          intro i j hij a b
          by_contra hc
          exact hcon ⟨i, j, hij, a, b, (not_or.mp hc).1, (not_or.mp hc).2⟩
        obtain ⟨N, hN, hcov⟩ := suff d (FP P) hd (hallC d hn hd3 (FP P) (FP_irr P) hd hcost hob)
        exact mkT d P N hN hcov
      · obtain ⟨e1, e2, e3, e4⟩ := exC d hn h1 hd3
        exact ⟨PC n d, fun _ => e1, e2, e3, e4⟩
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨fun P _ _ hcost => ⟨fun hno => ?_, obsB d P⟩, ?_⟩
      · by_contra hcon
        apply hno
        have hd : ∀ i, (FP P i).card ≤ d := by
          intro i; by_contra hc; exact hcon ⟨i, by omega⟩
        obtain ⟨N, hN, hcov⟩ := suff d (FP P) hd (hallB d hn hd3 (FP P) (FP_irr P) hd hcost)
        exact mkT d P N hN hcov
      · obtain ⟨e1, e2, e3⟩ := exB d hn h1 hd3
        exact ⟨PB n d, fun h => absurd h (by simp), e1, e2, e3⟩

end comb

theorem okEq (n h d : ℕ) (hd : 2^h = d+1) (P : Bool → Fin n → Finset (Fin n)) (common : Bool) :
    (∃ (M : Bool → Fin n → Finset (Fin n)) (C : Circuit),
      (∀ b i, i ∈ M b i ∧ P b i ⊆ M b i) ∧ (common = true → M false = M true) ∧
      (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ∧
      (PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
        (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)))
    ↔ OKC n d P common := by
  constructor
  · rintro ⟨M, C, hPM, hcm, hfit, ⟨hrb, hor, hword⟩, ⟨level, hl0, hlev⟩⟩
    have hc := need n h M C hrb hor hword level hl0 hlev
    refine ⟨M, fun b i => ⟨(hPM b i).1, (hPM b i).2, by rw [← hd]; exact hc b i⟩, hcm,
      fun i z hiz => ?_⟩
    obtain ⟨j, hj1, hj2, hj3⟩ := hfit i z hiz
    by_cases e : j = i
    · left; rw [← e]; exact hj2
    · right
      have ez : j = z := by
        by_contra h'
        exact e (hj3.mpr h')
      rw [← ez]; exact hj1
  · rintro ⟨M, hM, hcm, hcov⟩
    obtain ⟨C, hmk, hsh⟩ := build n h M (fun b i => ⟨(hM b i).1, by rw [hd]; exact (hM b i).2.2⟩)
    refine ⟨M, C, fun b i => ⟨(hM b i).1, (hM b i).2.1⟩, hcm, ?_, hmk, hsh⟩
    intro i z hiz
    rcases hcov i z hiz with h1 | h1
    · exact ⟨i, (hM false i).1, h1, ⟨fun _ => hiz, fun _ => rfl⟩⟩
    · exact ⟨z, h1, (hM true z).1, ⟨fun e => absurd e.symm hiz, fun e => absurd rfl e⟩⟩

end PEqualNP.Outside.L_lib_1913

theorem PEqualNP.Outside.L_lib_1913 : ∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 2 ≤ h →
    let d := 2^h-1
    d+2 ≤ n → n ≤ 2*d+1 →
    let F := fun (P : Bool → Fin n → Finset (Fin n)) (i : Fin n) => (P false i ∪ P true i).erase i
    let cost := fun (P : Bool → Fin n → Finset (Fin n)) => Finset.univ.sum (fun i => (F P i).card)
    let ok := fun (P : Bool → Fin n → Finset (Fin n)) (common : Bool) =>
      ∃ M C, (∀ b i, i ∈ M b i ∧ P b i ⊆ M b i) ∧ (common = true → M false = M true) ∧
        fits M ∧ makes M C ∧ shallow C h
    ∀ rowOnly : Bool,
      let eligible := fun (P : Bool → Fin n → Finset (Fin n)) =>
        rowOnly = true → ∀ i, (P true i).erase i = ∅
      let t := if n = 2*d+1 then 2 else if rowOnly then 2*d else d+1
      (∀ P, eligible P → ok P false → cost P ≤ t →
        (¬ ok P true ↔
          if n = 2*d+1 then ∃ i j, i ≠ j ∧ j ∈ F P i ∧ i ∈ F P j
          else if rowOnly then ∃ i j, i ≠ j ∧ (F P i).card = d ∧ (F P j).card = d ∧
            j ∉ F P i ∧ i ∉ F P j
          else ∃ i, d < (F P i).card)) ∧
      ∃ P, eligible P ∧ cost P = t ∧ ok P false ∧ ¬ ok P true := by
  intro n hn fits makes shallow h hh d hdn hn2 F cost ok rowOnly eligible t
  have hpow : 4 ≤ 2^h := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hd : 2^h = d+1 := by
    have : d = 2^h - 1 := rfl
    omega
  have hd3 : 3 ≤ d := by
    have : d = 2^h - 1 := rfl
    omega
  have key : ∀ P c, ok P c ↔ PEqualNP.Outside.L_lib_1913.OKC n d P c :=
    fun P c => PEqualNP.Outside.L_lib_1913.okEq n h d hd P c
  obtain ⟨c1, c2⟩ := PEqualNP.Outside.L_lib_1913.comb (n := n) d hd3 hdn hn2 rowOnly
  refine ⟨fun P hel hok hcost => ?_, ?_⟩
  · rw [key] at hok
    rw [key]
    exact c1 P hel hok hcost
  · obtain ⟨P, hel, hc, hok, hnok⟩ := c2
    exact ⟨P, hel, hc, (key P false).mpr hok, fun h => hnok ((key P true).mp h)⟩
