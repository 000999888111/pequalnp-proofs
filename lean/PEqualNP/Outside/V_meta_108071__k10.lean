import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108071__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT.LinkN

def targetNat : ℕ := 340282346717448736815680006022976503808

def fMain (x : Fin 7 → Bool) : Bool := targetNat.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

theorem witness_fanInTwo : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem tableIndex_lt {n : ℕ} (x : Fin n → Bool) : tableIndex x < 2 ^ n := by
  have h : tableIndex x ≤ Finset.univ.sum (fun i : Fin n => 2 ^ i.val) := by
    unfold tableIndex
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h2 : Finset.univ.sum (fun i : Fin n => 2 ^ i.val) + 1 = 2 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) n]
    have hsum : ∀ m, (Finset.range m).sum (fun k => 2 ^ k) + 1 = 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_right_comm, ih, Nat.pow_succ, Nat.mul_two]
    exact hsum n
  omega

theorem tableIndex_bits {n : ℕ} (x : Fin n → Bool) :
    ∀ i : Fin n, (tableIndex x).testBit i.val = x i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i
    have hsplit : tableIndex x =
        2 ^ m * (if x (Fin.last m) = true then 1 else 0) + tableIndex (fun j : Fin m => x j.castSucc) := by
      unfold tableIndex
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      split_ifs <;> omega
    have hlt : tableIndex (fun j : Fin m => x j.castSucc) < 2 ^ m :=
      tableIndex_lt (fun j : Fin m => x j.castSucc)
    rw [hsplit, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hi : i.val < m
    · rw [if_pos hi]
      have := ih (fun j : Fin m => x j.castSucc) ⟨i.val, hi⟩
      simpa using this
    · have him : i = Fin.last m := Fin.ext (by simp; omega)
      subst him
      rw [if_neg (by simp), Fin.val_last, Nat.sub_self]
      cases x (Fin.last m) <;> simp

theorem list_ofFn_eq_xr {n : ℕ} (x : Fin n → Bool) :
    List.ofFn x = xr n (tableIndex x) := by
  unfold xr
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (tableIndex_bits x ⟨i, by simpa using h1⟩).symm

theorem upper_check :
    ∀ r : Fin 128, witness.eval (xr 7 r.val) = targetNat.testBit r.val := by
  decide +kernel

theorem upperHalf : HasCircuitSize 7 fMain 10 := by
  refine ⟨witness, witness_fanInTwo, by simp [Circuit.size, witness], ?_⟩
  intro x
  rw [list_ofFn_eq_xr, fMain]
  exact upper_check ⟨tableIndex x, tableIndex_lt x⟩

def tblFun (n : ℕ) (T : ℕ) (x : Fin n → Bool) : Bool := T.testBit (tableIndex x)

theorem tableIndex_of_bits {n : ℕ} (r : ℕ) (hr : r < 2 ^ n) :
    tableIndex (fun i : Fin n => r.testBit i.val) = r := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact tableIndex_bits (fun i : Fin n => r.testBit i.val) ⟨k, hk⟩
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt (fun i : Fin n => r.testBit i.val))
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    rw [h1, h2]

theorem rowFun_tblFun {n : ℕ} (T r : ℕ) (hr : r < 2 ^ n) :
    rowFun n (tblFun n T) r = T.testBit r := by
  unfold rowFun tblFun
  rw [tableIndex_of_bits r hr]

def insBit (p : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  (r % 2 ^ p) + (if b then 2 ^ p else 0) + (r / 2 ^ p) * 2 ^ (p + 1)

theorem insBit_lt {n p r : ℕ} (hp : p < n + 1) (b : Bool) (hr : r < 2 ^ n) :
    insBit p b r < 2 ^ (n + 1) := by
  unfold insBit
  have h1 : r % 2 ^ p < 2 ^ p := Nat.mod_lt r (Nat.two_pow_pos p)
  have h2 : r / 2 ^ p < 2 ^ (n - p) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hr
  have h3 : (r / 2 ^ p + 1) * 2 ^ (p + 1) ≤ 2 ^ (n - p) * 2 ^ (p + 1) :=
    Nat.mul_le_mul_right _ h2
  rw [← Nat.pow_add, show n - p + (p + 1) = n + 1 by omega] at h3
  have h4 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ]; omega
  rw [Nat.add_mul, Nat.one_mul] at h3
  have h5 : r % 2 ^ p + (if b then 2 ^ p else 0) < 2 ^ (p + 1) := by
    rw [h4]; split_ifs <;> omega
  omega

theorem testBit_insBit {p r k : ℕ} (b : Bool) :
    (insBit p b r).testBit k =
      if k < p then r.testBit k else if k = p then b else r.testBit (k - 1) := by
  unfold insBit
  have h1 : r % 2 ^ p < 2 ^ p := Nat.mod_lt r (Nat.two_pow_pos p)
  have h2 : r % 2 ^ p + (if b then 2 ^ p else 0) < 2 ^ (p + 1) := by
    rw [Nat.pow_succ]; split_ifs <;> omega
  have h3 : r % 2 ^ p + (if b then 2 ^ p else 0) + r / 2 ^ p * 2 ^ (p + 1) =
      2 ^ (p + 1) * (r / 2 ^ p) + (r % 2 ^ p + (if b then 2 ^ p else 0)) := by
    rw [Nat.mul_comm (r / 2 ^ p), Nat.add_comm]
  rw [h3, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hlt : k < p + 1
  · rw [if_pos hlt]
    have h4 : r % 2 ^ p + (if b then 2 ^ p else 0) = 2 ^ p * (if b then 1 else 0) + r % 2 ^ p := by
      cases b <;> simp [Nat.add_comm]
    rw [h4, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hkp : k < p
    · rw [if_pos hkp, if_pos hkp, Nat.testBit_mod_two_pow, decide_eq_true hkp, Bool.true_and]
    · have hke : k = p := by omega
      subst hke
      rw [if_neg hkp, if_neg hkp, if_pos rfl, Nat.sub_self]
      cases b <;> simp
  · rw [if_neg hlt, if_neg (by omega), if_neg (by omega)]
    rw [Nat.testBit_div_two_pow]
    congr 1
    omega

def elimStep (n : ℕ) (M : Model) (j : ℕ) (st : List Gate × (ℕ → Bool ⊕ ℕ)) :
    List Gate × (ℕ → Bool ⊕ ℕ) :=
  let gs := st.1
  let mp := st.2
  let op := M.op j
  let v1 := mp (M.s1 j)
  let v2 := mp (M.s2 j)
  let w := n + 1 + j
  if op = 2 then
    (gs, Function.update mp w (Sum.inl true))
  else if op = 3 then
    match v1 with
    | Sum.inl c => (gs, Function.update mp w (Sum.inl (!c)))
    | Sum.inr a => (gs ++ [⟨GateOp.not, [a]⟩], Function.update mp w (Sum.inr (n + gs.length)))
  else if op = 0 then
    match v1, v2 with
    | Sum.inl false, _ => (gs, Function.update mp w (Sum.inl false))
    | _, Sum.inl false => (gs, Function.update mp w (Sum.inl false))
    | Sum.inl true, v => (gs, Function.update mp w v)
    | v, Sum.inl true => (gs, Function.update mp w v)
    | Sum.inr a, Sum.inr b =>
      (gs ++ [⟨GateOp.and, [a, b]⟩], Function.update mp w (Sum.inr (n + gs.length)))
  else
    match v1, v2 with
    | Sum.inl true, _ => (gs, Function.update mp w (Sum.inl true))
    | _, Sum.inl true => (gs, Function.update mp w (Sum.inl true))
    | Sum.inl false, v => (gs, Function.update mp w v)
    | v, Sum.inl false => (gs, Function.update mp w v)
    | Sum.inr a, Sum.inr b =>
      (gs ++ [⟨GateOp.or, [a, b]⟩], Function.update mp w (Sum.inr (n + gs.length)))

def elimInit (n p : ℕ) (b : Bool) : List Gate × (ℕ → Bool ⊕ ℕ) :=
  ([], fun k => if k < p then Sum.inr k else if k = p then Sum.inl b
    else if k < n + 1 then Sum.inr (k - 1) else Sum.inl false)

def elimState (n p : ℕ) (b : Bool) (M : Model) : ℕ → List Gate × (ℕ → Bool ⊕ ℕ)
  | 0 => elimInit n p b
  | j + 1 => elimStep n M j (elimState n p b M j)

def elimKept (n p : ℕ) (b : Bool) (M : Model) (j : ℕ) : Bool :=
  let mp := (elimState n p b M j).2
  let op := M.op j
  if op = 2 then false
  else if op = 3 then
    match mp (M.s1 j) with | Sum.inr _ => true | Sum.inl _ => false
  else
    match mp (M.s1 j), mp (M.s2 j) with | Sum.inr _, Sum.inr _ => true | _, _ => false

theorem elimState_fanInTwo (n p : ℕ) (b : Bool) (M : Model) (k : ℕ) :
    ∀ g ∈ (elimState n p b M k).1,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction k with
  | zero => intro g hg; simp [elimState, elimInit] at hg
  | succ j ih =>
    intro g hg
    simp only [elimState, elimStep] at hg
    split_ifs at hg
    · exact ih g hg
    · cases h1 : (elimState n p b M j).2 (M.s1 j) <;> rw [h1] at hg
      · exact ih g hg
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact ih g h
        · simp
    · cases h1 : (elimState n p b M j).2 (M.s1 j) <;> cases h2 : (elimState n p b M j).2 (M.s2 j) <;>
        rw [h1, h2] at hg
      · rename_i c1 c2; cases c1 <;> cases c2 <;> exact ih g hg
      · rename_i c1 _; cases c1 <;> exact ih g hg
      · rename_i _ c2; cases c2 <;> exact ih g hg
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact ih g h
        · simp
    · cases h1 : (elimState n p b M j).2 (M.s1 j) <;> cases h2 : (elimState n p b M j).2 (M.s2 j) <;>
        rw [h1, h2] at hg
      · rename_i c1 c2; cases c1 <;> cases c2 <;> exact ih g hg
      · rename_i c1 _; cases c1 <;> exact ih g hg
      · rename_i _ c2; cases c2 <;> exact ih g hg
      · simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact ih g h
        · simp

theorem elimState_len_step (n p : ℕ) (b : Bool) (M : Model) (j : ℕ) :
    (elimState n p b M (j + 1)).1.length =
      (elimState n p b M j).1.length + if elimKept n p b M j then 1 else 0 := by
  simp only [elimState, elimStep, elimKept]
  by_cases ho2 : M.op j = 2
  · simp [ho2]
  · by_cases ho3 : M.op j = 3
    · simp only [ho2, ho3, ↓reduceIte]
      cases (elimState n p b M j).2 (M.s1 j) <;> simp
    · by_cases ho0 : M.op j = 0
      · simp only [ho2, ho3, ho0, ↓reduceIte]
        cases (elimState n p b M j).2 (M.s1 j) with
        | inl c1 =>
          cases c1
          · simp
          · cases (elimState n p b M j).2 (M.s2 j) with
            | inl c2 => cases c2 <;> simp
            | inr _ => simp
        | inr _ =>
          cases (elimState n p b M j).2 (M.s2 j) with
          | inl c2 => cases c2 <;> simp
          | inr _ => simp
      · simp only [ho2, ho3, ho0, ↓reduceIte]
        cases (elimState n p b M j).2 (M.s1 j) with
        | inl c1 =>
          cases c1
          · cases (elimState n p b M j).2 (M.s2 j) with
            | inl c2 => cases c2 <;> simp
            | inr _ => simp
          · simp
        | inr _ =>
          cases (elimState n p b M j).2 (M.s2 j) with
          | inl c2 => cases c2 <;> simp
          | inr _ => simp

theorem elimState_len (n p : ℕ) (b : Bool) (M : Model) (k : ℕ) :
    (elimState n p b M k).1.length = ((Finset.range k).filter fun j => elimKept n p b M j = true).card := by
  induction k with
  | zero => simp [elimState, elimInit]
  | succ j ih =>
    rw [elimState_len_step, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : elimKept n p b M j <;> simp [h]

theorem elimState_mp_ne (n p : ℕ) (b : Bool) (M : Model) (j w : ℕ) (hw : w ≠ n + 1 + j) :
    (elimState n p b M (j + 1)).2 w = (elimState n p b M j).2 w := by
  simp only [elimState, elimStep]
  split_ifs
  · exact Function.update_of_ne hw _ _
  · cases (elimState n p b M j).2 (M.s1 j) <;> exact Function.update_of_ne hw _ _
  · cases h1 : (elimState n p b M j).2 (M.s1 j) <;> cases h2 : (elimState n p b M j).2 (M.s2 j)
    · rename_i c1 c2; cases c1 <;> cases c2 <;> exact Function.update_of_ne hw _ _
    · rename_i c1 _; cases c1 <;> exact Function.update_of_ne hw _ _
    · rename_i _ c2; cases c2 <;> exact Function.update_of_ne hw _ _
    · exact Function.update_of_ne hw _ _
  · cases h1 : (elimState n p b M j).2 (M.s1 j) <;> cases h2 : (elimState n p b M j).2 (M.s2 j)
    · rename_i c1 c2; cases c1 <;> cases c2 <;> exact Function.update_of_ne hw _ _
    · rename_i c1 _; cases c1 <;> exact Function.update_of_ne hw _ _
    · rename_i _ c2; cases c2 <;> exact Function.update_of_ne hw _ _
    · exact Function.update_of_ne hw _ _

theorem elimState_mp_stable (n p : ℕ) (b : Bool) (M : Model) {j k w : ℕ}
    (hjk : j ≤ k) (hw : w < n + 1 + j) :
    (elimState n p b M k).2 w = (elimState n p b M j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [elimState_mp_ne _ _ _ _ _ _ (by omega), ih]

theorem elimState_mp_bound (n p : ℕ) (hp : p < n + 1) (b : Bool) (M : Model) (j : ℕ) :
    ∀ w a, (elimState n p b M j).2 w = Sum.inr a → a < n + (elimState n p b M j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [elimState, elimInit] at h ⊢
    split_ifs at h <;> simp_all <;> omega
  | succ j ih =>
    intro w a h
    have hlen : (elimState n p b M j).1.length ≤ (elimState n p b M (j + 1)).1.length := by
      rw [elimState_len_step]; split_ifs <;> omega
    by_cases hw : w = n + 1 + j
    · subst hw
      simp only [elimState, elimStep] at h ⊢
      by_cases ho2 : M.op j = 2
      · simp [ho2] at h
      · by_cases ho3 : M.op j = 3
        · simp only [ho2, ho3, ↓reduceIte] at h ⊢
          cases h1 : (elimState n p b M j).2 (M.s1 j) <;> simp only [h1] at h ⊢
          · simp at h
          · simp at h ⊢; omega
        · by_cases ho0 : M.op j = 0
          · simp only [ho2, ho3, ho0, ↓reduceIte] at h ⊢
            cases h1 : (elimState n p b M j).2 (M.s1 j) <;> simp only [h1] at h ⊢
            · rename_i c1; cases c1
              · simp at h
              · cases h2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [h2] at h ⊢
                · rename_i c2; cases c2 <;> simp at h
                · simp at h; subst h; exact ih _ _ h2
            · cases h2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [h2] at h ⊢
              · rename_i c2; cases c2
                · simp at h
                · simp at h; subst h; exact ih _ _ h1
              · simp at h ⊢; omega
          · simp only [ho2, ho3, ho0, ↓reduceIte] at h ⊢
            cases h1 : (elimState n p b M j).2 (M.s1 j) <;> simp only [h1] at h ⊢
            · rename_i c1; cases c1
              · cases h2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [h2] at h ⊢
                · rename_i c2; cases c2 <;> simp at h
                · simp at h; subst h; exact ih _ _ h2
              · simp at h
            · cases h2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [h2] at h ⊢
              · rename_i c2; cases c2
                · simp at h; subst h; exact ih _ _ h1
                · simp at h
              · simp at h ⊢; omega
    · rw [elimState_mp_ne _ _ _ _ _ _ hw] at h
      exact lt_of_lt_of_le (ih w a h) (Nat.add_le_add_left hlen n)

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  simp only
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++
        [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem getD_snoc_lt {l : List Bool} {e : Bool} {i : ℕ} (hi : i < l.length) :
    (l ++ [e]).getD i false = l.getD i false :=
  List.getD_append _ _ _ _ hi

theorem getD_snoc_eq (l : List Bool) (e : Bool) :
    (l ++ [e]).getD l.length false = e := by
  simp

theorem elimState_eval {n p s : ℕ} {b : Bool} {g : ℕ → Bool} {M : Model}
    (hp : p < n + 1) (hv : Valid (n + 1) s g (fun r => r < 2 ^ (n + 1)) M) :
    ∀ j ≤ s, ∀ r < 2 ^ n, ∀ w,
      (match (elimState n p b M j).2 w with
        | Sum.inl c => c
        | Sum.inr a => (Circuit.wires ⟨(elimState n p b M j).1, 0⟩ (xr n r)).getD a false) =
        M.sv (n + 1) j w (insBit p b r) := by
  intro j
  induction j with
  | zero =>
    intro _ r hr w
    simp only [elimState, elimInit, Model.sv, Circuit.wires, List.foldl_nil]
    have hxr : ∀ k < n, (xr n r).getD k false = r.testBit k := by
      intro k hk
      simp [xr, List.getD_eq_getElem?_getD, hk]
    by_cases h1 : w < p
    · have hw : w < n + 1 := by omega
      simp only [h1, hw, ↓reduceIte]
      rw [hxr w (by omega), testBit_insBit, if_pos h1]
    · by_cases h2 : w = p
      · subst h2
        simp only [h1, hp, ↓reduceIte]
        rw [testBit_insBit, if_neg h1, if_pos rfl]
      · by_cases h3 : w < n + 1
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [hxr (w - 1) (by omega), testBit_insBit, if_neg h1, if_neg h2]
        · simp [h1, h2, h3]
  | succ j ih =>
    intro hj r hr
    have hprev := ih (by omega) r hr
    have hr' : insBit p b r < 2 ^ (n + 1) := insBit_lt hp b hr
    have hgs_len : (Circuit.wires ⟨(elimState n p b M j).1, 0⟩ (xr n r)).length =
        n + (elimState n p b M j).1.length := by
      rw [wires_length]; simp [xr]
    have hsv_step : ∀ w, w ≠ n + 1 + j →
        M.sv (n + 1) (j + 1) w (insBit p b r) = M.sv (n + 1) j w (insBit p b r) := by
      intro w hw
      unfold Model.sv
      by_cases h1 : w < n + 1
      · simp [h1]
      · by_cases h2 : w < n + 1 + j
        · simp [h1, h2, show w < n + 1 + (j + 1) by omega]
        · simp [h1, h2, show ¬ w < n + 1 + (j + 1) by omega]
    have hsv_self : M.sv (n + 1) (j + 1) (n + 1 + j) (insBit p b r) =
        gfun (M.op j) (M.sv (n + 1) j (M.s1 j) (insBit p b r))
          (M.sv (n + 1) j (M.s2 j) (insBit p b r)) := by
      unfold Model.sv
      rw [if_neg (by omega), if_pos (by omega), show n + 1 + j - (n + 1) = j by omega]
      exact hv.w_eq j (by omega) (insBit p b r) hr'
    have h1eq := hprev (M.s1 j)
    have h2eq := hprev (M.s2 j)
    have hop_lt := hv.op_lt j (by omega)
    intro w
    by_cases hw : w = n + 1 + j
    · subst hw
      rw [hsv_self]
      simp only [elimState, elimStep]
      split_ifs with ho2 ho3 ho0
      · simp [Function.update_self, gfun, ho2]
      · cases hm1 : (elimState n p b M j).2 (M.s1 j) <;> simp only [hm1] at h1eq ⊢
        · simp [Function.update_self, gfun, ho3, ← h1eq]
        · simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq]
          simp [gfun, ho3, GateOp.eval, ← h1eq]
      · cases hm1 : (elimState n p b M j).2 (M.s1 j) <;>
          cases hm2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [hm1, hm2] at h1eq h2eq ⊢
        · rename_i c1 c2; cases c1 <;> cases c2 <;>
            simp [Function.update_self, gfun, ho0, ← h1eq, ← h2eq]
        · rename_i c1 a2; cases c1
          · simp [Function.update_self, gfun, ho0, ← h1eq]
          · simp [Function.update_self, gfun, ho0, ← h1eq, ← h2eq]
        · rename_i a1 c2; cases c2
          · simp [Function.update_self, gfun, ho0, ← h2eq]
          · simp [Function.update_self, gfun, ho0, ← h1eq, ← h2eq]
        · simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq]
          simp [gfun, ho0, GateOp.eval, ← h1eq, ← h2eq]
      · have ho1 : M.op j = 1 := by omega
        cases hm1 : (elimState n p b M j).2 (M.s1 j) <;>
          cases hm2 : (elimState n p b M j).2 (M.s2 j) <;> simp only [hm1, hm2] at h1eq h2eq ⊢
        · rename_i c1 c2; cases c1 <;> cases c2 <;>
            simp [Function.update_self, gfun, ho1, ← h1eq, ← h2eq]
        · rename_i c1 a2; cases c1
          · simp [Function.update_self, gfun, ho1, ← h1eq, ← h2eq]
          · simp [Function.update_self, gfun, ho1, ← h1eq]
        · rename_i a1 c2; cases c2
          · simp [Function.update_self, gfun, ho1, ← h1eq, ← h2eq]
          · simp [Function.update_self, gfun, ho1, ← h2eq]
        · simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq]
          simp [gfun, ho1, GateOp.eval, ← h1eq, ← h2eq]
    · rw [hsv_step w hw, elimState_mp_ne _ _ _ _ _ _ hw]
      have hpw := hprev w
      cases hmw : (elimState n p b M j).2 w with
      | inl c => rw [hmw] at hpw; exact hpw
      | inr a =>
        rw [hmw] at hpw
        have ha : a < (Circuit.wires ⟨(elimState n p b M j).1, 0⟩ (xr n r)).length := by
          rw [hgs_len]; exact elimState_mp_bound n p hp b M j w a hmw
        simp only [elimState, elimStep]
        split_ifs
        · exact hpw
        · cases hm1 : (elimState n p b M j).2 (M.s1 j)
          · exact hpw
          · rw [wires_snoc, getD_snoc_lt ha]; exact hpw
        · cases hm1 : (elimState n p b M j).2 (M.s1 j) <;>
            cases hm2 : (elimState n p b M j).2 (M.s2 j)
          · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hpw
          · rename_i c1 _; cases c1 <;> exact hpw
          · rename_i _ c2; cases c2 <;> exact hpw
          · rw [wires_snoc, getD_snoc_lt ha]; exact hpw
        · cases hm1 : (elimState n p b M j).2 (M.s1 j) <;>
            cases hm2 : (elimState n p b M j).2 (M.s2 j)
          · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hpw
          · rename_i c1 _; cases c1 <;> exact hpw
          · rename_i _ c2; cases c2 <;> exact hpw
          · rw [wires_snoc, getD_snoc_lt ha]; exact hpw

theorem elim_to_circuit {n p s : ℕ} {b : Bool} {g : ℕ → Bool} {M : Model}
    (hp : p < n + 1) (hv : Valid (n + 1) s g (fun r => r < 2 ^ (n + 1)) M)
    (hnc : ∃ r0 r1 : ℕ, r0 < 2 ^ n ∧ r1 < 2 ^ n ∧ g (insBit p b r0) ≠ g (insBit p b r1)) :
    ∃ outW : ℕ,
      (elimState n p b M s).2 M.so = Sum.inr outW ∧
      FanInTwo ⟨(elimState n p b M s).1, outW⟩ ∧
      ∀ x : Fin n → Bool,
        Circuit.eval ⟨(elimState n p b M s).1, outW⟩ (List.ofFn x) = g (insBit p b (tableIndex x)) := by
  cases hso : (elimState n p b M s).2 M.so with
  | inl c =>
    obtain ⟨r0, r1, hr0, hr1, hne⟩ := hnc
    have e0 := elimState_eval (b := b) hp hv s le_rfl r0 hr0 M.so
    have e1 := elimState_eval (b := b) hp hv s le_rfl r1 hr1 M.so
    rw [hso, hv.out_eq _ (insBit_lt hp b hr0)] at e0
    rw [hso, hv.out_eq _ (insBit_lt hp b hr1)] at e1
    exact absurd (e0.symm.trans e1) hne
  | inr outW =>
    refine ⟨outW, rfl, elimState_fanInTwo n p b M s, ?_⟩
    intro x
    rw [list_ofFn_eq_xr]
    have e := elimState_eval (b := b) hp hv s le_rfl (tableIndex x) (tableIndex_lt x) M.so
    rw [hso, hv.out_eq _ (insBit_lt hp b (tableIndex_lt x))] at e
    exact e

theorem size_ge_add_one_of_restrict {n p : ℕ} (T T' : ℕ) (b : Bool) (hp : p < n + 1)
    (heq : ∀ r < 2 ^ n, T.testBit (insBit p b r) = T'.testBit r)
    (hdep : ∃ r < 2 ^ n, T.testBit (insBit p false r) ≠ T.testBit (insBit p true r))
    (hnc : ∃ r0 r1 : ℕ, r0 < 2 ^ n ∧ r1 < 2 ^ n ∧ T'.testBit r0 ≠ T'.testBit r1)
    (L : ℕ) (hL : ∀ t : ℕ, HasCircuitSize n (tblFun n T') t → L ≤ t) :
    ∀ t : ℕ, HasCircuitSize (n + 1) (tblFun (n + 1) T) t → L + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  have hv0 := valid_ofCirc (n + 1) t (rowFun (n + 1) (tblFun (n + 1) T))
    (fun r => r < 2 ^ (n + 1)) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hv, hnf, _⟩ := exists_nf2 ⟨_, hv0⟩
  have hnc' : ∃ r0 r1 : ℕ, r0 < 2 ^ n ∧ r1 < 2 ^ n ∧
      rowFun (n + 1) (tblFun (n + 1) T) (insBit p b r0) ≠
        rowFun (n + 1) (tblFun (n + 1) T) (insBit p b r1) := by
    obtain ⟨r0, r1, hr0, hr1, hne⟩ := hnc
    refine ⟨r0, r1, hr0, hr1, ?_⟩
    rw [rowFun_tblFun T _ (insBit_lt hp b hr0), rowFun_tblFun T _ (insBit_lt hp b hr1),
      heq r0 hr0, heq r1 hr1]
    exact hne
  obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit hp hv hnc'
  have hdrop : ∃ j < t, elimKept n p b M j = false := by
    by_contra hall
    push_neg at hall
    have hno : ∀ j < t, M.s1 j ≠ p ∧ M.s2 j ≠ p := by
      intro j hj
      have hk := hall j hj
      have hmp : (elimState n p b M j).2 p = Sum.inl b := by
        rw [elimState_mp_stable n p b M (Nat.zero_le j) (by omega)]
        simp [elimState, elimInit]
      simp only [elimKept] at hk
      split_ifs at hk with h2 h3
      · exact absurd rfl hk
      · constructor
        · intro h; rw [h, hmp] at hk; exact absurd rfl hk
        · intro h; rw [← hv.not_eq j hj h3] at h; rw [h, hmp] at hk; exact absurd rfl hk
      · constructor
        · intro h; rw [h, hmp] at hk; exact absurd rfl hk
        · intro h; rw [h, hmp] at hk
          cases h1 : (elimState n p b M j).2 (M.s1 j) <;> rw [h1] at hk <;> exact absurd rfl hk
    have hind : ∀ j ≤ t, ∀ r < 2 ^ n, ∀ w < n + 1 + j, w ≠ p →
        M.sv (n + 1) j w (insBit p false r) = M.sv (n + 1) j w (insBit p true r) := by
      intro j
      induction j with
      | zero =>
        intro _ r _ w hw hwp
        simp only [Model.sv, if_pos hw, testBit_insBit]
        split_ifs <;> first | rfl | omega
      | succ j ih =>
        intro hj r hr w hw hwp
        by_cases hwe : w = n + 1 + j
        · subst hwe
          unfold Model.sv
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
            show n + 1 + j - (n + 1) = j by omega]
          rw [hv.w_eq j (by omega) _ (insBit_lt hp false hr),
            hv.w_eq j (by omega) _ (insBit_lt hp true hr)]
          have hns := hno j (by omega)
          have hs1 : M.sv (n + 1) j (M.s1 j) (insBit p false r) =
              M.sv (n + 1) j (M.s1 j) (insBit p true r) := by
            by_cases hlt : M.s1 j < n + 1 + j
            · exact ih (by omega) r hr _ hlt hns.1
            · unfold Model.sv; simp [show ¬ M.s1 j < n + 1 by omega, hlt]
          have hs2 : M.sv (n + 1) j (M.s2 j) (insBit p false r) =
              M.sv (n + 1) j (M.s2 j) (insBit p true r) := by
            by_cases hlt : M.s2 j < n + 1 + j
            · exact ih (by omega) r hr _ hlt hns.2
            · unfold Model.sv; simp [show ¬ M.s2 j < n + 1 by omega, hlt]
          rw [hs1, hs2]
        · have hprev := ih (by omega) r hr w (by omega) hwp
          unfold Model.sv at hprev ⊢
          by_cases h1 : w < n + 1
          · simpa [h1] using hprev
          · simpa [h1, show w < n + 1 + j by omega, show w < n + 1 + (j + 1) by omega] using hprev
    obtain ⟨r, hr, hne⟩ := hdep
    have hso_ne : M.so ≠ p := by
      intro h
      obtain ⟨r0, r1, hr0, hr1, hne'⟩ := hnc'
      have e0 := hv.out_eq _ (insBit_lt hp b hr0)
      have e1 := hv.out_eq _ (insBit_lt hp b hr1)
      rw [h] at e0 e1
      unfold Model.sv at e0 e1
      rw [if_pos hp, testBit_insBit, if_neg (by omega), if_pos rfl] at e0 e1
      exact hne' (e0.symm.trans e1)
    have heq0 : M.sv (n + 1) t M.so (insBit p false r) =
        M.sv (n + 1) t M.so (insBit p true r) := by
      by_cases hlt : M.so < n + 1 + t
      · exact hind t le_rfl r hr M.so hlt hso_ne
      · unfold Model.sv; simp [show ¬ M.so < n + 1 by omega, hlt]
    rw [hv.out_eq _ (insBit_lt hp false hr), hv.out_eq _ (insBit_lt hp true hr),
      rowFun_tblFun T _ (insBit_lt hp false hr), rowFun_tblFun T _ (insBit_lt hp true hr)] at heq0
    exact hne heq0
  obtain ⟨j0, hj0, hdrop0⟩ := hdrop
  have hsub : ((Finset.range t).filter fun j => elimKept n p b M j = true) ⊆
      (Finset.range t).erase j0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
    refine ⟨?_, hj.1⟩
    rintro rfl
    rw [hdrop0] at hj
    cases hj.2
  have hcard : (elimState n p b M t).1.length + 1 ≤ t := by
    rw [elimState_len]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hj0), Finset.card_range] at hle
    omega
  have hcs : HasCircuitSize n (tblFun n T') (elimState n p b M t).1.length := by
    refine ⟨⟨(elimState n p b M t).1, outW⟩, hft, le_rfl, ?_⟩
    intro x
    rw [hev' x, rowFun_tblFun T _ (insBit_lt hp b (tableIndex_lt x)), heq _ (tableIndex_lt x)]
    rfl
  have hle := hL _ hcs
  omega

def canon8 (t : ℕ) : ℕ := if t < 128 then t else 255 - t

def step8 (S : List ℕ) : List ℕ :=
  S.flatMap fun a => S.flatMap fun b =>
    [canon8 (a &&& b), canon8 (a &&& (255 ^^^ b)),
     canon8 ((255 ^^^ a) &&& b), canon8 (a ||| b)]

def dedup8 : List ℕ → List ℕ
  | [] => []
  | x :: xs => if (dedup8 xs).contains x then dedup8 xs else x :: dedup8 xs

theorem mem_dedup8 {x : ℕ} {l : List ℕ} : x ∈ dedup8 l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup8]
  | cons a l ih =>
    simp only [dedup8]
    split_ifs with h
    · simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => by subst e; exact ih.1 h) id⟩
    · simp [ih]

def reach8 : ℕ → List ℕ → ℕ → Bool
  | 0, S, tgt => S.contains tgt
  | k + 1, S, tgt =>
    if S.contains tgt then true
    else
      let news := dedup8 ((step8 S).filter fun v => !(S.contains v))
      news.any fun v => reach8 k (v :: S) tgt

theorem maj3_not_reach3 : reach8 3 [0, 15, 51, 85] 23 = false := by
  decide +kernel

theorem or3_not_reach1 : reach8 1 [0, 15, 51, 85] 1 = false := by
  decide +kernel

theorem xor255_eq_sub {t : ℕ} (ht : t < 256) : 255 ^^^ t = 255 - t := by
  have h : ∀ x : Fin 256, 255 ^^^ x.val = 255 - x.val := by decide +kernel
  exact h ⟨t, ht⟩

theorem canon8_xor255 {t : ℕ} (ht : t < 256) : canon8 (255 ^^^ t) = canon8 t := by
  rw [xor255_eq_sub ht]
  unfold canon8
  split_ifs <;> omega

theorem xor255_invol {t : ℕ} (ht : t < 256) : 255 ^^^ (255 ^^^ t) = t := by
  rw [xor255_eq_sub ht, xor255_eq_sub (by omega)]
  omega

theorem lt256_of_bits {a : ℕ} (h : ∀ k ≥ 8, a.testBit k = false) : a < 256 := by
  by_contra hge
  have hpos : a ≠ 0 := by omega
  have hlog : 8 ≤ Nat.log2 a := by
    have : 2 ^ 8 ≤ a := by omega
    have hlt : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
    by_contra hl
    have : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbit := Nat.testBit_log2 hpos
  rw [h (Nat.log2 a) hlog] at hbit
  cases hbit

theorem land_lt256 {a b : ℕ} (ha : a < 256) : (a &&& b) < 256 :=
  lt_of_le_of_lt Nat.and_le_left ha

theorem lor_lt256 {a b : ℕ} (ha : a < 256) (hb : b < 256) : (a ||| b) < 256 := by
  apply lt256_of_bits
  intro k hk
  rw [Nat.testBit_or,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.two_pos hk)),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right Nat.two_pos hk))]
  rfl

theorem demorgan_and {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    (255 ^^^ a) &&& (255 ^^^ b) = 255 ^^^ (a ||| b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h255 : (255 : ℕ).testBit k = true := by
      have : ∀ i : Fin 8, (255 : ℕ).testBit i.val = true := by decide
      exact this ⟨k, hk⟩
    simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h255]
  · have h255 : (255 : ℕ).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 255 < 2 ^ 8) (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hk)))
    have ha0 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hk)))
    have hb0 : b.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hk)))
    simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h255, ha0, hb0]

theorem demorgan_or {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    (255 ^^^ a) ||| (255 ^^^ b) = 255 ^^^ (a &&& b) := by
  have h1 := demorgan_and (a := 255 ^^^ a) (b := 255 ^^^ b)
    (by rw [xor255_eq_sub ha]; omega) (by rw [xor255_eq_sub hb]; omega)
  rw [xor255_invol ha, xor255_invol hb] at h1
  have h2 := congrArg (fun z => 255 ^^^ z) h1
  rw [xor255_invol (lor_lt256 (by rw [xor255_eq_sub ha]; omega) (by rw [xor255_eq_sub hb]; omega))] at h2
  exact h2.symm

theorem canon8_eq_or {t : ℕ} (ht : t < 256) : canon8 t = t ∨ canon8 t = 255 ^^^ t := by
  rw [xor255_eq_sub ht]
  unfold canon8
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem canon8_op_mem (a b : ℕ) (ha : a < 256) (hb : b < 256) (S : List ℕ)
    (hsa : canon8 a ∈ S) (hsb : canon8 b ∈ S) :
    canon8 (a &&& b) ∈ step8 S ∧ canon8 (a ||| b) ∈ step8 S := by
  have hca_lt : canon8 a < 256 := by unfold canon8; split_ifs <;> omega
  have hcb_lt : canon8 b < 256 := by unfold canon8; split_ifs <;> omega
  have ha' : a = canon8 a ∨ a = 255 ^^^ canon8 a := by
    rcases canon8_eq_or ha with h | h
    · exact Or.inl h.symm
    · right; rw [h, xor255_invol ha]
  have hb' : b = canon8 b ∨ b = 255 ^^^ canon8 b := by
    rcases canon8_eq_or hb with h | h
    · exact Or.inl h.symm
    · right; rw [h, xor255_invol hb]
  constructor <;> simp only [step8, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  · refine ⟨canon8 a, hsa, canon8 b, hsb, ?_⟩
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
    · left; conv_lhs => rw [h1, h2]
    · right; left; conv_lhs => rw [h1, h2]
    · right; right; left; conv_lhs => rw [h1, h2]
    · right; right; right
      conv_lhs => rw [h1, h2, demorgan_and hca_lt hcb_lt, canon8_xor255 (lor_lt256 hca_lt hcb_lt)]
  · refine ⟨canon8 a, hsa, canon8 b, hsb, ?_⟩
    rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
    · right; right; right; conv_lhs => rw [h1, h2]
    · right; right; left
      have h4 : canon8 a ||| (255 ^^^ canon8 b) = 255 ^^^ ((255 ^^^ canon8 a) &&& canon8 b) := by
        have hm := demorgan_or (a := 255 ^^^ canon8 a) (b := canon8 b)
          (by rw [xor255_eq_sub hca_lt]; omega) hcb_lt
        rw [xor255_invol hca_lt] at hm; exact hm
      conv_lhs => rw [h1, h2, h4, canon8_xor255 (land_lt256 (by rw [xor255_eq_sub hca_lt]; omega))]
    · right; left
      have h4 : (255 ^^^ canon8 a) ||| canon8 b = 255 ^^^ (canon8 a &&& (255 ^^^ canon8 b)) := by
        have hm := demorgan_or (a := canon8 a) (b := 255 ^^^ canon8 b)
          hca_lt (by rw [xor255_eq_sub hcb_lt]; omega)
        rw [xor255_invol hcb_lt] at hm; exact hm
      conv_lhs => rw [h1, h2, h4, canon8_xor255 (land_lt256 hca_lt)]
    · left
      conv_lhs => rw [h1, h2, demorgan_or hca_lt hcb_lt, canon8_xor255 (land_lt256 hca_lt)]

theorem reach8_mono : ∀ k S tgt, reach8 k S tgt = true → reach8 (k + 1) S tgt = true
  | 0, S, tgt, h => by
    unfold reach8 at h ⊢
    simp [h]
    exact Or.inl (List.contains_iff_mem.1 h)
  | k + 1, S, tgt, h => by
    simp only [reach8] at h ⊢
    split_ifs at h ⊢ with hc
    · rfl
    · simp only [List.any_eq_true] at h ⊢
      obtain ⟨v, hv, hr⟩ := h
      exact ⟨v, hv, reach8_mono k (v :: S) tgt hr⟩

theorem reach8_of_mem : ∀ k S tgt, tgt ∈ S → reach8 k S tgt = true
  | 0, S, tgt, h => List.contains_iff_mem.2 h
  | k + 1, S, tgt, h => by
    unfold reach8
    simp [List.contains_iff_mem.2 h]
    exact Or.inl h

def gateTab8 (op : GateOp) (l : List ℕ) : ℕ :=
  match op, l with
  | GateOp.and, [] => 255
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => 255
  | GateOp.not, a :: _ => 255 ^^^ a
  | _, _ => 0

def isBinGate (g : Gate) : Bool :=
  match g.op with
  | GateOp.and => decide (g.inputs.length = 2)
  | GateOp.or => decide (g.inputs.length = 2)
  | _ => false

def binCount (gs : List Gate) : ℕ := (gs.filter isBinGate).length

def tabs8 (gs : List Gate) (T0 : List ℕ) : List ℕ :=
  gs.foldl (fun T g => T ++ [gateTab8 g.op (g.inputs.map fun i => T.getD i 0)]) T0

theorem gateTab8_lt {op : GateOp} {l : List ℕ}
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : l.length ≤ 2) (hb : ∀ a ∈ l, a < 256) : gateTab8 op l < 256 := by
  have hxor : ∀ a : ℕ, a < 256 → (255 ^^^ a) < 256 := fun a ha => by
    rw [xor255_eq_sub ha]; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  match l, hl with
  | [], _ => rcases hop with rfl | rfl | rfl <;> simp [gateTab8]
  | [a], _ =>
    have ha := hb a (by simp)
    rcases hop with rfl | rfl | rfl
    · simpa [gateTab8] using ha
    · simpa [gateTab8] using ha
    · simpa [gateTab8] using hxor a ha
  | [a, b], _ =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    rcases hop with rfl | rfl | rfl
    · simpa [gateTab8] using land_lt256 ha
    · simpa [gateTab8] using lor_lt256 ha hb'
    · simpa [gateTab8] using hxor a ha

theorem gateTab8_testBit {op : GateOp} {l : List ℕ} {r : ℕ}
    (hr : r < 8) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hl : l.length ≤ 2) :
    (gateTab8 op l).testBit r = op.eval (l.map fun t => t.testBit r) := by
  have h255 : (255 : ℕ).testBit r = true := by
    have : ∀ k : Fin 8, (255 : ℕ).testBit k.val = true := by decide
    exact this ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  match l, hl with
  | [], _ => rcases hop with rfl | rfl | rfl <;> simp [gateTab8, GateOp.eval, h255]
  | [a], _ => rcases hop with rfl | rfl | rfl <;> simp [gateTab8, GateOp.eval, Nat.testBit_xor, h255]
  | [a, b], _ =>
    rcases hop with rfl | rfl | rfl <;>
      simp [gateTab8, GateOp.eval, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, h255]

theorem wires_eq_tabs8 {gs : List Gate} {T0 : List ℕ} {r : ℕ}
    (hr : r < 8)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Circuit.wires ⟨gs, 0⟩ (T0.map fun t => t.testBit r) =
      (tabs8 gs T0).map fun t => t.testBit r := by
  unfold Circuit.wires tabs8
  simp only
  induction gs generalizing T0 with
  | nil => rfl
  | cons g gs ih =>
    have h1 := hg g (by simp)
    have he : (T0.map fun t => t.testBit r) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit r).getD i false)] =
        (T0 ++ [gateTab8 g.op (g.inputs.map fun i => T0.getD i 0)]).map fun t => t.testBit r := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gateTab8_testBit hr h1.1 (by simpa using h1.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i < T0.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hi),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        simp
    simp only [List.foldl_cons]
    rw [he]
    exact ih (fun g' h' => hg g' (by simp [h']))

theorem reach8_sound_aux : ∀ (gs : List Gate) (T0 S : List ℕ) (k tgt : ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∀ t ∈ T0, t < 256 ∧ canon8 t ∈ S) →
    0 ∈ S →
    binCount gs ≤ k →
    (∃ t ∈ tabs8 gs T0, canon8 t = tgt) →
    reach8 k S tgt = true := by
  intro gs
  induction gs with
  | nil =>
    intro T0 S k tgt _ hT0 _ _ ⟨t, ht, hct⟩
    simp only [tabs8, List.foldl_nil] at ht
    exact reach8_of_mem k S tgt (hct ▸ (hT0 t ht).2)
  | cons g gs ih =>
    intro T0 S k tgt hg hT0 h0 hbc hex
    have hg1 := hg g (by simp)
    have hg1op : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg1.1
    have hgrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g'.inputs.length ≤ 2 := fun g' h' => hg g' (by simp [h'])
    set vals := g.inputs.map fun i => T0.getD i 0
    have hvals : ∀ a ∈ vals, a < 256 ∧ canon8 a ∈ S := by
      intro a ha
      simp only [vals, List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      by_cases hi : i < T0.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hT0 _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
        exact ⟨by omega, by simpa [canon8] using h0⟩
    have hvlt : gateTab8 g.op vals < 256 :=
      gateTab8_lt hg1.1 (by simpa [vals] using hg1.2) (fun a ha => (hvals a ha).1)
    have hex' : ∃ t ∈ tabs8 gs (T0 ++ [gateTab8 g.op vals]), canon8 t = tgt := by
      simpa only [tabs8, List.foldl_cons, vals] using hex
    by_cases hbin : isBinGate g = true
    · have hkpos : 0 < k := by
        unfold binCount at hbc
        simp only [List.filter_cons, hbin, ↓reduceIte, List.length_cons] at hbc
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      have hbc' : binCount gs ≤ k' := by
        unfold binCount at hbc ⊢
        simp only [List.filter_cons, hbin, ↓reduceIte, List.length_cons] at hbc
        omega
      have hstep : canon8 (gateTab8 g.op vals) ∈ step8 S := by
        have hlen2 : vals.length = 2 := by
          unfold isBinGate at hbin
          rcases hg1op with h | h | h <;> simp [h] at hbin
          · simpa [vals] using hbin
          · simpa [vals] using hbin
        match hvm : vals, hlen2 with
        | [a, b], _ =>
          have ha := hvals a (by simp [hvm])
          have hb := hvals b (by simp [hvm])
          have hpair := canon8_op_mem a b ha.1 hb.1 S ha.2 hb.2
          unfold isBinGate at hbin
          rcases hg1op with ho | ho | ho <;> rw [ho] at hbin ⊢
          · simpa [gateTab8] using hpair.1
          · simpa [gateTab8] using hpair.2
          · cases hbin
      by_cases hmem : canon8 (gateTab8 g.op vals) ∈ S
      · have hT0' : ∀ t ∈ T0 ++ [gateTab8 g.op vals], t < 256 ∧ canon8 t ∈ S := by
          intro t ht
          rcases List.mem_append.1 ht with h | h
          · exact hT0 t h
          · simp only [List.mem_singleton] at h; subst h; exact ⟨hvlt, hmem⟩
        exact reach8_mono k' S tgt (ih _ S k' tgt hgrest hT0' h0 hbc' hex')
      · simp only [reach8]
        split_ifs with hct
        · rfl
        · simp only [List.any_eq_true]
          refine ⟨canon8 (gateTab8 g.op vals), ?_, ?_⟩
          · rw [mem_dedup8, List.mem_filter]
            exact ⟨hstep, by simp [List.contains_iff_mem, hmem]⟩
          · have hT0' : ∀ t ∈ T0 ++ [gateTab8 g.op vals],
                t < 256 ∧ canon8 t ∈ canon8 (gateTab8 g.op vals) :: S := by
              intro t ht
              rcases List.mem_append.1 ht with h | h
              · exact ⟨(hT0 t h).1, List.mem_cons_of_mem _ (hT0 t h).2⟩
              · simp only [List.mem_singleton] at h; subst h; exact ⟨hvlt, List.mem_cons_self⟩
            exact ih _ (canon8 (gateTab8 g.op vals) :: S) k' tgt hgrest hT0'
              (List.mem_cons_of_mem _ h0) hbc' hex'
    · have hbc' : binCount gs ≤ k := by
        unfold binCount at hbc ⊢
        simp only [List.filter_cons, Bool.eq_false_iff.2 hbin] at hbc
        exact hbc
      have hmem : canon8 (gateTab8 g.op vals) ∈ S := by
        have hlen : vals.length ≤ 2 := by simpa [vals] using hg1.2
        rcases hg1op with ho | ho | ho
        · have hlne : vals.length ≠ 2 := by
            intro e; apply hbin; simp [isBinGate, ho, show g.inputs.length = 2 by simpa [vals] using e]
          match hvm : vals, hlen, hlne with
          | [], _, _ => simpa [ho, gateTab8, canon8] using h0
          | [a], _, _ => simpa [ho, gateTab8] using (hvals a (by simp [hvm])).2
          | [_, _], _, hlne => exact absurd rfl hlne
        · have hlne : vals.length ≠ 2 := by
            intro e; apply hbin; simp [isBinGate, ho, show g.inputs.length = 2 by simpa [vals] using e]
          match hvm : vals, hlen, hlne with
          | [], _, _ => simpa [ho, gateTab8, canon8] using h0
          | [a], _, _ => simpa [ho, gateTab8] using (hvals a (by simp [hvm])).2
          | [_, _], _, hlne => exact absurd rfl hlne
        · match hvm : vals, hlen with
          | [], _ => simpa [ho, gateTab8, canon8] using h0
          | [a], _ =>
            have ha := hvals a (by simp [hvm])
            rw [ho, gateTab8, canon8_xor255 ha.1]; exact ha.2
          | [a, b], _ =>
            have ha := hvals a (by simp [hvm])
            rw [ho, gateTab8, canon8_xor255 ha.1]; exact ha.2
      have hT0' : ∀ t ∈ T0 ++ [gateTab8 g.op vals], t < 256 ∧ canon8 t ∈ S := by
        intro t ht
        rcases List.mem_append.1 ht with h | h
        · exact hT0 t h
        · simp only [List.mem_singleton] at h; subst h; exact ⟨hvlt, hmem⟩
      exact ih _ S k tgt hgrest hT0' h0 hbc' hex'

theorem reach8_of_circuit {C : Circuit} {T k : ℕ} (hT : T < 256) (hC : FanInTwo C)
    (hbc : binCount C.gates ≤ k) (hev : ∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = tblFun 3 T x) :
    reach8 k [0, 15, 51, 85] (canon8 T) = true := by
  let T0 : List ℕ := [170, 204, 240]
  have hT0_bits : ∀ r < 8, T0.map (fun t => t.testBit r) = xr 3 r := by
    intro r hr
    have hfin : ∀ k : Fin 8, ([170, 204, 240] : List ℕ).map (fun t => t.testBit k.val) = xr 3 k.val := by
      decide +kernel
    exact hfin ⟨r, hr⟩
  have hT0_ok : ∀ t ∈ T0, t < 256 ∧ canon8 t ∈ [0, 15, 51, 85] := by
    intro t ht
    simp only [T0, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have htab_lt : ∀ t ∈ tabs8 C.gates T0, t < 256 := by
    have hgen : ∀ (gs : List Gate) (L : List ℕ),
        (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
        (∀ t ∈ L, t < 256) → ∀ t ∈ tabs8 gs L, t < 256 := by
      intro gs
      induction gs with
      | nil => intro L _ hL; simpa [tabs8] using hL
      | cons g gs ih =>
        intro L hg hL
        apply ih _ (fun g' h' => hg g' (by simp [h']))
        intro t ht
        rcases List.mem_append.1 ht with h | h
        · exact hL t h
        · simp only [List.mem_singleton] at h; subst h
          have hg1 := hg g (by simp)
          apply gateTab8_lt hg1.1 (by simpa using hg1.2)
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨i, _, rfl⟩ := ha
          by_cases hi : i < L.length
          · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; omega
    exact hgen C.gates T0 hC (fun t ht => (hT0_ok t ht).1)
  have hout_eq : (tabs8 C.gates T0).getD C.output 0 = T := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · have hw := wires_eq_tabs8 (T0 := T0) hr hC
      rw [hT0_bits r hr] at hw
      have h1 : C.eval (xr 3 r) = T.testBit r := by
        have hx := hev (fun i : Fin 3 => r.testBit i.val)
        unfold tblFun at hx
        rw [list_ofFn_eq_xr, tableIndex_of_bits r hr] at hx
        exact hx
      have h2 : C.eval (xr 3 r) = ((tabs8 C.gates T0).getD C.output 0).testBit r := by
        unfold Circuit.eval
        change (Circuit.wires ⟨C.gates, 0⟩ (xr 3 r)).getD C.output false = _
        rw [hw]
        by_cases ho : C.output < (tabs8 C.gates T0).length
        · rw [List.getD_eq_getElem _ _ (by simpa using ho), List.getD_eq_getElem _ _ ho, List.getElem_map]
        · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt ho),
            List.getD_eq_default _ _ (Nat.le_of_not_lt ho)]
          simp
      rw [← h2, h1]
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hr)))
      have h2 : (tabs8 C.gates T0).getD C.output 0 < 256 := by
        by_cases ho : C.output < (tabs8 C.gates T0).length
        · rw [List.getD_eq_getElem _ _ ho]; exact htab_lt _ (List.getElem_mem ho)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ho)]; omega
      have h3 := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hr)))
      rw [h3, h1]
  by_cases ho : C.output < (tabs8 C.gates T0).length
  · rw [List.getD_eq_getElem _ _ ho] at hout_eq
    exact reach8_sound_aux C.gates T0 [0, 15, 51, 85] k (canon8 T) hC hT0_ok (by simp) hbc
      ⟨_, List.getElem_mem ho, congrArg canon8 hout_eq⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ho)] at hout_eq
    subst hout_eq
    exact reach8_of_mem k [0, 15, 51, 85] (canon8 0) (by simp [canon8])

theorem maj3_no_3bin (C : Circuit) (hC : FanInTwo C) (hbc : binCount C.gates ≤ 3)
    (hev : ∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = tblFun 3 232 x) : False := by
  have h := reach8_of_circuit (by omega : 232 < 256) hC hbc hev
  rw [show canon8 232 = 23 by decide, maj3_not_reach3] at h
  cases h

theorem maj3_ge_4 : ∀ t : ℕ, HasCircuitSize 3 (tblFun 3 232) t → 4 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hbc : binCount C.gates ≤ 3 := by
    have h1 : binCount C.gates ≤ C.gates.length := List.length_filter_le _ _
    have h2 : C.gates.length ≤ t := hsz
    omega
  exact maj3_no_3bin C hC hbc hev

theorem or3_no_1bin (C : Circuit) (hC : FanInTwo C) (hbc : binCount C.gates ≤ 1)
    (hev : ∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = tblFun 3 254 x) : False := by
  have h := reach8_of_circuit (by omega : 254 < 256) hC hbc hev
  rw [show canon8 254 = 1 by decide, or3_not_reach1] at h
  cases h

theorem or3_ge_2 : ∀ t : ℕ, HasCircuitSize 3 (tblFun 3 254) t → 2 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hbc : binCount C.gates ≤ 1 := by
    have h1 : binCount C.gates ≤ C.gates.length := List.length_filter_le _ _
    have h2 : C.gates.length ≤ t := hsz
    omega
  exact or3_no_1bin C hC hbc hev

theorem or3_all_or_2 (C : Circuit) (hC : FanInTwo C) (hsz : C.gates.length ≤ 2)
    (hev : ∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = tblFun 3 254 x) :
    ∀ g ∈ C.gates, g.op = GateOp.or := by
  have hbc2 : 2 ≤ binCount C.gates := by
    by_contra hlt
    exact or3_no_1bin C hC (by omega) hev
  have hlen2 : C.gates.length = 2 := by
    have := List.length_filter_le isBinGate C.gates
    unfold binCount at hbc2
    omega
  have hallbin : ∀ g ∈ C.gates, isBinGate g = true := by
    intro g hg
    by_contra hnb
    have hlt : (C.gates.filter isBinGate).length < C.gates.length := by
      have hne : C.gates.filter isBinGate ≠ C.gates := by
        intro heq
        have hmem : g ∈ C.gates.filter isBinGate := heq.symm ▸ hg
        exact hnb (List.mem_filter.1 hmem).2
      exact lt_of_le_of_ne (List.length_filter_le _ _) (fun hlen =>
        hne ((List.filter_sublist).eq_of_length hlen))
    unfold binCount at hbc2
    omega
  match hgm : C.gates, hlen2 with
  | [g0, g1], _ =>
    have hg0 := hC g0 (by simp [hgm])
    have hg1 := hC g1 (by simp [hgm])
    have hg0op : g0.op = GateOp.and ∨ g0.op = GateOp.or ∨ g0.op = GateOp.not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg0.1
    have hg1op : g1.op = GateOp.and ∨ g1.op = GateOp.or ∨ g1.op = GateOp.not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg1.1
    have hb0 := hallbin g0 (by simp [hgm])
    have hb1 := hallbin g1 (by simp [hgm])
    have hl0 : g0.inputs.length = 2 := by
      unfold isBinGate at hb0
      rcases hg0op with h | h | h <;> rw [h] at hb0 <;> simpa using hb0
    have hl1 : g1.inputs.length = 2 := by
      unfold isBinGate at hb1
      rcases hg1op with h | h | h <;> rw [h] at hb1 <;> simpa using hb1
    have ho0 : g0.op = GateOp.and ∨ g0.op = GateOp.or := by
      unfold isBinGate at hb0
      rcases hg0op with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hb0; cases hb0
    have ho1 : g1.op = GateOp.and ∨ g1.op = GateOp.or := by
      unfold isBinGate at hb1
      rcases hg1op with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hb1; cases hb1
    have h01 : g0.op = GateOp.or ∧ g1.op = GateOp.or := by
      by_contra hnot
      have hcheck : ∀ (op0 op1 : Bool) (a0 b0 : Fin 4) (a1 b1 : Fin 5) (out : Fin 6),
          (op0 = false ∨ op1 = false) →
          let w0 := fun r : Fin 8 => (if a0.val < 3 then r.val.testBit a0.val else false)
          let w1 := fun r : Fin 8 => (if b0.val < 3 then r.val.testBit b0.val else false)
          let v0 := fun r : Fin 8 => if op0 then w0 r || w1 r else w0 r && w1 r
          let rd1 := fun (idx : ℕ) (r : Fin 8) => if idx < 3 then r.val.testBit idx else if idx = 3 then v0 r else false
          let v1 := fun r : Fin 8 => if op1 then rd1 a1.val r || rd1 b1.val r else rd1 a1.val r && rd1 b1.val r
          let rdo := fun (idx : ℕ) (r : Fin 8) => if idx < 3 then r.val.testBit idx else if idx = 3 then v0 r else if idx = 4 then v1 r else false
          ¬ (∀ r : Fin 8, rdo out.val r = (254 : ℕ).testBit r.val) := by
        decide +kernel
      match hm0 : g0.inputs, hl0, hm1 : g1.inputs, hl1 with
      | [a0, b0], _, [a1, b1], _ =>
        let op0 : Bool := match g0.op with | GateOp.or => true | _ => false
        let op1 : Bool := match g1.op with | GateOp.or => true | _ => false
        have hfalse : op0 = false ∨ op1 = false := by
          rcases ho0 with h0 | h0 <;> rcases ho1 with h1 | h1
          · exact Or.inl (by simp [op0, h0])
          · exact Or.inl (by simp [op0, h0])
          · exact Or.inr (by simp [op1, h1])
          · exact absurd ⟨h0, h1⟩ hnot
        let ca0 : Fin 4 := ⟨min a0 3, by omega⟩
        let cb0 : Fin 4 := ⟨min b0 3, by omega⟩
        let ca1 : Fin 5 := ⟨min a1 4, by omega⟩
        let cb1 : Fin 5 := ⟨min b1 4, by omega⟩
        let cout : Fin 6 := ⟨min C.output 5, by omega⟩
        apply hcheck op0 op1 ca0 cb0 ca1 cb1 cout hfalse
        intro r
        have he := hev (fun i : Fin 3 => r.val.testBit i.val)
        unfold tblFun at he
        rw [list_ofFn_eq_xr, tableIndex_of_bits r.val r.isLt] at he
        have he2 : C.eval (xr 3 r.val) = (254 : ℕ).testBit r.val := he
        rw [← he2]
        unfold Circuit.eval Circuit.wires
        rw [hgm, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        have hxr3 : xr 3 r.val = [r.val.testBit 0, r.val.testBit 1, r.val.testBit 2] := by
          simp [xr, List.range_succ]
        have hxr : ∀ idx, (xr 3 r.val).getD idx false =
            if (min idx 3) < 3 then r.val.testBit (min idx 3) else false := by
          intro idx
          rw [hxr3]
          by_cases h : idx < 3
          · interval_cases idx <;> simp
          · rw [List.getD_eq_default _ _ (by simp; omega), Nat.min_eq_right (Nat.le_of_not_lt h)]
            simp
        have hv0 : g0.op.eval (g0.inputs.map fun i => (xr 3 r.val).getD i false) =
            (if op0 then (if ca0.val < 3 then r.val.testBit ca0.val else false) ||
                (if cb0.val < 3 then r.val.testBit cb0.val else false)
             else (if ca0.val < 3 then r.val.testBit ca0.val else false) &&
                (if cb0.val < 3 then r.val.testBit cb0.val else false)) := by
          rw [hm0]
          rcases ho0 with h0 | h0
          · have hop0 : op0 = false := by simp [op0, h0]
            rw [hop0, h0]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hxr, ca0, cb0]
          · have hop0 : op0 = true := by simp [op0, h0]
            rw [hop0, h0]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
              id_eq, Bool.or_false, ↓reduceIte, hxr, ca0, cb0]
        set v0val := g0.op.eval (g0.inputs.map fun i => (xr 3 r.val).getD i false)
        have hrd1 : ∀ idx, (xr 3 r.val ++ [v0val]).getD idx false =
            if (min idx 4) < 3 then r.val.testBit (min idx 4)
            else if (min idx 4) = 3 then v0val else false := by
          intro idx
          rw [hxr3]
          by_cases h : idx < 4
          · interval_cases idx <;> simp
          · rw [List.getD_eq_default _ _ (by simp; omega), Nat.min_eq_right (Nat.le_of_not_lt h)]
            simp
        have hv1 : g1.op.eval (g1.inputs.map fun i => (xr 3 r.val ++ [v0val]).getD i false) =
            (if op1 then
              (if ca1.val < 3 then r.val.testBit ca1.val else if ca1.val = 3 then v0val else false) ||
              (if cb1.val < 3 then r.val.testBit cb1.val else if cb1.val = 3 then v0val else false)
             else
              (if ca1.val < 3 then r.val.testBit ca1.val else if ca1.val = 3 then v0val else false) &&
              (if cb1.val < 3 then r.val.testBit cb1.val else if cb1.val = 3 then v0val else false)) := by
          rw [hm1]
          rcases ho1 with h1 | h1
          · have hop1 : op1 = false := by simp [op1, h1]
            rw [hop1, h1]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hrd1, ca1, cb1]
          · have hop1 : op1 = true := by simp [op1, h1]
            rw [hop1, h1]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
              id_eq, Bool.or_false, ↓reduceIte, hrd1, ca1, cb1]
        set v1val := g1.op.eval (g1.inputs.map fun i => (xr 3 r.val ++ [v0val]).getD i false)
        have hrdo : (xr 3 r.val ++ [v0val] ++ [v1val]).getD C.output false =
            if cout.val < 3 then r.val.testBit cout.val
            else if cout.val = 3 then v0val else if cout.val = 4 then v1val else false := by
          rw [hxr3]
          by_cases h : C.output < 5
          · have hmin : cout.val = C.output := Nat.min_eq_left (by omega)
            rw [hmin]
            interval_cases C.output <;> simp
          · rw [List.getD_eq_default _ _ (by simp; omega)]
            have hmin : cout.val = 5 := Nat.min_eq_right (by omega)
            rw [hmin]; simp
        rw [hrdo, hv1, hv0]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact h01.1
    · exact h01.2

def th2Nat : ℕ := 65256

theorem th2_restrict_false (p : ℕ) (hp : p < 4) :
    ∀ r < 8, th2Nat.testBit (insBit p false r) = (232 : ℕ).testBit r := by
  have hfin : ∀ p : Fin 4, ∀ r : Fin 8, th2Nat.testBit (insBit p.val false r.val) = (232 : ℕ).testBit r.val := by
    decide +kernel
  intro r hr
  exact hfin ⟨p, hp⟩ ⟨r, hr⟩

theorem th2_restrict_true (p : ℕ) (hp : p < 4) :
    ∀ r < 8, th2Nat.testBit (insBit p true r) = (254 : ℕ).testBit r := by
  have hfin : ∀ p : Fin 4, ∀ r : Fin 8, th2Nat.testBit (insBit p.val true r.val) = (254 : ℕ).testBit r.val := by
    decide +kernel
  intro r hr
  exact hfin ⟨p, hp⟩ ⟨r, hr⟩

theorem th2_val_single (i : Fin 4) : th2Nat.testBit (2 ^ i.val) = false := by
  revert i; decide

theorem th2_val_pair (i j : Fin 4) (hij : i < j) : th2Nat.testBit (2 ^ i.val + 2 ^ j.val) = true := by
  revert i j; decide

theorem fin4_no_single_bipartite :
    ∀ U V : Finset (Fin 4), Disjoint U V →
      ∃ i j : Fin 4, i < j ∧ ¬ ((i ∈ U ∧ j ∈ V) ∨ (j ∈ U ∧ i ∈ V)) := by
  intro U V hdisj
  have hsum : U.card + V.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  by_cases hU2 : 2 ≤ U.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < U.card)
    have haV : a ∉ V := Finset.disjoint_left.1 hdisj ha
    have hbV : b ∉ V := Finset.disjoint_left.1 hdisj hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, by tauto⟩
    · exact ⟨b, a, h, by tauto⟩
  · by_cases hV2 : 2 ≤ V.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < V.card)
      have haU : a ∉ U := Finset.disjoint_right.1 hdisj ha
      have hbU : b ∉ U := Finset.disjoint_right.1 hdisj hb
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, by tauto⟩
      · exact ⟨b, a, h, by tauto⟩
    · have hcompl : 2 ≤ (Finset.univ \ (U ∪ V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj]
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ (U ∪ V)).card)
      have ha' := (Finset.mem_sdiff.1 ha).2
      have hb' := (Finset.mem_sdiff.1 hb).2
      simp only [Finset.mem_union, not_or] at ha' hb'
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, by tauto⟩
      · exact ⟨b, a, h, by tauto⟩

theorem fin4_no_tri_bipartite :
    ∀ W U V : Finset (Fin 4), 3 ≤ W.card → Disjoint W (U ∩ V) →
      ∃ i ∈ W, ∃ j ∈ W, i < j ∧ ¬ ((i ∈ U ∧ j ∈ V) ∨ (j ∈ U ∧ i ∈ V)) := by
  intro W U V hW hdisj
  have h1 : Disjoint (W ∩ U) (W ∩ V) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.1 hdisj (Finset.mem_inter.1 h1).1
      (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).2, (Finset.mem_inter.1 h2).2⟩)
  by_cases hA : 2 ≤ (W ∩ U).card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (W ∩ U).card)
    have haV : a ∉ V := fun h => Finset.disjoint_left.1 h1 ha (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1, h⟩)
    have hbV : b ∉ V := fun h => Finset.disjoint_left.1 h1 hb (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hb).1, h⟩)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, (Finset.mem_inter.1 ha).1, b, (Finset.mem_inter.1 hb).1, h, by tauto⟩
    · exact ⟨b, (Finset.mem_inter.1 hb).1, a, (Finset.mem_inter.1 ha).1, h, by tauto⟩
  · by_cases hB : 2 ≤ (W ∩ V).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (W ∩ V).card)
      have haU : a ∉ U := fun h => Finset.disjoint_right.1 h1 ha (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1, h⟩)
      have hbU : b ∉ U := fun h => Finset.disjoint_right.1 h1 hb (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hb).1, h⟩)
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, (Finset.mem_inter.1 ha).1, b, (Finset.mem_inter.1 hb).1, h, by tauto⟩
      · exact ⟨b, (Finset.mem_inter.1 hb).1, a, (Finset.mem_inter.1 ha).1, h, by tauto⟩
    · have hsub : (W ∩ U) ∪ (W ∩ V) ⊆ W :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hrem : 1 ≤ (W \ ((W ∩ U) ∪ (W ∩ V))).card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint h1]
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 hrem
      have haW : a ∈ W := (Finset.mem_sdiff.1 ha).1
      have haN : a ∉ (W ∩ U) ∪ (W ∩ V) := (Finset.mem_sdiff.1 ha).2
      have haU : a ∉ U := fun h => haN (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨haW, h⟩))
      have haV : a ∉ V := fun h => haN (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨haW, h⟩))
      have hW2 : 1 ≤ (W.erase a).card := by rw [Finset.card_erase_of_mem haW]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.1 hW2
      have hab : b ≠ a := (Finset.mem_erase.1 hb).1
      have hbW : b ∈ W := (Finset.mem_erase.1 hb).2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨b, hbW, a, haW, h, by tauto⟩
      · exact ⟨a, haW, b, hbW, h, by tauto⟩

theorem fin4_two_bipartite_cover :
    ∀ U0 V0 U1 V1 : Finset (Fin 4), Disjoint U0 V0 → Disjoint U1 V1 →
      (∀ i j : Fin 4, i < j →
        (i ∈ U0 ∧ j ∈ V0) ∨ (j ∈ U0 ∧ i ∈ V0) ∨ (i ∈ U1 ∧ j ∈ V1) ∨ (j ∈ U1 ∧ i ∈ V1)) →
      U0.card = 2 ∧ V0.card = 2 ∧ U1.card = 2 ∧ V1.card = 2 ∧
        U0 ≠ U1 ∧ U0 ≠ V1 ∧ V0 ≠ U1 ∧ V0 ≠ V1 ∧
        (∃ a ∈ U1, ∃ b ∈ U1, a < b) ∧ (∃ c ∈ V1, ∃ d ∈ V1, c < d) := by
  intro U0 V0 U1 V1 h0 h1 hcov
  have hbip_le : ∀ A B : Finset (Fin 4), Disjoint A B →
      (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.2 ∈ A ∧ p.1 ∈ B))).card ≤
        A.card * B.card := by
    intro A B hAB
    have hmap : ∀ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.2 ∈ A ∧ p.1 ∈ B))),
        (if p.1 ∈ A then (p.1, p.2) else (p.2, p.1)) ∈ A ×ˢ B := by
      intro p hp
      obtain ⟨_, _, hc⟩ := Finset.mem_filter.1 hp
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [if_pos ha]; exact Finset.mem_product.2 ⟨ha, hb⟩
      · have hna : p.1 ∉ A := Finset.disjoint_right.1 hAB hb
        rw [if_neg hna]; exact Finset.mem_product.2 ⟨ha, hb⟩
    have hinj : Set.InjOn (fun p : Fin 4 × Fin 4 => if p.1 ∈ A then (p.1, p.2) else (p.2, p.1))
        (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.2 ∈ A ∧ p.1 ∈ B))) := by
      intro p hp q hq heq
      obtain ⟨_, hp1, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨_, hq1, hqc⟩ := Finset.mem_filter.1 hq
      have hp' : (p.1 ∈ A → p.2 ∈ B) ∧ (p.1 ∉ A → p.2 ∈ A ∧ p.1 ∈ B) := by
        rcases hpc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨fun _ => hb, fun h => absurd ha h⟩
        · exact ⟨fun h => absurd h (Finset.disjoint_right.1 hAB hb), fun _ => ⟨ha, hb⟩⟩
      have hq' : (q.1 ∈ A → q.2 ∈ B) ∧ (q.1 ∉ A → q.2 ∈ A ∧ q.1 ∈ B) := by
        rcases hqc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨fun _ => hb, fun h => absurd ha h⟩
        · exact ⟨fun h => absurd h (Finset.disjoint_right.1 hAB hb), fun _ => ⟨ha, hb⟩⟩
      by_cases hpa : p.1 ∈ A <;> by_cases hqa : q.1 ∈ A
      · simp only [if_pos hpa, if_pos hqa, Prod.mk.injEq] at heq
        exact Prod.ext heq.1 heq.2
      · simp only [if_pos hpa, if_neg hqa, Prod.mk.injEq] at heq
        have : p.1 < p.2 ∧ q.1 < q.2 := ⟨hp1, hq1⟩
        rw [heq.1, heq.2] at this; exact absurd (lt_trans this.1 this.2) (lt_irrefl _)
      · simp only [if_neg hpa, if_pos hqa, Prod.mk.injEq] at heq
        have : p.1 < p.2 ∧ q.1 < q.2 := ⟨hp1, hq1⟩
        rw [← heq.1, ← heq.2] at this; exact absurd (lt_trans this.1 this.2) (lt_irrefl _)
      · simp only [if_neg hpa, if_neg hqa, Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
    calc _ ≤ (A ×ˢ B).card := Finset.card_le_card_of_injOn _ hmap hinj
      _ = A.card * B.card := Finset.card_product A B
  have hprod_le : ∀ A B : Finset (Fin 4), Disjoint A B → A.card * B.card ≤ 4 ∧ (A.card * B.card = 4 → A.card = 2 ∧ B.card = 2) := by
    intro A B hAB
    have hsum : A.card + B.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hAB]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have ha : A.card ≤ 4 := by omega
    have hb : B.card ≤ 4 := by omega
    constructor
    · interval_cases A.card <;> interval_cases B.card <;> omega
    · intro h4
      interval_cases A.card <;> interval_cases B.card <;> omega
  have hno_miss : ∀ A B : Finset (Fin 4), Disjoint A B → A.card = 2 → B.card = 2 →
      ∃ a ∈ A, ∃ b ∈ A, a < b := by
    intro A B _ hA _
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  have hcard_all : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card = 6 := by decide
  have hcov_sub : Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2) ⊆
      (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ((p.1 ∈ U0 ∧ p.2 ∈ V0) ∨ (p.2 ∈ U0 ∧ p.1 ∈ V0))) ∪
      (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ((p.1 ∈ U1 ∧ p.2 ∈ V1) ∨ (p.2 ∈ U1 ∧ p.1 ∈ V1))) := by
    intro p hp
    have hlt := (Finset.mem_filter.1 hp).2
    rcases hcov p.1 p.2 hlt with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, Or.inl h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, Or.inr h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, Or.inl h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, Or.inr h⟩)
  have hcov_pair : ∀ A B C D : Finset (Fin 4), Disjoint A B → Disjoint C D →
      (∀ i j : Fin 4, i < j →
        (i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B) ∨ (i ∈ C ∧ j ∈ D) ∨ (j ∈ C ∧ i ∈ D)) →
      A.card = 2 ∧ B.card = 2 := by
    intro A B C D hAB hCD hc
    have hsumAB : A.card + B.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hAB]; exact le_trans (Finset.card_le_univ _) (by simp)
    by_contra hne
    have hle3 : ∃ W : Finset (Fin 4), 3 ≤ W.card ∧ (∀ i ∈ W, ∀ j ∈ W, i < j → ¬ ((i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B))) := by
      by_cases hA3 : 3 ≤ A.card
      · exact ⟨A, hA3, fun i hi j hj _ h => by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact Finset.disjoint_left.1 hAB (by assumption) hb⟩
      · by_cases hB3 : 3 ≤ B.card
        · exact ⟨B, hB3, fun i hi j hj _ h => by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact Finset.disjoint_left.1 hAB ha (by assumption)⟩
        · have hA2 : A.card ≤ 2 := by omega
          have hB2 : B.card ≤ 2 := by omega
          have hlt4 : A.card + B.card ≤ 3 := by omega
          by_cases hA1 : A.card ≤ 1
          · refine ⟨Finset.univ \ A, ?_, fun i hi j hj _ h => ?_⟩
            · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
            · rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
              · exact (Finset.mem_sdiff.1 hi).2 ha
              · exact (Finset.mem_sdiff.1 hj).2 ha
          · have hB1 : B.card ≤ 1 := by omega
            refine ⟨Finset.univ \ B, ?_, fun i hi j hj _ h => ?_⟩
            · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
            · rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
              · exact (Finset.mem_sdiff.1 hj).2 hb
              · exact (Finset.mem_sdiff.1 hi).2 hb
    obtain ⟨W, hW3, hWmiss⟩ := hle3
    have hCD_disj : Disjoint W (C ∩ D) := by rw [Finset.disjoint_iff_inter_eq_empty.1 hCD]; simp
    obtain ⟨i, hi, j, hj, hij, hCDmiss⟩ := fin4_no_tri_bipartite W C D hW3 hCD_disj
    rcases hc i j hij with h | h | h | h
    · exact hWmiss i hi j hj hij (Or.inl h)
    · exact hWmiss i hi j hj hij (Or.inr h)
    · exact hCDmiss (Or.inl h)
    · exact hCDmiss (Or.inr h)
  obtain ⟨hcU0, hcV0⟩ := hcov_pair U0 V0 U1 V1 h0 h1 hcov
  obtain ⟨hcU1, hcV1⟩ := hcov_pair U1 V1 U0 V0 h1 h0 (fun i j hij => by rcases hcov i j hij with h | h | h | h <;> tauto)
  have hneq_same : ∀ A B C D : Finset (Fin 4), Disjoint A B → Disjoint C D →
      A.card = 2 → B.card = 2 → C.card = 2 → D.card = 2 →
      (∀ i j : Fin 4, i < j →
        (i ∈ A ∧ j ∈ B) ∨ (j ∈ A ∧ i ∈ B) ∨ (i ∈ C ∧ j ∈ D) ∨ (j ∈ C ∧ i ∈ D)) → A ≠ C := by
    intro A B C D hAB hCD hA hB hC hD hc hAC
    subst hAC
    obtain ⟨a, ha, b, hb, hab⟩ := hno_miss A B hAB hA hB
    rcases hc a b hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Finset.disjoint_left.1 hAB hb h
    · exact Finset.disjoint_left.1 hAB ha h
    · exact Finset.disjoint_left.1 hCD hb h
    · exact Finset.disjoint_left.1 hCD ha h
  refine ⟨hcU0, hcV0, hcU1, hcV1,
    hneq_same U0 V0 U1 V1 h0 h1 hcU0 hcV0 hcU1 hcV1 hcov,
    hneq_same U0 V0 V1 U1 h0 h1.symm hcU0 hcV0 hcV1 hcU1 (fun i j hij => by rcases hcov i j hij with h | h | h | h <;> tauto),
    hneq_same V0 U0 U1 V1 h0.symm h1 hcV0 hcU0 hcU1 hcV1 (fun i j hij => by rcases hcov i j hij with h | h | h | h <;> tauto),
    hneq_same V0 U0 V1 U1 h0.symm h1.symm hcV0 hcU0 hcV1 hcU1 (fun i j hij => by rcases hcov i j hij with h | h | h | h <;> tauto),
    hno_miss U1 V1 h1 hcU1 hcV1,
    hno_miss V1 U1 h1.symm hcV1 hcU1⟩

def singSet (M : Model) (w : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 => M.sv 4 6 w (2 ^ i.val) = true

theorem sv_eq_earlier {M : Model} {j k w r : ℕ} (hjk : j ≤ k) (hw : w < 4 + j) :
    M.sv 4 k w r = M.sv 4 j w r := by
  unfold Model.sv
  by_cases h1 : w < 4
  · simp [h1]
  · simp [h1, hw, show w < 4 + k by omega]

theorem singSet_input (M : Model) (i : Fin 4) : singSet M i.val = {i} := by
  ext a
  simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Model.sv, if_pos i.isLt, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff]

theorem singSet_gate {M : Model} (hv : Valid 4 6 (rowFun 4 (tblFun 4 th2Nat)) (fun r => r < 16) M)
    (hnf : NF 4 6 M) (hnp : ¬ M.pad 4 0) {j : ℕ} (hj : j < 6) (hnoNot : M.op j ≠ 3) :
    (M.op j = 0 → singSet M (4 + j) = singSet M (M.s1 j) ∩ singSet M (M.s2 j)) ∧
    (M.op j = 1 → singSet M (4 + j) = singSet M (M.s1 j) ∪ singSet M (M.s2 j)) := by
  have hnp_j : ¬ M.pad 4 j := by
    intro h
    have hpre : ∀ k, k ≤ j → M.pad 4 j → M.pad 4 k := by
      intro k hk hp
      have hdesc : ∀ d, d ≤ j → M.pad 4 (j - d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hnf.pre (j - (d + 1)) (by omega)
          rw [show j - (d + 1) + 1 = j - d by omega] at h2
          exact h2 h1
      have := hdesc (j - k) (by omega)
      simpa [show j - (j - k) = k by omega] using this
    exact hnp (hpre 0 (Nat.zero_le j) h)
  have hs1lt : M.s1 j < 4 + j := by
    have := hv.s1_le j hj; have := (hnf.noF j hj hnp_j).1; omega
  have hs2lt : M.s2 j < 4 + j := by
    have := hv.s2_le j hj; have := (hnf.noF j hj hnp_j).2; omega
  have hpow : ∀ i : Fin 4, 2 ^ i.val < 16 := by decide
  constructor
  · intro ho0
    ext i
    simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    rw [sv_eq_earlier (j := j + 1) (by omega) (by omega)]
    unfold Model.sv
    rw [if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega,
      hv.w_eq j hj _ (hpow i), ho0]
    simp only [gfun, ↓reduceIte, Bool.and_eq_true]
    rw [← sv_eq_earlier (j := j) (k := 6) (by omega) hs1lt,
      ← sv_eq_earlier (j := j) (k := 6) (by omega) hs2lt]
    exact Iff.rfl
  · intro ho1
    ext i
    simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [sv_eq_earlier (j := j + 1) (by omega) (by omega)]
    unfold Model.sv
    rw [if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega,
      hv.w_eq j hj _ (hpow i), ho1]
    simp only [gfun, one_ne_zero, ↓reduceIte, Bool.or_eq_true]
    rw [← sv_eq_earlier (j := j) (k := 6) (by omega) hs1lt,
      ← sv_eq_earlier (j := j) (k := 6) (by omega) hs2lt]
    exact Iff.rfl

def usesWire (M : Model) (target : ℕ) : ℕ → Bool
  | w =>
    if w = target then true
    else if h : 4 ≤ w then
      let j := w - 4
      if hlt : M.s1 j < w ∧ M.s2 j < w then
        usesWire M target (M.s1 j) || usesWire M target (M.s2 j)
      else false
    else false
termination_by w => w
decreasing_by
  · exact hlt.1
  · exact hlt.2

set_option maxHeartbeats 800000 in
theorem th2_no_2and_4or (M : Model)
    (hv : Valid 4 6 (rowFun 4 (tblFun 4 th2Nat)) (fun r => r < 16) M)
    (hnf : NF 4 6 M) (hnp : ¬ M.pad 4 0)
    (hmono : ∀ j < 6, M.op j = 0 ∨ M.op j = 1)
    (hand : ((Finset.range 6).filter fun j => M.op j = 0).card ≤ 2) : False := by
  have hnp_all : ∀ j < 6, ¬ M.pad 4 j := by
    intro j hj h
    have hdesc : ∀ d ≤ j, M.pad 4 (j - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih =>
        intro hd
        have h2 := hnf.pre (j - (d + 1)) (by omega)
        rw [show j - (d + 1) + 1 = j - d by omega] at h2
        exact h2 (ih (by omega))
    exact hnp (by simpa using hdesc j le_rfl)
  have hso9 : M.so = 9 := by
    rcases hnf.out (by omega) with h | h
    · exact h
    · exact absurd h (hnp_all 5 (by omega))
  have hs_lt : ∀ j < 6, M.s1 j < 4 + j ∧ M.s2 j < 4 + j := fun j hj => by
    have h1 := hv.s1_le j hj; have h2 := hv.s2_le j hj
    have h3 := hnf.noF j hj (hnp_all j hj); omega
  have hpair_lt : ∀ i j : Fin 4, i < j → 2 ^ i.val + 2 ^ j.val < 16 := by decide
  have hpow_lt : ∀ i : Fin 4, 2 ^ i.val < 16 := by decide
  have hsing9 : singSet M 9 = ∅ := by
    ext i
    simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, Bool.not_eq_true]
    rw [← hso9, hv.out_eq _ (hpow_lt i), rowFun_tblFun th2Nat _ (hpow_lt i), th2_val_single i]
  have hpair9 : ∀ i j : Fin 4, i < j → M.sv 4 6 9 (2 ^ i.val + 2 ^ j.val) = true := by
    intro i j hij
    rw [← hso9, hv.out_eq _ (hpair_lt i j hij), rowFun_tblFun th2Nat _ (hpair_lt i j hij),
      th2_val_pair i j hij]
  have hgate_eval : ∀ j < 6, ∀ r < 16,
      M.sv 4 6 (4 + j) r =
        if M.op j = 0 then M.sv 4 6 (M.s1 j) r && M.sv 4 6 (M.s2 j) r
        else M.sv 4 6 (M.s1 j) r || M.sv 4 6 (M.s2 j) r := by
    intro j hj r hr
    rw [sv_eq_earlier (j := j + 1) (by omega) (by omega)]
    conv_lhs => unfold Model.sv
    rw [if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega, hv.w_eq j hj r hr]
    have h1 : M.sv 4 j (M.s1 j) r = M.sv 4 6 (M.s1 j) r :=
      (sv_eq_earlier (j := j) (k := 6) (by omega) (hs_lt j hj).1).symm
    have h2 : M.sv 4 j (M.s2 j) r = M.sv 4 6 (M.s2 j) r :=
      (sv_eq_earlier (j := j) (k := 6) (by omega) (hs_lt j hj).2).symm
    rw [h1, h2]
    rcases hmono j hj with h | h <;> simp [gfun, h]
  have hpure : ∀ (k : ℕ), k ≤ 6 → (∀ j < k, M.op j = 1) → ∀ w < 4 + k,
      ∀ i j : Fin 4, i < j →
        (M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true ↔ i ∈ singSet M w ∨ j ∈ singSet M w) := by
    intro k hk hall w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw i j hij
      by_cases hw4 : w < 4
      · simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Model.sv, if_pos hw4]
        have htb : ∀ (a : Fin 4) (u v : Fin 4), u < v →
            ((2 ^ u.val + 2 ^ v.val).testBit a.val = true ↔
              (2 ^ u.val).testBit a.val = true ∨ (2 ^ v.val).testBit a.val = true) := by decide
        exact htb ⟨w, hw4⟩ i j hij
      · let gj := w - 4
        have hgj : gj < k := by omega
        have hgj6 : gj < 6 := by omega
        have ho1 : M.op gj = 1 := hall gj hgj
        have hw_eq : w = 4 + gj := by omega
        rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
          (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1, Bool.or_eq_true, Finset.mem_union,
          Finset.mem_union]
        have h1 := ih (M.s1 gj) (by have := (hs_lt gj hgj6).1; omega) (by have := (hs_lt gj hgj6).1; omega) i j hij
        have h2 := ih (M.s2 gj) (by have := (hs_lt gj hgj6).2; omega) (by have := (hs_lt gj hgj6).2; omega) i j hij
        rw [h1, h2]
        tauto
  have hone : ∀ (j0 k : ℕ), j0 < k → k ≤ 6 → (∀ j < k, j ≠ j0 → M.op j = 1) → ∀ w < 4 + k,
      (usesWire M (4 + j0) w = false → ∀ i j : Fin 4, i < j →
        (M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true ↔ i ∈ singSet M w ∨ j ∈ singSet M w)) ∧
      (usesWire M (4 + j0) w = true →
        singSet M (4 + j0) ⊆ singSet M w ∧
        ∀ i j : Fin 4, i < j → M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true →
          i ∈ singSet M w ∨ j ∈ singSet M w ∨ M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true) := by
    intro j0 k hj0 hk hall w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hwt : w = 4 + j0
      · subst hwt
        have hu : usesWire M (4 + j0) (4 + j0) = true := by unfold usesWire; simp
        refine ⟨(fun h => by rw [hu] at h; cases h), (fun _ => ⟨Finset.Subset.refl _, fun _ _ _ h => Or.inr (Or.inr h)⟩)⟩
      · by_cases hw4 : w < 4
        · have hu : usesWire M (4 + j0) w = false := by
            unfold usesWire; rw [if_neg hwt, dif_neg (by omega)]
          refine ⟨(fun _ i j hij => ?_), (fun h => by rw [hu] at h; cases h)⟩
          simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and, Model.sv, if_pos hw4]
          have htb : ∀ (a : Fin 4) (u v : Fin 4), u < v →
              ((2 ^ u.val + 2 ^ v.val).testBit a.val = true ↔
                (2 ^ u.val).testBit a.val = true ∨ (2 ^ v.val).testBit a.val = true) := by decide
          exact htb ⟨w, hw4⟩ i j hij
        · let gj := w - 4
          have hgj : gj < k := by omega
          have hgj6 : gj < 6 := by omega
          have hne : gj ≠ j0 := by omega
          have ho1 : M.op gj = 1 := hall gj hgj hne
          have hlt := hs_lt gj hgj6
          have hw_eq : w = 4 + gj := by omega
          have hu_eq : usesWire M (4 + j0) w =
              (usesWire M (4 + j0) (M.s1 gj) || usesWire M (4 + j0) (M.s2 gj)) := by
            conv_lhs => unfold usesWire
            have hlt1 : M.s1 (w - 4) < w := by change M.s1 gj < w; have := hlt.1; omega
            have hlt2 : M.s2 (w - 4) < w := by change M.s2 gj < w; have := hlt.2; omega
            rw [if_neg hwt, dif_pos (by omega), dif_pos ⟨hlt1, hlt2⟩]
          have ih1 := ih (M.s1 gj) (by omega) (by omega)
          have ih2 := ih (M.s2 gj) (by omega) (by omega)
          have hsg : singSet M w = singSet M (M.s1 gj) ∪ singSet M (M.s2 gj) := by
            rw [hw_eq]; exact (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1
          constructor
          · intro huf i j hij
            rw [hu_eq, Bool.or_eq_false_iff] at huf
            rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
              Bool.or_eq_true, ih1.1 huf.1 i j hij, ih2.1 huf.2 i j hij, ← hw_eq, hsg,
              Finset.mem_union, Finset.mem_union]
            constructor
            · rintro ((h | h) | (h | h))
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
            · rintro ((h | h) | (h | h))
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
          · intro hut
            rw [hu_eq, Bool.or_eq_true] at hut
            constructor
            · rw [hsg]
              rcases hut with h1 | h2
              · exact Finset.Subset.trans (ih1.2 h1).1 Finset.subset_union_left
              · exact Finset.Subset.trans (ih2.2 h2).1 Finset.subset_union_right
            · intro i j hij hval
              rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
                Bool.or_eq_true] at hval
              rw [hsg, Finset.mem_union, Finset.mem_union]
              rcases hval with h1 | h2
              · cases hu1 : usesWire M (4 + j0) (M.s1 gj)
                · rcases (ih1.1 hu1 i j hij).1 h1 with a | b
                  · exact Or.inl (Or.inl a)
                  · exact Or.inr (Or.inl (Or.inl b))
                · rcases (ih1.2 hu1).2 i j hij h1 with a | b | c
                  · exact Or.inl (Or.inl a)
                  · exact Or.inr (Or.inl (Or.inl b))
                  · exact Or.inr (Or.inr c)
              · cases hu2 : usesWire M (4 + j0) (M.s2 gj)
                · rcases (ih2.1 hu2 i j hij).1 h2 with a | b
                  · exact Or.inl (Or.inr a)
                  · exact Or.inr (Or.inl (Or.inr b))
                · rcases (ih2.2 hu2).2 i j hij h2 with a | b | c
                  · exact Or.inl (Or.inr a)
                  · exact Or.inr (Or.inl (Or.inr b))
                  · exact Or.inr (Or.inr c)
  let Aset := (Finset.range 6).filter fun j => M.op j = 0
  have hAcard : Aset.card ≤ 2 := hand
  by_cases hA0 : Aset.card = 0
  · have hall : ∀ j < 6, M.op j = 1 := by
      intro j hj
      rcases hmono j hj with h0 | h1
      · have hmem : j ∈ Aset := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h0⟩
        have := Finset.card_pos.2 ⟨j, hmem⟩
        omega
      · exact h1
    have h01 := (hpure 6 le_rfl hall 9 (by omega) (0 : Fin 4) (1 : Fin 4) (by decide)).1
      (hpair9 (0 : Fin 4) (1 : Fin 4) (by decide))
    rw [hsing9] at h01
    simp at h01
  · by_cases hA1 : Aset.card = 1
    · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 hA1
      have hj0m : j0 ∈ Aset := hj0 ▸ Finset.mem_singleton_self j0
      have hj0lt : j0 < 6 := Finset.mem_range.1 (Finset.mem_filter.1 hj0m).1
      have hj0op : M.op j0 = 0 := (Finset.mem_filter.1 hj0m).2
      have hother : ∀ j < 6, j ≠ j0 → M.op j = 1 := by
        intro j hj hne
        rcases hmono j hj with h0 | h1
        · have hm : j ∈ Aset := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h0⟩
          rw [hj0, Finset.mem_singleton] at hm
          exact absurd hm hne
        · exact h1
      have hall_pre : ∀ j < j0, M.op j = 1 := fun j hj => hother j (by omega) (by omega)
      have h9 := hone j0 6 hj0lt le_rfl hother 9 (by omega)
      cases hu9 : usesWire M (4 + j0) 9
      · have h01 := (h9.1 hu9 (0 : Fin 4) (1 : Fin 4) (by decide)).1
          (hpair9 (0 : Fin 4) (1 : Fin 4) (by decide))
        rw [hsing9] at h01; simp at h01
      · have hsub := (h9.2 hu9).1
        rw [hsing9] at hsub
        have hsing0 : singSet M (4 + j0) = ∅ := Finset.subset_empty.1 hsub
        have hdisj : Disjoint (singSet M (M.s1 j0)) (singSet M (M.s2 j0)) := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← (singSet_gate hv hnf hnp hj0lt (by omega)).1 hj0op,
            hsing0]
        obtain ⟨i, j, hij, hnot⟩ := fin4_no_single_bipartite _ _ hdisj
        have hv9 := (h9.2 hu9).2 i j hij (hpair9 i j hij)
        rw [hsing9] at hv9
        simp only [Finset.notMem_empty, false_or] at hv9
        rw [hgate_eval j0 hj0lt _ (hpair_lt i j hij), if_pos hj0op, Bool.and_eq_true,
          hpure j0 (by omega) hall_pre _ (hs_lt j0 hj0lt).1 i j hij,
          hpure j0 (by omega) hall_pre _ (hs_lt j0 hj0lt).2 i j hij] at hv9
        have hdi : i ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by
          rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]; simp
        have hdj : j ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by
          rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]; simp
        simp only [Finset.mem_inter, not_and] at hdi hdj
        rcases hv9 with ⟨a | a, b | b⟩
        · exact hdi a b
        · exact hnot (Or.inl ⟨a, b⟩)
        · exact hnot (Or.inr ⟨a, b⟩)
        · exact hdj a b
    · have hA2 : Aset.card = 2 := by omega
      obtain ⟨ja, jb, hjab, hAeq⟩ := Finset.card_eq_two.1 hA2
      have hpair_ord : ∃ j0 j1, j0 < j1 ∧ j1 < 6 ∧ Aset = {j0, j1} := by
        have hja : ja < 6 := Finset.mem_range.1 (Finset.mem_filter.1 (hAeq ▸ Finset.mem_insert_self ja {jb})).1
        have hjb : jb < 6 := Finset.mem_range.1 (Finset.mem_filter.1 (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self jb))).1
        rcases Nat.lt_or_gt_of_ne hjab with h | h
        · exact ⟨ja, jb, h, hjb, hAeq⟩
        · exact ⟨jb, ja, h, hja, by rw [hAeq, Finset.pair_comm]⟩
      obtain ⟨j0, j1, hj01, hj16, hAeq⟩ := hpair_ord
      have hj0lt : j0 < 6 := by omega
      have hj0m : j0 ∈ Aset := by rw [hAeq]; simp
      have hj1m : j1 ∈ Aset := by rw [hAeq]; simp
      have hj0op : M.op j0 = 0 := (Finset.mem_filter.1 hj0m).2
      have hj1op : M.op j1 = 0 := (Finset.mem_filter.1 hj1m).2
      have hother : ∀ j < 6, j ≠ j0 → j ≠ j1 → M.op j = 1 := by
        intro j hj h1 h2
        rcases hmono j hj with ho | ho
        · have hm : j ∈ Aset := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ho⟩
          rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> contradiction
        · exact ho
      have hall_pre0 : ∀ j < j0, M.op j = 1 := fun j hj => hother j (by omega) (by omega) (by omega)
      have hall_pre1 : ∀ j < j1, j ≠ j0 → M.op j = 1 := fun j hj hn => hother j (by omega) hn (by omega)
      have hj0_cov : ∀ i j : Fin 4, i < j →
          M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true →
          (i ∈ singSet M (M.s1 j0) ∨ j ∈ singSet M (M.s1 j0)) ∧
          (i ∈ singSet M (M.s2 j0) ∨ j ∈ singSet M (M.s2 j0)) := by
        intro i j hij hval
        rw [hgate_eval j0 hj0lt _ (hpair_lt i j hij), if_pos hj0op, Bool.and_eq_true,
          hpure j0 (by omega) hall_pre0 _ (hs_lt j0 hj0lt).1 i j hij,
          hpure j0 (by omega) hall_pre0 _ (hs_lt j0 hj0lt).2 i j hij] at hval
        exact hval
      have hj1_sing : singSet M (4 + j1) = singSet M (M.s1 j1) ∩ singSet M (M.s2 j1) :=
        (singSet_gate hv hnf hnp hj16 (by omega)).1 hj1op
      have hj0_sing : singSet M (4 + j0) = singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) :=
        (singSet_gate hv hnf hnp hj0lt (by omega)).1 hj0op
      have hreach_out : ∀ w < 10, (∀ j < 6, j ≠ j0 → j ≠ j1 → M.op j = 1) →
          (∀ (u1 v1 : ℕ), u1 < 4 + j1 → v1 < 4 + j1 →
            singSet M u1 ∩ singSet M v1 = ∅ →
            (∀ i j : Fin 4, i < j →
              M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true ∨
              (M.sv 4 6 u1 (2 ^ i.val + 2 ^ j.val) = true ∧
               M.sv 4 6 v1 (2 ^ i.val + 2 ^ j.val) = true)) →
            singSet M (4 + j0) = ∅ →
            (singSet M (M.s1 j0)).card = 2 ∧ (singSet M (M.s2 j0)).card = 2 ∧
            (singSet M u1).card = 2 ∧ (singSet M v1).card = 2 ∧
            singSet M (M.s1 j0) ≠ singSet M u1 ∧ singSet M (M.s1 j0) ≠ singSet M v1 ∧
            singSet M (M.s2 j0) ≠ singSet M u1 ∧ singSet M (M.s2 j0) ≠ singSet M v1 ∧
            (∃ a ∈ singSet M u1, ∃ b ∈ singSet M u1, a < b) ∧
            (∃ c ∈ singSet M v1, ∃ d ∈ singSet M v1, c < d)) := by
        intro _ _ _ u1 v1 hu1 hv1 hdisj1 hcov hsing0
        have hdisj0 : Disjoint (singSet M (M.s1 j0)) (singSet M (M.s2 j0)) := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← hj0_sing, hsing0]
        have hdisj1' : Disjoint (singSet M u1) (singSet M v1) :=
          Finset.disjoint_iff_inter_eq_empty.2 hdisj1
        apply fin4_two_bipartite_cover _ _ _ _ hdisj0 hdisj1'
        intro i j hij
        have hc := hcov i j hij
        have h0case : M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true →
            (i ∈ singSet M (M.s1 j0) ∧ j ∈ singSet M (M.s2 j0)) ∨
            (j ∈ singSet M (M.s1 j0) ∧ i ∈ singSet M (M.s2 j0)) := by
          intro h
          have hp := hj0_cov i j hij h
          have hdi : i ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by rw [← hj0_sing, hsing0]; simp
          have hdj : j ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by rw [← hj0_sing, hsing0]; simp
          simp only [Finset.mem_inter, not_and] at hdi hdj
          rcases hp with ⟨a | a, b | b⟩
          · exact absurd b (hdi a)
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨a, b⟩
          · exact absurd b (hdj a)
        rcases hc with h0 | ⟨hu, hv'⟩
        · rcases h0case h0 with a | b
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
        · have hu1_dec := hone j0 j1 hj01 (by omega) hall_pre1 u1 hu1
          have hv1_dec := hone j0 j1 hj01 (by omega) hall_pre1 v1 hv1
          have hpu : i ∈ singSet M u1 ∨ j ∈ singSet M u1 ∨ M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true := by
            cases hus : usesWire M (4 + j0) u1
            · rcases (hu1_dec.1 hus i j hij).1 hu with a | b
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
            · exact (hu1_dec.2 hus).2 i j hij hu
          have hpv : i ∈ singSet M v1 ∨ j ∈ singSet M v1 ∨ M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true := by
            cases hvs : usesWire M (4 + j0) v1
            · rcases (hv1_dec.1 hvs i j hij).1 hv' with a | b
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
            · exact (hv1_dec.2 hvs).2 i j hij hv'
          have hdi1 : i ∉ singSet M u1 ∩ singSet M v1 := by rw [hdisj1]; simp
          have hdj1 : j ∉ singSet M u1 ∩ singSet M v1 := by rw [hdisj1]; simp
          simp only [Finset.mem_inter, not_and] at hdi1 hdj1
          rcases hpu with a | a | h0
          · rcases hpv with b | b | h0
            · exact absurd b (hdi1 a)
            · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
            · rcases h0case h0 with x | y
              · exact Or.inl x
              · exact Or.inr (Or.inl y)
          · rcases hpv with b | b | h0
            · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
            · exact absurd b (hdj1 a)
            · rcases h0case h0 with x | y
              · exact Or.inl x
              · exact Or.inr (Or.inl y)
          · rcases h0case h0 with x | y
            · exact Or.inl x
            · exact Or.inr (Or.inl y)
      have htri_contra : ∀ (u1 v1 : ℕ), u1 < 4 + j1 → v1 < 4 + j1 →
          singSet M u1 ∩ singSet M v1 = ∅ →
          (∀ i j : Fin 4, i < j →
            M.sv 4 6 u1 (2 ^ i.val + 2 ^ j.val) = true ∧
            M.sv 4 6 v1 (2 ^ i.val + 2 ^ j.val) = true) →
          singSet M (4 + j0) ≠ ∅ → False := by
        intro u1 v1 hu1 hv1 hdisj1 hcov hne0
        have hu1_dec := hone j0 j1 hj01 (by omega) hall_pre1 u1 hu1
        have hv1_dec := hone j0 j1 hj01 (by omega) hall_pre1 v1 hv1
        have hnotboth : usesWire M (4 + j0) u1 = false ∨ usesWire M (4 + j0) v1 = false := by
          by_contra hb
          push_neg at hb
          have hsu := (hu1_dec.2 (Bool.eq_true_of_not_eq_false hb.1)).1
          have hsv := (hv1_dec.2 (Bool.eq_true_of_not_eq_false hb.2)).1
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne0
          have hx1 : x ∈ singSet M u1 ∩ singSet M v1 := Finset.mem_inter.2 ⟨hsu hx, hsv hx⟩
          rw [hdisj1] at hx1; simp at hx1
        have hone_side : ∀ (a b : ℕ), a < 4 + j1 → b < 4 + j1 →
            singSet M a ∩ singSet M b = ∅ →
            (∀ i j : Fin 4, i < j →
              M.sv 4 6 a (2 ^ i.val + 2 ^ j.val) = true ∧
              M.sv 4 6 b (2 ^ i.val + 2 ^ j.val) = true) →
            usesWire M (4 + j0) b = false → False := by
          intro a b ha hb hdisj hcov' hub
          have hb_dec := (hone j0 j1 hj01 (by omega) hall_pre1 b hb).1 hub
          have hge3 : 3 ≤ (singSet M b).card := by
            by_contra hlt3
            have hle2 : (singSet M b).card ≤ 2 := by omega
            have hcompl : 2 ≤ (Finset.univ \ singSet M b).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ singSet M b).card)
            have hxb : x ∉ singSet M b := (Finset.mem_sdiff.1 hx).2
            have hyb : y ∉ singSet M b := (Finset.mem_sdiff.1 hy).2
            rcases lt_or_gt_of_ne hxy with hlt | hlt
            · rcases (hb_dec x y hlt).1 (hcov' x y hlt).2 with h | h <;> contradiction
            · rcases (hb_dec y x hlt).1 (hcov' y x hlt).2 with h | h <;> contradiction
          have ha_dec := hone j0 j1 hj01 (by omega) hall_pre1 a ha
          cases hua : usesWire M (4 + j0) a
          · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < (singSet M b).card)
            have hxa : x ∉ singSet M a := fun h => by
              have : x ∈ singSet M a ∩ singSet M b := Finset.mem_inter.2 ⟨h, hx⟩
              rw [hdisj] at this; simp at this
            have hya : y ∉ singSet M a := fun h => by
              have : y ∈ singSet M a ∩ singSet M b := Finset.mem_inter.2 ⟨h, hy⟩
              rw [hdisj] at this; simp at this
            rcases lt_or_gt_of_ne hxy with hlt | hlt
            · rcases (ha_dec.1 hua x y hlt).1 (hcov' x y hlt).1 with h | h <;> contradiction
            · rcases (ha_dec.1 hua y x hlt).1 (hcov' y x hlt).1 with h | h <;> contradiction
          · have hsub0 := (ha_dec.2 hua).1
            have hdisjW : Disjoint (singSet M b) (singSet M (M.s1 j0) ∩ singSet M (M.s2 j0)) := by
              rw [← hj0_sing, Finset.disjoint_left]
              intro x hxb hx0
              have : x ∈ singSet M a ∩ singSet M b := Finset.mem_inter.2 ⟨hsub0 hx0, hxb⟩
              rw [hdisj] at this; simp at this
            obtain ⟨i, hi, j, hj, hij, hnot⟩ := fin4_no_tri_bipartite _ _ _ hge3 hdisjW
            have hia : i ∉ singSet M a := fun h => by
              have : i ∈ singSet M a ∩ singSet M b := Finset.mem_inter.2 ⟨h, hi⟩
              rw [hdisj] at this; simp at this
            have hja : j ∉ singSet M a := fun h => by
              have : j ∈ singSet M a ∩ singSet M b := Finset.mem_inter.2 ⟨h, hj⟩
              rw [hdisj] at this; simp at this
            have hv0 := (ha_dec.2 hua).2 i j hij (hcov' i j hij).1
            rcases hv0 with h | h | h0
            · exact hia h
            · exact hja h
            · have hp := hj0_cov i j hij h0
              have hdi : i ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) :=
                Finset.disjoint_left.1 hdisjW hi
              have hdj : j ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) :=
                Finset.disjoint_left.1 hdisjW hj
              simp only [Finset.mem_inter, not_and] at hdi hdj
              rcases hp with ⟨p1 | p1, p2 | p2⟩
              · exact hdi p1 p2
              · exact hnot (Or.inl ⟨p1, p2⟩)
              · exact hnot (Or.inr ⟨p1, p2⟩)
              · exact hdj p1 p2
        rcases hnotboth with hu | hv'
        · exact hone_side v1 u1 hv1 hu1 (by rw [Finset.inter_comm]; exact hdisj1)
            (fun i j hij => ⟨(hcov i j hij).2, (hcov i j hij).1⟩) hu
        · exact hone_side u1 v1 hu1 hv1 hdisj1 hcov hv'
      by_cases hj15 : j1 = 5
      · subst hj15
        have h9eq : ∀ r < 16, M.sv 4 6 9 r = (M.sv 4 6 (M.s1 5) r && M.sv 4 6 (M.s2 5) r) := by
          intro r hr
          have := hgate_eval 5 (by omega) r hr
          simpa [hj1op] using this
        have hdisj1 : singSet M (M.s1 5) ∩ singSet M (M.s2 5) = ∅ := by
          rw [← hj1_sing]; exact hsing9
        have hcov1 : ∀ i j : Fin 4, i < j →
            M.sv 4 6 (M.s1 5) (2 ^ i.val + 2 ^ j.val) = true ∧
            M.sv 4 6 (M.s2 5) (2 ^ i.val + 2 ^ j.val) = true := by
          intro i j hij
          have h := hpair9 i j hij
          rw [h9eq _ (hpair_lt i j hij), Bool.and_eq_true] at h
          exact h
        by_cases hsing0 : singSet M (4 + j0) = ∅
        · obtain ⟨hc0, hc1, hc2, hc3, hne02, hne03, hne12, hne13, ⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩⟩ :=
            hreach_out 9 (by omega) hother (M.s1 5) (M.s2 5) (hs_lt 5 (by omega)).1 (hs_lt 5 (by omega)).2
              hdisj1 (fun i j hij => Or.inr (hcov1 i j hij)) hsing0
          have hor_mem : ∀ w < 9, (singSet M w).card = 2 →
              w ∈ ((Finset.range 5).filter fun j => j ≠ j0).image (fun j => 4 + j) := by
            intro w hw hc
            by_cases hw4 : w < 4
            · rw [singSet_input M ⟨w, hw4⟩, Finset.card_singleton] at hc; omega
            · have hne0 : w - 4 ≠ j0 := by
                intro e; rw [show w = 4 + j0 by omega, hsing0, Finset.card_empty] at hc; omega
              exact Finset.mem_image.2 ⟨w - 4, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne0⟩, by omega⟩
          have hu1_uses : usesWire M (4 + j0) (M.s1 5) = true := by
            by_contra hu
            have huf : usesWire M (4 + j0) (M.s1 5) = false := Bool.eq_false_iff.2 hu
            have hres := ((hone j0 5 (by omega) (by omega) hall_pre1 (M.s1 5) (hs_lt 5 (by omega)).1).1 huf c d hcd).1
              (hcov1 c d hcd).1
            rcases hres with h | h
            · have : c ∈ singSet M (M.s1 5) ∩ singSet M (M.s2 5) := Finset.mem_inter.2 ⟨h, hc⟩
              rw [hdisj1] at this; simp at this
            · have : d ∈ singSet M (M.s1 5) ∩ singSet M (M.s2 5) := Finset.mem_inter.2 ⟨h, hd⟩
              rw [hdisj1] at this; simp at this
          have hv1_uses : usesWire M (4 + j0) (M.s2 5) = true := by
            by_contra hv'
            have hvf : usesWire M (4 + j0) (M.s2 5) = false := Bool.eq_false_iff.2 hv'
            have hres := ((hone j0 5 (by omega) (by omega) hall_pre1 (M.s2 5) (hs_lt 5 (by omega)).2).1 hvf a b hab).1
              (hcov1 a b hab).2
            rcases hres with h | h
            · have : a ∈ singSet M (M.s1 5) ∩ singSet M (M.s2 5) := Finset.mem_inter.2 ⟨ha, h⟩
              rw [hdisj1] at this; simp at this
            · have : b ∈ singSet M (M.s1 5) ∩ singSet M (M.s2 5) := Finset.mem_inter.2 ⟨hb, h⟩
              rw [hdisj1] at this; simp at this
          have hord5 : M.s1 5 < M.s2 5 := by
            rcases hnf.ord 5 (by omega) (hnp_all 5 (by omega)) with h | ⟨h, _⟩
            · exact h
            · omega
          have hset4 : ({M.s1 j0, M.s2 j0, M.s1 5, M.s2 5} : Finset ℕ) =
              ((Finset.range 5).filter fun j => j ≠ j0).image (fun j => 4 + j) := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hor_mem _ (by have := (hs_lt j0 hj0lt).1; omega) hc0
              · exact hor_mem _ (by have := (hs_lt j0 hj0lt).2; omega) hc1
              · exact hor_mem _ (hs_lt 5 (by omega)).1 hc2
              · exact hor_mem _ (hs_lt 5 (by omega)).2 hc3
            · have hcardR : (((Finset.range 5).filter fun j => j ≠ j0).image (fun j => 4 + j)).card = 4 := by
                rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
                have heq : (Finset.range 5).filter (fun j => j ≠ j0) = (Finset.range 5).erase j0 := by
                  ext x; simp [Finset.mem_erase, and_comm]
                rw [heq, Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
              have hne01 : M.s1 j0 ≠ M.s2 j0 := by
                intro e; rw [e] at hc0
                have : (singSet M (M.s2 j0)).card = 0 := by
                  have h := hj0_sing; rw [e, Finset.inter_self, hsing0] at h; rw [← h]; simp
                omega
              have hne23 : M.s1 5 ≠ M.s2 5 := Nat.ne_of_lt hord5
              have hcardL : ({M.s1 j0, M.s2 j0, M.s1 5, M.s2 5} : Finset ℕ).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hne23]
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun e => hne12 (congrArg (singSet M) e), fun e => hne13 (congrArg (singSet M) e)⟩
                · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hne01, fun e => hne02 (congrArg (singSet M) e), fun e => hne03 (congrArg (singSet M) e)⟩
              omega
          have hu1_ge4 : 4 ≤ M.s1 5 := by
            by_contra hlt4
            rw [singSet_input M ⟨M.s1 5, by omega⟩, Finset.card_singleton] at hc2; omega
          let k1 := M.s1 5 - 4
          have hk1_lt : k1 < 5 := by have := (hs_lt 5 (by omega)).1; omega
          have hk1_ne0 : k1 ≠ j0 := by
            intro e
            have : M.s1 5 = 4 + j0 := by omega
            rw [this, hsing0, Finset.card_empty] at hc2; omega
          have hu1_eq : M.s1 5 = 4 + k1 := by omega
          have hk1_op : M.op k1 = 1 := hother k1 (by omega) hk1_ne0 (by omega)
          have huse_step : usesWire M (4 + j0) (M.s1 k1) = true ∨ usesWire M (4 + j0) (M.s2 k1) = true := by
            have hu := hu1_uses
            conv_lhs at hu => unfold usesWire
            have hlt1 : M.s1 (M.s1 5 - 4) < M.s1 5 := by change M.s1 k1 < M.s1 5; have := (hs_lt k1 (by omega)).1; omega
            have hlt2 : M.s2 (M.s1 5 - 4) < M.s1 5 := by change M.s2 k1 < M.s1 5; have := (hs_lt k1 (by omega)).2; omega
            rw [if_neg (by omega), dif_pos hu1_ge4, dif_pos ⟨hlt1, hlt2⟩, Bool.or_eq_true] at hu
            exact hu
          have hno_uses_lt : ∀ w < M.s1 5, usesWire M (4 + j0) w = true → w = 4 + j0 := by
            intro w hw hu
            by_contra hne
            have hw4 : 4 ≤ w := by
              by_contra hlt4
              unfold usesWire at hu; rw [if_neg hne, dif_neg (by omega)] at hu; cases hu
            have hw_gt : 4 + j0 < w := by
              have hge : ∀ x, usesWire M (4 + j0) x = true → 4 + j0 ≤ x := by
                intro x
                induction x using Nat.strong_induction_on with
                | ind x ih =>
                  intro hx
                  conv_lhs at hx => unfold usesWire
                  by_cases he : x = 4 + j0
                  · omega
                  · rw [if_neg he] at hx
                    by_cases h4 : 4 ≤ x
                    · rw [dif_pos h4] at hx
                      by_cases hlt : M.s1 (x - 4) < x ∧ M.s2 (x - 4) < x
                      · rw [dif_pos hlt, Bool.or_eq_true] at hx
                        rcases hx with h1 | h2
                        · exact le_trans (ih _ hlt.1 h1) (Nat.le_of_lt hlt.1)
                        · exact le_trans (ih _ hlt.2 h2) (Nat.le_of_lt hlt.2)
                      · rw [dif_neg hlt] at hx; cases hx
                    · rw [dif_neg h4] at hx; cases hx
              have := hge w hu; omega
            have hwm : w ∈ ({M.s1 j0, M.s2 j0, M.s1 5, M.s2 5} : Finset ℕ) := by
              rw [hset4]
              exact Finset.mem_image.2 ⟨w - 4, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
            have h0lt := hs_lt j0 hj0lt
            rcases hwm with rfl | rfl | rfl | rfl <;> omega
          have hs_k1 := hs_lt k1 (by omega)
          have hsing_k1 : singSet M (M.s1 5) = singSet M (M.s1 k1) ∪ singSet M (M.s2 k1) := by
            rw [hu1_eq]; exact (singSet_gate hv hnf hnp (by omega) (by omega)).2 hk1_op
          have hq_ex : ∃ q < M.s1 5, singSet M q = singSet M (M.s1 5) := by
            rcases huse_step with h1 | h2
            · have he := hno_uses_lt _ (by omega) h1
              refine ⟨M.s2 k1, by omega, ?_⟩
              rw [hsing_k1, he, hsing0, Finset.empty_union]
            · have he := hno_uses_lt _ (by omega) h2
              refine ⟨M.s1 k1, by omega, ?_⟩
              rw [hsing_k1, he, hsing0, Finset.union_empty]
          obtain ⟨q, hqlt, hqeq⟩ := hq_ex
          have hqm : q ∈ ({M.s1 j0, M.s2 j0, M.s1 5, M.s2 5} : Finset ℕ) := by
            rw [hset4]
            exact hor_mem q (by omega) (by rw [hqeq, hc2])
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl | rfl | rfl | rfl
          · exact hne02 hqeq
          · exact hne12 hqeq
          · omega
          · omega
        · exact htri_contra (M.s1 5) (M.s2 5) (hs_lt 5 (by omega)).1 (hs_lt 5 (by omega)).2
            hdisj1 hcov1 hsing0
      · have hj1lt5 : j1 < 5 := by omega
        have hall_above : ∀ j < 6, j ≠ j0 → j ≠ j1 → M.op j = 1 := hother
        have hsing_above : ∀ w < 10, (∀ i j : Fin 4, i < j →
            M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true →
            i ∈ singSet M w ∨ j ∈ singSet M w ∨
            M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true ∨
            M.sv 4 6 (4 + j1) (2 ^ i.val + 2 ^ j.val) = true) := by
          intro w
          induction w using Nat.strong_induction_on with
          | ind w ih =>
            intro hw i j hij hval
            by_cases h0 : w = 4 + j0
            · subst h0; exact Or.inr (Or.inr (Or.inl hval))
            · by_cases h1 : w = 4 + j1
              · subst h1; exact Or.inr (Or.inr (Or.inr hval))
              · by_cases hw4 : w < 4
                · have htb : ∀ (a : Fin 4) (u v : Fin 4), u < v →
                      (2 ^ u.val + 2 ^ v.val).testBit a.val = true →
                      (2 ^ u.val).testBit a.val = true ∨ (2 ^ v.val).testBit a.val = true := by decide
                  have hx : M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = (2 ^ i.val + 2 ^ j.val).testBit w := by
                    simp [Model.sv, hw4]
                  rw [hx] at hval
                  rcases htb ⟨w, hw4⟩ i j hij hval with a | b
                  · exact Or.inl (by simp [singSet, Model.sv, hw4, a])
                  · exact Or.inr (Or.inl (by simp [singSet, Model.sv, hw4, b]))
                · let gj := w - 4
                  have hgj6 : gj < 6 := by omega
                  have ho1 : M.op gj = 1 := hall_above gj hgj6 (by omega) (by omega)
                  have hw_eq : w = 4 + gj := by omega
                  rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
                    Bool.or_eq_true] at hval
                  have hsg : singSet M w = singSet M (M.s1 gj) ∪ singSet M (M.s2 gj) := by
                    rw [hw_eq]; exact (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1
                  rw [hsg, Finset.mem_union, Finset.mem_union]
                  rcases hval with ha | hb
                  · rcases ih (M.s1 gj) (by have := (hs_lt gj hgj6).1; omega) (by have := (hs_lt gj hgj6).1; omega) i j hij ha with x | x | x | x
                    · exact Or.inl (Or.inl x)
                    · exact Or.inr (Or.inl (Or.inl x))
                    · exact Or.inr (Or.inr (Or.inl x))
                    · exact Or.inr (Or.inr (Or.inr x))
                  · rcases ih (M.s2 gj) (by have := (hs_lt gj hgj6).2; omega) (by have := (hs_lt gj hgj6).2; omega) i j hij hb with x | x | x | x
                    · exact Or.inl (Or.inr x)
                    · exact Or.inr (Or.inl (Or.inr x))
                    · exact Or.inr (Or.inr (Or.inl x))
                    · exact Or.inr (Or.inr (Or.inr x))
        have huses_sing : ∀ target, (target = 4 + j0 ∨ target = 4 + j1) → ∀ w < 10,
            usesWire M target w = true →
            (∀ j < 6, 4 + j ≠ target → w = 4 + j → True) →
            True := fun _ _ _ _ _ _ => trivial
        have h9_zero_or_use : ∀ target, target = 4 + j0 ∨ target = 4 + j1 →
            ∀ w < 10,
            (∃ p : List ℕ, True) := fun _ _ _ _ => ⟨[], trivial⟩
        have h9_decomp : (∀ i j : Fin 4, i < j →
            M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true ∨
            M.sv 4 6 (4 + j1) (2 ^ i.val + 2 ^ j.val) = true) := by
          intro i j hij
          rcases hsing_above 9 (by omega) i j hij (hpair9 i j hij) with h | h | h | h
          · rw [hsing9] at h; simp at h
          · rw [hsing9] at h; simp at h
          · exact Or.inl h
          · exact Or.inr h
        have hsing_j1_empty : singSet M (4 + j1) = ∅ ∨
            (singSet M (4 + j1) ≠ ∅ ∧ ∀ i j : Fin 4, i < j → M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true) := by
          by_cases hs1 : singSet M (4 + j1) = ∅
          · exact Or.inl hs1
          · refine Or.inr ⟨hs1, ?_⟩
            have hno_j1 : ∀ w < 10, singSet M w = ∅ →
                ∀ i j : Fin 4, i < j → M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true →
                  M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true := by
              intro w
              induction w using Nat.strong_induction_on with
              | ind w ih =>
                intro hw hsw i j hij hval
                by_cases h0 : w = 4 + j0
                · subst h0; exact hval
                · by_cases h1 : w = 4 + j1
                  · subst h1; exact absurd hsw hs1
                  · by_cases hw4 : w < 4
                    · rw [singSet_input M ⟨w, hw4⟩] at hsw
                      exact absurd hsw (Finset.singleton_ne_empty _)
                    · let gj := w - 4
                      have hgj6 : gj < 6 := by omega
                      have ho1 : M.op gj = 1 := hall_above gj hgj6 (by omega) (by omega)
                      have hw_eq : w = 4 + gj := by omega
                      have hsg : singSet M w = singSet M (M.s1 gj) ∪ singSet M (M.s2 gj) := by
                        rw [hw_eq]; exact (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1
                      rw [hsw] at hsg
                      have h1e : singSet M (M.s1 gj) = ∅ := by
                        have := Finset.union_eq_empty.1 hsg.symm; exact this.1
                      have h2e : singSet M (M.s2 gj) = ∅ := by
                        have := Finset.union_eq_empty.1 hsg.symm; exact this.2
                      rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
                        Bool.or_eq_true] at hval
                      rcases hval with ha | hb
                      · exact ih (M.s1 gj) (by have := (hs_lt gj hgj6).1; omega) (by have := (hs_lt gj hgj6).1; omega) h1e i j hij ha
                      · exact ih (M.s2 gj) (by have := (hs_lt gj hgj6).2; omega) (by have := (hs_lt gj hgj6).2; omega) h2e i j hij hb
            exact fun i j hij => hno_j1 9 (by omega) hsing9 i j hij (hpair9 i j hij)
        rcases hsing_j1_empty with hsing1 | ⟨hsing1, hall_j0⟩
        · by_cases hsing0 : singSet M (4 + j0) = ∅
          · have hcov_both : ∀ i j : Fin 4, i < j →
                M.sv 4 6 (4 + j0) (2 ^ i.val + 2 ^ j.val) = true ∨
                (M.sv 4 6 (M.s1 j1) (2 ^ i.val + 2 ^ j.val) = true ∧
                 M.sv 4 6 (M.s2 j1) (2 ^ i.val + 2 ^ j.val) = true) := by
              intro i j hij
              rcases h9_decomp i j hij with h0 | h1
              · exact Or.inl h0
              · rw [hgate_eval j1 hj16 _ (hpair_lt i j hij), if_pos hj1op, Bool.and_eq_true] at h1
                exact Or.inr h1
            obtain ⟨hc0, hc1, hc2, hc3, hne02, hne03, hne12, hne13, _, _⟩ :=
              hreach_out 9 (by omega) hother (M.s1 j1) (M.s2 j1) (hs_lt j1 hj16).1 (hs_lt j1 hj16).2
                (by rw [← hj1_sing, hsing1]) hcov_both hsing0
            have hor_mem3 : ∀ w < 9, (singSet M w).card = 2 →
                w ∈ ((Finset.range 5).filter fun j => j ≠ j0 ∧ j ≠ j1).image (fun j => 4 + j) := by
              intro w hw hc
              by_cases hw4 : w < 4
              · rw [singSet_input M ⟨w, hw4⟩, Finset.card_singleton] at hc; omega
              · have hn0 : w - 4 ≠ j0 := by
                  intro e; rw [show w = 4 + j0 by omega, hsing0, Finset.card_empty] at hc; omega
                have hn1 : w - 4 ≠ j1 := by
                  intro e; rw [show w = 4 + j1 by omega, hsing1, Finset.card_empty] at hc; omega
                exact Finset.mem_image.2 ⟨w - 4, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn0, hn1⟩, by omega⟩
            have hne01 : M.s1 j0 ≠ M.s2 j0 := by
              intro e; have h := hj0_sing; rw [e, Finset.inter_self, hsing0] at h
              rw [← h, Finset.card_empty] at hc1; omega
            have hne23 : M.s1 j1 ≠ M.s2 j1 := by
              intro e; have h := hj1_sing; rw [e, Finset.inter_self, hsing1] at h
              rw [← h, Finset.card_empty] at hc3; omega
            have hsub4 : ({M.s1 j0, M.s2 j0, M.s1 j1, M.s2 j1} : Finset ℕ) ⊆
                ((Finset.range 5).filter fun j => j ≠ j0 ∧ j ≠ j1).image (fun j => 4 + j) := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hor_mem3 _ (by have := (hs_lt j0 hj0lt).1; omega) hc0
              · exact hor_mem3 _ (by have := (hs_lt j0 hj0lt).2; omega) hc1
              · exact hor_mem3 _ (by have := (hs_lt j1 hj16).1; omega) hc2
              · exact hor_mem3 _ (by have := (hs_lt j1 hj16).2; omega) hc3
            have hcard4 : ({M.s1 j0, M.s2 j0, M.s1 j1, M.s2 j1} : Finset ℕ).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hne23]
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun e => hne12 (congrArg (singSet M) e), fun e => hne13 (congrArg (singSet M) e)⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hne01, fun e => hne02 (congrArg (singSet M) e), fun e => hne03 (congrArg (singSet M) e)⟩
            have hcard3 : (((Finset.range 5).filter fun j => j ≠ j0 ∧ j ≠ j1).image (fun j => 4 + j)).card = 3 := by
              rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
              have heq : (Finset.range 5).filter (fun j => j ≠ j0 ∧ j ≠ j1) =
                  ((Finset.range 5).erase j0).erase j1 := by
                ext x; simp [Finset.mem_erase]; tauto
              rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hj1lt5⟩),
                Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
            have hle := Finset.card_le_card hsub4
            omega
          · have hno_j0 : ∀ w < 10, singSet M w = ∅ →
                ∀ i j : Fin 4, i < j → M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true →
                  M.sv 4 6 (4 + j1) (2 ^ i.val + 2 ^ j.val) = true := by
              intro w
              induction w using Nat.strong_induction_on with
              | ind w ih =>
                intro hw hsw i j hij hval
                by_cases h1 : w = 4 + j1
                · subst h1; exact hval
                · by_cases h0 : w = 4 + j0
                  · subst h0; exact absurd hsw hsing0
                  · by_cases hw4 : w < 4
                    · rw [singSet_input M ⟨w, hw4⟩] at hsw
                      exact absurd hsw (Finset.singleton_ne_empty _)
                    · let gj := w - 4
                      have hgj6 : gj < 6 := by omega
                      have ho1 : M.op gj = 1 := hall_above gj hgj6 (by omega) (by omega)
                      have hw_eq : w = 4 + gj := by omega
                      have hsg : singSet M w = singSet M (M.s1 gj) ∪ singSet M (M.s2 gj) := by
                        rw [hw_eq]; exact (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1
                      rw [hsw] at hsg
                      have h1e : singSet M (M.s1 gj) = ∅ := (Finset.union_eq_empty.1 hsg.symm).1
                      have h2e : singSet M (M.s2 gj) = ∅ := (Finset.union_eq_empty.1 hsg.symm).2
                      rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
                        Bool.or_eq_true] at hval
                      rcases hval with ha | hb
                      · exact ih (M.s1 gj) (by have := (hs_lt gj hgj6).1; omega) (by have := (hs_lt gj hgj6).1; omega) h1e i j hij ha
                      · exact ih (M.s2 gj) (by have := (hs_lt gj hgj6).2; omega) (by have := (hs_lt gj hgj6).2; omega) h2e i j hij hb
            have hcov1 : ∀ i j : Fin 4, i < j →
                M.sv 4 6 (M.s1 j1) (2 ^ i.val + 2 ^ j.val) = true ∧
                M.sv 4 6 (M.s2 j1) (2 ^ i.val + 2 ^ j.val) = true := by
              intro i j hij
              have h := hno_j0 9 (by omega) hsing9 i j hij (hpair9 i j hij)
              rw [hgate_eval j1 hj16 _ (hpair_lt i j hij), if_pos hj1op, Bool.and_eq_true] at h
              exact h
            exact htri_contra (M.s1 j1) (M.s2 j1) (hs_lt j1 hj16).1 (hs_lt j1 hj16).2
              (by rw [← hj1_sing, hsing1]) hcov1 hsing0
        · have hsing0 : singSet M (4 + j0) = ∅ := by
            by_contra hne
            have hno_j0 : ∀ w < 10, singSet M w = ∅ →
                ∀ i j : Fin 4, i < j → M.sv 4 6 w (2 ^ i.val + 2 ^ j.val) = true → False := by
              intro w
              induction w using Nat.strong_induction_on with
              | ind w ih =>
                intro hw hsw i j hij hval
                by_cases h0 : w = 4 + j0
                · subst h0; exact hne hsw
                · by_cases h1 : w = 4 + j1
                  · subst h1; exact hsing1 hsw
                  · by_cases hw4 : w < 4
                    · rw [singSet_input M ⟨w, hw4⟩] at hsw; exact absurd hsw (Finset.singleton_ne_empty _)
                    · let gj := w - 4
                      have hgj6 : gj < 6 := by omega
                      have ho1 : M.op gj = 1 := hall_above gj hgj6 (by omega) (by omega)
                      have hw_eq : w = 4 + gj := by omega
                      have hsg : singSet M w = singSet M (M.s1 gj) ∪ singSet M (M.s2 gj) := by
                        rw [hw_eq]; exact (singSet_gate hv hnf hnp hgj6 (by omega)).2 ho1
                      rw [hsw] at hsg
                      have h1e := (Finset.union_eq_empty.1 hsg.symm).1
                      have h2e := (Finset.union_eq_empty.1 hsg.symm).2
                      rw [hw_eq, hgate_eval gj hgj6 _ (hpair_lt i j hij), if_neg (by omega),
                        Bool.or_eq_true] at hval
                      rcases hval with ha | hb
                      · exact ih (M.s1 gj) (by have := (hs_lt gj hgj6).1; omega) (by have := (hs_lt gj hgj6).1; omega) h1e i j hij ha
                      · exact ih (M.s2 gj) (by have := (hs_lt gj hgj6).2; omega) (by have := (hs_lt gj hgj6).2; omega) h2e i j hij hb
            exact hno_j0 9 (by omega) hsing9 (0 : Fin 4) (1 : Fin 4) (by decide)
              (hpair9 (0 : Fin 4) (1 : Fin 4) (by decide))
          have hdisj : Disjoint (singSet M (M.s1 j0)) (singSet M (M.s2 j0)) := by
            rw [Finset.disjoint_iff_inter_eq_empty, ← hj0_sing, hsing0]
          obtain ⟨i, j, hij, hnot⟩ := fin4_no_single_bipartite _ _ hdisj
          have hp := hj0_cov i j hij (hall_j0 i j hij)
          have hdi : i ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by rw [← hj0_sing, hsing0]; simp
          have hdj : j ∉ singSet M (M.s1 j0) ∩ singSet M (M.s2 j0) := by rw [← hj0_sing, hsing0]; simp
          simp only [Finset.mem_inter, not_and] at hdi hdj
          rcases hp with ⟨p1 | p1, p2 | p2⟩
          · exact hdi p1 p2
          · exact hnot (Or.inl ⟨p1, p2⟩)
          · exact hnot (Or.inr ⟨p1, p2⟩)
          · exact hdj p1 p2

theorem th2_ge_6 : ∀ t : ℕ, HasCircuitSize 4 (tblFun 4 th2Nat) t → 6 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hle5 : C.gates.length ≤ 5 := by
    have : C.gates.length ≤ t := hsz
    omega
  have hv0 := valid_ofCirc 4 5 (rowFun 4 (tblFun 4 th2Nat)) (fun r => r < 16) C hC hle5
    (fun r _ => hev _)
  obtain ⟨M, hv, hnf, _⟩ := exists_nf2 ⟨_, hv0⟩
  have hkill2 : ∀ p < 4, ((Finset.range 5).filter fun j => elimKept 3 p false M j = true).card ≥ 4 := by
    intro p hp
    have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
        rowFun 4 (tblFun 4 th2Nat) (insBit p false r0) ≠
          rowFun 4 (tblFun 4 th2Nat) (insBit p false r1) := by
      refine ⟨0, 7, by omega, by omega, ?_⟩
      rw [rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
        rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
        th2_restrict_false p hp 0 (by omega), th2_restrict_false p hp 7 (by omega)]
      decide
    obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit hp hv hnc
    have hcs : HasCircuitSize 3 (tblFun 3 232) (elimState 3 p false M 5).1.length := by
      refine ⟨⟨(elimState 3 p false M 5).1, outW⟩, hft, le_rfl, ?_⟩
      intro x
      rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt hp false (tableIndex_lt x)),
        th2_restrict_false p hp _ (tableIndex_lt x)]
      rfl
    have h4 := maj3_ge_4 _ hcs
    rw [elimState_len] at h4
    exact h4
  have hnp0 : ¬ M.pad 4 0 := by
    intro hp0
    have hkept0 : elimKept 3 0 false M 0 = false := by
      simp [elimKept, hp0.1]
    have hdrop1 : ∃ j < 5, j ≠ 0 ∧ elimKept 3 0 false M j = false := by
      by_contra hall
      push_neg at hall
      have hno : ∀ j < 5, M.s1 j ≠ 0 ∧ M.s2 j ≠ 0 := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; exact ⟨by rw [hp0.2.1]; omega, by rw [hp0.2.2]; omega⟩
        · have hk := hall j hj hj0
          have hmp : (elimState 3 0 false M j).2 0 = Sum.inl false := by
            rw [elimState_mp_stable 3 0 false M (Nat.zero_le j) (by omega)]
            simp [elimState, elimInit]
          simp only [elimKept] at hk
          split_ifs at hk with h2 h3
          · exact absurd rfl hk
          · constructor
            · intro h; rw [h, hmp] at hk; exact absurd rfl hk
            · intro h; rw [← hv.not_eq j hj h3] at h; rw [h, hmp] at hk; exact absurd rfl hk
          · constructor
            · intro h; rw [h, hmp] at hk; exact absurd rfl hk
            · intro h; rw [h, hmp] at hk
              cases h1 : (elimState 3 0 false M j).2 (M.s1 j) <;> rw [h1] at hk <;> exact absurd rfl hk
      have hind : ∀ j ≤ 5, ∀ r < 8, ∀ w < 4 + j, w ≠ 0 →
          M.sv 4 j w (insBit 0 false r) = M.sv 4 j w (insBit 0 true r) := by
        intro j
        induction j with
        | zero =>
          intro _ r _ w hw hne
          simp only [Model.sv, if_pos hw, testBit_insBit]
          split_ifs <;> first | rfl | omega
        | succ j ih =>
          intro hj r hr w hw hne
          by_cases hwe : w = 4 + j
          · subst hwe
            unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              show 4 + j - 4 = j by omega,
              hv.w_eq j (by omega) _ (insBit_lt (n := 3) (by omega) false hr),
              hv.w_eq j (by omega) _ (insBit_lt (n := 3) (by omega) true hr)]
            have hns := hno j (by omega)
            have hs1 : M.sv 4 j (M.s1 j) (insBit 0 false r) = M.sv 4 j (M.s1 j) (insBit 0 true r) := by
              by_cases hlt : M.s1 j < 4 + j
              · exact ih (by omega) r hr _ hlt hns.1
              · unfold Model.sv; simp [show ¬ M.s1 j < 4 by omega, hlt]
            have hs2 : M.sv 4 j (M.s2 j) (insBit 0 false r) = M.sv 4 j (M.s2 j) (insBit 0 true r) := by
              by_cases hlt : M.s2 j < 4 + j
              · exact ih (by omega) r hr _ hlt hns.2
              · unfold Model.sv; simp [show ¬ M.s2 j < 4 by omega, hlt]
            rw [hs1, hs2]
          · have hprev := ih (by omega) r hr w (by omega) hne
            unfold Model.sv at hprev ⊢
            by_cases h1 : w < 4
            · simpa [h1] using hprev
            · simpa [h1, show w < 4 + j by omega, show w < 4 + (j + 1) by omega] using hprev
      have hso_ne : M.so ≠ 0 := by
        intro h
        have e1 := hv.out_eq 6 (by omega)
        rw [h, rowFun_tblFun (n := 4) th2Nat 6 (by omega)] at e1
        unfold Model.sv at e1
        have h1 : (6 : ℕ).testBit 0 = false := by decide
        have h2 : th2Nat.testBit 6 = true := by decide
        rw [if_pos (by omega), h1, h2] at e1
        cases e1
      have hbad : M.sv 4 5 M.so (insBit 0 false 1) = M.sv 4 5 M.so (insBit 0 true 1) := by
        by_cases hlt : M.so < 9
        · exact hind 5 le_rfl 1 (by omega) M.so hlt hso_ne
        · unfold Model.sv; simp [show ¬ M.so < 4 by omega, hlt]
      rw [hv.out_eq _ (insBit_lt (n := 3) (by omega) false (by omega)),
        hv.out_eq _ (insBit_lt (n := 3) (by omega) true (by omega)),
        rowFun_tblFun (n := 4) th2Nat _ (insBit_lt (n := 3) (by omega) false (by omega)),
        rowFun_tblFun (n := 4) th2Nat _ (insBit_lt (n := 3) (by omega) true (by omega)),
        th2_restrict_false 0 (by omega) 1 (by omega),
        th2_restrict_true 0 (by omega) 1 (by omega)] at hbad
      revert hbad; decide
    obtain ⟨j1, hj1, hne1, hk1⟩ := hdrop1
    have hsub : ((Finset.range 5).filter fun j => elimKept 3 0 false M j = true) ⊆
        ((Finset.range 5).erase 0).erase j1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
      refine ⟨?_, ?_, hj.1⟩
      · rintro rfl; rw [hk1] at hj; cases hj.2
      · rintro rfl; rw [hkept0] at hj; cases hj.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne1, Finset.mem_range.2 hj1⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at hle
    have := hkill2 0 (by omega)
    omega
  have ha_lt : M.s1 0 < 4 := by have := hv.s1_le 0 (by omega); have := (hnf.noF 0 (by omega) hnp0).1; omega
  have hb_lt : M.s2 0 < 4 := by have := hv.s2_le 0 (by omega); have := (hnf.noF 0 (by omega) hnp0).2; omega
  have hord0 := hnf.ord 0 (by omega) hnp0
  have hop0_lt := hv.op_lt 0 (by omega)
  have hop0_ne2 : M.op 0 ≠ 2 := fun h => hnp0 (hnf.padOp 0 (by omega) h)
  have h2drop : ∀ p < 4, ∀ j1 j2, j1 < 5 → j2 < 5 → j1 ≠ j2 →
      elimKept 3 p false M j1 = false → elimKept 3 p false M j2 = false → False := by
    intro p hp j1 j2 h1 h2 hne hk1 hk2
    have hsub : ((Finset.range 5).filter fun j => elimKept 3 p false M j = true) ⊆
        ((Finset.range 5).erase j1).erase j2 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
      refine ⟨?_, ?_, hj.1⟩
      · rintro rfl; rw [hk2] at hj; cases hj.2
      · rintro rfl; rw [hk1] at hj; cases hj.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_range.2 h2⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 h1), Finset.card_range] at hle
    have := hkill2 p hp
    omega
  obtain ⟨r0, hr0_gt, hr0_lt, hr0_rd⟩ := hnf.used 0 (by omega) hnp0
  have hmp_p : ∀ p < 4, (elimState 3 p false M 0).2 p = Sum.inl false := by
    intro p _; simp [elimState, elimInit]
  have hdrop0 : elimKept 3 (M.s1 0) false M 0 = false := by
    simp only [elimKept, if_neg hop0_ne2, hmp_p _ ha_lt]
    split_ifs <;> rfl
  have hnot_and_not : M.op 0 = 0 ∨ M.op 0 = 3 → False := by
    intro ho
    have hconst0 : ∃ c, (elimState 3 (M.s1 0) false M 1).2 4 = Sum.inl c := by
      rcases ho with ho0 | ho3
      · refine ⟨false, ?_⟩
        simp [elimState, elimStep, elimInit, ho0]
      · refine ⟨true, ?_⟩
        simp [elimState, elimStep, elimInit, ho3]
    obtain ⟨c0, hc0⟩ := hconst0
    have hmp4 : (elimState 3 (M.s1 0) false M r0).2 4 = Sum.inl c0 := by
      rw [elimState_mp_stable 3 (M.s1 0) false M (by omega : 1 ≤ r0) (by omega), hc0]
    have hdropr : elimKept 3 (M.s1 0) false M r0 = false := by
      simp only [elimKept]
      split_ifs with h2 h3
      · rfl
      · rcases hr0_rd with hr | hr
        · rw [hr, hmp4]
        · rw [hv.not_eq r0 hr0_lt h3, hr, hmp4]
      · rcases hr0_rd with hr | hr
        · rw [hr, hmp4]
        · rw [hr, hmp4]; cases (elimState 3 (M.s1 0) false M r0).2 (M.s1 r0) <;> rfl
    exact h2drop (M.s1 0) ha_lt 0 r0 (by omega) hr0_lt (by omega) hdrop0 hdropr
  have hop0_1 : M.op 0 = 1 := by
    have h0 : M.op 0 ≠ 0 := fun h => hnot_and_not (Or.inl h)
    have h3 : M.op 0 ≠ 3 := fun h => hnot_and_not (Or.inr h)
    omega
  have hab_lt : M.s1 0 < M.s2 0 := by rcases hord0 with h | ⟨h, _⟩; exact h; omega
  have hno_other_a : ∀ j, 0 < j → j < 5 → M.s1 j ≠ M.s1 0 ∧ M.s2 j ≠ M.s1 0 := by
    intro j hj0 hj5
    have hmp : (elimState 3 (M.s1 0) false M j).2 (M.s1 0) = Sum.inl false := by
      rw [elimState_mp_stable 3 (M.s1 0) false M (Nat.zero_le j) (by omega), hmp_p _ ha_lt]
    constructor
    · intro h
      apply h2drop (M.s1 0) ha_lt 0 j (by omega) hj5 (by omega) hdrop0
      simp only [elimKept, h, hmp]
      split_ifs <;> rfl
    · intro h
      apply h2drop (M.s1 0) ha_lt 0 j (by omega) hj5 (by omega) hdrop0
      simp only [elimKept]
      split_ifs with h2 h3
      · rfl
      · rw [hv.not_eq j hj5 h3, h, hmp]
      · rw [h, hmp]; cases (elimState 3 (M.s1 0) false M j).2 (M.s1 j) <;> rfl
  have hr_pair_eq : ∀ j, 1 ≤ j → j ≤ 5 → ∀ w < 4 + j, w ≠ M.s1 0 →
      M.sv 4 j w (2 ^ M.s2 0) = M.sv 4 j w (2 ^ M.s1 0 + 2 ^ M.s2 0) := by
    intro j hj1 hj5
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro w hw hne
      by_cases hw4 : w = 4
      · subst hw4
        unfold Model.sv
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
          show 4 - 4 = 0 by omega,
          hv.w_eq 0 (by omega) _ (by have := hpow_lt ⟨M.s2 0, hb_lt⟩; exact this),
          hv.w_eq 0 (by omega) _ (by have := hpair_lt ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt; exact this),
          hop0_1]
        simp only [gfun, one_ne_zero, ↓reduceIte, Model.sv, if_pos ha_lt, if_pos hb_lt]
        have h1 : (2 ^ M.s2 0).testBit (M.s2 0) = true := by simp
        have h2 : (2 ^ M.s1 0 + 2 ^ M.s2 0).testBit (M.s2 0) = true := by
          have : ∀ a b : Fin 4, a < b → (2 ^ a.val + 2 ^ b.val).testBit b.val = true := by decide
          exact this ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt
        rw [h1, h2, Bool.or_true, Bool.or_true]
      · have hwlt4 : w < 4 := by omega
        simp only [Model.sv, if_pos hwlt4]
        have : ∀ a b c : Fin 4, a < b → c ≠ a →
            (2 ^ b.val).testBit c.val = (2 ^ a.val + 2 ^ b.val).testBit c.val := by decide
        exact this ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ ⟨w, hwlt4⟩ hab_lt (fun h => hne (congrArg Fin.val h))
    | succ j hj1 ih =>
      intro w hw hne
      by_cases hwe : w = 4 + j
      · subst hwe
        unfold Model.sv
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
          show 4 + j - 4 = j by omega,
          hv.w_eq j (by omega) _ (by have := hpow_lt ⟨M.s2 0, hb_lt⟩; exact this),
          hv.w_eq j (by omega) _ (by have := hpair_lt ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt; exact this)]
        have hns := hno_other_a j (by omega) (by omega)
        have hs1 : M.sv 4 j (M.s1 j) (2 ^ M.s2 0) = M.sv 4 j (M.s1 j) (2 ^ M.s1 0 + 2 ^ M.s2 0) := by
          by_cases hlt : M.s1 j < 4 + j
          · exact ih (by omega) _ hlt hns.1
          · unfold Model.sv; simp [show ¬ M.s1 j < 4 by omega, hlt]
        have hs2 : M.sv 4 j (M.s2 j) (2 ^ M.s2 0) = M.sv 4 j (M.s2 j) (2 ^ M.s1 0 + 2 ^ M.s2 0) := by
          by_cases hlt : M.s2 j < 4 + j
          · exact ih (by omega) _ hlt hns.2
          · unfold Model.sv; simp [show ¬ M.s2 j < 4 by omega, hlt]
        rw [hs1, hs2]
      · have hprev := ih (by omega) w (by omega) hne
        unfold Model.sv at hprev ⊢
        by_cases h1 : w < 4
        · simpa [h1] using hprev
        · simpa [h1, show w < 4 + j by omega, show w < 4 + (j + 1) by omega] using hprev
  have hso_ne : M.so ≠ M.s1 0 := by
    intro h
    have e := hv.out_eq (2 ^ M.s1 0) (hpow_lt ⟨M.s1 0, ha_lt⟩)
    rw [h, rowFun_tblFun th2Nat _ (hpow_lt ⟨M.s1 0, ha_lt⟩), th2_val_single ⟨M.s1 0, ha_lt⟩] at e
    simp [Model.sv, ha_lt] at e
  have heq : M.sv 4 5 M.so (2 ^ M.s2 0) = M.sv 4 5 M.so (2 ^ M.s1 0 + 2 ^ M.s2 0) := by
    by_cases hlt : M.so < 9
    · exact hr_pair_eq 5 (by omega) le_rfl M.so hlt hso_ne
    · unfold Model.sv; simp [show ¬ M.so < 4 by omega, hlt]
  rw [hv.out_eq _ (hpow_lt ⟨M.s2 0, hb_lt⟩),
    hv.out_eq _ (hpair_lt ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt),
    rowFun_tblFun th2Nat _ (hpow_lt ⟨M.s2 0, hb_lt⟩),
    rowFun_tblFun th2Nat _ (hpair_lt ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt),
    th2_val_single ⟨M.s2 0, hb_lt⟩,
    th2_val_pair ⟨M.s1 0, ha_lt⟩ ⟨M.s2 0, hb_lt⟩ hab_lt] at heq
  cases heq
where
  hpow_lt : ∀ i : Fin 4, 2 ^ i.val < 16 := by decide
  hpair_lt : ∀ i j : Fin 4, i < j → 2 ^ i.val + 2 ^ j.val < 16 := by decide

def redirCircuit (n s : ℕ) (M : Model) (j_drop target : ℕ) : List Gate × (ℕ → ℕ) :=
  (List.range s).foldl (fun st j =>
    let gs := st.1
    let mp := st.2
    if j = j_drop then
      (gs, Function.update mp (n + j) (mp target))
    else if M.op j = 2 then
      (gs ++ [⟨GateOp.and, []⟩], Function.update mp (n + j) (n + gs.length))
    else if M.op j = 3 then
      (gs ++ [⟨GateOp.not, [mp (M.s1 j)]⟩], Function.update mp (n + j) (n + gs.length))
    else if M.op j = 0 then
      (gs ++ [⟨GateOp.and, [mp (M.s1 j), mp (M.s2 j)]⟩], Function.update mp (n + j) (n + gs.length))
    else
      (gs ++ [⟨GateOp.or, [mp (M.s1 j), mp (M.s2 j)]⟩], Function.update mp (n + j) (n + gs.length)))
    ([], id)

theorem redir_shrink {s : ℕ} {M : Model} {g : ℕ → Bool}
    (hv : Valid 4 s g (fun r => r < 16) M) (hnf : NF 4 s M) (hnp : ¬ M.pad 4 0)
    {j_drop target : ℕ} (hjd : j_drop < s) (htlt : target < 4 + j_drop)
    (heqv : ∀ r < 16, M.sv 4 s (4 + j_drop) r = M.sv 4 s target r) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s - 1 ∧
      ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = g (tableIndex x) := by
  have hnp_all : ∀ j < s, ¬ M.pad 4 j := by
    intro j hj h
    have hdesc : ∀ d ≤ j, M.pad 4 (j - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih =>
        intro hd
        have h2 := hnf.pre (j - (d + 1)) (by omega)
        rw [show j - (d + 1) + 1 = j - d by omega] at h2
        exact h2 (ih (by omega))
    exact hnp (by simpa using hdesc j le_rfl)
  let step := fun (st : List Gate × (ℕ → ℕ)) (j : ℕ) =>
    let gs := st.1
    let mp := st.2
    if j = j_drop then
      (gs, Function.update mp (4 + j) (mp target))
    else if M.op j = 2 then
      (gs ++ [⟨GateOp.and, []⟩], Function.update mp (4 + j) (4 + gs.length))
    else if M.op j = 3 then
      (gs ++ [⟨GateOp.not, [mp (M.s1 j)]⟩], Function.update mp (4 + j) (4 + gs.length))
    else if M.op j = 0 then
      (gs ++ [⟨GateOp.and, [mp (M.s1 j), mp (M.s2 j)]⟩], Function.update mp (4 + j) (4 + gs.length))
    else
      (gs ++ [⟨GateOp.or, [mp (M.s1 j), mp (M.s2 j)]⟩], Function.update mp (4 + j) (4 + gs.length))
  let stAt : ℕ → List Gate × (ℕ → ℕ) := fun k => (List.range k).foldl step ([], id)
  have hst_succ : ∀ k, stAt (k + 1) = step (stAt k) k := by
    intro k; simp [stAt, List.range_succ, List.foldl_append]
  have hlen : ∀ k ≤ s, (stAt k).1.length = if j_drop < k then k - 1 else k := by
    intro k
    induction k with
    | zero => intro _; simp [stAt]
    | succ k ih =>
      intro hk
      rw [hst_succ]
      have hprev := ih (by omega)
      simp only [step]
      by_cases h1 : k = j_drop
      · subst h1; simp [hprev]
      · simp only [h1, ↓reduceIte]
        have hlt_iff : (j_drop < k + 1) ↔ (j_drop < k) := by omega
        by_cases h2 : j_drop < k
        · split_ifs <;> simp [hprev, hlt_iff, h2] <;> omega
        · split_ifs <;> simp [hprev, hlt_iff, h2] <;> omega
  have hft : ∀ k ≤ s, ∀ gate ∈ (stAt k).1,
      gate.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ gate.inputs.length ≤ 2 := by
    intro k
    induction k with
    | zero => intro _ gate h; simp [stAt] at h
    | succ k ih =>
      intro hk gate h
      rw [hst_succ] at h
      simp only [step] at h
      split_ifs at h
      · exact ih (by omega) gate h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl; exact ih (by omega) gate h; simp
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl; exact ih (by omega) gate h; simp
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl; exact ih (by omega) gate h; simp
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl; exact ih (by omega) gate h; simp
  have hmp_ne : ∀ k w, w ≠ 4 + k → (stAt (k + 1)).2 w = (stAt k).2 w := by
    intro k w hw
    rw [hst_succ]; simp only [step]; split_ifs <;> exact Function.update_of_ne hw _ _
  have hmp_lt : ∀ k ≤ s, ∀ w < 4 + k, (stAt k).2 w < 4 + (stAt k).1.length := by
    intro k
    induction k with
    | zero => intro _ w hw; simp [stAt]; omega
    | succ k ih =>
      intro hk w hw
      by_cases hwe : w = 4 + k
      · subst hwe
        rw [hst_succ]; simp only [step]
        split_ifs with he
        · simp only [Function.update_self]; exact ih (by omega) target (by omega)
        · simp
        · simp
        · simp
        · simp
      · rw [hmp_ne k w hwe]
        have hprev := ih (by omega) w (by omega)
        have hle : (stAt k).1.length ≤ (stAt (k + 1)).1.length := by
          rw [hlen k (by omega), hlen (k + 1) hk]; split_ifs <;> omega
        omega
  have hev_ind : ∀ k ≤ s, ∀ r < 16, ∀ w < 4 + k,
      (Circuit.wires ⟨(stAt k).1, 0⟩ (xr 4 r)).getD ((stAt k).2 w) false = M.sv 4 k w r := by
    intro k
    induction k with
    | zero =>
      intro _ r _ w hw
      have hxr4 : xr 4 r = [r.testBit 0, r.testBit 1, r.testBit 2, r.testBit 3] := by
        simp [xr, List.range_succ]
      simp only [stAt, List.range_zero, List.foldl_nil, id_eq, Circuit.wires, hxr4, Model.sv,
        if_pos hw]
      interval_cases w <;> simp
    | succ k ih =>
      intro hk r hr w hw
      have hgs_len : (Circuit.wires ⟨(stAt k).1, 0⟩ (xr 4 r)).length = 4 + (stAt k).1.length := by
        rw [wires_length]; simp [xr]
      by_cases hwe : w = 4 + k
      · subst hwe
        have hsv_k : M.sv 4 (k + 1) (4 + k) r =
            gfun (M.op k) (M.sv 4 k (M.s1 k) r) (M.sv 4 k (M.s2 k) r) := by
          unfold Model.sv
          rw [if_neg (by omega), if_pos (by omega), show 4 + k - 4 = k by omega]
          exact hv.w_eq k (by omega) r hr
        rw [hst_succ]; simp only [step]
        split_ifs with he ho2 ho3 ho0
        · subst he
          simp only [Function.update_self]
          rw [ih (by omega) r hr target htlt]
          have h1 : M.sv 4 s (4 + k) r = M.sv 4 (k + 1) (4 + k) r :=
            sv_eq_earlier (j := k + 1) (k := s) (by omega) (by omega)
          have h2 : M.sv 4 s target r = M.sv 4 k target r :=
            sv_eq_earlier (j := k) (k := s) (by omega) htlt
          rw [← h2, ← heqv r hr, h1]
        · simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq, hsv_k]
          simp [GateOp.eval, gfun, ho2]
        · have hs1lt : M.s1 k < 4 + k := by
            have := hv.s1_le k (by omega); have := (hnf.noF k (by omega) (hnp_all k (by omega))).1; omega
          simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq, hsv_k]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, gfun, ho3,
            if_neg (by omega : 3 ≠ 0), if_neg (by omega : 3 ≠ 1), ↓reduceIte]
          rw [ih (by omega) r hr (M.s1 k) hs1lt]
        · have hs1lt : M.s1 k < 4 + k := by
            have := hv.s1_le k (by omega); have := (hnf.noF k (by omega) (hnp_all k (by omega))).1; omega
          have hs2lt : M.s2 k < 4 + k := by
            have := hv.s2_le k (by omega); have := (hnf.noF k (by omega) (hnp_all k (by omega))).2; omega
          simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq, hsv_k]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
            Bool.and_true, gfun, ho0, ↓reduceIte]
          rw [ih (by omega) r hr (M.s1 k) hs1lt, ih (by omega) r hr (M.s2 k) hs2lt]
        · have hs1lt : M.s1 k < 4 + k := by
            have := hv.s1_le k (by omega); have := (hnf.noF k (by omega) (hnp_all k (by omega))).1; omega
          have hs2lt : M.s2 k < 4 + k := by
            have := hv.s2_le k (by omega); have := (hnf.noF k (by omega) (hnp_all k (by omega))).2; omega
          have ho1 : M.op k = 1 := by have := hv.op_lt k (by omega); omega
          simp only [Function.update_self]
          rw [← hgs_len, wires_snoc, getD_snoc_eq, hsv_k]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
            Bool.or_false, gfun, ho1, one_ne_zero, ↓reduceIte]
          rw [ih (by omega) r hr (M.s1 k) hs1lt, ih (by omega) r hr (M.s2 k) hs2lt]
      · rw [hmp_ne k w hwe]
        have hprev := ih (by omega) r hr w (by omega)
        have hlt := hmp_lt k (by omega) w (by omega)
        rw [← hgs_len] at hlt
        have hsv_eq : M.sv 4 (k + 1) w r = M.sv 4 k w r :=
          sv_eq_earlier (j := k) (k := k + 1) (by omega) (by omega)
        rw [hsv_eq, hst_succ]; simp only [step]
        split_ifs
        · exact hprev
        · rw [wires_snoc, getD_snoc_lt hlt]; exact hprev
        · rw [wires_snoc, getD_snoc_lt hlt]; exact hprev
        · rw [wires_snoc, getD_snoc_lt hlt]; exact hprev
        · rw [wires_snoc, getD_snoc_lt hlt]; exact hprev
  have hso_lt : M.so < 4 + s := by
    have h1 := hnf.out (by omega)
    rcases h1 with h | h
    · omega
    · exact absurd h (hnp_all (s - 1) (by omega))
  refine ⟨⟨(stAt s).1, (stAt s).2 M.so⟩, hft s le_rfl, ?_, ?_⟩
  · unfold Circuit.size; rw [hlen s le_rfl, if_pos hjd]
  · intro x
    rw [list_ofFn_eq_xr]
    have h := hev_ind s le_rfl (tableIndex x) (tableIndex_lt x) M.so hso_lt
    rw [hv.out_eq _ (tableIndex_lt x)] at h
    exact h

theorem th2_ge_7 : ∀ t : ℕ, HasCircuitSize 4 (tblFun 4 th2Nat) t → 7 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hle6 : C.gates.length ≤ 6 := by
    have : C.gates.length ≤ t := hsz
    omega
  have hv0 := valid_ofCirc 4 6 (rowFun 4 (tblFun 4 th2Nat)) (fun r => r < 16) C hC hle6
    (fun r _ => hev _)
  obtain ⟨M, hv, hnf, _⟩ := exists_nf2 ⟨_, hv0⟩
  have hpow_lt : ∀ i : Fin 4, 2 ^ i.val < 16 := by decide
  have hpair_lt : ∀ i j : Fin 4, i < j → 2 ^ i.val + 2 ^ j.val < 16 := by decide
  have hnp0 : ¬ M.pad 4 0 := by
    intro hp0
    have hkill : elimKept 3 0 false M 0 = false := by simp [elimKept, hp0.1]
    have hnp_contra : HasCircuitSize 4 (tblFun 4 th2Nat) 5 := by
      let fix := fun w => if w < 4 then w else w - 1
      let gs : List Gate := (List.range 5).map fun j =>
        let op := M.op (j + 1)
        if op = 2 then ⟨GateOp.and, []⟩
        else if op = 3 then ⟨GateOp.not, [fix (M.s1 (j + 1))]⟩
        else if op = 0 then ⟨GateOp.and, [fix (M.s1 (j + 1)), fix (M.s2 (j + 1))]⟩
        else ⟨GateOp.or, [fix (M.s1 (j + 1)), fix (M.s2 (j + 1))]⟩
      have hft_gs : FanInTwo ⟨gs, fix M.so⟩ := by
        intro g hg
        simp only [gs, List.mem_map, List.mem_range] at hg
        obtain ⟨j, _, rfl⟩ := hg
        split_ifs <;> simp
      have hlen_gs : gs.length = 5 := by simp [gs]
      have hno0 : ∀ j < 5, M.s1 (j + 1) ≠ 4 ∧ M.s2 (j + 1) ≠ 4 := fun j hj =>
        hnf.noPadRd (j + 1) (by omega) 0 (by omega) hp0
      have hso_ne4 : M.so ≠ 4 := by
        intro h
        have e := hv.out_eq 0 (by omega)
        rw [h] at e
        unfold Model.sv at e
        rw [if_neg (by omega), if_pos (by omega), show 4 - 4 = 0 by omega, hv.w_eq 0 (by omega) 0 (by omega),
          hp0.1, rowFun_tblFun th2Nat 0 (by omega)] at e
        simp [gfun, th2Nat] at e
      have hpref : ∀ k ≤ 5, ∀ r < 16, ∀ w < 4 + k,
          (Circuit.wires ⟨gs.take k, 0⟩ (xr 4 r)).getD w false =
            M.sv 4 (k + 1) (if w < 4 then w else w + 1) r := by
        intro k
        induction k with
        | zero =>
          intro _ r _ w hw
          have hxr4 : xr 4 r = [r.testBit 0, r.testBit 1, r.testBit 2, r.testBit 3] := by
            simp [xr, List.range_succ]
          simp only [List.take_zero, Circuit.wires, List.foldl_nil, hxr4, Model.sv, if_pos hw]
          interval_cases w <;> simp
        | succ k ih =>
          intro hk r hr w hw
          have htake : gs.take (k + 1) = gs.take k ++ [gs[k]'(by simp [gs]; omega)] :=
            List.take_succ_eq_append_getElem (by simp [gs]; omega)
          have hgs_len : (Circuit.wires ⟨gs.take k, 0⟩ (xr 4 r)).length = 4 + k := by
            rw [wires_length, List.length_take, hlen_gs, Nat.min_eq_left (by omega)]; simp [xr]
          have hgetk : gs[k]'(by simp [gs]; omega) =
              (let op := M.op (k + 1)
               if op = 2 then ⟨GateOp.and, []⟩
               else if op = 3 then ⟨GateOp.not, [fix (M.s1 (k + 1))]⟩
               else if op = 0 then ⟨GateOp.and, [fix (M.s1 (k + 1)), fix (M.s2 (k + 1))]⟩
               else ⟨GateOp.or, [fix (M.s1 (k + 1)), fix (M.s2 (k + 1))]⟩) := by
            simp [gs]
          by_cases hwe : w = 4 + k
          · subst hwe
            conv_lhs => rw [htake, wires_snoc, ← hgs_len, getD_snoc_eq, hgetk]
            conv_rhs =>
              rw [if_neg (by omega)]
              unfold Model.sv
              rw [if_neg (by omega), if_pos (by omega), show 4 + k + 1 - 4 = k + 1 by omega,
                hv.w_eq (k + 1) (by omega) r hr]
            have hrd : ∀ s_w, s_w ≤ 4 + (k + 1) → s_w ≠ 4 →
                (Circuit.wires ⟨gs.take k, 0⟩ (xr 4 r)).getD (fix s_w) false = M.sv 4 (k + 1) s_w r := by
              intro sw hle hne4
              by_cases h4 : sw < 4
              · have := ih (by omega) r hr sw (by omega)
                simpa [fix, h4] using this
              · by_cases hlt : sw < 4 + (k + 1)
                · have := ih (by omega) r hr (sw - 1) (by omega)
                  have hne4' : ¬ sw - 1 < 4 := by omega
                  have heq' : sw - 1 + 1 = sw := by omega
                  simpa [fix, h4, hne4', heq'] using this
                · have hge : 4 + k ≤ fix sw := by simp [fix, h4]; omega
                  rw [List.getD_eq_default _ _ (by rw [hgs_len]; exact hge)]
                  unfold Model.sv
                  simp [h4, hlt]
            have hn := hno0 k (by omega)
            have hs1 := hrd (M.s1 (k + 1)) (hv.s1_le (k + 1) (by omega)) hn.1
            have hs2 := hrd (M.s2 (k + 1)) (hv.s2_le (k + 1) (by omega)) hn.2
            have ho_lt := hv.op_lt (k + 1) (by omega)
            dsimp only
            split_ifs with ho2 ho3 ho0
            · simp [GateOp.eval, gfun, ho2]
            · simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, gfun, ho3,
                if_neg (by omega : 3 ≠ 0), if_neg (by omega : 3 ≠ 1), ↓reduceIte, hs1]
            · simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true, gfun, ho0, ↓reduceIte, hs1, hs2]
            · have ho1 : M.op (k + 1) = 1 := by omega
              simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                id_eq, Bool.or_false, gfun, ho1, one_ne_zero, ↓reduceIte, hs1, hs2]
          · rw [htake, wires_snoc, getD_snoc_lt (by rw [hgs_len]; omega), ih (by omega) r hr w (by omega)]
            by_cases h4 : w < 4
            · simp [Model.sv, h4]
            · simp only [if_neg h4]
              exact (sv_eq_earlier (j := k + 1) (k := k + 2) (by omega) (by omega)).symm
      refine ⟨⟨gs, fix M.so⟩, hft_gs, by simp [Circuit.size, hlen_gs], ?_⟩
      intro x
      rw [list_ofFn_eq_xr]
      have hgt : gs.take 5 = gs := List.take_of_length_le (by omega)
      by_cases hlt : M.so < 10
      · have hf_lt : fix M.so < 9 := by simp [fix]; split_ifs <;> omega
        have hp := hpref 5 le_rfl (tableIndex x) (tableIndex_lt x) (fix M.so) hf_lt
        rw [hgt] at hp
        have hback : (if fix M.so < 4 then fix M.so else fix M.so + 1) = M.so := by
          simp only [fix]; split_ifs <;> omega
        rw [hback, hv.out_eq _ (tableIndex_lt x), rowFun_tblFun th2Nat _ (tableIndex_lt x)] at hp
        exact hp
      · have hf_ge : 9 ≤ fix M.so := by simp [fix]; split_ifs <;> omega
        have he := hv.out_eq (tableIndex x) (tableIndex_lt x)
        unfold Model.sv at he
        rw [if_neg (by omega), if_neg hlt, rowFun_tblFun th2Nat _ (tableIndex_lt x)] at he
        unfold Circuit.eval
        change (Circuit.wires ⟨gs, 0⟩ (xr 4 (tableIndex x))).getD (fix M.so) false = _
        rw [List.getD_eq_default _ _ (by rw [wires_length, hlen_gs]; simp [xr]; omega), he]
        rfl
    have := th2_ge_6 5 hnp_contra
    omega
  have hnp_all : ∀ j < 6, ¬ M.pad 4 j := by
    intro j hj h
    have hdesc : ∀ d ≤ j, M.pad 4 (j - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih =>
        intro hd
        have h2 := hnf.pre (j - (d + 1)) (by omega)
        rw [show j - (d + 1) + 1 = j - d by omega] at h2
        exact h2 (ih (by omega))
    exact hnp0 (by simpa using hdesc j le_rfl)
  have hso9 : M.so = 9 := by
    rcases hnf.out (by omega) with h | h
    · exact h
    · exact absurd h (hnp_all 5 (by omega))
  have hs_lt : ∀ j < 6, M.s1 j < 4 + j ∧ M.s2 j < 4 + j := fun j hj => by
    have h1 := hv.s1_le j hj; have h2 := hv.s2_le j hj
    have h3 := hnf.noF j hj (hnp_all j hj); omega
  have hno_dup : ∀ j < 6, ∀ w < 4 + j, ¬ (∀ r < 16, M.sv 4 6 (4 + j) r = M.sv 4 6 w r) := by
    intro j hj w hw heqv
    obtain ⟨C', hC', hsz', hev'⟩ := redir_shrink hv hnf hnp0 hj hw heqv
    have hcs : HasCircuitSize 4 (tblFun 4 th2Nat) 5 := by
      refine ⟨C', hC', hsz', ?_⟩
      intro x
      rw [hev' x, rowFun_tblFun th2Nat _ (tableIndex_lt x)]
      rfl
    have := th2_ge_6 5 hcs
    omega
  have hmaj_elim : ∀ p < 4, 4 ≤ ((Finset.range 6).filter fun j => elimKept 3 p false M j = true).card := by
    intro p hp
    have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
        rowFun 4 (tblFun 4 th2Nat) (insBit p false r0) ≠
          rowFun 4 (tblFun 4 th2Nat) (insBit p false r1) := by
      refine ⟨0, 7, by omega, by omega, ?_⟩
      rw [rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
        rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
        th2_restrict_false p hp 0 (by omega), th2_restrict_false p hp 7 (by omega)]
      decide
    obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit hp hv hnc
    have hcs : HasCircuitSize 3 (tblFun 3 232) (elimState 3 p false M 6).1.length := by
      refine ⟨⟨(elimState 3 p false M 6).1, outW⟩, hft, le_rfl, ?_⟩
      intro x
      rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt hp false (tableIndex_lt x)),
        th2_restrict_false p hp _ (tableIndex_lt x)]
      rfl
    have h4 := maj3_ge_4 _ hcs
    rw [elimState_len] at h4
    exact h4
  have hno_3drop_false : ∀ p < 4, ∀ j1 j2 j3, j1 < 6 → j2 < 6 → j3 < 6 →
      j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      elimKept 3 p false M j1 = false → elimKept 3 p false M j2 = false →
      elimKept 3 p false M j3 = false → False := by
    intro p hp j1 j2 j3 h1 h2 h3 n12 n13 n23 k1 k2 k3
    have hsub : ((Finset.range 6).filter fun j => elimKept 3 p false M j = true) ⊆
        (((Finset.range 6).erase j1).erase j2).erase j3 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
      refine ⟨?_, ?_, ?_, hj.1⟩
      · rintro rfl; rw [k3] at hj; cases hj.2
      · rintro rfl; rw [k2] at hj; cases hj.2
      · rintro rfl; rw [k1] at hj; cases hj.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm n23, Finset.mem_erase.2 ⟨Ne.symm n13, Finset.mem_range.2 h3⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm n12, Finset.mem_range.2 h2⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 h1), Finset.card_range] at hle
    have := hmaj_elim p hp
    omega
  have hmp_p : ∀ p < 4, ∀ b, ∀ j ≤ 6, (elimState 3 p b M j).2 p = Sum.inl b := by
    intro p hp b j _
    rw [elimState_mp_stable 3 p b M (Nat.zero_le j) (by omega)]
    simp [elimState, elimInit]
  have hdrop_reads_const : ∀ p < 4, ∀ b, ∀ j < 6, ∀ c,
      (elimState 3 p b M j).2 (M.s1 j) = Sum.inl c ∨
      (M.op j ≠ 3 ∧ (elimState 3 p b M j).2 (M.s2 j) = Sum.inl c) →
      elimKept 3 p b M j = false := by
    intro p _ b j _ c h
    simp only [elimKept]
    split_ifs with h2 h3
    · rfl
    · rcases h with h1 | ⟨hne, _⟩
      · rw [h1]
      · exact absurd h3 hne
    · rcases h with h1 | ⟨_, h2'⟩
      · rw [h1]
      · rw [h2']; cases (elimState 3 p b M j).2 (M.s1 j) <;> rfl
  have hreads_drop : ∀ p < 4, ∀ b, ∀ j < 6, (M.s1 j = p ∨ M.s2 j = p) → elimKept 3 p b M j = false := by
    intro p hp b j hj hrd
    have hmp := hmp_p p hp b j (by omega)
    apply hdrop_reads_const p hp b j hj b
    rcases hrd with h1 | h2
    · exact Or.inl (h1 ▸ hmp)
    · by_cases ho3 : M.op j = 3
      · exact Or.inl (by rw [hv.not_eq j hj ho3, h2, hmp])
      · exact Or.inr ⟨ho3, h2 ▸ hmp⟩
  have hconst_kills_reader : ∀ p < 4, ∀ b, ∀ j < 5, ∀ c,
      (elimState 3 p b M (j + 1)).2 (4 + j) = Sum.inl c →
      ∃ r, j < r ∧ r < 6 ∧ (M.s1 r = 4 + j ∨ M.s2 r = 4 + j) ∧ elimKept 3 p b M r = false := by
    intro p hp b j hj c hc
    obtain ⟨r, hr1, hr2, hrd⟩ := hnf.used j (by omega) (hnp_all j (by omega))
    have hmpr : (elimState 3 p b M r).2 (4 + j) = Sum.inl c := by
      rw [elimState_mp_stable 3 p b M (by omega : j + 1 ≤ r) (by omega), hc]
    refine ⟨r, hr1, hr2, hrd, hdrop_reads_const p hp b r hr2 c ?_⟩
    rcases hrd with h1 | h2
    · exact Or.inl (h1 ▸ hmpr)
    · by_cases ho3 : M.op r = 3
      · exact Or.inl (by rw [hv.not_eq r hr2 ho3, h2, hmpr])
      · exact Or.inr ⟨ho3, h2 ▸ hmpr⟩
  have hconst_ne_out : ∀ p < 4, ∀ b, ∀ c, (elimState 3 p b M 6).2 9 ≠ Sum.inl c := by
    intro p hp b c heq
    have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
        rowFun 4 (tblFun 4 th2Nat) (insBit p b r0) ≠
          rowFun 4 (tblFun 4 th2Nat) (insBit p b r1) := by
      cases b
      · refine ⟨0, 7, by omega, by omega, ?_⟩
        rw [rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
          rowFun_tblFun th2Nat _ (insBit_lt hp false (by omega)),
          th2_restrict_false p hp 0 (by omega), th2_restrict_false p hp 7 (by omega)]
        decide
      · refine ⟨0, 7, by omega, by omega, ?_⟩
        rw [rowFun_tblFun th2Nat _ (insBit_lt hp true (by omega)),
          rowFun_tblFun th2Nat _ (insBit_lt hp true (by omega)),
          th2_restrict_true p hp 0 (by omega), th2_restrict_true p hp 7 (by omega)]
        decide
    obtain ⟨outW, hso, _, _⟩ := elim_to_circuit hp hv hnc
    rw [hso9, heq] at hso
    cases hso
  have hfan2_all_or : ∀ p < 4, ∀ j1 j2, j1 < 6 → j2 < 6 → j1 ≠ j2 →
      (M.s1 j1 = p ∨ M.s2 j1 = p) → (M.s1 j2 = p ∨ M.s2 j2 = p) →
      M.op j1 = 1 ∧ M.op j2 = 1 := by
    have h1side : ∀ p < 4, ∀ j1 j2, j1 < 6 → j2 < 6 → j1 ≠ j2 →
        (M.s1 j1 = p ∨ M.s2 j1 = p) → (M.s1 j2 = p ∨ M.s2 j2 = p) → M.op j1 = 1 := by
      intro p hp j1 j2 h1 h2 hne hr1 hr2
      have ho_ne2 : M.op j1 ≠ 2 := fun h => hnp_all j1 h1 (hnf.padOp j1 h1 h)
      have ho_lt := hv.op_lt j1 h1
      by_contra hne1
      have hconst1 : ∃ c, (elimState 3 p false M (j1 + 1)).2 (4 + j1) = Sum.inl c := by
        have hmp := hmp_p p hp false j1 (by omega)
        by_cases ho3 : M.op j1 = 3
        · have hs1 : M.s1 j1 = p := by rcases hr1 with h | h; exact h; rw [hv.not_eq j1 h1 ho3, h]
          refine ⟨true, ?_⟩
          simp [elimState, elimStep, ho3, hs1, hmp]
        · have ho0 : M.op j1 = 0 := by omega
          refine ⟨false, ?_⟩
          rcases hr1 with h | h
          · simp [elimState, elimStep, ho0, h, hmp]
          · simp only [elimState, elimStep, ho0, h, hmp, if_neg (by omega : 0 ≠ 2),
              if_neg (by omega : 0 ≠ 3), if_pos rfl]
            cases (elimState 3 p false M j1).2 (M.s1 j1) with
            | inl b => cases b <;> simp
            | inr _ => simp
      obtain ⟨c1, hc1⟩ := hconst1
      have hj1_lt5 : j1 < 5 := by
        by_contra hge
        have he5 : j1 = 5 := by omega
        subst he5
        exact hconst_ne_out p hp false c1 hc1
      obtain ⟨r, hr_gt, hr_lt, hrrd, hkr⟩ := hconst_kills_reader p hp false j1 hj1_lt5 c1 hc1
      have hk1 := hreads_drop p hp false j1 h1 hr1
      have hk2 := hreads_drop p hp false j2 h2 hr2
      by_cases hrj2 : r = j2
      · subst hrj2
        have hmp_p_r := hmp_p p hp false r (by omega)
        have hmp_j1_r : (elimState 3 p false M r).2 (4 + j1) = Sum.inl c1 := by
          rw [elimState_mp_stable 3 p false M (by omega : j1 + 1 ≤ r) (by omega), hc1]
        have hconst_r : ∃ cr, (elimState 3 p false M (r + 1)).2 (4 + r) = Sum.inl cr := by
          have hboth : ∃ ca cb, (elimState 3 p false M r).2 (M.s1 r) = Sum.inl ca ∧
              (elimState 3 p false M r).2 (M.s2 r) = Sum.inl cb := by
            rcases hr2 with a | a <;> rcases hrrd with b | b
            · omega
            · exact ⟨false, c1, a ▸ hmp_p_r, b ▸ hmp_j1_r⟩
            · exact ⟨c1, false, b ▸ hmp_j1_r, a ▸ hmp_p_r⟩
            · omega
          obtain ⟨ca, cb, hca, hcb⟩ := hboth
          simp only [elimState, elimStep]
          split_ifs
          · exact ⟨true, Function.update_self _ _ _⟩
          · rw [hca]; exact ⟨!ca, Function.update_self _ _ _⟩
          · rw [hca, hcb]; cases ca <;> cases cb <;> exact ⟨_, Function.update_self _ _ _⟩
          · rw [hca, hcb]; cases ca <;> cases cb <;> exact ⟨_, Function.update_self _ _ _⟩
        obtain ⟨cr, hcr⟩ := hconst_r
        have hr_lt5 : r < 5 := by
          by_contra hge
          have he5 : r = 5 := by omega
          subst he5
          exact hconst_ne_out p hp false cr hcr
        obtain ⟨r', hr'_gt, hr'_lt, _, hkr'⟩ := hconst_kills_reader p hp false r hr_lt5 cr hcr
        exact hno_3drop_false p hp j1 r r' h1 hr_lt hr'_lt (by omega) (by omega) (by omega) hk1 hk2 hkr'
      · exact hno_3drop_false p hp j1 j2 r h1 h2 hr_lt hne (by omega) (Ne.symm hrj2) hk1 hk2 hkr
    intro p hp j1 j2 h1 h2 hne hr1 hr2
    exact ⟨h1side p hp j1 j2 h1 h2 hne hr1 hr2, h1side p hp j2 j1 h2 h1 (Ne.symm hne) hr2 hr1⟩
  have ha_lt : M.s1 0 < 4 := (hs_lt 0 (by omega)).1
  have hb_lt : M.s2 0 < 4 := (hs_lt 0 (by omega)).2
  have hop0_lt := hv.op_lt 0 (by omega)
  have hop0_ne2 : M.op 0 ≠ 2 := fun h => hnp0 (hnf.padOp 0 (by omega) h)
  have hord0 := hnf.ord 0 (by omega) hnp0
  have hfan1_pair : ∀ (a b : ℕ), a < 4 → b < 4 → a < b →
      M.s1 0 = a → M.s2 0 = b →
      (∀ j, 0 < j → j < 6 → M.s1 j ≠ a ∧ M.s2 j ≠ a) →
      (M.op 0 = 1 ∨ (M.op 0 = 0 ∧ ∀ j, 0 < j → j < 6 → M.s1 j ≠ b ∧ M.s2 j ≠ b)) → False := by
    intro a b ha hb hab hs1 hs2 hnoa hcond
    rcases hcond with ho1 | ⟨ho0, hnob⟩
    · have hind : ∀ j, 1 ≤ j → j ≤ 6 → ∀ w < 4 + j, w ≠ a →
          M.sv 4 j w (2 ^ b) = M.sv 4 j w (2 ^ a + 2 ^ b) := by
        intro j hj1 hj6
        induction j, hj1 using Nat.le_induction with
        | base =>
          intro w hw hne
          by_cases hw4 : w = 4
          · subst hw4
            unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              show 4 - 4 = 0 by omega,
              hv.w_eq 0 (by omega) _ (hpow_lt ⟨b, hb⟩),
              hv.w_eq 0 (by omega) _ (hpair_lt ⟨a, ha⟩ ⟨b, hb⟩ hab), ho1, hs1, hs2]
            simp only [gfun, one_ne_zero, ↓reduceIte, Model.sv, if_pos ha, if_pos hb]
            have h1 : (2 ^ b).testBit b = true := by simp
            have h2 : (2 ^ a + 2 ^ b).testBit b = true := by
              have : ∀ x y : Fin 4, x < y → (2 ^ x.val + 2 ^ y.val).testBit y.val = true := by decide
              exact this ⟨a, ha⟩ ⟨b, hb⟩ hab
            rw [h1, h2, Bool.or_true, Bool.or_true]
          · have hwlt4 : w < 4 := by omega
            simp only [Model.sv, if_pos hwlt4]
            have : ∀ x y z : Fin 4, x < y → z ≠ x →
                (2 ^ y.val).testBit z.val = (2 ^ x.val + 2 ^ y.val).testBit z.val := by decide
            exact this ⟨a, ha⟩ ⟨b, hb⟩ ⟨w, hwlt4⟩ hab (fun h => hne (congrArg Fin.val h))
        | succ j hj1 ih =>
          intro w hw hne
          by_cases hwe : w = 4 + j
          · subst hwe
            unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              show 4 + j - 4 = j by omega,
              hv.w_eq j (by omega) _ (hpow_lt ⟨b, hb⟩),
              hv.w_eq j (by omega) _ (hpair_lt ⟨a, ha⟩ ⟨b, hb⟩ hab)]
            have hns := hnoa j (by omega) (by omega)
            rw [ih (by omega) _ (hs_lt j (by omega)).1 hns.1,
              ih (by omega) _ (hs_lt j (by omega)).2 hns.2]
          · have hprev := ih (by omega) w (by omega) hne
            unfold Model.sv at hprev ⊢
            by_cases h1 : w < 4
            · simpa [h1] using hprev
            · simpa [h1, show w < 4 + j by omega, show w < 4 + (j + 1) by omega] using hprev
      have heq := hind 6 (by omega) le_rfl 9 (by omega) (by omega)
      rw [← hso9, hv.out_eq _ (hpow_lt ⟨b, hb⟩), hv.out_eq _ (hpair_lt ⟨a, ha⟩ ⟨b, hb⟩ hab),
        rowFun_tblFun th2Nat _ (hpow_lt ⟨b, hb⟩), rowFun_tblFun th2Nat _ (hpair_lt ⟨a, ha⟩ ⟨b, hb⟩ hab),
        th2_val_single ⟨b, hb⟩, th2_val_pair ⟨a, ha⟩ ⟨b, hb⟩ hab] at heq
      cases heq
    · obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 4, c.val ≠ a ∧ c.val ≠ b := by
        have : ∀ x y : Fin 4, ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by decide
        obtain ⟨z, h1, h2⟩ := this ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨z, fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e)⟩
      have hpair_ac : 2 ^ a + 2 ^ c.val < 16 := by
        have : ∀ x y : Fin 4, x ≠ y → 2 ^ x.val + 2 ^ y.val < 16 := by decide
        exact this ⟨a, ha⟩ c (fun h => hca (congrArg Fin.val h).symm)
      have hind : ∀ j, 1 ≤ j → j ≤ 6 → ∀ w < 4 + j, w ≠ a → w ≠ b →
          M.sv 4 j w (2 ^ c.val) = M.sv 4 j w (2 ^ a + 2 ^ c.val) := by
        intro j hj1 hj6
        induction j, hj1 using Nat.le_induction with
        | base =>
          intro w hw hna hnb
          by_cases hw4 : w = 4
          · subst hw4
            unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              show 4 - 4 = 0 by omega,
              hv.w_eq 0 (by omega) _ (hpow_lt c),
              hv.w_eq 0 (by omega) _ hpair_ac, hs1, hs2, ho0]
            simp only [gfun, ↓reduceIte, Model.sv, if_pos ha, if_pos hb]
            have h1 : (2 ^ c.val).testBit b = false := by
              have : ∀ x y : Fin 4, x ≠ y → (2 ^ x.val).testBit y.val = false := by decide
              exact this c ⟨b, hb⟩ (fun h => hcb (congrArg Fin.val h))
            have h2 : (2 ^ a + 2 ^ c.val).testBit b = false := by
              have : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → (2 ^ x.val + 2 ^ y.val).testBit z.val = false := by decide
              exact this ⟨a, ha⟩ c ⟨b, hb⟩
                (fun h => hca (congrArg Fin.val h).symm)
                (fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hab))
                (fun h => hcb (congrArg Fin.val h))
            rw [h1, h2, Bool.and_false, Bool.and_false]
          · have hwlt4 : w < 4 := by omega
            simp only [Model.sv, if_pos hwlt4]
            have : ∀ x y z : Fin 4, x ≠ y → z ≠ x →
                (2 ^ y.val).testBit z.val = (2 ^ x.val + 2 ^ y.val).testBit z.val := by decide
            exact this ⟨a, ha⟩ c ⟨w, hwlt4⟩ (fun h => hca (congrArg Fin.val h).symm)
              (fun h => hna (congrArg Fin.val h))
        | succ j hj1 ih =>
          intro w hw hna hnb
          by_cases hwe : w = 4 + j
          · subst hwe
            unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
              show 4 + j - 4 = j by omega,
              hv.w_eq j (by omega) _ (hpow_lt c),
              hv.w_eq j (by omega) _ hpair_ac]
            have hnsa := hnoa j (by omega) (by omega)
            have hnsb := hnob j (by omega) (by omega)
            rw [ih (by omega) _ (hs_lt j (by omega)).1 hnsa.1 hnsb.1,
              ih (by omega) _ (hs_lt j (by omega)).2 hnsa.2 hnsb.2]
          · have hprev := ih (by omega) w (by omega) hna hnb
            unfold Model.sv at hprev ⊢
            by_cases h1 : w < 4
            · simpa [h1] using hprev
            · simpa [h1, show w < 4 + j by omega, show w < 4 + (j + 1) by omega] using hprev
      have heq := hind 6 (by omega) le_rfl 9 (by omega) (by omega) (by omega)
      have hth_ac : th2Nat.testBit (2 ^ a + 2 ^ c.val) = true := by
        rcases lt_or_gt_of_ne (Ne.symm hca) with h | h
        · exact th2_val_pair ⟨a, ha⟩ c h
        · rw [Nat.add_comm]; exact th2_val_pair c ⟨a, ha⟩ h
      rw [← hso9, hv.out_eq _ (hpow_lt c), hv.out_eq _ hpair_ac,
        rowFun_tblFun th2Nat _ (hpow_lt c), rowFun_tblFun th2Nat _ hpair_ac,
        th2_val_single c, hth_ac] at heq
      cases heq
  by_cases ho0 : M.op 0 = 0
  · have hab : M.s1 0 < M.s2 0 := by rcases hord0 with h | ⟨h, _⟩; exact h; omega
    have hnoa : ∀ j, 0 < j → j < 6 → M.s1 j ≠ M.s1 0 ∧ M.s2 j ≠ M.s1 0 := by
      intro j hj0 hj6
      constructor <;> intro h
      · have := (hfan2_all_or (M.s1 0) ha_lt 0 j (by omega) hj6 (by omega) (Or.inl rfl) (Or.inl h)).1; omega
      · have := (hfan2_all_or (M.s1 0) ha_lt 0 j (by omega) hj6 (by omega) (Or.inl rfl) (Or.inr h)).1; omega
    have hnob : ∀ j, 0 < j → j < 6 → M.s1 j ≠ M.s2 0 ∧ M.s2 j ≠ M.s2 0 := by
      intro j hj0 hj6
      constructor <;> intro h
      · have := (hfan2_all_or (M.s2 0) hb_lt 0 j (by omega) hj6 (by omega) (Or.inr rfl) (Or.inl h)).1; omega
      · have := (hfan2_all_or (M.s2 0) hb_lt 0 j (by omega) hj6 (by omega) (Or.inr rfl) (Or.inr h)).1; omega
    exact hfan1_pair (M.s1 0) (M.s2 0) ha_lt hb_lt hab rfl rfl hnoa (Or.inr ⟨ho0, hnob⟩)
  · by_cases ho3 : M.op 0 = 3
    · let a := M.s1 0
      have ha : a < 4 := ha_lt
      have hnoa : ∀ j, 0 < j → j < 6 → M.s1 j ≠ a ∧ M.s2 j ≠ a := by
        intro j hj0 hj6
        constructor <;> intro h
        · have := (hfan2_all_or a ha 0 j (by omega) hj6 (by omega) (Or.inl rfl) (Or.inl h)).1; omega
        · have := (hfan2_all_or a ha 0 j (by omega) hj6 (by omega) (Or.inl rfl) (Or.inr h)).1; omega
      have hc0 : (elimState 3 a false M 1).2 4 = Sum.inl true := by
        have ha0 : M.s1 0 = a := rfl
        simp [elimState, elimStep, elimInit, ho3, ha0]
      have hk0 := hreads_drop a ha false 0 (by omega) (Or.inl rfl)
      obtain ⟨r, hr1, hr6, hrrd, hkr⟩ := hconst_kills_reader a ha false 0 (by omega) true hc0
      have huniq_r : ∀ r', 0 < r' → r' < 6 → (M.s1 r' = 4 ∨ M.s2 r' = 4) → r' = r := by
        intro r' h1 h6 hrd'
        by_contra hne
        have hmpr' : (elimState 3 a false M r').2 4 = Sum.inl true := by
          rw [elimState_mp_stable 3 a false M (by omega : 1 ≤ r') (by omega), hc0]
        have hkr' : elimKept 3 a false M r' = false := by
          apply hdrop_reads_const a ha false r' h6 true
          rcases hrd' with h | h
          · exact Or.inl (h ▸ hmpr')
          · by_cases h3' : M.op r' = 3
            · exact Or.inl (by rw [hv.not_eq r' h6 h3', h, hmpr'])
            · exact Or.inr ⟨h3', h ▸ hmpr'⟩
        exact hno_3drop_false a ha 0 r r' (by omega) hr6 h6 (by omega) (by omega) (Ne.symm hne) hk0 hkr hkr'
      have hor_ne3 : M.op r ≠ 3 := fun h => hnf.notNot r hr6 0 hr1 h ho3 (by
        rcases hrrd with h1 | h2; exact h1; rw [hv.not_eq r hr6 h, h2])
      have hor_ne2 : M.op r ≠ 2 := fun h => hnp_all r hr6 (hnf.padOp r hr6 h)
      have hor_0 : M.op r = 0 := by
        by_contra hne0
        have hor1 : M.op r = 1 := by have := hv.op_lt r hr6; omega
        have hmpr : (elimState 3 a false M r).2 4 = Sum.inl true := by
          rw [elimState_mp_stable 3 a false M (by omega : 1 ≤ r) (by omega), hc0]
        have hcr : (elimState 3 a false M (r + 1)).2 (4 + r) = Sum.inl true := by
          rcases hrrd with h | h
          · simp [elimState, elimStep, hor1, h, hmpr]
          · simp only [elimState, elimStep, hor1, h, hmpr, if_neg (by omega : 1 ≠ 2),
              if_neg (by omega : 1 ≠ 3), if_neg (by omega : 1 ≠ 0)]
            cases (elimState 3 a false M r).2 (M.s1 r) with
            | inl c => cases c <;> simp
            | inr _ => simp
        have hr_lt5 : r < 5 := by
          by_contra hge
          have he5 : r = 5 := by omega
          subst he5; exact hconst_ne_out a ha false true hcr
        obtain ⟨r2, hr2_gt, hr2_lt, _, hkr2⟩ := hconst_kills_reader a ha false r hr_lt5 true hcr
        exact hno_3drop_false a ha 0 r r2 (by omega) hr6 hr2_lt (by omega) (by omega) (by omega) hk0 hkr hkr2
      have hhas_not : ∃ k, 0 < k ∧ k < 6 ∧ M.op k = 3 := by
        by_contra hnone
        push_neg at hnone
        obtain ⟨b, hb⟩ : ∃ b : Fin 4, b.val ≠ a := by
          have : ∀ x : Fin 4, ∃ y : Fin 4, y ≠ x := by decide
          obtain ⟨y, hy⟩ := this ⟨a, ha⟩
          exact ⟨y, fun e => hy (Fin.ext e)⟩
        have hpair_ab : 2 ^ a + 2 ^ b.val < 16 := by
          have : ∀ x y : Fin 4, x ≠ y → 2 ^ x.val + 2 ^ y.val < 16 := by decide
          exact this ⟨a, ha⟩ b (fun h => hb (congrArg Fin.val h).symm)
        have hanti : ∀ j, 1 ≤ j → j ≤ 6 → ∀ w < 4 + j, w ≠ a →
            M.sv 4 j w (2 ^ a + 2 ^ b.val) = true → M.sv 4 j w (2 ^ b.val) = true := by
          intro j hj1 hj6
          induction j, hj1 using Nat.le_induction with
          | base =>
            intro w hw hne hval
            by_cases hw4 : w = 4
            · subst hw4
              unfold Model.sv at hval ⊢
              have ha0 : M.s1 0 = a := rfl
              rw [if_neg (by omega), if_pos (by omega), show 4 - 4 = 0 by omega,
                hv.w_eq 0 (by omega) _ hpair_ab, ho3, ha0] at hval
              rw [if_neg (by omega), if_pos (by omega), show 4 - 4 = 0 by omega,
                hv.w_eq 0 (by omega) _ (hpow_lt b), ho3, ha0]
              simp only [gfun, if_neg (by omega : 3 ≠ 0), if_neg (by omega : 3 ≠ 1),
                Model.sv, if_pos ha, Bool.not_eq_true'] at hval ⊢
              have h1 : (2 ^ a + 2 ^ b.val).testBit a = true := by
                have : ∀ x y : Fin 4, x ≠ y → (2 ^ x.val + 2 ^ y.val).testBit x.val = true := by decide
                exact this ⟨a, ha⟩ b (fun h => hb (congrArg Fin.val h).symm)
              rw [h1] at hval; cases hval
            · have hwlt4 : w < 4 := by omega
              simp only [Model.sv, if_pos hwlt4] at hval ⊢
              have : ∀ x y z : Fin 4, x ≠ y → z ≠ x →
                  (2 ^ x.val + 2 ^ y.val).testBit z.val = (2 ^ y.val).testBit z.val := by decide
              rw [← this ⟨a, ha⟩ b ⟨w, hwlt4⟩ (fun h => hb (congrArg Fin.val h).symm)
                (fun h => hne (congrArg Fin.val h))]
              exact hval
          | succ j hj1 ih =>
            intro w hw hne hval
            by_cases hwe : w = 4 + j
            · subst hwe
              unfold Model.sv at hval ⊢
              rw [if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega,
                hv.w_eq j (by omega) _ hpair_ab] at hval
              rw [if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega,
                hv.w_eq j (by omega) _ (hpow_lt b)]
              have hns := hnoa j (by omega) (by omega)
              have hjne3 := hnone j (by omega) (by omega)
              have hjne2 : M.op j ≠ 2 := fun h => hnp_all j (by omega) (hnf.padOp j (by omega) h)
              have hjlt := hv.op_lt j (by omega)
              by_cases hj0 : M.op j = 0
              · simp only [gfun, hj0, ↓reduceIte, Bool.and_eq_true] at hval ⊢
                exact ⟨ih (by omega) _ (hs_lt j (by omega)).1 hns.1 hval.1,
                  ih (by omega) _ (hs_lt j (by omega)).2 hns.2 hval.2⟩
              · have hj1' : M.op j = 1 := by omega
                simp only [gfun, hj1', one_ne_zero, ↓reduceIte, Bool.or_eq_true] at hval ⊢
                rcases hval with h1 | h2
                · exact Or.inl (ih (by omega) _ (hs_lt j (by omega)).1 hns.1 h1)
                · exact Or.inr (ih (by omega) _ (hs_lt j (by omega)).2 hns.2 h2)
            · have hprev := ih (by omega) w (by omega) hne
              unfold Model.sv at hprev hval ⊢
              by_cases h1 : w < 4
              · simp only [h1, ↓reduceIte] at hprev hval ⊢; exact hprev hval
              · simp only [h1, show w < 4 + j by omega, show w < 4 + (j + 1) by omega, ↓reduceIte] at hprev hval ⊢
                exact hprev hval
        have hth_ab : th2Nat.testBit (2 ^ a + 2 ^ b.val) = true := by
          rcases lt_or_gt_of_ne (Ne.symm hb) with h | h
          · exact th2_val_pair ⟨a, ha⟩ b h
          · rw [Nat.add_comm]; exact th2_val_pair b ⟨a, ha⟩ h
        have h1 : M.sv 4 6 9 (2 ^ a + 2 ^ b.val) = true := by
          rw [← hso9, hv.out_eq _ hpair_ab, rowFun_tblFun th2Nat _ hpair_ab, hth_ab]
        have h2 := hanti 6 (by omega) le_rfl 9 (by omega) (by omega) h1
        rw [← hso9, hv.out_eq _ (hpow_lt b), rowFun_tblFun th2Nat _ (hpow_lt b), th2_val_single b] at h2
        cases h2
      obtain ⟨kn, hkn1, hkn6, hkn3⟩ := hhas_not
      have hkn_ne_r : kn ≠ r := fun e => by rw [e, hor_0] at hkn3; omega
      have hkn_kept : elimKept 3 a false M kn = true := by
        by_contra hnk
        exact hno_3drop_false a ha 0 r kn (by omega) hr6 hkn6 (by omega) (by omega) (Ne.symm hkn_ne_r)
          hk0 hkr (Bool.eq_false_iff.2 hnk)
      have hhas_not_gs : ∃ g ∈ (elimState 3 a false M 6).1, g.op = GateOp.not := by
        have hstep_mem : ∀ k ≤ 6, kn < k → ∃ g ∈ (elimState 3 a false M k).1, g.op = GateOp.not := by
          intro k
          induction k with
          | zero => intro _ h; omega
          | succ k ih =>
            intro hk hknlt
            by_cases he : k = kn
            · subst he
              simp only [elimState, elimStep, hkn3, if_neg (by omega : 3 ≠ 2), if_pos rfl]
              simp only [elimKept, hkn3, if_neg (by omega : 3 ≠ 2), if_pos rfl] at hkn_kept
              cases hm : (elimState 3 a false M k).2 (M.s1 k) with
              | inl _ => rw [hm] at hkn_kept; cases hkn_kept
              | inr x => exact ⟨⟨GateOp.not, [x]⟩, by simp, rfl⟩
            · obtain ⟨g, hg, hgo⟩ := ih (by omega) (by omega)
              refine ⟨g, ?_, hgo⟩
              simp only [elimState, elimStep]
              split_ifs
              · exact hg
              · cases (elimState 3 a false M k).2 (M.s1 k) <;> simp [hg]
              · cases h1 : (elimState 3 a false M k).2 (M.s1 k) <;>
                  cases h2 : (elimState 3 a false M k).2 (M.s2 k)
                · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                · rename_i c1 _; cases c1 <;> exact hg
                · rename_i _ c2; cases c2 <;> exact hg
                · simp [hg]
              · cases h1 : (elimState 3 a false M k).2 (M.s1 k) <;>
                  cases h2 : (elimState 3 a false M k).2 (M.s2 k)
                · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                · rename_i c1 _; cases c1 <;> exact hg
                · rename_i _ c2; cases c2 <;> exact hg
                · simp [hg]
        exact hstep_mem 6 le_rfl hkn6
      have hlen4 : (elimState 3 a false M 6).1.length ≤ 4 := by
        rw [elimState_len]
        have hsub : ((Finset.range 6).filter fun j => elimKept 3 a false M j = true) ⊆
            ((Finset.range 6).erase 0).erase r := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
          refine ⟨?_, ?_, hj.1⟩
          · rintro rfl; rw [hkr] at hj; cases hj.2
          · rintro rfl; rw [hk0] at hj; cases hj.2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hr6⟩),
          Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at hle
        exact hle
      have hbc3 : binCount (elimState 3 a false M 6).1 ≤ 3 := by
        obtain ⟨gn, hgn, hgno⟩ := hhas_not_gs
        have hne : (elimState 3 a false M 6).1.filter isBinGate ≠ (elimState 3 a false M 6).1 := by
          intro heq
          have hmem : gn ∈ (elimState 3 a false M 6).1.filter isBinGate := heq.symm ▸ hgn
          have hbin := (List.mem_filter.1 hmem).2
          simp [isBinGate, hgno] at hbin
        have hlt_len : ((elimState 3 a false M 6).1.filter isBinGate).length <
            (elimState 3 a false M 6).1.length :=
          lt_of_le_of_ne (List.length_filter_le _ _) (fun hl => hne (List.filter_sublist.eq_of_length hl))
        unfold binCount
        omega
      have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
          rowFun 4 (tblFun 4 th2Nat) (insBit a false r0) ≠
            rowFun 4 (tblFun 4 th2Nat) (insBit a false r1) := by
        refine ⟨0, 7, by omega, by omega, ?_⟩
        rw [rowFun_tblFun th2Nat _ (insBit_lt ha false (by omega)),
          rowFun_tblFun th2Nat _ (insBit_lt ha false (by omega)),
          th2_restrict_false a ha 0 (by omega), th2_restrict_false a ha 7 (by omega)]
        decide
      obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit ha hv hnc
      exact maj3_no_3bin ⟨(elimState 3 a false M 6).1, outW⟩ hft hbc3 (fun x => by
        rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt ha false (tableIndex_lt x)),
          th2_restrict_false a ha _ (tableIndex_lt x)]
        rfl)
    · have ho1 : M.op 0 = 1 := by omega
      have hab : M.s1 0 < M.s2 0 := by rcases hord0 with h | ⟨h, _⟩; exact h; omega
      let a := M.s1 0
      let b := M.s2 0
      have ha : a < 4 := ha_lt
      have hb : b < 4 := hb_lt
      have hex_p : ∃ gp, 0 < gp ∧ gp < 6 ∧ (M.s1 gp = a ∨ M.s2 gp = a) := by
        by_contra hnone
        push_neg at hnone
        exact hfan1_pair a b ha hb hab rfl rfl hnone (Or.inl ho1)
      obtain ⟨gp, hgp0, hgp6, hgprd⟩ := hex_p
      have hgp_op : M.op gp = 1 :=
        (hfan2_all_or a ha 0 gp (by omega) hgp6 (by omega) (Or.inl rfl) hgprd).2
      have hgp_no4 : M.s1 gp ≠ 4 ∧ M.s2 gp ≠ 4 := by
        have hnot4 : (M.s1 gp = a ∧ M.s2 gp = 4) ∨ (M.s1 gp = 4 ∧ M.s2 gp = a) → False := by
          intro hpair
          apply hno_dup gp hgp6 4 (by omega)
          intro r hr
          rw [sv_eq_earlier (j := gp + 1) (by omega) (by omega)]
          conv_lhs => unfold Model.sv
          rw [if_neg (by omega), if_pos (by omega), show 4 + gp - 4 = gp by omega,
            hv.w_eq gp hgp6 r hr, hgp_op]
          simp only [gfun, one_ne_zero, ↓reduceIte]
          rw [← sv_eq_earlier (j := gp) (k := 6) (by omega) (hs_lt gp hgp6).1,
            ← sv_eq_earlier (j := gp) (k := 6) (by omega) (hs_lt gp hgp6).2]
          have h4val : M.sv 4 6 4 r = (M.sv 4 6 a r || M.sv 4 6 b r) := by
            rw [sv_eq_earlier (j := 1) (by omega) (by omega)]
            conv_lhs => unfold Model.sv
            rw [if_neg (by omega), if_pos (by omega), show 4 - 4 = 0 by omega,
              hv.w_eq 0 (by omega) r hr, ho1]
            simp only [gfun, one_ne_zero, ↓reduceIte]
            rw [← sv_eq_earlier (j := 0) (k := 6) (by omega) ha,
              ← sv_eq_earlier (j := 0) (k := 6) (by omega) hb]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, h4val]; cases M.sv 4 6 a r <;> cases M.sv 4 6 b r <;> rfl
          · rw [h1, h2, h4val]; cases M.sv 4 6 a r <;> cases M.sv 4 6 b r <;> rfl
        rcases hgprd with h1 | h2
        · constructor
          · omega
          · intro h4; exact hnot4 (Or.inl ⟨h1, h4⟩)
        · constructor
          · intro h4; exact hnot4 (Or.inr ⟨h4, h2⟩)
          · omega
      have hc0_t : (elimState 3 a true M 1).2 4 = Sum.inl true := by
        have ha0 : M.s1 0 = a := rfl
        simp [elimState, elimStep, elimInit, ho1, ha0]
      have hcp_t : (elimState 3 a true M (gp + 1)).2 (4 + gp) = Sum.inl true := by
        have hmp := hmp_p a ha true gp (by omega)
        rcases hgprd with h | h
        · simp [elimState, elimStep, hgp_op, h, hmp]
        · simp only [elimState, elimStep, hgp_op, h, hmp, if_neg (by omega : 1 ≠ 2),
            if_neg (by omega : 1 ≠ 3), if_neg (by omega : 1 ≠ 0)]
          cases (elimState 3 a true M gp).2 (M.s1 gp) with
          | inl c => cases c <;> simp
          | inr _ => simp
      have hno_not_any : ∀ kn < 6, M.op kn ≠ 3 := by
        intro kn hkn6 hkn3
        have hkn_ne0 : kn ≠ 0 := fun e => by rw [e, ho1] at hkn3; omega
        have hkn_negp : kn ≠ gp := fun e => by rw [e, hgp_op] at hkn3; omega
        have hk0_f := hreads_drop a ha false 0 (by omega) (Or.inl rfl)
        have hkp_f := hreads_drop a ha false gp hgp6 hgprd
        have hkn_kept : elimKept 3 a false M kn = true := by
          by_contra hnk
          exact hno_3drop_false a ha 0 gp kn (by omega) hgp6 hkn6 (by omega) (Ne.symm hkn_ne0)
            (Ne.symm hkn_negp) hk0_f hkp_f (Bool.eq_false_iff.2 hnk)
        have hhas_not_gs : ∃ g ∈ (elimState 3 a false M 6).1, g.op = GateOp.not := by
          have hstep_mem : ∀ k ≤ 6, kn < k → ∃ g ∈ (elimState 3 a false M k).1, g.op = GateOp.not := by
            intro k
            induction k with
            | zero => intro _ h; omega
            | succ k ih =>
              intro hk hknlt
              by_cases he : k = kn
              · subst he
                simp only [elimState, elimStep, hkn3, if_neg (by omega : 3 ≠ 2), ↓reduceIte]
                simp only [elimKept, hkn3, if_neg (by omega : 3 ≠ 2), ↓reduceIte] at hkn_kept
                cases hm : (elimState 3 a false M k).2 (M.s1 k) with
                | inl _ => rw [hm] at hkn_kept; cases hkn_kept
                | inr x => exact ⟨⟨GateOp.not, [x]⟩, by simp, rfl⟩
              · obtain ⟨g, hg, hgo⟩ := ih (by omega) (by omega)
                refine ⟨g, ?_, hgo⟩
                simp only [elimState, elimStep]
                split_ifs
                · exact hg
                · cases (elimState 3 a false M k).2 (M.s1 k) <;> simp [hg]
                · cases h1 : (elimState 3 a false M k).2 (M.s1 k) <;>
                    cases h2 : (elimState 3 a false M k).2 (M.s2 k)
                  · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                  · rename_i c1 _; cases c1 <;> exact hg
                  · rename_i _ c2; cases c2 <;> exact hg
                  · simp [hg]
                · cases h1 : (elimState 3 a false M k).2 (M.s1 k) <;>
                    cases h2 : (elimState 3 a false M k).2 (M.s2 k)
                  · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                  · rename_i c1 _; cases c1 <;> exact hg
                  · rename_i _ c2; cases c2 <;> exact hg
                  · simp [hg]
          exact hstep_mem 6 le_rfl hkn6
        have hlen4 : (elimState 3 a false M 6).1.length ≤ 4 := by
          rw [elimState_len]
          have hsub : ((Finset.range 6).filter fun j => elimKept 3 a false M j = true) ⊆
              ((Finset.range 6).erase 0).erase gp := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hj ⊢
            refine ⟨?_, ?_, hj.1⟩
            · rintro rfl; rw [hkp_f] at hj; cases hj.2
            · rintro rfl; rw [hk0_f] at hj; cases hj.2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hgp6⟩),
            Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at hle
          exact hle
        have hbc3 : binCount (elimState 3 a false M 6).1 ≤ 3 := by
          obtain ⟨gn, hgn, hgno⟩ := hhas_not_gs
          have hne : (elimState 3 a false M 6).1.filter isBinGate ≠ (elimState 3 a false M 6).1 := by
            intro heq
            have hmem : gn ∈ (elimState 3 a false M 6).1.filter isBinGate := heq.symm ▸ hgn
            have hbin := (List.mem_filter.1 hmem).2
            simp [isBinGate, hgno] at hbin
          have hlt_len : ((elimState 3 a false M 6).1.filter isBinGate).length <
              (elimState 3 a false M 6).1.length :=
            lt_of_le_of_ne (List.length_filter_le _ _) (fun hl => hne (List.filter_sublist.eq_of_length hl))
          unfold binCount
          omega
        have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
            rowFun 4 (tblFun 4 th2Nat) (insBit a false r0) ≠
              rowFun 4 (tblFun 4 th2Nat) (insBit a false r1) := by
          refine ⟨0, 7, by omega, by omega, ?_⟩
          rw [rowFun_tblFun th2Nat _ (insBit_lt ha false (by omega)),
            rowFun_tblFun th2Nat _ (insBit_lt ha false (by omega)),
            th2_restrict_false a ha 0 (by omega), th2_restrict_false a ha 7 (by omega)]
          decide
        obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit ha hv hnc
        exact maj3_no_3bin ⟨(elimState 3 a false M 6).1, outW⟩ hft hbc3 (fun x => by
          rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt ha false (tableIndex_lt x)),
            th2_restrict_false a ha _ (tableIndex_lt x)]
          rfl)
      have hgp_lt5 : gp < 5 := by
        by_contra hge
        have he5 : gp = 5 := by omega
        subst he5; exact hconst_ne_out a ha true true hcp_t
      have hor3_elim : 2 ≤ ((Finset.range 6).filter fun j => elimKept 3 a true M j = true).card := by
        have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
            rowFun 4 (tblFun 4 th2Nat) (insBit a true r0) ≠
              rowFun 4 (tblFun 4 th2Nat) (insBit a true r1) := by
          refine ⟨0, 7, by omega, by omega, ?_⟩
          rw [rowFun_tblFun th2Nat _ (insBit_lt ha true (by omega)),
            rowFun_tblFun th2Nat _ (insBit_lt ha true (by omega)),
            th2_restrict_true a ha 0 (by omega), th2_restrict_true a ha 7 (by omega)]
          decide
        obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit ha hv hnc
        have hcs : HasCircuitSize 3 (tblFun 3 254) (elimState 3 a true M 6).1.length := by
          refine ⟨⟨(elimState 3 a true M 6).1, outW⟩, hft, le_rfl, ?_⟩
          intro x
          rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt ha true (tableIndex_lt x)),
            th2_restrict_true a ha _ (tableIndex_lt x)]
          rfl
        have h2 := or3_ge_2 _ hcs
        rw [elimState_len] at h2
        exact h2
      have hno_5drop_true : ∀ S : Finset ℕ, S ⊆ Finset.range 6 → 5 ≤ S.card →
          (∀ j ∈ S, elimKept 3 a true M j = false) → False := by
        intro S hS hcard hdrop
        have hsub : ((Finset.range 6).filter fun j => elimKept 3 a true M j = true) ⊆
            Finset.range 6 \ S := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
          exact ⟨hj.1, fun hm => by rw [hdrop j hm] at hj; cases hj.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hS, Finset.card_range] at hle
        omega
      have hk0_t := hreads_drop a ha true 0 (by omega) (Or.inl rfl)
      have hkp_t := hreads_drop a ha true gp hgp6 hgprd
      obtain ⟨h0, hh0_gt, hh0_lt, hh0_rd, hkh0⟩ := hconst_kills_reader a ha true 0 (by omega) true hc0_t
      obtain ⟨h1, hh1_gt, hh1_lt, hh1_rd, hkh1⟩ := hconst_kills_reader a ha true gp hgp_lt5 true hcp_t
      have hh0_ne_gp : h0 ≠ gp := by
        intro e; subst e
        rcases hh0_rd with h | h
        · exact hgp_no4.1 h
        · exact hgp_no4.2 h
      have hkept_or_all : ∀ K : Finset ℕ, K ⊆ Finset.range 6 → K.card = 4 →
          (∀ j ∈ K, elimKept 3 a true M j = false) →
          ∀ j < 6, j ∉ K → M.op j = 1 := by
        intro K hK hKc hKdrop
        have hkept_eq : (Finset.range 6).filter (fun j => elimKept 3 a true M j = true) = Finset.range 6 \ K := by
          apply Finset.eq_of_subset_of_card_le
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
            exact ⟨hj.1, fun hm => by rw [hKdrop j hm] at hj; cases hj.2⟩
          · rw [Finset.card_sdiff_of_subset hK, Finset.card_range, hKc]
            exact hor3_elim
        have hlen2 : (elimState 3 a true M 6).1.length ≤ 2 := by
          rw [elimState_len, hkept_eq, Finset.card_sdiff_of_subset hK, Finset.card_range, hKc]
        have hnc : ∃ r0 r1 : ℕ, r0 < 8 ∧ r1 < 8 ∧
            rowFun 4 (tblFun 4 th2Nat) (insBit a true r0) ≠
              rowFun 4 (tblFun 4 th2Nat) (insBit a true r1) := by
          refine ⟨0, 7, by omega, by omega, ?_⟩
          rw [rowFun_tblFun th2Nat _ (insBit_lt ha true (by omega)),
            rowFun_tblFun th2Nat _ (insBit_lt ha true (by omega)),
            th2_restrict_true a ha 0 (by omega), th2_restrict_true a ha 7 (by omega)]
          decide
        obtain ⟨outW, _, hft, hev'⟩ := elim_to_circuit ha hv hnc
        have hall_or := or3_all_or_2 ⟨(elimState 3 a true M 6).1, outW⟩ hft hlen2 (fun x => by
          rw [hev' x, rowFun_tblFun th2Nat _ (insBit_lt ha true (tableIndex_lt x)),
            th2_restrict_true a ha _ (tableIndex_lt x)]
          rfl)
        intro j hj hnj
        have hkj : elimKept 3 a true M j = true := by
          have hm : j ∈ Finset.range 6 \ K := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hj, hnj⟩
          rw [← hkept_eq] at hm
          exact (Finset.mem_filter.1 hm).2
        have hmem_gate : ∃ g ∈ (elimState 3 a true M 6).1,
            (M.op j = 0 → g.op = GateOp.and) ∧ (M.op j = 3 → g.op = GateOp.not) := by
          have hsub_gs : ∀ k ≤ 6, j < k →
              ∃ g ∈ (elimState 3 a true M k).1,
                (M.op j = 0 → g.op = GateOp.and) ∧ (M.op j = 3 → g.op = GateOp.not) := by
            intro k
            induction k with
            | zero => intro _ h; omega
            | succ k ih =>
              intro hk hjk
              by_cases he : k = j
              · subst he
                simp only [elimKept] at hkj
                simp only [elimState, elimStep]
                by_cases ho2 : M.op k = 2
                · simp [ho2] at hkj
                · by_cases ho3 : M.op k = 3
                  · simp only [ho2, ho3, ↓reduceIte] at hkj ⊢
                    cases hm : (elimState 3 a true M k).2 (M.s1 k) with
                    | inl _ => rw [hm] at hkj; cases hkj
                    | inr x => exact ⟨⟨GateOp.not, [x]⟩, by simp, fun h => by omega, fun _ => rfl⟩
                  · simp only [ho2, ho3, ↓reduceIte] at hkj ⊢
                    by_cases ho0' : M.op k = 0
                    · simp only [ho0', ↓reduceIte]
                      cases h1 : (elimState 3 a true M k).2 (M.s1 k) <;>
                        cases h2 : (elimState 3 a true M k).2 (M.s2 k) <;> rw [h1, h2] at hkj
                      · cases hkj
                      · cases hkj
                      · cases hkj
                      · rename_i x y
                        exact ⟨⟨GateOp.and, [x, y]⟩, by simp, fun _ => rfl, fun h => h.elim⟩
                    · simp only [ho0', ↓reduceIte]
                      cases h1 : (elimState 3 a true M k).2 (M.s1 k) <;>
                        cases h2 : (elimState 3 a true M k).2 (M.s2 k) <;> rw [h1, h2] at hkj
                      · cases hkj
                      · cases hkj
                      · cases hkj
                      · rename_i x y
                        exact ⟨⟨GateOp.or, [x, y]⟩, by simp, fun h => h.elim, fun h => h.elim⟩
              · obtain ⟨g, hg, h0, h3⟩ := ih (by omega) (by omega)
                refine ⟨g, ?_, h0, h3⟩
                simp only [elimState, elimStep]
                split_ifs
                · exact hg
                · cases (elimState 3 a true M k).2 (M.s1 k) <;> simp [hg]
                · cases h1 : (elimState 3 a true M k).2 (M.s1 k) <;>
                    cases h2 : (elimState 3 a true M k).2 (M.s2 k)
                  · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                  · rename_i c1 _; cases c1 <;> exact hg
                  · rename_i _ c2; cases c2 <;> exact hg
                  · simp [hg]
                · cases h1 : (elimState 3 a true M k).2 (M.s1 k) <;>
                    cases h2 : (elimState 3 a true M k).2 (M.s2 k)
                  · rename_i c1 c2; cases c1 <;> cases c2 <;> exact hg
                  · rename_i c1 _; cases c1 <;> exact hg
                  · rename_i _ c2; cases c2 <;> exact hg
                  · simp [hg]
          exact hsub_gs 6 le_rfl hj
        obtain ⟨g, hg, hg0, hg3⟩ := hmem_gate
        have hgor := hall_or g hg
        have hne2 : M.op j ≠ 2 := fun h => hnp_all j hj (hnf.padOp j hj h)
        have hne0 : M.op j ≠ 0 := fun h => by have := hg0 h; rw [hgor] at this; cases this
        have hne3 : M.op j ≠ 3 := fun h => by have := hg3 h; rw [hgor] at this; cases this
        have hlt := hv.op_lt j hj
        omega
      by_cases hh01 : h0 = h1
      · subst hh01
        have hmp4 : (elimState 3 a true M h0).2 4 = Sum.inl true := by
          rw [elimState_mp_stable 3 a true M (by omega : 1 ≤ h0) (by omega), hc0_t]
        have hmpp : (elimState 3 a true M h0).2 (4 + gp) = Sum.inl true := by
          rw [elimState_mp_stable 3 a true M (by omega : gp + 1 ≤ h0) (by omega), hcp_t]
        have hh0_ne3 : M.op h0 ≠ 3 := by
          intro h3
          have heq := hv.not_eq h0 hh0_lt h3
          rcases hh0_rd with a1 | a1 <;> rcases hh1_rd with b1 | b1 <;> omega
        have hh0_ne2 : M.op h0 ≠ 2 := fun h => hnp_all h0 hh0_lt (hnf.padOp h0 hh0_lt h)
        have hh0_const : (elimState 3 a true M (h0 + 1)).2 (4 + h0) = Sum.inl true := by
          have hboth : (elimState 3 a true M h0).2 (M.s1 h0) = Sum.inl true ∧
              (elimState 3 a true M h0).2 (M.s2 h0) = Sum.inl true := by
            rcases hh0_rd with a1 | a1 <;> rcases hh1_rd with b1 | b1
            · omega
            · exact ⟨a1 ▸ hmp4, b1 ▸ hmpp⟩
            · exact ⟨b1 ▸ hmpp, a1 ▸ hmp4⟩
            · omega
          simp only [elimState, elimStep, if_neg hh0_ne2, if_neg hh0_ne3]
          split_ifs <;> simp [hboth.1, hboth.2]
        have hh0_lt5 : h0 < 5 := by
          by_contra hge
          have he5 : h0 = 5 := by omega
          subst he5; exact hconst_ne_out a ha true true hh0_const
        obtain ⟨h2, hh2_gt, hh2_lt, hh2_rd, hkh2⟩ := hconst_kills_reader a ha true h0 hh0_lt5 true hh0_const
        let K : Finset ℕ := {0, gp, h0, h2}
        have hKsub : K ⊆ Finset.range 6 := by
          intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_range.2 (by omega)
        have hKcard : K.card = 4 := by
          simp only [K]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
        have hKdrop : ∀ j ∈ K, elimKept 3 a true M j = false := by
          intro j hj; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl
          · exact hk0_t
          · exact hkp_t
          · exact hkh0
          · exact hkh2
        have hh2_op0 : M.op h2 = 0 := by
          have hh2_ne2 : M.op h2 ≠ 2 := fun h => hnp_all h2 hh2_lt (hnf.padOp h2 hh2_lt h)
          have hh2_ne3 : M.op h2 ≠ 3 := hno_not_any h2 hh2_lt
          by_contra hne0
          have ho1' : M.op h2 = 1 := by have := hv.op_lt h2 hh2_lt; omega
          have hmpr : (elimState 3 a true M h2).2 (4 + h0) = Sum.inl true := by
            rw [elimState_mp_stable 3 a true M (by omega : h0 + 1 ≤ h2) (by omega), hh0_const]
          have hch2 : (elimState 3 a true M (h2 + 1)).2 (4 + h2) = Sum.inl true := by
            rcases hh2_rd with x | x
            · simp [elimState, elimStep, ho1', x, hmpr]
            · simp only [elimState, elimStep, ho1', x, hmpr, if_neg (by omega : 1 ≠ 2),
                if_neg (by omega : 1 ≠ 3), if_neg (by omega : 1 ≠ 0)]
              cases (elimState 3 a true M h2).2 (M.s1 h2) with
              | inl c => cases c <;> simp
              | inr _ => simp
          have hh2_lt5 : h2 < 5 := by
            by_contra hge
            have he5 : h2 = 5 := by omega
            subst he5; exact hconst_ne_out a ha true true hch2
          obtain ⟨h3, hh3_gt, hh3_lt, _, hkh3⟩ := hconst_kills_reader a ha true h2 hh2_lt5 true hch2
          apply hno_5drop_true (insert h3 K)
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact Finset.mem_range.2 hh3_lt
            · exact hKsub hx
          · rw [Finset.card_insert_of_notMem (by simp [K]; omega), hKcard]
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hkh3
            · exact hKdrop x hx
        have hrest_or := hkept_or_all K hKsub hKcard hKdrop
        have hmono : ∀ j < 6, M.op j = 0 ∨ M.op j = 1 := by
          intro j hj
          have hne2 : M.op j ≠ 2 := fun h => hnp_all j hj (hnf.padOp j hj h)
          have hne3 : M.op j ≠ 3 := hno_not_any j hj
          have hlt := hv.op_lt j hj
          omega
        have hand2 : ((Finset.range 6).filter fun j => M.op j = 0).card ≤ 2 := by
          have hsub : ((Finset.range 6).filter fun j => M.op j = 0) ⊆ {h0, h2} := by
            intro j hj
            obtain ⟨hj6, hj0⟩ := Finset.mem_filter.1 hj
            rw [Finset.mem_range] at hj6
            by_cases hjm : j ∈ K
            · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hjm
              rcases hjm with rfl | rfl | rfl | rfl
              · omega
              · omega
              · simp
              · simp
            · have := hrest_or j hj6 hjm; omega
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact th2_no_2and_4or M hv hnf hnp0 hmono hand2
      · let K : Finset ℕ := {0, gp, h0, h1}
        have hKsub : K ⊆ Finset.range 6 := by
          intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_range.2 (by omega)
        have hKcard : K.card = 4 := by
          simp only [K]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
        have hKdrop : ∀ j ∈ K, elimKept 3 a true M j = false := by
          intro j hj; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl
          · exact hk0_t
          · exact hkp_t
          · exact hkh0
          · exact hkh1
        have hh_op0 : ∀ (hx src_j : ℕ), src_j < hx → hx < 6 →
            hx ≠ gp → (src_j = 0 ∨ src_j = gp) →
            (M.s1 hx = 4 + src_j ∨ M.s2 hx = 4 + src_j) →
            (elimState 3 a true M (src_j + 1)).2 (4 + src_j) = Sum.inl true →
            (hx = h0 ∨ hx = h1) → M.op hx = 0 := by
          intro hx src_j hlt_s hhx_lt hhx_negp hsrc hrd hc_src hhx_mem
          have hne2 : M.op hx ≠ 2 := fun h => hnp_all hx hhx_lt (hnf.padOp hx hhx_lt h)
          have hne3 : M.op hx ≠ 3 := hno_not_any hx hhx_lt
          by_contra hne0
          have ho1' : M.op hx = 1 := by have := hv.op_lt hx hhx_lt; omega
          have hmpr : (elimState 3 a true M hx).2 (4 + src_j) = Sum.inl true := by
            rw [elimState_mp_stable 3 a true M (by omega : src_j + 1 ≤ hx) (by omega), hc_src]
          have hchx : (elimState 3 a true M (hx + 1)).2 (4 + hx) = Sum.inl true := by
            rcases hrd with x | x
            · simp [elimState, elimStep, ho1', x, hmpr]
            · simp only [elimState, elimStep, ho1', x, hmpr, if_neg (by omega : 1 ≠ 2),
                if_neg (by omega : 1 ≠ 3), if_neg (by omega : 1 ≠ 0)]
              cases (elimState 3 a true M hx).2 (M.s1 hx) with
              | inl c => cases c <;> simp
              | inr _ => simp
          have hhx_lt5 : hx < 5 := by
            by_contra hge
            have he5 : hx = 5 := by omega
            subst he5; exact hconst_ne_out a ha true true hchx
          obtain ⟨hy, hhy_gt, hhy_lt, hhy_rd, hkhy⟩ := hconst_kills_reader a ha true hx hhx_lt5 true hchx
          by_cases hyn : hy ∉ K
          · apply hno_5drop_true (insert hy K)
            · intro x hx'
              rcases Finset.mem_insert.1 hx' with rfl | hx'
              · exact Finset.mem_range.2 hhy_lt
              · exact hKsub hx'
            · rw [Finset.card_insert_of_notMem hyn, hKcard]
            · intro x hx'
              rcases Finset.mem_insert.1 hx' with rfl | hx'
              · exact hkhy
              · exact hKdrop x hx'
          · push_neg at hyn
            have hhy_negp : hy ≠ gp := by
              intro e
              subst hy
              have hsrc0 : src_j = 0 := by rcases hsrc with rfl | rfl; rfl; omega
              subst hsrc0
              apply hno_dup gp hgp6 (4 + hx) (by omega)
              intro r hr
              have h4v : M.sv 4 6 4 r = (M.sv 4 6 a r || M.sv 4 6 b r) := by
                rw [sv_eq_earlier (j := 1) (by omega) (by omega)]
                conv_lhs => unfold Model.sv
                rw [if_neg (by omega), if_pos (by omega), show 4 - 4 = 0 by omega, hv.w_eq 0 (by omega) r hr, ho1]
                simp only [gfun, one_ne_zero, ↓reduceIte]
                rw [← sv_eq_earlier (j := 0) (k := 6) (by omega) ha,
                  ← sv_eq_earlier (j := 0) (k := 6) (by omega) hb]
              have hhxv : M.sv 4 6 (4 + hx) r = (M.sv 4 6 (M.s1 hx) r || M.sv 4 6 (M.s2 hx) r) := by
                rw [sv_eq_earlier (j := hx + 1) (by omega) (by omega)]
                conv_lhs => unfold Model.sv
                rw [if_neg (by omega), if_pos (by omega), show 4 + hx - 4 = hx by omega,
                  hv.w_eq hx hhx_lt r hr, ho1']
                simp only [gfun, one_ne_zero, ↓reduceIte]
                rw [← sv_eq_earlier (j := hx) (k := 6) (by omega) (hs_lt hx hhx_lt).1,
                  ← sv_eq_earlier (j := hx) (k := 6) (by omega) (hs_lt hx hhx_lt).2]
              have hgpv : M.sv 4 6 (4 + gp) r = (M.sv 4 6 (M.s1 gp) r || M.sv 4 6 (M.s2 gp) r) := by
                rw [sv_eq_earlier (j := gp + 1) (by omega) (by omega)]
                conv_lhs => unfold Model.sv
                rw [if_neg (by omega), if_pos (by omega), show 4 + gp - 4 = gp by omega,
                  hv.w_eq gp hgp6 r hr, hgp_op]
                simp only [gfun, one_ne_zero, ↓reduceIte]
                rw [← sv_eq_earlier (j := gp) (k := 6) (by omega) (hs_lt gp hgp6).1,
                  ← sv_eq_earlier (j := gp) (k := 6) (by omega) (hs_lt gp hgp6).2]
              have hgp_pair : M.sv 4 6 (4 + gp) r = (M.sv 4 6 a r || M.sv 4 6 (4 + hx) r) := by
                rw [hgpv]
                rcases hgprd with u | u <;> rcases hhy_rd with v | v
                · omega
                · rw [u, v]
                · rw [u, v, Bool.or_comm]
                · omega
              rw [hgp_pair, hhxv]
              rcases hrd with u | u
              · rw [u, h4v]; cases M.sv 4 6 a r <;> cases M.sv 4 6 b r <;> cases M.sv 4 6 (M.s2 hx) r <;> rfl
              · rw [u, h4v]; cases M.sv 4 6 a r <;> cases M.sv 4 6 b r <;> cases M.sv 4 6 (M.s1 hx) r <;> rfl
            have hhy_both : (elimState 3 a true M hy).2 (M.s1 hy) = Sum.inl true ∧
                (elimState 3 a true M hy).2 (M.s2 hy) = Sum.inl true := by
              have hmp_hx : (elimState 3 a true M hy).2 (4 + hx) = Sum.inl true := by
                rw [elimState_mp_stable 3 a true M (by omega : hx + 1 ≤ hy) (by omega), hchx]
              simp only [K, Finset.mem_insert, Finset.mem_singleton] at hyn
              rcases hyn with rfl | rfl | rfl | rfl
              · omega
              · exact absurd rfl hhy_negp
              · have hmp_4 : (elimState 3 a true M hy).2 4 = Sum.inl true := by
                  rw [elimState_mp_stable 3 a true M (by omega : 1 ≤ hy) (by omega), hc0_t]
                rcases hhy_rd with u | u <;> rcases hh0_rd with v | v
                · omega
                · exact ⟨u ▸ hmp_hx, v ▸ hmp_4⟩
                · exact ⟨v ▸ hmp_4, u ▸ hmp_hx⟩
                · omega
              · have hmp_gp : (elimState 3 a true M hy).2 (4 + gp) = Sum.inl true := by
                  rw [elimState_mp_stable 3 a true M (by omega : gp + 1 ≤ hy) (by omega), hcp_t]
                rcases hhy_rd with u | u <;> rcases hh1_rd with v | v
                · omega
                · exact ⟨u ▸ hmp_hx, v ▸ hmp_gp⟩
                · exact ⟨v ▸ hmp_gp, u ▸ hmp_hx⟩
                · omega
            have hchy : (elimState 3 a true M (hy + 1)).2 (4 + hy) = Sum.inl true := by
              have hhy_ne2 : M.op hy ≠ 2 := fun h => hnp_all hy hhy_lt (hnf.padOp hy hhy_lt h)
              have hhy_ne3 : M.op hy ≠ 3 := hno_not_any hy hhy_lt
              simp only [elimState, elimStep, if_neg hhy_ne2, if_neg hhy_ne3]
              split_ifs <;> simp [hhy_both.1, hhy_both.2]
            have hhy_lt5 : hy < 5 := by
              by_contra hge
              have he5 : hy = 5 := by omega
              subst he5; exact hconst_ne_out a ha true true hchy
            obtain ⟨hz, hhz_gt, hhz_lt, _, hkhz⟩ := hconst_kills_reader a ha true hy hhy_lt5 true hchy
            have hzn : hz ∉ K := by
              simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hyn ⊢
              rcases hyn with rfl | rfl | rfl | rfl
              · omega
              · exact absurd rfl hhy_negp
              · rcases hhx_mem with rfl | rfl <;> omega
              · rcases hhx_mem with rfl | rfl <;> omega
            apply hno_5drop_true (insert hz K)
            · intro x hx'
              rcases Finset.mem_insert.1 hx' with rfl | hx'
              · exact Finset.mem_range.2 hhz_lt
              · exact hKsub hx'
            · rw [Finset.card_insert_of_notMem hzn, hKcard]
            · intro x hx'
              rcases Finset.mem_insert.1 hx' with rfl | hx'
              · exact hkhz
              · exact hKdrop x hx'
        have hh0_op0 : M.op h0 = 0 := hh_op0 h0 0 hh0_gt hh0_lt hh0_ne_gp (Or.inl rfl) hh0_rd hc0_t (Or.inl rfl)
        have hh1_op0 : M.op h1 = 0 := hh_op0 h1 gp hh1_gt hh1_lt (by omega) (Or.inr rfl) hh1_rd hcp_t (Or.inr rfl)
        have hrest_or := hkept_or_all K hKsub hKcard hKdrop
        have hmono : ∀ j < 6, M.op j = 0 ∨ M.op j = 1 := by
          intro j hj
          have hne2 : M.op j ≠ 2 := fun h => hnp_all j hj (hnf.padOp j hj h)
          have hne3 : M.op j ≠ 3 := hno_not_any j hj
          have hlt := hv.op_lt j hj
          omega
        have hand2 : ((Finset.range 6).filter fun j => M.op j = 0).card ≤ 2 := by
          have hsub : ((Finset.range 6).filter fun j => M.op j = 0) ⊆ {h0, h1} := by
            intro j hj
            obtain ⟨hj6, hj0⟩ := Finset.mem_filter.1 hj
            rw [Finset.mem_range] at hj6
            by_cases hjm : j ∈ K
            · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hjm
              rcases hjm with rfl | rfl | rfl | rfl
              · omega
              · omega
              · simp
              · simp
            · have := hrest_or j hj6 hjm; omega
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact th2_no_2and_4or M hv hnf hnp0 hmono hand2

def dualGateAt (len : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
    if g.inputs.any (fun i => decide (len ≤ i)) then ⟨GateOp.and, []⟩
    else ⟨GateOp.or, g.inputs⟩
  | GateOp.or => ⟨GateOp.and, g.inputs.filter (fun i => decide (i < len))⟩
  | GateOp.not =>
    match g.inputs with
    | a :: _ => if a < len then ⟨GateOp.not, [a]⟩ else ⟨GateOp.or, []⟩
    | [] => ⟨GateOp.or, []⟩
  | _ => g

def dualGatesFrom (len : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGateAt len g :: dualGatesFrom (len + 1) gs

theorem dualGatesFrom_len (len : ℕ) (gs : List Gate) :
    (dualGatesFrom len gs).length = gs.length := by
  induction gs generalizing len with
  | nil => rfl
  | cons g gs ih => simp [dualGatesFrom, ih]

theorem dualGateAt_fanInTwo (len : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGateAt len g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGateAt len g).inputs.length ≤ 2 := by
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
  rcases hop with h | h | h
  · simp only [dualGateAt, h]
    split_ifs
    · simp
    · exact ⟨by simp, hg.2⟩
  · simp only [dualGateAt, h]
    exact ⟨by simp, le_trans (List.length_filter_le _ _) hg.2⟩
  · simp only [dualGateAt, h]
    cases g.inputs with
    | nil => simp
    | cons a tl =>
      dsimp only
      split_ifs <;> simp

theorem dualGatesFrom_fanInTwo (len : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGatesFrom len gs,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing len with
  | nil => intro g hg; simp [dualGatesFrom] at hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGatesFrom, List.mem_cons] at hg'
    rcases hg' with rfl | hmem
    · exact dualGateAt_fanInTwo len g (hgs g (by simp))
    · exact ih (len + 1) (fun x hx => hgs x (by simp [hx])) g' hmem

theorem dualGateAt_eval (w : List Bool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGateAt w.length g).op.eval
      ((dualGateAt w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  have hget : ∀ i < w.length, (w.map (!·)).getD i false = !(w.getD i false) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg
  rcases hop with h | h | h
  · simp only [dualGateAt, h]
    split_ifs with hany
    · simp only [List.any_eq_true, decide_eq_true_eq] at hany
      obtain ⟨i, hi_mem, hi_ge⟩ := hany
      have hfalse : (g.inputs.map fun k => w.getD k false).all id = false := by
        rw [List.all_eq_false]
        refine ⟨false, List.mem_map.2 ⟨i, hi_mem, List.getD_eq_default _ _ hi_ge⟩, by decide⟩
      simp only [GateOp.eval, List.map_nil, List.all_nil, hfalse, Bool.not_false]
    · simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_le] at hany
      have heq : g.inputs.map (fun i => (w.map (!·)).getD i false) =
          (g.inputs.map fun i => w.getD i false).map (!·) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact hget i (hany i hi)
      simp only [GateOp.eval, heq]
      induction (g.inputs.map fun i => w.getD i false) with
      | nil => rfl
      | cons a l ih => cases a <;> simp [ih]
  · simp only [dualGateAt, h, GateOp.eval]
    induction g.inputs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.any_cons, id_eq]
      by_cases ha : a < w.length
      · simp only [ha, decide_true, ↓reduceIte, List.map_cons, List.all_cons, id_eq, hget a ha]
        cases w.getD a false
        · simp only [Bool.not_false, Bool.true_and, Bool.false_or, ih]
        · simp only [Bool.not_true, Bool.false_and, Bool.true_or]
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt ha), Bool.false_or]
        exact ih
  · simp only [dualGateAt, h]
    cases g.inputs with
    | nil => simp [GateOp.eval]
    | cons a tl =>
      dsimp only
      split_ifs with ha
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, hget a ha]
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, List.any_nil,
          List.getD_eq_default _ _ (Nat.le_of_not_lt ha), Bool.not_false, Bool.not_true]

theorem dualGatesFrom_wires (gs : List Gate) (w : List Bool)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    Circuit.wires ⟨dualGatesFrom w.length gs, 0⟩ (w.map (!·)) =
      (Circuit.wires ⟨gs, 0⟩ w).map (!·) := by
  unfold Circuit.wires
  simp only
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [dualGatesFrom, List.foldl_cons]
    have h1 := dualGateAt_eval w g (hgs g (by simp))
    have hstep : w.map (!·) ++
        [(dualGateAt w.length g).op.eval
          ((dualGateAt w.length g).inputs.map fun i => (w.map (!·)).getD i false)] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by
      simp only [List.map_append, List.map_cons, List.map_nil, h1]
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by
      simp
    rw [← hlen]
    exact ih _ (fun x hx => hgs x (by simp [hx]))

def th3Nat : ℕ := 59520

theorem th3_dual_th2 (x : Fin 4 → Bool) :
    tblFun 4 th3Nat x = !(tblFun 4 th2Nat (fun i => !x i)) := by
  have hfin : ∀ r : Fin 16, th3Nat.testBit r.val = !(th2Nat.testBit (15 - r.val)) := by decide +kernel
  have hcomp : tableIndex (fun i : Fin 4 => !x i) = 15 - tableIndex x := by
    have hsum : tableIndex x + tableIndex (fun i : Fin 4 => !x i) = 15 := by
      unfold tableIndex
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin 4, (if x i = true then 2 ^ i.val else 0) +
          (if (!x i) = true then 2 ^ i.val else 0) = 2 ^ i.val := by
        intro i; cases x i <;> simp
      simp only [hterm]
      decide
    omega
  unfold tblFun
  rw [hcomp]
  exact hfin ⟨tableIndex x, tableIndex_lt x⟩

theorem th3_ge_7 : ∀ t : ℕ, HasCircuitSize 4 (tblFun 4 th3Nat) t → 7 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  have hout_lt : C.output < 4 + C.gates.length := by
    by_contra hge
    have h0 : C.eval (List.ofFn (fun _ : Fin 4 => true)) = false := by
      unfold Circuit.eval
      change (Circuit.wires ⟨C.gates, 0⟩ (List.ofFn (fun _ : Fin 4 => true))).getD C.output false = false
      rw [List.getD_eq_default _ _ (by rw [wires_length]; simp; omega)]
    have h1 := hev (fun _ : Fin 4 => true)
    rw [h0] at h1
    have hval : tblFun 4 th3Nat (fun _ : Fin 4 => true) = true := by decide
    rw [hval] at h1
    cases h1
  have hcs2 : HasCircuitSize 4 (tblFun 4 th2Nat) t := by
    refine ⟨⟨dualGatesFrom 4 C.gates, C.output⟩, dualGatesFrom_fanInTwo 4 C.gates hC, ?_, ?_⟩
    · unfold Circuit.size at hsz ⊢
      rw [dualGatesFrom_len]
      exact hsz
    · intro x
      have hmap : List.ofFn x = (List.ofFn (fun i : Fin 4 => !x i)).map (!·) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      have hlen4 : (List.ofFn (fun i : Fin 4 => !x i)).length = 4 := by simp
      have hw := dualGatesFrom_wires C.gates (List.ofFn (fun i : Fin 4 => !x i)) (fun g hg => (hC g hg).1)
      rw [hlen4, ← hmap] at hw
      have hlt_w : C.output < (Circuit.wires ⟨C.gates, 0⟩ (List.ofFn (fun i : Fin 4 => !x i))).length := by
        rw [wires_length]; simp; omega
      unfold Circuit.eval
      change (Circuit.wires ⟨dualGatesFrom 4 C.gates, 0⟩ (List.ofFn x)).getD C.output false = _
      rw [hw, List.getD_eq_getElem _ _ (by simpa using hlt_w), List.getElem_map,
        ← List.getD_eq_getElem _ _ hlt_w]
      have he := hev (fun i : Fin 4 => !x i)
      unfold Circuit.eval at he
      change (Circuit.wires ⟨C.gates, 0⟩ (List.ofFn (fun i : Fin 4 => !x i))).getD C.output false = _ at he
      rw [he, th3_dual_th2]
      have hinv : (fun i : Fin 4 => !(!x i)) = x := by funext i; simp
      rw [hinv, Bool.not_not]
  exact th2_ge_7 t hcs2

def t_6 : ℕ := 18442505323206934528
def t_5 : ℕ := 4241022976

theorem step_2_eq : ∀ r < 16, t_5.testBit (insBit 0 false r) = th3Nat.testBit r := by
  have h : ∀ r : Fin 16, t_5.testBit (insBit 0 false r.val) = th3Nat.testBit r.val := by decide +kernel
  intro r hr; exact h ⟨r, hr⟩

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 (tblFun 5 t_5) t → 8 ≤ t :=
  size_ge_add_one_of_restrict t_5 th3Nat false (by omega) step_2_eq
    ⟨6, by omega, by decide⟩ ⟨6, 7, by omega, by omega, by decide⟩ 7 th3_ge_7

theorem step_1_eq : ∀ r < 32, t_6.testBit (insBit 0 false r) = t_5.testBit r := by
  have h : ∀ r : Fin 32, t_6.testBit (insBit 0 false r.val) = t_5.testBit r.val := by decide +kernel
  intro r hr; exact h ⟨r, hr⟩

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 (tblFun 6 t_6) t → 9 ≤ t :=
  size_ge_add_one_of_restrict t_6 t_5 false (by omega) step_1_eq
    ⟨12, by omega, by decide⟩ ⟨12, 13, by omega, by omega, by decide⟩ 8 lower_5

theorem step_0_eq : ∀ r < 64, targetNat.testBit (insBit 0 false r) = t_6.testBit r := by
  have h : ∀ r : Fin 64, targetNat.testBit (insBit 0 false r.val) = t_6.testBit r.val := by decide +kernel
  intro r hr; exact h ⟨r, hr⟩

theorem lowerHalf : ∀ t : ℕ, HasCircuitSize 7 fMain t → 10 ≤ t :=
  size_ge_add_one_of_restrict targetNat t_6 false (by omega) step_0_eq
    ⟨24, by omega, by decide⟩ ⟨24, 25, by omega, by omega, by decide⟩ 9 lower_6

end PEqualNP.Outside.V_meta_108071__k10

theorem PEqualNP.Outside.V_meta_108071__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346717448736815680006022976503808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346717448736815680006022976503808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t
  := ⟨PEqualNP.Outside.V_meta_108071__k10.upperHalf, PEqualNP.Outside.V_meta_108071__k10.lowerHalf⟩
