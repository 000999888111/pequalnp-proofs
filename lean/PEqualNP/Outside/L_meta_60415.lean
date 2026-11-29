import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60415_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def miss (a b c : Nat) (L : List Nat) : Nat :=
  (if a ∈ L then 0 else 1) + (if b ∈ L then 0 else 1) + (if c ∈ L then 0 else 1)

def bits (l : List Nat) : Nat :=
  l.foldl (fun acc v => acc ||| 1 <<< v) 0

def accY (x : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | y :: ys, acc => accY x ys (acc ||| 1 <<< (x &&& y) ||| 1 <<< (x ||| y))

def cand : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => cand xs (accY x xs acc)

def pick (a b c k : Nat) (L : List Nat) (C : Nat) : List Nat :=
  (if miss a b c L = k + 1 then [a, b, c] else List.range 64).filter
    fun t => C.testBit t && !(bits L).testBit t

def unreach (a b c : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, L => decide (0 < miss a b c L)
  | k + 1, 0, L => decide (k + 1 < miss a b c L) ||
      (decide (0 < miss a b c L) &&
        (pick a b c k L (cand L 0)).all fun v => unreach a b c k 0 (v :: L))
  | k + 1, n + 1, L => decide (k + 1 < miss a b c L) ||
      (decide (0 < miss a b c L) &&
        ((pick a b c k L (cand L 0)).all fun v => unreach a b c k (n + 1) (v :: L)) &&
        (pick a b c k L (bits (L.map fun x => 63 ^^^ x))).all fun v =>
          unreach a b c k n (v :: L))

def check (K a b c : Nat) : Bool :=
  decide (a < b) && decide (b < c) && decide (c < 64) && unreach a b c K 2 [62, 60, 56, 48, 32, 0, 63]

theorem miss_step {a b c : Nat} (hab : a < b) (hbc : b < c) (v : Nat) (L : List Nat) :
    miss a b c L ≤ miss a b c (v :: L) + 1 := by
  have key : ∀ z : Nat, (if z ∈ L then 0 else 1) ≤
      (if z ∈ v :: L then 0 else 1) + (if z = v then 1 else 0) := by
    intro z
    by_cases h2 : z = v
    · subst h2
      by_cases h1 : z ∈ L <;> simp [h1]
    · by_cases h1 : z ∈ L <;> simp [h1, h2]
  have ka := key a
  have kb := key b
  have kc := key c
  have h1 : (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  unfold miss
  omega

theorem miss_same {a b c v : Nat} (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (L : List Nat) :
    miss a b c (v :: L) = miss a b c L := by
  simp [miss, List.mem_cons, ha, hb, hc]

theorem miss_zero {a b c : Nat} {L : List Nat} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    miss a b c L = 0 := by
  simp [miss, ha, hb, hc]

theorem unreach_pos {a b c k n : Nat} {L : List Nat} (h : unreach a b c k n L = true) :
    0 < miss a b c L := by
  cases k with
  | zero => simpa [unreach] using h
  | succ k =>
    cases n with
    | zero =>
      simp only [unreach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨h, _⟩ <;> omega
    | succ n =>
      simp only [unreach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨h, _⟩, _⟩ <;> omega

theorem cutTrue {a b c k n : Nat} {L : List Nat} (h : k < miss a b c L) :
    unreach a b c k n L = true := by
  cases k with
  | zero => simp [unreach, h]
  | succ k => cases n <;> simp [unreach, h]

theorem testBit_fold (l : List Nat) : ∀ (a u : Nat),
    (l.foldl (fun acc v => acc ||| 1 <<< v) a).testBit u = (a.testBit u || decide (u ∈ l)) := by
  induction l with
  | nil => intro a u; simp
  | cons v l ih =>
    intro a u
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : v = u <;> by_cases h2 : u ∈ l <;> simp [h, h2, eq_comm]

theorem mem_bits {l : List Nat} {u : Nat} : (bits l).testBit u = true ↔ u ∈ l := by
  unfold bits
  rw [testBit_fold]
  simp

theorem not_bits {L : List Nat} {m : Nat} (hin : m ∉ L) : (!(bits L).testBit m) = true := by
  cases h : (bits L).testBit m with
  | false => rfl
  | true => exact absurd (mem_bits.1 h) hin

theorem tb_set (acc p q u : Nat) : (acc ||| 1 <<< p ||| 1 <<< q).testBit u =
    (acc.testBit u || decide (p = u) || decide (q = u)) := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem accY_mono {x u : Nat} : ∀ (ys : List Nat) (acc : Nat), acc.testBit u = true →
    (accY x ys acc).testBit u = true := by
  intro ys
  induction ys with
  | nil => intro acc h; exact h
  | cons y ys ih =>
    intro acc h
    simp only [accY]
    apply ih
    rw [tb_set]
    simp [h]

theorem accY_hit {x y u : Nat} : ∀ (ys : List Nat) (acc : Nat), y ∈ ys →
    (u = x &&& y ∨ u = x ||| y) → (accY x ys acc).testBit u = true := by
  intro ys
  induction ys with
  | nil => intro acc h; simp at h
  | cons z zs ih =>
    intro acc hy hu
    simp only [accY]
    rcases List.mem_cons.1 hy with rfl | hy'
    · apply accY_mono
      rw [tb_set]
      rcases hu with rfl | rfl <;> simp
    · exact ih _ hy' hu

theorem cand_mono {u : Nat} : ∀ (xs : List Nat) (acc : Nat), acc.testBit u = true →
    (cand xs acc).testBit u = true := by
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    simp only [cand]
    exact ih _ (accY_mono _ _ h)

theorem cand_hit {u : Nat} : ∀ (xs : List Nat) (acc x y : Nat), x ∈ xs → y ∈ xs → x ≠ y →
    (u = x &&& y ∨ u = x ||| y) → (cand xs acc).testBit u = true := by
  intro xs
  induction xs with
  | nil => intro acc x y hx; simp at hx
  | cons z zs ih =>
    intro acc x y hx hy hne hu
    simp only [cand]
    rcases List.mem_cons.1 hx with rfl | hx'
    · have hy' : y ∈ zs := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h.symm hne
        · exact h
      exact cand_mono _ _ (accY_hit _ _ hy' hu)
    · rcases List.mem_cons.1 hy with rfl | hy'
      · refine cand_mono _ _ (accY_hit _ _ hx' ?_)
        rw [Nat.and_comm, Nat.or_comm]
        exact hu
      · exact ih _ x y hx' hy' hne hu

theorem cand_mem {L : List Nat} {x y m : Nat} (hx : x ∈ L) (hy : y ∈ L)
    (hm : m = x &&& y ∨ m = x ||| y) (hin : m ∉ L) : (cand L 0).testBit m = true := by
  have hne : x ≠ y := by
    rintro rfl
    rcases hm with rfl | rfl
    · exact hin (by rw [Nat.and_self]; exact hx)
    · exact hin (by rw [Nat.or_self]; exact hx)
  exact cand_hit L 0 x y hx hy hne hm

theorem pick_spec {a b c k n v C : Nat} {L : List Nat} (hC : C.testBit v = true) (hin : v ∉ L)
    (hv : v < 64) (hc : ¬ k + 1 < miss a b c L)
    (H : ∀ w ∈ pick a b c k L C, unreach a b c k n (w :: L) = true) :
    unreach a b c k n (v :: L) = true := by
  have hp : (C.testBit v && !(bits L).testBit v) = true := by rw [hC, not_bits hin]; rfl
  by_cases hf : miss a b c L = k + 1
  · by_cases hv' : a = v ∨ b = v ∨ c = v
    · apply H
      unfold pick
      rw [if_pos hf]
      refine List.mem_filter.2 ⟨?_, hp⟩
      rcases hv' with h | h | h <;> simp [h]
    · have ha : a ≠ v := fun h => hv' (Or.inl h)
      have hb : b ≠ v := fun h => hv' (Or.inr (Or.inl h))
      have hc' : c ≠ v := fun h => hv' (Or.inr (Or.inr h))
      apply cutTrue
      rw [miss_same ha hb hc']
      omega
  · apply H
    unfold pick
    rw [if_neg hf]
    exact List.mem_filter.2 ⟨List.mem_range.2 hv, hp⟩

theorem kid {a b c k n v : Nat} {L : List Nat} (h : unreach a b c (k + 1) n L = true)
    (hc : ¬ k + 1 < miss a b c L) (hC : (cand L 0).testBit v = true) (hin : v ∉ L)
    (hv : v < 64) : unreach a b c k n (v :: L) = true := by
  cases n with
  | zero =>
    simp only [unreach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · exact absurd h hc
    · exact pick_spec hC hin hv hc h
  | succ n =>
    simp only [unreach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    rcases h with h | ⟨⟨_, h⟩, _⟩
    · exact absurd h hc
    · exact pick_spec hC hin hv hc h

theorem nkid {a b c k n v : Nat} {L : List Nat} (h : unreach a b c (k + 1) (n + 1) L = true)
    (hc : ¬ k + 1 < miss a b c L) (hC : (bits (L.map fun x => 63 ^^^ x)).testBit v = true)
    (hin : v ∉ L) (hv : v < 64) : unreach a b c k n (v :: L) = true := by
  simp only [unreach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h hc
  · exact pick_spec hC hin hv hc h

theorem b31 : ∀ t : Fin 6, Nat.testBit 63 t.val = true := by decide

theorem getD_tb (M : List Nat) (t i : Nat) :
    (M.map fun x => x.testBit t).getD i false = (M.getD i 0).testBit t := by
  have h := List.getD_map (l := M) (d := 0) (n := i) (fun x : Nat => x.testBit t)
  simpa using h

theorem getD_mem {L M : List Nat} (hML : ∀ x ∈ M, x ∈ L) (h0 : 0 ∈ L) (i : Nat) :
    M.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem?_getD]
  cases h : M[i]? with
  | none => simpa using h0
  | some x => simpa using hML x (List.mem_of_getElem? h)

theorem eq5 {x a : Nat} (hx : x < 64) (ha : a < 64)
    (H : ∀ t : Fin 6, x.testBit t.val = a.testBit t.val) : x = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 6
  · exact H ⟨i, h⟩
  · have h32 : 64 ≤ 2 ^ i := by
      have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx h32),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha h32)]

theorem gstep (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    {L M : List Nat} (hML : ∀ x ∈ M, x ∈ L) (h0 : 0 ∈ L) (h31 : 63 ∈ L) :
    ∃ m, (∀ t : Fin 6, g.op.eval (g.inputs.map fun i =>
        (M.map fun x => x.testBit t.val).getD i false) = m.testBit t.val) ∧
      ((g.op ≠ GateOp.not ∧ ∃ x ∈ L, ∃ y ∈ L, m = x &&& y ∨ m = x ||| y) ∨
        (g.op = GateOp.not ∧ ∃ x ∈ L, m = 63 ^^^ x)) := by
  obtain ⟨op, ins⟩ := g
  have gd := getD_mem hML h0
  obtain ⟨hop, hlen⟩ := hg
  simp only at hop hlen ⊢
  match ins, hlen with
  | [], _ =>
    cases op with
    | and =>
      exact ⟨63, fun t => by simp [GateOp.eval, b31 t],
        Or.inl ⟨by simp, 63, h31, 63, h31, Or.inl (by decide)⟩⟩
    | or =>
      exact ⟨0, fun t => by simp [GateOp.eval],
        Or.inl ⟨by simp, 0, h0, 0, h0, Or.inl (by decide)⟩⟩
    | not =>
      exact ⟨63 ^^^ 0, fun t => by simpa [GateOp.eval] using (b31 t).symm,
        Or.inr ⟨rfl, 0, h0, rfl⟩⟩
    | mod m => simp at hop
    | maj => simp at hop
  | [i], _ =>
    cases op with
    | and =>
      exact ⟨M.getD i 0, fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval]),
        Or.inl ⟨by simp, _, gd i, _, gd i, Or.inl (Nat.and_self _).symm⟩⟩
    | or =>
      exact ⟨M.getD i 0, fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval]),
        Or.inl ⟨by simp, _, gd i, _, gd i, Or.inr (Nat.or_self _).symm⟩⟩
    | not =>
      exact ⟨63 ^^^ M.getD i 0, fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval, Nat.testBit_xor, b31 t]),
        Or.inr ⟨rfl, _, gd i, rfl⟩⟩
    | mod m => simp at hop
    | maj => simp at hop
  | [i, j], _ =>
    cases op with
    | and =>
      exact ⟨M.getD i 0 &&& M.getD j 0,
        fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval, Nat.testBit_and]),
        Or.inl ⟨by simp, _, gd i, _, gd j, Or.inl rfl⟩⟩
    | or =>
      exact ⟨M.getD i 0 ||| M.getD j 0,
        fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval, Nat.testBit_or]),
        Or.inl ⟨by simp, _, gd i, _, gd j, Or.inr rfl⟩⟩
    | not =>
      exact ⟨63 ^^^ M.getD i 0, fun t => by (simp only [List.map_cons, List.map_nil, getD_tb]; simp [GateOp.eval, Nat.testBit_xor, b31 t]),
        Or.inr ⟨rfl, _, gd i, rfl⟩⟩
    | mod m => simp at hop
    | maj => simp at hop
  | _ :: _ :: _ :: _, h => simp at h

theorem filter_len (P : Gate → Bool) (g : Gate) (rest : List Gate) :
    (rest.filter P).length ≤ ((g :: rest).filter P).length := by
  rw [List.filter_cons]
  split <;> simp

theorem core {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 64) (P : Gate → Bool)
    (hP : ∀ g : Gate, g.op = GateOp.not → P g = true) :
    ∀ (gs : List Gate) (k n : Nat) (L M : List Nat),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) →
    gs.length ≤ k → (gs.filter P).length ≤ n →
    (∀ x ∈ M, x ∈ L) → 0 ∈ L → 63 ∈ L → (∀ x ∈ L, x < 64) → unreach a b c k n L = true →
    ∀ p q r : Nat, (∀ t : Fin 6,
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (M.map fun x => x.testBit t.val)).getD p false = a.testBit t.val ∧
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (M.map fun x => x.testBit t.val)).getD q false = b.testBit t.val ∧
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (M.map fun x => x.testBit t.val)).getD r false = c.testBit t.val) → False := by
  intro gs
  induction gs with
  | nil =>
    intro k n L M _ _ _ hML h0 _ hL hu p q r H
    have hpos := unreach_pos hu
    have key : ∀ (i z : Nat), z < 64 →
        (∀ t : Fin 6, (M.map fun x => x.testBit t.val).getD i false = z.testBit t.val) →
        z ∈ L := by
      intro i z hz Hz
      have hm := getD_mem hML h0 i
      have e : M.getD i 0 = z := eq5 (hL _ hm) hz (fun t => by rw [← getD_tb]; exact Hz t)
      exact e ▸ hm
    have ha := key p a (by omega) (fun t => (H t).1)
    have hb := key q b (by omega) (fun t => (H t).2.1)
    have hc' := key r c hc (fun t => (H t).2.2)
    have := miss_zero ha hb hc'
    omega
  | cons g rest ih =>
    intro k n L M hF hk hn hML h0 h31 hL hu p q r H
    obtain ⟨m, hm, hcase⟩ := gstep g (hF g (by simp)) hML h0 h31
    have hF' : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g'.inputs.length ≤ 2 := fun g' h' => hF g' (List.mem_cons_of_mem _ h')
    have e : ∀ t : Fin 6, (M.map fun x => x.testBit t.val) ++
        [g.op.eval (g.inputs.map fun i => (M.map fun x => x.testBit t.val).getD i false)] =
        (M ++ [m]).map fun x => x.testBit t.val := by
      intro t
      rw [hm t]
      simp
    have H' : ∀ t : Fin 6,
        (rest.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          ((M ++ [m]).map fun x => x.testBit t.val)).getD p false = a.testBit t.val ∧
        (rest.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          ((M ++ [m]).map fun x => x.testBit t.val)).getD q false = b.testBit t.val ∧
        (rest.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          ((M ++ [m]).map fun x => x.testBit t.val)).getD r false = c.testBit t.val := by
      intro t
      have h := H t
      simp only [List.foldl_cons] at h
      rw [e t] at h
      exact h
    have hk' : rest.length + 1 ≤ k := by simpa using hk
    have hn' := filter_len P g rest
    by_cases hin : m ∈ L
    · refine ih k n L (M ++ [m]) hF' (by omega) (by omega) ?_ h0 h31 hL hu p q r H'
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hML x hx
      · rw [List.mem_singleton.1 hx]; exact hin
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have sub : ∀ x ∈ M ++ [m], x ∈ m :: L := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_cons_of_mem _ (hML x hx)
        · rw [List.mem_singleton.1 hx]; exact List.mem_cons_self
      have hL' : m < 64 → ∀ x ∈ m :: L, x < 64 := by
        intro hm32 x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hm32
        · exact hL x hx
      have hstep := miss_step hab hbc m L
      rcases hcase with ⟨_, x, hx, y, hy, hxy⟩ | ⟨hop, x, hx, rfl⟩
      · have hm32 : m < 64 := by
          rcases hxy with rfl | rfl
          · exact Nat.and_lt_two_pow x (n := 6) (hL y hy)
          · exact Nat.or_lt_two_pow (n := 6) (hL x hx) (hL y hy)
        have hu' : unreach a b c k' n (m :: L) = true := by
          by_cases hcut : k' + 1 < miss a b c L
          · exact cutTrue (by omega)
          · exact kid hu hcut (cand_mem hx hy hxy hin) hin hm32
        exact ih k' n (m :: L) (M ++ [m]) hF' (by omega) (by omega) sub
          (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h31) (hL' hm32) hu' p q r H'
      · have hm32 : 63 ^^^ x < 64 := Nat.xor_lt_two_pow (n := 6) (by omega) (hL x hx)
        have hPg : ((g :: rest).filter P).length = (rest.filter P).length + 1 := by
          simp [hP g hop]
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hu' : unreach a b c k' n' ((63 ^^^ x) :: L) = true := by
          by_cases hcut : k' + 1 < miss a b c L
          · exact cutTrue (by omega)
          · exact nkid hu hcut (mem_bits.2 (List.mem_map.2 ⟨x, hx, rfl⟩)) hin hm32
        exact ih k' n' ((63 ^^^ x) :: L) (M ++ [63 ^^^ x]) hF' (by omega) (by omega) sub
          (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h31) (hL' hm32) hu' p q r H'

theorem init : ∀ t : Fin 6,
    (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false, true] =
      ([62, 60, 56, 48, 32, 0, 63] : List Nat).map fun x => x.testBit t.val := by
  decide

theorem final (K a b c : Nat) (h : check K a b c = true) :
    ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
      PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
      PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ K ∧
      ∀ t : Fin 6,
        let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
        let w := D.wires xs
        w.getD p.val false = (a : Nat).testBit t.val ∧
        w.getD q.val false = (b : Nat).testBit t.val ∧
        w.getD r.val false = (c : Nat).testBit t.val) := by
  rintro ⟨D, p, q, r, hF, _, hN, hK, H⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hab, hbc⟩, hc⟩, hu⟩ := h
  unfold PEqualNP.NotBracket.notCount at hN
  refine core hab hbc hc _ ?_ D.gates K 2 [62, 60, 56, 48, 32, 0, 63]
    [62, 60, 56, 48, 32, 0, 63] hF hK hN (fun x hx => hx) (by decide) (by decide) (by decide) hu
    p.val q.val r.val ?_
  · intro g hg
    simpa using hg
  intro t
  have h1 := H t
  simp only [Circuit.wires, init t] at h1
  exact h1

end PEqualNP.Outside.L_meta_60415_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem PEqualNP.Outside.L_meta_60415 : ¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (14 : Nat).testBit t.val ∧
    w.getD q.val false = (42 : Nat).testBit t.val ∧
    w.getD r.val false = (50 : Nat).testBit t.val) :=
  PEqualNP.Outside.L_meta_60415_aux.final 7 14 42 50 (by decide +kernel)
