import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_61779

def full : ℕ := 127
def target : ℕ := 78
def init : List ℕ := [0, 127, 1, 2, 4, 24, 96, 47, 80]

def next (s : List ℕ) : List ℕ :=
  (s.flatMap fun a => (a ^^^ full) :: (s.flatMap fun b => [a &&& b, a ||| b])).eraseDups

def andCandidate (a : ℕ) : Bool := (a &&& target) == target
def orCandidate (a : ℕ) : Bool := (a ||| target) == target

def last (s : List ℕ) : Bool :=
  let as := s.filter andCandidate
  let os := s.filter orCandidate
  s.contains (target ^^^ full) ||
    as.any (fun a => as.any (fun b => (a &&& b) == target)) ||
    os.any (fun a => os.any (fun b => (a ||| b) == target))

def search : ℕ → List ℕ → Bool
  | 0, s => s.contains target
  | 1, s => s.contains target || last s
  | k + 2, s => search (k + 1) s ||
    (next s).any fun a => !s.contains a && search (k + 1) (a :: s)

def lastNew (s : List ℕ) (a : ℕ) : Bool :=
  (a == target) || ((a ^^^ full) == target) ||
    (andCandidate a && (s.filter andCandidate).any (fun b => (a &&& b) == target)) ||
    (orCandidate a && (s.filter orCandidate).any (fun b => (a ||| b) == target))

def fresh (s : List ℕ) : List ℕ := (next s).filter fun a => !s.contains a

def fast : ℕ → List ℕ → Bool
  | 0, s => search 0 s
  | 1, s => search 1 s
  | 2, s => search 1 s || (fresh s).any (lastNew s)
  | k + 3, s => fast (k + 2) s || (fresh s).any fun a => fast (k + 2) (a :: s)

lemma last_new_complete (s : List ℕ) (a : ℕ) (h : search 1 (a :: s) = true) :
    search 1 s = true ∨ lastNew s a = true := by
  simp only [search, last, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons,
    List.any_eq_true, List.mem_filter, beq_iff_eq] at h ⊢
  rcases h with (rfl | h) | (((h | h) | h) | h)
  · exact Or.inr (by simp [lastNew])
  · exact Or.inl (Or.inl h)
  · have he : a ^^^ full = target := by rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact Or.inr (by simp [lastNew, he])
  · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
  · rcases h with ⟨x, ⟨rfl | hx, hxa⟩, y, ⟨rfl | hy, hya⟩, hxy⟩
    · have he : y = target := by simpa using hxy
      exact Or.inr (by simp [lastNew, he])
    · right
      unfold lastNew
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
      exact Or.inl (Or.inr ⟨hxa, y, ⟨hy, hya⟩, hxy⟩)
    · right
      unfold lastNew
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
      exact Or.inl (Or.inr ⟨hya, x, ⟨hx, hxa⟩, by simpa [Nat.land_comm] using hxy⟩)
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨x, ⟨hx, hxa⟩, y, ⟨hy, hya⟩, hxy⟩)))
  · rcases h with ⟨x, ⟨rfl | hx, hxa⟩, y, ⟨rfl | hy, hya⟩, hxy⟩
    · have he : y = target := by simpa using hxy
      exact Or.inr (by simp [lastNew, he])
    · right
      unfold lastNew
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
      exact Or.inr ⟨hxa, y, ⟨hy, hya⟩, hxy⟩
    · right
      unfold lastNew
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
      exact Or.inr ⟨hya, x, ⟨hx, hxa⟩, by simpa [Nat.lor_comm] using hxy⟩
    · exact Or.inl (Or.inr (Or.inr ⟨x, ⟨hx, hxa⟩, y, ⟨hy, hya⟩, hxy⟩))

lemma fast_complete : ∀ (k : ℕ) (s : List ℕ), search k s = true → fast k s = true
  | 0, _, h => h
  | 1, _, h => h
  | 2, s, h => by
    change (search 1 s || (next s).any
      (fun a => !s.contains a && search 1 (a :: s))) = true at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    simp only [fast, Bool.or_eq_true, List.any_eq_true, fresh, List.mem_filter]
    rcases h with h | ⟨a, hn, hz, ha⟩
    · exact Or.inl h
    · rcases last_new_complete s a ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨a, ⟨hn, hz⟩, h⟩
  | k + 3, s, h => by
    change (search (k + 2) s || (next s).any
      (fun a => !s.contains a && search (k + 2) (a :: s))) = true at h
    change (fast (k + 2) s || (fresh s).any
      (fun a => fast (k + 2) (a :: s))) = true
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    simp only [Bool.or_eq_true, List.any_eq_true, fresh, List.mem_filter]
    rcases h with h | ⟨a, hn, hz, ha⟩
    · exact Or.inl (fast_complete (k + 2) s h)
    · exact Or.inr ⟨a, ⟨hn, hz⟩, fast_complete (k + 2) (a :: s) ha⟩

lemma fast_suffices (h : fast 4 init = false) : search 4 init = false := by
  cases e : search 4 init with
  | false => rfl
  | true => exact Bool.noConfusion (h.symm.trans (fast_complete 4 init e))

def allowed (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def value (op : GateOp) (vs : List ℕ) : ℕ :=
  match op with
  | .and => vs.foldr (· &&& ·) full
  | .or => vs.foldr (· ||| ·) 0
  | .not => (vs.headD 0) ^^^ full
  | _ => 0

def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  value g.op (g.inputs.map fun i => w.getD i 0)

def step (w : List ℕ) (g : Gate) : List ℕ := w ++ [evalGate w g]

lemma getD_mem_or_zero (w : List ℕ) (i : ℕ) : w.getD i 0 ∈ w ∨ w.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => simp
  | some a =>
    exact Or.inl (List.mem_of_getElem? h)

lemma getD_mem (w s : List ℕ) (hw : ∀ x ∈ w, x ∈ s) (h0 : 0 ∈ s) (i : ℕ) :
    w.getD i 0 ∈ s := by
  rcases getD_mem_or_zero w i with h | h
  · exact hw _ h
  · rw [h]; exact h0

lemma nextNot (s : List ℕ) {a : ℕ} (ha : a ∈ s) : a ^^^ full ∈ next s := by
  simp only [next, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨a, ha, by simp⟩

lemma nextAnd (s : List ℕ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    a &&& b ∈ next s := by
  simp only [next, List.mem_eraseDups, List.mem_flatMap, List.mem_cons]
  exact ⟨a, ha, Or.inr ⟨b, hb, Or.inl rfl⟩⟩

lemma nextOr (s : List ℕ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    a ||| b ∈ next s := by
  simp only [next, List.mem_eraseDups, List.mem_flatMap, List.mem_cons]
  exact ⟨a, ha, Or.inr ⟨b, hb, Or.inr (Or.inl rfl)⟩⟩

lemma last_of_next (s : List ℕ) (h : target ∈ next s) : last s = true := by
  simp only [next, List.mem_eraseDups, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨a, ha, hn | h⟩ := h
  · have he : target ^^^ full = a := by rw [hn, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp [last, he, ha]
  · obtain ⟨b, hb, h | h⟩ := h
    · have haa : a &&& target = target := by rw [h, ← Nat.land_assoc, Nat.and_self]
      have hbb : b &&& target = target := by
        rw [h, Nat.land_comm a b, ← Nat.land_assoc, Nat.and_self]
      have hlast : ∃ x ∈ s.filter andCandidate, ∃ y ∈ s.filter andCandidate,
          (x &&& y) == target := by
        exact ⟨a, by simp [andCandidate, ha, haa], b, by simp [andCandidate, hb, hbb],
          by simp [← h]⟩
      simp only [last, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl (Or.inr hlast)
    · have haa : a ||| target = target := by rw [h, ← Nat.lor_assoc, Nat.or_self]
      have hbb : b ||| target = target := by
        rw [h, Nat.lor_comm a b, ← Nat.lor_assoc, Nat.or_self]
      have hlast : ∃ x ∈ s.filter orCandidate, ∃ y ∈ s.filter orCandidate,
          (x ||| y) == target := by
        exact ⟨a, by simp [orCandidate, ha, haa], b, by simp [orCandidate, hb, hbb],
          by simp [← h]⟩
      simp only [last, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr hlast

lemma full_absorb (a : ℕ) (ha : a < 128) : a &&& full = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 7
  · have hmask : full.testBit i = true := by
      interval_cases i <;> decide
    rw [hmask, Bool.and_true]
  · have hmax : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hmax), Bool.false_and]

lemma value_bound (g : Gate) (hg : allowed g) (w : List ℕ) (hw : ∀ a ∈ w, a < 128) :
    evalGate w g < 128 := by
  have h : ∀ i, w.getD i 0 < 128 := by
    intro i
    rcases getD_mem_or_zero w i with hi | hi
    · exact hw _ hi
    · rw [hi]
      decide
  obtain ⟨op, hlen⟩ := hg
  rcases g with ⟨p, inputs⟩
  obtain rfl | rfl | rfl := op
  all_goals
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    all_goals try (simp at hlen; done)
    all_goals simp only [evalGate, value, List.map_nil, List.map_cons, List.foldr_nil,
      List.foldr_cons, List.headD_nil, List.headD_cons, Nat.or_zero, Nat.zero_xor]
  · decide
  · exact Nat.and_lt_two_pow _ (by decide : full < 2 ^ 7)
  · exact Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ (by decide : full < 2 ^ 7))
  · decide
  · exact h _
  · exact Nat.or_lt_two_pow (n := 7) (h _) (h _)
  · decide
  · exact Nat.xor_lt_two_pow (n := 7) (h _) (by decide : full < 2 ^ 7)
  · exact Nat.xor_lt_two_pow (n := 7) (h _) (by decide : full < 2 ^ 7)

lemma value_mem (g : Gate) (hg : allowed g) (w s : List ℕ)
    (hw : ∀ a ∈ w, a ∈ s) (hbound : ∀ a ∈ w, a < 128)
    (h0 : 0 ∈ s) (hf : full ∈ s) : evalGate w g ∈ s ∨ evalGate w g ∈ next s := by
  have hm (i : ℕ) := getD_mem w s hw h0 i
  have hb (i : ℕ) : w.getD i 0 < 128 := getD_mem w (List.range 128)
    (by simpa using hbound) (by decide) i |> List.mem_range.mp
  obtain ⟨op, hlen⟩ := hg
  rcases g with ⟨p, inputs⟩
  obtain rfl | rfl | rfl := op
  all_goals
    rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    all_goals try (simp at hlen; done)
    all_goals simp only [evalGate, value, List.map_nil, List.map_cons, List.foldr_nil,
      List.foldr_cons, List.headD_nil, List.headD_cons, Nat.zero_xor, Nat.or_zero]
  · exact Or.inl hf
  · rw [full_absorb _ (hb a)]
    exact Or.inl (hm a)
  · rw [full_absorb _ (hb b)]
    exact Or.inr (nextAnd _ (hm a) (hm b))
  · exact Or.inl h0
  · exact Or.inl (hm a)
  · exact Or.inr (nextOr _ (hm a) (hm b))
  · exact Or.inl hf
  · exact Or.inr (nextNot _ (hm a))
  · exact Or.inr (nextNot _ (hm a))

lemma search_of_target (s : List ℕ) (h : target ∈ s) : ∀ k, search k s = true
  | 0 => by simp [search, h]
  | 1 => by simp [search, h]
  | k + 2 => by simp [search, search_of_target s h (k + 1)]

lemma search_complete (k : ℕ) : ∀ (gs : List Gate) (w s : List ℕ) (out : ℕ),
    gs.length ≤ k → (∀ g ∈ gs, allowed g) →
    (∀ a ∈ w, a ∈ s) → (∀ a ∈ w, a < 128) → 0 ∈ s → full ∈ s →
    (gs.foldl step w).getD out 0 = target → search k s = true := by
  induction k with
  | zero =>
    intro gs w s out hlen _ hw _ h0 _ he
    have hg : gs = [] := by simpa using hlen
    subst gs
    exact search_of_target s (he ▸ getD_mem w s hw h0 out) 0
  | succ k ih =>
    intro gs w s out hlen hg hw hbound h0 hf he
    cases gs with
    | nil => exact search_of_target s (he ▸ getD_mem w s hw h0 out) _
    | cons g gs =>
      have hga : allowed g := hg g (by simp)
      have hgs : ∀ x ∈ gs, allowed x := fun x hx => hg x (by simp [hx])
      have hk : gs.length ≤ k := by simpa using hlen
      have hbound' : ∀ x ∈ step w g, x < 128 := by
        intro x hx
        simp only [step, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hbound _ hx
        · exact value_bound g hga w hbound
      have hval := value_mem g hga w s hw hbound h0 hf
      simp only [List.foldl_cons] at he
      cases k with
      | zero =>
        have hz : gs = [] := by simpa using hk
        subst gs
        change (step w g).getD out 0 = target at he
        rcases getD_mem_or_zero (step w g) out with h | h
        · rw [he] at h
          simp only [step, List.mem_append, List.mem_singleton] at h
          rcases h with h | heq
          · exact search_of_target s (hw _ h) 1
          · rcases hval with hs | hs
            · exact search_of_target s (heq.symm ▸ hs) 1
            · have hh := last_of_next s (heq.symm ▸ hs)
              simp [search, hh]
        · rw [he] at h
          simp [target] at h
      | succ k =>
        by_cases hz : evalGate w g ∈ s
        · have hs : ∀ x ∈ step w g, x ∈ s := by
            intro x hx
            simp only [step, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hw _ hx
            · exact hz
          have hh := ih gs (step w g) s out hk hgs hs hbound' h0 hf he
          simp [search, hh]
        · have hn : evalGate w g ∈ next s := hval.resolve_left hz
          have hs : ∀ x ∈ step w g, x ∈ evalGate w g :: s := by
            intro x hx
            simp only [step, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · simp [hw _ hx]
            · simp
          have hh := ih gs (step w g) (evalGate w g :: s) out hk hgs hs hbound'
            (by simp [h0]) (by simp [hf]) he
          simp only [search, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨_, hn, by simp [hz, hh]⟩

def seed : List ℕ := [1, 2, 4, 24, 96, 47, 80, 0, 0, 0]

def row (p : Fin 7) : Fin 5 := ([0, 1, 2, 3, 3, 4, 4] : List (Fin 5)).getD p.val 0
def col (p : Fin 7) : Fin 5 := ([0, 0, 0, 0, 1, 0, 1] : List (Fin 5)).getD p.val 0

lemma seed_bits (p : Fin 7) : seed.map (fun a => a.testBit p.val) = oneEach (row p) (col p) := by
  fin_cases p <;> decide

lemma full_bits (p : Fin 7) : full.testBit p.val = true := by
  fin_cases p <;> decide

lemma target_bits (p : Fin 7) : target.testBit p.val =
    Nat.testBit 2130976 (5 * (row p).val + (col p).val) := by
  fin_cases p <;> decide

lemma getD_bits (w : List ℕ) (p i : ℕ) :
    (w.getD i 0).testBit p = (w.map fun a => a.testBit p).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

lemma value_bits (g : Gate) (hop : allowed g) (ns : List ℕ) (p : Fin 7) :
    (value g.op ns).testBit p.val = g.op.eval (ns.map fun a => a.testBit p.val) := by
  obtain ha | ho | hn := hop.1
  · rw [ha]
    induction ns with
    | nil => exact full_bits p
    | cons a ns ih =>
      simp [value, GateOp.eval] at ih
      simp [value, GateOp.eval, Nat.testBit_and, ih]
  · rw [ho]
    induction ns with
    | nil => simp [value, GateOp.eval]
    | cons a ns ih =>
      simp [value, GateOp.eval] at ih
      simp [value, GateOp.eval, Nat.testBit_or, ih]
  · rw [hn]
    cases ns <;> simp [value, GateOp.eval, Nat.testBit_xor, full_bits p]

lemma fold_bits (gs : List Gate) (hg : ∀ g ∈ gs, allowed g) (w : List ℕ) (p : Fin 7) :
    (gs.foldl step w).map (fun a => a.testBit p.val) =
      (Circuit.mk gs 0).wires (w.map fun a => a.testBit p.val) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun g hm => hg g (by simp [hm]))]
    unfold Circuit.wires
    simp only [List.foldl_cons, step, List.map_append, List.map_singleton]
    rw [evalGate, value_bits g (hg g (by simp))]
    simp only [List.map_map, Function.comp_def, getD_bits]

lemma fold_bound (gs : List Gate) (hg : ∀ g ∈ gs, allowed g) (w : List ℕ)
    (hw : ∀ a ∈ w, a < 128) : ∀ a ∈ gs.foldl step w, a < 128 := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun g hm => hg g (by simp [hm]))
    intro a ha
    simp only [step, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hw _ ha
    · exact value_bound g (hg g (by simp)) w hw

set_option maxHeartbeats 1500000 in
lemma reject (hno : search 4 init = false) (C : Circuit) (hf : FanInTwo C) (hs : C.size ≤ 4)
    (hr : Represents (fun (i : Fin 5) (j : Fin 5) =>
      Nat.testBit 2130976 (5 * i.val + j.val)) C) : False := by
  have hg : ∀ g ∈ C.gates, allowed g := by
    intro g hm
    obtain ⟨ho, hl⟩ := hf g hm
    exact ⟨by simpa using ho, hl⟩
  have he : (C.gates.foldl step seed).getD C.output 0 = target := by
    have hs' := fold_bound C.gates hg seed (by decide)
    have hb : (C.gates.foldl step seed).getD C.output 0 < 128 := by
      rcases getD_mem_or_zero (C.gates.foldl step seed) C.output with h | h
      · exact hs' _ h
      · rw [h]
        decide
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · let p : Fin 7 := ⟨i, hi⟩
      change ((C.gates.foldl step seed).getD C.output 0).testBit p.val = target.testBit p.val
      rw [getD_bits, fold_bits C.gates hg seed p, seed_bits, target_bits]
      exact hr (row p) (col p)
    · have hmax : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
      rw [Nat.testBit_lt_two_pow (hb.trans_le hmax),
        Nat.testBit_lt_two_pow ((show target < 128 by decide).trans_le hmax)]
  have hyes : search 4 init = true :=
    search_complete 4 C.gates seed init C.output hs hg (by decide) (by decide)
      (by decide) (by decide) he
  exact Bool.noConfusion (hno.symm.trans hyes)

lemma fresh_init : fresh init = [126, 3, 5, 25, 97, 81, 125, 6, 26, 98, 82, 123, 28, 100, 84, 103, 120, 8, 63, 16, 88, 31, 32, 111, 64, 112] := by decide

lemma fast_more (k : ℕ) (s : List ℕ) :
    fast (k + 3) s = (fast (k + 2) s || (fresh s).any fun a => fast (k + 2) (a :: s)) := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma base_ok : fast 3 init = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch126 : fast 3 (126 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch3 : fast 3 (3 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch5 : fast 3 (5 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch25 : fast 3 (25 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch97 : fast 3 (97 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch81 : fast 3 (81 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch125 : fast 3 (125 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch6 : fast 3 (6 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch26 : fast 3 (26 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch98 : fast 3 (98 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch82 : fast 3 (82 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch123 : fast 3 (123 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch28 : fast 3 (28 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch100 : fast 3 (100 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch84 : fast 3 (84 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch103 : fast 3 (103 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch120 : fast 3 (120 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch8 : fast 3 (8 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch63 : fast 3 (63 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch16 : fast 3 (16 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch88 : fast 3 (88 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch31 : fast 3 (31 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch32 : fast 3 (32 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch111 : fast 3 (111 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch64 : fast 3 (64 :: init) = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma branch112 : fast 3 (112 :: init) = false := by decide +kernel

lemma fast_false : fast 4 init = false := by
  rw [fast_more 1 init]
  change (fast 3 init || (fresh init).any (fun a => fast 3 (a :: init))) = false
  rw [base_ok, fresh_init]
  simp only [List.any_cons, List.any_nil, Bool.or_self, branch126, branch3, branch5, branch25, branch97, branch81, branch125,
    branch6, branch26, branch98, branch82, branch123, branch28, branch100,
    branch84, branch103, branch120, branch8, branch63, branch16, branch88,
    branch31, branch32, branch111, branch64, branch112]

lemma search_false : search 4 init = false := fast_suffices fast_false

end PEqualNP.Outside.L_meta_61779

theorem PEqualNP.Outside.L_meta_61779 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 2130976 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hf, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_61779.reject PEqualNP.Outside.L_meta_61779.search_false C hf hs hr
