import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119916

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

theorem maskOf_and (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_or (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  cases a <;> cases b <;> rfl

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    have h1 : (maskOf N p).testBit t = (2 ^ N - 1).testBit t := by rw [h]
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one] at h1
    simpa [ht] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

theorem pair_mod (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) % n = d1 := by
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h1

theorem pair_div (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) / n = d2 := by
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.div_eq_of_lt h1]
  rfl

def run (n r m : Nat) (prv : List Nat) (rs : List Rule) (cur : List Nat) : List Nat :=
  rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur

theorem run_append (n r m : Nat) (prv : List Nat) (A B : List Rule) (cur : List Nat) :
    run n r m prv (A ++ B) cur = run n r m prv B (run n r m prv A cur) := by
  unfold run
  rw [List.foldl_append]

theorem run_one (n r m : Nat) (prv : List Nat) (rl : Rule) (cur : List Nat) :
    run n r m prv [rl] cur = cur ++ [evalRule n r m prv cur rl] := rfl

theorem run_length (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    (run n r m prv rs cur).length = cur.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro cur; rfl
  | cons x rest ih =>
    intro cur
    show (run n r m prv rest (cur ++ [evalRule n r m prv cur x])).length = _
    rw [ih]
    simp
    omega

theorem getRel_keep (cur : List Nat) (x i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ cur.length) :
    getRel (cur ++ [x]) i = getRel cur i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getRel_last (cur : List Nat) (x i : Nat) (h : i = cur.length + 1) :
    getRel (cur ++ [x]) i = x := by
  subst h
  unfold getRel
  simp

theorem run_keep (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat) (i : Nat),
    1 ≤ i → i ≤ cur.length → getRel (run n r m prv rs cur) i = getRel cur i := by
  intro rs
  induction rs with
  | nil => intro cur i _ _; rfl
  | cons x rest ih =>
    intro cur i h1 h2
    show getRel (run n r m prv rest (cur ++ [evalRule n r m prv cur x])) i = _
    rw [ih _ i h1 (by simp; omega), getRel_keep _ _ _ h1 h2]

theorem wf_append (r d : Nat) (o : Bool) : ∀ (A B : List Rule) (j : Nat),
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  intro A
  induction A with
  | nil => intro B j; simp [wfAux]
  | cons a A ih =>
    intro B j
    have e : j + (a :: A).length = j + 1 + A.length := by simp; omega
    rw [e, List.cons_append]
    simp only [wfAux, ih, Bool.and_assoc]

def Good (r : Nat) (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Bool) : Prop :=
  1 ≤ L ∧ (∀ off, (c off).length = L) ∧ (∀ d off, wfAux r d false off (c off) = true) ∧
  (∀ n m prv cur, getRel (run n r m prv (c (List.length cur)) cur) (cur.length + L) = maskOf (n ^ r) (s n m))

theorem good_congr {r : Nat} (c : Nat → List Rule) (L : Nat) (s s' : Nat → Nat → Nat → Bool)
    (h : Good r c L s) (hs : ∀ n m t, t < n ^ r → s n m t = s' n m t) : Good r c L s' := by
  obtain ⟨p, l, w, e⟩ := h
  refine ⟨p, l, w, ?_⟩
  intro n m prv cur
  rw [e n m prv cur]
  exact maskOf_congr _ _ _ (fun t ht => hs n m t ht)

theorem good_len {r : Nat} (c : Nat → List Rule) (L L' : Nat) (s : Nat → Nat → Nat → Bool)
    (h : Good r c L s) (e : L = L') : Good r c L' s := by
  subst e
  exact h

theorem good_atom {r : Nat} (rl : Rule) (s : Nat → Nat → Nat → Bool)
    (hw : ∀ d off, wfAux r d false off [rl] = true)
    (hs : ∀ n m prv cur, evalRule n r m prv cur rl = maskOf (n ^ r) (s n m)) :
    Good r (fun _ => [rl]) 1 s := by
  refine ⟨le_refl 1, fun _ => rfl, hw, ?_⟩
  intro n m prv cur
  show getRel (run n r m prv [rl] cur) (cur.length + 1) = _
  rw [run_one, getRel_last _ _ _ rfl, hs n m prv cur]

def cBin (op : Nat → Nat → Rule) (c1 c2 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ c2 (off + (c1 off).length) ++
    [op (off + (c1 off).length) (off + (c1 off).length + (c2 (off + (c1 off).length)).length)]

def cUn (op : Nat → Rule) (c1 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ [op (off + (c1 off).length)]

theorem good_bin {r : Nat} (op : Nat → Nat → Rule) (f : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hw : ∀ d j i k, 1 ≤ i → i ≤ j → 1 ≤ k → k ≤ j → wfAux r d false j [op i k] = true)
    (he : ∀ n m prv cur i k, evalRule n r m prv cur (op i k) = f (getRel cur i) (getRel cur k))
    (hf : ∀ M s1 s2, f (maskOf M s1) (maskOf M s2) = maskOf M (fun t => b (s1 t) (s2 t)))
    (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cBin op c1 c2) (L1 + L2 + 1) (fun n m t => b (s1 n m t) (s2 n m t)) := by
  obtain ⟨p1, l1, w1, e1⟩ := h1
  obtain ⟨p2, l2, w2, e2⟩ := h2
  have hc : ∀ off, cBin op c1 c2 off =
      c1 off ++ c2 (off + L1) ++ [op (off + L1) (off + L1 + L2)] := by
    intro off
    unfold cBin
    rw [l1, l2]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro off
    rw [hc]
    simp [l1, l2]
    omega
  · intro d off
    rw [hc, wf_append, wf_append, w1, l1, w2, List.length_append, l1, l2]
    exact hw d _ _ _ (by omega) (by omega) (by omega) (by omega)
  · intro n m prv cur
    rw [hc, run_append, run_append, run_one]
    have len1 : (run n r m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur
    have v2 := e2 n m prv (run n r m prv (c1 cur.length) cur)
    rw [len1] at v2
    have len2 : (run n r m prv (c2 (cur.length + L1)) (run n r m prv (c1 cur.length) cur)).length =
        cur.length + L1 + L2 := by
      rw [run_length, len1, l2]
    have v1' : getRel (run n r m prv (c2 (cur.length + L1)) (run n r m prv (c1 cur.length) cur))
        (cur.length + L1) = maskOf (n ^ r) (s1 n m) := by
      rw [run_keep n r m prv _ _ _ (by omega) (by omega), v1]
    rw [getRel_last _ _ _ (by omega), he, v1', v2, hf]

theorem good_un {r : Nat} (op : Nat → Rule) (f : Nat → Nat → Nat) (b : Bool → Bool)
    (hw : ∀ d j i, 1 ≤ i → i ≤ j → wfAux r d false j [op i] = true)
    (he : ∀ n m prv cur i, evalRule n r m prv cur (op i) = f n (getRel cur i))
    (hf : ∀ n s, f n (maskOf (n ^ r) s) = maskOf (n ^ r) (fun t => b (s t)))
    (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cUn op c1) (L1 + 1) (fun n m t => b (s1 n m t)) := by
  obtain ⟨p1, l1, w1, e1⟩ := h1
  have hc : ∀ off, cUn op c1 off = c1 off ++ [op (off + L1)] := by
    intro off
    unfold cUn
    rw [l1]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro off
    rw [hc]
    simp [l1]
  · intro d off
    rw [hc, wf_append, w1, l1]
    exact hw d _ _ (by omega) (by omega)
  · intro n m prv cur
    rw [hc, run_append, run_one]
    have len1 : (run n r m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur
    rw [getRel_last _ _ _ (by omega), he, v1, hf n _]

def cAnd : (Nat → List Rule) → (Nat → List Rule) → Nat → List Rule := cBin Rule.and
def cOr : (Nat → List Rule) → (Nat → List Rule) → Nat → List Rule := cBin Rule.or
def cNot : (Nat → List Rule) → Nat → List Rule := cUn Rule.not

theorem good_and {r : Nat} (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cAnd c1 c2) (L1 + L2 + 1) (fun n m t => s1 n m t && s2 n m t) := by
  refine good_bin Rule.and (fun x y => x &&& y) (fun x y => x && y) ?_ ?_ ?_ c1 c2 L1 L2 s1 s2 h1 h2
  · intro d j i k h1 h2 h3 h4
    simp [wfAux, h1, h2, h3, h4]
  · intro n m prv cur i k
    rfl
  · intro M s1 s2
    exact maskOf_and _ _ _

theorem good_or {r : Nat} (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cOr c1 c2) (L1 + L2 + 1) (fun n m t => s1 n m t || s2 n m t) := by
  refine good_bin Rule.or (fun x y => x ||| y) (fun x y => x || y) ?_ ?_ ?_ c1 c2 L1 L2 s1 s2 h1 h2
  · intro d j i k h1 h2 h3 h4
    simp [wfAux, h1, h2, h3, h4]
  · intro n m prv cur i k
    rfl
  · intro M s1 s2
    exact maskOf_or _ _ _

theorem good_not {r : Nat} (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cNot c1) (L1 + 1) (fun n m t => !s1 n m t) := by
  refine good_un Rule.not (fun n x => (2 ^ (n ^ r) - 1) ^^^ x) (fun x => !x) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s
    exact maskOf_not _ _

def cTrue : Nat → List Rule := fun _ => [Rule.eq 1 1]
def cE (a b : Nat) : Nat → List Rule := fun _ => [Rule.E a b]

theorem good_true {r : Nat} (hr : 1 ≤ r) : Good r cTrue 1 (fun _ _ _ => true) := by
  apply good_atom
  · intro d off
    simp [wfAux, hr]
  · intro n m prv cur
    show maskOf (n ^ r) (fun t => dig n t 1 == dig n t 1) = _
    apply maskOf_congr
    intro t _
    simp

theorem good_E {r : Nat} (a b : Nat) (ha : 1 ≤ a) (ha' : a ≤ r) (hb : 1 ≤ b) (hb' : b ≤ r) :
    Good r (cE a b) 1 (fun n m t => adj m (dig n t a) (dig n t b)) := by
  apply good_atom
  · intro d off
    simp [wfAux, ha, ha', hb, hb']
  · intro n m prv cur
    rfl

theorem iter_succ (n r m : Nat) (rs : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rs (k + 1) s = PEqualNP.UniformTemplate.round n r m rs (iter n r m rs k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m rs (k + 1) (PEqualNP.UniformTemplate.round n r m rs s) = _
    rw [ih]
    rfl

theorem good_wf {r : Nat} (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Bool)
    (h : Good r c L s) : WellFormed r false (c 0) = true := by
  obtain ⟨p, l, w, e⟩ := h
  unfold WellFormed
  rw [w, Bool.and_true]
  have h1 : (c 0).length = L := l 0
  cases hc : c 0 with
  | nil =>
    rw [hc] at h1
    simp at h1
    omega
  | cons a b => rfl

theorem good_answer {r : Nat} (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Bool)
    (h : Good r c L s) (n m : Nat) (hn : 0 < n) :
    answer n r m (c 0) = (maskOf (n ^ r) (s n m) == 2 ^ (n ^ r) - 1) := by
  obtain ⟨p, l, w, e⟩ := h
  have hpos : 0 < (c 0).length * n ^ r := Nat.mul_pos (by rw [l]; omega) (Nat.pow_pos hn)
  obtain ⟨K, hK⟩ : ∃ K, (c 0).length * n ^ r = K + 1 := ⟨(c 0).length * n ^ r - 1, by omega⟩
  have h1 := e n m (iter n r m (c 0) K ((c 0).map fun _ => 0)) []
  simp only [List.length_nil, Nat.zero_add] at h1
  show (getRel (iter n r m (c 0) ((c 0).length * n ^ r) ((c 0).map fun _ => 0)) (c 0).length ==
    2 ^ (n ^ r) - 1) = _
  rw [hK, iter_succ, l 0]
  show (getRel (run n r m (iter n r m (c 0) K ((c 0).map fun _ => 0)) (c 0) []) L == _) = _
  rw [h1]

def pairOK (c N n m t k : Nat) : Bool :=
  !(adj m (dig n t (k / N + 1)) (dig n t (k % N + 1)) && (dig 3 c (k / N + 1) == dig 3 c (k % N + 1)))

def cPair (c N k : Nat) : Nat → List Rule :=
  if dig 3 c (k / N + 1) = dig 3 c (k % N + 1) then cNot (cE (k / N + 1) (k % N + 1)) else cNot (cE 1 1)

theorem adj_self (m u : Nat) : adj m u u = false := by
  unfold adj
  simp

theorem good_pair {r : Nat} (c N k : Nat) (hN : N ≤ r) (hk : k < N * N) :
    Good r (cPair c N k) 2 (fun n m t => pairOK c N n m t k) := by
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp at hk
    · exact h
  have h1 : k / N < N := Nat.div_lt_of_lt_mul hk
  have h2 : k % N < N := Nat.mod_lt _ hN0
  by_cases hc : dig 3 c (k / N + 1) = dig 3 c (k % N + 1)
  · have e : cPair c N k = cNot (cE (k / N + 1) (k % N + 1)) := by
      unfold cPair
      simp only [hc, ↓reduceIte]
    have hb : (dig 3 c (k / N + 1) == dig 3 c (k % N + 1)) = true := by
      rw [beq_iff_eq]
      exact hc
    rw [e]
    refine good_congr _ _ _ _ (good_not _ _ _ (good_E _ _ (Nat.le_add_left 1 _) (by omega) (Nat.le_add_left 1 _) (by omega))) ?_
    intro n m t _
    unfold pairOK
    rw [hb, Bool.and_true]
  · have e : cPair c N k = cNot (cE 1 1) := by
      unfold cPair
      simp only [hc, ↓reduceIte]
    have hb : (dig 3 c (k / N + 1) == dig 3 c (k % N + 1)) = false := by
      rw [beq_eq_false_iff_ne]
      exact hc
    rw [e]
    refine good_congr _ _ _ _ (good_not _ _ _ (good_E 1 1 (by omega) (by omega) (by omega) (by omega))) ?_
    intro n m t _
    unfold pairOK
    rw [hb, Bool.and_false, adj_self]

def cClause (c N : Nat) : Nat → Nat → List Rule
  | 0 => cTrue
  | K + 1 => cAnd (cClause c N K) (cPair c N K)

theorem good_clause {r : Nat} (hr : 1 ≤ r) (c N : Nat) (hN : N ≤ r) : ∀ K : Nat, K ≤ N * N →
    Good r (cClause c N K) (3 * K + 1) (fun n m t => (List.range K).all fun k => pairOK c N n m t k) := by
  intro K
  induction K with
  | zero =>
    intro _
    exact good_congr _ _ _ _ (good_true hr) (by intros; simp)
  | succ K ih =>
    intro hK
    have h := good_and _ _ _ _ _ _ (ih (by omega)) (good_pair c N K hN (by omega))
    refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by omega)
    intro n m t _
    rw [List.range_succ, List.all_append]
    simp

def cPhi (N : Nat) : Nat → Nat → List Rule
  | 0 => cClause 0 N (N * N)
  | C + 1 => cOr (cPhi N C) (cClause (C + 1) N (N * N))

theorem good_phi {r : Nat} (hr : 1 ≤ r) (N : Nat) (hN : N ≤ r) : ∀ C : Nat,
    Good r (cPhi N C) (C * (3 * (N * N) + 2) + (3 * (N * N) + 1))
      (fun n m t => (List.range (C + 1)).any fun c => (List.range (N * N)).all fun k => pairOK c N n m t k) := by
  intro C
  induction C with
  | zero =>
    refine good_len _ _ _ _ (good_congr _ _ _ _ (good_clause hr 0 N hN (N * N) (le_refl _)) ?_) (by omega)
    intro n m t _
    simp
  | succ C ih =>
    have h := good_or _ _ _ _ _ _ ih (good_clause hr (C + 1) N hN (N * N) (le_refl _))
    refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by ring)
    intro n m t _
    rw [List.range_succ (n := C + 1), List.any_append]
    simp

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem digits (b : Nat) (hb : 0 < b) : ∀ (k : Nat) (f : Nat → Nat), (∀ i, f i < b) →
    ∃ c, c < b ^ k ∧ ∀ i, i < k → dig b c (i + 1) = f i := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact ⟨0, by simp, fun i hi => by omega⟩
  | succ k ih =>
    intro f hf
    obtain ⟨c, hc, hd⟩ := ih (fun i => f (i + 1)) (fun i => hf (i + 1))
    have hd' : ∀ i, i < k → dig b c (i + 1) = f (i + 1) := hd
    refine ⟨f 0 + b * c, ?_, ?_⟩
    · have h1 : b * (c + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hc
      have h2 := hf 0
      rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b]
      rw [Nat.mul_succ] at h1
      omega
    · intro i hi
      unfold dig
      simp only [Nat.add_one_sub_one]
      cases i with
      | zero =>
        rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (hf 0)
      | succ j =>
        have e : (f 0 + b * c) / b ^ (j + 1) = c / b ^ j := by
          rw [Nat.pow_succ, Nat.mul_comm (b ^ j) b, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
            Nat.div_eq_of_lt (hf 0), Nat.zero_add]
        rw [e]
        have h3 := hd' j (by omega)
        unfold dig at h3
        simp only [Nat.add_one_sub_one] at h3
        exact h3

theorem dig_mod (c n u : Nat) (hu : u < n) : dig 3 (c % 3 ^ n) (u + 1) = dig 3 c (u + 1) := by
  unfold dig
  simp only [Nat.add_one_sub_one]
  have e : 3 ^ n = 3 ^ u * 3 ^ (n - u) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, Nat.mod_mul_right_div_self]
  have d : 3 ∣ 3 ^ (n - u) := dvd_pow_self 3 (by omega)
  exact Nat.mod_mod_of_dvd _ d

theorem threeCol_iff (n m : Nat) : threeCol n m = true ↔ ∃ c, c < 3 ^ n ∧
    ∀ u, u < n → ∀ v, v < n → (adj m u v && (dig 3 c (u + 1) == dig 3 c (v + 1))) = false := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']

theorem sem_iff (N r n m : Nat) (hn : 0 < n) (hnN : n ≤ N) (hNr : N ≤ r) :
    (∀ t, t < n ^ r → ((List.range (3 ^ N)).any fun c =>
      (List.range (N * N)).all fun k => pairOK c N n m t k) = true) ↔ threeCol n m = true := by
  rw [threeCol_iff]
  constructor
  · intro h
    obtain ⟨t0, ht0, hd⟩ := digits n hn r (fun i => i % n) (fun i => Nat.mod_lt _ hn)
    have hd' : ∀ i, i < r → dig n t0 (i + 1) = i % n := hd
    have h1 := h t0 ht0
    rw [List.any_eq_true] at h1
    obtain ⟨c, _, hc⟩ := h1
    rw [List.all_eq_true] at hc
    refine ⟨c % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_⟩
    intro u hu v hv
    rw [dig_mod c n u hu, dig_mod c n v hv]
    have hk : N * u + v < N * N := by
      have h3 : N * (u + 1) ≤ N * N := Nat.mul_le_mul_left N (by omega)
      rw [Nat.mul_succ] at h3
      omega
    have h2 := hc (N * u + v) (List.mem_range.mpr hk)
    unfold pairOK at h2
    rw [pair_div N v u (by omega), pair_mod N v u (by omega), hd' u (by omega), hd' v (by omega),
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, Bool.not_eq_true'] at h2
    exact h2
  · rintro ⟨c0, _, hc0⟩ t _
    obtain ⟨c, hc, hd⟩ := digits 3 (by omega) N (fun i => dig 3 c0 (dig n t (i + 1) + 1))
      (fun i => dig_lt 3 _ _ (by omega))
    have hd' : ∀ i, i < N → dig 3 c (i + 1) = dig 3 c0 (dig n t (i + 1) + 1) := hd
    rw [List.any_eq_true]
    refine ⟨c, List.mem_range.mpr hc, ?_⟩
    rw [List.all_eq_true]
    intro k hk
    have hk' := List.mem_range.mp hk
    have hN0 : 0 < N := by omega
    have h1 : k / N < N := Nat.div_lt_of_lt_mul hk'
    have h2 : k % N < N := Nat.mod_lt _ hN0
    unfold pairOK
    rw [hd' _ h1, hd' _ h2, hc0 _ (dig_lt n t (k / N + 1) hn) _ (dig_lt n t (k % N + 1) hn)]
    rfl

theorem main (N r : Nat) (hNr : N ≤ r) : ∃ rules : List Rule,
    rules.length ≤ (3 * N ^ 2 + 2) * 3 ^ N ∧ WellFormed r false rules = true ∧ rightTo N r rules = true := by
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    have hN : N = 0 := by omega
    subst hN
    exact ⟨[Rule.prev 1], by decide, by decide, by decide⟩
  · obtain ⟨P, hP⟩ : ∃ P, 3 ^ N = P + 1 :=
      ⟨3 ^ N - 1, by have h3 : 0 < 3 ^ N := Nat.pow_pos (by omega); omega⟩
    have hg := good_phi hr N hNr P
    refine ⟨cPhi N P 0, ?_, good_wf _ _ _ hg, ?_⟩
    · have e : (3 * (N * N) + 2) * (P + 1) = P * (3 * (N * N) + 2) + (3 * (N * N) + 2) := by ring
      rw [hg.2.1 0, hP, Nat.pow_two, e]
      omega
    · unfold rightTo
      rw [List.all_eq_true]
      intro k hk
      have hk' := List.mem_range.mp hk
      show ((List.range (2 ^ ((k + 1) * (k + 1 - 1) / 2))).all fun m =>
        answer (k + 1) r m (cPhi N P 0) == threeCol (k + 1) m) = true
      rw [List.all_eq_true]
      intro m _
      rw [beq_iff_eq, good_answer _ _ _ hg (k + 1) m (by omega), Bool.eq_iff_iff, maskOf_full, ← hP]
      exact sem_iff N r (k + 1) m (by omega) (by omega) hNr

end PEqualNP.Outside.L_meta_119916

theorem PEqualNP.Outside.L_meta_119916 : (∀ N r : Nat, N ≤ r → ∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ (3 * N ^ 2 + 2) * 3 ^ N ∧ PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ PEqualNP.UniformTemplate.rightTo N r rules = true) :=
  PEqualNP.Outside.L_meta_119916.main
