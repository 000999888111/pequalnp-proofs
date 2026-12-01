import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115714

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

theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [← h v (List.mem_range.mp hv)]; exact hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [h v (List.mem_range.mp hv)]; exact hf⟩

def mk (n r : Nat) (s : Nat → Nat → Bool) : Nat := maskOf (n ^ r) (fun t => s (t % n) (t / n % n))

theorem dig1 (n t : Nat) : dig n t 1 = t % n := by
  unfold dig
  simp

theorem dig2 (n t : Nat) : dig n t 2 = t / n % n := by
  unfold dig
  simp

theorem pair_mod (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) % n = d1 := by
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h1

theorem pair_div (n d1 d2 : Nat) (h1 : d1 < n) : (n * d2 + d1) / n = d2 := by
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.div_eq_of_lt h1]
  rfl

theorem setDig1 (n t v : Nat) : setDig n t 1 v = n * (t / n) + v := by
  unfold setDig
  rw [dig1]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  have h := Nat.div_add_mod t n
  omega

theorem setDig2 (n t v : Nat) : setDig n t 2 v = n * (n * (t / n / n) + v) + t % n := by
  unfold setDig
  rw [dig2]
  simp only [Nat.add_one_sub_one, Nat.pow_one]
  have h1 := Nat.div_add_mod t n
  have h2 := Nat.div_add_mod (t / n) n
  have h3 : n * (t / n) = n * (n * (t / n / n)) + n * (t / n % n) := by
    rw [← Nat.mul_add, h2]
  rw [Nat.mul_add, Nat.mul_comm (t / n % n) n, Nat.mul_comm v n]
  omega

theorem pow_split (n r : Nat) (hr : 2 ≤ r) : n ^ r = n * (n * n ^ (r - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem lt1 (n r t v : Nat) (hr : 2 ≤ r) (ht : t < n ^ r) (hv : v < n) : n * (t / n) + v < n ^ r := by
  rw [pow_split n r hr] at ht ⊢
  have hq : t / n < n * n ^ (r - 2) := Nat.div_lt_of_lt_mul ht
  have h3 : n * (t / n + 1) ≤ n * (n * n ^ (r - 2)) := Nat.mul_le_mul_left n hq
  rw [Nat.mul_succ] at h3
  omega

theorem lt2 (n r t v : Nat) (hr : 2 ≤ r) (hn : 0 < n) (ht : t < n ^ r) (hv : v < n) :
    n * (n * (t / n / n) + v) + t % n < n ^ r := by
  rw [pow_split n r hr] at ht ⊢
  have hq : t / n < n * n ^ (r - 2) := Nat.div_lt_of_lt_mul ht
  have hq2 : t / n / n < n ^ (r - 2) := Nat.div_lt_of_lt_mul hq
  have hm : t % n < n := Nat.mod_lt _ hn
  have a1 : n * (t / n / n + 1) ≤ n * n ^ (r - 2) := Nat.mul_le_mul_left n hq2
  rw [Nat.mul_succ] at a1
  have a2 : n * (n * (t / n / n) + v + 1) ≤ n * (n * n ^ (r - 2)) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_succ] at a2
  omega

theorem mk_congr (n r : Nat) (hn : 0 < n) (s s' : Nat → Nat → Bool)
    (h : ∀ d1 d2, d1 < n → d2 < n → s d1 d2 = s' d1 d2) : mk n r s = mk n r s' := by
  unfold mk
  apply maskOf_congr
  intro t _
  exact h _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)

theorem mk_ex1 (n r : Nat) (hr : 2 ≤ r) (s : Nat → Nat → Bool) :
    maskOf (n ^ r) (fun t => (List.range n).any fun v => (mk n r s).testBit (setDig n t 1 v)) =
      mk n r (fun _ d2 => (List.range n).any fun v => s v d2) := by
  unfold mk
  apply maskOf_congr
  intro t ht
  apply any_range_congr
  intro v hv
  rw [setDig1, testBit_maskOf, pair_mod n v (t / n) hv, pair_div n v (t / n) hv]
  simp [lt1 n r t v hr ht hv]

theorem mk_ex2 (n r : Nat) (hr : 2 ≤ r) (hn : 0 < n) (s : Nat → Nat → Bool) :
    maskOf (n ^ r) (fun t => (List.range n).any fun v => (mk n r s).testBit (setDig n t 2 v)) =
      mk n r (fun d1 _ => (List.range n).any fun v => s d1 v) := by
  unfold mk
  apply maskOf_congr
  intro t ht
  apply any_range_congr
  intro v hv
  have hm : t % n < n := Nat.mod_lt _ hn
  rw [setDig2, testBit_maskOf, pair_mod n (t % n) _ hm, pair_div n (t % n) _ hm,
    pair_mod n v (t / n / n) hv]
  simp [lt2 n r t v hr hn ht hv]

theorem mk_const (n r : Nat) (hn : 0 < n) (b : Bool) : (mk n r (fun _ _ => b) == 2 ^ (n ^ r) - 1) = b := by
  unfold mk
  cases b with
  | true => exact (maskOf_full _ _).mpr (fun _ _ => rfl)
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    have h0 : 0 < n ^ r := Nat.pow_pos hn
    exact Bool.noConfusion ((maskOf_full _ _).mp h 0 h0)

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

def Good (r : Nat) (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Bool) : Prop :=
  1 ≤ L ∧ (∀ off, (c off).length = L) ∧ (∀ d off, wfAux r d true off (c off) = true) ∧
  (∀ n m prv cur, 0 < n → getRel (run n r m prv (c (List.length cur)) cur) (cur.length + L) = mk n r (s n m))

theorem good_congr {r : Nat} (c : Nat → List Rule) (L : Nat) (s s' : Nat → Nat → Nat → Nat → Bool)
    (h : Good r c L s)
    (hs : ∀ n m d1 d2, 0 < n → d1 < n → d2 < n → s n m d1 d2 = s' n m d1 d2) : Good r c L s' := by
  obtain ⟨p, l, w, e⟩ := h
  refine ⟨p, l, w, ?_⟩
  intro n m prv cur hn
  rw [e n m prv cur hn]
  exact mk_congr n r hn _ _ (fun d1 d2 h1 h2 => hs n m d1 d2 hn h1 h2)

theorem good_len {r : Nat} (c : Nat → List Rule) (L L' : Nat) (s : Nat → Nat → Nat → Nat → Bool)
    (h : Good r c L s) (e : L = L') : Good r c L' s := by
  subst e
  exact h

theorem good_atom {r : Nat} (rl : Rule) (s : Nat → Nat → Nat → Nat → Bool)
    (hw : ∀ d off, wfAux r d true off [rl] = true)
    (hs : ∀ n m prv cur, 0 < n → evalRule n r m prv cur rl = mk n r (s n m)) :
    Good r (fun _ => [rl]) 1 s := by
  refine ⟨le_refl 1, fun _ => rfl, hw, ?_⟩
  intro n m prv cur hn
  show getRel (run n r m prv [rl] cur) (cur.length + 1) = _
  rw [run_one, getRel_last _ _ _ rfl, hs n m prv cur hn]

def cBin (op : Nat → Nat → Rule) (c1 c2 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ c2 (off + (c1 off).length) ++
    [op (off + (c1 off).length) (off + (c1 off).length + (c2 (off + (c1 off).length)).length)]

def cUn (op : Nat → Rule) (c1 : Nat → List Rule) : Nat → List Rule := fun off =>
  c1 off ++ [op (off + (c1 off).length)]

theorem good_bin {r : Nat} (op : Nat → Nat → Rule) (f : Nat → Nat → Nat) (b : Bool → Bool → Bool)
    (hw : ∀ d j i k, 1 ≤ i → i ≤ j → 1 ≤ k → k ≤ j → wfAux r d true j [op i k] = true)
    (he : ∀ n m prv cur i k, evalRule n r m prv cur (op i k) = f (getRel cur i) (getRel cur k))
    (hf : ∀ n s1 s2, f (mk n r s1) (mk n r s2) = mk n r (fun d1 d2 => b (s1 d1 d2) (s2 d1 d2)))
    (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cBin op c1 c2) (L1 + L2 + 1) (fun n m d1 d2 => b (s1 n m d1 d2) (s2 n m d1 d2)) := by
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
  · intro n m prv cur hn
    rw [hc, run_append, run_append, run_one]
    have len1 : (run n r m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur hn
    have v2 := e2 n m prv (run n r m prv (c1 cur.length) cur) hn
    rw [len1] at v2
    have len2 : (run n r m prv (c2 (cur.length + L1)) (run n r m prv (c1 cur.length) cur)).length =
        cur.length + L1 + L2 := by
      rw [run_length, len1, l2]
    have v1' : getRel (run n r m prv (c2 (cur.length + L1)) (run n r m prv (c1 cur.length) cur))
        (cur.length + L1) = mk n r (s1 n m) := by
      rw [run_keep n r m prv _ _ _ (by omega) (by omega), v1]
    rw [getRel_last _ _ _ (by omega), he, v1', v2, hf]

theorem good_un {r : Nat} (op : Nat → Rule) (f : Nat → Nat → Nat)
    (b : Nat → (Nat → Nat → Bool) → Nat → Nat → Bool)
    (hw : ∀ d j i, 1 ≤ i → i ≤ j → wfAux r d true j [op i] = true)
    (he : ∀ n m prv cur i, evalRule n r m prv cur (op i) = f n (getRel cur i))
    (hf : ∀ n s, 0 < n → f n (mk n r s) = mk n r (b n s))
    (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cUn op c1) (L1 + 1) (fun n m => b n (s1 n m)) := by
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
  · intro n m prv cur hn
    rw [hc, run_append, run_one]
    have len1 : (run n r m prv (c1 cur.length) cur).length = cur.length + L1 := by
      rw [run_length, l1]
    have v1 := e1 n m prv cur hn
    rw [getRel_last _ _ _ (by omega), he, v1, hf n _ hn]

def cAnd : (Nat → List Rule) → (Nat → List Rule) → Nat → List Rule := cBin Rule.and
def cOr : (Nat → List Rule) → (Nat → List Rule) → Nat → List Rule := cBin Rule.or
def cNot : (Nat → List Rule) → Nat → List Rule := cUn Rule.not
def cEx (a : Nat) : (Nat → List Rule) → Nat → List Rule := cUn (Rule.ex a)

theorem good_and {r : Nat} (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cAnd c1 c2) (L1 + L2 + 1) (fun n m d1 d2 => s1 n m d1 d2 && s2 n m d1 d2) := by
  refine good_bin Rule.and (fun x y => x &&& y) (fun x y => x && y) ?_ ?_ ?_ c1 c2 L1 L2 s1 s2 h1 h2
  · intro d j i k h1 h2 h3 h4
    simp [wfAux, h1, h2, h3, h4]
  · intro n m prv cur i k
    rfl
  · intro n s1 s2
    exact maskOf_and _ _ _

theorem good_or {r : Nat} (c1 c2 : Nat → List Rule) (L1 L2 : Nat) (s1 s2 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) (h2 : Good r c2 L2 s2) :
    Good r (cOr c1 c2) (L1 + L2 + 1) (fun n m d1 d2 => s1 n m d1 d2 || s2 n m d1 d2) := by
  refine good_bin Rule.or (fun x y => x ||| y) (fun x y => x || y) ?_ ?_ ?_ c1 c2 L1 L2 s1 s2 h1 h2
  · intro d j i k h1 h2 h3 h4
    simp [wfAux, h1, h2, h3, h4]
  · intro n m prv cur i k
    rfl
  · intro n s1 s2
    exact maskOf_or _ _ _

theorem good_not {r : Nat} (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cNot c1) (L1 + 1) (fun n m d1 d2 => !s1 n m d1 d2) := by
  refine good_un Rule.not (fun n x => (2 ^ (n ^ r) - 1) ^^^ x) (fun _ s d1 d2 => !s d1 d2)
    ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2]
  · intro n m prv cur i
    rfl
  · intro n s _
    exact maskOf_not _ _

theorem good_ex1 {r : Nat} (hr : 2 ≤ r) (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cEx 1 c1) (L1 + 1) (fun n m _ d2 => (List.range n).any fun v => s1 n m v d2) := by
  refine good_un (Rule.ex 1)
    (fun n x => maskOf (n ^ r) (fun t => (List.range n).any fun v => x.testBit (setDig n t 1 v)))
    (fun n s _ d2 => (List.range n).any fun v => s v d2) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    have h0 : 1 ≤ r := by omega
    simp [wfAux, h1, h2, h0]
  · intro n m prv cur i
    rfl
  · intro n s _
    exact mk_ex1 n r hr s

theorem good_ex2 {r : Nat} (hr : 2 ≤ r) (c1 : Nat → List Rule) (L1 : Nat) (s1 : Nat → Nat → Nat → Nat → Bool)
    (h1 : Good r c1 L1 s1) :
    Good r (cEx 2 c1) (L1 + 1) (fun n m d1 _ => (List.range n).any fun v => s1 n m d1 v) := by
  refine good_un (Rule.ex 2)
    (fun n x => maskOf (n ^ r) (fun t => (List.range n).any fun v => x.testBit (setDig n t 2 v)))
    (fun n s d1 _ => (List.range n).any fun v => s d1 v) ?_ ?_ ?_ c1 L1 s1 h1
  · intro d j i h1 h2
    simp [wfAux, h1, h2, hr]
  · intro n m prv cur i
    rfl
  · intro n s hn
    exact mk_ex2 n r hr hn s

def cTrue : Nat → List Rule := fun _ => [Rule.eq 1 1]
def cFalse : Nat → List Rule := fun _ => [Rule.lt 1 1]
def cE : Nat → List Rule := fun _ => [Rule.E 1 2]
def cLt (a b : Nat) : Nat → List Rule := fun _ => [Rule.lt a b]

theorem good_true {r : Nat} (hr : 2 ≤ r) : Good r cTrue 1 (fun _ _ _ _ => true) := by
  apply good_atom
  · intro d off
    have h1 : 1 ≤ r := by omega
    simp [wfAux, h1]
  · intro n m prv cur hn
    show maskOf (n ^ r) (fun t => dig n t 1 == dig n t 1) = mk n r _
    unfold mk
    apply maskOf_congr
    intro t _
    simp

theorem good_false {r : Nat} (hr : 2 ≤ r) : Good r cFalse 1 (fun _ _ _ _ => false) := by
  apply good_atom
  · intro d off
    have h1 : 1 ≤ r := by omega
    simp [wfAux, h1]
  · intro n m prv cur hn
    show maskOf (n ^ r) (fun t => decide (dig n t 1 < dig n t 1)) = mk n r _
    unfold mk
    apply maskOf_congr
    intro t _
    simp

theorem good_E {r : Nat} (hr : 2 ≤ r) : Good r cE 1 (fun _ m d1 d2 => adj m d1 d2) := by
  apply good_atom
  · intro d off
    have h1 : 1 ≤ r := by omega
    simp [wfAux, h1, hr]
  · intro n m prv cur hn
    show maskOf (n ^ r) (fun t => adj m (dig n t 1) (dig n t 2)) = mk n r _
    unfold mk
    apply maskOf_congr
    intro t ht
    rw [dig1, dig2]

theorem good_lt21 {r : Nat} (hr : 2 ≤ r) : Good r (cLt 2 1) 1 (fun _ _ d1 d2 => decide (d2 < d1)) := by
  apply good_atom
  · intro d off
    have h1 : 1 ≤ r := by omega
    simp [wfAux, h1, hr]
  · intro n m prv cur hn
    show maskOf (n ^ r) (fun t => decide (dig n t 2 < dig n t 1)) = mk n r _
    unfold mk
    apply maskOf_congr
    intro t ht
    rw [dig1, dig2]

theorem good_lt12 {r : Nat} (hr : 2 ≤ r) : Good r (cLt 1 2) 1 (fun _ _ d1 d2 => decide (d1 < d2)) := by
  apply good_atom
  · intro d off
    have h1 : 1 ≤ r := by omega
    simp [wfAux, h1, hr]
  · intro n m prv cur hn
    show maskOf (n ^ r) (fun t => decide (dig n t 1 < dig n t 2)) = mk n r _
    unfold mk
    apply maskOf_congr
    intro t ht
    rw [dig1, dig2]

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

theorem good_wf {r : Nat} (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Bool)
    (h : Good r c L s) : WellFormed r true (c 0) = true := by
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

theorem good_answer {r : Nat} (c : Nat → List Rule) (L : Nat) (s : Nat → Nat → Nat → Nat → Bool)
    (h : Good r c L s) (n m : Nat) (hn : 0 < n) :
    answer n r m (c 0) = (mk n r (s n m) == 2 ^ (n ^ r) - 1) := by
  obtain ⟨p, l, w, e⟩ := h
  have hpos : 0 < (c 0).length * n ^ r := Nat.mul_pos (by rw [l]; omega) (Nat.pow_pos hn)
  obtain ⟨K, hK⟩ : ∃ K, (c 0).length * n ^ r = K + 1 := ⟨(c 0).length * n ^ r - 1, by omega⟩
  have h1 := e n m (iter n r m (c 0) K ((c 0).map fun _ => 0)) [] hn
  simp only [List.length_nil, Nat.zero_add] at h1
  show (getRel (iter n r m (c 0) ((c 0).length * n ^ r) ((c 0).map fun _ => 0)) (c 0).length ==
    2 ^ (n ^ r) - 1) = _
  rw [hK, iter_succ, l 0]
  show (getRel (run n r m (iter n r m (c 0) K ((c 0).map fun _ => 0)) (c 0) []) L == _) = _
  rw [h1]

def pick (a : Bool) (d1 d2 : Nat) : Nat := cond a d2 d1

def cGe : Nat → Bool → Nat → List Rule
  | 0, _ => cTrue
  | i + 1, false => cEx 2 (cAnd (cLt 2 1) (cGe i true))
  | i + 1, true => cEx 1 (cAnd (cLt 1 2) (cGe i false))

theorem any_lt_ge (n i d : Nat) (hd : d < n) :
    ((List.range n).any fun v => decide (v < d) && decide (i ≤ v)) = decide (i + 1 ≤ d) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, _, hv⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
    omega
  · intro h
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega

theorem good_ge {r : Nat} (hr : 2 ≤ r) : ∀ (i : Nat) (a : Bool),
    Good r (cGe i a) (3 * i + 1) (fun _ _ d1 d2 => decide (i ≤ pick a d1 d2)) := by
  intro i
  induction i with
  | zero =>
    intro a
    exact good_congr _ _ _ _ (good_true hr) (by intros; simp)
  | succ i ih =>
    intro a
    cases a with
    | false =>
      have h := good_ex2 hr _ _ _ (good_and _ _ _ _ _ _ (good_lt21 hr) (ih true))
      refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by omega)
      intro n m d1 d2 hn h1 h2
      exact any_lt_ge n i d1 h1
    | true =>
      have h := good_ex1 hr _ _ _ (good_and _ _ _ _ _ _ (good_lt12 hr) (ih false))
      refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by omega)
      intro n m d1 d2 hn h1 h2
      exact any_lt_ge n i d2 h2

def cPos (i : Nat) (a : Bool) : Nat → List Rule := cAnd (cGe i a) (cNot (cGe (i + 1) a))

theorem good_pos {r : Nat} (hr : 2 ≤ r) (i : Nat) (a : Bool) :
    Good r (cPos i a) (6 * i + 7) (fun _ _ d1 d2 => decide (pick a d1 d2 = i)) := by
  have h := good_and _ _ _ _ _ _ (good_ge hr i a) (good_not _ _ _ (good_ge hr (i + 1) a))
  refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by omega)
  intro n m d1 d2 _ _ _
  generalize pick a d1 d2 = x
  by_cases h1 : x = i
  · subst h1
    simp
  · by_cases h2 : i ≤ x
    · have h3 : i + 1 ≤ x := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

def cCol (c k : Nat) (a : Bool) : Nat → Nat → List Rule
  | 0 => cFalse
  | N + 1 => if dig 3 c (N + 1) = k then cOr (cCol c k a N) (cPos N a) else cCol c k a N

def colLen (c k : Nat) : Nat → Nat
  | 0 => 1
  | N + 1 => if dig 3 c (N + 1) = k then colLen c k N + (6 * N + 7) + 1 else colLen c k N

theorem good_col {r : Nat} (hr : 2 ≤ r) (c k : Nat) (a : Bool) : ∀ N : Nat, Good r (cCol c k a N) (colLen c k N)
    (fun _ _ d1 d2 => decide (pick a d1 d2 < N) && (dig 3 c (pick a d1 d2 + 1) == k)) := by
  intro N
  induction N with
  | zero => exact good_congr _ _ _ _ (good_false hr) (by intros; simp)
  | succ N ih =>
    by_cases hk : dig 3 c (N + 1) = k
    · have e1 : cCol c k a (N + 1) = cOr (cCol c k a N) (cPos N a) := by
        simp only [cCol, hk, ↓reduceIte]
      have e2 : colLen c k (N + 1) = colLen c k N + (6 * N + 7) + 1 := by
        simp only [colLen, hk, ↓reduceIte]
      rw [e1, e2]
      refine good_congr _ _ _ _ (good_or _ _ _ _ _ _ ih (good_pos hr N a)) ?_
      intro n m d1 d2 _ _ _
      generalize pick a d1 d2 = x
      by_cases h1 : x = N
      · subst h1
        simp [hk]
      · by_cases h2 : x < N
        · have h3 : x < N + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ x < N + 1 := by omega
          simp [h1, h2, h3]
    · have e1 : cCol c k a (N + 1) = cCol c k a N := by
        simp only [cCol, hk, ↓reduceIte]
      have e2 : colLen c k (N + 1) = colLen c k N := by
        simp only [colLen, hk, ↓reduceIte]
      rw [e1, e2]
      refine good_congr _ _ _ _ ih ?_
      intro n m d1 d2 _ _ _
      generalize pick a d1 d2 = x
      by_cases h1 : x = N
      · subst h1
        simp [hk]
      · by_cases h2 : x < N
        · have h3 : x < N + 1 := by omega
          simp [h2, h3]
        · have h3 : ¬ x < N + 1 := by omega
          simp [h2, h3]

theorem colLen_sum (c : Nat) : ∀ N : Nat,
    colLen c 0 N + colLen c 1 N + colLen c 2 N = 3 * N ^ 2 + 5 * N + 3 := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    have hd : dig 3 c (N + 1) < 3 := Nat.mod_lt _ (by omega)
    have e : 3 * (N + 1) ^ 2 + 5 * (N + 1) + 3 = 3 * N ^ 2 + 5 * N + 3 + (6 * N + 8) := by ring
    rw [e, ← ih]
    simp only [colLen]
    generalize dig 3 c (N + 1) = x at hd
    interval_cases x <;> simp <;> omega

def cSame (c N : Nat) : Nat → List Rule :=
  cOr (cOr (cAnd (cCol c 0 false N) (cCol c 0 true N)) (cAnd (cCol c 1 false N) (cCol c 1 true N)))
    (cAnd (cCol c 2 false N) (cCol c 2 true N))

theorem same3 (a1 a2 : Bool) (x y : Nat) (hx : x < 3) (hy : y < 3) :
    ((a1 && (x == 0)) && (a2 && (y == 0)) || (a1 && (x == 1)) && (a2 && (y == 1)) ||
      (a1 && (x == 2)) && (a2 && (y == 2))) = (a1 && a2 && (x == y)) := by
  interval_cases x <;> interval_cases y <;> cases a1 <;> cases a2 <;> rfl

theorem good_same {r : Nat} (hr : 2 ≤ r) (c N : Nat) : Good r (cSame c N) (6 * N ^ 2 + 10 * N + 11)
    (fun _ _ d1 d2 => decide (d1 < N) && decide (d2 < N) && (dig 3 c (d1 + 1) == dig 3 c (d2 + 1))) := by
  have h := good_or _ _ _ _ _ _
    (good_or _ _ _ _ _ _
      (good_and _ _ _ _ _ _ (good_col hr c 0 false N) (good_col hr c 0 true N))
      (good_and _ _ _ _ _ _ (good_col hr c 1 false N) (good_col hr c 1 true N)))
    (good_and _ _ _ _ _ _ (good_col hr c 2 false N) (good_col hr c 2 true N))
  have hl := colLen_sum c N
  refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by omega)
  intro n m d1 d2 _ _ _
  exact same3 _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

def clauseSem (N c n m : Nat) : Bool :=
  !((List.range n).any fun v1 => (List.range n).any fun v2 =>
    adj m v1 v2 && (decide (v1 < N) && decide (v2 < N) && (dig 3 c (v1 + 1) == dig 3 c (v2 + 1))))

def cClause (c N : Nat) : Nat → List Rule := cNot (cEx 1 (cEx 2 (cAnd cE (cSame c N))))

theorem good_clause {r : Nat} (hr : 2 ≤ r) (c N : Nat) :
    Good r (cClause c N) (6 * N ^ 2 + 10 * N + 16) (fun n m _ _ => clauseSem N c n m) := by
  have h := good_not _ _ _ (good_ex1 hr _ _ _ (good_ex2 hr _ _ _ (good_and _ _ _ _ _ _ (good_E hr) (good_same hr c N))))
  exact good_len _ _ _ _ h (by omega)

def cPhi (N : Nat) : Nat → Nat → List Rule
  | 0 => cFalse
  | C + 1 => cOr (cPhi N C) (cClause C N)

theorem good_phi {r : Nat} (hr : 2 ≤ r) (N : Nat) : ∀ C : Nat, Good r (cPhi N C) (C * (6 * N ^ 2 + 10 * N + 17) + 1)
    (fun n m _ _ => (List.range C).any fun c => clauseSem N c n m) := by
  intro C
  induction C with
  | zero => exact good_len _ _ _ _ (good_congr _ _ _ _ (good_false hr) (by intros; simp)) (by omega)
  | succ C ih =>
    have h := good_or _ _ _ _ _ _ ih (good_clause hr C N)
    refine good_len _ _ _ _ (good_congr _ _ _ _ h ?_) (by ring)
    intro n m d1 d2 _ _ _
    rw [List.range_succ, List.any_append]
    simp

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

theorem clause_iff (N c n m : Nat) (hN : n ≤ N) : clauseSem N c n m = true ↔
    ∀ u, u < n → ∀ v, v < n → (adj m u v && (dig 3 c (u + 1) == dig 3 c (v + 1))) = false := by
  unfold clauseSem
  rw [Bool.not_eq_true']
  constructor
  · intro h u hu v hv
    rw [Bool.eq_false_iff]
    intro hne
    rw [Bool.and_eq_true] at hne
    have h1 : ((List.range n).any fun v1 => (List.range n).any fun v2 =>
        adj m v1 v2 && (decide (v1 < N) && decide (v2 < N) &&
          (dig 3 c (v1 + 1) == dig 3 c (v2 + 1)))) = true := by
      rw [List.any_eq_true]
      refine ⟨u, List.mem_range.mpr hu, ?_⟩
      rw [List.any_eq_true]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hne.1, ⟨by omega, by omega⟩, hne.2⟩
    rw [h] at h1
    exact Bool.noConfusion h1
  · intro h
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨u, hu, hany⟩ := hany
    rw [List.any_eq_true] at hany
    obtain ⟨v, hv, hb⟩ := hany
    rw [Bool.and_eq_true, Bool.and_eq_true] at hb
    have h2 := h u (List.mem_range.mp hu) v (List.mem_range.mp hv)
    rw [Bool.eq_false_iff] at h2
    apply h2
    rw [Bool.and_eq_true]
    exact ⟨hb.1, hb.2.2⟩

theorem threeCol_iff (n m : Nat) : threeCol n m = true ↔ ∃ c, c < 3 ^ n ∧
    ∀ u, u < n → ∀ v, v < n → (adj m u v && (dig 3 c (u + 1) == dig 3 c (v + 1))) = false := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']

theorem sem_iff (N n m : Nat) (hN : n ≤ N) :
    ((List.range (3 ^ N)).any fun c => clauseSem N c n m) = threeCol n m := by
  rw [Bool.eq_iff_iff, threeCol_iff, List.any_eq_true]
  constructor
  · rintro ⟨c, _, hc⟩
    rw [clause_iff N c n m hN] at hc
    refine ⟨c % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_⟩
    intro u hu v hv
    rw [dig_mod c n u hu, dig_mod c n v hv]
    exact hc u hu v hv
  · rintro ⟨c, hc, hall⟩
    have h3 : 3 ^ n ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
    exact ⟨c, List.mem_range.mpr (by omega), (clause_iff N c n m hN).mpr hall⟩

theorem main (r : Nat) (hr : 2 ≤ r) (N : Nat) : ∃ rules : List Rule,
    rules.length ≤ (6 * N ^ 2 + 10 * N + 17) * 3 ^ N + 1 ∧ WellFormed r true rules = true ∧
      rightTo N r rules = true := by
  have hg := good_phi hr N (3 ^ N)
  refine ⟨cPhi N (3 ^ N) 0, ?_, good_wf _ _ _ hg, ?_⟩
  · rw [hg.2.1 0, Nat.mul_comm]
  · unfold rightTo
    rw [List.all_eq_true]
    intro k hk
    have hk' := List.mem_range.mp hk
    show ((List.range (2 ^ ((k + 1) * (k + 1 - 1) / 2))).all fun m =>
      answer (k + 1) r m (cPhi N (3 ^ N) 0) == threeCol (k + 1) m) = true
    rw [List.all_eq_true]
    intro m _
    rw [beq_iff_eq, good_answer _ _ _ hg (k + 1) m (by omega), mk_const _ _ (by omega)]
    exact sem_iff N (k + 1) m (by omega)

end PEqualNP.Outside.L_meta_115714

theorem PEqualNP.Outside.L_meta_115714 : (∀ r : ℕ, 2 ≤ r → ∀ N : ℕ, ∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ (6 * N ^ 2 + 10 * N + 17) * 3 ^ N + 1 ∧ PEqualNP.UniformTemplate.WellFormed r true rules = true ∧ PEqualNP.UniformTemplate.rightTo N r rules = true) :=
  PEqualNP.Outside.L_meta_115714.main
