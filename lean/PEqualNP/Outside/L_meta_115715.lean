import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115715

open PEqualNP.UniformTemplate

def rulesS : List Rule :=
  [.E 1 2, .eq 1 2, .eq 1 3, .eq 2 3, .or 1 2, .or 3 4, .or 5 6, .not 7, .ex 2 8, .ex 1 9, .not 10, .ex 3 11, .ex 3 10]

def rulesD : List Rule :=
  [.prev 17, .prev 14, .prev 15, .not 16, .not 12, .or 14 18, .and 13 19, .and 1 1, .and 1 1, .or 15 20]

def rules : List Rule := rulesS ++ rulesD

theorem short : rules.length ≤ 23 := by decide

theorem formed : WellFormed 3 false rules = true := by decide +kernel

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

theorem eval_static (n r m : Nat) (p q cur : List Nat) (rl : Rule) (h : noPrev rl = true) :
    evalRule n r m p cur rl = evalRule n r m q cur rl := by
  cases rl <;> first | rfl | exact Bool.noConfusion h

theorem fold_static (n r m : Nat) (p q : List Nat) : ∀ (rs : List Rule), rs.all noPrev = true →
    ∀ cur : List Nat, rs.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons x rest ih =>
    intro h cur
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, eval_static n r m p q cur x h.1]
    exact ih h.2 _

theorem quiet : rulesS.all noPrev = true := by decide

def sv (n m : Nat) : List Nat := rulesS.foldl (fun cur rl => cur ++ [evalRule n 3 m [] cur rl]) []

def fr (n m : Nat) (v s : List Nat) : List Nat :=
  rulesD.foldl (fun cur rl => cur ++ [evalRule n 3 m s cur rl]) v

theorem round_split (n m : Nat) (s : List Nat) :
    PEqualNP.UniformTemplate.round n 3 m rules s = fr n m (sv n m) s := by
  unfold PEqualNP.UniformTemplate.round rules fr sv
  rw [List.foldl_append, fold_static n 3 m s [] rulesS quiet []]

def fi (n m : Nat) (v : List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fi n m v k (fr n m v s)

theorem iter_eq (n m : Nat) : ∀ (k : Nat) (s : List Nat),
    iter n 3 m rules k s = fi n m (sv n m) k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n 3 m rules k (PEqualNP.UniformTemplate.round n 3 m rules s) =
      fi n m (sv n m) k (fr n m (sv n m) s)
    rw [round_split, ih]

theorem fi_add (n m : Nat) (v : List Nat) : ∀ (a b : Nat) (s : List Nat),
    fi n m v (a + b) s = fi n m v b (fi n m v a s) := by
  intro a
  induction a with
  | zero => intro b s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s
    rw [Nat.add_right_comm]
    exact ih b (fr n m v s)

theorem fi_cycle (n m : Nat) (v s : List Nat) (p : Nat) (h : fi n m v p s = s) :
    ∀ q : Nat, fi n m v (q * p) s = s := by
  intro q
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q ih => rw [Nat.succ_mul, fi_add, ih, h]

def pre : Nat := 1
def per : Nat := 6

def okW (n j m : Nat) (v : List Nat) : Bool :=
  (fi n m v per (fi n m v pre (rules.map fun _ => 0)) == fi n m v pre (rules.map fun _ => 0)) &&
    ((getRel (fi n m v j (fi n m v pre (rules.map fun _ => 0))) rules.length == 2 ^ (n ^ 3) - 1) ==
      threeCol n m)

def ok (n j m : Nat) : Bool := okW n j m (sv n m)

theorem ok_answer (n m q j : Nat) (hlen : rules.length * n ^ 3 = pre + q * per + j) (h : ok n j m = true) :
    (answer n 3 m rules == threeCol n m) = true := by
  unfold ok okW at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have hs : answer n 3 m rules =
      (getRel (fi n m (sv n m) j (fi n m (sv n m) pre (rules.map fun _ => 0))) rules.length ==
        2 ^ (n ^ 3) - 1) := by
    unfold answer
    rw [iter_eq, hlen, fi_add, fi_add, fi_cycle n m (sv n m) _ per h.1]
  rw [hs]
  exact h.2

def okRange (n j a b : Nat) : Bool := (List.range' a b).all (ok n j)

theorem joinRange {n j a b c : Nat} (h1 : okRange n j a b = true) (h2 : okRange n j (a + b) c = true) :
    okRange n j a (b + c) = true := by
  unfold okRange at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem allRange (p : Nat → Bool) (M : Nat) (h : ∀ m, m < M → p m = true) : (List.range M).all p = true := by
  rw [List.all_eq_true]
  intro m hm
  exact h m (List.mem_range.mp hm)

theorem side {n j M : Nat} (q : Nat) (hlen : rules.length * n ^ 3 = pre + q * per + j)
    (h : okRange n j 0 M = true) (m : Nat) (hm : m < M) : (answer n 3 m rules == threeCol n m) = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact ok_answer n m q j hlen (h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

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

theorem getD_snoc (l : List Nat) (x : Nat) (i : Nat) :
    (l ++ [x]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then x else 0 := by
  by_cases h1 : i < l.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ h1]
  · simp only [h1, ↓reduceIte]
    have h2 : l.length ≤ i := by omega
    rw [List.getD_append_right _ _ _ _ h2]
    by_cases h3 : i = l.length
    · simp [h3]
    · simp only [h3, ↓reduceIte]
      have h4 : [x].length ≤ i - l.length := by
        simp
        omega
      exact List.getD_eq_default _ _ h4

theorem getD_zeros (l : List Rule) (i : Nat) : ((l.map fun _ => 0).getD i 0) = 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

def sw (k u : Nat) : Nat := if u = k then k + 1 else if u = k + 1 then k else u

def pt (k t : Nat) : Nat := sw k (t % 5) + 5 * sw k (t / 5 % 5) + 25 * sw k (t / 25)

def pc (k c : Nat) : Nat := (List.range 5).foldl (fun acc w => acc + dig 3 c (sw k w + 1) * 3 ^ w) 0

theorem fSw : ∀ k : Nat, k < 4 → ∀ u : Nat, u < 5 → sw k u < 5 ∧ sw k (sw k u) = u := by decide +kernel

theorem fSwInj : ∀ k : Nat, k < 4 → ∀ u : Nat, u < 5 → ∀ v : Nat, v < 5 →
    (sw k u == sw k v) = (u == v) := by decide +kernel

theorem fDig : ∀ k : Nat, k < 4 → ∀ t : Nat, t < 125 → ∀ a : Nat, a < 3 →
    dig 5 (pt k t) (a + 1) = sw k (dig 5 t (a + 1)) ∧ dig 5 t (a + 1) < 5 := by decide +kernel

theorem fPt : ∀ k : Nat, k < 4 → ∀ t : Nat, t < 125 → pt k t < 125 ∧ pt k (pt k t) = t := by
  decide +kernel

theorem fSet : ∀ k : Nat, k < 4 → ∀ t : Nat, t < 125 → ∀ a : Nat, a < 3 → ∀ v : Nat, v < 5 →
    setDig 5 t (a + 1) v < 125 ∧ pt k (setDig 5 t (a + 1) v) = setDig 5 (pt k t) (a + 1) (sw k v) := by
  decide +kernel

theorem fPc : ∀ k : Nat, k < 4 → ∀ c : Nat, c < 243 → pc k c < 243 ∧
    ∀ u : Nat, u < 5 → dig 3 (pc k c) (sw k u + 1) = dig 3 c (u + 1) := by decide +kernel

def rel (k t t' : Nat) : Bool := decide (t < 125) && (t' == pt k t)

theorem rel_spec (k t t' : Nat) (h : rel k t t' = true) : t < 125 ∧ t' = pt k t := by
  unfold rel at h
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem rel_mk (k t : Nat) (h : t < 125) : rel k t (pt k t) = true := by
  unfold rel
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h, rfl⟩

def Sim (k x y : Nat) : Prop :=
  (∀ t t', rel k t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, 125 ≤ t → x.testBit t = false) ∧ (∀ t, 125 ≤ t → y.testBit t = false)

def Inv (k : Nat) (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim k (s1.getD i 0) (s2.getD i 0)

theorem sim_zero (k : Nat) : Sim k 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem okAll : ∀ rl ∈ rules, okRule rl = true := by decide

theorem sim_mask (k : Nat) (hk : k < 4) (p q : Nat → Bool)
    (h : ∀ t t', rel k t t' = true → p t = q t') : Sim k (maskOf 125 p) (maskOf 125 q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_spec k t t' hr
    have h2 : t' < 125 := by rw [hl.2]; exact (fPt k hk t hl.1).1
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, h2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 125 := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 125 := by omega
    simp [h1]

theorem sim_step (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 c1 c2 : List Nat) (hp : Inv k p1 p2) (hc : Inv k c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim k (evalRule 5 3 m1 p1 c1 rl) (evalRule 5 3 m2 p2 c2 rl) := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask k hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec k t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ha := fDig k hk t ht a' (by omega)
    have hb := fDig k hk t ht b' (by omega)
    rw [ha.1, hb.1]
    exact (hiso _ ha.2 _ hb.2).symm
  | eq a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask k hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec k t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have ha := fDig k hk t ht a' (by omega)
    have hb := fDig k hk t ht b' (by omega)
    rw [ha.1, hb.1]
    exact (fSwInj k hk _ ha.2 _ hb.2).symm
  | lt a b => simp [okRule] at hok
  | and i j =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hj := hc.2 (j - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_and, Nat.testBit_and, hi.1 t t' hr, hj.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_and, hi.2.1 t ht, hj.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_and, hi.2.2 t ht, hj.2.2 t ht]
      rfl
  | or i j =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hj := hc.2 (j - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_or, Nat.testBit_or, hi.1 t t' hr, hj.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_or, hi.2.1 t ht, hj.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_or, hi.2.2 t ht, hj.2.2 t ht]
      rfl
  | not i =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      have hl := rel_spec k t t' hr
      have h2 : t' < 125 := by rw [hl.2]; exact (fPt k hk t hl.1).1
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, h2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < 125 := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < 125 := by omega
      simp [h1]
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at hok
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    apply sim_mask k hk
    intro t t' hr
    obtain ⟨ht, rfl⟩ := rel_spec k t t' hr
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      have hs := fSet k hk t ht a' (by omega) v (List.mem_range.mp hv)
      have hr' := rel_mk k _ hs.1
      rw [hs.2] at hr'
      exact ⟨sw k v, List.mem_range.mpr (fSw k hk v (List.mem_range.mp hv)).1, by
        rw [← hi.1 _ _ hr']; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      have hw := fSw k hk v' (List.mem_range.mp hv')
      have hs := fSet k hk t ht a' (by omega) (sw k v') hw.1
      have hr' := rel_mk k _ hs.1
      rw [hs.2, hw.2] at hr'
      exact ⟨sw k v', List.mem_range.mpr hw.1, by rw [hi.1 _ _ hr']; exact hb⟩
  | prev i =>
    unfold evalRule getRel
    exact hp.2 (i - 1)

theorem inv_snoc (k : Nat) (c1 c2 : List Nat) (x y : Nat) (hc : Inv k c1 c2) (hxy : Sim k x y) :
    Inv k (c1 ++ [x]) (c2 ++ [y]) := by
  refine ⟨by simp [hc.1], ?_⟩
  intro i
  rw [getD_snoc, getD_snoc, ← hc.1]
  by_cases h1 : i < c1.length
  · simp only [h1, ↓reduceIte]
    exact hc.2 i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = c1.length
    · simp only [h2, ↓reduceIte]
      exact hxy
    · simp only [h2, ↓reduceIte]
      exact sim_zero k

theorem inv_fold (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 : List Nat) (hp : Inv k p1 p2) : ∀ (rs : List Rule),
    (∀ rl ∈ rs, okRule rl = true) → ∀ c1 c2 : List Nat, Inv k c1 c2 →
    Inv k (rs.foldl (fun cur rl => cur ++ [evalRule 5 3 m1 p1 cur rl]) c1)
      (rs.foldl (fun cur rl => cur ++ [evalRule 5 3 m2 p2 cur rl]) c2) := by
  intro rs
  induction rs with
  | nil => intro _ c1 c2 hc; exact hc
  | cons r rest ih =>
    intro hok c1 c2 hc
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact inv_snoc k c1 c2 _ _ hc
      (sim_step k hk m1 m2 hiso p1 p2 c1 c2 hp hc r (hok r (List.mem_cons_self ..)))

theorem inv_nil (k : Nat) : Inv k [] [] := ⟨rfl, fun i => by simpa using sim_zero k⟩

theorem inv_iter (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) : ∀ (j : Nat)
    (s1 s2 : List Nat), Inv k s1 s2 → Inv k (iter 5 3 m1 rs j s1) (iter 5 3 m2 rs j s2) := by
  intro j
  induction j with
  | zero => intro s1 s2 h; exact h
  | succ j ih =>
    intro s1 s2 h
    unfold iter
    apply ih
    unfold PEqualNP.UniformTemplate.round
    exact inv_fold k hk m1 m2 hiso s1 s2 h rs hok [] [] (inv_nil k)

theorem full_iff (x : Nat) (hx : ∀ t, 125 ≤ t → x.testBit t = false) :
    (x == 2 ^ 5 ^ 3 - 1) = true ↔ ∀ t, t < 125 → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < 125
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem same_answer (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) :
    answer 5 3 m1 rs = answer 5 3 m2 rs := by
  unfold answer
  have hz : Inv k (rs.map fun _ => 0) (rs.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero k⟩
  have hI := inv_iter k hk m1 m2 hiso rs hok (rs.length * 5 ^ 3) _ _ hz
  have hs := hI.2 (rs.length - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff _ hs.2.1, full_iff _ hs.2.2]
  constructor
  · intro h t' ht'
    have hp := fPt k hk t' ht'
    have hr := rel_mk k (pt k t') hp.1
    rw [hp.2] at hr
    rw [← hs.1 _ _ hr]
    exact h _ hp.1
  · intro h t ht
    rw [hs.1 t (pt k t) (rel_mk k t ht)]
    exact h _ (fPt k hk t ht).1

theorem col_imp (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol 5 m1 = true → threeCol 5 m2 = true := by
  unfold threeCol
  rw [List.any_eq_true, List.any_eq_true]
  rintro ⟨c, hc, hall⟩
  have hc' : c < 243 := List.mem_range.mp hc
  have hp := fPc k hk c hc'
  refine ⟨pc k c, List.mem_range.mpr hp.1, ?_⟩
  rw [List.all_eq_true]
  intro u' hu'
  rw [List.all_eq_true]
  intro v' hv'
  have su := fSw k hk u' (List.mem_range.mp hu')
  have sv' := fSw k hk v' (List.mem_range.mp hv')
  rw [List.all_eq_true] at hall
  have h1 := hall (sw k u') (List.mem_range.mpr su.1)
  rw [List.all_eq_true] at h1
  have h2 := h1 (sw k v') (List.mem_range.mpr sv'.1)
  have e1 := hiso (sw k u') su.1 (sw k v') sv'.1
  rw [su.2, sv'.2] at e1
  have d1 := hp.2 (sw k u') su.1
  have d2 := hp.2 (sw k v') sv'.1
  rw [su.2] at d1
  rw [sv'.2] at d2
  rw [e1, d1, d2]
  exact h2

theorem col_eq (k : Nat) (hk : k < 4) (m1 m2 : Nat)
    (hiso : ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol 5 m1 = threeCol 5 m2 := by
  rw [Bool.eq_iff_iff]
  refine ⟨col_imp k hk m1 m2 hiso, col_imp k hk m2 m1 ?_⟩
  intro u hu v hv
  have hu' := fSw k hk u hu
  have hv' := fSw k hk v hv
  have h := hiso (sw k u) hu'.1 (sw k v) hv'.1
  rw [hu'.2, hv'.2] at h
  exact h.symm

def iso (k m1 m2 : Nat) : Bool :=
  (List.range 5).all fun u => (List.range 5).all fun v => adj m2 (sw k u) (sw k v) == adj m1 u v

theorem iso_spec (k m1 m2 : Nat) (h : iso k m1 m2 = true) :
    ∀ u, u < 5 → ∀ v, v < 5 → adj m2 (sw k u) (sw k v) = adj m1 u v := by
  intro u hu v hv
  unfold iso at h
  rw [List.all_eq_true] at h
  have h1 := h u (List.mem_range.mpr hu)
  rw [List.all_eq_true] at h1
  exact beq_iff_eq.mp (h1 v (List.mem_range.mpr hv))

def tm (k m : Nat) : Nat :=
  (List.range 5).foldl (fun acc v => (List.range v).foldl
    (fun acc u => if adj m (sw k u) (sw k v) then acc ||| (1 <<< pairIdx u v) else acc) acc) 0

def withNat (x : Nat) (f : Nat → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y + 1 => f (y + 1)

theorem withNat_eq (x : Nat) (f : Nat → Bool) : withNat x f = f x := by
  cases x <;> rfl

noncomputable def c0 : { _u : Unit // okRange 1 4 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 2 3 0 2 = true } := ⟨c0.1, by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 3 2 0 8 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 4 1 0 32 = true } := ⟨c2.1, by decide +kernel⟩

noncomputable def c4 : { _u : Unit // okRange 4 1 0 64 = true } :=
  ⟨(), joinRange (a := 0) (b := 32) (c := 32) c3.2 (by decide +kernel)⟩

def cert (m : Nat) : Bool :=
  ((List.range 4).any fun k => withNat (tm k m) fun m2 => decide (m2 < m) && iso k m2 m) || ok 5 0 m

def certRange (a b : Nat) : Bool := (List.range' a b).all cert

theorem joinCert {a b c : Nat} (h1 : certRange a b = true) (h2 : certRange (a + b) c = true) :
    certRange a (b + c) = true := by
  unfold certRange at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem good_of_cert (M : Nat) (h : certRange 0 M = true) :
    ∀ m, m < M → (answer 5 3 m rules == threeCol 5 m) = true := by
  unfold certRange at h
  rw [List.all_eq_true] at h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hc := h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    unfold cert at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [List.any_eq_true] at hc
      obtain ⟨k, hk, hb⟩ := hc
      rw [withNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
      have hk4 := List.mem_range.mp hk
      have hg := ih (tm k m) hb.1 (by omega)
      have hi := iso_spec k (tm k m) m hb.2
      rw [← same_answer k hk4 (tm k m) m hi rules okAll, ← col_eq k hk4 (tm k m) m hi]
      exact hg
    · exact ok_answer 5 m 479 0 (by decide) hc

noncomputable def c5 : { _u : Unit // certRange 0 128 = true } := ⟨c4.1, by decide +kernel⟩

noncomputable def c6 : { _u : Unit // certRange 0 256 = true } :=
  ⟨(), joinCert (a := 0) (b := 128) (c := 128) c5.2 (by decide +kernel)⟩

noncomputable def c7 : { _u : Unit // certRange 0 384 = true } :=
  ⟨(), joinCert (a := 0) (b := 256) (c := 128) c6.2 (by decide +kernel)⟩

noncomputable def c8 : { _u : Unit // certRange 0 512 = true } :=
  ⟨(), joinCert (a := 0) (b := 384) (c := 128) c7.2 (by decide +kernel)⟩

noncomputable def c9 : { _u : Unit // certRange 0 640 = true } :=
  ⟨(), joinCert (a := 0) (b := 512) (c := 128) c8.2 (by decide +kernel)⟩

noncomputable def c10 : { _u : Unit // certRange 0 768 = true } :=
  ⟨(), joinCert (a := 0) (b := 640) (c := 128) c9.2 (by decide +kernel)⟩

noncomputable def c11 : { _u : Unit // certRange 0 896 = true } :=
  ⟨(), joinCert (a := 0) (b := 768) (c := 128) c10.2 (by decide +kernel)⟩

noncomputable def c12 : { _u : Unit // certRange 0 1024 = true } :=
  ⟨(), joinCert (a := 0) (b := 896) (c := 128) c11.2 (by decide +kernel)⟩

theorem right : rightTo 5 3 rules = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact allRange _ _ (fun m hm => side 3 (by decide) c0.2 m hm)
  · exact allRange _ _ (fun m hm => side 30 (by decide) c1.2 m hm)
  · exact allRange _ _ (fun m hm => side 103 (by decide) c2.2 m hm)
  · exact allRange _ _ (fun m hm => side 245 (by decide) c4.2 m hm)
  · exact allRange _ _ (fun m hm => good_of_cert 1024 c12.2 m hm)

end PEqualNP.Outside.L_meta_115715

theorem PEqualNP.Outside.L_meta_115715 : (∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 23 ∧ PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 5 3 rules = true) :=
  ⟨PEqualNP.Outside.L_meta_115715.rules, PEqualNP.Outside.L_meta_115715.short, PEqualNP.Outside.L_meta_115715.formed, PEqualNP.Outside.L_meta_115715.right⟩
