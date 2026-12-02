import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115955

open PEqualNP.UniformTemplate

-- The machinery for the static and periodic split, the vertex swaps and the certificate walk
-- (testBit_maskOf, getD_snoc, sw, pt, pc, Sim, sim_step, same_answer, col_eq, cert) is adapted
-- from the merged L_meta_115715 proof (credit to its author); the template, the fast EXISTS
-- evaluation and the reversed accumulator are new.

def rulesS : List Rule :=
  [
    .E 1 2, .E 1 3, .and 1 2, .E 2 3, .and 3 4, .eq 1 2, .or 1 6, .not 7, .ex 2 8, .not 9, .and 5 10, .eq 2 3,
    .or 4 12, .not 13, .ex 3 14, .not 15, .and 11 16, .eq 1 3, .or 2 18, .not 19, .ex 1 20, .not 21, .and 17 22, .ex 3 23,
    .ex 2 24, .ex 1 25, .and 8 20, .and 14 27, .ex 3 28, .ex 2 29, .ex 1 30, .and 4 27, .and 2 14, .ex 3 33, .and 32 34, .ex 3 35,
    .ex 2 36, .ex 1 37, .and 4 8, .ex 2 39, .not 40, .and 5 41, .not 34, .and 42 43, .ex 3 44, .ex 2 45, .ex 1 46, .ex 2 1,
    .not 48, .and 28 49, .ex 3 4, .not 51, .and 50 52, .ex 1 2, .not 54, .and 53 55, .ex 3 56, .ex 2 57, .ex 1 58, .and 2 8,
    .and 14 60, .not 6, .and 20 62, .ex 1 63, .and 61 64, .and 40 65, .ex 3 66, .ex 2 67, .ex 1 68, .and 1 4, .ex 2 70, .and 28 71,
    .and 43 72, .ex 3 73, .ex 2 74, .ex 1 75, .and 3 12, .not 71, .and 77 78, .ex 3 79, .ex 2 80, .ex 1 81, .and 8 18, .and 14 83,
    .not 64, .and 84 85, .ex 3 86, .ex 2 87, .ex 1 88, .not 1, .not 2, .and 90 91, .ex 1 92, .and 5 93, .and 43 94, .ex 3 95,
    .ex 2 96, .ex 1 97, .and 4 60, .and 85 99, .and 34 100, .ex 3 101, .ex 2 102, .ex 1 103, .not 26, .not 31, .not 38, .and 106 107,
    .and 47 108, .not 109, .not 59, .and 47 111, .not 69, .and 112 113, .not 76, .and 114 115, .not 82, .and 116 117, .and 107 118, .and 89 114,
    .and 98 120, .and 115 121, .and 82 122, .or 119 123, .and 104 114, .and 98 125, .or 124 126, .and 38 112, .and 115 128, .and 106 129, .and 82 130, .and 113 131,
    .or 127 132, .and 89 112, .and 38 134, .and 106 135, .and 82 136, .or 133 137, .and 111 117, .and 47 139, .and 104 140, .and 113 141, .or 138 142, .and 106 111,
    .and 117 144, .and 38 145, .and 47 146, .and 89 147, .and 113 148, .or 143 149, .and 104 144, .or 150 151, .and 107 113, .and 111 153, .not 104, .and 154 155,
    .not 98, .and 156 157, .and 47 158, .and 26 159, .or 152 160, .and 82 108, .or 161 162, .not 163]

def rulesD : List Rule :=
  [
    .prev 168, .prev 165, .prev 166, .not 167, .and 165 167, .not 169, .or 170 105, .not 165, .and 172 166, .not 173, .or 174 110, .and 171 175,
    .not 166, .and 177 167, .not 178, .or 179 164, .and 176 180]

def rules : List Rule := rulesS ++ rulesD

theorem formed : WellFormed 3 false rules = true := by decide +kernel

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

def dmask (n a v : Nat) : Nat := maskOf (n ^ 3) fun t => dig n t a == v

def mv (n a d v x : Nat) : Nat :=
  if v ≤ d then x <<< ((d - v) * n ^ (a - 1)) else x >>> ((v - d) * n ^ (a - 1))

def inner (n a d w : Nat) : Nat :=
  (List.range n).foldl (fun acc v => acc ||| mv n a d v (w &&& dmask n a v)) 0

def fastEx (n a w : Nat) : Nat :=
  (List.range n).foldl (fun acc d => acc ||| (dmask n a d &&& inner n a d w)) 0

def Facts (n : Nat) : Prop :=
  ∀ t, t < n ^ 3 → ∀ a, a < 3 → ∀ v, v < n →
    dig n t (a + 1) < n ∧ setDig n t (a + 1) v < n ^ 3 ∧ dig n (setDig n t (a + 1) v) (a + 1) = v ∧
    (v ≤ dig n t (a + 1) → (dig n t (a + 1) - v) * n ^ a ≤ t ∧
      t - (dig n t (a + 1) - v) * n ^ a = setDig n t (a + 1) v) ∧
    (dig n t (a + 1) < v → (v - dig n t (a + 1)) * n ^ a + t = setDig n t (a + 1) v)

def factB (n : Nat) : Bool := (List.range (n ^ 3)).all fun t => (List.range 3).all fun a =>
  (List.range n).all fun v =>
    decide (dig n t (a + 1) < n) && decide (setDig n t (a + 1) v < n ^ 3) &&
    (dig n (setDig n t (a + 1) v) (a + 1) == v) &&
    (!(decide (v ≤ dig n t (a + 1))) || (decide ((dig n t (a + 1) - v) * n ^ a ≤ t) &&
      (t - (dig n t (a + 1) - v) * n ^ a == setDig n t (a + 1) v))) &&
    (!(decide (dig n t (a + 1) < v)) || ((v - dig n t (a + 1)) * n ^ a + t == setDig n t (a + 1) v))

theorem facts_of (n : Nat) (h : factB n = true) : Facts n := by
  intro t ht a ha v hv
  unfold factB at h
  rw [List.all_eq_true] at h
  have h1 := h t (List.mem_range.mpr ht)
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h2
  have h3 := h2 v (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq] at h3
  obtain ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩ := h3
  refine ⟨h4, h5, h6, ?_, ?_⟩
  · intro hle
    rcases h7 with h7 | h7
    · omega
    · exact h7
  · intro hlt
    rcases h8 with h8 | h8
    · omega
    · exact h8

theorem testBit_orFold (l : List Nat) (f : Nat → Nat) (t : Nat) : ∀ acc : Nat,
    (l.foldl (fun acc d => acc ||| f d) acc).testBit t = (acc.testBit t || l.any fun d => (f d).testBit t) := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem any_single (n d0 : Nat) (hd : d0 < n) (f : Nat → Bool) :
    ((List.range n).any fun d => (d0 == d) && f d) = f d0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨d, _, h⟩
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]; exact h.2
  · intro h
    exact ⟨d0, List.mem_range.mpr hd, by simp [h]⟩

theorem any_congr_mem (l : List Nat) (f g : Nat → Bool) (h : ∀ v ∈ l, f v = g v) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.any_cons, List.any_cons, h x (List.mem_cons_self ..),
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem fastEx_bit (n a w t : Nat) (hF : Facts n) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    (fastEx n a w).testBit t =
      (decide (t < n ^ 3) && (List.range n).any fun v => w.testBit (setDig n t a v)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have ha : a' < 3 := by omega
  unfold fastEx
  rw [testBit_orFold, Nat.zero_testBit, Bool.false_or]
  by_cases ht : t < n ^ 3
  · have hd := (hF t ht a' ha 0 (by
      by_cases h0 : n = 0
      · subst h0; simp at ht
      · omega)).1
    have e1 : ((List.range n).any fun d => (dmask n (a' + 1) d &&& inner n (a' + 1) d w).testBit t) =
        ((List.range n).any fun d => (dig n t (a' + 1) == d) && (inner n (a' + 1) d w).testBit t) := by
      congr 1
      funext d
      unfold dmask
      rw [Nat.testBit_and, testBit_maskOf]
      simp [ht]
    rw [e1, any_single n _ hd]
    simp only [ht, decide_true, Bool.true_and]
    unfold inner
    rw [testBit_orFold, Nat.zero_testBit, Bool.false_or]
    apply any_congr_mem
    intro v hvm
    have hv : v < n := List.mem_range.mp hvm
    · have hf := hF t ht a' ha v hv
      unfold mv
      by_cases hle : v ≤ dig n t (a' + 1)
      · simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.testBit_shiftLeft, Nat.testBit_and]
        have h2 := hf.2.2.2.1 hle
        rw [h2.2]
        unfold dmask
        rw [testBit_maskOf]
        simp [h2.1, hf.2.1, hf.2.2.1]
      · have hlt : dig n t (a' + 1) < v := by omega
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.testBit_shiftRight, Nat.testBit_and]
        rw [hf.2.2.2.2 hlt]
        unfold dmask
        rw [testBit_maskOf]
        simp [hf.2.1, hf.2.2.1]
  · simp only [ht, decide_false, Bool.false_and]
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨d, _, hb⟩ := h
    unfold dmask at hb
    rw [Nat.testBit_and, testBit_maskOf] at hb
    simp [ht] at hb

theorem fastEx_eq (n a w : Nat) (hF : Facts n) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    fastEx n a w = maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [fastEx_bit n a w t hF ha1 ha3, testBit_maskOf]

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem okAll : ∀ rl ∈ rules, okRule rl = true := by decide +kernel

theorem okS : ∀ rl ∈ rulesS, okRule rl = true := fun rl h => okAll rl (List.mem_append_left _ h)

theorem okD : ∀ rl ∈ rulesD, okRule rl = true := fun rl h => okAll rl (List.mem_append_right _ h)

theorem quiet : rulesS.all noPrev = true := by decide +kernel

def fRule (n m : Nat) (prv cur : List Nat) : Rule → Nat
  | .ex a i => fastEx n a (getRel cur i)
  | rl => evalRule n 3 m prv cur rl

theorem fRule_eq (n m : Nat) (hF : Facts n) (prv cur : List Nat) (rl : Rule) (h : okRule rl = true) :
    fRule n m prv cur rl = evalRule n 3 m prv cur rl := by
  cases rl with
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at h
    show fastEx n a (getRel cur i) = maskOf (n ^ 3) fun t => (List.range n).any fun v =>
      Nat.testBit (getRel cur i) (setDig n t a v)
    exact fastEx_eq n a _ hF h.1 h.2
  | _ => rfl

theorem fold_fast (n m : Nat) (hF : Facts n) (p q : List Nat) : ∀ (rs : List Rule),
    (∀ rl ∈ rs, okRule rl = true) → (rs.all noPrev = true ∨ p = q) →
    ∀ cur : List Nat, rs.foldl (fun cur rl => cur ++ [evalRule n 3 m p cur rl]) cur =
      rs.foldl (fun cur rl => cur ++ [fRule n m q cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ _ cur; rfl
  | cons x rest ih =>
    intro hok hq cur
    rw [List.foldl_cons, List.foldl_cons]
    have hx : evalRule n 3 m p cur x = fRule n m q cur x := by
      rw [fRule_eq n m hF q cur x (hok x (List.mem_cons_self ..))]
      rcases hq with hq | hq
      · rw [List.all_cons, Bool.and_eq_true] at hq
        cases x <;> first | rfl | exact Bool.noConfusion hq.1
      · rw [hq]
    rw [hx]
    apply ih (fun rl h => hok rl (List.mem_cons_of_mem _ h))
    rcases hq with hq | hq
    · rw [List.all_cons, Bool.and_eq_true] at hq
      exact Or.inl hq.2
    · exact Or.inr hq

def sv (n m : Nat) : List Nat := rulesS.foldl (fun cur rl => cur ++ [fRule n m [] cur rl]) []

def fr (n m : Nat) (v s : List Nat) : List Nat :=
  rulesD.foldl (fun cur rl => cur ++ [fRule n m s cur rl]) v

theorem round_split (n m : Nat) (hF : Facts n) (s : List Nat) :
    PEqualNP.UniformTemplate.round n 3 m rules s = fr n m (sv n m) s := by
  unfold PEqualNP.UniformTemplate.round rules fr sv
  rw [List.foldl_append, fold_fast n m hF s [] rulesS okS (Or.inl quiet) [],
    fold_fast n m hF s s rulesD okD (Or.inr rfl)]

def fi (n m : Nat) (v : List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fi n m v k (fr n m v s)

theorem iter_eq (n m : Nat) (hF : Facts n) : ∀ (k : Nat) (s : List Nat),
    iter n 3 m rules k s = fi n m (sv n m) k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n 3 m rules k (PEqualNP.UniformTemplate.round n 3 m rules s) =
      fi n m (sv n m) k (fr n m (sv n m) s)
    rw [round_split n m hF, ih]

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

theorem ok_answer (n m q j : Nat) (hF : Facts n) (hlen : rules.length * n ^ 3 = pre + q * per + j)
    (h : ok n j m = true) : (answer n 3 m rules == threeCol n m) = true := by
  unfold ok okW at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have hs : answer n 3 m rules =
      (getRel (fi n m (sv n m) j (fi n m (sv n m) pre (rules.map fun _ => 0))) rules.length ==
        2 ^ (n ^ 3) - 1) := by
    unfold answer
    rw [iter_eq n m hF, hlen, fi_add, fi_add, fi_cycle n m (sv n m) _ per h.1]
  rw [hs]
  exact h.2


def gRule (n m : Nat) (pg g : Nat → Nat) : Rule → Nat
  | .E a b => maskOf (n ^ 3) fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => maskOf (n ^ 3) fun t => dig n t a == dig n t b
  | .lt a b => maskOf (n ^ 3) fun t => decide (dig n t a < dig n t b)
  | .and i k => g i &&& g k
  | .or i k => g i ||| g k
  | .not i => (2 ^ (n ^ 3) - 1) ^^^ g i
  | .ex a i => fastEx n a (g i)
  | .prev i => pg i

theorem gRule_eq (n m : Nat) (prv cur : List Nat) (rl : Rule) :
    fRule n m prv cur rl = gRule n m (getRel prv) (getRel cur) rl := by
  cases rl <;> rfl

def rget (acc : List Nat) (i : Nat) : Nat :=
  if i = 0 then acc.reverse.getD 0 0 else if i ≤ acc.length then acc.getD (acc.length - i) 0 else 0

theorem rget_eq (acc : List Nat) : rget acc = getRel acc.reverse := by
  funext i
  unfold rget getRel
  by_cases h0 : i = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i ≤ acc.length
    · simp only [h1, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by omega)]
      congr 2
      omega
    · simp only [h1, ↓reduceIte]
      rw [List.getD_eq_default]
      simp
      omega

def stepR (n m : Nat) (pg : Nat → Nat) (rs : List Rule) (acc : List Nat) : List Nat :=
  rs.foldl (fun acc rl => gRule n m pg (rget acc) rl :: acc) acc

theorem stepR_eq (n m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    rs.foldl (fun cur rl => cur ++ [fRule n m prv cur rl]) cur =
      (stepR n m (getRel prv) rs cur.reverse).reverse := by
  intro rs
  induction rs with
  | nil => intro cur; simp [stepR]
  | cons r rest ih =>
    intro cur
    rw [List.foldl_cons, ih]
    unfold stepR
    rw [List.foldl_cons, List.reverse_append, gRule_eq, rget_eq, List.reverse_reverse]
    rfl

def frR (n m : Nat) (vr sr : List Nat) : List Nat := stepR n m (rget sr) rulesD vr

theorem fr_eq (n m : Nat) (v s : List Nat) : fr n m v s = (frR n m v.reverse s.reverse).reverse := by
  unfold fr frR
  rw [stepR_eq, rget_eq, List.reverse_reverse]

def fiR (n m : Nat) (vr : List Nat) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => fiR n m vr k (frR n m vr s)

theorem fi_eq (n m : Nat) (v : List Nat) : ∀ (k : Nat) (s : List Nat),
    fi n m v k s = (fiR n m v.reverse k s.reverse).reverse := by
  intro k
  induction k with
  | zero => intro s; simp [fi, fiR]
  | succ k ih =>
    intro s
    show fi n m v k (fr n m v s) = (fiR n m v.reverse k (frR n m v.reverse s.reverse)).reverse
    rw [ih, fr_eq, List.reverse_reverse]

def svR (n m : Nat) : List Nat := stepR n m (getRel []) rulesS []

theorem sv_eq (n m : Nat) : sv n m = (svR n m).reverse := by
  unfold sv svR
  rw [stepR_eq]
  rfl

def zR : List Nat := (rules.map fun _ => 0).reverse

def okR (n j m : Nat) : Bool :=
  (fiR n m (svR n m) per (fiR n m (svR n m) pre zR) == fiR n m (svR n m) pre zR) &&
    ((rget (fiR n m (svR n m) j (fiR n m (svR n m) pre zR)) rules.length == 2 ^ (n ^ 3) - 1) ==
      threeCol n m)

theorem rev_beq (x y : List Nat) : (x.reverse == y.reverse) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, List.reverse_inj]

theorem okR_eq (n j m : Nat) : ok n j m = okR n j m := by
  unfold ok okW okR zR
  rw [sv_eq]
  simp only [fi_eq, List.reverse_reverse, rev_beq, rget_eq]

def okRange (n j a b : Nat) : Bool := (List.range' a b).all (okR n j)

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

theorem side {n j M : Nat} (q : Nat) (hF : Facts n) (hlen : rules.length * n ^ 3 = pre + q * per + j)
    (h : okRange n j 0 M = true) (m : Nat) (hm : m < M) : (answer n 3 m rules == threeCol n m) = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact ok_answer n m q j hF hlen (by rw [okR_eq]; exact h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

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


theorem facts1 : Facts 1 := facts_of 1 (by decide +kernel)

theorem facts2 : Facts 2 := facts_of 2 (by decide +kernel)

theorem facts3 : Facts 3 := facts_of 3 (by decide +kernel)

theorem facts4 : Facts 4 := facts_of 4 (by decide +kernel)

theorem facts5 : Facts 5 := facts_of 5 (by decide +kernel)

theorem facts6 : Facts 6 := facts_of 6 (by decide +kernel)

noncomputable def c0 : { _u : Unit // okRange 1 0 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 2 1 0 2 = true } := ⟨c0.1, by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 3 2 0 8 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 4 3 0 64 = true } := ⟨c2.1, by decide +kernel⟩

namespace N5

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

def cert (m : Nat) : Bool :=
  ((List.range 4).any fun k => withNat (tm k m) fun m2 => decide (m2 < m) && iso k m2 m) || okR 5 4 m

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

theorem good_of_cert (hF : Facts 5) (M : Nat) (h : certRange 0 M = true) :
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
    · exact ok_answer 5 m 3770 4 hF (by decide +kernel) (by rw [okR_eq]; exact hc)

set_option maxHeartbeats 4000000 in
noncomputable def d0 : { _u : Unit // certRange 0 256 = true } := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
noncomputable def d1 : { _u : Unit // certRange 0 512 = true } :=
  ⟨d0.1, joinCert (a := 0) (b := 256) (c := 256) d0.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d2 : { _u : Unit // certRange 0 768 = true } :=
  ⟨d1.1, joinCert (a := 0) (b := 512) (c := 256) d1.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d3 : { _u : Unit // certRange 0 1024 = true } :=
  ⟨d2.1, joinCert (a := 0) (b := 768) (c := 256) d2.2 (by decide +kernel)⟩

theorem all : certRange 0 1024 = true := d3.2

end N5

namespace N6

def sw (k u : Nat) : Nat := if u = k then k + 1 else if u = k + 1 then k else u

def pt (k t : Nat) : Nat := sw k (t % 6) + 6 * sw k (t / 6 % 6) + 36 * sw k (t / 36)

def pc (k c : Nat) : Nat := (List.range 6).foldl (fun acc w => acc + dig 3 c (sw k w + 1) * 3 ^ w) 0

theorem fSw : ∀ k : Nat, k < 5 → ∀ u : Nat, u < 6 → sw k u < 6 ∧ sw k (sw k u) = u := by decide +kernel

theorem fSwInj : ∀ k : Nat, k < 5 → ∀ u : Nat, u < 6 → ∀ v : Nat, v < 6 →
    (sw k u == sw k v) = (u == v) := by decide +kernel

theorem fDig : ∀ k : Nat, k < 5 → ∀ t : Nat, t < 216 → ∀ a : Nat, a < 3 →
    dig 6 (pt k t) (a + 1) = sw k (dig 6 t (a + 1)) ∧ dig 6 t (a + 1) < 6 := by decide +kernel

theorem fPt : ∀ k : Nat, k < 5 → ∀ t : Nat, t < 216 → pt k t < 216 ∧ pt k (pt k t) = t := by
  decide +kernel

theorem fSet : ∀ k : Nat, k < 5 → ∀ t : Nat, t < 216 → ∀ a : Nat, a < 3 → ∀ v : Nat, v < 6 →
    setDig 6 t (a + 1) v < 216 ∧ pt k (setDig 6 t (a + 1) v) = setDig 6 (pt k t) (a + 1) (sw k v) := by
  decide +kernel

theorem fPc : ∀ k : Nat, k < 5 → ∀ c : Nat, c < 729 → pc k c < 729 ∧
    ∀ u : Nat, u < 6 → dig 3 (pc k c) (sw k u + 1) = dig 3 c (u + 1) := by decide +kernel

def rel (k t t' : Nat) : Bool := decide (t < 216) && (t' == pt k t)

theorem rel_spec (k t t' : Nat) (h : rel k t t' = true) : t < 216 ∧ t' = pt k t := by
  unfold rel at h
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem rel_mk (k t : Nat) (h : t < 216) : rel k t (pt k t) = true := by
  unfold rel
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h, rfl⟩

def Sim (k x y : Nat) : Prop :=
  (∀ t t', rel k t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, 216 ≤ t → x.testBit t = false) ∧ (∀ t, 216 ≤ t → y.testBit t = false)

def Inv (k : Nat) (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim k (s1.getD i 0) (s2.getD i 0)

theorem sim_zero (k : Nat) : Sim k 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

theorem sim_mask (k : Nat) (hk : k < 5) (p q : Nat → Bool)
    (h : ∀ t t', rel k t t' = true → p t = q t') : Sim k (maskOf 216 p) (maskOf 216 q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_spec k t t' hr
    have h2 : t' < 216 := by rw [hl.2]; exact (fPt k hk t hl.1).1
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, h2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 216 := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 216 := by omega
    simp [h1]

theorem sim_step (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 c1 c2 : List Nat) (hp : Inv k p1 p2) (hc : Inv k c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim k (evalRule 6 3 m1 p1 c1 rl) (evalRule 6 3 m2 p2 c2 rl) := by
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
      have h2 : t' < 216 := by rw [hl.2]; exact (fPt k hk t hl.1).1
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, h2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < 216 := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < 216 := by omega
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

theorem inv_fold (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (p1 p2 : List Nat) (hp : Inv k p1 p2) : ∀ (rs : List Rule),
    (∀ rl ∈ rs, okRule rl = true) → ∀ c1 c2 : List Nat, Inv k c1 c2 →
    Inv k (rs.foldl (fun cur rl => cur ++ [evalRule 6 3 m1 p1 cur rl]) c1)
      (rs.foldl (fun cur rl => cur ++ [evalRule 6 3 m2 p2 cur rl]) c2) := by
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

theorem inv_iter (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) : ∀ (j : Nat)
    (s1 s2 : List Nat), Inv k s1 s2 → Inv k (iter 6 3 m1 rs j s1) (iter 6 3 m2 rs j s2) := by
  intro j
  induction j with
  | zero => intro s1 s2 h; exact h
  | succ j ih =>
    intro s1 s2 h
    unfold iter
    apply ih
    unfold PEqualNP.UniformTemplate.round
    exact inv_fold k hk m1 m2 hiso s1 s2 h rs hok [] [] (inv_nil k)

theorem full_iff (x : Nat) (hx : ∀ t, 216 ≤ t → x.testBit t = false) :
    (x == 2 ^ 6 ^ 3 - 1) = true ↔ ∀ t, t < 216 → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < 216
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem same_answer (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v)
    (rs : List Rule) (hok : ∀ rl ∈ rs, okRule rl = true) :
    answer 6 3 m1 rs = answer 6 3 m2 rs := by
  unfold answer
  have hz : Inv k (rs.map fun _ => 0) (rs.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero k⟩
  have hI := inv_iter k hk m1 m2 hiso rs hok (rs.length * 6 ^ 3) _ _ hz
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

theorem col_imp (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol 6 m1 = true → threeCol 6 m2 = true := by
  unfold threeCol
  rw [List.any_eq_true, List.any_eq_true]
  rintro ⟨c, hc, hall⟩
  have hc' : c < 729 := List.mem_range.mp hc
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

theorem col_eq (k : Nat) (hk : k < 5) (m1 m2 : Nat)
    (hiso : ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v) :
    threeCol 6 m1 = threeCol 6 m2 := by
  rw [Bool.eq_iff_iff]
  refine ⟨col_imp k hk m1 m2 hiso, col_imp k hk m2 m1 ?_⟩
  intro u hu v hv
  have hu' := fSw k hk u hu
  have hv' := fSw k hk v hv
  have h := hiso (sw k u) hu'.1 (sw k v) hv'.1
  rw [hu'.2, hv'.2] at h
  exact h.symm

def iso (k m1 m2 : Nat) : Bool :=
  (List.range 6).all fun u => (List.range 6).all fun v => adj m2 (sw k u) (sw k v) == adj m1 u v

theorem iso_spec (k m1 m2 : Nat) (h : iso k m1 m2 = true) :
    ∀ u, u < 6 → ∀ v, v < 6 → adj m2 (sw k u) (sw k v) = adj m1 u v := by
  intro u hu v hv
  unfold iso at h
  rw [List.all_eq_true] at h
  have h1 := h u (List.mem_range.mpr hu)
  rw [List.all_eq_true] at h1
  exact beq_iff_eq.mp (h1 v (List.mem_range.mpr hv))

def tm (k m : Nat) : Nat :=
  (List.range 6).foldl (fun acc v => (List.range v).foldl
    (fun acc u => if adj m (sw k u) (sw k v) then acc ||| (1 <<< pairIdx u v) else acc) acc) 0

def withNat (x : Nat) (f : Nat → Bool) : Bool :=
  match x with
  | 0 => f 0
  | y + 1 => f (y + 1)

theorem withNat_eq (x : Nat) (f : Nat → Bool) : withNat x f = f x := by
  cases x <;> rfl

def cert (m : Nat) : Bool :=
  ((List.range 5).any fun k => withNat (tm k m) fun m2 => decide (m2 < m) && iso k m2 m) || okR 6 5 m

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

theorem good_of_cert (hF : Facts 6) (M : Nat) (h : certRange 0 M = true) :
    ∀ m, m < M → (answer 6 3 m rules == threeCol 6 m) = true := by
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
    · exact ok_answer 6 m 6515 5 hF (by decide +kernel) (by rw [okR_eq]; exact hc)

set_option maxHeartbeats 4000000 in
noncomputable def d0 : { _u : Unit // certRange 0 1024 = true } := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
noncomputable def d1 : { _u : Unit // certRange 0 2048 = true } :=
  ⟨d0.1, joinCert (a := 0) (b := 1024) (c := 1024) d0.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d2 : { _u : Unit // certRange 0 3072 = true } :=
  ⟨d1.1, joinCert (a := 0) (b := 2048) (c := 1024) d1.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d3 : { _u : Unit // certRange 0 4096 = true } :=
  ⟨d2.1, joinCert (a := 0) (b := 3072) (c := 1024) d2.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d4 : { _u : Unit // certRange 0 5120 = true } :=
  ⟨d3.1, joinCert (a := 0) (b := 4096) (c := 1024) d3.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d5 : { _u : Unit // certRange 0 6144 = true } :=
  ⟨d4.1, joinCert (a := 0) (b := 5120) (c := 1024) d4.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d6 : { _u : Unit // certRange 0 7168 = true } :=
  ⟨d5.1, joinCert (a := 0) (b := 6144) (c := 1024) d5.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d7 : { _u : Unit // certRange 0 8192 = true } :=
  ⟨d6.1, joinCert (a := 0) (b := 7168) (c := 1024) d6.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d8 : { _u : Unit // certRange 0 9216 = true } :=
  ⟨d7.1, joinCert (a := 0) (b := 8192) (c := 1024) d7.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d9 : { _u : Unit // certRange 0 10240 = true } :=
  ⟨d8.1, joinCert (a := 0) (b := 9216) (c := 1024) d8.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d10 : { _u : Unit // certRange 0 11264 = true } :=
  ⟨d9.1, joinCert (a := 0) (b := 10240) (c := 1024) d9.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d11 : { _u : Unit // certRange 0 12288 = true } :=
  ⟨d10.1, joinCert (a := 0) (b := 11264) (c := 1024) d10.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d12 : { _u : Unit // certRange 0 13312 = true } :=
  ⟨d11.1, joinCert (a := 0) (b := 12288) (c := 1024) d11.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d13 : { _u : Unit // certRange 0 14336 = true } :=
  ⟨d12.1, joinCert (a := 0) (b := 13312) (c := 1024) d12.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d14 : { _u : Unit // certRange 0 15360 = true } :=
  ⟨d13.1, joinCert (a := 0) (b := 14336) (c := 1024) d13.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d15 : { _u : Unit // certRange 0 16384 = true } :=
  ⟨d14.1, joinCert (a := 0) (b := 15360) (c := 1024) d14.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d16 : { _u : Unit // certRange 0 17408 = true } :=
  ⟨d15.1, joinCert (a := 0) (b := 16384) (c := 1024) d15.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d17 : { _u : Unit // certRange 0 18432 = true } :=
  ⟨d16.1, joinCert (a := 0) (b := 17408) (c := 1024) d16.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d18 : { _u : Unit // certRange 0 19456 = true } :=
  ⟨d17.1, joinCert (a := 0) (b := 18432) (c := 1024) d17.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d19 : { _u : Unit // certRange 0 20480 = true } :=
  ⟨d18.1, joinCert (a := 0) (b := 19456) (c := 1024) d18.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d20 : { _u : Unit // certRange 0 21504 = true } :=
  ⟨d19.1, joinCert (a := 0) (b := 20480) (c := 1024) d19.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d21 : { _u : Unit // certRange 0 22528 = true } :=
  ⟨d20.1, joinCert (a := 0) (b := 21504) (c := 1024) d20.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d22 : { _u : Unit // certRange 0 23552 = true } :=
  ⟨d21.1, joinCert (a := 0) (b := 22528) (c := 1024) d21.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d23 : { _u : Unit // certRange 0 24576 = true } :=
  ⟨d22.1, joinCert (a := 0) (b := 23552) (c := 1024) d22.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d24 : { _u : Unit // certRange 0 25600 = true } :=
  ⟨d23.1, joinCert (a := 0) (b := 24576) (c := 1024) d23.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d25 : { _u : Unit // certRange 0 26624 = true } :=
  ⟨d24.1, joinCert (a := 0) (b := 25600) (c := 1024) d24.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d26 : { _u : Unit // certRange 0 27648 = true } :=
  ⟨d25.1, joinCert (a := 0) (b := 26624) (c := 1024) d25.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d27 : { _u : Unit // certRange 0 28672 = true } :=
  ⟨d26.1, joinCert (a := 0) (b := 27648) (c := 1024) d26.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d28 : { _u : Unit // certRange 0 29696 = true } :=
  ⟨d27.1, joinCert (a := 0) (b := 28672) (c := 1024) d27.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d29 : { _u : Unit // certRange 0 30720 = true } :=
  ⟨d28.1, joinCert (a := 0) (b := 29696) (c := 1024) d28.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d30 : { _u : Unit // certRange 0 31744 = true } :=
  ⟨d29.1, joinCert (a := 0) (b := 30720) (c := 1024) d29.2 (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
noncomputable def d31 : { _u : Unit // certRange 0 32768 = true } :=
  ⟨d30.1, joinCert (a := 0) (b := 31744) (c := 1024) d30.2 (by decide +kernel)⟩

theorem all : certRange 0 32768 = true := d31.2

end N6

theorem right : rightTo 6 3 rules = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact allRange _ _ (fun m hm => side 30 facts1 (by decide +kernel) c0.2 m hm)
  · exact allRange _ _ (fun m hm => side 241 facts2 (by decide +kernel) c1.2 m hm)
  · exact allRange _ _ (fun m hm => side 814 facts3 (by decide +kernel) c2.2 m hm)
  · exact allRange _ _ (fun m hm => side 1930 facts4 (by decide +kernel) c3.2 m hm)
  · exact allRange _ _ (fun m hm => N5.good_of_cert facts5 1024 N5.all m hm)
  · exact allRange _ _ (fun m hm => N6.good_of_cert facts6 32768 N6.all m hm)

end PEqualNP.Outside.L_meta_115955

open PEqualNP.Outside.L_meta_115955 in
theorem PEqualNP.Outside.L_meta_115955 : ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 6 3 rules = true :=
  ⟨PEqualNP.Outside.L_meta_115955.rules, PEqualNP.Outside.L_meta_115955.formed, PEqualNP.Outside.L_meta_115955.right⟩
