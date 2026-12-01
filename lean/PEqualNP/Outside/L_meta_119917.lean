import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119917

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

def g1 : Nat := 7
def g2 : Nat := 63

def rel (t t' : Nat) : Bool :=
  decide (t < 27) && decide (t' < 64) &&
    ((dig 3 t 1 == dig 3 t 2) == (dig 4 t' 1 == dig 4 t' 2)) &&
    ((dig 3 t 1 == dig 3 t 3) == (dig 4 t' 1 == dig 4 t' 3)) &&
    ((dig 3 t 2 == dig 3 t 3) == (dig 4 t' 2 == dig 4 t' 3))

theorem rel_lt : ∀ t t', rel t t' = true → t < 27 ∧ t' < 64 := by
  intro t t' h
  unfold rel at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

theorem relE : ∀ t < 27, ∀ t' < 64, rel t t' = true → ∀ a < 3, ∀ b < 3,
    adj g1 (dig 3 t (a + 1)) (dig 3 t (b + 1)) = adj g2 (dig 4 t' (a + 1)) (dig 4 t' (b + 1)) := by
  decide +kernel

theorem relEq : ∀ t < 27, ∀ t' < 64, rel t t' = true → ∀ a < 3, ∀ b < 3,
    (dig 3 t (a + 1) == dig 3 t (b + 1)) = (dig 4 t' (a + 1) == dig 4 t' (b + 1)) := by
  decide +kernel

theorem relForth : ∀ t < 27, ∀ t' < 64, rel t t' = true → ∀ a < 3, ∀ v < 3,
    ∃ v' < 4, rel (setDig 3 t (a + 1) v) (setDig 4 t' (a + 1) v') = true := by decide +kernel

theorem relBack : ∀ t < 27, ∀ t' < 64, rel t t' = true → ∀ a < 3, ∀ v' < 4,
    ∃ v < 3, rel (setDig 3 t (a + 1) v) (setDig 4 t' (a + 1) v') = true := by decide +kernel

theorem relTot1 : ∀ t < 27, ∃ t' < 64, rel t t' = true := by decide +kernel

theorem relTot2 : ∀ t' < 64, ∃ t < 27, rel t t' = true := by decide +kernel

def Sim (x y : Nat) : Prop :=
  (∀ t t', rel t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, 27 ≤ t → x.testBit t = false) ∧ (∀ t, 64 ≤ t → y.testBit t = false)

def Inv (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim (s1.getD i 0) (s2.getD i 0)

theorem sim_zero : Sim 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3) && decide (1 ≤ b ∧ b ≤ 3)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | .prev _ => false
  | _ => true

theorem ok_of_wf (d : Nat) : ∀ (rules : List Rule) (j : Nat), wfAux 3 d false j rules = true →
    (∀ i : Nat, Rule.prev i ∉ rules) → ∀ rl ∈ rules, okRule rl = true := by
  intro rules
  induction rules with
  | nil => intro j _ _ rl hrl; simp at hrl
  | cons r rest ih =>
    intro j h hnp rl hrl
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with rfl | hin
    · have h1 := h.1
      cases rl with
      | prev i => exact absurd (List.mem_cons_self ..) (hnp i)
      | E a b => simp_all [okRule]
      | eq a b => simp_all [okRule]
      | lt a b => simp_all [okRule]
      | and i k => simp_all [okRule]
      | or i k => simp_all [okRule]
      | ex a i => simp_all [okRule]
      | not i => simp_all [okRule]
    · exact ih (j + 1) h.2 (fun i hi => hnp i (List.mem_cons_of_mem _ hi)) rl hin

theorem sim_mask (p q : Nat → Bool) (h : ∀ t t', rel t t' = true → p t = q t') :
    Sim (maskOf 27 p) (maskOf 64 q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_lt t t' hr
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, hl.2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 27 := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 64 := by omega
    simp [h1]

theorem sim_step (p1 p2 c1 c2 : List Nat) (hc : Inv c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim (evalRule 3 3 g1 p1 c1 rl) (evalRule 4 3 g2 p2 c2 rl) := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact relE t hl.1 t' hl.2 hr a' (by omega) b' (by omega)
  | eq a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold evalRule
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact relEq t hl.1 t' hl.2 hr a' (by omega) b' (by omega)
  | lt a b => simp [okRule] at hok
  | and i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_and, Nat.testBit_and, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_and, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_and, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | or i k =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    have hk := hc.2 (k - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      rw [Nat.testBit_or, Nat.testBit_or, hi.1 t t' hr, hk.1 t t' hr]
    · intro t ht
      rw [Nat.testBit_or, hi.2.1 t ht, hk.2.1 t ht]
      rfl
    · intro t ht
      rw [Nat.testBit_or, hi.2.2 t ht, hk.2.2 t ht]
      rfl
  | not i =>
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro t t' hr
      have hl := rel_lt t t' hr
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
        hi.1 t t' hr]
      simp [hl.1, hl.2]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.1 t ht]
      have h1 : ¬ t < 27 := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < 64 := by omega
      simp [h1]
  | ex a i =>
    simp only [okRule, decide_eq_true_eq] at hok
    unfold evalRule getRel
    have hi := hc.2 (i - 1)
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    apply sim_mask
    intro t t' hr
    have hl := rel_lt t t' hr
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨v', hv', hr'⟩ := relForth t hl.1 t' hl.2 hr a' (by omega) v (List.mem_range.mp hv)
      exact ⟨v', List.mem_range.mpr hv', by rw [← hi.1 _ _ hr']; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      obtain ⟨v, hv, hr'⟩ := relBack t hl.1 t' hl.2 hr a' (by omega) v' (List.mem_range.mp hv')
      exact ⟨v, List.mem_range.mpr hv, by rw [hi.1 _ _ hr']; exact hb⟩
  | prev i => simp [okRule] at hok

theorem inv_snoc (c1 c2 : List Nat) (x y : Nat) (hc : Inv c1 c2) (hxy : Sim x y) :
    Inv (c1 ++ [x]) (c2 ++ [y]) := by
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
      exact sim_zero

theorem inv_fold (p1 p2 : List Nat) : ∀ (rules : List Rule),
    (∀ rl ∈ rules, okRule rl = true) → ∀ c1 c2 : List Nat, Inv c1 c2 →
    Inv (rules.foldl (fun cur rl => cur ++ [evalRule 3 3 g1 p1 cur rl]) c1)
      (rules.foldl (fun cur rl => cur ++ [evalRule 4 3 g2 p2 cur rl]) c2) := by
  intro rules
  induction rules with
  | nil => intro _ c1 c2 hc; exact hc
  | cons r rest ih =>
    intro hok c1 c2 hc
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact inv_snoc c1 c2 _ _ hc (sim_step p1 p2 c1 c2 hc r (hok r (List.mem_cons_self ..)))

theorem inv_nil : Inv [] [] := ⟨rfl, fun i => by simpa using sim_zero⟩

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

theorem full_iff (M x : Nat) (hx : ∀ t, M ≤ t → x.testBit t = false) :
    (x == 2 ^ M - 1) = true ↔ ∀ t, t < M → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < M
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem same_answer (rules : List Rule) (hne : 1 ≤ rules.length) (hok : ∀ rl ∈ rules, okRule rl = true) :
    answer 3 3 g1 rules = answer 4 3 g2 rules := by
  obtain ⟨K1, hK1⟩ : ∃ K, rules.length * 3 ^ 3 = K + 1 := ⟨rules.length * 3 ^ 3 - 1, by omega⟩
  obtain ⟨K2, hK2⟩ : ∃ K, rules.length * 4 ^ 3 = K + 1 := ⟨rules.length * 4 ^ 3 - 1, by omega⟩
  have hI := inv_fold (iter 3 3 g1 rules K1 (rules.map fun _ => 0)) (iter 4 3 g2 rules K2 (rules.map fun _ => 0))
    rules hok [] [] inv_nil
  have hs := hI.2 (rules.length - 1)
  show (getRel (iter 3 3 g1 rules (rules.length * 3 ^ 3) (rules.map fun _ => 0)) rules.length == 2 ^ 3 ^ 3 - 1) =
    (getRel (iter 4 3 g2 rules (rules.length * 4 ^ 3) (rules.map fun _ => 0)) rules.length == 2 ^ 4 ^ 3 - 1)
  rw [hK1, hK2, iter_succ, iter_succ]
  show (getRel (rules.foldl (fun cur rl => cur ++ [evalRule 3 3 g1 (iter 3 3 g1 rules K1 (rules.map fun _ => 0))
      cur rl]) []) rules.length == 2 ^ 27 - 1) =
    (getRel (rules.foldl (fun cur rl => cur ++ [evalRule 4 3 g2 (iter 4 3 g2 rules K2 (rules.map fun _ => 0))
      cur rl]) []) rules.length == 2 ^ 64 - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff 27 _ hs.2.1, full_iff 64 _ hs.2.2]
  constructor
  · intro h t' ht'
    obtain ⟨t, ht, hr⟩ := relTot2 t' ht'
    rw [← hs.1 t t' hr]
    exact h t ht
  · intro h t ht
    obtain ⟨t', ht', hr⟩ := relTot1 t ht
    rw [hs.1 t t' hr]
    exact h t' ht'

theorem col1 : threeCol 3 g1 = true := by decide +kernel
theorem col2 : threeCol 4 g2 = false := by decide +kernel

theorem main (N : Nat) (hN : 4 ≤ N) (rules : List Rule) (hwf : WellFormed 3 false rules = true)
    (hnp : ∀ i : Nat, Rule.prev i ∉ rules) : rightTo N 3 rules = false := by
  unfold WellFormed at hwf
  rw [Bool.and_eq_true] at hwf
  have hok : ∀ rl ∈ rules, okRule rl = true := ok_of_wf rules.length rules 0 hwf.2 hnp
  have hne : 1 ≤ rules.length := by
    cases rules with
    | nil => simp at hwf
    | cons a b => simp
  have hsame := same_answer rules hne hok
  by_contra hcon
  have hr : rightTo N 3 rules = true := by simpa using hcon
  unfold rightTo at hr
  rw [List.all_eq_true] at hr
  have h3 := hr 2 (List.mem_range.mpr (by omega))
  have h4 := hr 3 (List.mem_range.mpr (by omega))
  simp only at h3 h4
  rw [List.all_eq_true] at h3 h4
  have ha := h3 g1 (List.mem_range.mpr (by decide))
  have hb := h4 g2 (List.mem_range.mpr (by decide))
  rw [beq_iff_eq] at ha hb
  rw [col1] at ha
  rw [col2] at hb
  rw [hsame, hb] at ha
  exact Bool.noConfusion ha

end PEqualNP.Outside.L_meta_119917

theorem PEqualNP.Outside.L_meta_119917 : (∀ N : Nat, 4 ≤ N → ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ (∀ i : Nat, PEqualNP.UniformTemplate.Rule.prev i ∉ rules) ∧ PEqualNP.UniformTemplate.rightTo N 3 rules = true) := by
  intro N hN
  rintro ⟨rules, hwf, hnp, hr⟩
  have h := PEqualNP.Outside.L_meta_119917.main N hN rules hwf hnp
  rw [h] at hr
  exact Bool.noConfusion hr
