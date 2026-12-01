import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115680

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

theorem getD_zeros (l : List Rule) (i : Nat) : ((l.map fun _ => 0).getD i 0) = 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

def g1 : Nat := 511
def g2 : Nat := 223

def rel (t t' : Nat) : Bool :=
  decide (t < 25) && decide (t' < 25) && (decide (3 ≤ t % 5) == decide (2 ≤ t' % 5))
    && (decide (3 ≤ t / 5) == decide (2 ≤ t' / 5)) && (decide (t % 5 = t / 5) == decide (t' % 5 = t' / 5))

theorem rel_lt : ∀ t t', rel t t' = true → t < 25 ∧ t' < 25 := by
  intro t t' h
  unfold rel at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

theorem relE : ∀ t < 25, ∀ t' < 25, rel t t' = true → ∀ a < 2, ∀ b < 2,
    adj g1 (dig 5 t (a + 1)) (dig 5 t (b + 1)) = adj g2 (dig 5 t' (a + 1)) (dig 5 t' (b + 1)) := by
  decide +kernel

theorem relEq : ∀ t < 25, ∀ t' < 25, rel t t' = true → ∀ a < 2, ∀ b < 2,
    (dig 5 t (a + 1) == dig 5 t (b + 1)) = (dig 5 t' (a + 1) == dig 5 t' (b + 1)) := by
  decide +kernel

theorem relForth : ∀ t < 25, ∀ t' < 25, rel t t' = true → ∀ a < 2, ∀ v < 5,
    ∃ v' < 5, rel (setDig 5 t (a + 1) v) (setDig 5 t' (a + 1) v') = true := by decide +kernel

theorem relBack : ∀ t < 25, ∀ t' < 25, rel t t' = true → ∀ a < 2, ∀ v' < 5,
    ∃ v < 5, rel (setDig 5 t (a + 1) v) (setDig 5 t' (a + 1) v') = true := by decide +kernel

theorem relTot1 : ∀ t < 25, ∃ t' < 25, rel t t' = true := by decide +kernel

theorem relTot2 : ∀ t' < 25, ∃ t < 25, rel t t' = true := by decide +kernel

def Sim (x y : Nat) : Prop :=
  (∀ t t', rel t t' = true → x.testBit t = y.testBit t') ∧
  (∀ t, 25 ≤ t → x.testBit t = false) ∧ (∀ t, 25 ≤ t → y.testBit t = false)

def Inv (s1 s2 : List Nat) : Prop :=
  s1.length = s2.length ∧ ∀ i, Sim (s1.getD i 0) (s2.getD i 0)

theorem sim_zero : Sim 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

def okRule : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 2) && decide (1 ≤ b ∧ b ≤ 2)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 2) && decide (1 ≤ b ∧ b ≤ 2)
  | .lt _ _ => false
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 2)
  | _ => true

theorem ok_of_wf (d : Nat) : ∀ (rules : List Rule) (j : Nat), wfAux 2 d false j rules = true →
    ∀ rl ∈ rules, okRule rl = true := by
  intro rules
  induction rules with
  | nil => intro j _ rl hrl; simp at hrl
  | cons r rest ih =>
    intro j h rl hrl
    unfold wfAux at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hrl with rfl | hin
    · have h1 := h.1
      cases rl <;> simp_all [okRule]
    · exact ih (j + 1) h.2 rl hin

theorem sim_mask (p q : Nat → Bool) (h : ∀ t t', rel t t' = true → p t = q t') :
    Sim (maskOf 25 p) (maskOf 25 q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t t' hr
    have hl := rel_lt t t' hr
    rw [testBit_maskOf, testBit_maskOf, h t t' hr]
    simp [hl.1, hl.2]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 25 := by omega
    simp [h1]
  · intro t ht
    rw [testBit_maskOf]
    have h1 : ¬ t < 25 := by omega
    simp [h1]

theorem sim_step (p1 p2 c1 c2 : List Nat) (hp : Inv p1 p2) (hc : Inv c1 c2) (rl : Rule)
    (hok : okRule rl = true) : Sim (evalRule 5 2 g1 p1 c1 rl) (evalRule 5 2 g2 p2 c2 rl) := by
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
      have h1 : ¬ t < 25 := by omega
      simp [h1]
    · intro t ht
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi.2.2 t ht]
      have h1 : ¬ t < 25 := by omega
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
  | prev i =>
    unfold evalRule getRel
    exact hp.2 (i - 1)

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

theorem inv_fold (p1 p2 : List Nat) (hp : Inv p1 p2) : ∀ (rules : List Rule),
    (∀ rl ∈ rules, okRule rl = true) → ∀ c1 c2 : List Nat, Inv c1 c2 →
    Inv (rules.foldl (fun cur rl => cur ++ [evalRule 5 2 g1 p1 cur rl]) c1)
      (rules.foldl (fun cur rl => cur ++ [evalRule 5 2 g2 p2 cur rl]) c2) := by
  intro rules
  induction rules with
  | nil => intro _ c1 c2 hc; exact hc
  | cons r rest ih =>
    intro hok c1 c2 hc
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact inv_snoc c1 c2 _ _ hc (sim_step p1 p2 c1 c2 hp hc r (hok r (List.mem_cons_self ..)))

theorem inv_nil : Inv [] [] := ⟨rfl, fun i => by simpa using sim_zero⟩

theorem inv_iter (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) : ∀ (k : Nat)
    (s1 s2 : List Nat), Inv s1 s2 → Inv (iter 5 2 g1 rules k s1) (iter 5 2 g2 rules k s2) := by
  intro k
  induction k with
  | zero => intro s1 s2 h; exact h
  | succ k ih =>
    intro s1 s2 h
    unfold iter
    apply ih
    unfold PEqualNP.UniformTemplate.round
    exact inv_fold s1 s2 h rules hok [] [] inv_nil

theorem full_iff (x : Nat) (hx : ∀ t, 25 ≤ t → x.testBit t = false) :
    (x == 2 ^ 5 ^ 2 - 1) = true ↔ ∀ t, t < 25 → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h1 : t < 25
    · rw [h t h1]
      simp [h1]
    · rw [hx t (by omega)]
      simp [h1]

theorem same_answer (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) :
    answer 5 2 g1 rules = answer 5 2 g2 rules := by
  unfold answer
  have hz : Inv (rules.map fun _ => 0) (rules.map fun _ => 0) :=
    ⟨rfl, fun i => by rw [getD_zeros]; exact sim_zero⟩
  have hI := inv_iter rules hok (rules.length * 5 ^ 2) _ _ hz
  have hs := hI.2 (rules.length - 1)
  simp only [getRel]
  rw [Bool.eq_iff_iff, full_iff _ hs.2.1, full_iff _ hs.2.2]
  constructor
  · intro h t' ht'
    obtain ⟨t, ht, hr⟩ := relTot2 t' ht'
    rw [← hs.1 t t' hr]
    exact h t ht
  · intro h t ht
    obtain ⟨t', ht', hr⟩ := relTot1 t ht
    rw [hs.1 t t' hr]
    exact h t' ht'

theorem col1 : threeCol 5 g1 = false := by decide +kernel
theorem col2 : threeCol 5 g2 = true := by decide +kernel

theorem main (N : Nat) (hN : 5 ≤ N) (rules : List Rule) (hwf : WellFormed 2 false rules = true) :
    rightTo N 2 rules = false := by
  have hok : ∀ rl ∈ rules, okRule rl = true := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact ok_of_wf rules.length rules 0 hwf.2
  have hsame := same_answer rules hok
  by_contra hne
  have hr : rightTo N 2 rules = true := by simpa using hne
  unfold rightTo at hr
  rw [List.all_eq_true] at hr
  have h4 := hr 4 (List.mem_range.mpr (by omega))
  simp only at h4
  rw [List.all_eq_true] at h4
  have ha := h4 g1 (List.mem_range.mpr (by decide))
  have hb := h4 g2 (List.mem_range.mpr (by decide))
  rw [beq_iff_eq] at ha hb
  rw [col1] at ha
  rw [col2] at hb
  rw [hsame, hb] at ha
  exact Bool.noConfusion ha

end PEqualNP.Outside.L_meta_115680

theorem PEqualNP.Outside.L_meta_115680 : (∀ N : ℕ, 5 ≤ N → ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 2 false rules = true ∧ PEqualNP.UniformTemplate.rightTo N 2 rules = true) := by
  intro N hN
  rintro ⟨rules, hwf, hr⟩
  have h := PEqualNP.Outside.L_meta_115680.main N hN rules hwf
  rw [h] at hr
  exact Bool.noConfusion hr
