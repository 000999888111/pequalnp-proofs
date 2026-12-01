import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115654

open PEqualNP.UniformTemplate

def okRule : Rule → Bool
  | .E a b => decide (a = 1) && decide (b = 1)
  | _ => true

theorem ok_of_wf (d : Nat) (o : Bool) : ∀ (rules : List Rule) (j : Nat), wfAux 1 d o j rules = true →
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
      cases rl with
      | E a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [okRule, Bool.and_eq_true, decide_eq_true_eq]
        omega
      | _ => rfl
    · exact ih (j + 1) h.2 rl hin

theorem eval_same (n m m' : Nat) (prv cur : List Nat) (rl : Rule) (hok : okRule rl = true) :
    evalRule n 1 m prv cur rl = evalRule n 1 m' prv cur rl := by
  cases rl with
  | E a b =>
    simp only [okRule, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp [evalRule, adj]
  | _ => rfl

theorem fold_same (n m m' : Nat) (prv : List Nat) : ∀ (rules : List Rule),
    (∀ rl ∈ rules, okRule rl = true) → ∀ cur : List Nat,
    rules.foldl (fun cur rl => cur ++ [evalRule n 1 m prv cur rl]) cur =
      rules.foldl (fun cur rl => cur ++ [evalRule n 1 m' prv cur rl]) cur := by
  intro rules
  induction rules with
  | nil => intro _ cur; rfl
  | cons r rest ih =>
    intro hok cur
    rw [List.foldl_cons, List.foldl_cons, eval_same n m m' prv cur r (hok r (List.mem_cons_self ..))]
    exact ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl)) _

theorem iter_same (n m m' : Nat) (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) :
    ∀ (k : Nat) (s : List Nat), iter n 1 m rules k s = iter n 1 m' rules k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold iter
    rw [ih]
    unfold PEqualNP.UniformTemplate.round
    rw [fold_same n m m' s rules hok []]

theorem same_answer (n m m' : Nat) (rules : List Rule) (hok : ∀ rl ∈ rules, okRule rl = true) :
    answer n 1 m rules = answer n 1 m' rules := by
  unfold answer
  rw [iter_same n m m' rules hok]

theorem col1 : threeCol 4 63 = false := by decide +kernel
theorem col2 : threeCol 4 0 = true := by decide +kernel

theorem main (N : Nat) (hN : 4 ≤ N) (o : Bool) (rules : List Rule) (hwf : WellFormed 1 o rules = true) :
    rightTo N 1 rules = false := by
  have hok : ∀ rl ∈ rules, okRule rl = true := by
    unfold WellFormed at hwf
    rw [Bool.and_eq_true] at hwf
    exact ok_of_wf rules.length o rules 0 hwf.2
  have hsame := same_answer 4 63 0 rules hok
  by_contra hne
  have hr : rightTo N 1 rules = true := by simpa using hne
  unfold rightTo at hr
  rw [List.all_eq_true] at hr
  have h3 := hr 3 (List.mem_range.mpr (by omega))
  simp only at h3
  rw [List.all_eq_true] at h3
  have ha := h3 63 (List.mem_range.mpr (by decide))
  have hb := h3 0 (List.mem_range.mpr (by decide))
  rw [beq_iff_eq] at ha hb
  rw [col1] at ha
  rw [col2] at hb
  rw [hsame, hb] at ha
  exact Bool.noConfusion ha

end PEqualNP.Outside.L_meta_115654

theorem PEqualNP.Outside.L_meta_115654 : (¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 1 true rules = true ∧ PEqualNP.UniformTemplate.rightTo 4 1 rules = true) := by
  rintro ⟨rules, hwf, hr⟩
  have h := PEqualNP.Outside.L_meta_115654.main 4 (by omega) true rules hwf
  rw [h] at hr
  exact Bool.noConfusion hr
