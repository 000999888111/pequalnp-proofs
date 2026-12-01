import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115652

open PEqualNP.UniformTemplate

def rules : List Rule :=
  [.E 1 2, .eq 1 2, .or 1 2, .prev 10, .prev 4, .prev 5, .and 3 6, .not 7, .ex 1 8, .ex 2 9, .prev 4]

theorem short : rules.length ≤ 11 := by decide

theorem formed : WellFormed 3 false rules = true := by decide +kernel

theorem iter_add (n r m : Nat) (rs : List Rule) : ∀ (a b : Nat) (s : List Nat),
    iter n r m rs (a + b) s = iter n r m rs b (iter n r m rs a s) := by
  intro a
  induction a with
  | zero => intro b s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s
    rw [Nat.add_right_comm]
    exact ih b (PEqualNP.UniformTemplate.round n r m rs s)

theorem iter_cycle (n r m : Nat) (rs : List Rule) (s : List Nat) (p : Nat)
    (h : iter n r m rs p s = s) : ∀ q : Nat, iter n r m rs (q * p) s = s := by
  intro q
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q ih => rw [Nat.succ_mul, iter_add, ih, h]

def pre : Nat := 4
def per : Nat := 6

def ok (n j m : Nat) : Bool :=
  (iter n 3 m rules per (iter n 3 m rules pre (rules.map fun _ => 0)) ==
      iter n 3 m rules pre (rules.map fun _ => 0)) &&
    ((getRel (iter n 3 m rules j (iter n 3 m rules pre (rules.map fun _ => 0))) rules.length ==
      2 ^ (n ^ 3) - 1) == threeCol n m)

theorem ok_answer (n m q j : Nat) (hlen : rules.length * n ^ 3 = pre + q * per + j) (h : ok n j m = true) :
    (answer n 3 m rules == threeCol n m) = true := by
  unfold ok at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have hs : answer n 3 m rules =
      (getRel (iter n 3 m rules j (iter n 3 m rules pre (rules.map fun _ => 0))) rules.length ==
        2 ^ (n ^ 3) - 1) := by
    unfold answer
    rw [hlen, iter_add, iter_add, iter_cycle n 3 m rules _ per h.1]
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

noncomputable def c0 : { _u : Unit // okRange 1 1 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 2 0 0 2 = true } := ⟨c0.1, by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 3 5 0 8 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 4 4 0 16 = true } := ⟨c2.1, by decide +kernel⟩

noncomputable def c4 : { _u : Unit // okRange 4 4 0 32 = true } :=
  ⟨(), joinRange (a := 0) (b := 16) (c := 16) c3.2 (by decide +kernel)⟩

noncomputable def c5 : { _u : Unit // okRange 4 4 0 48 = true } :=
  ⟨(), joinRange (a := 0) (b := 32) (c := 16) c4.2 (by decide +kernel)⟩

noncomputable def c6 : { _u : Unit // okRange 4 4 0 64 = true } :=
  ⟨(), joinRange (a := 0) (b := 48) (c := 16) c5.2 (by decide +kernel)⟩

theorem right : rightTo 4 3 rules = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact allRange _ _ (fun m hm => side 1 (by decide) c0.2 m hm)
  · exact allRange _ _ (fun m hm => side 14 (by decide) c1.2 m hm)
  · exact allRange _ _ (fun m hm => side 48 (by decide) c2.2 m hm)
  · exact allRange _ _ (fun m hm => side 116 (by decide) c6.2 m hm)

end PEqualNP.Outside.L_meta_115652

theorem PEqualNP.Outside.L_meta_115652 : (∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 11 ∧ PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ PEqualNP.UniformTemplate.rightTo 4 3 rules = true) :=
  ⟨PEqualNP.Outside.L_meta_115652.rules, PEqualNP.Outside.L_meta_115652.short, PEqualNP.Outside.L_meta_115652.formed, PEqualNP.Outside.L_meta_115652.right⟩
