import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115564

def rules : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.prev 11, PEqualNP.UniformTemplate.Rule.prev 4, PEqualNP.UniformTemplate.Rule.prev 5, PEqualNP.UniformTemplate.Rule.prev 6, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.ex 1 9, PEqualNP.UniformTemplate.Rule.ex 2 10]

theorem short : rules.length ≤ 11 := by decide

theorem formed : PEqualNP.UniformTemplate.WellFormed 2 true rules = true := by decide +kernel

def ok (n m : Nat) : Bool :=
  PEqualNP.UniformTemplate.answer n 2 m rules == PEqualNP.UniformTemplate.threeCol n m

def okRange (n a b : Nat) : Bool := (List.range' a b).all (ok n)

theorem ofRange {n a b : Nat} (h : okRange n a b = true) (m : Nat) (h1 : a ≤ m) (h2 : m < a + b) :
    ok n m = true := by
  unfold okRange at h
  rw [List.all_eq_true] at h
  exact h m (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem allRange (p : Nat → Bool) (N : Nat) (h : ∀ m, m < N → p m = true) : (List.range N).all p = true := by
  rw [List.all_eq_true]
  intro m hm
  exact h m (List.mem_range.mp hm)

noncomputable def c0 : { _u : Unit // okRange 1 0 1 = true } := ⟨(), by decide +kernel⟩

noncomputable def c1 : { _u : Unit // okRange 2 0 2 = true } := ⟨c0.1, by decide +kernel⟩

noncomputable def c2 : { _u : Unit // okRange 3 0 8 = true } := ⟨c1.1, by decide +kernel⟩

noncomputable def c3 : { _u : Unit // okRange 4 0 4 = true } := ⟨c2.1, by decide +kernel⟩

noncomputable def c4 : { _u : Unit // okRange 4 4 4 = true } := ⟨c3.1, by decide +kernel⟩

noncomputable def c5 : { _u : Unit // okRange 4 8 4 = true } := ⟨c4.1, by decide +kernel⟩

noncomputable def c6 : { _u : Unit // okRange 4 12 4 = true } := ⟨c5.1, by decide +kernel⟩

noncomputable def c7 : { _u : Unit // okRange 4 16 4 = true } := ⟨c6.1, by decide +kernel⟩

noncomputable def c8 : { _u : Unit // okRange 4 20 4 = true } := ⟨c7.1, by decide +kernel⟩

noncomputable def c9 : { _u : Unit // okRange 4 24 4 = true } := ⟨c8.1, by decide +kernel⟩

noncomputable def c10 : { _u : Unit // okRange 4 28 4 = true } := ⟨c9.1, by decide +kernel⟩

noncomputable def c11 : { _u : Unit // okRange 4 32 4 = true } := ⟨c10.1, by decide +kernel⟩

noncomputable def c12 : { _u : Unit // okRange 4 36 4 = true } := ⟨c11.1, by decide +kernel⟩

noncomputable def c13 : { _u : Unit // okRange 4 40 4 = true } := ⟨c12.1, by decide +kernel⟩

noncomputable def c14 : { _u : Unit // okRange 4 44 4 = true } := ⟨c13.1, by decide +kernel⟩

noncomputable def c15 : { _u : Unit // okRange 4 48 4 = true } := ⟨c14.1, by decide +kernel⟩

noncomputable def c16 : { _u : Unit // okRange 4 52 4 = true } := ⟨c15.1, by decide +kernel⟩

noncomputable def c17 : { _u : Unit // okRange 4 56 4 = true } := ⟨c16.1, by decide +kernel⟩

noncomputable def c18 : { _u : Unit // okRange 4 60 4 = true } := ⟨c17.1, by decide +kernel⟩

theorem side1 (m : Nat) (hm : m < 1) : ok 1 m = true := by
  exact ofRange c0.2 m (by omega) (by omega)

theorem side2 (m : Nat) (hm : m < 2) : ok 2 m = true := by
  exact ofRange c1.2 m (by omega) (by omega)

theorem side3 (m : Nat) (hm : m < 8) : ok 3 m = true := by
  exact ofRange c2.2 m (by omega) (by omega)

theorem side4 (m : Nat) (hm : m < 64) : ok 4 m = true := by
  have hc : (0 ≤ m ∧ m < 4) ∨ (4 ≤ m ∧ m < 8) ∨ (8 ≤ m ∧ m < 12) ∨ (12 ≤ m ∧ m < 16) ∨ (16 ≤ m ∧ m < 20) ∨ (20 ≤ m ∧ m < 24) ∨ (24 ≤ m ∧ m < 28) ∨ (28 ≤ m ∧ m < 32) ∨ (32 ≤ m ∧ m < 36) ∨ (36 ≤ m ∧ m < 40) ∨ (40 ≤ m ∧ m < 44) ∨ (44 ≤ m ∧ m < 48) ∨ (48 ≤ m ∧ m < 52) ∨ (52 ≤ m ∧ m < 56) ∨ (56 ≤ m ∧ m < 60) ∨ (60 ≤ m ∧ m < 64) := by omega
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ofRange c3.2 m (by omega) (by omega)
  · exact ofRange c4.2 m (by omega) (by omega)
  · exact ofRange c5.2 m (by omega) (by omega)
  · exact ofRange c6.2 m (by omega) (by omega)
  · exact ofRange c7.2 m (by omega) (by omega)
  · exact ofRange c8.2 m (by omega) (by omega)
  · exact ofRange c9.2 m (by omega) (by omega)
  · exact ofRange c10.2 m (by omega) (by omega)
  · exact ofRange c11.2 m (by omega) (by omega)
  · exact ofRange c12.2 m (by omega) (by omega)
  · exact ofRange c13.2 m (by omega) (by omega)
  · exact ofRange c14.2 m (by omega) (by omega)
  · exact ofRange c15.2 m (by omega) (by omega)
  · exact ofRange c16.2 m (by omega) (by omega)
  · exact ofRange c17.2 m (by omega) (by omega)
  · exact ofRange c18.2 m (by omega) (by omega)

theorem right : PEqualNP.UniformTemplate.rightTo 4 2 rules = true := by
  unfold PEqualNP.UniformTemplate.rightTo
  apply allRange
  intro k hk
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact allRange _ _ (fun m hm => side1 m hm)
  · exact allRange _ _ (fun m hm => side2 m hm)
  · exact allRange _ _ (fun m hm => side3 m hm)
  · exact allRange _ _ (fun m hm => side4 m hm)

end PEqualNP.Outside.L_meta_115564

theorem PEqualNP.Outside.L_meta_115564 : (∃ rules : List PEqualNP.UniformTemplate.Rule, rules.length ≤ 11 ∧ PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ PEqualNP.UniformTemplate.rightTo 4 2 rules = true) :=
  ⟨PEqualNP.Outside.L_meta_115564.rules, PEqualNP.Outside.L_meta_115564.short, PEqualNP.Outside.L_meta_115564.formed, PEqualNP.Outside.L_meta_115564.right⟩
