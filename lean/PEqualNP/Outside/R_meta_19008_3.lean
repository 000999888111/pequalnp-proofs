import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_19008_3
    (hSmallExtra :
      have x1 : Finset ℕ := [(2147418115 : ℕ), (663661903884 : ℕ), (34144976944 : ℕ), (728266375360 : ℕ), (21653750532 : ℕ), (103293914128 : ℕ), (26322415680 : ℕ), (344922804352 : ℕ), (414195942664 : ℕ), (581968119809 : ℕ), (1065151898146 : ℕ)].toFinset;
      have x2 : ℕ := (1099511562240 : ℕ);
      have x3 : ℕ := (1099511627775 : ℕ);
      ∀ (x4 x5 : ℕ) (x6 x7 : Finset ℕ),
        have x8 : Finset ℕ := Insert.insert (x4 ||| (1099511627776 : ℕ)) (Insert.insert (x5 ||| (2199023255552 : ℕ)) x1);
        have x9 : Finset ℕ := {x9 ∈ x6 | x9 ≤ x3};
        have x10 : Finset ℕ := Finset.image₂ (fun (x10 x11 : ℕ) => x10 &&& x11) x9 x9;
        have x11 : Finset ℕ := Finset.image₂ (fun (x11 x12 : ℕ) => x11 &&& x12 &&& x3 ||| if (x11 ||| x12) &&& (3298534883328 : ℕ) = (3298534883328 : ℕ) then (1099511627776 : ℕ) else (0 : ℕ)) x6 x6;
        x4 ∈ x10 →
        x5 ∈ x10 →
        x4 ≤ x3 ∧ x5 ≤ x3 ∧ x4 ≠ x5 →
        (x4 ||| (1099511627776 : ℕ)) ∈ x6 ∧ (x5 ||| (2199023255552 : ℕ)) ∈ x6 →
        x4 &&& x2 ≠ (0 : ℕ) →
        x5 &&& x2 ≠ (0 : ℕ) →
        x4 &&& x5 &&& x2 = (0 : ℕ) →
        (∀ x17 ∈ x6 \ x8, ∃ x19 ∈ x6, ∃ x20 ∈ x6, x19 < x17 ∧ x20 < x17 ∧ x17 = x19 ||| x20) →
        (∀ x18 ∈ x6, x18 < (4398046511104 : ℕ) ∧ x18 ≠ (0 : ℕ) ∧ ∀ x20 < (42 : ℕ), x18.testBit x20 = Bool.true → ∃ x23 ∈ x6 ∩ x8, x23 ||| x18 = x18 ∧ x23.testBit x20 = Bool.true) →
        (1 : ℕ) ≤ (x6 \ x8).card ∧ (x6 \ x8).card ≤ (4 : ℕ) →
        (x6 \ x8).card + (2 : ℕ) * x7.card ≤ (20 : ℕ) →
        (1 : ℕ) ≤ x7.card ∧ x7.card ≤ (9 : ℕ) →
        (∀ x22 ∈ Insert.insert (40 : ℕ) (Finset.range (16 : ℕ)), ∃ x24 ∈ x7, x24.testBit x22 = Bool.true) →
        (∀ x23 ∈ x7, x23 ∈ x11 ∧ x23 &&& x2 = (0 : ℕ) ∧ ∀ x25 ∈ x11, x25 &&& x2 = (0 : ℕ) → x23 ||| x25 = x25 → x25 = x23) →
        (∀ x24 ∈ x7, ∃ x26 < (41 : ℕ), x24.testBit x26 = Bool.true ∧ ∀ x27 ∈ x7, x27.testBit x26 = Bool.true → x27 = x24) →
        False)
    (hManyExtra :
      have x1 : Finset ℕ := [(2147418115 : ℕ), (663661903884 : ℕ), (34144976944 : ℕ), (728266375360 : ℕ), (21653750532 : ℕ), (103293914128 : ℕ), (26322415680 : ℕ), (344922804352 : ℕ), (414195942664 : ℕ), (581968119809 : ℕ), (1065151898146 : ℕ)].toFinset;
      have x2 : ℕ := (1099511562240 : ℕ);
      have x3 : ℕ := (1099511627775 : ℕ);
      ∀ (x4 x5 : ℕ) (x6 x7 : Finset ℕ),
        have x8 : Finset ℕ := Insert.insert (x4 ||| (1099511627776 : ℕ)) (Insert.insert (x5 ||| (2199023255552 : ℕ)) x1);
        have x9 : Finset ℕ := {x9 ∈ x6 | x9 ≤ x3};
        have x10 : Finset ℕ := Finset.image₂ (fun (x10 x11 : ℕ) => x10 &&& x11) x9 x9;
        have x11 : Finset ℕ := Finset.image₂ (fun (x11 x12 : ℕ) => x11 &&& x12 &&& x3 ||| if (x11 ||| x12) &&& (3298534883328 : ℕ) = (3298534883328 : ℕ) then (1099511627776 : ℕ) else (0 : ℕ)) x6 x6;
        x4 ∈ x10 →
        x5 ∈ x10 →
        x4 ≤ x3 ∧ x5 ≤ x3 ∧ x4 ≠ x5 →
        (x4 ||| (1099511627776 : ℕ)) ∈ x6 ∧ (x5 ||| (2199023255552 : ℕ)) ∈ x6 →
        x4 &&& x2 ≠ (0 : ℕ) →
        x5 &&& x2 ≠ (0 : ℕ) →
        x4 &&& x5 &&& x2 = (0 : ℕ) →
        (∀ x17 ∈ x6 \ x8, ∃ x19 ∈ x6, ∃ x20 ∈ x6, x19 < x17 ∧ x20 < x17 ∧ x17 = x19 ||| x20) →
        (∀ x18 ∈ x6, x18 < (4398046511104 : ℕ) ∧ x18 ≠ (0 : ℕ) ∧ ∀ x20 < (42 : ℕ), x18.testBit x20 = Bool.true → ∃ x23 ∈ x6 ∩ x8, x23 ||| x18 = x18 ∧ x23.testBit x20 = Bool.true) →
        (5 : ℕ) ≤ (x6 \ x8).card ∧ (x6 \ x8).card ≤ (18 : ℕ) →
        (x6 \ x8).card + (2 : ℕ) * x7.card ≤ (20 : ℕ) →
        (1 : ℕ) ≤ x7.card ∧ x7.card ≤ (7 : ℕ) →
        (∀ x22 ∈ Insert.insert (40 : ℕ) (Finset.range (16 : ℕ)), ∃ x24 ∈ x7, x24.testBit x22 = Bool.true) →
        (∀ x23 ∈ x7, x23 ∈ x11 ∧ x23 &&& x2 = (0 : ℕ) ∧ ∀ x25 ∈ x11, x25 &&& x2 = (0 : ℕ) → x23 ||| x25 = x25 → x25 = x23) →
        (∀ x24 ∈ x7, ∃ x26 < (41 : ℕ), x24.testBit x26 = Bool.true ∧ ∀ x27 ∈ x7, x27.testBit x26 = Bool.true → x27 = x24) →
        False) :
    have x1 : Finset ℕ := [(2147418115 : ℕ), (663661903884 : ℕ), (34144976944 : ℕ), (728266375360 : ℕ), (21653750532 : ℕ), (103293914128 : ℕ), (26322415680 : ℕ), (344922804352 : ℕ), (414195942664 : ℕ), (581968119809 : ℕ), (1065151898146 : ℕ)].toFinset; have x2 : ℕ := (1099511562240 : ℕ); have x3 : ℕ := (1099511627775 : ℕ); ∀ (x4 x5 : ℕ) (x6 x7 : Finset ℕ),   have x8 : Finset ℕ := Insert.insert (x4 ||| (1099511627776 : ℕ)) (Insert.insert (x5 ||| (2199023255552 : ℕ)) x1);   have x9 : Finset ℕ := {x9 ∈ x6 | x9 ≤ x3};   have x10 : Finset ℕ := Finset.image₂ (fun (x10 x11 : ℕ) => x10 &&& x11) x9 x9;   have x11 : Finset ℕ := Finset.image₂ (fun (x11 x12 : ℕ) => x11 &&& x12 &&& x3 ||| if (x11 ||| x12) &&& (3298534883328 : ℕ) = (3298534883328 : ℕ) then (1099511627776 : ℕ) else (0 : ℕ)) x6 x6;   x4 ∈ x10 → x5 ∈ x10 → x4 &&& x2 ≠ (0 : ℕ) → x5 &&& x2 ≠ (0 : ℕ) → x4 &&& x5 &&& x2 = (0 : ℕ) → (∀ x17 ∈ x6 \ x8, ∃ x19 ∈ x6, ∃ x20 ∈ x6, x19 < x17 ∧ x20 < x17 ∧ x17 = x19 ||| x20) → (∀ x18 ∈ x6, x18 < (4398046511104 : ℕ) ∧ x18 ≠ (0 : ℕ) ∧ ∀ x20 < (42 : ℕ), x18.testBit x20 = Bool.true → ∃ x23 ∈ x6 ∩ x8, x23 ||| x18 = x18 ∧ x23.testBit x20 = Bool.true) → (1 : ℕ) ≤ (x6 \ x8).card → (x6 \ x8).card + (2 : ℕ) * x7.card ≤ (20 : ℕ) → x7.card ≤ (9 : ℕ) → (∀ x22 ∈ Insert.insert (40 : ℕ) (Finset.range (16 : ℕ)), ∃ x24 ∈ x7, x24.testBit x22 = Bool.true) → (∀ x23 ∈ x7, x23 ∈ x11 ∧ x23 &&& x2 = (0 : ℕ) ∧ ∀ x25 ∈ x11, x25 &&& x2 = (0 : ℕ) → x23 ||| x25 = x25 → x25 = x23) → (∀ x24 ∈ x7, ∃ x26 < (41 : ℕ), x24.testBit x26 = Bool.true ∧ ∀ x27 ∈ x7, x27.testBit x26 = Bool.true → x27 = x24) → False := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 h4Mem h5Mem h4Nz h5Nz h45Disj hDag hSub hC1 hC20 hC9 hCov hMax hUniq
  have hx4Le : x4 ≤ x3 := by
    rcases Finset.mem_image₂.mp h4Mem with ⟨a, ha9, b, _, rfl⟩
    exact Nat.le_trans Nat.and_le_left (Finset.mem_filter.mp ha9).2
  have hx5Le : x5 ≤ x3 := by
    rcases Finset.mem_image₂.mp h5Mem with ⟨a, ha9, b, _, rfl⟩
    exact Nat.le_trans Nat.and_le_left (Finset.mem_filter.mp ha9).2
  have hx4Ne5 : x4 ≠ x5 := by
    intro heq
    rw [heq] at h45Disj
    have hSelf : x5 &&& x5 = x5 := Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_and, Bool.and_self]
    rw [hSelf] at h45Disj
    exact h5Nz h45Disj
  have hx3Lt40 : x3 < (2 : ℕ) ^ (40 : ℕ) := by dsimp only [x3]; omega
  have hx3Lt41 : x3 < (2 : ℕ) ^ (41 : ℕ) := by dsimp only [x3]; omega
  have hBit40 : ∀ n : ℕ, n ≤ x3 → n.testBit (40 : ℕ) = false :=
    fun n hn => Nat.testBit_eq_false_of_lt (Nat.lt_of_le_of_lt hn hx3Lt40)
  have hBit41 : ∀ n : ℕ, n ≤ x3 → n.testBit (41 : ℕ) = false :=
    fun n hn => Nat.testBit_eq_false_of_lt (Nat.lt_of_le_of_lt hn hx3Lt41)
  have hx1Le : ∀ t ∈ x1, t ≤ x3 := by
    intro t ht
    dsimp only [x1, x3] at ht ⊢
    rw [List.mem_toFinset] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hPow40 : (1099511627776 : ℕ) = (2 : ℕ) ^ (40 : ℕ) := by omega
  have hPow41 : (2199023255552 : ℕ) = (2 : ℕ) ^ (41 : ℕ) := by omega
  have hMask40 : (3298534883328 : ℕ).testBit (40 : ℕ) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_true (by omega)
  have hMask41 : (3298534883328 : ℕ).testBit (41 : ℕ) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_true (by omega)
  have hP41B40 : (2199023255552 : ℕ).testBit (40 : ℕ) = false := by
    rw [hPow41, Nat.testBit_two_pow]
    decide
  have hP40B41 : (1099511627776 : ℕ).testBit (41 : ℕ) = false := by
    rw [hPow40, Nat.testBit_two_pow]
    decide
  rcases hCov (40 : ℕ) (Finset.mem_insert_self _ _) with ⟨y40, hy40Mem, hy40Bit⟩
  have hx7Pos : (1 : ℕ) ≤ x7.card := Finset.Nonempty.card_pos ⟨y40, hy40Mem⟩
  rcases Finset.mem_image₂.mp (hMax y40 hy40Mem).1 with ⟨a, ha6, b, hb6, hy40Eq⟩
  have hCond : (a ||| b) &&& (3298534883328 : ℕ) = (3298534883328 : ℕ) := by
    by_contra hNe
    rw [← hy40Eq, if_neg hNe, Nat.or_zero, Nat.testBit_and, hBit40 x3 (Nat.le_refl _), Bool.and_false] at hy40Bit
    exact Bool.noConfusion hy40Bit
  have hOr40 : (a ||| b).testBit (40 : ℕ) = true := by
    have h := congrArg (fun n => Nat.testBit n (40 : ℕ)) hCond
    rw [Nat.testBit_and, hMask40, Bool.and_true] at h
    exact h
  have hOr41 : (a ||| b).testBit (41 : ℕ) = true := by
    have h := congrArg (fun n => Nat.testBit n (41 : ℕ)) hCond
    rw [Nat.testBit_and, hMask41, Bool.and_true] at h
    exact h
  have hEx40 : ∃ u ∈ x6, u.testBit (40 : ℕ) = true := by
    rw [Nat.testBit_or, Bool.or_eq_true] at hOr40
    rcases hOr40 with ha40 | hb40
    · exact ⟨a, ha6, ha40⟩
    · exact ⟨b, hb6, hb40⟩
  have hEx41 : ∃ v ∈ x6, v.testBit (41 : ℕ) = true := by
    rw [Nat.testBit_or, Bool.or_eq_true] at hOr41
    rcases hOr41 with ha41 | hb41
    · exact ⟨a, ha6, ha41⟩
    · exact ⟨b, hb6, hb41⟩
  have hSeed4 : (x4 ||| (1099511627776 : ℕ)) ∈ x6 := by
    rcases hEx40 with ⟨u, hu6, hu40⟩
    rcases (hSub u hu6).2.2 (40 : ℕ) (by omega) hu40 with ⟨s, hsMem, _, hsBit40⟩
    have hs6 : s ∈ x6 := (Finset.mem_inter.mp hsMem).1
    have hs8 : s ∈ x8 := (Finset.mem_inter.mp hsMem).2
    rcases Finset.mem_insert.mp hs8 with rfl | hs8'
    · exact hs6
    · rcases Finset.mem_insert.mp hs8' with rfl | hs1
      · rw [Nat.testBit_or, hBit40 x5 hx5Le, hP41B40] at hsBit40
        exact Bool.noConfusion hsBit40
      · rw [hBit40 s (hx1Le s hs1)] at hsBit40
        exact Bool.noConfusion hsBit40
  have hSeed5 : (x5 ||| (2199023255552 : ℕ)) ∈ x6 := by
    rcases hEx41 with ⟨v, hv6, hv41⟩
    rcases (hSub v hv6).2.2 (41 : ℕ) (by omega) hv41 with ⟨s, hsMem, _, hsBit41⟩
    have hs6 : s ∈ x6 := (Finset.mem_inter.mp hsMem).1
    have hs8 : s ∈ x8 := (Finset.mem_inter.mp hsMem).2
    rcases Finset.mem_insert.mp hs8 with rfl | hs8'
    · rw [Nat.testBit_or, hBit41 x4 hx4Le, hP40B41] at hsBit41
      exact Bool.noConfusion hsBit41
    · rcases Finset.mem_insert.mp hs8' with rfl | hs1
      · exact hs6
      · rw [hBit41 s (hx1Le s hs1)] at hsBit41
        exact Bool.noConfusion hsBit41
  by_cases hSmall : (x6 \ x8).card ≤ (4 : ℕ)
  · exact hSmallExtra x4 x5 x6 x7 h4Mem h5Mem ⟨hx4Le, hx5Le, hx4Ne5⟩ ⟨hSeed4, hSeed5⟩ h4Nz h5Nz h45Disj hDag hSub ⟨hC1, hSmall⟩ hC20 ⟨hx7Pos, hC9⟩ hCov hMax hUniq
  · have hBig5 : (5 : ℕ) ≤ (x6 \ x8).card := by omega
    have hLe18 : (x6 \ x8).card ≤ (18 : ℕ) := by omega
    have hLe7 : x7.card ≤ (7 : ℕ) := by omega
    exact hManyExtra x4 x5 x6 x7 h4Mem h5Mem ⟨hx4Le, hx5Le, hx4Ne5⟩ ⟨hSeed4, hSeed5⟩ h4Nz h5Nz h45Disj hDag hSub ⟨hBig5, hLe18⟩ hC20 ⟨hx7Pos, hLe7⟩ hCov hMax hUniq
