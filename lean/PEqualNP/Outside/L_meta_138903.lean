import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138903_aux

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

variable {n : ℕ}

/-- The maximal false sets of `f`: `f Z = false` and `f (insert u Z) = true` for every `u ∉ Z`. -/
def MF (f : Finset (Fin n) → Bool) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun Z => f Z = false ∧ ∀ u, u ∉ Z → f (insert u Z) = true)

theorem mem_MF {f : Finset (Fin n) → Bool} {Z : Finset (Fin n)} :
    Z ∈ MF f ↔ (f Z = false ∧ ∀ u, u ∉ Z → f (insert u Z) = true) := by
  simp [MF]

theorem MF_split (f a b : Finset (Fin n) → Bool) :
    MF (fun U => f U || (a U && b U)) ⊆ MF (fun U => f U || a U) ∪ MF (fun U => f U || b U) := by
  intro Z hZ
  rw [mem_MF] at hZ
  obtain ⟨h0, h1⟩ := hZ
  rw [Finset.mem_union, mem_MF, mem_MF]
  have ha : ∀ u, u ∉ Z → (f (insert u Z) || a (insert u Z)) = true := by
    intro u hu
    have := h1 u hu
    revert this
    cases f (insert u Z) <;> cases a (insert u Z) <;> cases b (insert u Z) <;> simp
  have hb : ∀ u, u ∉ Z → (f (insert u Z) || b (insert u Z)) = true := by
    intro u hu
    have := h1 u hu
    revert this
    cases f (insert u Z) <;> cases a (insert u Z) <;> cases b (insert u Z) <;> simp
  revert h0
  cases f Z <;> cases a Z <;> cases b Z <;> simp_all

theorem card_MF_split (f a b : Finset (Fin n) → Bool) :
    (MF (fun U => f U || (a U && b U))).card ≤
      (MF (fun U => f U || a U)).card + (MF (fun U => f U || b U)).card :=
  le_trans (Finset.card_le_card (MF_split f a b)) (Finset.card_union_le _ _)

theorem sideTrue_congr {k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    {v w : Fin k → Bool} (h : ∀ j, j < i → v j = w j) :
    sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  rw [decide_eq_decide]
  apply or_congr Iff.rfl
  constructor
  · intro hv
    obtain ⟨j, hj, hji, hvj⟩ := hv
    exact ⟨j, hj, hji, (h j hji) ▸ hvj⟩
  · intro hw
    obtain ⟨j, hj, hji, hwj⟩ := hw
    exact ⟨j, hj, hji, (h j hji).symm ▸ hwj⟩

theorem fuel_eq (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d e : ℕ, ∀ j : Fin C.size, j.val < d → j.val < e →
      C.gateValFuel U d j = C.gateValFuel U e j := by
  intro d
  induction d with
  | zero => intro e j hd _; exact absurd hd (Nat.not_lt_zero _)
  | succ d ih =>
    intro e j hd he
    cases e with
    | zero => exact absurd he (Nat.not_lt_zero _)
    | succ e =>
      have key : ∀ k : Fin C.size, k < j → C.gateValFuel U d k = C.gateValFuel U e k := by
        intro k hk
        have hk' : k.val < j.val := hk
        exact ih e k (by omega) (by omega)
      simp only [gateValFuel]
      rw [sideTrue_congr _ _ _ _ key, sideTrue_congr _ _ _ _ key]

theorem gateVal_eq (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h1 : C.gateValFuel U C.size i = C.gateValFuel U (i.val + 1) i :=
    fuel_eq C U _ _ i i.isLt (Nat.lt_succ_self _)
  have key : ∀ k : Fin C.size, k < i → C.gateValFuel U i.val k = C.gateVal U k :=
    fun k hk => fuel_eq C U _ _ k hk k.isLt
  unfold gateVal
  rw [h1]
  simp only [gateValFuel]
  rw [sideTrue_congr _ _ _ _ key, sideTrue_congr _ _ _ _ key]
  rfl

/-- The OR of the vertices `V` and of the gates `S` of `C`. -/
def outF (C : AndCountCircuit n) (V : Finset (Fin n)) (S : Finset (Fin C.size))
    (U : Finset (Fin n)) : Bool :=
  decide ((∃ v ∈ V, v ∈ U) ∨ ∃ j ∈ S, C.gateVal U j = true)

theorem side_eq_outF (C : AndCountCircuit n) (U B : Finset (Fin n)) (F : Finset (Fin C.size))
    (i : Fin C.size) : sideTrue U B F i (C.gateVal U) = outF C B (F.filter (· < i)) U := by
  unfold sideTrue outF
  rw [decide_eq_decide]
  apply or_congr Iff.rfl
  simp only [Finset.mem_filter, and_assoc]

theorem outF_union (C : AndCountCircuit n) (V W : Finset (Fin n)) (S T : Finset (Fin C.size)) :
    (fun U => outF C V S U || outF C W T U) = outF C (V ∪ W) (S ∪ T) := by
  funext U
  unfold outF
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
  constructor
  · rintro ((⟨v, hv, hvU⟩ | ⟨j, hj, hjU⟩) | (⟨v, hv, hvU⟩ | ⟨j, hj, hjU⟩))
    · exact Or.inl ⟨v, Or.inl hv, hvU⟩
    · exact Or.inr ⟨j, Or.inl hj, hjU⟩
    · exact Or.inl ⟨v, Or.inr hv, hvU⟩
    · exact Or.inr ⟨j, Or.inr hj, hjU⟩
  · rintro (⟨v, hv | hv, hvU⟩ | ⟨j, hj | hj, hjU⟩)
    · exact Or.inl (Or.inl ⟨v, hv, hvU⟩)
    · exact Or.inr (Or.inl ⟨v, hv, hvU⟩)
    · exact Or.inl (Or.inr ⟨j, hj, hjU⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hjU⟩)

theorem outF_erase (C : AndCountCircuit n) (V : Finset (Fin n)) (S : Finset (Fin C.size))
    (i : Fin C.size) (hi : i ∈ S) :
    outF C V S = fun U => outF C V (S.erase i) U || C.gateVal U i := by
  funext U
  unfold outF
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_erase]
  constructor
  · rintro (h | ⟨j, hj, hjU⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hji : j = i
      · subst hji; exact Or.inr hjU
      · exact Or.inl (Or.inr ⟨j, ⟨hji, hj⟩, hjU⟩)
  · rintro ((h | ⟨j, ⟨_, hj⟩, hjU⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, hjU⟩
    · exact Or.inr ⟨i, hi, h⟩

theorem card_MF_outF (C : AndCountCircuit n) : ∀ k : ℕ, ∀ (V : Finset (Fin n)) (S : Finset (Fin C.size)),
    (∀ j ∈ S, j.val < k) → (MF (outF C V S)).card ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro V S hS
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => absurd (hS j hj) (Nat.not_lt_zero _))
    subst hS0
    have key : ∀ Z ∈ MF (outF C V ∅), ∀ x, x ∈ Z ↔ x ∉ V := by
      intro Z hZ x
      rw [mem_MF] at hZ
      obtain ⟨h0, h1⟩ := hZ
      have h0' : ∀ v ∈ V, v ∉ Z := by
        intro v hv hvZ
        have : outF C V ∅ Z = true := by unfold outF; simp only [decide_eq_true_eq]; exact Or.inl ⟨v, hv, hvZ⟩
        rw [this] at h0; exact Bool.noConfusion h0
      constructor
      · intro hx hxV; exact h0' x hxV hx
      · intro hxV
        by_contra hxZ
        have h2 := h1 x hxZ
        unfold outF at h2
        simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false, or_false] at h2
        obtain ⟨v, hv, hvU⟩ := h2
        rcases Finset.mem_insert.mp hvU with h | h
        · subst h; exact hxV hv
        · exact h0' v hv h
    rw [pow_zero, Finset.card_le_one]
    intro Z1 h1 Z2 h2
    ext x
    rw [key Z1 h1 x, key Z2 h2 x]
  | succ k ih =>
    intro V S hS
    by_cases hk : ∃ i ∈ S, i.val = k
    · obtain ⟨i, hiS, hik⟩ := hk
      have hlt : ∀ (F : Finset (Fin C.size)), ∀ j ∈ F.filter (· < i), j.val < k := by
        intro F j hj
        have := (Finset.mem_filter.mp hj).2
        have : j.val < i.val := this
        omega
      have hrest : ∀ j ∈ S.erase i, j.val < k := by
        intro j hj
        obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
        have h1 := hS j hjS
        have h2 : j.val ≠ k := fun h => hji (Fin.ext (by omega))
        omega
      rw [outF_erase C V S i hiS]
      have hg : (fun U => outF C V (S.erase i) U || C.gateVal U i) =
          fun U => outF C V (S.erase i) U ||
            (outF C (C.leftVars i) ((C.leftGates i).filter (· < i)) U &&
              outF C (C.rightVars i) ((C.rightGates i).filter (· < i)) U) := by
        funext U
        rw [gateVal_eq, side_eq_outF, side_eq_outF]
      rw [hg]
      refine le_trans (card_MF_split _ _ _) ?_
      rw [outF_union, outF_union, pow_succ, mul_two]
      apply add_le_add
      · apply ih
        intro j hj
        rcases Finset.mem_union.mp hj with h | h
        · exact hrest j h
        · exact hlt _ j h
      · apply ih
        intro j hj
        rcases Finset.mem_union.mp hj with h | h
        · exact hrest j h
        · exact hlt _ j h
    · have h' : ∀ j ∈ S, j.val < k := by
        intro j hj
        have h1 := hS j hj
        have h2 : j.val ≠ k := fun h => hk ⟨j, hj, h⟩
        omega
      exact le_trans (ih V S h') (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))

/-- An AND-count circuit of size `s` has at most `2 ^ s` maximal false sets; so a family of more
  than `2 ^ K` sets that every candidate circuit must make maximal false rules out every circuit
  of size `≤ K`. -/
theorem no_circuit {K : ℕ} (P : Finset (Fin n) → Prop) (M : Finset (Finset (Fin n)))
    (hM : ∀ I ∈ M, P I) (hK : 2 ^ K < M.card) :
    ¬ ∃ C : AndCountCircuit n, C.WellFormed ∧ C.size ≤ K ∧ ∀ I : Finset (Fin n), P I →
      C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true := by
  intro h
  obtain ⟨C, _, hs, hC⟩ := h
  have hsub : M ⊆ MF (outF C C.outVars C.outGates) := by
    intro I hI
    rw [mem_MF]
    exact hC I (hM I hI)
  have h1 := Finset.card_le_card hsub
  have h2 := card_MF_outF C C.size C.outVars C.outGates (fun j _ => j.isLt)
  have h3 : 2 ^ C.size ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hs
  omega

theorem mem_MF_zero (C : AndCountCircuit n) (V : Finset (Fin n)) (Z : Finset (Fin n))
    (hZ : Z ∈ MF (outF C V ∅)) (x : Fin n) : x ∈ Z ↔ x ∉ V := by
  rw [mem_MF] at hZ
  obtain ⟨h0, h1⟩ := hZ
  have h0' : ∀ v ∈ V, v ∉ Z := by
    intro v hv hvZ
    have : outF C V ∅ Z = true := by unfold outF; simp only [decide_eq_true_eq]; exact Or.inl ⟨v, hv, hvZ⟩
    rw [this] at h0; exact Bool.noConfusion h0
  constructor
  · intro hx hxV; exact h0' x hxV hx
  · intro hxV
    by_contra hxZ
    have h2 := h1 x hxZ
    unfold outF at h2
    simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false, or_false] at h2
    obtain ⟨v, hv, hvU⟩ := h2
    rcases Finset.mem_insert.mp hvU with h | h
    · subst h; exact hxV hv
    · exact h0' v hv h

/-- How many sides of gate `i` miss the vertex `x` (0, 1 or 2). -/
def nfree (C : AndCountCircuit n) (x : Fin n) (i : ℕ) : ℕ :=
  if h : i < C.size then
    (if x ∈ C.leftVars ⟨i, h⟩ then 0 else 1) + (if x ∈ C.rightVars ⟨i, h⟩ then 0 else 1)
  else 1

/-- Tight case: if `2 ^ k` sets are maximal false for the OR of `V` and gates below `k`, then the
  number of them containing `x` is `0` when `x ∈ V`, else the product of `nfree` over the gates
  below `k`. -/
theorem tight (C : AndCountCircuit n) : ∀ k : ℕ, ∀ (V : Finset (Fin n)) (S : Finset (Fin C.size)),
    (∀ j ∈ S, j.val < k) → ∀ M : Finset (Finset (Fin n)), M ⊆ MF (outF C V S) → M.card = 2 ^ k →
    ∀ x : Fin n, (M.filter (fun Z => x ∈ Z)).card =
      if x ∈ V then 0 else ∏ i ∈ Finset.range k, nfree C x i := by
  intro k
  induction k with
  | zero =>
    intro V S hS M hM hc x
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => absurd (hS j hj) (Nat.not_lt_zero _))
    subst hS0
    rw [pow_zero, Finset.card_eq_one] at hc
    obtain ⟨Z, rfl⟩ := hc
    have hZ := mem_MF_zero C V Z (hM (Finset.mem_singleton_self Z)) x
    rw [Finset.prod_range_zero]
    by_cases hx : x ∈ Z
    · have hxV : x ∉ V := hZ.mp hx
      rw [Finset.filter_singleton]
      simp [hx, hxV]
    · have hxV : x ∈ V := by by_contra h; exact hx (hZ.mpr h)
      rw [Finset.filter_singleton]
      simp [hx, hxV]
  | succ k ih =>
    intro V S hS M hM hc x
    by_cases hk : ∃ i ∈ S, i.val = k
    · obtain ⟨i, hiS, hik⟩ := hk
      have hlt : ∀ (F : Finset (Fin C.size)), ∀ j ∈ F.filter (· < i), j.val < k := by
        intro F j hj
        have := (Finset.mem_filter.mp hj).2
        have : j.val < i.val := this
        omega
      have hrest : ∀ j ∈ S.erase i, j.val < k := by
        intro j hj
        obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
        have h1 := hS j hjS
        have h2 : j.val ≠ k := fun h => hji (Fin.ext (by omega))
        omega
      have hall : ∀ T : Finset (Fin C.size), ∀ j ∈ S.erase i ∪ T.filter (· < i), j.val < k := by
        intro T j hj
        rcases Finset.mem_union.mp hj with h | h
        · exact hrest j h
        · exact hlt _ j h
      have hF : outF C V S = fun U => outF C V (S.erase i) U ||
            (outF C (C.leftVars i) ((C.leftGates i).filter (· < i)) U &&
              outF C (C.rightVars i) ((C.rightGates i).filter (· < i)) U) := by
        rw [outF_erase C V S i hiS]
        funext U
        rw [gateVal_eq, side_eq_outF, side_eq_outF]
      set FA := outF C (V ∪ C.leftVars i) (S.erase i ∪ (C.leftGates i).filter (· < i)) with hFA
      set FB := outF C (V ∪ C.rightVars i) (S.erase i ∪ (C.rightGates i).filter (· < i)) with hFB
      have hsplit : M ⊆ MF FA ∪ MF FB := by
        intro Z hZ
        have := MF_split _ _ _ (hF ▸ hM hZ)
        rw [outF_union, outF_union] at this
        exact this
      set MA := M.filter (fun Z => Z ∈ MF FA) with hMA
      set MB := M.filter (fun Z => Z ∉ MF FA) with hMB
      have hMAsub : MA ⊆ MF FA := fun Z hZ => (Finset.mem_filter.mp hZ).2
      have hMBsub : MB ⊆ MF FB := by
        intro Z hZ
        obtain ⟨hZM, hZA⟩ := Finset.mem_filter.mp hZ
        rcases Finset.mem_union.mp (hsplit hZM) with h | h
        · exact absurd h hZA
        · exact h
      have hA := le_trans (Finset.card_le_card hMAsub) (card_MF_outF C k _ _ (hall _))
      have hB := le_trans (Finset.card_le_card hMBsub) (card_MF_outF C k _ _ (hall _))
      have hsum : MA.card + MB.card = M.card := Finset.card_filter_add_card_filter_not (s := M) (fun Z => Z ∈ MF FA)
      rw [hc, pow_succ] at hsum
      have hcA : MA.card = 2 ^ k := by omega
      have hcB : MB.card = 2 ^ k := by omega
      have eA := ih _ _ (hall _) MA hMAsub hcA x
      have eB := ih _ _ (hall _) MB hMBsub hcB x
      have hcount : (M.filter (fun Z => x ∈ Z)).card =
          (MA.filter (fun Z => x ∈ Z)).card + (MB.filter (fun Z => x ∈ Z)).card := by
        rw [hMA, hMB, Finset.filter_comm (p := fun Z => Z ∈ MF FA), Finset.filter_comm (p := fun Z => Z ∉ MF FA)]
        exact (Finset.card_filter_add_card_filter_not (fun Z => Z ∈ MF FA)).symm
      rw [hcount, eA, eB, Finset.prod_range_succ]
      have hki : k < C.size := by have := i.isLt; omega
      have hnf : nfree C x k = (if x ∈ C.leftVars i then 0 else 1) + (if x ∈ C.rightVars i then 0 else 1) := by
        unfold nfree
        simp only [hki, ↓reduceDIte]
        have : (⟨k, hki⟩ : Fin C.size) = i := Fin.ext hik.symm
        rw [this]
      rw [hnf]
      simp only [Finset.mem_union]
      by_cases hV : x ∈ V
      · simp [hV]
      · by_cases hL : x ∈ C.leftVars i <;> by_cases hR : x ∈ C.rightVars i <;> simp [hV, hL, hR, mul_two]
    · have h' : ∀ j ∈ S, j.val < k := by
        intro j hj
        have h1 := hS j hj
        have h2 : j.val ≠ k := fun h => hk ⟨j, hj, h⟩
        omega
      have := le_trans (Finset.card_le_card hM) (card_MF_outF C k V S h')
      rw [hc, pow_succ] at this
      have : 0 < 2 ^ k := by positivity
      omega

theorem nfree_le (C : AndCountCircuit n) (x : Fin n) (i : ℕ) : nfree C x i ≤ 2 := by
  unfold nfree
  split_ifs <;> omega

/-- The tight case for three ANDs: eight sets that every candidate circuit must make maximal false,
  and a vertex in 3, 5, 6 or 7 of them, rule out every circuit with at most three ANDs. -/
theorem no_circuit_tight (P : Finset (Fin n) → Prop) (M : Finset (Finset (Fin n))) (x : Fin n)
    (hM : ∀ I ∈ M, P I) (hcard : M.card = 8)
    (hx : (M.filter (fun Z => x ∈ Z)).card ∈ ({3, 5, 6, 7} : Finset ℕ)) :
    ¬ ∃ C : AndCountCircuit n, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin n), P I →
      C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true := by
  intro h
  obtain ⟨C, _, hs, hC⟩ := h
  have hsub : M ⊆ MF (outF C C.outVars C.outGates) := by
    intro I hI
    rw [mem_MF]
    exact hC I (hM I hI)
  have hle := le_trans (Finset.card_le_card hsub) (card_MF_outF C C.size C.outVars C.outGates (fun j _ => j.isLt))
  have h3 : C.size = 3 := by
    rw [hcard] at hle
    by_contra hne
    have : C.size ≤ 2 := by omega
    have : 2 ^ C.size ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
    omega
  have e := tight C 3 C.outVars C.outGates (fun j _ => h3 ▸ j.isLt) M hsub (by rw [hcard]; norm_num) x
  rw [e] at hx
  split_ifs at hx
  · simp at hx
  · have a0 := nfree_le C x 0
    have a1 := nfree_le C x 1
    have a2 := nfree_le C x 2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hx
    interval_cases (nfree C x 0) <;> interval_cases (nfree C x 1) <;> interval_cases (nfree C x 2) <;> simp at hx

end PEqualNP.Outside.L_meta_138903_aux

-- the 8 maximal independent sets of the graph; vertex 0 lies in 3 of them
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_meta_138903 :
    ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro h
  simp only [] at h
  exact PEqualNP.Outside.L_meta_138903_aux.no_circuit_tight _ ({{0, 3}, {2, 3}, {2, 4}, {0, 1, 5}, {2, 5}, {0, 1, 6}, {1, 4, 6}, {3, 7}} : Finset (Finset (Fin 8))) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
