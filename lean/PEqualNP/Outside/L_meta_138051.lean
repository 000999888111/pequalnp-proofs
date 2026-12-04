import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138051

open PEqualNP.AndCount
open PEqualNP.AndCount.AndCountCircuit

abbrev V := Fin 8

theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v1 v2 : Fin k → Bool) (h : ∀ j, j < i → v1 j = v2 j) :
    sideTrue U B F i v1 = sideTrue U B F i v2 := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [← h j hji]⟩
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [h j hji]⟩

theorem gateValFuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      ∀ (d1 d2 : ℕ), i.val < d1 → i.val < d2 →
        C.gateValFuel U d1 i = C.gateValFuel U d2 i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi d1 d2 hd1 hd2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d1 ≠ 0) with ⟨k1, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0) with ⟨k2, rfl⟩
    simp only [gateValFuel]
    have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U k1 j = C.gateValFuel U k2 j := by
      intro j hji
      exact ih j (by omega) k1 k2 (by omega) (by omega)
    rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

theorem gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
       sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have heq : C.gateVal U i = C.gateValFuel U (i.val + 1) i :=
    gateValFuel_indep C U C.size i i.isLt C.size (i.val + 1) i.isLt (Nat.lt_succ_self _)
  rw [heq]
  simp only [gateValFuel]
  have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U i.val j = C.gateVal U j := by
    intro j hji
    exact gateValFuel_indep C U C.size j j.isLt i.val C.size hji j.isLt
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
      sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

def sideL (C : AndCountCircuit 8) (I : Finset V) (i : Fin C.size) : Bool :=
  sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)

def sideR (C : AndCountCircuit 8) (I : Finset V) (i : Fin C.size) : Bool :=
  sideTrue I (C.rightVars i) (C.rightGates i) i (C.gateVal I)

theorem unionSide (C : AndCountCircuit 8) (U I J B : Finset V)
    (F : Finset (Fin C.size)) (i : Fin C.size) (hU : U ⊆ I ∪ J)
    (ih : ∀ j < i, C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true) :
    sideTrue U B F i (C.gateVal U) = true →
    sideTrue I B F i (C.gateVal I) = true ∨ sideTrue J B F i (C.gateVal J) = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, hv, hu⟩ | ⟨j, hj, hji, ht⟩)
  · rcases Finset.mem_union.mp (hU hu) with h | h
    · exact Or.inl (Or.inl ⟨v, hv, h⟩)
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
  · rcases ih j hji ht with h | h
    · exact Or.inl (Or.inr ⟨j, hj, hji, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hji, h⟩)

def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def adjB (a b : V) : Bool :=
  (([132, 160, 193, 240, 232, 218, 188, 127] : List ℕ).getD a.val 0).testBit b.val

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 0 in
theorem hadj : ∀ a b : V, rel a b ↔ adjB a b = true := by
  intro a b
  unfold rel adjB
  fin_cases a <;> fin_cases b <;> decide

def Free (C : AndCountCircuit 8) (v : V) : Finset (Fin C.size) :=
  Finset.univ.filter (fun i => v ∉ C.leftVars i ∧ v ∉ C.rightVars i)

theorem mergeInput (C : AndCountCircuit 8) (I J U : Finset V) (v : V)
    (hi : v ∈ I) (hj : v ∈ J) (hU : U ⊆ I ∪ J)
    (hs : ∀ i ∈ Free C v, sideL C I i = sideL C J i) :
    C.eval U = true → C.eval I = true ∨ C.eval J = true := by
  have gate (i : Fin C.size) : C.gateVal U i = true →
      C.gateVal I i = true ∨ C.gateVal J i = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro ht
      rw [gateVal_unfold, Bool.and_eq_true] at ht
      rw [gateVal_unfold C I, gateVal_unfold C J]
      change (sideL C I i && sideR C I i) = true ∨ (sideL C J i && sideR C J i) = true
      have hl : sideL C I i = true ∨ sideL C J i = true := unionSide C U I J _ _ i hU ih ht.1
      have hr : sideR C I i = true ∨ sideR C J i = true := unionSide C U I J _ _ i hU ih ht.2
      simp only [Bool.and_eq_true]
      by_cases h1 : v ∈ C.leftVars i
      · have a : sideL C I i = true := decide_eq_true (Or.inl ⟨v, h1, hi⟩)
        have b : sideL C J i = true := decide_eq_true (Or.inl ⟨v, h1, hj⟩)
        rcases hr with hr | hr
        · exact Or.inl ⟨a, hr⟩
        · exact Or.inr ⟨b, hr⟩
      · by_cases h2 : v ∈ C.rightVars i
        · have a : sideR C I i = true := decide_eq_true (Or.inl ⟨v, h2, hi⟩)
          have b : sideR C J i = true := decide_eq_true (Or.inl ⟨v, h2, hj⟩)
          rcases hl with hl | hl
          · exact Or.inl ⟨hl, a⟩
          · exact Or.inr ⟨hl, b⟩
        · have hh := hs i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩)
          rw [hh] at hl ⊢
          rcases hl with hl | hl <;> rcases hr with hr | hr
          · exact Or.inl ⟨hl, hr⟩
          · exact Or.inr ⟨hl, hr⟩
          · exact Or.inl ⟨hl, hr⟩
          · exact Or.inr ⟨hl, hr⟩
  simp only [eval, decide_eq_true_eq]
  rintro (⟨w, hw, h⟩ | ⟨i, hi', h⟩)
  · rcases Finset.mem_union.mp (hU h) with h | h
    · exact Or.inl (Or.inl ⟨w, hw, h⟩)
    · exact Or.inr (Or.inl ⟨w, hw, h⟩)
  · rcases gate i h with h | h
    · exact Or.inl (Or.inr ⟨i, hi', h⟩)
    · exact Or.inr (Or.inr ⟨i, hi', h⟩)

theorem sideAbsent (I : Finset V) (v : V) (B : Finset V) (hv : v ∉ B)
    {k : ℕ} (F : Finset (Fin k)) (i : Fin k) (vals : Fin k → Bool) :
    sideTrue (insert v I) B F i vals = sideTrue I B F i vals := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (⟨u, hu, hi⟩ | h)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hv hu).elim
      · exact Or.inl ⟨u, hu, hi⟩
    · exact Or.inr h
  · rintro (⟨u, hu, hi⟩ | h)
    · exact Or.inl ⟨u, hu, Finset.mem_insert_of_mem hi⟩
    · exact Or.inr h

def pivot : V := ⟨1, by decide⟩

def rows (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun (v : V) => (([11, 14, 19, 22, 67, 33] : List ℕ).getD i.val 0).testBit v.val)

theorem rowGoodB : ∀ i : Fin 6,
    (∀ a ∈ rows i, ∀ b ∈ rows i, adjB a b = false) ∧
    (∀ u : V, u ∉ rows i → ∃ a ∈ rows i, adjB u a = true) := by
  decide +kernel

theorem rowGood : ∀ i : Fin 6,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ rel a b) ∧
    (∀ u : V, u ∉ rows i → ∃ a ∈ rows i, rel u a) := by
  intro i
  obtain ⟨h1, h2⟩ := rowGoodB i
  refine ⟨fun a ha b hb hab => ?_, fun u hu => ?_⟩
  · have ht := (hadj a b).mp hab
    rw [h1 a ha b hb] at ht
    exact Bool.false_ne_true ht
  · obtain ⟨a, ha, hab⟩ := h2 u hu
    exact ⟨a, ha, (hadj u a).mpr hab⟩

theorem rowDiff : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ rows i.castSucc, u ∉ rows j.castSucc := by
  decide +kernel

theorem rowContains : ∀ i : Fin 5, pivot ∈ rows i.castSucc := by
  decide +kernel

theorem rowMiss : pivot ∉ rows (Fin.last 5) := by
  decide +kernel

theorem refuteMain (C : AndCountCircuit 8) (small : C.size ≤ 3)
    (sep : ∀ I : Finset V, ((∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
      (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)) →
      C.eval I = false ∧ ∀ u : V, u ∉ I → C.eval (insert u I) = true) : False := by
  let code (a : Fin 5) (i : ↥(Free C pivot)) := sideL C (rows a.castSucc) i
  have inj : Function.Injective code := by
    intro a b eq
    by_contra ne
    obtain ⟨u, ha, hb⟩ := rowDiff a b ne
    have fa := sep _ (rowGood a.castSucc)
    have fb := sep _ (rowGood b.castSucc)
    have result := mergeInput C (rows a.castSucc) (rows b.castSucc) (insert u (rows b.castSucc))
      pivot (rowContains a) (rowContains b)
      (Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right)
      (fun i hi => congrFun eq ⟨i, hi⟩) (fb.2 u hb)
    simp [fa.1, fb.1] at result
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at count
  have lower : 3 ≤ (Free C pivot).card := by
    by_contra bad
    have hlt : (Free C pivot).card ≤ 2 := by omega
    have ub : 2 ^ (Free C pivot).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hlt
    omega
  have allFree : Free C pivot = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simpa using (Nat.le_trans small lower))
  have missing (i : Fin C.size) : pivot ∉ C.leftVars i ∧ pivot ∉ C.rightVars i := by
    have hi : i ∈ Free C pivot := by rw [allFree]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have noOut : pivot ∉ C.outVars := by
    intro mem
    have yes : C.eval (rows (0 : Fin 5).castSucc) = true :=
      decide_eq_true (Or.inl ⟨pivot, mem, rowContains 0⟩)
    simp [(sep _ (rowGood _)).1] at yes
  let I := rows (Fin.last 5)
  have hf (d : ℕ) : C.gateValFuel (insert pivot I) d = C.gateValFuel I d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      funext i
      simp only [gateValFuel, ih,
        sideAbsent I pivot (C.leftVars i) (missing i).1,
        sideAbsent I pivot (C.rightVars i) (missing i).2]
  have no := (sep I (rowGood (Fin.last 5))).1
  have yes := (sep I (rowGood (Fin.last 5))).2 pivot rowMiss
  rw [eval, decide_eq_true_eq] at yes
  have both : C.eval I = true := by
    apply decide_eq_true
    rcases yes with ⟨u, hu, mem⟩ | ⟨i, hi, ht⟩
    · rcases Finset.mem_insert.mp mem with rfl | old
      · exact (noOut hu).elim
      · exact Or.inl ⟨u, hu, old⟩
    · rw [gateVal, hf] at ht
      exact Or.inr ⟨i, hi, ht⟩
  simp [no] at both

end PEqualNP.Outside.L_meta_138051

theorem PEqualNP.Outside.L_meta_138051 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  dsimp only at h
  rcases h with ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138051.refuteMain C (small) sep
