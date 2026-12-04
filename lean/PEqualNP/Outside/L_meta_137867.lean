import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137867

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

def Free (C : AndCountCircuit 8) (v : V) : Finset (Fin C.size) :=
  Finset.univ.filter (fun i => v ∉ C.leftVars i ∧ v ∉ C.rightVars i)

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
      by_cases h₁ : v ∈ C.leftVars i
      · have a : sideL C I i = true := decide_eq_true (Or.inl ⟨v, h₁, hi⟩)
        have b : sideL C J i = true := decide_eq_true (Or.inl ⟨v, h₁, hj⟩)
        tauto
      by_cases h₂ : v ∈ C.rightVars i
      · have a : sideR C I i = true := decide_eq_true (Or.inl ⟨v, h₂, hi⟩)
        have b : sideR C J i = true := decide_eq_true (Or.inl ⟨v, h₂, hj⟩)
        tauto
      have hh := hs i (by simp [Free, h₁, h₂])
      rw [hh] at hl ⊢
      tauto
  simp only [eval, decide_eq_true_eq]
  rintro (⟨w, hw, h⟩ | ⟨i, hi', h⟩)
  · rcases Finset.mem_union.mp (hU h) with h | h
    · exact Or.inl (Or.inl ⟨_, hw, h⟩)
    · exact Or.inr (Or.inl ⟨_, hw, h⟩)
  · rcases gate i h with h | h
    · exact Or.inl (Or.inr ⟨i, hi', h⟩)
    · exact Or.inr (Or.inr ⟨i, hi', h⟩)

theorem sideMasked (I : Finset V) (v w : V) (hw : w ∈ I) (B : Finset V)
    (hp : v ∈ B → w ∈ B) {k : ℕ} (F : Finset (Fin k)) (i : Fin k) (vals : Fin k → Bool) :
    sideTrue (insert v I) B F i vals = sideTrue I B F i vals := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  constructor
  · rintro (⟨u, hu, hi⟩ | h)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl ⟨w, hp hu, hw⟩
      · exact Or.inl ⟨u, hu, hi⟩
    · exact Or.inr h
  · rintro (⟨u, hu, hi⟩ | h)
    · exact Or.inl ⟨u, hu, Finset.mem_insert_of_mem hi⟩
    · exact Or.inr h

def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def pivot : V := 0

def rows (i : Fin 6) : Finset V :=
  Finset.univ.filter (fun (v : V) => ((#[7,11,21,25,129,34] : Array Nat).getD i.val 0).testBit v.val)

def Good (I : Finset V) := (∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
    (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
def relationDec (a b : V) : Decidable (rel a b) := by unfold rel; infer_instance

theorem rowsGood : ∀ i : Fin 6, Good (rows i) := by
  let : DecidableRel rel := relationDec
  unfold Good
  decide

theorem rowDiff : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ rows i.castSucc, u ∉ rows j.castSucc := by decide +kernel
theorem rowContains : ∀ i : Fin 5, pivot ∈ rows i.castSucc := by decide +kernel
theorem rowMiss : pivot ∉ rows 5 := by decide +kernel
theorem hasVertex : ∃ w : V, w ∈ rows 5 := by decide

def Separates (C : AndCountCircuit 8) : Prop :=
  ∀ I, Good I → C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true

theorem smallImpossible (C : AndCountCircuit 8) (h : Separates C) (small : C.size ≤ 3) : False := by
  let code (a : Fin 5) (i : ↥(Free C pivot)) := sideL C (rows a.castSucc) i
  have inj : Function.Injective code := by
    intro a b eq
    by_contra ne
    obtain ⟨u, ha, hb⟩ := rowDiff a b ne
    have fa := h _ (rowsGood a.castSucc)
    have fb := h _ (rowsGood b.castSucc)
    have result := mergeInput C (rows a.castSucc) (rows b.castSucc) (insert u (rows b.castSucc))
      pivot (rowContains a) (rowContains b)
      (Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right)
      (fun i hi => congrFun eq ⟨i, hi⟩) (fb.2 _ hb)
    simp [fa.1, fb.1] at result
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at count
  have lower : 3 ≤ (Free C pivot).card := by
    by_contra! bad
    have ub : 2 ^ (Free C pivot).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have allFree : Free C pivot = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simpa using (Nat.le_trans small lower))
  have missing (i : Fin C.size) : pivot ∉ C.leftVars i ∧ pivot ∉ C.rightVars i := by
    have hi : i ∈ Free C pivot := by rw [allFree]; exact Finset.mem_univ i
    simpa [Free] using hi
  have noOut : pivot ∉ C.outVars := by
    intro mem
    have yes : C.eval (rows (0 : Fin 5).castSucc) = true :=
      decide_eq_true (Or.inl ⟨pivot, mem, rowContains 0⟩)
    simp [(h _ (rowsGood _)).1] at yes
  let I := rows 5
  obtain ⟨w,hw⟩ := hasVertex
  have hf (d : ℕ) : C.gateValFuel (insert pivot I) d = C.gateValFuel I d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      funext i
      simp only [gateValFuel, ih, sideMasked I pivot w hw _ (fun q => ((missing i).1 q).elim),
        sideMasked I pivot w hw _ (fun q => ((missing i).2 q).elim)]
  have no := (h I (rowsGood 5)).1
  have yes := (h I (rowsGood 5)).2 pivot rowMiss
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

end PEqualNP.Outside.L_meta_137867

theorem PEqualNP.Outside.L_meta_137867 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_137867.smallImpossible C sep small
