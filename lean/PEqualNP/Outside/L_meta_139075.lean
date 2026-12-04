import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139075_aux
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit
private lemma sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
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
private lemma gateValFuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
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
private lemma gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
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
variable {n m : ℕ}

private def bare (C : AndCountCircuit n) (i : Fin C.size) (s : Bool) : Finset (Fin n) :=
  if s then C.rightVars i else C.leftVars i

private def reads (C : AndCountCircuit n) (i : Fin C.size) (s : Bool) : Finset (Fin C.size) :=
  if s then C.rightGates i else C.leftGates i

private def value (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) (s : Bool) : Bool :=
  sideTrue U (bare C i s) (reads C i s) i (C.gateVal U)

private theorem andValue (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (value C U i false && value C U i true) := by
  simpa [value, bare, reads] using gateVal_unfold C U i

private def blocked (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  value C U i false

private theorem valueBlocked (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (off : C.gateVal U i = false) : value C U i (blocked C U i) = false := by
  rw [andValue] at off
  cases h : value C U i false <;> simp [blocked, h] at off ⊢
  exact off

private theorem blockedExcludes (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (off : C.gateVal U i = false) {v : Fin n} (hv : v ∈ U) :
    v ∉ bare C i (blocked C U i) := by
  intro present
  have yes : value C U i (blocked C U i) = true := decide_eq_true (Or.inl ⟨v, present, hv⟩)
  simp [valueBlocked C U i off] at yes

private theorem demand (C : AndCountCircuit n) (U : Finset (Fin n)) (v : Fin n)
    (out : v ∉ C.outVars) (off : C.eval U = false) (on : C.eval (insert v U) = true) :
    ∃ i, C.gateVal U i = false ∧ v ∈ bare C i (blocked C U i) := by
  classical
  by_contra! no
  have preserve (i : Fin C.size) :
      C.gateVal (insert v U) i = true → C.gateVal U i = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro hi
      by_contra! notOn
      have disabled : C.gateVal U i = false := Bool.eq_false_of_not_eq_true notOn
      have vBare := no i disabled
      let s := blocked C U i
      have later : value C (insert v U) i s = true := by
        rw [andValue, Bool.and_eq_true] at hi
        cases s
        · exact hi.1
        · exact hi.2
      have earlier : value C U i s = true := by
        change sideTrue _ _ _ _ _ = true at later ⊢
        simp only [sideTrue, decide_eq_true_eq] at later ⊢
        rcases later with ⟨w, hw, hmem⟩ | ⟨j, hj, hji, htrue⟩
        · rcases Finset.mem_insert.mp hmem with rfl | hmem
          · exact False.elim (vBare hw)
          · exact Or.inl ⟨w, hw, hmem⟩
        · exact Or.inr ⟨j, hj, hji, ih j hji htrue⟩
      have bad := valueBlocked C U i disabled
      change value C U i s = false at bad
      simp [bad] at earlier
  have yes : C.eval U = true := by
    simp only [eval, decide_eq_true_eq] at on ⊢
    rcases on with ⟨w, hw, hmem⟩ | ⟨i, hi, hv⟩
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact False.elim (out hw)
      · exact Or.inl ⟨w, hw, hmem⟩
    · exact Or.inr ⟨i, hi, preserve i hv⟩
  simp [off] at yes

/- The stable gate unfolding lemmas are adapted from the project's Apache-2.0 L-meta-1993.
   Selecting an off input of an AND gate was also used in KevinWang15's proof of L-meta-137131.
   Here opposite selected sides separate every pair of negative rows. Together with the
   one-vertex demands, this gives a finite set-cover obstruction. -/

private theorem chosenOnSide {n : ℕ} (C : AndCountCircuit n) {U : Finset (Fin n)}
    {i : Fin C.size} (on : C.gateVal U i = true) (s : Bool) :
    value C U i s = true := by
  rw [andValue, Bool.and_eq_true] at on
  cases s
  · exact on.1
  · exact on.2

private theorem splitRows {n : ℕ} (C : AndCountCircuit n) {I J U : Finset (Fin n)}
    (sub : U ⊆ I ∪ J) (negativeI : C.eval I = false) (negativeJ : C.eval J = false)
    (positive : C.eval U = true) :
    ∃ i, C.gateVal I i = false ∧ C.gateVal J i = false ∧ blocked C I i ≠ blocked C J i := by
  classical
  by_contra! none
  have gate (i : Fin C.size) :
      C.gateVal U i = true → C.gateVal I i = true ∨ C.gateVal J i = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro on
      by_contra! neither
      have offI := Bool.eq_false_of_not_eq_true neither.1
      have offJ := Bool.eq_false_of_not_eq_true neither.2
      have same := none i offI offJ
      let s := blocked C I i
      have offL : value C I i s = false := valueBlocked C I i offI
      have offR : value C J i s = false := by
        change value C J i (blocked C I i) = false
        rw [same]
        exact valueBlocked C J i offJ
      have active := chosenOnSide C on s
      simp only [value, sideTrue, decide_eq_true_eq] at active
      have contradiction : value C I i s = true ∨ value C J i s = true := by
        simp only [value, sideTrue, decide_eq_true_eq]
        rcases active with ⟨v, hv, hu⟩ | ⟨j, hj, hji, hp⟩
        · rcases Finset.mem_union.mp (sub hu) with hI | hJ
          · exact Or.inl (Or.inl ⟨v, hv, hI⟩)
          · exact Or.inr (Or.inl ⟨v, hv, hJ⟩)
        · rcases ih j hji hp with hI | hJ
          · exact Or.inl (Or.inr ⟨j, hj, hji, hI⟩)
          · exact Or.inr (Or.inr ⟨j, hj, hji, hJ⟩)
      simp [offL, offR] at contradiction
  have contradiction : C.eval I = true ∨ C.eval J = true := by
    simp only [eval, decide_eq_true_eq] at positive ⊢
    rcases positive with ⟨v, hv, hu⟩ | ⟨i, hi, on⟩
    · rcases Finset.mem_union.mp (sub hu) with hI | hJ
      · exact Or.inl (Or.inl ⟨v, hv, hI⟩)
      · exact Or.inr (Or.inl ⟨v, hv, hJ⟩)
    · rcases gate i on with hI | hJ
      · exact Or.inl (Or.inr ⟨i, hi, hI⟩)
      · exact Or.inr (Or.inr ⟨i, hi, hJ⟩)
  simp [negativeI, negativeJ] at contradiction

private def bitpack : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (bitpack bs)

private theorem bitpack_eq (bits : List Bool) (i : ℕ) :
    (bitpack bits).testBit i = bits.getD i false := by
  induction bits generalizing i with
  | nil => simp [bitpack]
  | cons b bs ih =>
    cases i with
    | zero => simp [bitpack]
    | succ i => simp [bitpack, Nat.testBit_bit_succ, ih]

private def allChoices : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | k + 1 => (allChoices k).flatMap fun (l, r) =>
      [(Nat.bit false l, Nat.bit false r),
       (Nat.bit true l, Nat.bit false r),
       (Nat.bit false l, Nat.bit true r)]

private theorem allChoicesLength (k : ℕ) : (allChoices k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [allChoices, List.length_flatMap]
    change ((allChoices k).map (fun _ => 3)).sum = 3 ^ (k + 1)
    rw [List.map_const', List.sum_replicate_nat, ih, pow_succ]

private theorem allChoices_complete {k : ℕ} (pick : Fin k → Option Bool) :
    ∃ p ∈ allChoices k, ∀ j : Fin k,
      p.1.testBit j.val = (pick j == some false) ∧
      p.2.testBit j.val = (pick j == some true) := by
  induction k with
  | zero =>
    refine ⟨(0, 0), by simp [allChoices], ?_⟩
    intro j
    exact j.elim0
  | succ k ih =>
    obtain ⟨⟨l, r⟩, previous, tail⟩ := ih (fun j => pick j.succ)
    let p := (Nat.bit (pick 0 == some false) l, Nat.bit (pick 0 == some true) r)
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨(l, r), previous, ?_⟩
      cases h : pick 0 with
      | none => simp [p, h]
      | some v => cases v <;> simp [p, h]
    · intro j
      refine Fin.cases ?_ (fun u => ?_) j
      · change (Nat.bit (pick 0 == some false) l).testBit 0 = (pick 0 == some false) ∧
          (Nat.bit (pick 0 == some true) r).testBit 0 = (pick 0 == some true)
        simp only [Nat.testBit_bit_zero, and_self]
      · simpa [p, Nat.testBit_bit_succ] using tail u

private inductive Requirement (m n : ℕ)
  | demand (row : Fin m) (vertex : Fin n)
  | separate (a b : Fin m)

private def column {m n : ℕ} (R : Fin m → Finset (Fin n)) (v : Fin n) : ℕ :=
  bitpack (List.ofFn fun r : Fin m => decide (v ∈ R r))

private theorem columnAt {m n : ℕ} (R : Fin m → Finset (Fin n)) (v : Fin n) (r : Fin m) :
    (column R v).testBit r.val = decide (v ∈ R r) := by
  simp [column, bitpack_eq, List.getD_eq_getElem?_getD, r.isLt]

private def itemValue {m n : ℕ} (R : Fin m → Finset (Fin n)) (p : ℕ × ℕ) :
    Requirement m n → Bool
  | .demand r v =>
    (p.1.testBit r.val && (p.1 &&& column R v == 0)) ||
    (p.2.testBit r.val && (p.2 &&& column R v == 0))
  | .separate a b =>
    (p.1.testBit a.val && p.2.testBit b.val) || (p.2.testBit a.val && p.1.testBit b.val)

private def covered {m n : ℕ} (R : Fin m → Finset (Fin n))
    (needs : List (Requirement m n)) (p : ℕ × ℕ) : ℕ :=
  bitpack (needs.map (itemValue R p))

private def gateSelection {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (U : Finset (Fin n)) :
    Option Bool :=
  if C.gateVal U i then none else some (blocked C U i)

private theorem sideDisjoint {m n : ℕ} (R : Fin m → Finset (Fin n)) (C : AndCountCircuit n)
    (i : Fin C.size) (v : Fin n) (s : Bool) (mask : ℕ)
    (rep : ∀ j : Fin m, mask.testBit j.val = (gateSelection C i (R j) == some s))
    (used : v ∈ bare C i s) :
    mask &&& column R v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_imp]
  have bound (h : ¬ j < m) : (column R v).testBit j = false := by
    simp [column, bitpack_eq, List.getD_eq_getElem?_getD, h]
  by_cases h : j < m
  · let r : Fin m := ⟨j, h⟩
    have hrep := rep r
    have hcol := columnAt R v r
    change mask.testBit j = _ at hrep
    change (column R v).testBit j = _ at hcol
    rw [hrep, hcol]
    cases hg : C.gateVal (R r) i with
    | true => simp [gateSelection, hg]
    | false =>
      by_cases heq : blocked C (R r) i = s
      · have missing : v ∉ R r := by
          intro present
          exact blockedExcludes C (R r) i hg present (heq.symm ▸ used)
        simp [gateSelection, hg, heq, missing]
      · simp [gateSelection, hg, heq]
  · simp [bound h]

private theorem graphChoices {m n : ℕ} (R : Fin m → Finset (Fin n))
    (C : AndCountCircuit n) (negative : ∀ j, C.eval (R j) = false)
    (positive : ∀ j v, v ∉ R j → C.eval (insert v (R j)) = true)
    (rowCover : ∀ v, ∃ j, v ∈ R j)
    (anti : ∀ a b, a ≠ b → ∃ v ∈ R a, v ∉ R b) :
    ∃ gates : Fin C.size → ℕ × ℕ, (∀ i, gates i ∈ allChoices m) ∧
      (∀ (j : Fin m) (v : Fin n), v ∉ R j → ∃ i, itemValue R (gates i) (.demand j v) = true) ∧
      (∀ a b : Fin m, a ≠ b → ∃ i, itemValue R (gates i) (.separate a b) = true) := by
  classical
  have options (i : Fin C.size) := allChoices_complete (fun j => gateSelection C i (R j))
  choose gates allowed rep using options
  refine ⟨gates, allowed, ?_, ?_⟩
  · intro j v hv
    have noOut : v ∉ C.outVars := by
      intro direct
      obtain ⟨r, hr⟩ := rowCover v
      have yes : C.eval (R r) = true := decide_eq_true (Or.inl ⟨v, direct, hr⟩)
      simp [negative r] at yes
    obtain ⟨i, off, used⟩ := demand C (R j) v noOut (negative j) (positive j v hv)
    refine ⟨i, ?_⟩
    cases hs : blocked C (R j) i with
    | false =>
      rw [hs] at used
      have offColumn := sideDisjoint R C i v false (gates i).1 (fun t => (rep i t).1) used
      simp [itemValue, (rep i j).1, gateSelection, off, hs, offColumn]
    | true =>
      rw [hs] at used
      have offColumn := sideDisjoint R C i v true (gates i).2 (fun t => (rep i t).2) used
      simp [itemValue, (rep i j).2, gateSelection, off, hs, offColumn]
  · intro a b ne
    obtain ⟨v, ha, hb⟩ := anti a b ne
    have sub : insert v (R b) ⊆ R a ∪ R b :=
      Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right
    obtain ⟨i, offA, offB, split⟩ := splitRows C sub (negative a) (negative b) (positive b v hb)
    refine ⟨i, ?_⟩
    cases hA : blocked C (R a) i <;> cases hB : blocked C (R b) i <;>
      simp_all [itemValue, (rep i a).1, (rep i a).2, (rep i b).1, (rep i b).2, gateSelection]

private def remainder (wanted offered : ℕ) : ℕ :=
  wanted ^^^ (wanted &&& offered)

private theorem bitRemainder (wanted offered j : ℕ) :
    (remainder wanted offered).testBit j = (wanted.testBit j && !offered.testBit j) := by
  simp only [remainder, Nat.testBit_xor, Nat.testBit_and]
  cases wanted.testBit j <;> cases offered.testBit j <;> rfl

private def covers (wanted : ℕ) (selected : List ℕ) : Prop :=
  ∀ j : ℕ, wanted.testBit j = true → ∃ mask ∈ selected, mask.testBit j = true

private def available (options : List ℕ) (groups : List (ℕ × List ℕ)) (wanted : ℕ) : List ℕ :=
  match groups.find? (fun g => wanted.testBit g.1) with
  | none => options
  | some g => g.2

-- Each group includes every option containing its chosen bit.
private def correctGroups (options : List ℕ) (groups : List (ℕ × List ℕ)) : Prop :=
  ∀ g ∈ groups, ∀ mask ∈ options, mask.testBit g.1 = true → mask ∈ g.2

private def mkGroups (options : List ℕ) (order : List ℕ) : List (ℕ × List ℕ) :=
  order.map fun j => (j, options.filter (fun w => w.testBit j))

private theorem mkGroups_correct (options order : List ℕ) :
    correctGroups options (mkGroups options order) := by
  intro group mem w opt test
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
  exact List.mem_filter.mpr ⟨opt, test⟩

private theorem fullBits (length j : ℕ) :
    ((2 ^ length) - 1).testBit j = decide (j < length) := by
  exact Nat.testBit_two_pow_sub_one length j

private theorem packedAt {m n : ℕ} (R : Fin m → Finset (Fin n)) (reqs : List (Requirement m n))
    (p : ℕ × ℕ) (j : ℕ) (hj : j < reqs.length) :
    (covered R reqs p).testBit j = itemValue R p (reqs[j]) := by
  simp [covered, bitpack_eq, List.getD_eq_getElem?_getD, hj]

private def requirementNeeded {m n : ℕ} (R : Fin m → Finset (Fin n)) :
    Requirement m n → Prop
  | .demand j v => v ∉ R j
  | .separate i j => i ≠ j

private theorem masksOfCircuit {m n bound : ℕ} (R : Fin m → Finset (Fin n))
    (reqs : List (Requirement m n)) (all : List ℕ)
    (dominates : ∀ p ∈ allChoices m, ∃ w ∈ all, covered R reqs p &&& w = covered R reqs p)
    (C : AndCountCircuit n) (small : C.size ≤ bound)
    (negative : ∀ j, C.eval (R j) = false)
    (positive : ∀ j v, v ∉ R j → C.eval (insert v (R j)) = true)
    (rowCover : ∀ v, ∃ j, v ∈ R j)
    (anti : ∀ a b, a ≠ b → ∃ v ∈ R a, v ∉ R b)
    (necessary : ∀ e ∈ reqs, requirementNeeded R e) :
    ∃ chosen : List ℕ, chosen.length ≤ bound ∧ (∀ w ∈ chosen, w ∈ all) ∧
      covers (2 ^ reqs.length - 1) chosen := by
  classical
  obtain ⟨gates, valid, need, distinct⟩ := graphChoices R C negative positive rowCover anti
  have bigger (i : Fin C.size) := dominates (gates i) (valid i)
  choose mask availableMask includes using bigger
  have coveredBits : covers (2 ^ reqs.length - 1) (List.ofFn mask) := by
    intro j hj
    have hj' : j < reqs.length := by simpa only [fullBits, decide_eq_true_eq] using hj
    let e := reqs[j]
    have hn := necessary e (List.getElem_mem hj')
    have good : ∃ i, itemValue R (gates i) e = true := by
      cases h : e with
      | demand r v => exact need r v (by simpa only [h, requirementNeeded] using hn)
      | separate a b => exact distinct a b (by simpa only [h, requirementNeeded] using hn)
    obtain ⟨i, hi⟩ := good
    refine ⟨mask i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    have source : (covered R reqs (gates i)).testBit j = true := (packedAt R reqs _ j hj').trans hi
    have implication := congrArg (fun w : ℕ => w.testBit j) (includes i)
    simpa only [Nat.testBit_and, source, Bool.true_and] using implication
  refine ⟨List.ofFn mask, by simpa using small, ?_, coveredBits⟩
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact availableMask i

private theorem takeChoice (options : List ℕ) (groups : List (ℕ × List ℕ))
    (ok : correctGroups options groups) {wanted : ℕ} {selected : List ℕ}
    (nonempty : selected ≠ []) (inside : ∀ w ∈ selected, w ∈ options)
    (enough : covers wanted selected) :
    ∃ mask ∈ available options groups wanted, ∃ tail : List ℕ,
      tail.length + 1 = selected.length ∧
      (∀ t ∈ tail, t ∈ options) ∧ covers (remainder wanted mask) tail := by
  have someChoice : ∃ mask ∈ selected, mask ∈ available options groups wanted := by
    unfold available
    cases hf : groups.find? (fun x => wanted.testBit x.1) with
    | none =>
      obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      exact ⟨first, List.mem_cons_self, inside first List.mem_cons_self⟩
    | some g =>
      have hg : wanted.testBit g.1 = true :=
        List.find?_some (p := fun x : ℕ × List ℕ => wanted.testBit x.1) (a := g) hf
      obtain ⟨w, hw, hit⟩ := enough g.1 hg
      exact ⟨w, hw, ok g (List.mem_of_find?_eq_some hf) w (inside w hw) hit⟩
  obtain ⟨w, hw, choice⟩ := someChoice
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hw
  refine ⟨w, choice, pre ++ post, by simp; omega, ?_, ?_⟩
  · intro o ho
    apply inside
    simp only [List.mem_append, List.mem_cons] at ho ⊢
    tauto
  · intro j hj
    rw [bitRemainder, Bool.and_eq_true] at hj
    have falseW : w.testBit j = false := by cases h : w.testBit j <;> simp_all
    obtain ⟨p, hp, hit⟩ := enough j hj.1
    refine ⟨p, ?_, hit⟩
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with h | h | h
    · exact Or.inl h
    · subst p
      simp [falseW] at hit
    · exact Or.inr h

private def packing (options order : List ℕ) : List (ℕ × ℕ) :=
  order.map fun j => (j, bitpack (options.map (fun mask => mask.testBit j)))

private theorem packingAppend (options left right : List ℕ) :
    packing options (left ++ right) = packing options left ++ packing options right := by
  simp only [packing, List.map_append]

private def intersect (wanted : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], possible => possible
  | (index, mask) :: rest, possible =>
    if possible == 0 then 0
    else intersect wanted rest (if wanted.testBit index then possible &&& mask else possible)

private theorem indexSurvives (wanted : ℕ) (groups : List (ℕ × ℕ)) (possible i : ℕ)
    (possibleBit : possible.testBit i = true)
    (hit : ∀ g ∈ groups, wanted.testBit g.1 = true → g.2.testBit i = true) :
    (intersect wanted groups possible).testBit i = true := by
  induction groups generalizing possible with
  | nil => exact possibleBit
  | cons g rest ih =>
    obtain ⟨j, mask⟩ := g
    have ne : possible ≠ 0 := by
      intro h
      simp [h] at possibleBit
    simp only [intersect, beq_iff_eq, ne, ite_false]
    apply ih
    · cases h : wanted.testBit j
      · simpa [h] using possibleBit
      · simp [Nat.testBit_and, possibleBit, hit _ List.mem_cons_self h]
    · exact fun g hm => hit g (List.mem_cons_of_mem _ hm)

private def avoidsWord (bad : List ℕ) (mask : ℕ) : ℕ :=
  bitpack (bad.map (fun b => (b &&& mask) == 0))

private theorem commonObstruction (bad : List ℕ) (a b : ℕ)
    (overlap : avoidsWord bad a &&& avoidsWord bad b ≠ 0) :
    ∃ unwanted ∈ bad, unwanted &&& a = 0 ∧ unwanted &&& b = 0 := by
  have bit : ∃ i : ℕ, (avoidsWord bad a &&& avoidsWord bad b).testBit i = true := by
    by_contra! no
    exact overlap (Nat.eq_of_testBit_eq fun i => by simp [no i, Nat.zero_testBit])
  obtain ⟨i, h⟩ := bit
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  have hi : i < bad.length := by
    by_contra hn
    simp [avoidsWord, bitpack_eq, List.getD_eq_getElem?_getD, hn] at h
  exact ⟨bad[i], List.getElem_mem hi, by
    simpa [avoidsWord, bitpack_eq, List.getD_eq_getElem?_getD, hi] using h⟩

private theorem excludesFour (options order bad : List ℕ) (target seed : ℕ) (seedIn : seed ∈ options)
    (proofs : ∀ d ∈ bad, ∀ tail : List ℕ, tail.length ≤ 2 →
      (∀ w ∈ tail, w ∈ options) → covers d tail → False)
    (within : ∀ d ∈ bad, d &&& target = d)
    (seals : ∀ a ∈ available options (mkGroups options order) target,
      ∀ b ∈ available options (mkGroups options order) (remainder target a),
        avoidsWord bad a &&& avoidsWord bad b ≠ 0)
    (chosen : List ℕ) (small : chosen.length ≤ 4)
    (inside : ∀ o ∈ chosen, o ∈ options) (enough : covers target chosen) : False := by
  let padded := chosen ++ List.replicate (4 - chosen.length) seed
  have count : padded.length = 4 := by simp [padded]; omega
  have allowed : ∀ o ∈ padded, o ∈ options := by
    intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact inside o h
    · exact (List.eq_of_mem_replicate h) ▸ seedIn
  have cov : covers target padded := by
    intro j hj
    obtain ⟨w, hw, ht⟩ := enough j hj
    exact ⟨w, List.mem_append_left _ hw, ht⟩
  have nonempty : padded ≠ [] := by intro h; simp [h] at count
  obtain ⟨a, ha, tail, ht, tailIn, tailCov⟩ := takeChoice options (mkGroups options order)
    (mkGroups_correct options order) nonempty allowed cov
  have tailNE : tail ≠ [] := by intro h; simp [h, count] at ht
  obtain ⟨b, hb, last, hl, lastIn, lastCov⟩ := takeChoice options (mkGroups options order)
    (mkGroups_correct options order) tailNE tailIn tailCov
  obtain ⟨d, hd, offA, offB⟩ := commonObstruction bad a b (seals a ha b hb)
  have contrad : covers d last := by
    intro j hj
    have hA := congrArg (fun x : ℕ => x.testBit j) offA
    have hB := congrArg (fun x : ℕ => x.testBit j) offB
    have hT := congrArg (fun x : ℕ => x.testBit j) (within d hd)
    simp only [Nat.testBit_and, Nat.zero_testBit, hj, Bool.true_and] at hA hB hT
    exact lastCov j (by simp [bitRemainder, hA, hB, hT])
  exact proofs d hd last (by omega) lastIn contrad
private def tableAvailable (table : List (ℕ × ℕ)) (order : List ℕ) (wanted : ℕ) :
    List (ℕ × ℕ) :=
  match order.find? (fun j => wanted.testBit j) with
  | none => table
  | some j => table.filter (fun e => e.1.testBit j)

private theorem appendForall {α : Type} {property : α → Prop} {left right : List α}
    (leftProof : ∀ a ∈ left, property a) (rightProof : ∀ a ∈ right, property a) :
    ∀ a ∈ left ++ right, property a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact leftProof a h
  · exact rightProof a h

private theorem mapFiltered (table : List (ℕ × ℕ)) (j : ℕ) :
    (table.filter (fun e => e.1.testBit j)).map Prod.fst =
      (table.map Prod.fst).filter (fun w => w.testBit j) := by
  induction table with
  | nil => rfl
  | cons e table ih =>
    simp only [List.filter_cons, List.map_cons]
    cases e.1.testBit j <;> simp [ih]

private theorem tableProjects (table : List (ℕ × ℕ)) (order : List ℕ) (wanted : ℕ) :
    (tableAvailable table order wanted).map Prod.fst =
      available (table.map Prod.fst) (mkGroups (table.map Prod.fst) order) wanted := by
  induction order with
  | nil => rfl
  | cons j js ih =>
    cases h : wanted.testBit j
    · simpa [tableAvailable, available, mkGroups, List.find?_cons, h] using ih
    · simp [tableAvailable, available, mkGroups, h, mapFiltered]

private theorem tableSubset {table : List (ℕ × ℕ)} {order : List ℕ} {wanted : ℕ} {e : ℕ × ℕ}
    (he : e ∈ tableAvailable table order wanted) : e ∈ table := by
  unfold tableAvailable at he
  split at he
  · exact he
  · exact (List.mem_filter.mp he).1

private def sealOne (table : List (ℕ × ℕ)) (order : List ℕ) (target : ℕ) (a : ℕ × ℕ) : Bool :=
  (tableAvailable table order (remainder target a.1)).all (fun b => (a.2 &&& b.2) != 0)

private def indexWord (indices : List ℕ) : ℕ :=
  indices.foldr (fun i word => (1 <<< i) ||| word) 0

private theorem indexWordMem (indices : List ℕ) (j : ℕ) :
    (indexWord indices).testBit j = true ↔ j ∈ indices := by
  induction indices with
  | nil => simp [indexWord]
  | cons i rest ih =>
    change (((1 <<< i) ||| indexWord rest).testBit j = true) ↔ j ∈ i :: rest
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem sparseWordSound (bad : List ℕ) (mask stored : ℕ) (indices : List ℕ)
    (encoded : stored = indexWord indices)
    (checks : ∀ i ∈ indices, i < bad.length ∧ bad.getD i 0 &&& mask = 0) :
    stored &&& avoidsWord bad mask = stored := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and]
  cases bit : stored.testBit j
  · rfl
  · have found : j ∈ indices := (indexWordMem indices j).mp (encoded ▸ bit)
    obtain ⟨hj, avoids⟩ := checks j found
    have test : (avoidsWord bad mask).testBit j = true := by
      simp [avoidsWord, bitpack_eq, List.getD_eq_getElem?_getD, hj] at avoids ⊢
      exact avoids
    simp [test]

private theorem sealsOfCheck (table : List (ℕ × ℕ)) (order bad : List ℕ) (target : ℕ)
    (honest : ∀ e ∈ table, e.2 &&& avoidsWord bad e.1 = e.2)
    (checked : ((tableAvailable table order target).all (sealOne table order target)) = true) :
    ∀ a ∈ available (table.map Prod.fst) (mkGroups (table.map Prod.fst) order) target,
      ∀ b ∈ available (table.map Prod.fst) (mkGroups (table.map Prod.fst) order) (remainder target a),
        avoidsWord bad a &&& avoidsWord bad b ≠ 0 := by
  intro a ha b hb
  rw [← tableProjects] at ha hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  have perA := (List.all_eq_true.mp checked) e he
  have perB := (List.all_eq_true.mp perA) f hf
  have nonzero : e.2 &&& f.2 ≠ 0 := by simpa using perB
  intro empty
  apply nonzero
  apply Nat.eq_of_testBit_eq
  intro i
  have left := congrArg (fun x : ℕ => x.testBit i) (honest e (tableSubset he))
  have right := congrArg (fun x : ℕ => x.testBit i) (honest f (tableSubset hf))
  have gone := congrArg (fun x : ℕ => x.testBit i) empty
  simp only [Nat.testBit_and, Nat.zero_testBit] at left right gone ⊢
  cases h : e.2.testBit i <;> cases j : f.2.testBit i <;> simp_all

private def dominanceCheck (size : ℕ) (optionAt : ℕ → ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | wanted :: ws, i :: is =>
    decide (i < size) && ((wanted &&& optionAt i) == wanted) &&
      dominanceCheck size optionAt ws is
  | _, _ => false

private theorem dominanceSound {size : ℕ} {optionAt : ℕ → ℕ} {sources indices : List ℕ}
    (check : dominanceCheck size optionAt sources indices = true) :
    ∀ wanted ∈ sources, ∃ w ∈ (List.range size).map optionAt, wanted &&& w = wanted := by
  induction sources generalizing indices with
  | nil => simp
  | cons source sources ih =>
    cases indices with
    | nil => simp [dominanceCheck] at check
    | cons i is =>
      have cert : (i < size ∧ (source &&& optionAt i) = source) ∧
          dominanceCheck size optionAt sources is = true := by
        simpa [dominanceCheck, and_assoc] using check
      intro wanted hw
      rcases List.mem_cons.mp hw with eq | elsewhere
      · subst wanted
        exact ⟨optionAt i, List.mem_map.mpr ⟨i, List.mem_range.mpr cert.1.1, rfl⟩, cert.1.2⟩
      · exact ih cert.2 wanted elsewhere

private def flattenChunks {α : Type} : List ℕ → List α → List α
  | [], _ => []
  | n :: ns, input => input.take n ++ flattenChunks ns (input.drop n)

private theorem flattenChunks_full {α : Type} (sizes : List ℕ) (input : List α)
    (enough : input.length ≤ sizes.sum) : flattenChunks sizes input = input := by
  induction sizes generalizing input with
  | nil =>
    have none : input.length = 0 := by simpa using enough
    exact (List.eq_nil_of_length_eq_zero none).symm
  | cons size rest ih =>
    have remains : (input.drop size).length ≤ rest.sum := by
      simp only [List.length_drop, List.sum_cons] at enough ⊢
      omega
    rw [flattenChunks, ih (input.drop size) remains, List.take_append_drop]
private theorem bitpackAppend (left right : List Bool) :
    bitpack (left ++ right) = bitpack left ||| (bitpack right <<< left.length) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < left.length
  · have notGe : ¬ left.length ≤ j := Nat.not_le_of_lt h
    simp [bitpack_eq, Nat.testBit_or, Nat.testBit_shiftLeft, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h, notGe]
  · have ge : left.length ≤ j := Nat.le_of_not_lt h
    simp [bitpack_eq, Nat.testBit_or, Nat.testBit_shiftLeft, List.getD_eq_getElem?_getD,
      List.getElem?_append_right ge, ge, h]

private theorem bitpackMappedOr {α : Type} (xs : List α) (left right : α → Bool) :
    bitpack (xs.map (fun x => left x || right x)) =
      bitpack (xs.map left) ||| bitpack (xs.map right) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < xs.length
  · simp [bitpack_eq, Nat.testBit_or, List.getD_eq_getElem?_getD, h]
  · simp [bitpack_eq, Nat.testBit_or, List.getD_eq_getElem?_getD, h]

private theorem testBitIf (p : Bool) (x j : ℕ) :
    (if p then x else 0).testBit j = (p && x.testBit j) := by
  cases p <;> simp

private def pairColumn (a b row : ℕ) : ℕ :=
  (((if a.testBit row then b else 0) ||| (if b.testBit row then a else 0))
    &&& (2 ^ row - 1))

private theorem pairColumnAt (a b row j : ℕ) :
    (pairColumn a b row).testBit j =
      (((a.testBit j && b.testBit row) || (b.testBit j && a.testBit row)) &&
        decide (j < row)) := by
  simp only [pairColumn, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, testBitIf]
  ac_rfl

private def packTriangle (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packTriangle a b n ||| (pairColumn a b n <<< (n * (n - 1) / 2))

private def columnList (a b row : ℕ) : List Bool :=
  List.ofFn fun v : Fin row =>
    (a.testBit v.val && b.testBit row) || (b.testBit v.val && a.testBit row)

private theorem columnListLength (a b row : ℕ) : (columnList a b row).length = row := by
  simp [columnList]

private theorem columnListWord (a b row : ℕ) :
    bitpack (columnList a b row) = pairColumn a b row := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < row
  · simp [bitpack_eq, columnList, pairColumnAt, List.getD_eq_getElem?_getD, hj]
  · simp [bitpack_eq, columnList, pairColumnAt, List.getD_eq_getElem?_getD, hj]

private theorem allChoicesBound {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ allChoices m) :
    p.1 < 2 ^ m ∧ p.2 < 2 ^ m := by
  induction m generalizing p with
  | zero =>
    simp only [allChoices, List.mem_singleton] at hp
    subst p
    decide
  | succ m ih =>
    obtain ⟨⟨a, b⟩, hab, hp'⟩ := List.mem_flatMap.mp hp
    have ⟨ha, hb⟩ := ih hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with h | h | h <;> subst p <;>
      simp only [Nat.bit_false, Nat.bit_true, pow_succ] <;> omega
private theorem oneWithFiltered (options order : List ℕ) {relevant : List (ℕ × ℕ)}
    (sub : ∀ g ∈ relevant, g ∈ packing options order) {wanted w : ℕ}
    (member : w ∈ options) (enough : covers wanted [w]) :
    intersect wanted relevant (2 ^ options.length - 1) ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
  have init : (2 ^ options.length - 1).testBit i = true := by simp [hi]
  have hits : ∀ g ∈ relevant, wanted.testBit g.1 = true → g.2.testBit i = true := by
    intro g hg hd
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (sub g hg)
    obtain ⟨w, hw, value⟩ := enough j hd
    have eq : w = options[i] := by simpa using hw
    simpa [bitpack_eq, List.getD_eq_getElem?_getD, hi, eq] using value
  have survives := indexSurvives wanted relevant (2 ^ options.length - 1) i init hits
  intro zero
  simp [zero] at survives

private theorem intersectionSound (wanted : ℕ) (packs : List (ℕ × ℕ)) (possible i : ℕ)
    (hb : (intersect wanted packs possible).testBit i = true) :
    possible.testBit i = true ∧
      ∀ g ∈ packs, wanted.testBit g.1 = true → g.2.testBit i = true := by
  induction packs generalizing possible with
  | nil => exact ⟨hb, by simp⟩
  | cons g tail ih =>
    obtain ⟨j, mask⟩ := g
    by_cases empty : possible = 0
    · simp [intersect, empty] at hb
    have tailBit :
        (intersect wanted tail (if wanted.testBit j then possible &&& mask else possible)).testBit i = true := by
      simpa [intersect, empty] using hb
    obtain ⟨first, rest⟩ := ih _ tailBit
    have both : possible.testBit i = true ∧ (wanted.testBit j = true → mask.testBit i = true) := by
      cases h : wanted.testBit j with
      | false =>
        exact ⟨by simpa [h] using first, by simp [h]⟩
      | true =>
        have together : possible.testBit i = true ∧ mask.testBit i = true := by
          simpa [h, Nat.testBit_and] using first
        exact ⟨together.1, fun _ => together.2⟩
    refine ⟨both.1, ?_⟩
    intro next hn ht
    rcases List.mem_cons.mp hn with rfl | inside
    · exact both.2 ht
    · exact rest next inside ht

private def complementPacks (size : ℕ) (packs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  packs.map fun g => (g.1, remainder (2 ^ size - 1) g.2)

private def avoidsOne (size : ℕ) (packs : List (ℕ × ℕ)) (cut : ℕ) : ℕ :=
  intersect cut (complementPacks size packs) (2 ^ size - 1)

private def blockedUnion (size : ℕ) (packs : List (ℕ × ℕ)) (cuts : List ℕ) : ℕ :=
  cuts.foldr (fun b acc => avoidsOne size packs b ||| acc) 0

private theorem blockedUnionWitness (size : ℕ) (packs : List (ℕ × ℕ)) (cuts : List ℕ) (i : ℕ)
    (h : (blockedUnion size packs cuts).testBit i = true) :
    ∃ b ∈ cuts, (avoidsOne size packs b).testBit i = true := by
  induction cuts with
  | nil => simp [blockedUnion] at h
  | cons b bs ih =>
    simp only [blockedUnion, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with head | tail
    · exact ⟨b, List.mem_cons_self, head⟩
    · obtain ⟨c, hc, test⟩ := ih tail
      exact ⟨c, List.mem_cons_of_mem _ hc, test⟩

private def checksBlocks (size : ℕ) (packs : List (ℕ × ℕ)) (wanted : ℕ) (blocks : List ℕ) : Bool :=
  (blocks.all fun b => (b &&& wanted) == b && intersect b packs (2 ^ size - 1) == 0) &&
  (match packs.find? (fun pair => wanted.testBit pair.1) with
  | none => false
  | some p => (p.2 &&& blockedUnion size packs blocks) == p.2)

private theorem checkedBlocksExclude (size : ℕ) (optionAt : ℕ → ℕ) (order : List ℕ) (seed : ℕ)
    (seedIn : seed ∈ (List.range size).map optionAt) {wanted : ℕ} {blocks : List ℕ}
    (orderComplete : ∀ j, wanted.testBit j = true → j ∈ order)
    (check : checksBlocks size (packing ((List.range size).map optionAt) order) wanted blocks = true)
    (chosen : List ℕ) (small : chosen.length ≤ 2)
    (inside : ∀ o ∈ chosen, o ∈ (List.range size).map optionAt) (enough : covers wanted chosen) :
    False := by
  let options := (List.range size).map optionAt
  let packs := packing options order
  let padded := chosen ++ List.replicate (2 - chosen.length) seed
  have count : padded.length = 2 := by simp [padded]; omega
  have allowed : ∀ o ∈ padded, o ∈ options := by
    intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact inside o h
    · exact (List.eq_of_mem_replicate h) ▸ seedIn
  have enoughPadded : covers wanted padded := by
    intro j hj
    obtain ⟨w, hw, hit⟩ := enough j hj
    exact ⟨w, List.mem_append_left _ hw, hit⟩
  have ne : padded ≠ [] := by intro h; simp [h] at count
  change checksBlocks size packs wanted blocks = true at check
  have sc := check
  simp only [checksBlocks, Bool.and_eq_true] at sc
  cases hp : packs.find? (fun p => wanted.testBit p.1) with
  | none => simp [hp] at sc
  | some pivot =>
    have pivotNeed : wanted.testBit pivot.1 = true :=
      List.find?_some (p := fun x : ℕ × ℕ => wanted.testBit x.1) (a := pivot) hp
    have pivotPacked : pivot ∈ packs := List.mem_of_find?_eq_some hp
    have covering : (pivot.2 &&& blockedUnion size packs blocks) = pivot.2 := by
      simpa [hp] using sc.2
    obtain ⟨first, hf, last, hl, lastIn, needs⟩ :=
      takeChoice options (mkGroups options [pivot.1]) (mkGroups_correct options [pivot.1])
        ne allowed enoughPadded
    have firstIn : first ∈ options ∧ first.testBit pivot.1 = true := by
      simpa [available, mkGroups, pivotNeed] using hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp firstIn.1
    have below := List.mem_range.mp hi
    obtain ⟨pos, _, pdef⟩ := List.mem_map.mp pivotPacked
    have pivotAt : pivot.2.testBit i = true := by
      rw [← pdef]
      have selected := firstIn.2
      rw [← pdef] at selected
      simpa [options, bitpack_eq, List.getD_eq_getElem?_getD, below] using selected
    have flag := congrArg (fun x : ℕ => x.testBit i) covering
    have choose : (blockedUnion size packs blocks).testBit i = true := by
      simpa only [Nat.testBit_and, pivotAt, Bool.true_and] using flag
    obtain ⟨b, hb, avoided⟩ := blockedUnionWitness size packs blocks i choose
    have subsetCheck := List.all_eq_true.mp sc.1 b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at subsetCheck
    have subset : b &&& wanted = b := subsetCheck.1
    have oneImpossible : intersect b packs (2 ^ size - 1) = 0 := subsetCheck.2
    have outside := (intersectionSound b (complementPacks size packs) (2 ^ size - 1) i avoided).2
    have wantedLast : covers b last := by
      intro j hj
      have ht := congrArg (fun m : ℕ => m.testBit j) subset
      have inWanted : wanted.testBit j = true := by
        simpa only [Nat.testBit_and, hj, Bool.true_and] using ht
      have jInOrder : j ∈ order := orderComplete j inWanted
      have inComplement :
          (j, remainder (2 ^ size - 1) (bitpack (options.map fun w => w.testBit j))) ∈
            complementPacks size packs := by
        apply List.mem_map.mpr
        refine ⟨(j, bitpack (options.map fun w => w.testBit j)), ?_, rfl⟩
        exact List.mem_map.mpr ⟨j, jInOrder, rfl⟩
      have reject := outside _ inComplement hj
      have off : (optionAt i).testBit j = false := by
        simpa [options, bitRemainder, bitpack_eq, List.getD_eq_getElem?_getD, below] using reject
      exact needs j (by simp [bitRemainder, inWanted, off])
    have lastLength : last.length = 1 := by omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp lastLength
    have cert := oneWithFiltered options order (relevant := packs) (fun _ h => h)
      (lastIn w (by simp)) wantedLast
    exact cert (by simpa [options] using oneImpossible)


private abbrev Row := Fin 9
private abbrev Vertex := Fin 8

private def row : Row → Finset Vertex := ![{0, 1, 4}, {2, 4}, {0, 1, 5}, {1, 3, 5}, {2, 3, 5}, {3, 6}, {0, 4, 6}, {0, 1, 7}, {2, 7}]

private def adj (a b : Vertex) : Prop :=
  (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
local instance adjDecision (a b : Vertex) : Decidable (adj a b) := by unfold adj; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem rowOK : ∀ r,
    (∀ a ∈ row r, ∀ b ∈ row r, ¬ adj a b) ∧
    (∀ v : Vertex, v ∉ row r → ∃ a ∈ row r, adj v a) := by
  decide +kernel

private theorem rowCover : ∀ v, ∃ r, v ∈ row r := by decide +kernel

private theorem rowAntichain : ∀ a b : Row, a ≠ b → ∃ v ∈ row a, v ∉ row b := by
  decide +kernel

private def demandRequirements : List (Requirement 9 8) :=
  (List.finRange 9).flatMap fun r =>
    ((List.finRange 8).filter fun v => decide (v ∉ row r)).map (Requirement.demand r)

private def pairRequirements : List (Requirement 9 8) :=
  (List.finRange 9).flatMap fun s =>
    ((List.finRange 9).filter fun r => decide (r < s)).map (fun r => Requirement.separate r s)

private def requirements : List (Requirement 9 8) := demandRequirements ++ pairRequirements

private theorem required (e : Requirement 9 8) (he : e ∈ requirements) :
    requirementNeeded row e := by
  simp only [requirements, demandRequirements, pairRequirements, List.mem_append, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨r, _, v, hv, rfl⟩ | ⟨s, _, r, hr, rfl⟩
  · change v ∉ row r
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  · change r ≠ s
    exact ne_of_lt (of_decide_eq_true (List.mem_filter.mp hr).2)


private def encodedOptions : List ℕ := [
  0x478ec01f8a294018c94920075d156d006686311c233a740156d92408631542a3a75d0449514c863104262d5b68815514c90128991003cf784b012a5318c6051e3cf004b514c0318c6061d00ef49548094b18c1581d3ae8095514c0318c198ed2494b558c2211620a61e534d696d842211290a21e338e70dea108418c6104e13cf784b812a51084205cd65937550c220c620861c771c1df8244424a51082c575d156d046604211823c379e0cde214c20842186bc87e0cde508c208421869dc4ef4954a09490841489cc6e70de4288418c61048de46b7550a21084a48497efc0844bd3508210840e7dfa10895d350821083907bf621126b2d0821074107af42956d92508210540a79f2319b392508210529073e66331ea290820c641072e46b75582118a4844486cd89cf1e821291128a086bd6a52e6a2908190641069d2b5a7382129112421167cec61f8a290818c841065cad696d821291088a1162c4ef4958219c908454861c2f784b821ad1084215478fc1df82094208494924387e0cde209c208425963e7df044b514c821084063d7be8895514c821081903a75d156d104486311422387000cd8d340a6b5038e3871c1df81044a6b510822c5800c1ed340b016ab8e1e3cf784b41084318c6041d3aef49541084318c1181c38000ded340039ce38e1c38e70de4108439ce10478f039df892508210528a6d0094b558c1291728a716dda10815d35290128b916dda94b55821291128a1162c4e7094a299c98c654061c2e704aa29ad18c60154386e00dea29c018c6596387001df89240a6b5528a3871c0cd8514ca6b501862c5960c1e514cb016a9861f3effc0041084318c6181c38e00de514c039ce1866cd818c1ed35290128b8e3c7800cded340a294a38e7cf818cded3508210838e63c6e70dea298c18c65143c79e0cde514ca294a186,
  0x1d00e8095580d0318c1d81d3a00095d3400318c3980000e70de0018c39ce5140038e704a012a539ce0051c00e709448094b9ce1401b3600126b2c0031876180000d696d001293398e310034d016d006603391e230034d6849012a533906250034d696d002213390e211a340016d92400339562a1a34d0049514c033906261a34d016d1044033916221a34d68494108433906240f0003fc02c002cf8c61800006b75500118a5acc590d00037550c000c7ac8790d006b4154809481ac9590d006b7550801085ac8590d1a68015514c001ac9990d1a6b4154108401ac919070001df8240024a5d69a070e001f8a280018cd69a070e01df820802084d69ae03effc00812a510842089fc0ffc004a094908420877ee42238a290820c841070e018cc0d3518a40038e70e07bfc082118a4842086fde843c0a290819084106d0010815dc1290128bf168d0bde3882129112420864c8ded26821291088a085fbf07c006190621084103f7ff8000514c8210841070e039dc092518a40528a6dda84340a2929192881168d039c3892529012528a003effc00012a5318c6181f00ffc0048094b18c6181f3e07c0061806318c6181f3ef8000514c0318c618e134d6849852a51290225e138e704aa12a518c6005c534d016d846601291a23c565915450c660c601863c571c1568246624a51803c338e00dea14c018c6186c371c0cd8254c24a50186ac8760c1e50ac300629869c86e00de528c018c61869cc4e70944a89498c61408d64037550e200c6a48698dc46b4154a29480a4949877001df8264024a5528a00e46b75502318a4a4c4972e42954592518a40544a72e463314a2918a4c644069d23183392529012529169d2a5262a292919260116500d696d841291298a3165cac6168a292918c88114d01937550c120c7288714701c1df8241424a59492,
  0x6700c61f8a41081ad841066ccce5b38210810884086500c6168a41291ad881100c66301e02b8c00e6d146300c60d8a418c1ad051463c621006b2d8c000751400c46b4150239c80a4d4962c4294059259c800554a6100d6849841ad129023561c231803925ad000529560c0ffc00821bd90842085ebd0f84b4110421084045d01174954c104e1081705dbb174954110421081105cb91f0de4110421081045bb726d2620902210241057af45e3820902204841053a764f1e2090220424104f0183fc02c102cf084104f9f83fc02090209084104d01134154c124c1289714d01837402c122cf288114b97a2ee62090209024104700c01f8a41401ad9492470181dc02c142ce094924500d016d841601299a334501915450c160c6098734501c1568241624a598134501d156d041604219833458ac0168a296018c9813458ad016d821601089a13458bc1568209620849813008760c1e00bc30062d964301c0cd8241c24a50596007df044b016e821084073d01e8895580d821081d00001e0cde001ca294a5960079e044a016ea294a0073c01e0894580da294a1c03b77d91261044821014100001d156d001686319c3300740156d026086315c2b0075d0449016e863104273a7400449d3408631042e3a7401124b2c0863174203973c99b31044821010900001c1df80014a6b594920071c15680066a6b5180300019375500128e728c7100640375502208e6a4c6900659154500668e601c6300659375500228e620c6132640154592408e60546a326403314a2808e6c646032640375582008e684468326590441514c8e60046632659154510448e6014622d0168815580d901289d12c5804f1e8200b116aa080000f784b001ad318c615003cf004b016e0318c6071e3c0004bd3400318c60e0000ef4950019cb18c5581d00074954c004f18c178,
  0xc76181dc02c442ce01082c524901458c6601601a63c530c0168a46601ad1803c545114054c664c001963c561815402c662ce01803c330c00d8a54c01ad0186c36180cc02d4c2ce00186c134d0049856e01290227c138e004aa16e018c6007c13cf004b816e01084207c165904410d6e0c600067c171c0448256e24a50007c175d0449056e04210027c179e044a216e20842007bc0600cded0802084238ebc85e0894588d208421c0b88fc1df8108420841082ad8568815582d100209c1ada56cb55082110420841ac0600c1ed0a030062b8eac2404b148ca031662a60ac856081458ad300629c09ec2f784b4208410842049d44074954e004d0841689d84e80955a0d010841c89c06000ded280018c638e9c44070944e804d8c61609c84e00945a8d018c61c08f6003fc02e002ce842088fe07bfc00a01084842088d24003558e20016a4a698d44034154e204c0a49698d60037402e202cea48098d84680155a2d000a49c98c64033140ea00c6e68608c866001e52ac000e69868cc4630144aa9480e69408cc66301e42a8400e69048ce4633140aa1084e68408730001f8a64001ad528a876001dc02e402ce0528a85340016d866001295a2b8564015450e600c60586b857001568266024a5580b85740156d06600421582b85c4294054a694800594b85e4295450a610840584b8338000dea340018c638e837000cd8274024a5038e837800cde23402084238e7ffe00000f3d08210841000f42956d027082105c0b76ec4a67382108208840875ea52aad82108208821074e85aee682108208820800e66331e02b0820e6c1000e42954502718a405c4b00e46331402b18a4e6c4072e408441d3518a40044e72e421104b2d18a40744071e273b8b8210820842106edc8c78b8210811084086ad4ad6ad82108110440869d221022b2d290127011,
  0x70e39df800000000d69af80e39df890000000528aed0410815dc2210020be1e80e39c3890221002528ab80e01df890802084528aac2604f1e80a031062a08aca564b1408a130462840aca764f1e00a03006280087e039dc00a410840528a87f039df802400000528a7d0010895dc10821083f06d0084340ac1291f288116dda00000f3d29012881160c018c00d35bd800038e60c039c00925bd800528a60c0e7000a29bd98c600000a764f1e00b032062c104d9b134154112401289114d9b837402092209288114d9b937550012001288114284e0094a29d018c65c04182e004aa29e018c6017306000cc0d340aee0038e306001dc09240aee0528a306180cc0514caee001862d016cb550801905288512d5b6cb55000090128811285000c18d340b417038e285001c389240b417528a285140c18514cb4170186224407094a280cd8c65600000ffc00001bdb18c6181f0007c006c006f18c6181f3e00000f3c00318c6180036ded26002213180e181b3606d262080231826181b36d81261044031816181b36ded260000031806181830000d8d34003bd038e1830001f8924003bd528a1830c00d8514c03bd0186002ebde3800221302c618172e05e3820802304c618172ebde3800000300c618000094b55001293728e710f007bfc008010858c6180f1e03fc020802098c6180f1e7bfc000000018c6180c180001ed340001eeb8e0c186001e514c001ee9860306000dea280018c679eec0618c1ed02210020b8eec269cf1e802211020a08e92cb5a73802211024201e82ebde38802211024208e530c6168a42211ad0801e436ded26802211080a08e330c60d8a50841ad0104e23aef495810841084108e124948418d2a51600265e130c6048a52a51ad0005cd45134154c224c020961cd61837402c222ce20801c730c01f8a44401ad1082,
  0x836000cc02f402ce0038e83f818cde03400000038e00c4294050279c8005d4b00c46301402b9c80e6d406200c6090a419c9ad054062c408401d359c800054e62c421004b2d9c800754000c26300a02bad00e68156100948418c1ad16002756100c6048a41ad1ad001561c210801d35ad000039561c221002b2dad00070154500901458c1601609a734500c0168a41601ad98134501114054c164c0099734501815402c162ce09813458a10005d35600009b93458bd156d00160000981300866001e02bc000e6d964300c00d8a41c01ad0596430180cc02c1c2ce00596438620006b2dc000075960001c0cd8001ca6b505960001c15680016a6b598130070015680260a6b5580b0071c0448016ea6b500073801c0890580da6b501c0387001120b2c0a6b5700000019154500168e609c7300640154502608e605c6b00640331402a08e6e6c60006590441016e8e600467326400441d3408e60046e326401104b2c08e60746032659375500008e600460000160c1e001cb016ad9600596040a016eb016a8072c0004b148c00b176aa602c0160814580db016a9c02c5964f1e0000b016a8000000e00de001c039ce5960000e704a001ad39ce0150000e70940019cb9ce5400038e004a016e039ce0071c00070944c004f9ce1601c00e0094580d039ce1c00000d016d001603399e330000d6849001ad339063500340016d026003395e2b0034d0049016e033906271a3400049d3400339062e1a3400124b2c0033976201a34d696d00000339062000000375500008e7acc7900006b4150019c81acd590d00003558c00017aca790d00034154c004c1ac9790d00037402c002cfac8190d0068015580d001ac9d90d1a00015d340001acb990d1a6b7550000001ac819000001df80000a6b5d69a0700001f8a40001add69a070001dc02c002ce0d69a,
  0x3c0000894dc00a294a3e00077d9126006682101c10346802ee68200a288a208306003fc08200aee84208306181dc01044aee0108200016cb55001192528c512a54052a4a280859164202a54056ad820085114428295349833104490121091285005e388200b5174208285141c381044b41710822244074958200cd084568003e07c0001a07318c618003ef8000016e0318c6181f00f8000580d0318c6181d0000095dc000318c3f80000ded26001293188e18003606d2600a033182e180036d8126006603181e181932001b39240031852981932c81b31044031810981830c01f8104403bd10821830c60d8410843bd01040000bde3800129312c618002e05e3800a03306c618170005e3824002705c618172e00238a280030cc6180000b5a7300129312c611002cb5a7300221302c60100009cf1e001293128e18002604f1e00a033062e1800269cf1e002213020e1813260031ea280030c6618132604f1e208023042618002494b55002213620e6100007bfc000118a58c6180f1e003c0a2800198c6180c186301e4108401ee9040b16002e6a280019866180b1602ee6208020982618030600cde20802084279efc0618cded0000000038ee730c61f8a40001ad0000dd45174954c004c000160cf6183fc02c002ce00000c124900418d6e01600267c130c0048a56e01ad0007c145104014d6e4c000167c161804402d6e2ce00007c17df044b016e00000007bd85e8895580d000001c08c060001ed2a0000e6b8e8c24003148ea0016e6a608c44030144ea04c0e69608c60033002ea02cee68008c84600145aad000e69c08ce66331e02a0000e68008524001458e6001605a6b853000168a66001ad580b8544014054e604c00596b8560015402e602ce0580b8584280055a6d000059cb85f42956d02600000580b8330000d8a74001ad038e,
  0x450010005dc1600009bf3458b11405411640009913380000890dc00a6b503e0376fba2380000820084102f5f7c3c0000080108410000164f1e0010b216ac102c0000814dc00b016abe02c0164b140801b056a8401c0000094dc00039ce3e01a34069242080233926200d0000015dc00001acbf90d1a003558200011aca190d1a037402080209ac819000039df800108210d69a000e39c3800221002d69a070039dc008010840d69a070e39c0041084000d69aed2084340ac2211e20801e90c31833902210025281e928a5262a02211826001e10410801dd2a500003e5e10c31803912a50005285e00e39c00912a5000528ac50410005dc6600001be3c436d8126806601081a08c23ae8095814c01084188ac0400814dca030062be0a80e01c3890a03006528aa82e05e3880a031064208a88f41c3810a430061082a4340692484a031292a20a43606d2680a031082a089f4007c006e006d0842089e82f004b520c010842069c0400094de80018c63e0980e001f89280018c528a988ec01f81284018c1082975005e382600250542088d0400015de20000a4be987c039c004a494800528a00fc0844b03708210840f00f62112602f082107c1000ec4a6730230820a8409750052aad8410820982306f00843c0ac1081f084105f0107c006c106e10841000bd0f84b01305210840500b726d2600b032102c1000af45e3800b032068410570145e3824102605841000a564b1400b132462c4000a56cb55003112420c4152a564b142091224424404d9b034006192601288114c991b01e4112401289044993a2662209220922011008f41c3800b430069492478f01c00619460009492468cc81b3821401089488448818006d35600009b8e4284e8095821d010845c84285e0894209d208425c04182f004b821e010842174183e044a209e20842017,
  0x1a00d680048094b3906201a34068006180633906201932ce5b30000031800180000c01f8001403bd94920000c60d80018c3bd05140000c6168001293bd88110030c0168006603bd18030030c6048012a53bd00051800c609048094bbd0140000005e380000b717c618162cb5a7300000300c600152aad6ad00000300c018000004f1e0000b316ae1800260031e02a0030e6e1813269cf1e0000030006180024003550220036a4e69002404b1400a033662e60002490145006603601e63002494841012a5360066512240014592400360566a122400314a280036c6660122490041514c03600666000003fc00000aef8c6180f00003c0ac0001f8c6180e1c73b8b00000018c600001a6b400012a501ac8190d1a00340a280019ac8190d1a034006180601ac81900006301e0018c01eed1400006331400118a5eec4000186300a012a501ee8050c00033140c000c7ee8600c00630144809481ee9400b165aee6000000180618000039c3800129012d69a000039dc000118a40d69a000e01c3800a03006d69a000e39c00012a5000d69a070039c0048094800d69a070e01c0061806000d69a070e38000514c0000d69a00000156d00008631dc3b00002954500118a40dc5b05000016d84000129da3b0500015450c000c60d87b050001568240024a5d81b05002940548094800d95b050a00168a280018cd81b050a28005514c0000d99b000000cde0000a294a79e000018c1e001290128f9e000600c1e00a030062f9e030000cd8240024a5079ef01e7bfc0800000084208c10410001dd6e000003e7bc0400894dc80208423e09d0400095de00010843e89bc8ded2602000108020897d0bde380200010042088c0400014dea0000e6be08c260031e82a0010e6a08850400005de6000005beb83e018cc00b410840038e610010801dc1ad00003f5,
  0x470101c006c146c009492478e00000f3d400009492468c08003d3540000948e468dc99b3001400009480008b4142800b630069813458b014006196600098134488d8126821601089a08438700c00619c60000596008468015023d000a4dc900856081400bd30062dc04201c0890241d24a505c0428428005925d000055ca00836040a00be300628174100d0049841e012902374101904410c1e0c6000774101c0448241e24a50017418230003925e00005297007ff8000016e821084103f01f8000580d821084100001e044a001ea294a0170001e0894001da294a5c000780044a0360a294a00f3c7800000f3c0a294a0000001d0449001e8631043700740044903608631042f00740112402e086317c203a7400000f3c086310420006db2673002282028401366db2673000082008400356baaaad0000820080103469a2ee60000a280a00000679b31e002282020c1033679b31e000082000410000181dc00014aee094920001837400012aef288110060037400220aeea48090061815400066aee01803306003300a280aeec60002e5d7478b000080108400000168815001d90128dd1000164b140011b256ac402c5804300a280b196a8002b575d2e60000801004102a55556ad00008411042029534da73000090120011000141c380014b41794920051414280066b4171803285005220a280b5976000274f3e1f8000080008410254b2e96d000090008811244806d268200b108aa0823471f0de0000c00005140001134150012cc128d710044034150220cc0a4d690045114050066cc001d632244014059240cc00556a224510401514ccc0005660000f004b001e0318c617003c0004b03600318c60f0000074950000cf18c5780000e8095001d0318c5d81c38070006180639ce00000360012602e003187e1800340692400a033392e20,
  0xa3b91f0de010040000104a18508801592d500001c5a1bd0f84b012050000005a03e07c0081a0710842089f80f80005a0d010842089c40070006e806d8c60009a8ad016d1204010812029acad696d020001080200998cc81b312040108108899ccce5b302000108000898cec61f80280018c000096d2b5a730200010042009554056ad06000501402895d4ad6ad02000100400894d6a52e6028001806000935804f1e22002104220893d89cf1e0200010002088ee273b8b0200000842008d2000340ae2001ea48098d40034006e206c0a48098b6802ee62200208822088be85aee602000008020889ec4a6730220000a00098720001c0ae4001e0528a874001c006e406c00528a86f2319b302400000528084340012486e001297a208464011040ee00c60786084700112026e024a5780084862000652ec0000798684c4210044ae94800794083c018c004b494800038e81340004987600129022f81380004aa360018c600f8164004410f600c60006f817000448276024a5000f81c4084014b694800014f00ee4223802b0820e8410770042238a410820d841000e40844103718a40044f00e42110402f18a407c4072e400000f3d18a40044000d80840a03729012880f00d22102202f29012781100d02942802729012580b00c62100602f8c0007d146300840c0ac18c1e0051463c600000f3d8c000051400c06b400023bd80a48096000d6800841bd929022000bf07c0001b07210841000b52e96d003012100c015ab52e96d00100210040059b3365b300100210001000ad4da7300301202840156ad4da730010020084005501556ad04100601803055ab556ad00100200801052a56cb550011024004404e9d8bb8b0010001084004d01034006c126c1288114c999b31e0012001288004993b26730012001200114700801c0ac1401e09492,
  0x50000168a40001add81b0500014054c004c00d97b0500015402c002ce0d81b05000156d04000421d83b050028005580d0000d9db05002954508010840d85b050a00005d3400000db9b050a0016d82000108da1b050a0156820802084d81b050a2940541084000d91b0000000de0000039ce79e000000c1e0000b016af9e000000cd80000a6b5079e000018cde00108210879e00060001e02a0000e6f9e000618c1e002210020f9e0300000d8a40001ad079e030000cc02c002ce0079e030600006b2c00000779efd0410895dc00000003e0fa0a2956d90000000500af90c319b3900000005280f51452aad840000090220f4165aee6800000080208f3186331ea000000c6000f21a6b755800000084008f11c73b8b800000084200eb28a52e6a00001806000ea2aad6ad800001004008e632ce5b3800001080008e12084040ad2a51e00005e00618c00d12a5000038edc471f0de400040000104d75145e38240024050000d555556ad040004010020d35964f1e200020042000cc471b01e402240020904cc679b31e002200020800cb69a2ee6200020802000c969a2662202220822001c96db2673002200020001c632c81b3804401081088c673c99b3004400001080c52080140ac6601e01803c541014006c666c001803c40618006d06600001b8ec477d9126006600001800c320800c0ad4c01e00186c34100c006d4c6c000186c27be8895014c00000180c10c30003916e00005287c03ef8000816e01084208be83f044b500c00000006ba8bd156d100400001002b98dc99b3100400001080b41602ee6808020882208b497a2ee6008020802000ac2004300aca031e62800a98d49833102410021081a9ad4da73002010020001a8af45e3800a030060000a5b52e96d002010000801a43006120a4a031ad2800a4b726d2600a030002800,
  0x1c00070006c006f9ce0001c3800000f3c0039ce0000000d0049001e033906370000d6800001bdb39062000340004903600339062f00340012402e003397e201a00068006c006f3906201a3400000f3c0033906200000c00d8001c03bd05960000c0168001603bd98130000c6048001ad3bd00150000c60900019cbbd05400000c61f8001083bd8410003000168026003bd580b0030c0048016e03bd00070030c6168002213bd08011800060904c004fbd01601800c0090580d03bd01c0183000120b2c003bd7000000004b140000b376ae60000090145001603609e73000094841001ad3600675002400145026003605e6b00240031402a0036e6e60002490041016e03600667122400041d3400360066e122400104b2c003607660122400355820003684668122404b142080236426601224901451044036016621224948414108436006640000003550000037ace790000034150000cc1acd790000037400000aefac819000068015001d001acdd900006b400001bd81ac8190d0000340ac0001fac8190d00034006c006c1ac8190d1a00000f3c0001ac81900000331400008e7eec6000006001e001c001eed9600006300a001ad01ee8150000630140019c81eed4000006331e0010821eec1000186000a016e001ee8070c00003148c00017eea600c00030144c004c1ee9600c00033002c002cfee8000c0060014580d001ee9c00c00633140801085ee8400c180031e8200011eea080000001f8000003bdd69a000001c380000b417d69a000001dc00000aee0d69a000039c00001bd800d69a0700001c0ac0001e0d69a070001c006c006c00d69a070e00000f3c00000d69a00000016d00000339de3b00000154500008e60dc7b0000015680000a6b5d81b0000294050019c800dd5b00002956d00108210dc1b0500001458c000160da7b,
  0x846001402bd000e6dc0008568815003d10020dc14200c0090a41d01ad05c04201808802c1d2ce005c0428408001d35d000005ce428420004b2dd000075c000826000a02be000e68174100900418c1e016002774100c0048a41e01ad00174101104014c1e4c0001774101804402c1e2ce000174101d0449041e04210037418210001d35e00000397418220002b2de000070170001f044b001e821084170001e8895001d821085d00001c0448001ea6b500170001c0890001da6b505c00070004480360a6b5000f00700112002e0a6b57800387000000f3c0a6b50000006fba238002282028410000190441001e8e60047700640044103608e60046f00640110402e08e607c60326400000f3c08e600460000180cc0001caee005960001815400016aee09813000183fc00010aef084100060015400260aee0580b00600330002a0aeee6800006180440016eaee000070061837400022aee20801300180880580daee001c0306001100b2c0aee070002f017c3c008018050841000016040a001eb016a817000160814001db016adc000580040a0360b016a80f2c0004300ac00b1f6a8002c5800000f3c0b016a800000140c18001cb41705960001414280016b4179813000145e380010b61784100050014280260b417580b005140408016eb4170007280004a108c00b5770260280140810580db41701c0285001020b2c0b41770000001114050016cc009d730001174950010ce1085700044014050260cc005d6b00440301402a0cc0e6d60004510401016ecc0005670045134150022cc020d61220006090a400cdad0560224400401d340cc00056e224401004b2c0cc0075602245114051044cc0015620000070940000cf9ce5600000e004a001e039ce0170000e0094001d039ce5c00000e7000001bdb9ce00000380004a0360039ce00f,
  0xa14002a4a280019966200912000339240001a5299091200262a280019a601900003183300129012d691000c31803012a5000d685060c30003514c0000d686050000005dc000000dbfb050a2956d00000000d81b030618cde00000000079ee320840c0ad0841e00104cd41034006c226c020801c720801c0ac4401e01082c74101c006c446c001082c12080040ad6e01e00007c141004006d6e6c000007b01e03fc08080208842089b4806d262200210822089b88d81261204010812088f20003c0ae0001e842088c2000300aea001ee68008c40030006ea06c0e6800852000140ae6001e0580b8540014006e606c00580b840600006d2e000007b8e8424001048ee001607a60843000120a6e001ad780084360012682e001087a088444010044ee04c0079608460011002ee02ce0780084740112406e0042178208484200045aed000079c084c62100642e84000790484e4211040ae1084078408320000c0af4001e0038e834000c006f406c00038e8124000418f600160026f813000048a76001ad000f813c0004b83600108420f8144004014f604c00016f8160004402f602ce0000f81740044907600421002f81780044a23602084200f8184080015b6d000001cf81e4084410b610840004f00c4084010379c800054f00c42100402f9c8007d40620084080ac19c9e0054062c400000f3d9c800054000c22100202fad0007815610084040ac1ad1e0001561c200000f3dad000001500c029400027bd800580b00c06300002bbd80e68006000948008c1bd96002606000c6000a41bd9ad000060c021000b2dbd8007000450080140ac1601e098134501014006c166c009813458a00000f3d60000981300862000602fc00007d964300800c0ac1c01e00596430100c006c1c6c000596438600000f3dc00000596008428005027d00005dcb,
  0x892c002738220010a42098968026622220208a2009898c480331224000a1089880e0003892a0000e528a8780380005a4d0000528a8632001b382400108528886c231803424840005284840400004dee000007be084f62112602e000007800810400001df60000003ef81fc0844b03600000000f720042210a4118a4d0440700010880dc118a4003e000ca4202802b2900e8811600010800dc1bd80003e052a50c841411142400444009b0340001b270128811008e4003802b4000e9492008f01c0001b470009492008d49833003410029481468d098034114400094844285e8895001d000005c0410010001dc1e000003f74183f044b001e000000173a01d0000580d863104200001c99b30014821094900001b26730012821284110001a2ee60010a290a4100069a26620022a282a00100019b31e001282128c10300000880dc00aee003e0306183fc00000aee00000005b68000016e901288110001556ad00108611843000014da73001092128411280000810dc00b41703e0285145e380000b417000000012e96d001092108c112400069248400b129aa20244806120a280b18ca80000011f0de0010c210851400471b01e0022c0020d142347190061044c00015142245174950000cc000560214308801514cd0000195204000c00d340fc00038e000006d260000b318ae180000d8126001603189e180000ce5b3001083188418180000090dc0003bd03e01830c61f8000003bd0000002e0023802a0030ec618170000238a400030dc618162c0027382000308c6080000ad6ad00108310c4181500056ad04000701c038152a002ad82000308c2180000a526200129392e011122494b55000003600660000073b8b00108218c6100e1c0038b82000118c6080c0000014dc00001eebe00c186331e0000001ee80000005aee6001082188618,
  0x204007000a280fd8c6000204100c00514cfc000186000007c000000ff18c6181f0000000fc000318c61800380700001a0739ce0000000069240000b339ae2000340680001a0733906201a00d0000580d033906200000c81b3001403189498002c002730220030ac6090000056ad00008711c4381500002ad84000309c2380000a52e600108390e4100028a526200221382e0011428002e682000388e2081020000c0d34003e0038e001a0340001a0701ac819001a68000016e001ac819000002ee60000a298a618000052aad0010821986300a0002a802c002cf906200a14002ad8200011946280a1402aa420802099262000004a6730010821a8419091200022b2c0001a70190912002738200011a42190912026622080209a20190912480331044001a1099081000018d340001f038e000e0003802a0000ed69a000e01c0001a07000d69a000e38000016e0000d69a070038000580d0000d69a000031803001ad000d6950000319b300108210d690000c30003016e0000d687000c3183300221002d681060c00003d3400000d68e060c001b382000108d688060c3180341084000d684040800006d3400000fb8e000010815001290128ff1020400094a280018c67e0ef20843c0ac0001e00000e20a2940591084000510ae10821002b12a50007005df4107c006c006c000000c44719006406640001904c30820006b14c00007186c00e38000916e0000528ab41402aa4848020892220a18d09803112450001085a1a50c841092150400045a00e01c0091a07000528aa0340680085a071290220a03807000a1a0718c6000a08700c0051ac700001869a0a0016d92000108520a990c001b39200010852889514002ad8600010942289416002e68280018862089454052a406800581602093180031ea200010c62088b28002e6a20001886208,
  0xafa17c3c0080100400000a82805220a0a031866000a2bb17495010040000100a00600c00d1a07000038ea024048008da071600260a03006000a5a071ad0000a0850080059ad700001c0a08f01c0011a4700010829e020004bd2000108420e9b0800126b20001087208971000238a600010d42089414002a486800189622094500522026802585600092da94b5502000100020091dc8c78b0200010000088aea52aad020000080200890c000339220000a5289892800262a220018a6009882e0023882a0010e4208888e4003812a4000e1082868230003524c00005286830800006b3400000738e8380180005b4d0000038e83881800613440000138e823a00095834001084388700052a8084118a4902206d0000000fc129012881100c84a4220232900a880958b13e1f800100210000054a95d2e600100200800000a50c841013152400445520144a1024112645044052a50480061916240044051a37478b00100200001000990b00a0132501288054a95aaaad00100010040000932242200b230122811008c480330234000a9489008d09803013450009485008a4002802b6000e9813008b0140001b670009813448919006411640009904008700c0001bc70000596408018000d35f0000038e0001d9126001682109c100001a26620012a292a0110068026620220a28aa009340002aa48400a289a220346802220a280a28ca000320002210a4008e6d0460320190000580d8e60046031638bb8b000082000010000149833001490129491005349022006690121811264d365b3000080008400000126d260010b210ac10240006120a400b1ada80000011b01e0012c0128d140047190060066c0001d14234718000514cc000051400010f84b0010d2108415210108801580dd00001d52143098031044d0001095204001c009240fc00528a,
  0x30140000cc1eed600000033000000aefee80000006000a001e001ee817000060014001d001eedc0000063000001bd81ee80000180000a0360001ee80f0c0000300ac0001fee8000c00030006c006c1ee8000c1800000f3c0001ee8000c1800300a280019ee8000c18030006180601ee8000c18033002080209ee8000a1452aad00000019062009124a6730000001a00190810000389240001f528a081040018514c001f0186060c319b300000000d68000000014500000360de7b000000168000003bdd81b0000014050000cc00dd7b0000014280000b417d81b0000015400000aee0d81b000028005001d0000dddb000029400001bd800d81b00002942800129012d81b000a0142800a03006d81b000a29400012a5000d81b000a2942800221002d81b050000140ac0001e0d81b0500014006c006c00d81b050a00000f3c00000d81b050a0140061806000d81b040820006514c0000f98600000001e0000001eef9e0000000d8000003bd079e000000c180000b417079e000000cc00000aee0079e000018c00001bd800079e000018cc000118a40079e00060000602e000007f9e000618006006600001f9e000618c00012a5000079e0300000c0ac0001e0079e030000c006c006c00079e030018c0048094800079e030018cc008010840079e030600000f3c00000079e030600c0061806000079e030618000514c0000079e03061800610440000179e030618c0041084000079e01020004aa280018c601ff6124a673800000080008ee228c78b800001000008e90821022b02210027001e30821006b10840007104de430f84b400040000004db4926d26200020002000c86fba238002200020000c20a28005914c0000518ac10820002b16e00007007c00618000d16e0000038ebb89d9126100400001000b09f83fc0008020800000,
  0x4201008006c1d6c0005c0428400000f3dd000005c0428500800619d600005c0428508801411d400005c400822000202fe00007817410080040ac1e01e000174101004006c1e6c000017418200000f3de00000017418300400619e60000017418310401411e40000117408038000925f0000528a4080e0000a29f018c6000000180440001eaee00017000180880001daee005c00060004400360aee0000f00600110002e0aee07800300002a808400aee90220306000000f3c0aee000002a0004280ac0085f10420000140408001eb4170017000140810001db41705c0000144a100011b65704400050004080360b417000f00500102002e0b4177800280004200ac00b5f70000280144a100801b4570040285000000f3c0b4170000244926d260000b000a800000110401001ecc0005770044004010360cc00056f00440100402e0cc007d60220004080ac00cde00560224400000f3c0cc00056021430f84b0000d0000015204007c008200fd0842080000f8000001f0318c618003e0000003e00318c6180000060900000cfbd05600000c0048001e03bd00170000c0090001d03bd05c00000c6000001bdbbd0000003000048036003bd000f00300012002e003bd780000300612000a033bd28001800060006c006fbd0000183000000f3c003bd0000183006000618063bd0000183006120208023bd20001428a52e600000380e000000004a100000b7770660000090041001e03600677000094800001bdb60066000240004103600360066f00240010402e003607e601200048006c006f600660120004a1024002765066012009480048094b600660122400000f3c003600660122404800618063600660000084340001293f288111020001c0924003e0528a1020800c0514c03e001860000003140000037eee6000000031e0000031eee18,
  0x901e003c08280018842088e220038b8200010842088a2a002ad82000108420800fe0000003f0821084105001140804c114e40016050a11c0c04111424001044080f8000821f010842080001ba2380012821284100001aaaad00108210841000018bb8b00108210841000017c3c000118250841000017478b00108210841000015d2e600108210841000013e1f80010821084100001365b300108210841000008c78b00108310841811220038b820003084218fe020844bd0000000000efb0821126b00000007000f71042238a400000d0000da4b2e96d000000000000d94d365b3000000000000d84f3e1f8000000000000d6534da73000000000000d4575d2e6000000000000d25b6cb55000000000000d15d7478b000000000000ce638bb8b000000000000ca6baaaad000000000000c07ff8000016e00000000bf81f8000580d00000000b693b2673000000000000b595aaaad000000000000b3999b31e000000000000b29b93755000000000000b19d8bb8b000000000000aea37478b000000000000aba95d2e6000000000000aaab556ad000000000000a7b13e1f8000000000000a6b3365b3000000000000a00400800dda0700003e0a0bf07c0001a07000000088ee4223802a0000e0000842000100aee001e078008440010006ee06c00780082fa10895034000000380810c0000393600000528f812000040af6001e0000f8140004006f606c00000f818c0800313640000108f7f0000000fc108210841000da0000003f29012881100c008400037bd800000f00c02100002fbd8007800600084000ac1bd9e0000060c000000f3dbd80000005201048006c116e400440008c0800303740000948f4489d9126001600009800008408001037d000005cf00842000402fd00007dc0008508801013d500005c5420080080ac1d01e005c0,
  0x34000000fc1ac8190d0000000fc00001ac81900180300001a0701ee8000000002e600000398e6180000002ad00000319c638000002a800000aef90620000002aa40000a299a620000052a8000118a5906200a0000280ac0001f906200a0052a800801085906200000002730000031ac6190000026620000a29aa0190000480330014001a949900004a4220012901a881900120002202e0001a781900120242200a0301a28190012480220066001a181900124a4220022101a0819000001c000000fc00d69a070000000fc000000d69a0000001b300000318d698000030003001e0000d697000c0000303600000d68f000c000330220000ad689000a0002802a0000ed81b000a0140001a07000d81b000a28000016e0000d81b000018006001600009f9e000600c0001a07000079e000618000016e0000079e030018000580d0000079e0000000150000001acff90000000940000039ce7e000000009500000318c7f80000008140000b016afe00000008900000a6b507e00000008940000a294a7e0000010005001600009ff3000010801001ad00007f50000108950010821087f0000400005026000005feb00040001402a0000e6fe00004000150220000a4fe900040081400a030062fe0000410001016e000007e7000410005006600001fe3000410801012a500007e5000410815002210020fe1020000090a40001ad07e00200008802c002ce007e0020000890240024a507e0020400001d340000007ee020400004b2c0000077e00204000059240000057ea0204000958200010847e80204008942080208427e0020410001514c000007e6c64309803404440001084a38919006110440001104a3a11c0c0090140400104a28b11405110440001102961200273820001084208921a00355820001084208911c0038b820001084208,
  0x850080001bd700005c000830040001be700000173c0000000fc00a294a0003a0000000fc0086310420380000000fc00a6b5000000680222002a0a28ea000340002220a400a28da000320000000fc008e600460300002200a400aeed00002c0000000fc00b016a8002a0154280080184510420000149022001690129811004b2a0280022900288110001224220012b012a8110048024220220b00aa8090049224220022b002a8010001190060016c0009d14004718000016ec0000514230118000580dc000051423011c0c00801c0400514220110000580dcc000560000108801001dd00005d50001098030014d000949500010b00a0012d012881500010c8410011d24004550043090020066d000181500430b00a0022d002081521010c8410801d0400055000100c00001cfc0005960001014000016fc009813000101c000014fc0094920001034000012fc128811000107c000010fe1084100040014000260fc00580b00400300002a0fc0e68000040034000220fc0a4809004100400016efc0000070041014000066fc001803200000800dc00fc0003e02000048008c00fd600260200006000a400fdad00002000068008400fd290220200100800580dfc0001c0204001000b2c0fc007000204101c001044fc0010820000070000000ff9ce0001c0000000fc00039ce0000000068000000ff3906201a0000000fc00033906200000061200000b3bda80000300600001a073bd00000000052200000b797e0000000052a400008791e4200028002620220038ae00900280522000a03386e0001400002a484000389e22014000522024002785e0001400052a404000781e020142800220a280038ce00014280522020802384e00000240480001a073600660120000210a400036d0660120090000580d0360066011228c78b000003000018,
  0x10000448240024a5001f010008001580d000001df01000840148094800015f010200001d3400000039f010200002b2c00000701f01020000392400000529f01020004b82000108421f01020044a20802084201f010208001514c0000019fed0000000fc2210020801e20208401d1084000010ee10000000fd2a50000005d05f7c3c0000000000000c60208003d0440000108ec50000000fc6600001803c30000000fd4c00000186c20208001d14c0000018ec24308801414c40000184c10000000fd6e00000007c04718000416e40000104b80801120b08020847000b791ba238000000000000b41002220a480208d2000b01803300a080208c6000ac0000000fca030062800a80801020b0a030067000a38118000590d40000104a28310401510c40000106a02004000ada071e00000a0a50480009a1704000409f0000000fe00010842089c0000000fe80018c6000980800120b280018c70009848061202280218c2000941000220a680018d600090de843c00280018000008d0000000fe20000a48098c0000000fea0000e6800890800022b220000a7009882800220a2a0018e600088680222022a0208e2000870000000fe400000528a860200003d2400000528e850000000fe600000580b830000000ff400000038e820a0000593400000538a828210001534c00000386828a1000513440000138282c210801434840000384810800002b3600000700f720000000fc118a400440630000000fc18c0000514620000000fc19c8000540610000000fc1ad000001500a50480001b17240044050a17c3c00011024000004891ba238001200120000470000000fc1400009492450000000fc160000981300880800203760000980f0088480220236000a9809008909002013650009805008949022003610029801430000000fc1c00000596,
  0x80000010dc00001f03e00800002108c00017f02600800020104c004c1f01600800022002c002cff00000800022100c000c7f0060080040010580d001f01c00800420104809481f0140081000020b2c0001f7000081000220a280019f60000810002388200011f42080810400381044001f10820810420184108401f01040000000380000001fd69a0000001c0000003e0d69a000038000001f0000d69a000e0000003e00000d69a00000012400000339fe2000000012600000318fe1800000110400008e60fc600000011200000a6b5f80000000112400008631fc20000020006001c0000fd96000021002001ad000f8150000210040019c800fd400000210060018c000fd1400002102200129012f81100002110400118a40fc4000002112600108210fc10000820002016e0000f807000821002012a5000f805040000004dc000000fbe00400001048c000160fa60040000120a40001adf80004000012484000129fa200400010044c004c00f9600400011002c002ce0f8000400011040c000c60f860040001120240024a5f800040020004580d0000f9c004002100448094800f940040800120a280018cf80004080012682000108fa0804082100641084000f90400000004900000339063f00000004a0000039ce01f00000004b00000318c61f00000040a0000b016a81f00000044100008e60047f0000004480000a6b5001f00000044900008631043f00000044a0000a294a01f0000084010019c800055f00000840a00129012881f00000844100118a40045f00000844b00108210841f00020000a02a0000e681f00020040a00a03006281f010000001dc00000003ff0100000418c000160027f010000048a40001ad001f01000004984000129023f0100004014c004c00017f0100004402c002ce0001f0100004410c000c60007f,
  0x4001c0000241f24a50000408020000b2df000070004081e0000209f208420000001f8000001f821084100001e0000001fa294a00000780000003e0a294a0000001d0000001f8631042000740000003e0863104200001c0000001fa6b5000000700000003e0a6b50000000190000001f8e60046000640000003e08e600460000168000001f90128811000160000001fb016a80000580000003e0b016a8002201140800801cc4005600000e0000001f039ce00000380000003e0039ce0000000d0000001f0339062000340000003e0033906200000043000000b3f6a8000000800c0001c03e00596000080140001603e098130000801c0001403e09492000084040001ad3e000150000840800019cbe005400000840c00018c3e005140000843c0001083f08410002000140026003e0580b00200030002a003ee6800002000340022003ea480900200430000a033e62800002080040016e03e00007002080140006603e01803002084040012a53e00005002084340002213e20801100000080dc0003e003e01000040804c004fe00160100080080580d03e001c010008408048094be00140102000100b2c003e07000102000300a28003ec60001020003c0820003e842081020801c0104403e010821020840c0410843e001040000003c0000003f8c618000000340000003fac819000068000001f001ac819001a0000003e0001ac8190000002380000031fc61800000221000008e7f0460000040018001c001f05960000400280016001f98130000400380014001f9492000042008001ad01f00150000420100019c81f05400000420180018c01f05140000420280012901f881100004221000118a5f04400000422380010821f84100010000280260001f580b001040008016e001f00070010400280066001f1803001042008012a501f0005,
  0x180000000fc0003bd000000280022002a0038ee000140000220a400038de0000000048000000ff600660120000000fc000360066000000038b00000318c6180000030000000fc1ee8000c0000000fc00001ee8000000002a400000399e6200000002620000039ae0190000024220000b01aa8190000480220016001a98190000000330000001ad6990000014000000fc00d81b050000000fc000000d81b000000c000000fc00079e030000000fc000000079e00000000500000000dffb0000000140000001eefe0000000090000003bd07e00000008100000b41707e00000008800000aee007e0000010001001e000007f7000010800001bd80007e00004000010360000007ef00040000402e000007fe0020000080ac0001e007e00200008006c006c0007e0020400000f3c0000007e00204100051044000017e20204108014108400007e4800400000dfe0000003e0800600000d3e00000038e800e0000093e00000528a8024000008fe001600260803000000a7e001ad000080340000087e001290220803800000a3e0018c6000803e0000083e0010842088044000004fe04c0001608060000002fe02ce000008064000000fe00c60006080700000027e024a500008084000005bed000001c080860000053ec0000018680c4000004be94800014000e40000003f18a40044000c60000003f8c000051400c40000003f9c800054000c20000003fad0000015008e0000003f400009492008a0000003f60000981300860000003fc00000596008028000027f0000580b00806000002bf000e6800008068000023f000a480900816000000bf30062800400010000dc1f000003e04000900008c1f016002604000c0000a41f01ad00004000d0000841f012902204001100004c1f4c0001604001800002c1f2ce000004001900000c1f0c600060,
  0x40000100ac0001e0f8000400010006c006c00f80004000112404000421f82004002110408010840f840040800000f3c00000f80004080112020802084f80000000000600000000ff9e0000000180000001f079e0000000c0000003e0079e000018000001f0000079e00060000003e00000079e00001088000118a4007e00200108004809480007e00204008006180600007e000000000a0000001ee81f00000004100000360067f000000048000003bd001f0000004010000cc00057f0000004080000b417001f0000004400000aee0001f000008001001d000005df000008400001bd800001f00020000202e00000781f00020840a00221002081f010000040ac0001e0001f0100004006c006c00001f01000044904000421003f01000844108010840005f010200000f3c00000001f01020800310440000109f01020840141084000011fe30000000fd0840000104c70000000fc4400001082bc0000000fc8020842000a00801000b1a070007000901800300a280018c6000905804300228021842000880800020b2a0000e7000840000000fee000007800820200001d3400000038e810000000ff600000000f600000000fc1bd800000050015428004110641002000912a028003210120801420000000fc1d000005c0410000000fc1e00000017300000000fc00aee00000000154280001186510420280000000fc00b417000000012a02800129012881100480202002a0b00ea80000011c0c00011c24005140001140800011ce400560220000000fc00cc0005600001090020016d0009815004308000016ed0000015000100400001efc000017000100800001dfc0005c00040004000360fc00000f00400100002e0fc0078000041034000022fc020801200004000ac00fde00000204000000f3c0fc0000000000060000000ffbd0000,
  0x80e4000000be10840004000c00000003fbd800000000840000003fd000005c000820000003fe00000017008008000037f0000000f00802000002ff00007800008168000003f10020801400080000ac1f01e000004001000006c1f6c0000004001d0000041f04210020408000000f3df00000000408118000411f40000104000180000001faee0000000600000003e0aee00000000140000001fb417000000500000003e0b4170000000110000001fcc00056000440000003e0cc0005600001048000011fe4004400000c0000001f03bd000000300000003e003bd0000000090000001f0360066000240000003e0036006600000040800000cfe005600000042000000b7f70000000080040001e03e00017000080080001d03e005c0000084000001bdbe00000002000040036003e0000f00200010002e003e078001000040006c006fe00000102000000f3c003e00000102004300208023e42000000000300000003fee800000060000001f001ee80000180000003e0001ee8000000002100000037f06600000020100000cc1f05600000022000000aeff0000000040008001e001f0017000040010001d001f05c0000042000001bd81f00000010000080360001f000f00100002002e0001f78000010420280022101f0801080000200ac0001ff00000800020006c006c1f00000800422100801085f0040081000000f3c0001f00000810022202080209f20000000000280000001fd81b000000140000003e0d81b000028000001f0000d81b000a0000003e00000d81b00000010400000360fe60000000120000003bdf8000000010040000cc00fd600000010200000b417f8000000011000000aee0f800000020002001e0000f817000020004001d0000fdc0000021000001bd800f80000080000203600000f80f00082102200221002f801,
  0x100000001f07e0000000080000003e007e0000010000001f000007e000040000003e0000007e00000000010000000007ff0000004000000fc00001f010000000fc000000001f800800000b3e00000700080fe0000003e00000000000810000001bf700000004081f8000001f00000000000108000001fd0000015200000000fc00fc00000000200400001a073e00000100000200a40003ed0000100004280040007e100201020843c0000003e00000000000280000003f906200000002200000039fe0000000020200000b01fa80000100200001a0701f00000810422380000001f00000000000220000001af81900080002002a0000ef80000080100001a07000f80004082112600000000f8000000008000000fc0007e0020000000fc00000007e000000000300000000d69f00000800200160000981f00020040001a07000001f000208000016e0000001f01020844b00000000001fff0000000fc0000000000a00000000fda070000000008108000013f50000005408100000619f60000000000118000001fc00005142001048000801fc400040204107c000000fc000000000004280000087f10420100000280840003e90220100004200240027e50000102004000618063e000000000022200000a29fa00000100202000a0301f28000810020006180601f00000008000220220000af80900080102000a03006f80004080100061806000f80000040080001a0700007e0020010000580d000007e00200108800801084007e00204108950000000007e000000800300140000949f00020800200660000181f000208400012a5000001f01020040061806000001f802000000afe001e000008040000006fe06c00000080740000007e00421002080780000023e020842000808e0000013e40000108280c60000043e840000104,
  0x800000003ff00000000000080000001f03e0000000200000003e003e00000000000200000003ff0000000040000001f001f000000100000003e0001f00000000000200000001ff800000000100000003e0f800000020000001f0000f80000080000003e00000f80000000000200000000f81f0000000080000001f001f000000040000003e0001f000008000001f0000001f00020000003e00000001f800000000ffe000000000400000000fc1f00000000000100000001ffc00000000400000003e0fc0000000000040000000ffe00000100000000fc0003e000000000020000000fc1f0000080000000fc00001f00000000010000000fc00f800040000000fc000000f80000000000400000000ffe0]
private def optionCount : ℕ := 1946
private def optionAt (i : ℕ) : ℕ :=
  ((encodedOptions.getD (i / 64) 0) >>> ((i % 64) * 84)) &&& (2 ^ 84 - 1)
private def options : List ℕ := (List.range optionCount).map optionAt
private def avoidPart0 : List (ℕ × List ℕ) := [
  (0x200200000000000080002000040482000, [13, 19, 22, 30, 49, 67, 117, 129]),
  (0x4000000080004010, [4, 14, 31, 62]),
  (0x80000000000000000000401000000000000040008040000000000000000000000000400000010600001400800000040082000, [13, 19, 30, 59, 70, 72, 93, 94, 100, 130, 234, 243, 258, 312, 322, 403]),
  (0x200000000000000480002000040482000, [13, 19, 22, 30, 49, 67, 70, 129]),
  (0x400000000002000000000000000000000000040000040000000000000000008400000000400000000800000000082000, [13, 19, 59, 94, 130, 135, 210, 234, 337, 382]),
  (0x200200000000000080002000040482000, [13, 19, 22, 30, 49, 67, 117, 129]),
  (0x1000000000000000000000000000400000020000000000011020004, [2, 17, 24, 28, 77, 106, 216]),
  (0x0, []),
  (0x4000000000080000000004480402, [1, 10, 19, 22, 26, 67, 110]),
  (0x4000000000080000000004400402, [1, 10, 22, 26, 67, 110]),
  (0x4000000080004010, [4, 14, 31, 62]),
  (0x4000000080004010, [4, 14, 31, 62]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x400000000100000009020024, [2, 5, 17, 24, 27, 56, 94]),
  (0x4000000001000000090a0024, [2, 5, 17, 19, 24, 27, 56, 94]),
  (0x0, []),
  (0x400000000000000600000000044002483, [0, 1, 7, 10, 13, 26, 30, 69, 70, 130]),
  (0x100000000000000000000004200200000000000080002000040402200, [9, 13, 22, 30, 49, 67, 117, 129, 134, 224]),
  (0x200000000000000480002000040482000, [13, 19, 22, 30, 49, 67, 70, 129]),
  (0x440000020000008000001020004, [2, 17, 24, 51, 77, 102, 106]),
  (0x800000000000000000000000000000000000000000800000000004200000000000041088000000010802200, [9, 13, 23, 28, 63, 67, 72, 78, 129, 134, 179, 347]),
  (0x0, []),
  (0x4000000000080000000004400402, [1, 10, 22, 26, 67, 110]),
  (0x4000000000000800000004400402, [1, 10, 22, 26, 59, 110]),
  (0x100000000000000000400000004000000000080400000004000420, [5, 10, 26, 58, 67, 110, 142, 212]),
  (0x4400000200000080000010a0004, [2, 17, 19, 24, 51, 77, 102, 106]),
  (0x800000000000000010000001000000004020000000800000000000200000000000001080000000000882200, [9, 13, 19, 23, 67, 72, 129, 179, 209, 218, 252, 280, 347]),
  (0x400000000000000004010, [4, 14, 82]),
  (0x4000000000000000000000000000000000000000000000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 338]),
  (0x1000000000000000000000000000000000000000000080004010, [4, 14, 31, 204]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x100000000000000000000000000000000000000000000000000000000000000000000000000008000004000100200008000020, [5, 27, 45, 56, 74, 99, 404]),
  (0x200000000000000000000000000000000000000000000000000000000000000000000000000008000004000100200008000020, [5, 27, 45, 56, 74, 99, 405]),
  (0x20000000000000000000000000000000000200000000000000004000080000000800002000100, [8, 25, 47, 79, 98, 165, 305]),
  (0x1000000000000000000100000000000000000000042800000002002004000000005000000000000100, [8, 60, 62, 98, 109, 121, 155, 157, 162, 248, 324]),
  (0x80000000000000000000004000000000000000000000004200000000008400000840002000048000000000000000000a000, [13, 15, 91, 94, 113, 130, 135, 158, 163, 205, 210, 306, 395])]

private def avoidPart1 : List (ℕ × List ℕ) := [
  (0x1000000000000000000200000040004020483, [0, 1, 7, 10, 17, 26, 42, 69, 144]),
  (0x81000000000000002000000000000000000020100000000004000100080104040, [6, 14, 20, 31, 44, 62, 104, 113, 193, 252, 259]),
  (0x100000011400000000000000000800000000000018000000800000200040000000008000000080000000900402000040, [6, 25, 34, 44, 47, 79, 111, 150, 165, 191, 219, 220, 275, 346, 348, 352, 380]),
  (0x2000000000040004c3, [0, 1, 6, 7, 10, 26, 69]),
  (0x10000420000000000000004000000100200008000000809010000000000042008200048000006000100200100040, [6, 20, 33, 44, 61, 62, 87, 90, 105, 111, 121, 126, 172, 180, 183, 191, 219, 237, 248, 278, 341, 346, 364]),
  (0x400000200000008000010a0024, [2, 5, 17, 19, 24, 47, 77, 102]),
  (0x400000000000000000000001000000000020000008040000020000000000000000020000000010600001008800002800882000, [13, 19, 23, 35, 37, 59, 63, 72, 93, 94, 100, 137, 209, 234, 243, 269, 312, 406]),
  (0x800000000000000000200400000010300000000002100608002004020fc101030000482, [1, 7, 10, 28, 29, 36, 44, 50, 51, 52, 53, 54, 55, 61, 70, 81, 95, 101, 102, 112, 117, 160, 161, 168, 198, 209, 283]),
  (0x100000000004040000080404010, [4, 14, 22, 31, 54, 62, 104]),
  (0x404000800000493, [0, 1, 4, 7, 10, 35, 50, 58]),
  (0x100000400000040000080404010, [4, 14, 22, 31, 54, 82, 104]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x4400000200000080000010a0004, [2, 17, 19, 24, 51, 77, 102, 106]),
  (0x200000000000000000000000000000000c0080000000000000000000000100000005000008200c00011517, [0, 1, 2, 4, 8, 10, 12, 16, 34, 35, 45, 51, 72, 74, 104, 199, 210, 211, 341]),
  (0x4000000000800000000000200000000000041080000000012882200, [9, 13, 19, 23, 25, 28, 67, 72, 78, 129, 179, 218]),
  (0x0, []),
  (0x0, []),
  (0x2000000000000000000000000000000000000000000000004000000000080400002004080420, [5, 10, 19, 26, 37, 58, 67, 110, 301]),
  (0x100000000000000000400000004000000000080400000004000420, [5, 10, 26, 58, 67, 110, 142, 212]),
  (0x4000400, [10, 26]),
  (0x4000000000000000000000000000000000000000000000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 338]),
  (0x2, [1]),
  (0x0, []),
  (0x8000000000000000000000000000000000000000000008000004000100200008000020, [5, 27, 45, 56, 74, 99, 279]),
  (0x400000004000000, [26, 58]),
  (0x1000000000000000000200008040000000000000042800000000002004000000004000000000000100, [8, 62, 98, 109, 155, 157, 162, 222, 231, 249, 324]),
  (0x200040000000000004000080000000800002000100, [8, 25, 47, 79, 98, 150, 165]),
  (0x10000000000000000002000000400040004c3, [0, 1, 6, 7, 10, 26, 42, 69, 144]),
  (0x10000000000000000002000040000040004c3, [0, 1, 6, 7, 10, 26, 50, 69, 144])]

private def avoidPart2 : List (ℕ × List ℕ) := [
  (0x2004000000103000000000020006080020040007c1410300004ca, [1, 3, 6, 7, 10, 28, 29, 36, 42, 44, 50, 51, 52, 53, 54, 70, 81, 95, 101, 102, 117, 160, 161, 168, 198, 209]),
  (0x2, [1]),
  (0x8000000000000000008020010000000140202c000410019597, [0, 1, 2, 4, 7, 8, 10, 12, 15, 16, 28, 34, 50, 51, 53, 61, 70, 72, 104, 117, 127, 199]),
  (0x0, []),
  (0x100000000000000000000000000000000000000000000000000000004400000000400493, [0, 1, 4, 7, 10, 22, 58, 62, 284]),
  (0x100000000004040000080404010, [4, 14, 22, 31, 54, 62, 104]),
  (0x1000000000000000000000000000000000000000000080004010, [4, 14, 31, 204]),
  (0x2, [1]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x10000000000000000000000000004000000200000000020110a0004, [2, 17, 19, 24, 28, 37, 77, 106, 216]),
  (0x400000220000000000001120004, [2, 17, 20, 24, 77, 81, 106]),
  (0x40000000000000000000000001300000005000000000400010517, [0, 1, 2, 4, 8, 10, 16, 34, 72, 74, 104, 105, 108, 210]),
  (0x0, []),
  (0x483, [0, 1, 7, 10]),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x40000000000000200000000000000000000000000000000001000000000000000000200000000005000483, [0, 1, 7, 10, 24, 26, 69, 144, 285, 342]),
  (0x10000000000000004000000200000000020010a0004, [2, 17, 19, 24, 37, 77, 106, 168]),
  (0x400000220000000002009120024, [2, 5, 17, 20, 24, 27, 37, 77, 81, 106]),
  (0xac00000020000000000000000000000000000000200000012008, [3, 13, 16, 45, 173, 202, 203, 205, 207]),
  (0x483, [0, 1, 7, 10]),
  (0x0, []),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x1000000000000000000200000040004000483, [0, 1, 7, 10, 26, 42, 69, 144]),
  (0x400000000000000000000000000000000001000000000000000000000800000005080483, [0, 1, 7, 10, 19, 24, 26, 59, 144, 286]),
  (0x20000000000000000000000000000000000000000000000000000000008000000001000000080810020c004100000108101020, [5, 12, 20, 27, 32, 56, 62, 74, 75, 81, 92, 99, 107, 136, 175, 405]),
  (0x20000000400000001000417, [0, 1, 2, 4, 10, 24, 58, 89]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart3 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x800000000000000000200400000010300000000002100608002004020fc101030000482, [1, 7, 10, 28, 29, 36, 44, 50, 51, 52, 53, 54, 55, 61, 70, 81, 95, 101, 102, 112, 117, 160, 161, 168, 198, 209, 283]),
  (0x8000000000000000008020010000000140202c000410019597, [0, 1, 2, 4, 7, 8, 10, 12, 15, 16, 28, 34, 50, 51, 53, 61, 70, 72, 104, 117, 127, 199]),
  (0x0, []),
  (0x2004000000103000000000020006080020040007c1410300004ca, [1, 3, 6, 7, 10, 28, 29, 36, 42, 44, 50, 51, 52, 53, 54, 70, 81, 95, 101, 102, 117, 160, 161, 168, 198, 209]),
  (0x0, []),
  (0x800000000000000000000000000000000000100000000000000000000200004000000000080400002004000421, [0, 5, 10, 26, 37, 58, 67, 110, 129, 212, 359]),
  (0x100000000000000000400000004000000000080400000004000421, [0, 5, 10, 26, 58, 67, 110, 142, 212]),
  (0x200004000000000080400002004080421, [0, 5, 10, 19, 26, 37, 58, 67, 110, 129]),
  (0x100000000000000000400000004000000000080400000004000421, [0, 5, 10, 26, 58, 67, 110, 142, 212]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x10000000000000000000004000000100200008000000809010000000000040008200048000006000100200100040, [6, 20, 33, 44, 61, 62, 87, 90, 105, 111, 126, 172, 180, 183, 191, 219, 237, 248, 278, 364]),
  (0x80000000008000000000000000000000000010000000400400000000241a197, [0, 1, 2, 4, 7, 8, 13, 15, 16, 22, 25, 62, 74, 104, 211, 251]),
  (0x0, []),
  (0x0, []),
  (0x400000600000088001010a0024, [2, 5, 17, 19, 24, 32, 47, 51, 77, 78, 102]),
  (0x20000000000000000000000000000000000000000000000000000000000102000001010000200400089d17, [0, 1, 2, 4, 8, 10, 11, 12, 15, 19, 34, 45, 64, 72, 97, 104, 341]),
  (0x800000000000294, [2, 4, 7, 9, 59]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x200000000200001088802000812882200, [9, 13, 19, 23, 25, 28, 35, 49, 59, 63, 67, 72, 93, 129]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000000400000000000000000100008001010002200400099d87, [0, 1, 2, 7, 8, 10, 11, 12, 15, 16, 19, 34, 45, 49, 64, 72, 87, 104, 178, 214]),
  (0x80000800004000660, [5, 6, 9, 10, 26, 47, 67]),
  (0x80000802004000660, [5, 6, 9, 10, 26, 37, 47, 67]),
  (0x80000840004000660, [5, 6, 9, 10, 26, 42, 47, 67]),
  (0x4000040004100660, [5, 6, 9, 10, 20, 26, 42, 62]),
  (0x80000800004000660, [5, 6, 9, 10, 26, 47, 67]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart4 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x2, [1]),
  (0x100000000000000000000000000000000400080000400000000080100000000c800800080020400040040, [6, 18, 34, 41, 55, 71, 83, 86, 87, 120, 131, 170, 191, 206, 336]),
  (0x800000000000000000000000000000000000000400040000000000000004400000204100420, [5, 10, 20, 26, 33, 58, 62, 126, 142, 299]),
  (0x2000000000000000000000000000000000000000000000004000000000080400002004080420, [5, 10, 19, 26, 37, 58, 67, 110, 301]),
  (0x4000400, [10, 26]),
  (0x4000400, [10, 26]),
  (0x4000400, [10, 26]),
  (0x80000000000040000000000088000000000010080000000000c000800080020400040040, [6, 18, 34, 41, 55, 71, 86, 87, 131, 140, 187, 191, 238, 287]),
  (0x80000000000000000000000000010000800001000220000209bb96, [1, 2, 4, 7, 8, 9, 11, 12, 13, 15, 16, 19, 25, 45, 49, 64, 87, 104, 215]),
  (0x0, []),
  (0x0, []),
  (0x102008001010000200400089d97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 15, 19, 34, 45, 64, 72, 87, 97, 104]),
  (0x0, []),
  (0x2, [1]),
  (0x1000000000000000000000000000000000000000000080004010, [4, 14, 31, 204]),
  (0x8000000000000000000000000000000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 279]),
  (0x8000000000000000000000000000000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 279]),
  (0x8000000000000000000000000000000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 279]),
  (0x400000004000000, [26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x2, [1]),
  (0x1000000000a000002000008000000000000000000000000000000000040000800002002000002000001000000000000100, [8, 60, 85, 109, 121, 143, 162, 303, 325, 349, 351, 388]),
  (0x0, []),
  (0x0, []),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x0, []),
  (0x200000004000000000000000000080000000001000000000000800000008020100000000002000000080104040, [6, 14, 20, 31, 61, 104, 113, 123, 155, 204, 247, 326, 357]),
  (0x8000000000010000080810020c000100004108101020, [5, 12, 20, 27, 32, 38, 56, 74, 75, 81, 92, 99, 107, 128, 175]),
  (0x810400000000004000100000000000004240000000000008080000208010000000040002008200040000012001000200100040, [6, 20, 33, 48, 61, 64, 90, 105, 111, 121, 138, 172, 183, 189, 211, 219, 270, 273, 278, 332, 350, 394, 400, 407]),
  (0x80000048000000000000000000002020080240000010100000004000000000004004000000010601001000810000040802000, [13, 23, 30, 52, 59, 72, 84, 93, 94, 100, 134, 146, 194, 224, 232, 258, 261, 271, 281, 289, 375, 378, 403]),
  (0x40000020000000800001020024, [2, 5, 17, 24, 47, 77, 102]),
  (0x800000000000294, [2, 4, 7, 9, 59])]

private def avoidPart5 : List (ℕ × List ℕ) := [
  (0x20000010000400000000000000002000000000000000100000000000002100004024000000010600201008800002000802000, [13, 23, 37, 59, 63, 72, 81, 93, 94, 100, 134, 137, 146, 164, 169, 224, 289, 358, 376, 401]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x40000000000000000000000000000080004010, [4, 14, 31, 150]),
  (0x400000004000000, [26, 58]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x80104010, [4, 14, 20, 31]),
  (0x2, [1]),
  (0x80104010, [4, 14, 20, 31]),
  (0x2, [1]),
  (0x810000020000000000000000010000000000000200000012008, [3, 13, 16, 45, 100, 173, 196, 203]),
  (0x2, [1]),
  (0x1000000000000000000000008000000000000000000008040000000000000042000000000002004000000004000000000100100, [8, 20, 62, 98, 109, 157, 162, 222, 231, 315, 408]),
  (0x483, [0, 1, 7, 10]),
  (0x100000000000000000000008000000000000000002000004000000000008400000200002001048000000000000080080a000, [13, 15, 23, 35, 91, 94, 100, 113, 133, 158, 163, 210, 233, 307, 396]),
  (0x10000200000010080000100000001000000000008000000008000100000080000000100482004040, [6, 14, 25, 31, 34, 44, 79, 104, 123, 159, 204, 236, 259, 268, 297, 316]),
  (0x1000000000000000000004000000204100483, [0, 1, 7, 10, 20, 26, 33, 62, 144]),
  (0x1000000000000000000000004000004080483, [0, 1, 7, 10, 19, 26, 50, 144]),
  (0x10000000000001000700020000200000004000a00008404020501008205204ca, [1, 3, 6, 7, 10, 17, 20, 22, 29, 35, 44, 52, 54, 61, 70, 78, 83, 101, 103, 118, 149, 169, 184, 185, 186, 200, 252]),
  (0x200000000000200010000002000208002004020781410300204ca, [1, 3, 6, 7, 10, 17, 28, 29, 36, 42, 44, 51, 52, 53, 54, 61, 70, 81, 95, 101, 117, 144, 161, 209]),
  (0x10020100000000000080000000000000000000000000000000008020100000000004000000080104000, [14, 20, 31, 62, 104, 113, 123, 259, 308, 317, 328]),
  (0x40000000000000900000000000000000000040001000010020000010002011400010000040812008, [3, 13, 16, 23, 30, 52, 70, 72, 76, 85, 100, 125, 136, 156, 174, 260, 263, 318]),
  (0x10000000000000000800000000000000000000020100008000000001000000000810000c00010000402a001020, [5, 12, 25, 27, 29, 38, 56, 74, 75, 92, 99, 136, 175, 192, 201, 291, 356]),
  (0x40000100000001000000000000000000000040001000010020000010002211000000080800812008, [3, 13, 16, 23, 35, 43, 72, 76, 81, 85, 100, 125, 136, 156, 174, 264, 296, 318]),
  (0x483, [0, 1, 7, 10]),
  (0x100000000000000000000000001000021091a0024, [2, 5, 17, 19, 20, 24, 27, 32, 37, 56, 160]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x800000000000000000200400000010300000000002100608002004020fc101030000482, [1, 7, 10, 28, 29, 36, 44, 50, 51, 52, 53, 54, 55, 61, 70, 81, 95, 101, 102, 112, 117, 160, 161, 168, 198, 209, 283]),
  (0x8000000000000000008020010000000140200c000410019597, [0, 1, 2, 4, 7, 8, 10, 12, 15, 16, 28, 34, 50, 51, 61, 70, 72, 104, 117, 127, 199]),
  (0x400000004000000, [26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, [])]

private def avoidPart6 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x1000000000000018000000010000000030001000700030000000000004000e0800840402050100820500482, [1, 7, 10, 20, 22, 29, 35, 44, 52, 54, 61, 70, 78, 83, 95, 101, 102, 103, 118, 168, 169, 184, 185, 186, 200, 216, 217, 252, 287, 288, 344]),
  (0x80104010, [4, 14, 20, 31]),
  (0x10000002000000008000100080006000000000080000100100040400010000800519587, [0, 1, 2, 7, 8, 10, 12, 15, 16, 20, 22, 35, 52, 70, 78, 92, 104, 127, 169, 170, 187, 200, 219, 253, 280]),
  (0x80104010, [4, 14, 20, 31]),
  (0x0, []),
  (0x400000000400000000000000000100008001010002200410089d87, [0, 1, 2, 7, 8, 10, 11, 12, 15, 19, 28, 34, 45, 49, 64, 72, 87, 104, 178, 214]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0xc0000000040000001000088002000000000000800400082080801800c1000482, [1, 7, 10, 24, 30, 31, 43, 44, 55, 63, 69, 75, 90, 103, 153, 167, 171, 188, 218, 254, 255]),
  (0x0, []),
  (0x400000400000000404417, [0, 1, 2, 4, 10, 14, 22, 58, 82]),
  (0x800000000000294, [2, 4, 7, 9, 59]),
  (0x100000000000040000080404010, [4, 14, 22, 31, 54, 104]),
  (0x200000000000000000000000400000400000000004417, [0, 1, 2, 4, 10, 14, 58, 82, 177]),
  (0x800000000000294, [2, 4, 7, 9, 59]),
  (0x1000000000000000000000000100000040000000002492004010, [4, 14, 25, 28, 31, 34, 37, 78, 104, 204]),
  (0x2000000000000000008000000000800000000000000000100008000010000200000599d87, [0, 1, 2, 7, 8, 10, 11, 12, 15, 16, 19, 20, 22, 45, 64, 87, 104, 179, 219, 289]),
  (0x0, []),
  (0x0, []),
  (0x10000040001000000000100001000000200030040207000120804482, [1, 7, 10, 14, 23, 29, 32, 48, 49, 50, 57, 66, 76, 77, 93, 120, 140, 180, 198, 220]),
  (0x40000000040000000000000000000000800101000220050009dd87, [0, 1, 2, 7, 8, 10, 11, 12, 14, 15, 16, 19, 32, 34, 45, 49, 64, 72, 87, 178, 214]),
  (0x4000000200000000000100000010000000101008004000000108000108600820, [5, 11, 21, 22, 27, 32, 51, 56, 86, 99, 108, 116, 148, 176, 225, 254]),
  (0x400000400000000404417, [0, 1, 2, 4, 10, 14, 22, 58, 82]),
  (0x100000000000040000080404010, [4, 14, 22, 31, 54, 104]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart7 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0xc0000000040000001000088002000000000000800400082080801800c1000482, [1, 7, 10, 24, 30, 31, 43, 44, 55, 63, 69, 75, 90, 103, 153, 167, 171, 188, 218, 254, 255]),
  (0x0, []),
  (0x28000402000000802601000000400000000100001100040880030006000200400010001000, [12, 28, 46, 57, 73, 74, 88, 89, 103, 107, 114, 128, 132, 152, 190, 216, 225, 226, 229, 239, 265, 274, 291, 293]),
  (0x8000000000010000080811020c000100000108101020, [5, 12, 20, 27, 32, 56, 74, 75, 81, 88, 92, 99, 107, 128, 175]),
  (0x0, []),
  (0x4000000000000400000004080423, [0, 1, 5, 10, 19, 26, 58, 110]),
  (0x4000000000000400000004000423, [0, 1, 5, 10, 26, 58, 110]),
  (0x4000000000000400000004080423, [0, 1, 5, 10, 19, 26, 58, 110]),
  (0x800000002000400000000000000000000000100800000000000000850080020610040040, [6, 18, 28, 33, 34, 41, 55, 64, 66, 71, 131, 140, 238, 253, 287]),
  (0x800000000000400000000000080000000000100800000000004000810080020610040040, [6, 18, 28, 33, 34, 41, 55, 64, 71, 86, 131, 140, 187, 238, 287]),
  (0x8000000008000000000040800008200040000852001020200140040, [6, 18, 20, 33, 41, 48, 61, 64, 66, 71, 90, 105, 111, 131, 138, 183, 219]),
  (0x0, []),
  (0x100000000000000000000000001000021011a0024, [2, 5, 17, 19, 20, 24, 32, 37, 56, 160]),
  (0x296, [1, 2, 4, 7, 9])]

private def avoidPart8 : List (ℕ × List ℕ) := [
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x10000040001000000000100001000000200030040207000120804482, [1, 7, 10, 14, 23, 29, 32, 48, 49, 50, 57, 66, 76, 77, 93, 120, 140, 180, 198, 220]),
  (0x800004000442, [1, 6, 10, 26, 47]),
  (0x800004000442, [1, 6, 10, 26, 47]),
  (0x800004000442, [1, 6, 10, 26, 47]),
  (0x4000000080004010, [4, 14, 31, 62]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x800009020024, [2, 5, 17, 24, 27, 47]),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x800009020024, [2, 5, 17, 24, 27, 47]),
  (0x8000000000000100000000000000000000000000000800000008020100000000000000000080504000, [14, 20, 22, 31, 104, 113, 123, 155, 272, 327]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x10020000000000000001008000000002080004000c00025cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 30, 31, 46, 63, 69, 107, 116, 181, 192]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x4295, [0, 2, 4, 7, 9, 14]),
  (0x483, [0, 1, 7, 10]),
  (0xc0000000040000001000088002000000000000800400082080801800c1000482, [1, 7, 10, 24, 30, 31, 43, 44, 55, 63, 69, 75, 90, 103, 153, 167, 171, 188, 218, 254, 255]),
  (0x8080000000000100000000000000000000000000000000000008020100000000000000000080504000, [14, 20, 22, 31, 104, 113, 123, 272, 319, 327]),
  (0x400000000000000000000000000000020000000000800000000100001400000210030000001000020504482, [1, 7, 10, 14, 20, 22, 29, 48, 76, 77, 88, 93, 118, 120, 140, 179, 221, 346]),
  (0x0, []),
  (0x10000000101008004008000108000128600820, [5, 11, 21, 22, 27, 29, 32, 51, 56, 75, 86, 99, 108, 116, 148]),
  (0x0, []),
  (0x0, []),
  (0x60000020000000000044000000000002100008000000000000000010000009014100000000a000200400020200800, [11, 21, 29, 46, 57, 73, 75, 108, 114, 116, 124, 127, 152, 223, 240, 245, 294, 298, 345, 369, 370]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart9 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x40000000040000000000000000000000800101000220051008dd87, [0, 1, 2, 7, 8, 10, 11, 12, 14, 15, 19, 28, 32, 34, 45, 49, 64, 72, 87, 178, 214]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x0, []),
  (0x100000000000000000400000004000000000080400000204000421, [0, 5, 10, 26, 33, 58, 67, 110, 142, 212]),
  (0x400040000000000000004400000204100421, [0, 5, 10, 20, 26, 33, 58, 62, 126, 142]),
  (0x4000000000080500002004080421, [0, 5, 10, 19, 26, 37, 56, 58, 67, 110]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x80000000000000000000000000000000000001400220000209f917, [0, 1, 2, 4, 8, 11, 12, 13, 14, 15, 16, 19, 25, 45, 49, 62, 64, 215]),
  (0x800000000000294, [2, 4, 7, 9, 59]),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800001000020000251fd87, [0, 1, 2, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 22, 25, 45, 64, 87]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x840004000668, [3, 5, 6, 9, 10, 26, 42, 47]),
  (0x2000000000000000000000000000000004000000004100660, [5, 6, 9, 10, 20, 26, 62, 193]),
  (0x802004000668, [3, 5, 6, 9, 10, 26, 37, 47]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800000000000000000000000000000000000000000000000000000000000400000204000422, [1, 5, 10, 26, 33, 58, 299]),
  (0x4000000000000000040000000000000000000020002020000001000000000200002490836, [1, 2, 4, 5, 11, 16, 19, 22, 25, 45, 84, 113, 121, 137, 222, 290]),
  (0x2, [1]),
  (0x2, [1])]

private def avoidPart10 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x2, [1]),
  (0x80104010, [4, 14, 20, 31]),
  (0x0, []),
  (0x2, [1]),
  (0x80104010, [4, 14, 20, 31]),
  (0x100000000000000000008000004000100000008000820, [5, 11, 27, 56, 74, 99, 176]),
  (0x8000010a0024, [2, 5, 17, 19, 24, 47]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x800009020024, [2, 5, 17, 24, 27, 47]),
  (0x2, [1]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x400000000000000120000040001001000002000004000000025cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 46, 69, 92, 104, 122, 145, 148, 210]),
  (0x1000000000000000000000010000000080000000600000000000000200000100400000004100200004050016, [1, 2, 4, 16, 18, 26, 45, 56, 62, 94, 104, 129, 189, 190, 223, 256, 348]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x1000000000000000800040000000000000000000000008400000000400001000800004000080000, [19, 38, 59, 72, 94, 130, 135, 234, 251, 312]),
  (0x0, []),
  (0x2, [1]),
  (0x483, [0, 1, 7, 10]),
  (0x8000000000840101020200051009d597, [0, 1, 2, 4, 7, 8, 10, 12, 14, 15, 16, 19, 28, 32, 34, 49, 57, 64, 72, 82, 87, 127]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x10020100000000000000000000000000000000000000000000008020100000000000000000080504000, [14, 20, 22, 31, 104, 113, 123, 308, 317, 328]),
  (0x200000000000000000800000000000000000000000000000000804001000020000059dd87, [0, 1, 2, 7, 8, 10, 11, 12, 14, 15, 16, 19, 20, 22, 45, 64, 78, 87, 219, 289]),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart11 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x200000000000000000000000400000400000000004413, [0, 1, 4, 10, 14, 58, 82, 177]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x800000000000294, [2, 4, 7, 9, 59]),
  (0x2, [1]),
  (0x1000000000000400004800c4810, [4, 11, 14, 18, 19, 31, 34, 54, 104]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x40000000000080002010000001000800400080080001c10c00204c2, [1, 6, 7, 10, 17, 30, 31, 36, 42, 43, 44, 63, 75, 90, 103, 116, 144, 153, 171, 218]),
  (0x0, []),
  (0x800000100000000812000020080144040, [6, 14, 18, 20, 31, 41, 61, 64, 71, 104, 131]),
  (0x800000100000000812000120080144040, [6, 14, 18, 20, 31, 41, 44, 61, 64, 71, 104, 131]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x8000000000010000080811020c000100000108101020, [5, 12, 20, 27, 32, 56, 74, 75, 81, 88, 92, 99, 107, 128, 175]),
  (0x8001000000000000000020400000004100082, [1, 7, 20, 26, 58, 65, 132, 147]),
  (0x0, []),
  (0x0, []),
  (0x4000000000000400000004000423, [0, 1, 5, 10, 26, 58, 110]),
  (0x4000000000000400000004000423, [0, 1, 5, 10, 26, 58, 110]),
  (0x100000000000000000000000000000000400080000400000000080100000000c800810080020400040040, [6, 18, 34, 41, 55, 64, 71, 83, 86, 87, 120, 131, 170, 191, 206, 336]),
  (0x8000000000000000040008000000000000000010080000040c0010080900402040040, [6, 18, 25, 34, 44, 47, 55, 64, 78, 79, 86, 111, 120, 191, 206, 275]),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart12 : List (ℕ × List ℕ) := [
  (0x4295, [0, 2, 4, 7, 9, 14]),
  (0x200800001000020040088d996, [1, 2, 4, 7, 8, 11, 12, 14, 15, 19, 23, 34, 45, 64, 87, 97]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x4000400, [10, 26]),
  (0x4000400, [10, 26]),
  (0x2000002402030401208244ca, [1, 3, 6, 7, 10, 14, 17, 23, 29, 32, 42, 48, 49, 57, 66, 69, 93]),
  (0x800004000442, [1, 6, 10, 26, 47]),
  (0x40004000662, [1, 5, 6, 9, 10, 26, 42]),
  (0x10200200000000000480002800040412208, [3, 9, 13, 16, 22, 30, 47, 49, 67, 70, 117, 129, 136]),
  (0x0, []),
  (0x4295, [0, 2, 4, 7, 9, 14]),
  (0x400000000000000004010, [4, 14, 82]),
  (0x400000000000000004010, [4, 14, 82]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x40000000000000000000000000400000000000000000800000000092008, [3, 13, 16, 19, 59, 130, 234]),
  (0x810000000000000002000000010000010000000000800012808, [3, 11, 13, 16, 35, 76, 100, 133, 196, 203]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x400000000000000000000000000000000000000000004000100000008100820, [5, 11, 20, 27, 56, 74, 250]),
  (0x80002100200000000000000000008040000000000000040000800000002000000000001000000000000100, [8, 60, 109, 143, 162, 222, 231, 309, 320, 325, 343]),
  (0x80000000000000000000000000000020000001000004000000400010000000c000000002401000000800000000002000, [13, 59, 84, 94, 97, 134, 135, 164, 182, 210, 232, 261, 383]),
  (0x2009020024, [2, 5, 17, 24, 27, 37]),
  (0x200000040004004482, [1, 7, 10, 14, 26, 42, 69]),
  (0x2000002402030401208244ca, [1, 3, 6, 7, 10, 14, 17, 23, 29, 32, 42, 48, 49, 57, 66, 69, 93]),
  (0x200000000008000000000000004000002100100400010000205244c2, [1, 6, 7, 10, 14, 17, 20, 22, 29, 48, 66, 76, 88, 93, 118, 179, 221]),
  (0x8000000000000001000000000000000020400000004100082, [1, 7, 20, 26, 58, 65, 132, 195]),
  (0x400000000000000000000000000000000000000000004000100000008101020, [5, 12, 20, 27, 56, 74, 250]),
  (0x4000000000000000000040000000000000080000000010400000040002008200000000010000000200500000, [20, 22, 33, 64, 105, 111, 121, 138, 166, 172, 211, 270, 350]),
  (0x40000000000000000000000004000000000000000000000010000402c000000000400001000800002000802000, [13, 23, 37, 59, 72, 94, 134, 135, 137, 146, 164, 258, 358]),
  (0x296, [1, 2, 4, 7, 9]),
  (0x0, [])]

private def avoidPart13 : List (ℕ × List ℕ) := [
  (0x100000000000000000000200000000000002020400000004000081, [0, 7, 26, 58, 65, 73, 129, 212]),
  (0x40000000000000080000000000000000000000001000000000800011000011000000000800812008, [3, 13, 16, 23, 35, 72, 76, 96, 100, 119, 156, 259, 318]),
  (0x20000000000000000000000000000000000000000000400000000042008200008000004000000200500000, [20, 22, 33, 62, 87, 105, 111, 121, 126, 166, 341]),
  (0x100000000000000010400201000800006800082000, [13, 19, 35, 37, 38, 59, 72, 81, 94, 100, 164]),
  (0x1300020001000000000451011597, [0, 1, 2, 4, 7, 8, 10, 12, 16, 24, 28, 30, 34, 72, 89, 104, 105, 108]),
  (0x0, []),
  (0x8000000000000000000020400000004100082, [1, 7, 20, 26, 58, 65, 147]),
  (0x200000000000100000010000000101088004000000108000108600820, [5, 11, 21, 22, 27, 32, 51, 56, 86, 99, 103, 108, 116, 148, 176, 225]),
  (0x10000000101000004008000108000128600820, [5, 11, 21, 22, 27, 29, 32, 51, 56, 75, 86, 108, 116, 148]),
  (0x295, [0, 2, 4, 7, 9]),
  (0x100000440000000000092004810, [4, 11, 14, 25, 28, 31, 78, 82, 104]),
  (0x296, [1, 2, 4, 7, 9]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x400000000000000000000000000000000001000000000000100000008501820, [5, 11, 12, 20, 22, 27, 56, 108, 250]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x40000001000088002000000000000800400082080801810c1000c82, [1, 7, 10, 11, 24, 30, 31, 36, 43, 44, 55, 63, 69, 75, 90, 103, 153, 167, 171, 188, 218]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100000000000000000400000000000000000000400000204100421, [0, 5, 10, 20, 26, 33, 58, 142, 212]),
  (0x295, [0, 2, 4, 7, 9])]

private def avoidPart14 : List (ℕ × List ℕ) := [
  (0x400000000000000000000000000000000000000000000000000100001000000200020000203000022d04482, [1, 7, 10, 14, 20, 22, 23, 25, 29, 48, 49, 57, 77, 93, 120, 140, 346]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x1000000400000004000000402024012002400000000410000000100010000040800030006000200401000001000, [12, 36, 46, 57, 73, 74, 88, 89, 107, 114, 136, 152, 184, 190, 226, 229, 241, 244, 254, 257, 265, 274, 302, 334, 360]),
  (0x8000000000000040000000000001000000000000000000000400000000484814, [2, 4, 11, 14, 19, 22, 58, 144, 198, 255]),
  (0x800001020824, [2, 5, 11, 17, 24, 47]),
  (0x0, []),
  (0x0, []),
  (0x200000000000000000000088002000000000000800440080088801800c1080482, [1, 7, 10, 19, 24, 30, 31, 43, 44, 55, 59, 63, 75, 86, 90, 103, 153, 167, 171, 257]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200000000004000483, [0, 1, 7, 10, 26, 69]),
  (0x800000040000000a800024000000000080000000000000010100000280250810008, [3, 16, 23, 28, 30, 33, 43, 45, 68, 76, 139, 182, 185, 203, 205, 207, 238, 267]),
  (0x295, [0, 2, 4, 7, 9]),
  (0x295, [0, 2, 4, 7, 9]),
  (0x0, []),
  (0x10000040001800000000000000000000000080000000000020000200001021020004, [2, 17, 24, 29, 36, 57, 77, 127, 227, 228, 246, 268]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20010010000140200c000410019d87, [0, 1, 2, 7, 8, 10, 11, 12, 15, 16, 28, 34, 50, 51, 61, 70, 72, 92, 104, 117]),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x200000000000000000000002000208002004000f8141030020cca, [1, 3, 6, 7, 10, 11, 17, 28, 29, 36, 42, 44, 51, 52, 53, 54, 55, 70, 81, 95, 101, 117, 209]),
  (0x4000400, [10, 26]),
  (0x0, []),
  (0x0, []),
  (0x1300020001000000000451011d97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 16, 24, 28, 30, 34, 72, 89, 104, 105, 108]),
  (0x0, []),
  (0x0, [])]

private def avoidPart15 : List (ℕ × List ℕ) := [
  (0x40000000000080002000000000000800400080080005c00c0020cc2, [1, 6, 7, 10, 11, 17, 30, 31, 42, 43, 44, 46, 63, 75, 90, 103, 153, 171, 218]),
  (0x0, []),
  (0x0, []),
  (0x8000400000000008000010090000000200000001251b587, [0, 1, 2, 7, 8, 10, 12, 13, 15, 16, 20, 22, 25, 28, 61, 92, 95, 104, 127, 170, 187]),
  (0x0, []),
  (0x0, []),
  (0x20000000002000100200008004020701018325204ca, [1, 3, 6, 7, 10, 17, 20, 22, 25, 28, 29, 35, 36, 44, 52, 53, 54, 61, 70, 83, 101, 112, 129, 169]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x100000004100629, [0, 3, 5, 9, 10, 20, 26, 56]),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2000000000000000000000800000100000000800000020490044040, [6, 14, 18, 28, 31, 34, 41, 71, 104, 131, 217]),
  (0x0, []),
  (0x0, []),
  (0x40000000000000020000004000000800400000000400200000110001100040080010006000208401100001000, [12, 32, 36, 46, 51, 57, 73, 74, 88, 103, 114, 128, 132, 148, 152, 177, 190, 226, 239, 266, 293, 354]),
  (0x100000000000051000000880010810208, [3, 9, 16, 23, 28, 43, 47, 72, 76, 78, 128]),
  (0x2, [1]),
  (0x6080000000000000000000000000000000000000000000000000000000000100400000004000000002010437, [0, 1, 2, 4, 5, 10, 16, 25, 62, 94, 104, 343, 349, 350]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x80000000000000000000000000000000000000002000000000004000000000000000000801000000800000850080020400040040, [6, 18, 34, 41, 55, 64, 66, 71, 95, 120, 131, 206, 253, 415]),
  (0x400000000000000000001000425, [0, 2, 5, 10, 24, 106]),
  (0x8000000100000000000000000000000000000000000000000400008000008114000080000000000001010435, [0, 2, 4, 5, 10, 16, 24, 79, 98, 100, 104, 111, 135, 154, 320, 351])]

private def avoidPart16 : List (ℕ × List ℕ) := [
  (0x401, [0, 10]),
  (0x0, []),
  (0x40000020400100002001020224, [2, 5, 9, 17, 24, 37, 56, 70, 77, 102]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x4000400, [10, 26]),
  (0x0, []),
  (0x0, []),
  (0x200000000201000002d244cb, [0, 1, 3, 6, 7, 10, 14, 17, 20, 22, 23, 25, 48, 57, 93]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x40004000662, [1, 5, 6, 9, 10, 26, 42]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2000000080000000000000800000100000000800080020400044040, [6, 14, 18, 34, 41, 55, 71, 104, 131, 187, 217]),
  (0x0, []),
  (0x10000200000000000080002880040412208, [3, 9, 13, 16, 22, 30, 43, 47, 49, 67, 117, 136]),
  (0x2000000400000004000000004024012000400000000400200000110010000040000010806000208401100001000, [12, 32, 36, 46, 51, 57, 73, 74, 83, 88, 114, 136, 148, 152, 177, 190, 226, 241, 244, 254, 257, 266, 302, 334, 361]),
  (0x40000000000010000010000002011000000880002812208, [3, 9, 13, 16, 23, 25, 43, 47, 72, 76, 85, 112, 136, 186])]

private def avoidPart17 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x4000002000080424, [2, 5, 10, 19, 37, 62]),
  (0x4000400, [10, 26]),
  (0x80420, [5, 10, 19]),
  (0x80420, [5, 10, 19]),
  (0x204001000020010a0224, [2, 5, 9, 17, 19, 24, 37, 56, 70, 77]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x200800001000020040088d997, [0, 1, 2, 4, 7, 8, 11, 12, 14, 15, 19, 23, 34, 45, 64, 87, 97]),
  (0x0, []),
  (0x400000000000000004010, [4, 14, 82]),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x80104010, [4, 14, 20, 31]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x8000000000000000000000000000001400000008000000000000101020200080000000010002000040d4816, [1, 2, 4, 11, 14, 16, 18, 19, 26, 45, 60, 99, 113, 121, 128, 136, 191, 222, 224, 347]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x100000009120824, [2, 5, 11, 17, 20, 24, 27, 56]),
  (0x10000000000000ac00000000000000002000000000000010000000000000010808, [3, 11, 16, 76, 133, 202, 203, 205, 207, 260]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x8000000000000000000000000000000000000000000000000004000100000008101820, [5, 11, 12, 20, 27, 56, 74, 279]),
  (0x10000000000000002000000010000010000000000000010808, [3, 11, 16, 76, 100, 133, 196]),
  (0x10000000000800002800090008, [3, 16, 19, 35, 37, 59, 100]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x0, []),
  (0x800000000000000080001000800002000100, [8, 25, 47, 60, 79, 143]),
  (0x202000000000000000000000000000000000000002000004200000000008002000c00002000048100000000000000000a000, [13, 15, 84, 91, 94, 113, 134, 135, 149, 163, 205, 210, 233, 389, 397]),
  (0x0, []),
  (0x2000200000000000000000002000004000000000008002000400002001048000000000000000000a000, [13, 15, 91, 94, 100, 113, 134, 149, 163, 210, 233, 313, 329]),
  (0x2000000400040044c3, [0, 1, 6, 7, 10, 14, 26, 42, 69]),
  (0x800000000000000000000000800000000000000000000020100008000000000010000000810000c00010000402a001020, [5, 12, 25, 27, 29, 38, 56, 74, 75, 92, 99, 128, 175, 192, 201, 291, 387]),
  (0x100008000000000000001100000000000002020400000004000080, [7, 26, 58, 65, 73, 128, 132, 195, 212])]

private def avoidPart18 : List (ℕ × List ℕ) := [
  (0x100000001000000000000000000000042001000002120000011000211000000080000812008, [3, 13, 16, 23, 43, 72, 76, 81, 96, 100, 125, 128, 133, 156, 169, 174, 264, 296]),
  (0x2000000000001000002000800001000011100000000000812008, [3, 13, 16, 23, 68, 72, 76, 96, 119, 133, 156, 205]),
  (0x400000000000000004800000000000008000000200000200040040002008020040080000001800402000040, [6, 25, 34, 47, 48, 79, 90, 101, 111, 121, 138, 150, 165, 189, 219, 275, 278, 346]),
  (0x2040004c3, [0, 1, 6, 7, 10, 26, 33]),
  (0x483, [0, 1, 7, 10]),
  (0x2009020024, [2, 5, 17, 24, 27, 37]),
  (0x20000000000000000000000040000000000000000000000000000000a0000810400000200050000a004010014, [2, 4, 16, 26, 37, 39, 56, 58, 73, 98, 104, 111, 129, 131, 258, 353]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x483, [0, 1, 7, 10]),
  (0x200008040000000000000042000040000000004000000004000000000500100, [8, 20, 22, 62, 98, 138, 157, 162, 222, 231, 249]),
  (0x2000000000000000000000000040000040000000000100000008400000000400000000800002000082000, [13, 19, 37, 59, 94, 130, 135, 164, 210, 234, 337]),
  (0x10000000000000000000048000000041800c3, [0, 1, 6, 7, 19, 20, 26, 59, 62, 144]),
  (0x10000000000001000700020000200000004000a00008404020501008205204cb, [0, 1, 3, 6, 7, 10, 17, 20, 22, 29, 35, 44, 52, 54, 61, 70, 78, 83, 101, 103, 118, 149, 169, 184, 185, 186, 200, 252]),
  (0x200000000000000000000002000208002000000f85402300a04cb, [0, 1, 3, 6, 7, 10, 17, 19, 28, 29, 33, 42, 44, 46, 51, 52, 53, 54, 55, 81, 95, 101, 117, 209]),
  (0x20000000004000083, [0, 1, 7, 26, 65]),
  (0x4000100004008101020, [5, 12, 20, 27, 38, 56, 74]),
  (0x1000000000200008020010010020160203c000410010587, [0, 1, 2, 7, 8, 10, 16, 28, 34, 50, 51, 52, 53, 61, 69, 70, 72, 81, 92, 104, 117, 127, 145, 184]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0xc0000000000000040000000020000000000000200000000000000200000000b00004001208000000450010587, [0, 1, 2, 7, 8, 10, 16, 28, 30, 34, 63, 69, 72, 86, 104, 105, 107, 141, 201, 257, 294, 354, 355]),
  (0x10000002000000008000100080006000000000080000100100040404010000800519587, [0, 1, 2, 7, 8, 10, 12, 15, 16, 20, 22, 35, 52, 62, 70, 78, 92, 104, 127, 169, 170, 187, 200, 219, 253, 280]),
  (0x80104010, [4, 14, 20, 31]),
  (0x2, [1]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x8000000000000000000000000200000000000000000000040000000000000000080000000800402000000, [25, 34, 47, 79, 150, 237, 339]),
  (0x0, []),
  (0x0, []),
  (0x40000000000000000000000000002000000000001000000000800001000011100000000000810008, [3, 16, 23, 68, 72, 76, 96, 119, 156, 205, 318]),
  (0x40000000000000000000000000002000000000001000000020000000002011100000000000810008, [3, 16, 23, 68, 72, 76, 85, 125, 156, 205, 318]),
  (0x0, [])]

private def avoidPart19 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x10000000000000000000100000001000000000008000000008000000000080000000000482004000, [14, 25, 31, 34, 79, 123, 159, 204, 236, 316]),
  (0x100000080000000000000040000040000000000000000000000242020020000084000008400020000680100100000018050808000, [15, 23, 28, 30, 39, 40, 68, 80, 91, 93, 94, 113, 130, 135, 158, 163, 185, 197, 205, 210, 213, 306, 330, 391, 416]),
  (0x100000080000000000000000000000000000000000000000000200000000000000000000204020000000000080022008040108200, [9, 15, 20, 30, 39, 49, 53, 67, 113, 122, 129, 213, 391, 416]),
  (0x10000000000000010000000000000000000000000040000000000000042600000000082004800000045000000000400100, [8, 22, 60, 62, 66, 95, 98, 109, 115, 153, 154, 157, 162, 222, 328, 388]),
  (0x200000000004000483, [0, 1, 7, 10, 26, 69]),
  (0x100000000000000008000000000000000002020400000004000080, [7, 26, 58, 65, 73, 147, 212]),
  (0x10000000000200000000000020004000000000000000000002001000000000040000c0041080800012000100, [8, 25, 28, 47, 55, 60, 66, 78, 79, 98, 140, 153, 238, 253, 305, 348]),
  (0x80000200000000000000000000400000000000000000000000010000000101088010000004108200108600020, [5, 21, 22, 27, 32, 45, 51, 56, 62, 88, 99, 103, 108, 116, 148, 250, 333, 355]),
  (0x200000080000200000000000000000000000000000002c00000000000000080000201000000010100002280800810008, [3, 16, 23, 35, 43, 45, 49, 68, 76, 108, 117, 139, 202, 203, 205, 333, 355, 381]),
  (0xa00001000000000000000004000010000000000000000000000a01000004010100002080800010808, [3, 11, 16, 35, 43, 49, 68, 76, 86, 108, 117, 119, 208, 230, 300, 321, 323]),
  (0x1000000000000000000000000000000000000000200000000200000000108801004000030020001a200020, [5, 21, 25, 27, 28, 45, 56, 57, 78, 88, 99, 103, 108, 145, 181, 340]),
  (0x1000000000000000000000000008002000008000200000000200000000108800404000030000101a200820, [5, 11, 21, 25, 27, 28, 36, 56, 57, 78, 86, 99, 103, 108, 145, 181, 199, 221, 235, 340]),
  (0x296, [1, 2, 4, 7, 9]),
  (0x20400000400000001004497, [0, 1, 2, 4, 7, 10, 14, 24, 58, 82, 89]),
  (0x0, []),
  (0x2000001000000400000000000000004000000000800000000000000000000100000008000000000400001000802002000800000, [23, 37, 49, 59, 72, 94, 135, 164, 251, 290, 358, 384, 409]),
  (0x1008000000002200004040000000001000002010500014d87, [0, 1, 2, 7, 8, 10, 11, 14, 16, 32, 34, 40, 49, 72, 114, 122, 141, 145, 183, 192]),
  (0x4000002080000000000000000010000000080000800000000800000000000000000008000000000401001000800010000800000, [23, 40, 59, 72, 84, 94, 135, 215, 251, 271, 304, 379, 385, 410]),
  (0x4040000000004000000000000000000040000000000000080000000000400000000000008200000000010000000200500000, [20, 22, 33, 64, 105, 111, 166, 211, 270, 350, 390, 398]),
  (0x2, [1]),
  (0x483, [0, 1, 7, 10]),
  (0x400000000000000000000000000000000001000000000000100000008501020, [5, 12, 20, 22, 27, 56, 108, 250]),
  (0x1000002000800001000001100002000000810008, [3, 16, 23, 49, 68, 72, 96, 119, 133, 156]),
  (0x800001000000100002000000010808, [3, 11, 16, 49, 68, 96, 119]),
  (0x0, []),
  (0x10000004020080000000000000000000010000000000000000000008040400800000082000802000051000000000400100, [8, 22, 60, 64, 66, 85, 95, 109, 115, 143, 154, 162, 171, 256, 343, 353, 362, 388]),
  (0x200000800080000800000851001100000440100, [8, 18, 22, 44, 48, 60, 64, 66, 71, 95, 115, 131, 153]),
  (0x40000000000000000000a00001000000000000000004000000000000000000000000000a01000004810100002080000010808, [3, 11, 16, 43, 49, 68, 76, 83, 86, 108, 117, 119, 230, 300, 321, 323, 402]),
  (0x800000000000000000000000000000000000000400008002000018000200000000200000000100800400000030000120a200820, [5, 11, 21, 25, 27, 33, 36, 56, 57, 86, 99, 108, 145, 181, 199, 200, 221, 235, 254, 411]),
  (0x1000000000000000000000020000000000000100000400000000000082084910, [4, 8, 11, 14, 19, 25, 31, 82, 104, 161, 252]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart20 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100000000000000000000000000000000000000000000000000200000000000000000000204020000000000080022008040108200, [9, 15, 20, 30, 39, 49, 53, 67, 113, 122, 129, 213, 416]),
  (0x800000000000000000000000000000000000000100008000000000000000000000000000002020400000004000080, [7, 26, 58, 65, 73, 195, 212, 371]),
  (0x8000000000000000000000000000000020400000004000082, [1, 7, 26, 58, 65, 195]),
  (0x120000000000040000080044110, [4, 8, 14, 18, 31, 54, 101, 104]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200000000000000080000204021000200000488010008002808200, [9, 15, 23, 25, 39, 52, 63, 67, 70, 93, 108, 113, 122, 129, 151, 213]),
  (0x20000000800000000000000010000040000800000000000001000000000000000000000220000020001101020004, [2, 17, 24, 32, 36, 53, 77, 81, 168, 227, 246, 268, 335, 365]),
  (0x100000000000000000000000000000000000000000000000000200000000000000000000204020000000000084022008040908200, [9, 15, 20, 23, 30, 39, 49, 53, 62, 67, 113, 122, 129, 213, 416]),
  (0x800800000000040000811001120000040100, [8, 18, 41, 44, 48, 60, 64, 71, 90, 131, 143]),
  (0x100000000000000000000000000000000002020500000004000081, [0, 7, 26, 56, 58, 65, 73, 212]),
  (0x40000000000000000000000000000000000000000004001000000010400000880002010808, [3, 11, 16, 25, 43, 47, 70, 76, 108, 122, 294]),
  (0x80000000000000004c000002000002100008000008000000001011000001044100010000a000200401300200800, [11, 21, 32, 33, 36, 46, 57, 73, 75, 92, 108, 114, 118, 124, 148, 152, 160, 199, 223, 240, 245, 269, 294, 295, 298, 363]),
  (0x295, [0, 2, 4, 7, 9]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1])]

private def avoidPart21 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200000000010100000000002100608002004020fc101030000c82, [1, 7, 10, 11, 28, 29, 36, 44, 50, 51, 52, 53, 54, 55, 61, 70, 81, 95, 101, 102, 112, 117, 160, 168, 209]),
  (0x840101020200051009dd97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 15, 16, 19, 28, 32, 34, 49, 57, 64, 72, 82, 87]),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x2, [1]),
  (0x0, []),
  (0x401, [0, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x800000000000000002000000000003000000000200010060800800402070101832500482, [1, 7, 10, 20, 22, 25, 28, 29, 35, 36, 44, 52, 53, 54, 61, 70, 83, 95, 101, 102, 112, 129, 168, 169, 217, 287]),
  (0x800001400020001251fd87, [0, 1, 2, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 22, 25, 28, 45, 62, 64, 87]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, [])]

private def avoidPart22 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x100000004100629, [0, 3, 5, 9, 10, 20, 26, 56]),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x100000004100629, [0, 3, 5, 9, 10, 20, 26, 56]),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000204000423, [0, 1, 5, 10, 26, 33, 58]),
  (0x4000000000000000040000000000000000000020002020000001000004000000002490437, [0, 1, 2, 4, 5, 10, 16, 19, 22, 25, 62, 84, 113, 121, 137, 222, 290]),
  (0x40000000000000000000000000000000000000100000000000000000004000000000004c04040000400014, [2, 4, 22, 42, 50, 58, 59, 62, 110, 188, 342]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x80000000600000000000000200000100400040004000200006450436, [1, 2, 4, 5, 10, 16, 18, 22, 25, 26, 45, 62, 78, 94, 104, 129, 189, 190, 223]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x100000001080425, [0, 2, 5, 10, 19, 24, 56]),
  (0xc04042001100014, [2, 4, 20, 24, 37, 42, 50, 58, 59]),
  (0x401, [0, 10]),
  (0x401, [0, 10])]

private def avoidPart23 : List (ℕ × List ℕ) := [
  (0x40000000000000000000000000400000a0000810400008200000000a004010435, [0, 2, 4, 5, 10, 16, 26, 37, 39, 73, 79, 98, 104, 111, 129, 131, 154, 258]),
  (0x401, [0, 10]),
  (0x204001000020010a0224, [2, 5, 9, 17, 19, 24, 37, 56, 70, 77]),
  (0x296, [1, 2, 4, 7, 9]),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x8000000000000000000000000000000000000000002000000000200000200000210000000002000025d4c86, [1, 2, 7, 10, 11, 14, 16, 18, 19, 20, 22, 25, 45, 84, 89, 113, 137, 177, 347]),
  (0x600000000000000000000000000000000000000000000000020000000004040000504000, [14, 20, 22, 42, 50, 89, 285, 286]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x4000000000000000000000210000000100000000000000000000000050008240080081041804482, [1, 7, 10, 14, 23, 24, 30, 36, 43, 55, 66, 69, 75, 88, 90, 188, 220, 225, 314]),
  (0x80000000000000000000000000000000000000000000000000000000000000000000400062a, [1, 3, 5, 9, 10, 26, 299]),
  (0x600000000000000100000000380000000000000000000030000000000000002000080000100000010002480c32, [1, 4, 5, 10, 11, 19, 22, 25, 40, 68, 91, 109, 172, 173, 259, 260, 261, 296, 357, 358]),
  (0x0, [])]

private def avoidPart24 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x4000002004100628, [3, 5, 9, 10, 20, 26, 37, 62]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2000000426, [1, 2, 5, 10, 37]),
  (0x2, [1]),
  (0x2, [1]),
  (0x8000000000000000000000000000000000000008000000000000301020000000010000000002080064d4c36, [1, 2, 4, 5, 10, 11, 14, 16, 18, 19, 22, 25, 26, 39, 45, 84, 121, 128, 136, 137, 191, 347]),
  (0x2, [1]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x8000010a0024, [2, 5, 17, 19, 24, 47]),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x80000000000000000000000000000000000020000040000000000002000024101000865cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 14, 19, 32, 40, 46, 49, 69, 122, 145, 291]),
  (0x800000000000000000000000480080000c000000000000500000044800000024080800000200008000000c0a12, [1, 4, 9, 11, 18, 19, 47, 65, 91, 99, 106, 109, 139, 142, 146, 172, 174, 226, 227, 247, 259, 262, 359]),
  (0x1000000008000000000000103020000000010000051002080040d4816, [1, 2, 4, 11, 14, 16, 18, 19, 26, 39, 45, 56, 60, 62, 84, 121, 128, 129, 136, 191, 224]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x1000000091a0024, [2, 5, 17, 19, 20, 24, 27, 56]),
  (0x0, []),
  (0x0, [])]

private def avoidPart25 : List (ℕ × List ℕ) := [
  (0x80104010, [4, 14, 20, 31]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0xf010200000000000020000000000000000000000000200000000000000200000004400000004100200084050016, [1, 2, 4, 16, 18, 26, 31, 45, 56, 62, 94, 98, 129, 189, 293, 345, 352, 360, 361, 362, 363]),
  (0x1f0000000000000001e0000000f80000000100000040e000000000808040e00084400000100000100842000000011, [0, 4, 37, 42, 47, 56, 80, 106, 110, 115, 129, 130, 131, 138, 147, 155, 193, 194, 195, 202, 228, 263, 264, 265, 266, 267, 297, 298, 299, 300, 364, 365, 366, 367, 368]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x2009020024, [2, 5, 17, 24, 27, 37]),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x2000000000000000000000000000000000020000000000000000000900000000001005000002040000000001025ef, [0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 20, 62, 69, 92, 94, 104, 148, 151, 229, 369]),
  (0x7c0000000000000000600000003000000000400000000000005000080c481600002400080000004100800000040012, [1, 4, 18, 47, 56, 62, 91, 106, 109, 129, 130, 132, 139, 142, 146, 147, 155, 172, 174, 230, 268, 269, 301, 302, 370, 371, 372, 373, 374]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x42000700108102025cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 21, 28, 35, 40, 52, 53, 54, 69, 74]),
  (0x100000000000000002000608022004020fc110230080483, [0, 1, 7, 10, 19, 28, 29, 33, 40, 44, 50, 51, 52, 53, 54, 55, 61, 70, 81, 85, 95, 101, 102, 117, 184]),
  (0x1008000000002000004040000000401600002000510084587, [0, 1, 2, 7, 8, 10, 14, 19, 28, 32, 34, 49, 69, 70, 72, 82, 114, 122, 145, 183, 192]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x18000000010000000030000000700030000000000004000e0800840402050100a20500483, [0, 1, 7, 10, 20, 22, 29, 33, 35, 44, 52, 54, 61, 70, 78, 83, 95, 101, 102, 103, 118, 168, 169, 184, 185, 186, 216, 217, 252, 287, 288]),
  (0x80104010, [4, 14, 20, 31]),
  (0x3800000000000000000008000100000000000000800010000000000000000008000000000804001000000000059d587, [0, 1, 2, 7, 8, 10, 12, 14, 15, 16, 19, 20, 22, 64, 78, 87, 127, 200, 219, 276, 295, 375, 376, 377]),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart26 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x8000000004000018000024000000000000000000000000010100000080250810808, [3, 11, 16, 23, 28, 30, 33, 43, 68, 76, 182, 185, 207, 208, 230, 267]),
  (0x80022a80040910208, [3, 9, 16, 20, 23, 30, 43, 45, 47, 49, 53, 67]),
  (0x8000000000100000029420024, [2, 5, 17, 22, 24, 27, 29, 56, 99]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x401, [0, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800004000629, [0, 3, 5, 9, 10, 26, 47]),
  (0x0, []),
  (0x20000000000000000010004000800000c00030840012a001020, [5, 12, 25, 27, 29, 32, 46, 51, 56, 57, 74, 75, 99, 114, 128, 201]),
  (0x100000000000000008000000000000000002020400000004000080, [7, 26, 58, 65, 73, 147, 212]),
  (0x0, []),
  (0x100000000000010000000880810810208, [3, 9, 16, 23, 28, 35, 43, 47, 76, 128]),
  (0x20000000004000083, [0, 1, 7, 26, 65])]

private def avoidPart27 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x4000000000000400000004000423, [0, 1, 5, 10, 26, 58, 110]),
  (0x8000000000000040000000000001000000000000000000000400000000484815, [0, 2, 4, 11, 14, 19, 22, 58, 144, 198, 255]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x2, [1]),
  (0xc00000000104080, [7, 14, 20, 58, 59]),
  (0x0, []),
  (0x4000480, [7, 10, 26]),
  (0x0, []),
  (0x4000400062a, [1, 3, 5, 9, 10, 26, 42]),
  (0x8000000000000040000000000001000000004000000000200800000000480810, [4, 11, 19, 22, 59, 69, 110, 144, 198, 255]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x18000000000000100018000000000000000000400000000020000000080000000002200090434, [2, 4, 5, 10, 16, 19, 33, 37, 79, 113, 154, 231, 232, 248, 303, 304]),
  (0x400000000000000004010, [4, 14, 82]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x802012000010808, [3, 11, 16, 37, 40, 49, 59]),
  (0x800001000000100002000000010808, [3, 11, 16, 49, 68, 96, 119]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x4000100004008101820, [5, 11, 12, 20, 27, 38, 56, 74]),
  (0x2009020024, [2, 5, 17, 24, 27, 37])]

private def avoidPart28 : List (ℕ × List ℕ) := [
  (0x4200400448b, [0, 1, 3, 7, 10, 14, 26, 37, 42]),
  (0x8000000000000000000200800004100000000000400a0000001bb84, [2, 7, 8, 9, 11, 12, 13, 15, 16, 45, 47, 58, 104, 110, 131, 141, 219]),
  (0x8000000000000000000000000000000000000000000000000004000100000008101020, [5, 12, 20, 27, 56, 74, 279]),
  (0x40000000020000000802000000041000000648000000000000000800800008080891, [0, 4, 7, 11, 19, 27, 47, 59, 123, 126, 129, 130, 156, 162, 193, 203, 233, 270]),
  (0xc00000000000000000e000000000000000004000000100000000010006080000000000000060002410000000412008b, [0, 1, 3, 7, 17, 20, 26, 56, 62, 65, 81, 82, 143, 149, 150, 164, 204, 234, 305, 306, 307, 378, 379]),
  (0x800040000000000000000100000008000000000400201000800006800080000, [19, 35, 37, 38, 59, 72, 81, 94, 135, 164, 234, 251]),
  (0x0, []),
  (0x20000000000000000000000000000000000000000000400000000040008200008000004000000200500000, [20, 22, 33, 62, 87, 105, 111, 126, 166, 341]),
  (0x0, []),
  (0x800000000000000000000000000000004010, [4, 14, 143]),
  (0x0, []),
  (0x1000008400010000002450095597, [0, 1, 2, 4, 7, 8, 10, 12, 14, 16, 19, 28, 30, 34, 37, 64, 82, 87, 108]),
  (0x0, []),
  (0x800001000000000002000800010808, [3, 11, 16, 35, 49, 96, 119]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100000000000000000000000000000000000000000000000000200000000000000000000204020000000000084000008050908200, [9, 15, 20, 23, 28, 30, 39, 62, 67, 113, 122, 129, 213, 416]),
  (0x100000000000000008000000000000000000024400000004400080, [7, 22, 26, 58, 62, 65, 147, 212]),
  (0x800000080004000000845001100000440100, [8, 18, 22, 44, 48, 60, 62, 66, 71, 98, 115, 143]),
  (0x100000000000000000000000000000000002020500000004000081, [0, 7, 26, 56, 58, 65, 73, 212]),
  (0x1000004010400002880000010a08, [3, 9, 11, 16, 43, 47, 49, 70, 76, 86, 108]),
  (0x40000000404800010040011a200820, [5, 11, 21, 25, 27, 28, 32, 46, 56, 75, 78, 86, 118]),
  (0x100000009120824, [2, 5, 11, 17, 20, 24, 27, 56]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x100000000000000000000000000000000000080000000000001000000000100001000000210030240007000120804483, [0, 1, 7, 10, 14, 23, 29, 32, 48, 49, 50, 66, 69, 76, 77, 88, 93, 120, 140, 180, 235, 380]),
  (0x802012000010808, [3, 11, 16, 37, 40, 49, 59]),
  (0x100000000000000000000000000000000000020500000004400081, [0, 7, 22, 26, 56, 58, 65, 212]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x296, [1, 2, 4, 7, 9]),
  (0x0, []),
  (0x0, [])]

private def avoidPart29 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x1000008400010000002450095d97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 16, 19, 28, 30, 34, 37, 64, 82, 87, 108]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x481, [0, 7, 10]),
  (0x481, [0, 7, 10]),
  (0x100000000000000000000000000000000001000000000000000400000004040001000000, [24, 42, 50, 82, 144, 284]),
  (0x481, [0, 7, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400062b, [0, 1, 3, 5, 9, 10, 26]),
  (0x100000000000000480012880040410208, [3, 9, 16, 22, 30, 43, 47, 49, 52, 67, 70, 128]),
  (0x0, []),
  (0x0, []),
  (0x100000000000000000000000000000000002020500000004000081, [0, 7, 26, 56, 58, 65, 73, 212]),
  (0x4000480, [7, 10, 26]),
  (0x0, []),
  (0x0, [])]

private def avoidPart30 : List (ℕ × List ℕ) := [
  (0x18000000000000000018000000000000000000400000000028014000080000000002000090435, [0, 2, 4, 5, 10, 16, 19, 37, 79, 98, 100, 111, 113, 154, 231, 232, 303, 304]),
  (0x401, [0, 10]),
  (0x401, [0, 10]),
  (0x0, []),
  (0x97, [0, 1, 2, 4, 7]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800000000020000000000000800100000220050001dd87, [0, 1, 2, 7, 8, 10, 11, 12, 14, 15, 16, 32, 34, 45, 49, 72, 87, 141, 183]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800000100800000800040020480044040, [6, 14, 18, 31, 34, 41, 54, 71, 95, 104, 131]),
  (0x200000200000000000f00000000180000000100000000002004020082000000040000001002000080000802200080c30, [4, 5, 10, 11, 19, 33, 37, 47, 67, 85, 96, 126, 157, 163, 173, 182, 193, 236, 271, 272, 308, 309, 310, 311, 357, 381]),
  (0x8000000000000000000004000000000000000000000000000000000400800000200000000000020400024004040004120008, [3, 17, 20, 26, 42, 50, 62, 65, 82, 89, 141, 167, 178, 314, 399]),
  (0x180000000000000000000000000000000000000000000000000000010000000000100000400100080020011228, [3, 5, 9, 12, 16, 29, 43, 56, 70, 92, 136, 355, 356]),
  (0x20500080004000089, [0, 3, 7, 26, 43, 56, 58, 65]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x10020000000000000041008000000002000004100400865cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 14, 19, 30, 40, 46, 69, 107, 116, 122, 181, 192]),
  (0x100000009120824, [2, 5, 11, 17, 20, 24, 27, 56]),
  (0x4000000000000000000000000010000800010000010808, [3, 11, 16, 40, 59, 76, 182]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x4000100004008101820, [5, 11, 12, 20, 27, 38, 56, 74]),
  (0x802012000010808, [3, 11, 16, 37, 40, 49, 59]),
  (0x800001000000000002000800010808, [3, 11, 16, 35, 49, 96, 119]),
  (0x10000000000000004000000000400000000000000000000000000000000000040400840000008000000000000000000000500100, [8, 20, 22, 111, 138, 143, 154, 162, 310, 350, 412])]

private def avoidPart31 : List (ℕ × List ℕ) := [
  (0x483, [0, 1, 7, 10]),
  (0x400000000000000000000000000000000000000000004000000000010000000c000000002401000000800012000002000, [13, 37, 40, 59, 84, 94, 97, 134, 135, 164, 210, 386]),
  (0x80100000001000000000008800000008000120000080000040000482004040, [6, 14, 25, 31, 34, 54, 79, 101, 104, 123, 155, 159, 204, 236, 247]),
  (0x4000c0040ab, [0, 1, 3, 5, 7, 14, 26, 27, 42]),
  (0x40000000000000000302000000000000020000000000000000000010404000000000000800100002100004000412408a, [1, 3, 7, 14, 17, 20, 26, 42, 60, 65, 84, 99, 150, 158, 164, 249, 305, 312, 313, 382]),
  (0x800000000000000000000000000000000002100002400034401208244cb, [0, 1, 3, 6, 7, 10, 14, 17, 23, 29, 32, 42, 46, 48, 49, 66, 69, 88, 93, 235]),
  (0x800000020000900000000000000000000040001000002120000000000011000010080040810008, [3, 16, 23, 30, 43, 52, 72, 76, 125, 128, 133, 156, 174, 260, 263, 281, 311]),
  (0x2000000000040004c3, [0, 1, 6, 7, 10, 26, 69]),
  (0x2000000000000000000000000420001000000000000000000000100000200000010008, [3, 16, 45, 68, 156, 173, 178, 277]),
  (0x0, []),
  (0x7800000000000000000000000000200040000240000002000000000600000800000000014000400020100000085000089, [0, 3, 7, 24, 26, 31, 56, 65, 82, 98, 100, 143, 165, 166, 205, 234, 237, 258, 273, 383, 384, 385, 386]),
  (0x0, []),
  (0x400000000000000000800000000090008, [3, 16, 19, 59, 130]),
  (0x8000000100000200000000000000000000000000000000000000000000000000004040a00004401200000010450094587, [0, 1, 2, 7, 8, 10, 14, 16, 19, 28, 30, 34, 40, 69, 72, 82, 86, 105, 107, 114, 122, 333, 356, 387]),
  (0x0, []),
  (0x400000000000000004010, [4, 14, 82]),
  (0x100000000000000001000000000000100000008501820, [5, 11, 12, 20, 22, 27, 56, 108, 176]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100800000000010000400a001020, [5, 12, 25, 27, 38, 56, 99, 108]),
  (0x8000000000000004000008001000001000000002000024202000000008400000a000221000684100108002018800808000, [15, 23, 35, 39, 40, 49, 63, 68, 80, 86, 91, 93, 94, 108, 113, 117, 133, 135, 158, 163, 197, 205, 210, 213, 233, 268, 292, 307, 330, 391]),
  (0x60000200800011020024, [2, 5, 17, 24, 28, 47, 57, 77, 78]),
  (0x8000000000000000000020400000004000082, [1, 7, 26, 58, 65, 147]),
  (0x100000000000000000000000000000000000024500000004400081, [0, 7, 22, 26, 56, 58, 62, 65, 212]),
  (0x20000000004000083, [0, 1, 7, 26, 65]),
  (0x80000880050910808, [3, 11, 16, 20, 23, 28, 30, 43, 47, 67]),
  (0x40000000000090044110, [4, 8, 14, 18, 28, 31, 78]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x1c000000004000000040000000000000800000000000000000010000000101005149a7, [0, 1, 2, 5, 7, 8, 11, 14, 16, 20, 22, 32, 40, 72, 151, 206, 238, 274, 275, 276]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x800009020024, [2, 5, 17, 24, 27, 47]),
  (0x0, []),
  (0x4000000000000000000000210000000100000000000000000000000050008240080081041804483, [0, 1, 7, 10, 14, 23, 24, 30, 36, 43, 55, 66, 69, 75, 88, 90, 188, 220, 225, 314])]

private def avoidPart32 : List (ℕ × List ℕ) := [
  (0x8000000000108000109420024, [2, 5, 17, 22, 24, 27, 32, 51, 56, 99]),
  (0x100000000000000000008000000004000018000004000000002000000010000000010100000080240810808, [3, 11, 16, 23, 30, 33, 43, 68, 76, 112, 145, 182, 207, 208, 230, 267, 344]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80022a80040910208, [3, 9, 16, 20, 23, 30, 43, 45, 47, 49, 53, 67]),
  (0x2020002080044110, [4, 8, 14, 18, 31, 37, 53, 61]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800800000000040000811001120000040100, [8, 18, 41, 44, 48, 60, 64, 71, 90, 131, 143]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80002000010000000800404080080001810c10c0c93, [0, 1, 4, 7, 10, 11, 18, 19, 24, 30, 31, 36, 43, 44, 63, 75, 82, 90, 103, 132, 153, 171]),
  (0x2000200010000002004d0009d97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 15, 28, 30, 31, 34, 45, 72, 89, 105]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2008000000000800000080080004000400e0cdb, [0, 1, 3, 4, 6, 7, 10, 11, 17, 18, 19, 30, 46, 63, 75, 103, 143, 153]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart33 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x0, []),
  (0x481, [0, 7, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400062b, [0, 1, 3, 5, 9, 10, 26]),
  (0x400062b, [0, 1, 3, 5, 9, 10, 26]),
  (0x0, []),
  (0x100000004100629, [0, 3, 5, 9, 10, 20, 26, 56]),
  (0x100000004100629, [0, 3, 5, 9, 10, 20, 26, 56]),
  (0x700000000000000203f80000000000800000000000000000020040200008040c2440000001000100000100802000000631, [0, 4, 5, 9, 10, 37, 47, 56, 80, 96, 126, 130, 133, 138, 139, 146, 155, 173, 182, 193, 271, 315, 316, 317, 318, 319, 320, 321, 329, 388, 389, 390])]

private def avoidPart34 : List (ℕ × List ℕ) := [
  (0x100000000000000000000000000400800000201000000000020000020004040004124008, [3, 14, 17, 20, 26, 42, 50, 65, 89, 132, 141, 167, 178, 284]),
  (0x400000000200000000000020000200804042000100210, [4, 9, 20, 37, 42, 50, 59, 69, 89, 141, 178]),
  (0x0, []),
  (0x0, []),
  (0x4000000000000000e00080000000100000000c02004020478, [3, 4, 5, 6, 10, 17, 26, 37, 46, 47, 80, 115, 129, 130, 131, 194]),
  (0x0, []),
  (0x100408, [3, 10, 20]),
  (0x100200000000000080002880040410208, [3, 9, 16, 22, 30, 43, 47, 49, 67, 117, 128]),
  (0x400000204000423, [0, 1, 5, 10, 26, 33, 58]),
  (0x2000000427, [0, 1, 2, 5, 10, 37]),
  (0x80427, [0, 1, 2, 5, 10, 19]),
  (0x42081000016, [1, 2, 4, 24, 31, 37, 42]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x20000000000000020000000040000200400000008244003e, [1, 2, 3, 4, 5, 18, 22, 25, 31, 62, 73, 94, 129, 189]),
  (0x301020000000010400040002080064c483f, [0, 1, 2, 3, 4, 5, 11, 14, 18, 19, 22, 25, 26, 39, 45, 62, 78, 84, 121, 128, 136, 137]),
  (0x2, [1]),
  (0x4000400, [10, 26]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x8000004000000000000000000000000000000000002000000000210100000000210301000000000025440a2, [1, 5, 7, 14, 18, 20, 22, 25, 68, 76, 77, 84, 89, 124, 132, 137, 177, 322, 347]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x8000004000000000000000000000000000000000002000000000210100000000210001000000000025640aa, [1, 3, 5, 7, 14, 17, 18, 20, 22, 25, 68, 84, 89, 124, 132, 137, 177, 322, 347]),
  (0x8000000000000000000000000000000000000000000000000000301000000000210000000002080025c48ae, [1, 2, 3, 5, 7, 11, 14, 18, 19, 20, 22, 25, 39, 45, 84, 89, 128, 136, 137, 347])]

private def avoidPart35 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x4004040001004000, [14, 24, 42, 50, 62]),
  (0x2004000222, [1, 5, 9, 26, 37]),
  (0x400000000000000000600000000000000400020004040085420008, [3, 17, 22, 24, 26, 31, 42, 50, 65, 82, 141, 142, 214]),
  (0x0, []),
  (0x0, []),
  (0x40000000000000000000000004100064e027a, [1, 3, 4, 5, 6, 9, 17, 18, 19, 22, 25, 26, 40, 46, 146]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x800001020824, [2, 5, 11, 17, 24, 47]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x0, []),
  (0x80104010, [4, 14, 20, 31]),
  (0x2000004000000000004000002450100006dcf, [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 32, 40, 42, 46, 49, 74, 122, 145]),
  (0x1800000000000000000000000000000000000000000000000000000000000800000000000000000040000000400001069ef, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 14, 20, 42, 74, 151, 391, 392]),
  (0x2000002000000000000000000000000000000000020002000000000000000000000000000000000002000000001001861ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 14, 19, 20, 32, 69, 213, 229, 369, 393]),
  (0x10000000000040024040811bb86, [1, 2, 7, 8, 9, 11, 12, 13, 15, 16, 20, 27, 34, 42, 45, 58, 104]),
  (0x100000044000000020000810300242008000080c4213, [0, 1, 4, 9, 14, 18, 19, 27, 47, 57, 62, 65, 76, 77, 84, 91, 109, 142, 146, 172]),
  (0x4000000000004000002050100206dcf, [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 21, 32, 40, 42, 49, 74, 122]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x40000120501102865cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 14, 19, 21, 28, 32, 40, 42, 49, 52, 74]),
  (0x8400000000000000002000000000000010000000000000010808, [3, 11, 16, 76, 133, 202, 207]),
  (0x800002800090008, [3, 16, 19, 35, 37, 59]),
  (0x800000000000000000000000000008010000400008000080020002001080000000800802008100092, [1, 4, 7, 20, 27, 37, 47, 59, 91, 96, 109, 125, 139, 159, 178, 196, 207, 323]),
  (0x100000001008004000002080000000801021ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 20, 31, 63, 69, 94, 107, 116, 148]),
  (0x40000000000000000000000000000000000000000000010000000000000010000000000200000000000c0008c20c9040212, [1, 4, 9, 18, 24, 27, 30, 31, 37, 42, 43, 47, 62, 63, 109, 152, 212, 394]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x42080000000c02025cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 21, 30, 31, 63, 69, 74]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x97, [0, 1, 2, 4, 7]),
  (0x800002800090008, [3, 16, 19, 35, 37, 59]),
  (0x0, []),
  (0x0, [])]

private def avoidPart36 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x8000010a0024, [2, 5, 17, 19, 24, 47]),
  (0x0, []),
  (0x0, []),
  (0x1000000000000100004008501020, [5, 12, 20, 22, 27, 38, 56, 108]),
  (0x2009020024, [2, 5, 17, 24, 27, 37]),
  (0x0, []),
  (0x8000000000000000200000000000000000000000000000040000000000000000080000000800402000000, [25, 34, 47, 79, 150, 273, 339]),
  (0x483, [0, 1, 7, 10]),
  (0x100800000000010000400a001020, [5, 12, 25, 27, 38, 56, 99, 108]),
  (0x800000000000000000000000000000000000001000002020000000000011100000000000810008, [3, 16, 23, 68, 72, 76, 125, 133, 156, 311]),
  (0x80000000000000000000100000001000000000008000000008000000000080000000000482004000, [14, 25, 31, 34, 79, 123, 159, 204, 236, 319]),
  (0x20000080000000000000080002000000000000000000020000242020000000080020008000221002680900108002018000808000, [15, 23, 39, 40, 49, 63, 68, 80, 83, 91, 93, 94, 97, 108, 113, 117, 135, 149, 163, 197, 205, 210, 213, 233, 313, 331, 391, 413]),
  (0x10001000000000000000000000020000200801001020024, [2, 5, 17, 24, 36, 47, 57, 77, 168, 184]),
  (0x40000080000000000000080000000001000000000000020000262020000000080022008000030002681100100000018040808000, [15, 23, 30, 39, 40, 68, 80, 84, 91, 93, 94, 97, 112, 113, 135, 145, 149, 163, 197, 205, 209, 210, 213, 233, 288, 331, 391, 414]),
  (0x200000000004000483, [0, 1, 7, 10, 26, 69]),
  (0x10000000000000000040008020000900000000004002080051080800002000100, [8, 25, 47, 55, 60, 64, 66, 79, 85, 98, 140, 143, 161, 171, 186, 256]),
  (0x20400000400000001004417, [0, 1, 2, 4, 10, 14, 24, 58, 82, 89]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200000000000000080000204021000200000088010008002808200, [9, 15, 23, 25, 39, 52, 63, 67, 93, 108, 113, 122, 129, 151, 213]),
  (0x40000000800000000000000020000040000800000000000000000000000000400000000220000220001101020004, [2, 17, 24, 32, 36, 53, 57, 77, 81, 118, 227, 246, 269, 335, 366]),
  (0x800000020040000801001020000040100, [8, 18, 41, 48, 60, 71, 90, 101, 131]),
  (0x800000000040200803021020000040100, [8, 18, 41, 48, 53, 60, 61, 71, 81, 90, 131]),
  (0x30000108000020000000000000004100040002400000000028000000000010000001014100010000a000200601020200000, [21, 29, 36, 45, 46, 57, 73, 75, 92, 108, 114, 116, 124, 152, 199, 201, 242, 245, 262, 276, 282, 345, 367, 372, 392, 393]),
  (0x4001000000010000010a80002810208, [3, 9, 16, 23, 25, 43, 45, 47, 52, 76, 108, 122]),
  (0x10002210000000000000000000000000040002400000000028000000000011000001044100010020a000220601300200000, [21, 32, 33, 36, 45, 46, 53, 57, 73, 75, 81, 92, 108, 114, 118, 124, 148, 152, 199, 201, 242, 245, 262, 368, 373, 377, 392]),
  (0x20000000004000083, [0, 1, 7, 26, 65]),
  (0x80000000000000000000000000000000000000000000000000000080002880240910808, [3, 11, 16, 20, 23, 30, 33, 43, 47, 49, 67, 283]),
  (0x100000000000000000000000020000000800c4910, [4, 8, 11, 14, 18, 19, 31, 61, 160]),
  (0x800000000000040810000138402044040, [6, 14, 18, 25, 34, 39, 40, 41, 44, 64, 71, 78, 131]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart37 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x1000000000082402010400408244ca, [1, 3, 6, 7, 10, 14, 17, 23, 30, 42, 48, 57, 66, 69, 75, 116]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x200000040004004483, [0, 1, 7, 10, 14, 26, 42, 69]),
  (0x780000000000000003f0080000000020000000000000000104120000000080000c0060880000000100000800800008000090, [4, 7, 27, 47, 59, 80, 115, 119, 125, 126, 138, 139, 159, 193, 196, 202, 208, 277, 315, 324, 325, 326, 327, 328, 329, 395, 396, 397, 398]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x0, []),
  (0x8000000000100000029420024, [2, 5, 17, 22, 24, 27, 29, 56, 99]),
  (0x200000000000000080000204021000200000088010008002808200, [9, 15, 23, 25, 39, 52, 63, 67, 93, 108, 113, 122, 129, 151, 213]),
  (0x60000000800111020024, [2, 5, 17, 24, 28, 32, 47, 77, 78]),
  (0x4000000801081900010040100, [8, 18, 28, 44, 47, 48, 55, 60, 71, 98]),
  (0x800001020824, [2, 5, 11, 17, 24, 47]),
  (0x8000100000000000000000000000004000000000000000000000000080000000000000040000014000040801080041804483, [0, 1, 7, 10, 14, 23, 24, 30, 43, 48, 59, 66, 86, 88, 114, 175, 278, 380, 399]),
  (0x4000000000000000000000000010000800010000010808, [3, 11, 16, 40, 59, 76, 182]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x400000004000001, [0, 26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart38 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80408, [3, 10, 19]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x840101000020045008dd97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 15, 19, 28, 30, 34, 45, 64, 72, 82, 87]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100000000000000000c0000000000000000000007a00000000000000000000401000a000000140000800000000c00810004a1, [0, 5, 7, 10, 24, 31, 42, 43, 79, 98, 100, 129, 131, 144, 154, 237, 239, 240, 241, 242, 330, 331, 400]),
  (0x4004040001004001, [0, 14, 24, 42, 50, 62]),
  (0x200000007a00000002000000000000001800a000000140000800000000400800204a9, [0, 3, 5, 7, 10, 17, 31, 42, 79, 98, 100, 129, 131, 143, 144, 205, 237, 239, 240, 241, 242, 273]),
  (0x481, [0, 7, 10]),
  (0x4000400, [10, 26]),
  (0x481, [0, 7, 10])]

private def avoidPart39 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800000100800000800040020480044040, [6, 14, 18, 31, 34, 41, 54, 71, 95, 104, 131]),
  (0x600000000000000000000000000000004020082000000440000000002000000000802200884e31, [0, 4, 5, 9, 10, 11, 14, 19, 23, 33, 37, 47, 85, 126, 130, 157, 163, 173, 182, 309, 310]),
  (0x800000000800000000020000020104040004124009, [0, 3, 14, 17, 20, 26, 42, 50, 56, 65, 89, 131, 167]),
  (0x0, []),
  (0x8000000000000000000000000000000000000000000000000000000000000000100000000100000400100080020011228, [3, 5, 9, 12, 16, 29, 43, 56, 70, 92, 128, 387]),
  (0x100000000000000000000000000000000000000000000000000000000100000000100000400100080020011228, [3, 5, 9, 12, 16, 29, 43, 56, 70, 92, 128, 356]),
  (0x8000000000000000000020400080004000088, [3, 7, 26, 43, 58, 65, 147]),
  (0x800000000000000000002000000000401008a, [1, 3, 7, 16, 26, 65, 147]),
  (0x20500080004000089, [0, 3, 7, 26, 43, 56, 58, 65]),
  (0x0, []),
  (0x0, []),
  (0x4000480, [7, 10, 26]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x10001000000000000000000000004000001104815, [0, 2, 4, 11, 14, 20, 24, 50, 144, 160]),
  (0x100408, [3, 10, 20]),
  (0x97, [0, 1, 2, 4, 7]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20000255b9b6, [1, 2, 4, 5, 7, 8, 11, 12, 13, 15, 16, 18, 20, 22, 25, 45]),
  (0x404000005400000, [22, 24, 26, 50, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart40 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x10000000001000000000000000000000000030040a07000120844483, [0, 1, 7, 10, 14, 18, 23, 29, 32, 48, 49, 50, 57, 59, 66, 76, 77, 180, 220]),
  (0x0, []),
  (0x0, []),
  (0x40a024001208604db, [0, 1, 3, 4, 6, 7, 10, 17, 18, 23, 29, 32, 46, 49, 57, 59, 66]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x800000000000000000020004000010002000000000020040001bda4, [2, 5, 7, 8, 10, 11, 12, 13, 15, 16, 34, 45, 89, 104, 126, 141, 219]),
  (0x4000000000000010000000000080000000200000000000014000040200080041844493, [0, 1, 4, 7, 10, 14, 18, 23, 24, 30, 43, 57, 66, 86, 88, 141, 175, 220, 278]),
  (0x200028000000000200441805d97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 23, 24, 30, 34, 45, 87, 89, 105]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200000000000000001000000000000000000001180100000000280000000004000010100040000000908800000400010044a0, [5, 7, 10, 14, 24, 42, 67, 71, 76, 79, 110, 124, 132, 154, 195, 197, 232, 243, 244, 248, 332, 401]),
  (0x0, []),
  (0x20000000000000040002000004000400000a, [1, 3, 26, 42, 65, 82, 141]),
  (0x8000000000001000000000000000000200804000000180810, [4, 11, 19, 20, 50, 59, 69, 144, 195]),
  (0x2000000000401008b, [0, 1, 3, 7, 16, 26, 65]),
  (0x0, []),
  (0x81004016, [1, 2, 4, 14, 24, 31]),
  (0x1000000000000000000000404000001184814, [2, 4, 11, 14, 19, 20, 24, 50, 58, 144]),
  (0x97, [0, 1, 2, 4, 7]),
  (0x2009120824, [2, 5, 11, 17, 20, 24, 27, 37]),
  (0x800000000000000000040000000100007069ef, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 14, 20, 21, 22, 40, 74, 151]),
  (0x0, []),
  (0x2000000000000000000000000400000000002000000000000000000002000000010808, [3, 11, 16, 49, 133, 178, 277]),
  (0x802012000010808, [3, 11, 16, 37, 40, 49, 59]),
  (0x2000000000000000000000000400000000002000000000000000000002000000010808, [3, 11, 16, 49, 133, 178, 277])]

private def avoidPart41 : List (ℕ × List ℕ) := [
  (0x800002800090008, [3, 16, 19, 35, 37, 59]),
  (0x0, []),
  (0x0, []),
  (0x483, [0, 1, 7, 10]),
  (0x200000040004004483, [0, 1, 7, 10, 14, 26, 42, 69]),
  (0x8000000000000000000002100000408010101205240eb, [0, 1, 3, 5, 6, 7, 14, 17, 20, 22, 29, 32, 40, 48, 59, 66, 88, 93, 179]),
  (0x0, []),
  (0x40420040811bb97, [0, 1, 2, 4, 7, 8, 9, 11, 12, 13, 15, 16, 20, 27, 34, 45, 50, 58]),
  (0x0, []),
  (0x800000000001000000008002001082000004800800008180893, [0, 1, 4, 7, 11, 19, 20, 27, 47, 59, 62, 85, 91, 96, 109, 123, 156, 203]),
  (0x0, []),
  (0x800009020024, [2, 5, 17, 24, 27, 47]),
  (0x8000010a0024, [2, 5, 17, 19, 24, 47]),
  (0x8000010a0024, [2, 5, 17, 19, 24, 47]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x8000000000108000109420024, [2, 5, 17, 22, 24, 27, 32, 51, 56, 99]),
  (0x20000000004000083, [0, 1, 7, 26, 65]),
  (0x100000400100280020010228, [3, 5, 9, 16, 29, 43, 45, 56, 70, 92]),
  (0x400100080020010a28, [3, 5, 9, 11, 16, 29, 43, 56, 70]),
  (0x97, [0, 1, 2, 4, 7]),
  (0x97, [0, 1, 2, 4, 7]),
  (0x8000000000000000000000008000000001000010000002100300008010101205040a3, [0, 1, 5, 7, 14, 20, 22, 29, 32, 40, 48, 59, 76, 77, 88, 93, 120, 140, 179, 275]),
  (0x0, []),
  (0x800001020824, [2, 5, 11, 17, 24, 47]),
  (0x200000000000000000000000000000000000000000000002200000040a00100000000000000440804d87, [0, 1, 2, 7, 8, 10, 11, 14, 23, 30, 34, 92, 105, 107, 114, 141, 145, 333]),
  (0x0, []),
  (0x0, [])]

private def avoidPart42 : List (ℕ × List ℕ) := [
  (0x100000021020224, [2, 5, 9, 17, 24, 29, 56]),
  (0x20000000004000083, [0, 1, 7, 26, 65]),
  (0x200000000004000483, [0, 1, 7, 10, 26, 69]),
  (0x400100080020010a28, [3, 5, 9, 11, 16, 29, 43, 56, 70]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x4000000000000000000000000000000040001800000000000001000000000000000000000020000000001021020004, [2, 17, 24, 29, 36, 77, 168, 227, 228, 246, 374]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x200100000001402004200410009d87, [0, 1, 2, 7, 8, 10, 11, 12, 15, 28, 34, 45, 50, 61, 70, 72, 104, 117]),
  (0x840101000220051008dd97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 15, 19, 28, 32, 34, 45, 49, 64, 72, 82, 87]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000001, [0, 26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2000008002000000b80110300e0cdb, [0, 1, 3, 4, 6, 7, 10, 11, 17, 18, 19, 28, 29, 36, 40, 51, 52, 53, 55, 81, 95, 117]),
  (0x0, [])]

private def avoidPart43 : List (ℕ × List ℕ) := [
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x80420, [5, 10, 19]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x401, [0, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x8000400000000000000000090000000000000001251bd97, [0, 1, 2, 4, 7, 8, 10, 11, 12, 13, 15, 16, 20, 22, 25, 28, 92, 95, 170, 187]),
  (0x800001020000001251fd87, [0, 1, 2, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 22, 25, 28, 57, 64, 87]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000004000001, [0, 26, 58]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2000000000000010020000800400070101812520ec3, [0, 1, 6, 7, 9, 10, 11, 17, 20, 22, 25, 28, 35, 36, 44, 52, 53, 54, 70, 83, 101, 112, 169]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x100408, [3, 10, 20]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x401, [0, 10])]

private def avoidPart44 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x100000000800000004200004800082008125500a7, [0, 1, 2, 5, 7, 16, 18, 20, 22, 25, 28, 35, 45, 51, 67, 70, 89, 94, 127, 160]),
  (0x200000000000210001000082008125d48a7, [0, 1, 2, 5, 7, 11, 14, 16, 18, 19, 20, 22, 25, 28, 35, 45, 51, 68, 84, 89, 137]),
  (0x600000000000000000000000000200000000000000000000020000000004040000500000, [20, 22, 42, 50, 89, 177, 285, 286]),
  (0x2, [1]),
  (0xc04040000500080, [7, 20, 22, 42, 50, 58, 59]),
  (0x600000000000000000000000000000000000000000000000020000000004040000104001, [0, 14, 20, 42, 50, 89, 285, 286]),
  (0xc00000000104081, [0, 7, 14, 20, 58, 59]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x400000000000000000000000400000000000000000000000000000100000000800000000202005800080008125600aa, [1, 3, 5, 7, 17, 18, 20, 22, 25, 28, 35, 51, 67, 68, 70, 81, 89, 127, 160, 282, 378]),
  (0x2, [1]),
  (0x2, [1]),
  (0x100000000800000004200004800082008125400af, [0, 1, 2, 3, 5, 7, 18, 20, 22, 25, 28, 35, 45, 51, 67, 70, 89, 94, 127, 160]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x100408, [3, 10, 20]),
  (0x2, [1]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x4000223, [0, 1, 5, 9, 26])]

private def avoidPart45 : List (ℕ × List ℕ) := [
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x400000000000000000000000300000000000000000000030000804002400002000080000104000010802400233, [0, 1, 4, 5, 9, 22, 25, 35, 40, 62, 68, 91, 109, 130, 133, 146, 155, 172, 173, 260, 261, 358]),
  (0x30000000020000002000081010004002000002484233, [0, 1, 4, 5, 9, 14, 19, 22, 25, 49, 62, 76, 84, 91, 109, 137, 172, 173]),
  (0x400000000000000000200000000000000000200804040008400210, [4, 9, 22, 27, 42, 50, 59, 69, 141, 214]),
  (0x40000000000001000000000000000000200000000000484811, [0, 4, 11, 14, 19, 22, 69, 144, 198]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400040000000000000000000041080646027b, [0, 1, 3, 4, 5, 6, 9, 17, 18, 22, 25, 26, 35, 40, 46, 130, 146]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x401, [0, 10]),
  (0x1000000000000000000000000000000800000008288100000a00408443d, [0, 2, 3, 4, 5, 10, 14, 19, 26, 37, 39, 60, 67, 71, 73, 79, 111, 232]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x400000000000000004040000000000000000000600000000100020000000080000c10600804000001008808008400000000b0, [4, 5, 7, 42, 47, 59, 67, 71, 80, 106, 115, 125, 126, 132, 138, 139, 159, 193, 208, 245, 246, 326, 334, 402]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x4000000000000000000080000000100800000c020040a0678, [3, 4, 5, 6, 9, 10, 17, 19, 26, 37, 46, 47, 71, 80, 115, 194]),
  (0x2, [1]),
  (0x80000000000000000200000000100208000000a0024c403e, [1, 2, 3, 4, 5, 14, 18, 19, 22, 25, 37, 39, 67, 73, 84, 121, 191])]

private def avoidPart46 : List (ℕ × List ℕ) := [
  (0x80420, [5, 10, 19]),
  (0x1000000000080000000000000000000000000008288100000a20408443c, [2, 3, 4, 5, 10, 14, 19, 26, 33, 37, 39, 60, 67, 71, 73, 79, 191, 232]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x8000000000000000000000000000001000000008000000000000101020000080000000010002082040c481e, [1, 2, 3, 4, 11, 14, 18, 19, 26, 33, 39, 45, 60, 99, 121, 128, 136, 191, 224, 347]),
  (0x800000000200000007c00080001000000406000000000000000040084400002100220000822208080a10, [4, 9, 11, 19, 27, 33, 37, 41, 47, 65, 69, 80, 85, 106, 110, 115, 126, 193, 194, 202, 228, 247, 262, 263, 264, 265, 266, 297, 335]),
  (0x1000000000000001000000000020000800000000008c22c90c0212, [1, 4, 9, 18, 19, 24, 27, 30, 31, 33, 37, 42, 43, 47, 91, 109, 152, 212]),
  (0x40040004100000000000400a6000801bb84, [2, 7, 8, 9, 11, 12, 13, 15, 16, 27, 41, 42, 45, 47, 58, 104, 110, 126, 138]),
  (0x4a0000800000000200110000800508401d, [0, 2, 3, 4, 14, 19, 24, 26, 39, 56, 60, 73, 111, 129, 131, 134]),
  (0x80000000000001030200000000100000110020a2040c481e, [1, 2, 3, 4, 11, 14, 18, 19, 26, 33, 37, 39, 45, 56, 60, 84, 121, 128, 129, 136, 191]),
  (0x4000000000000000000084000000130020200822208084201, [0, 9, 14, 19, 27, 33, 37, 41, 47, 57, 65, 76, 77, 80, 110, 115, 194]),
  (0x4000008400010400a0000809fb05, [0, 2, 8, 9, 11, 12, 13, 14, 15, 16, 19, 27, 45, 47, 58, 64, 82, 87, 110]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x1000000091a0024, [2, 5, 17, 19, 20, 24, 27, 56]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x2009020024, [2, 5, 17, 24, 27, 37]),
  (0x440000500100007021ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 20, 21, 22, 40, 52, 54, 74, 78]),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x500000000000000000000a00000400020581122205a00eb, [0, 1, 3, 5, 6, 7, 17, 19, 20, 22, 29, 33, 37, 40, 44, 51, 52, 54, 61, 78, 101, 103, 184, 186]),
  (0x10000000000000008000020000000010000000900000000000000800001001000014000180100005101a7, [0, 1, 2, 5, 7, 8, 16, 20, 22, 40, 51, 52, 70, 72, 92, 104, 127, 184, 187, 216, 253, 275, 336]),
  (0x1000000091a0024, [2, 5, 17, 19, 20, 24, 27, 56]),
  (0x1c000000004000010040000000000000800000800000000000014000000101005941a7, [0, 1, 2, 5, 7, 8, 14, 16, 19, 20, 22, 32, 40, 70, 72, 127, 151, 206, 216, 238, 274, 275, 276]),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x400000005400001, [0, 22, 24, 26, 58])]

private def avoidPart47 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bdfc, [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x480, [7, 10]),
  (0x401, [0, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x481, [0, 7, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x1000000000000000000200004000000184811, [0, 4, 11, 14, 19, 20, 50, 69, 144]),
  (0x0, []),
  (0x2000000000401008b, [0, 1, 3, 7, 16, 26, 65]),
  (0x0, []),
  (0x4017, [0, 1, 2, 4, 14])]

private def avoidPart48 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20b9fe, [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x80000000100080800c200000200f8, [3, 4, 5, 6, 7, 17, 41, 46, 47, 59, 67, 80, 115]),
  (0x800000000000000000000140000400004000408604db, [0, 1, 3, 4, 6, 7, 10, 17, 18, 23, 30, 46, 66, 86, 88, 175]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x1000000000000000000001180000000000280000000040000050100040000000808810000400010244a8, [3, 5, 7, 10, 14, 17, 24, 42, 60, 67, 71, 79, 110, 124, 132, 134, 158, 195, 197, 243, 244, 248, 332]),
  (0x81000a12, [1, 4, 9, 11, 24, 31]),
  (0x0, []),
  (0x40000040020040811fb07, [0, 1, 2, 8, 9, 11, 12, 13, 14, 15, 16, 20, 27, 34, 45, 58, 82]),
  (0x483, [0, 1, 7, 10]),
  (0x7ff8000000000000001e000000000000008000000700000000000000000100604000005000000000000000021000044085004088, [3, 7, 14, 24, 26, 31, 38, 42, 60, 65, 132, 134, 158, 165, 166, 176, 248, 249, 250, 279, 337, 338, 339, 340, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414]),
  (0x400a0008815b916, [1, 2, 4, 8, 11, 12, 13, 15, 16, 18, 20, 27, 31, 45, 47, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x100000021020224, [2, 5, 9, 17, 24, 29, 56]),
  (0x100000021020224, [2, 5, 9, 17, 24, 29, 56]),
  (0x0, []),
  (0x97, [0, 1, 2, 4, 7]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart49 : List (ℕ × List ℕ) := [
  (0x20006080220000203c1110300c0c93, [0, 1, 4, 7, 10, 11, 18, 19, 28, 29, 36, 40, 44, 50, 51, 52, 53, 61, 81, 85, 95, 101, 102, 117]),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x4004000010000000000000024040001bda4, [2, 5, 7, 8, 10, 11, 12, 13, 15, 16, 34, 42, 45, 104, 126, 138]),
  (0x80000000100000800c200000a06f8, [3, 4, 5, 6, 7, 9, 10, 17, 19, 41, 46, 47, 59, 80, 115]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x800000000000000002000000000003000000000000010060800800400070101812500e83, [0, 1, 7, 9, 10, 11, 20, 22, 25, 28, 35, 36, 44, 52, 53, 54, 70, 83, 95, 101, 102, 112, 168, 169, 217, 287]),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart50 : List (ℕ × List ℕ) := [
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x600000000000000000000000000010100000000800000000202005800080008125400a2, [1, 5, 7, 18, 20, 22, 25, 28, 35, 51, 67, 68, 70, 81, 89, 127, 160, 168, 281, 282]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x40000208000000000254001f, [0, 1, 2, 3, 4, 18, 20, 22, 25, 67, 73, 94]),
  (0x212000000082088125c48af, [0, 1, 2, 3, 5, 7, 11, 14, 18, 19, 20, 22, 25, 28, 35, 39, 45, 51, 81, 84, 89]),
  (0x2, [1]),
  (0x2, [1]),
  (0x480, [7, 10]),
  (0x401, [0, 10]),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x20000000000040081000212, [1, 4, 9, 24, 31, 42, 89]),
  (0x0, []),
  (0x0, []),
  (0x41204646027b, [0, 1, 3, 4, 5, 6, 9, 17, 18, 22, 25, 26, 30, 37, 40, 46]),
  (0x200000000000010000000004100064e027b, [0, 1, 3, 4, 5, 6, 9, 17, 18, 19, 22, 25, 26, 40, 46, 84, 137]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x40000000000000000000000000001000010004020040a0678, [3, 4, 5, 6, 9, 10, 17, 19, 26, 37, 46, 60, 80, 194]),
  (0x2, [1])]

private def avoidPart51 : List (ℕ × List ℕ) := [
  (0x100208000000a2024c403e, [1, 2, 3, 4, 5, 14, 18, 19, 22, 25, 33, 37, 39, 67, 73, 84]),
  (0x8004100024602fa, [1, 3, 4, 5, 6, 7, 9, 17, 18, 22, 25, 40, 46, 59]),
  (0x0, []),
  (0x20bdfc, [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x2, [1]),
  (0x100208000000a0025c401e, [1, 2, 3, 4, 14, 18, 19, 20, 22, 25, 37, 39, 67, 73, 84]),
  (0x0, []),
  (0x4120464e027a, [1, 3, 4, 5, 6, 9, 17, 18, 19, 22, 25, 26, 30, 37, 40, 46]),
  (0x2000000000000004100000000004000000450040006dcf, [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 30, 40, 42, 46, 74, 116, 122, 181]),
  (0x2000000000000000000000001008000000002000000001001861ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 14, 19, 20, 32, 69, 107, 116, 213]),
  (0x80000000000000000000000000000000000000000000000000000000800000200000014100000000000000001400208204084814, [2, 4, 11, 14, 19, 26, 33, 39, 45, 58, 60, 128, 134, 136, 165, 191, 415]),
  (0x400a0008815b916, [1, 2, 4, 8, 11, 12, 13, 15, 16, 18, 20, 27, 31, 45, 47, 58]),
  (0x1000000000000000000000000000000020000042028822490c4202, [1, 9, 14, 18, 19, 24, 27, 30, 33, 37, 43, 47, 49, 57, 62, 85, 212]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20b5df, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 15, 21]),
  (0x40000000000000000004569402865cf, [0, 1, 2, 3, 6, 7, 8, 10, 13, 14, 19, 21, 30, 32, 35, 37, 38, 40, 42, 46, 122]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x40000100100007861ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 40, 52, 74]),
  (0x40080000100807021ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 20, 21, 22, 31, 40, 63, 74]),
  (0x8000000000000000020000000100000000000000000004a0802a40400010112a205800a3, [0, 1, 5, 7, 19, 20, 22, 29, 33, 35, 37, 40, 44, 52, 70, 78, 81, 83, 85, 95, 101, 103, 106, 184, 217, 287]),
  (0x100000009020024, [2, 5, 17, 24, 27, 56]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x400000004000000, [26, 58]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0xc1028080400000100000800961000080eb1, [0, 4, 5, 7, 9, 10, 11, 19, 36, 41, 42, 44, 47, 59, 80, 106, 115, 123, 125, 132, 138, 139]),
  (0x840001000020040001fdb4, [2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 34, 45, 64, 82, 87]),
  (0x0, []),
  (0x0, []),
  (0x0, [])]

private def avoidPart52 : List (ℕ × List ℕ) := [
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x20000000000000000002000004000400400a, [1, 3, 14, 26, 42, 65, 141]),
  (0x200000004000000000020104040085424009, [0, 3, 14, 17, 22, 24, 26, 31, 42, 50, 56, 65, 110, 141]),
  (0x4000400, [10, 26]),
  (0x0, []),
  (0x400000000000000002000000000010204004000200001008000000225402a2, [1, 5, 7, 9, 18, 20, 22, 25, 29, 59, 68, 89, 106, 118, 125, 132, 177, 246]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x1000000000000000000000000000000100000000000000000000000000000000000800000001000020000040000000401001069ef, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 14, 20, 32, 42, 74, 97, 116, 151, 292, 416]),
  (0x4000000000004000000052140206dcf, [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 21, 30, 32, 37, 40, 42, 74, 122]),
  (0x0, []),
  (0x97, [0, 1, 2, 4, 7]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x2, [1]),
  (0x401, [0, 10]),
  (0x4000223, [0, 1, 5, 9, 26]),
  (0x400000000000000000200000000000000000024004040085424008, [3, 14, 17, 22, 24, 26, 31, 42, 50, 62, 65, 141, 214]),
  (0x80000000002000002000004000400400b, [0, 1, 3, 14, 26, 42, 65, 89, 131]),
  (0x0, []),
  (0x0, [])]

private def avoidPart53 : List (ℕ × List ℕ) := [
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x800000000000000000040000000100007069ef, [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 14, 20, 21, 22, 40, 74, 151]),
  (0x20091a0024, [2, 5, 17, 19, 20, 24, 27, 37]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x20bdfc, [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x480, [7, 10]),
  (0x0, []),
  (0x0, []),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x4a13, [0, 1, 4, 9, 11, 14]),
  (0x0, []),
  (0x0, []),
  (0x20b9fe, [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 21]),
  (0x400a0000915f907, [0, 1, 2, 8, 11, 12, 13, 14, 15, 16, 18, 20, 24, 27, 45, 47, 58]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x0, []),
  (0x0, []),
  (0x20bddf, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 21]),
  (0x0, []),
  (0x2, [1]),
  (0x2, [1]),
  (0x100208000000a0025c401e, [1, 2, 3, 4, 14, 18, 19, 20, 22, 25, 37, 39, 67, 73, 84]),
  (0x2, [1]),
  (0x0, [])]

private def avoidPart54 : List (ℕ × List ℕ) := [
  (0x4128464e027b, [0, 1, 3, 4, 5, 6, 9, 17, 18, 19, 22, 25, 26, 30, 35, 37, 40, 46]),
  (0x800000000000000000040000000100007861ef, [0, 1, 2, 3, 5, 6, 7, 8, 13, 14, 19, 20, 21, 22, 40, 74, 151])]

private def detail0 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart0.mapIdx fun i record => (optionAt (0 + i), record)
private def tablePart0 : List (ℕ × ℕ) := detail0.map fun e => (e.1, e.2.1)
private def detail1 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart1.mapIdx fun i record => (optionAt (36 + i), record)
private def tablePart1 : List (ℕ × ℕ) := detail1.map fun e => (e.1, e.2.1)
private def detail2 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart2.mapIdx fun i record => (optionAt (72 + i), record)
private def tablePart2 : List (ℕ × ℕ) := detail2.map fun e => (e.1, e.2.1)
private def detail3 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart3.mapIdx fun i record => (optionAt (108 + i), record)
private def tablePart3 : List (ℕ × ℕ) := detail3.map fun e => (e.1, e.2.1)
private def detail4 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart4.mapIdx fun i record => (optionAt (144 + i), record)
private def tablePart4 : List (ℕ × ℕ) := detail4.map fun e => (e.1, e.2.1)
private def detail5 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart5.mapIdx fun i record => (optionAt (180 + i), record)
private def tablePart5 : List (ℕ × ℕ) := detail5.map fun e => (e.1, e.2.1)
private def detail6 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart6.mapIdx fun i record => (optionAt (216 + i), record)
private def tablePart6 : List (ℕ × ℕ) := detail6.map fun e => (e.1, e.2.1)
private def detail7 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart7.mapIdx fun i record => (optionAt (252 + i), record)
private def tablePart7 : List (ℕ × ℕ) := detail7.map fun e => (e.1, e.2.1)
private def detail8 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart8.mapIdx fun i record => (optionAt (288 + i), record)
private def tablePart8 : List (ℕ × ℕ) := detail8.map fun e => (e.1, e.2.1)
private def detail9 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart9.mapIdx fun i record => (optionAt (324 + i), record)
private def tablePart9 : List (ℕ × ℕ) := detail9.map fun e => (e.1, e.2.1)
private def detail10 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart10.mapIdx fun i record => (optionAt (360 + i), record)
private def tablePart10 : List (ℕ × ℕ) := detail10.map fun e => (e.1, e.2.1)
private def detail11 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart11.mapIdx fun i record => (optionAt (396 + i), record)
private def tablePart11 : List (ℕ × ℕ) := detail11.map fun e => (e.1, e.2.1)
private def detail12 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart12.mapIdx fun i record => (optionAt (432 + i), record)
private def tablePart12 : List (ℕ × ℕ) := detail12.map fun e => (e.1, e.2.1)
private def detail13 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart13.mapIdx fun i record => (optionAt (468 + i), record)
private def tablePart13 : List (ℕ × ℕ) := detail13.map fun e => (e.1, e.2.1)
private def detail14 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart14.mapIdx fun i record => (optionAt (504 + i), record)
private def tablePart14 : List (ℕ × ℕ) := detail14.map fun e => (e.1, e.2.1)
private def detail15 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart15.mapIdx fun i record => (optionAt (540 + i), record)
private def tablePart15 : List (ℕ × ℕ) := detail15.map fun e => (e.1, e.2.1)
private def detail16 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart16.mapIdx fun i record => (optionAt (576 + i), record)
private def tablePart16 : List (ℕ × ℕ) := detail16.map fun e => (e.1, e.2.1)
private def detail17 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart17.mapIdx fun i record => (optionAt (612 + i), record)
private def tablePart17 : List (ℕ × ℕ) := detail17.map fun e => (e.1, e.2.1)
private def detail18 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart18.mapIdx fun i record => (optionAt (648 + i), record)
private def tablePart18 : List (ℕ × ℕ) := detail18.map fun e => (e.1, e.2.1)
private def detail19 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart19.mapIdx fun i record => (optionAt (684 + i), record)
private def tablePart19 : List (ℕ × ℕ) := detail19.map fun e => (e.1, e.2.1)
private def detail20 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart20.mapIdx fun i record => (optionAt (720 + i), record)
private def tablePart20 : List (ℕ × ℕ) := detail20.map fun e => (e.1, e.2.1)
private def detail21 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart21.mapIdx fun i record => (optionAt (756 + i), record)
private def tablePart21 : List (ℕ × ℕ) := detail21.map fun e => (e.1, e.2.1)
private def detail22 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart22.mapIdx fun i record => (optionAt (792 + i), record)
private def tablePart22 : List (ℕ × ℕ) := detail22.map fun e => (e.1, e.2.1)
private def detail23 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart23.mapIdx fun i record => (optionAt (828 + i), record)
private def tablePart23 : List (ℕ × ℕ) := detail23.map fun e => (e.1, e.2.1)
private def detail24 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart24.mapIdx fun i record => (optionAt (864 + i), record)
private def tablePart24 : List (ℕ × ℕ) := detail24.map fun e => (e.1, e.2.1)
private def detail25 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart25.mapIdx fun i record => (optionAt (900 + i), record)
private def tablePart25 : List (ℕ × ℕ) := detail25.map fun e => (e.1, e.2.1)
private def detail26 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart26.mapIdx fun i record => (optionAt (936 + i), record)
private def tablePart26 : List (ℕ × ℕ) := detail26.map fun e => (e.1, e.2.1)
private def detail27 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart27.mapIdx fun i record => (optionAt (972 + i), record)
private def tablePart27 : List (ℕ × ℕ) := detail27.map fun e => (e.1, e.2.1)
private def detail28 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart28.mapIdx fun i record => (optionAt (1008 + i), record)
private def tablePart28 : List (ℕ × ℕ) := detail28.map fun e => (e.1, e.2.1)
private def detail29 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart29.mapIdx fun i record => (optionAt (1044 + i), record)
private def tablePart29 : List (ℕ × ℕ) := detail29.map fun e => (e.1, e.2.1)
private def detail30 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart30.mapIdx fun i record => (optionAt (1080 + i), record)
private def tablePart30 : List (ℕ × ℕ) := detail30.map fun e => (e.1, e.2.1)
private def detail31 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart31.mapIdx fun i record => (optionAt (1116 + i), record)
private def tablePart31 : List (ℕ × ℕ) := detail31.map fun e => (e.1, e.2.1)
private def detail32 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart32.mapIdx fun i record => (optionAt (1152 + i), record)
private def tablePart32 : List (ℕ × ℕ) := detail32.map fun e => (e.1, e.2.1)
private def detail33 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart33.mapIdx fun i record => (optionAt (1188 + i), record)
private def tablePart33 : List (ℕ × ℕ) := detail33.map fun e => (e.1, e.2.1)
private def detail34 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart34.mapIdx fun i record => (optionAt (1224 + i), record)
private def tablePart34 : List (ℕ × ℕ) := detail34.map fun e => (e.1, e.2.1)
private def detail35 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart35.mapIdx fun i record => (optionAt (1260 + i), record)
private def tablePart35 : List (ℕ × ℕ) := detail35.map fun e => (e.1, e.2.1)
private def detail36 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart36.mapIdx fun i record => (optionAt (1296 + i), record)
private def tablePart36 : List (ℕ × ℕ) := detail36.map fun e => (e.1, e.2.1)
private def detail37 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart37.mapIdx fun i record => (optionAt (1332 + i), record)
private def tablePart37 : List (ℕ × ℕ) := detail37.map fun e => (e.1, e.2.1)
private def detail38 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart38.mapIdx fun i record => (optionAt (1368 + i), record)
private def tablePart38 : List (ℕ × ℕ) := detail38.map fun e => (e.1, e.2.1)
private def detail39 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart39.mapIdx fun i record => (optionAt (1404 + i), record)
private def tablePart39 : List (ℕ × ℕ) := detail39.map fun e => (e.1, e.2.1)
private def detail40 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart40.mapIdx fun i record => (optionAt (1440 + i), record)
private def tablePart40 : List (ℕ × ℕ) := detail40.map fun e => (e.1, e.2.1)
private def detail41 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart41.mapIdx fun i record => (optionAt (1476 + i), record)
private def tablePart41 : List (ℕ × ℕ) := detail41.map fun e => (e.1, e.2.1)
private def detail42 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart42.mapIdx fun i record => (optionAt (1512 + i), record)
private def tablePart42 : List (ℕ × ℕ) := detail42.map fun e => (e.1, e.2.1)
private def detail43 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart43.mapIdx fun i record => (optionAt (1548 + i), record)
private def tablePart43 : List (ℕ × ℕ) := detail43.map fun e => (e.1, e.2.1)
private def detail44 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart44.mapIdx fun i record => (optionAt (1584 + i), record)
private def tablePart44 : List (ℕ × ℕ) := detail44.map fun e => (e.1, e.2.1)
private def detail45 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart45.mapIdx fun i record => (optionAt (1620 + i), record)
private def tablePart45 : List (ℕ × ℕ) := detail45.map fun e => (e.1, e.2.1)
private def detail46 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart46.mapIdx fun i record => (optionAt (1656 + i), record)
private def tablePart46 : List (ℕ × ℕ) := detail46.map fun e => (e.1, e.2.1)
private def detail47 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart47.mapIdx fun i record => (optionAt (1692 + i), record)
private def tablePart47 : List (ℕ × ℕ) := detail47.map fun e => (e.1, e.2.1)
private def detail48 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart48.mapIdx fun i record => (optionAt (1728 + i), record)
private def tablePart48 : List (ℕ × ℕ) := detail48.map fun e => (e.1, e.2.1)
private def detail49 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart49.mapIdx fun i record => (optionAt (1764 + i), record)
private def tablePart49 : List (ℕ × ℕ) := detail49.map fun e => (e.1, e.2.1)
private def detail50 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart50.mapIdx fun i record => (optionAt (1800 + i), record)
private def tablePart50 : List (ℕ × ℕ) := detail50.map fun e => (e.1, e.2.1)
private def detail51 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart51.mapIdx fun i record => (optionAt (1836 + i), record)
private def tablePart51 : List (ℕ × ℕ) := detail51.map fun e => (e.1, e.2.1)
private def detail52 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart52.mapIdx fun i record => (optionAt (1872 + i), record)
private def tablePart52 : List (ℕ × ℕ) := detail52.map fun e => (e.1, e.2.1)
private def detail53 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart53.mapIdx fun i record => (optionAt (1908 + i), record)
private def tablePart53 : List (ℕ × ℕ) := detail53.map fun e => (e.1, e.2.1)
private def detail54 : List (ℕ × (ℕ × List ℕ)) :=
  avoidPart54.mapIdx fun i record => (optionAt (1944 + i), record)
private def tablePart54 : List (ℕ × ℕ) := detail54.map fun e => (e.1, e.2.1)

private def table : List (ℕ × ℕ) := tablePart0 ++ (tablePart1 ++ (tablePart2 ++ (tablePart3 ++ (tablePart4 ++ (tablePart5 ++ (tablePart6 ++ (tablePart7 ++ (tablePart8 ++ (tablePart9 ++ (tablePart10 ++ (tablePart11 ++ (tablePart12 ++ (tablePart13 ++ (tablePart14 ++ (tablePart15 ++ (tablePart16 ++ (tablePart17 ++ (tablePart18 ++ (tablePart19 ++ (tablePart20 ++ (tablePart21 ++ (tablePart22 ++ (tablePart23 ++ (tablePart24 ++ (tablePart25 ++ (tablePart26 ++ (tablePart27 ++ (tablePart28 ++ (tablePart29 ++ (tablePart30 ++ (tablePart31 ++ (tablePart32 ++ (tablePart33 ++ (tablePart34 ++ (tablePart35 ++ (tablePart36 ++ (tablePart37 ++ (tablePart38 ++ (tablePart39 ++ (tablePart40 ++ (tablePart41 ++ (tablePart42 ++ (tablePart43 ++ (tablePart44 ++ (tablePart45 ++ (tablePart46 ++ (tablePart47 ++ (tablePart48 ++ (tablePart49 ++ (tablePart50 ++ (tablePart51 ++ (tablePart52 ++ (tablePart53 ++ (tablePart54))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem optionsMatch : table.map Prod.fst = options := by decide +kernel
private def orderPart0 : List ℕ := [
  32, 80, 75, 16, 22, 81, 62]

private def orderPart1 : List ℕ := [
  43, 82, 63, 5, 27, 57, 64]

private def orderPart2 : List ℕ := [
  42, 44, 69, 71, 55, 26, 72]

private def orderPart3 : List ℕ := [
  65, 28, 77, 61, 68, 67, 46]

private def orderPart4 : List ℕ := [
  74, 79, 39, 6, 40, 83, 33]

private def orderPart5 : List ℕ := [
  49, 30, 45, 66, 17, 53, 13]

private def orderPart6 : List ℕ := [
  59, 56, 51, 29, 73, 23, 7]

private def orderPart7 : List ℕ := [
  34, 78, 2, 8, 21, 35, 12]

private def orderPart8 : List ℕ := [
  48, 52, 38, 18, 76, 60, 37]

private def orderPart9 : List ℕ := [
  70, 54, 58, 50, 36, 47, 11]

private def orderPart10 : List ℕ := [
  41, 9, 24, 0, 25, 31, 20]

private def orderPart11 : List ℕ := [
  1, 15, 3, 19, 4, 10, 14]

private def order : List ℕ := orderPart0 ++ (orderPart1 ++ (orderPart2 ++ (orderPart3 ++ (orderPart4 ++ (orderPart5 ++ (orderPart6 ++ (orderPart7 ++ (orderPart8 ++ (orderPart9 ++ (orderPart10 ++ (orderPart11)))))))))))
private def target : ℕ := 2 ^ requirements.length - 1

private def packPart0 : List (ℕ × ℕ) := [
  (32, 0x3221300207000001e001800effab43020c1080c10580c100069184000000100001687fffaada0400301012006020120030014006000002400002b0080203c900020000201400002000000100e200002000007cff0340c401180108018000300060c000082000243801020040100000080000800081b04800000000000000002803f1f01fc01400054010006101040003020c2040c000000000000004800000309c0c02000f02800018000088080000492220002010100000100380c04020000100021043e000020022402200287084100040000000164944a0600f0032000001200004288016058110015c00100281040001000),
  (80, 0x20000380004070000000000003800000000000000058220000a800000000000000000000000ff80000000000000000000000080f03f00021003b800000000281f700000000000000078c00ffe3f00010400000c000000f83ec00000000000008c300fe004dc001f000111300000002207e0019008300006da00001c000000000000000084060000000c300e07e0000000000001fe0f0000f800fff800002400de00000222e84000004e0b21c00000005e030c00000fc144800b8031e60c050200000000030e00c380048200380dfb00000000383f000002e38001fc000131c0f85cc3c007871c030c0338077f007df036d),
  (75, 0x200000000e0000018000003fe30000000000000000000000010000000000000001fff8060000000000000000000000000000000000004341003839ec000000000000000000000000000003816000003ffb22ebe79f00000000000000000000000000003a3071b1efff0000000000000000018802aa5fd000000000000004003803db933ce0c00000000000000000000000000000000000000000ebdebf6c6470dfdbf767fd880000000000000000000000000624000000449e3bfff00000000000021867730e4000000000003cffc00000000000001e6945e063fff5777d207800000000000007ddc0075f480007ffff8017c16),
  (16, 0x78401880037c0000ee0008004318800fffe1402100a02000218001a08018001820001883c0300000007ffffff89800c410c01880000200200000001aa0000000c1f9c40fc000001000a00000001000000000000000bfe007ff4100000b280030000000043800410001408007301e0800002214001000805a00690080000044088002002090f800007f81003fffe0000000182890088200600000020008002892004080002501e000170001dfc000000054080020400002041040000360064000220021084413f00003f8060000001c038001492518000001588000a880015840fb000003fc0400002a82097023000001c00300),
  (22, 0x1c420604007c00002f00820810c27ffca05122090911090002318041800042020c2002300310ffffffe202058042021180104230000000c0000230001a010900100000e05c00000000040100c20000000088141040fe4c100007ffe420044080a24000088000043800060000001080000100800001900030000002000543488d1124488112003fff102000000001fff4905451124004002001100400000211021c20021000200007c8000000001ff051028000201014000000838001c000000300c8a488089080fe4000541029003c0000c0012ca20280ea2a200f0000024a00000ff800003a018100409c20044081000008000),
  (81, 0x80000630000000000000000000000000000016042840600000000000000000001000000000000000000000000000000700ffc00003c003be0381003f80000000000000000003800007003ffe011800000e0f1e00000000000000000000f03ff0000600001f297c0000000001c3f80001a00831b3c0000004100000003670000000840718381e0000000000000000000001fff00000ffff0000000024340000000222e8679f18000000000000005013b007e3f00180000bbf00000006020000ef00030e70000007f3f03fe00001ff80003fc0000002e3fede00000131c0fe0000000bfbc3040fc387847ffe7e1fb9f),
  (62, 0x400005800003b00000000021928000000000000000082118051000000000000000000108f13508000000000000000000000008000c500003000020109081c57ad900000000000000100c3f0fe00fa00140000024d1649bd3b000000000000004c0ec0e000fc0000388ae2c000000120b04000100006f92a360004080000002460000000000111221129239940a000000000000001ef000005fb57f800000027fe00000000002f9f015edfaa000000000600d40500b840ff8000758c3df6030000008c000000569080007118063b4780ff800002b2000000006e8bfc000000000333ac400c5cbb0101c0578300fe01ab842)]

private def packPart1 : List (ℕ × ℕ) := [
  (43, 0x62a02080010620018308180000200070000d00800d1c2ce84048902803121d40067000100000f000000fe0000033b000067605320af0c583c61396038100322800240c010020000401008000002004cd141860020c1000802800300000c003c00008a000220000020041100080080120800094a028210004004027e3e9af33244cc11600000510300008200c0000c07c1816c005002001980404c00319328020009800220000000000080800101820a0397a3a14920a30c000080030000001daf5c808b0820060c01e122b0004080040016da216dbfeaa6000000082ca0120000418802e04201041c020144280000008000),
  (82, 0x200002000004800000001f000000000000000000001806c0000000000000000007fe0000000000000000000000000000000007ff00000003de1000000000000000000000000000000400e007ffc000011d1f7f00000000000000000000000000ffc0000006dd050000000000000001fc000001b0f0000000000007e0000000367ee3dfc000000000000000000000000000000001ffffffff0000000000002434dfff7378000000000000000000000000601c0007fc0001c4f7f00000000007fc0000effdc0000000000703f7c0000001ffffffc000000002e3fedffffff40000000000000bfdc3f80ff807f87fff801fc16),
  (63, 0x100000300005940003800a1000000000080000400d1600105300001000000000050010080000000100000002000000001e0060acd4200000019e0018f7f000000001000cc0360000007007ed4bded500243a1020000050000000000403b006ccecb68002031e36581c7e008041118009580028211c44a4e982010180400000381001480104001000000000000000300002060c45094d8c665234e8c4860109289b34329060058128d0082012004076a2a462180782c001a212384486a905104020066400000000000228d0c600612c551aa00000608440061aa64332000011040042800178d9b740058009802c9842090054),
  (5, 0x1f801403000c03c080040c7000c000280201d402000210c0018807fff2940006d033130000c002000e800a8036811406d0000000000000000112008000341894e0fc00001ffffff8008000000004000000000a00f84007fe28008500000000000081000400001600007301e0000602214014a0282521041248200009412800400015003c000027ff03f009fff81060031500012002000000000080030a0004080000601e000100f91c001fc0100580395a2e00922221000008311000020150c50008a000fe40bfd80202000020008001451280923206800000088086800f8ff8103fc8002002c080a7065000001008000),
  (27, 0x1d40408002003000810c08ce112064300a45018545000420cff1205051001c6800700310040050021203a0021203901140720000000000028000180080ffffd0000854020000000400008000000000447c0820fc00fa4881280c90015040e1c00000000004000006001e000080000020000001a000300140000002a0a18a31f1f44106003ffe0007ff292108000d523469464004000000880000400109329c0c008800200007c000f9080800205922a000200010000810400001810000010198618be03080fe02806c100870383800400069a20012daaa600f003282ca00000ff830803e05811041dc20104281040001000),
  (57, 0x4000000003e40000e8000000000080ca054000000000001821000064c0000000000000000008171066603058c0000000000000000807003180018006a0000000001ff51ff0000000000007e1f991f9fe1000000000a4c00000c113425c000000000c21c03f60455007d000007e3f600010201fc010003d68001ffba0013000000000000000040a911200000000111949156000000003f8778001d8001fee00060003f60000001fb6f90000007f8ba5400004281d1850080438f900374001fffb080a8000000002250005480710b060007f0e020000280ea2000f4e0000f6000000d6200003a02d080009520044083e0000a000),
  (64, 0x2020000004001c0000508400000000000058000000211800000003060000006d1221200000000000000200000000000000081430000381800020f8000000000201400416070f00b80f3e06a76f82001000600008100030800008800006cce026a0050b4c4058227001001001f94140000a0a03a440f100311c80400000000400015a06001000662030000c860000020000051721ac863c008b10c441000044c60206e11982309ac08022648076802663d807af80411002124006a11d3055400040aac00920034800f0e650012c5d1e94516802040000060800ee086a21a0b19803dc00dbb76c002a566d024aa511e054)]

private def packPart2 : List (ℕ × ℕ) := [
  (42, 0x62a020b00106060003801c0000200060000e00000e1c2ee8404a902803139e0007f800000000c000000f8000003fc00007f8053228b2c583c613bc0000003c281c4408010000000e00008001000004cd1418600a081000803000300000c003000000c380061000140801010080000122214015a020212004904027e3edc7b8246cc31f0000001020100820080000c070181f000d20260198042040831b8b2024089802700000000000000000101001c0b95a2a04922a61c400080010040003f8e7988cf1800040801c3203000008000015fff38092ba1f88000a8882df84000000100028402002e8a0b0067000000008000),
  (44, 0x62a030800106000100200200001000080000800000de7ce84028902800dc0180040400000000a90000085200002020000405cf7a8f38e7f7c6139402800023a80024000100200001ca80000600200413080412040208004004c008300028002c31e13c09f200010201751010098848cd4e0394a0282102c400446004102002121220c0c0840608180e041006064020080400a003c0100042e204a800004004100006010a220000001800000140000808395a2a02f347a00001088a31c000040310406308430c2043030782e039c4b80d0000003d4d05000203105400000131c09c4c4381012344060a03a8047c007e543bd),
  (69, 0x80000800003800001c310000000000004000020030e0100010000000000c2097800000000000000800000010000000001801facd0101027800040084060000000010003c0ec0000004ef000cbdd2ab2080009c00000480000000004007301c3fcb53185388049a014320000c0f7000944c81684e10080681080618101210000a032020c040000000000000000000200004003c3294d8c665d8913324044041524424d08c0058028d002201600704d819408581a82dd584185c3408c78a3cbc010800130e40000000018dd08f4207c733aa000029240140025091445d2078104000044001ba46ac0603488805367ba086c42),
  (71, 0x10000018001c00001c00600000000100004030c0000003c002000400000004600300004024000000080000001000c00e0000000080940d385401e040b000000000630200003e00000002bb0002e6c76332830000000100800800004f080738000037b6147f59427c282000846c0071f8cd563f024f8088100148a0d01c000044000200000040002800001400000000208204003c00cf813807638b3e18e00442023547e00461e0240e024003000f20d818440581ab65c18a286f0200c00a80c0040004000c00009100018d80870204073c62000c4800000016e04401690072400002c50001ba4ead100048e988609963e60fd),
  (55, 0x4001c00000c00c00000001200000000000900000002118000480142000000000000105700f3c00000004000000000000000800001000010000201000000009411fc00800d900e311ecff86b89f8200010004a0010500800c000880002a240401a01300cc5001120000bb3e002230203d040804534090e39980d120004002000830014028500021140098c00000001500002cd73ca261438080ee4d40000204d110200806423090183890038050004d82288500403818002cbb111e001bf82001c8001a2000ac0007c8e00b8203872061860381fc0181c60ec80e33805a060003e802071c1001b2018192f2455acf172f),
  (26, 0x1d40409002003a0001800cfe182060200e06000706000238cff12050c1001e0000783f1000004002000380038003c01c007800000000000000019a0080ffffd18c084002000100060000800000000044040820fffefa4084300c1001c04181000000008000100006001e0200800000200040000008358140100002a0a1c238000441070fbffe07ffff082008000c5030c9870084000600880000408109830000088802301e07c170f9000400201004c080020000000840440001b7000400019861880030bffe00804c50000039e800000069a380129a0b8800000082cb840fbff810002840000068a037007000001c00300),
  (72, 0x10000000800c000006000c000108001038c0000000000018100000000000001e200000054250000000800f01f0000000000000000807003000008000000000000020002003c00000000007900011e5f1a20800000003200877000004ff000000000801243e0088380004000a00c6f80000231e04a080008800200ae00100640cc0000000003800028c80014d07200002082000000003e470625187b01f8068d0383c16000046e0027b0027630000f240000420085800c304c3070043ec7e000f224023400000d00910f8180048703c7f83c1e925dc00000159f00700171200257d002c55fc18856efb82307ebb87ce07ff63fd)]

private def packPart3 : List (ℕ × ℕ) := [
  (65, 0x200000020004000000000060000002000081d10000000001040000000000000000780780c800000010000000207fc032000000008040000000180000d000000000000000004200000000003b62e6f898002040830001010008000380083b0800003788000080858040300000c4001f90cc0000a800538840002521d00000380049911c60704001c00000e0000000030f8c2060c400cf81380788508164046009c9c2200d8f81e0380c048003000ceb6a284201d07b6404141390f0406011814006186331024001bf40228d3c38c610055462000c566945e0611db17614200be00005ab80178c9375175f00f98f9f66e1b1ce3),
  (28, 0x1d4045c18a23304a0804203209000480045000025002050e3ff1225090000004080000e0881300002410000024400020880005000cc00000606c05f07fffffd7208a0056048221300000000000000600f8200001ff060905010080009f0144002005f0000322aa00d8fee04800248441f800006b000bf0e0040180000000000ff00400000000fff80021021140010400a00001100030000007f700000000038f2000848000001cf60010548a0422c00300107027e3f0003b08004e8c19f2000000001f000001f410000371f807d20481f9800007c000000000120e000008000007012c000838e30403c0c68000aa020e890),
  (77, 0x1040001c000000000000000000000c0001810804000800803e00000000000100000000000000000000000000000025c432006fb841112038000000800600c010020000fffe6000795b6f821041f0002001800003e000088000003fedd2a0e50f819000621011000e00873a80430e110c8000300c2884d8e0006003000e3c000040100001e00300007e000001c00000e8dc5261cc008b11cdc102430931f130202882309180c0221d804380086218418040c50c486c03120060cba80001ce001c00e000380380c00802dc3720618600020c0181e836cd11f38041180f84043e076461c182c1b21285b55d101442),
  (61, 0x1000001c00010e000000000000064b40000000000000106009022000000000000000000000000023f13a100000000000000000070040800080068f0121b0c56000a75540000000000001c61e19f1b0000000008010649b0000c93c0000000008e1240100583807d3c8ae00bb20000223004014803d07d2a0130021880000000a000000040a80002b1292398000d5734000000003e48f800187b5605e000600fc1e0000001fb400fc15ed8002dfc000044010480003803707003018c200153806801940000220690ec800017003b40701ee0000032dae000f48fabf3e000000d6133ac7e8e8c3b01d4e053c3831e01a1842),
  (68, 0x100007000001f00000002daa000000000000000000000315bc80000000000000087baad00000000000000000000000000000008543400000386c03dffff8c28000000000000000000780dfe0fffffa00052b2cc1c584000000000000000000000e3a300000ffaec3f7e40000000000318800001bdfdecf80000002a0000000000445073c639dc756620000000000000000000000000ffaacebde000000000003ffe9d6b791febbeda8000000000000000005d0000040007ffc54ca000000019e00000034b693b0000000300f0e4000000069a3de40000000000001ffeb9ffa7b1c0000000006006c0035807c0001f400181),
  (67, 0x1000000002080000000000001481470000000000000000000000000000000000000003bbaa0a7f0f3180000000000000000000000000400100000800000000000000003000000000000000003c1001ff0000111041c00001380b094000000000000042300060000100c3000018c000000100000000005fd0001a260005440000002468831b3c639c000000e30fb4c86000000000000001e07f35e800bf68000000240171227791fe8000048bfb2640000000060100050c04808012f4806af1d202ee00008cd5b6920f7480000113c812cd80ffbeffd829000000006e8a037ff7fa7b19abbdc00c5ab7fb01fd7fff00fff5abd63),
  (46, 0x62a020800106812505100b0000300028000480c004bc3ce84028902801b811c0044000000000f080000a61000022320004470f7f0b30c7abc61394028000222800240001002000010c00c004002004450c0f3c04020800e02e401a10007801ba08412800a208050201451010008858300800b4b0a82100c4004062a0b13222120660848084040810080c300c042060280c04a401001880c88004c00108708410008e500222000000084c080041083828395e2a08920e3040650800302000451351404228020820c20b0202c4294c280d004100357f15c042020001e080012100145c814585261c074001b80760006be41fd)]

private def packPart4 : List (ℕ × ℕ) := [
  (74, 0x80008000000100001dc005400000000000000000000800213a0000000001e7c000055200000000000000000000000000000008500050808000040b40607c180000000000000000004010000ffc00164e8000034336e000000000000000000000e0000f001000029633c00000000003000442a40009897c0000002a8a1da3ddb90000003dc7a28c9ee0000000000000000000000000ffaac000057fdedb3dfd8000000046ff9e7bf78000000000000000621800000085e000007bf000000019c69af73000d7e900000000cf03be000000069a3c032daebeffff57600000257d7fa00000007dbc069ff47807bfffe7e17b9f),
  (79, 0x80000040040020000000000000007c000000000004400800081000000000000000000000000000000fff0000000000000004008c3cf800080386000000002800040c000000000000060006e1a0e101000000020e0000f000003ff0000000006e2c0c1f0281000000011000ef800120061f00000801800600ee020f800000000000000080011838000c300e0000e07e00000001c188f800e780fe07e0000000c1e0000222002790004e08001b1c00001d82bf8703cfa0c070083e31e000f583f8000000030070c39f87f38707cdf87de060003fffffe002007001f3e00131c0065cc3ef8476dc07c323bc47fce07ffe3fd),
  (39, 0x2910c8011c409822816e07ff4254a059010c4000c2402087e00201240000049fffffa806552500500c08000018100000080018009000bcdf5800200c400000020102238200300c80050090090000000007c0a84699141228837046000f00043010310015f18300089a080008a0082a60020278c1184e00001001000a00119ff8005a932860418c220808840450021280200004000822000000001cb1422003e04d520004d4802600441000740048830090111180048003f3841adc5020840a2cb801f8013102412400010000f09ac025022200000039c703e0021511401d2058008040004000324488070548000512518001c02),
  (6, 0x1f800003002003c00a000e7200c810288101d481000080c4018007fff21568065003100400f002120ee0021232b0114656000000400002a0081000c900320000e00000001ffffff80080000000040004ff0040c4f85007fe290005200000000000a000003800060040000000000600800015b06021010402402000092923f0401fd4143c044037ff40010dfffa126c0154c001000000000004000001229c0002000f2080001800f980081fc05802a0395a3a009202200380c8411000020152d543e8a002fe62c07a0222008420008001450216db36a2600f0030808201200ffc38801e00200041dc20144281040009000),
  (40, 0x2910c8011c40883381260fff8354a09102084020824000b218001220000008bfffff80005525000a00880050011000c0020000010b1f03c000fc214c0004000080020082000026c000a10b8140000040063ecaa71c242248846086404a100238043a11c3f000782a2f000104a01c00b158cdf800061a800800c00000c4600007ff920220808294102840481490200c202080040024000030001f000f0000001f9612000650046a0000000a4410024520580820240008e4000820650000c02000407c001c420804188106010000c42944280c07807fc00000001e020001600002430010c5094189062f180001e98860006be41fd),
  (83, 0x400018000006000003f800000000000000000000001ff80000000000001fffc000000000000000000000000000000000000007fffffffffc0000000000000000000000000000000007fe0007fffffffe00000000000000000000000000000000fffffffff800000000000000000001fffffffe0000000000000007ffffffff000000000000000000000000000000000000000001ffffffffffffffffffff8000000000000000000000000000000000007fe00007fffff00000000000000007fffffc0000000000000007fc0000000001fffffffffffffffc0000000000000000000000000c0003ffe00007ff80000000000),
  (33, 0x3221300207000051c0001805ffa945021480815004005000054438800100300000057fffaaca280f0010a470002024c0000080000523000000004be401dc1650c0000000004c434060f00000300000400000f900ff8100812803010280001b004c0022c0000003029dc046000044001584540000006832c80410040182600000000ffe003fe86118824460a30630c8010480200000100030d9e3000000000000038c00e0e0fd11128020a400700604224002201c0027f80000007134004a11d2007c00001ffc14908534000301f740120481f9e79fc00000000000120e00c7f24a1b01813c000838e3e003e446d000aa000e810)]

private def packPart5 : List (ℕ × ℕ) := [
  (49, 0x80000000024c800103000000000000000013020203040000020004780000000000000000000000000000000046dc006e2b800f0400000220401e0017836000000401103fcf1000000065405be5b15c812030080000104000800124048000c1805fca00c2cd146e4e1f6a00ce21f07f85902be6a0197c20e3845b7c80c12104408010020600000a0000090000000000d82000003725b49fe62bb1a0d3ce44403407163208941b82283062202e008a400070480400348140e303336080f81fc7c050804110240019d00000050084003c00fc8000c6124014014b0d54534200ad04003c34000000801160300618d56e2c360cbf),
  (30, 0x1d4045c08a23f1260d14090e11204420084400c444320401fff120501120105c004000100e02508038122100384212010042030503c00009e04c000fffffffd2008a0002048020200780c000000006447c2b2c0000fe48a12a089201125045921803f000002a2e0007fea008002410f1f800203a80000fc0000086a0a11220fff440040000000007ff292308402946202844040000388088000f40010830807e0088500000000001f94c980205a8702000140008e008106064000180200041104103ff2000000690280000740038000007c100003210c0400001ffe080000000013388448c043b0140005183000601a1842),
  (45, 0x62a030a00106832407401a000038006c000cc0400c9fece8406a902803814a00012e000000000c00000118000009480001289532bcbefd87c613bc00000009280b4408010000000e90000003000000cd1c1e79060a1800f036003f0000f00331348446844218000c08090000aa0003681034010000001000800a07ebe48694363ee34a4084021808140c30020280e0101c0a080e092531980420401398852430009c521022004410004400009300105080000485000840c4d4502000060cbaa82298a551c104000104300192c02d022214bae9400088191e011ac01f7954008040004020724489382558012812518001c02),
  (66, 0x20000000200400000000000242100021c9000000000000002100000010000000000398ba8ca00000011ff70630000000000000000800000000010a0030000000000000014cc00000000000023811e60e10001000101c4013800000380d0000000008028001105545080c000180511000000000201455c0e801a0130000400000000a00e293c0001c75000e30fb400030f8c000000003e470625e380be046000600c3e01aed790003be0048bf8000cec00004400d0000c44830f8af44a6ae0014226180194473601bf74a2803018c652c8541e925dde6945e000f48faa0c15fffa7005abbdd78e8a37bf54ddfbbf831ff5a1de3),
  (17, 0x78401880003f00000f8000020300807fffe041010221000410e0084378280000000380000e08071003fffffff8004000020980004000c00f80008a045f012130001600e03fc18120710000010000000010080000001fe000004013fff708d0500002204000f0302d060c400044c1fc08400000f004d02cb84010467020180000000800c20004028fff8a0000001101ffffe800001300000d800078000032000438820e08c8001131cf0c00004d807fa8003018073a703c0220b78004e0019f24001f80110020021f0007f83718f07c0048de0600007c03fe00014112000c008000d0600001f8030c004d320844080a0020e090),
  (53, 0x8000000003740000d80000000000000186141240000000410600060f80000000000000000000000004c5a01e8d850c4c0000000000e40e380008a061f000000005ff01a3fc98000000004218e3f89879000100000011000318000000ea8d000000a624079f01c1d0f8f8004fe37f42a00207df48450786f03bfc1f100c064000000000000140000388000044d20000000182a91800f1c63e207bf03fe0e6806181fc21a00005e003fe00336700000685500601046309f1c71c1a063e0fdf8032000220004419000029806d84000083d7007812000800001581e03e001835f01cf000007680721840a023de02301c791410200),
  (13, 0xf8007010033c0000dc00404000004f01043fffe0202007e00201063e02040040002806c06c80500c000000180ffffffea218009000bc1e78040002647000020165ff032130000a850090000002000000c02040811011200318403fff00000c100134840584400080781808c0e22a000a4a10f4180001803020046a00099ff80448910860410822f80885fc400312801ffe00000322090130001c30403083e4094000000481e4204c12007000c880f8000511807c0102320412905a2004002c7801f80131024125ffc100007018c021000e00000871c703e014151140142008e0804203c000000001170500010d12408261cab)]

private def packPart6 : List (ℕ × ℕ) := [
  (59, 0x2003002c000000200000000000001c00000000004010010d12000000000000000000000000000000000000000000004004000082008000069a83690008074020083b13614000c0095890620042b0048c50600053a0000880001e5d20c11b0500439221190f66003a0269423e80020b3c533e0e0031188980002000040450014028445300001200140a00000e80001d57215220c3bd7111ccc100007b3091600806418c6001c06aa2807f007d632747ae3f8517f8c4bce8c1df71c82000c0a00a2017010805ffe683fdb47f1e908203fe0c0080c60800f1f280da06007002c605dbd7a0c2290c6ac24abaf1e3dd),
  (56, 0x40000000080400000000000000004c0001320b400000018000000040000000000000000000b1f50f600000004f831dcc0000000080900d000010000000000000040010000080000000003c077ae7079880010000100100031041b4250e4080000044380460008400813800480000022100062048000450703a03a0111f4ec800000800000109eb1000000044d3b3d4915753bb5800ce41472064703e1e17800801c3512000041fec0e003360fdba5107d04480d5d4083184938205c00fc07f8280aea000d419e65029d4fcfd0b1603d0f0983e800a80ea3fa11dce00175ff01cffea0076ba70c980e0bcfe06709f99141a200),
  (51, 0x4000000004008000000000000000012820000102a1200010400004000000000000000000000000005edf00780000001eeb9883000400000000800008012000000001080000800000000161d5da38db1000000000120042400001240b28d0700014a000a33008710010480030140c00000052102441044cc03b9a018000000cc000000292a4000a7c000928ef000000d8382a91bf8aa8fc000c0ca32dc000d62818d4080d15858216d0601f5e008a285578281406001c5c92c283016007e7c4e250a3414473c019d3e806dd40841c03f0fb4925de92401559d50eb892c15fecf3003c33fc0721043be20df63bd4a9bdf70fbf),
  (29, 0x1d4044c18a22b3ee054008f208282024060440430406802a0ff12250c1000a00082acc6080100000000100010001402a08281000bcc40800200eec7000ffffd7298a6112048381061000000000000644040a28fdff0201b432041300c45181100415f08000188a78181ee00aa22000227804000a01b1b060000002b8a08214000441020f83fefff80008200100844010c8820984000530881cb14011888100020088d691e027cc7200540488210090459002748003f8405edc5b86840c24188820880010bf01f0000450f00a39c902200028a179c088090c0000001f691ce030020000205004082c2010002c00018e00389),
  (73, 0x800000008480000010002c80040a0d800000000000000000000000400000003ee200000550500ff0f8000000000000000000000000000c01800300040000000000263900000000000000107400801c0fba80000003400008778c6c0000000000000420ec01608ec00290000a47000000100b01c4a10009000034a0005434ecddd0000000003dc7a00000014d0723fe000000000000001e07f3505fb0006f78f5c03f60000046ff9c0000276337fc000000000a104050cb00e3b800780c7eabe02ecaebc00000d7e010f80007c083807ff00ffbeffc280ea3fbfff80017c000257d7f8c55fc00b872ff8bc076ff8ff007df036d),
  (23, 0x1c420604007e00000f80024010c19ffc20451208480908058020005e0c0142014a00012acc0cffffffe0000108410009488a01281000b09f18000002e80000000867ff0169000009800e1008000000000088101041fe08107ff801c42502408282010014418400000078080880f2a200030210d4000001b01006040a05534484942428830a0f83fe100011fc0ffe00048011508a0a8c012031101c2042229085002000100211e027c4100041f800320000549002088500038080105ba0006000baa822988451bf000fc004708112f820382214bae9780788191c000a80037954e030000380207040813b2158012d00518c61f2b),
  (7, 0x1f800003800003e02200000200080000803fc0804810800400009ffffc0182840000005000a101400842f0402020000405485c000006f80418000060a0228000000083f1fffffffc0000000000043202ff02408000100000c10038200ffffe01413009f80063008074081001fffe0d4a03f4a7e42100c40045e9801026020001ffc094020444100040080400020809fc00a3ff4010065e220408001c500000001f1f0880041040008100000003f80fb97a2a7af743b0000fc88a11c0000c03105c020be2012840037f8e60b9c0380f0018603d4d05181c00000400180da060040c00017121401e2218882c2401ae547bd)]

private def packPart7 : List (ℕ × ℕ) := [
  (34, 0x3221300207000051c0013023ffa94602180081800400804800c03c00010020400183ffffaaca700c2111c0604220408020000004087f0300003007fc010ee4e0c28000200088436040c00e8020000060000203ffffc180813002004300102008080c01e03001b0007f82c36418040119001d08028007fc080290000041e4002002000ffffffc2314c65442c20c248842088800008000000007ffe204a80000400000001fffff900490602c81200440000808200c00001c4480000ff48a62c000007e104000fff691a96402000000c8408804001fffdc49050000000000001ffffa721c881181000204fe001da83c0001f4005a1),
  (78, 0x200000040400040000000000000000000fc000000c20000002102000000000000000000000000000000000003ffe00000004606832c70006022400000000201f0400010000000004440005193898c1010000000100000800003f0800f80000c8080b8082400418280101200008793201c0f80080003000d8e07383fff800000e00000000011800000c00000000e07e1c1ffc01304ec7e09c70c1e71fe020001ddf600220e0240e004003001b1839f81bcdbb9c1a3e71c4670a00300600c783ffe000fc000070c01fba7f87060c037d987f8037ffffffe2e04e01ebdff12000065c802ff66e9ce7e0f8be77e09963ee0fd),
  (2, 0xf8000e10000f940003c1181000480120001203e3ffff018413a00001828280094800000004a0a00812850010068c003fffffffb5f030002ad4154000f7f8080000000000061e020a10f0040040000001e42a1fca120c4240280424010000fffff18c10800f022270007e400100085585988002610b0000ec00000cc601017ff8e01e0bfea3210a44048928a204c200c80000003fe0038805a800e0000005f9270000210f9580000010e00900240a00007a0300000c00408202130000020004c7d001c5f03e4198d16000000406940280f05807fe12401401c0201cd20000ec30011c309400100031e0001618d4002cb60dbf),
  (8, 0x1f800003004003c012010c1200480008803fc480301081c400001ffff811d8844000104600f081180a61005822320104470a1d030000f98018000fc08022000000000001fffffffb80c0000000042000ff044080f8500000490011200ffffe11432000780007000744001000800e98080014a060210fc400402c00113622f001ffc49402044417ff40090c000a0a280044a7ff0018805c000c00000070807000001f0080001001f98088000088002fb97e2a009602200021c8011020004d13515fe22be2012ac02b020244a960280f064160355f15c05c0001f0e0800da000043e80058120001f4000990f2004aae55bf),
  (21, 0x1c420604007c00000f00028014c1fffca041320a08190a0000200059800142038e0003b83f03ffffffe20005804b801dc11c03b80000008000000001980000001c1e00e048000001000e0000000000000088101040fe08107ff7ffe42006408282000000c0000000000608007010800001002000000008302006020005434cc5982468831b0fbffe10201003fffffff49051539b008c0020011004200002138b0024001002701e07c000001df81ff01005c0800204040020008000018000600202e8a6988cd1bffe403fd47001003800388015bef38080aa1f88000a88025f840fbff8003fe8400002e8a0b7067000001c08300),
  (35, 0x3221300207000011c0010817ffa947021c0081c00480c03004c01c000000302001dcffffaaca4e0a30913850612078c0320100060b1f03000029c01c0006c080820000200000426020a0080020000060000078ffffc180813803084380103208448a11c02000a000030201441004001d10cc0800a020780800800000c460003002fff1fffffc2214c45040e30b2448230e88204084000030001f800480000070807c00001fff900010000c88980244a8682820100008e404100000f000602000407e1043ff03e611af5422000070c850080407807fd46905c0400001fe00000fe20015ab89458c02371f4001f98f0006e1a1de3),
  (12, 0xf8007010003cc0001c3020400000400103ffffe000204a6000210001e4044400034004000030840900c0a012fffffffe000000c0608408275407e0010824644180000000abff004840c6800002000000d223408210102002004080002ffff8180431a01409d0007c80c2300800097ff8dd4603f807840002100005f1847ff800491f1040410942028d06004442a2400001fffffc02c00007e2620028001fe009c0001fe10804048060302120050003fff8004c007a794194000f048a03c000000007e221fc59c40029007d8c2010809000001f800800001fe1091054001ff01cf288005280700140e02a1e00301c011410200)]

private def packPart8 : List (ℕ × ℕ) := [
  (48, 0x8000008800006000000000000000000000148360100000004084286000000000000000000000000000000000015566d76a4c01000278000000006900000000108280f0147af16cf60d3cd79ba83202a1040000c40002800000cd20000000c902087888256001a0e00f015507f481870a6611f60641887b85f00000016b80001495b0300000076a028000ed7a00000375f401e6c20e06e3463dc4240a9001ff23096819c03184ff820317480007a8285c0302d4042b2102a059118182015605624aac00da003efb8202050600008043451686383406e1cae43dc086a30f4fbdfc3fdf802002c0daa7fed2ed2e718e000),
  (52, 0x8000040000000400000000000c8100000100000000000000000838000000000000000000000075b0ee780000000000000000040000000080000000000000000400280901f971a306010617416192000000000c400500410390078000700008202024b08904004a4000c0015c2a600022b410546438d0fc265080000000000000e001440004532b140098d119a1b6f800003f94c4dce0423880f182400600072610e00819818c9c1838ef880da80079b837b6207c3e20faac84f11fffe4f03d815800322237ac07beff60d87e03f8fe650403fdf37f01c940da0ec900da06d663e801ff230401ff6389d6fa7b5aeff7bf),
  (38, 0x2910c80118000010000013ffc254a0d103084020820020c83800132000000cdfffffc0045525008c090800e01210008000000001c87f000007fc010000040404c18000000028224008c1cc010000004000feeac4923432688640c4c048300028182c01c00000f8000100433400140991481c0000fe00000802c0000441e07fffffdb1330c0c39c5228c94e14d0622e40208004002002000007ff000000001fff9fd00006010c6e0080203a20200540000808206000001c001c0001048a43c000007c07fe63084d5c810f01000ce039c4b80c001fffc000001fff0b105400000257d298c45381010344f82a07a8387c007e543bd),
  (18, 0x78401880023d00002e800400031880ffffe1400502a0005c00a001e300380014200290acc6c80500407ffffff81000848aa19081000bc1e58000002ec00000208672b420000080b850a100000010000010000000101fe007ff4103fff3284070001000442830010100c0808800000c0020010210144000190078060000184008400a00a280f8020fff891fc0fff10801fff80880ba80805000004a042100085600000008691e0004c700041fcc880f880559182780003c3c00e885806006e2c4a21fa1194433f21ffc00060f018c1e03a0e14924979c703f11c140b800c115ce030420380007200013f2458012d02118e61fab),
  (76, 0x2000000c00000400000000000000000000000ff8084000000028000000000000000000000000000000000000000007fffd324220a585461000030100000000140001002000000310000b422d501f00007c00000400000000004000f003ff34a8062c72040001016101000f080169833e86003000028098063fee6007ff060ee01fc000010000000000000000e0001c1ffc0f6b27399a234e8cdbf81fa0304cbc507a0048028d00020120130439f8ae7d839fd00871c454300831860cbbfe07fc0ffdc00000001fba0f87460dc37255ffffc618fc1ffe409accdffff51040041c402ff6669ff8e3f89ffab67ba08ec42),
  (60, 0x4000000c00100c00000000000000000e574000000200002180204000000000000000000000000000000003bf43d200000000009400000000600108367f41c1ad0a00020400000006800482190762402100001010260008000c9309df5000003836108000422c81c6ba82c8002690f15040280b84568f0035219290a1d800499400000109ea038fa7280000000d5734e9e74c00cf8ec2a0638b41e50da009ca3dc9c000041fc3f1f14007002dfbf6e0420400fb61c8546c6c05bf801d81418069a3313419e606806cdd8c3710b807706269800832daebe11db177ebcb901cffe933803edc957961ff3651f39f6715b1a42),
  (37, 0x2910c8011c409833005a1bffe054a0c103804030020030026902138400000c1ffffff800552500ff000800f0001000c00000180005230cc0f90421ec40b40607c0026082003c3ec00ff000010000004007dee2e0803030608700c000400007001c0022c5f00f0122fa204200a44c00718055f80f1e4f0088040100008261fff9ffc9811c2003587820c1e010c07038000080000000300030d9e307f7000323efdbcb20008c844d1180206230305e0420c00121c00027fbf02e3b080400c608b2007dffe310020c70810c0003700800020401f9e79fc7c03fe7e11c012000000a461700811c00080023e4d00446d080000000000)]

private def packPart9 : List (ℕ × ℕ) := [
  (70, 0x108000000000240ba0004200000000000024000000000000000000cfeb5fa80001101000000000000001000000000000000810041000020080004000000000080000030c00ff1f81900006a49071202e7000000688000c600008800001c3e0251b12b00296200230024006071f217ebcb1e17c00007014288c8101b796bd0013cc0005c000001ee00d0003fe0000004000033721ac8633bd70ee0236adc53b3071d040f9823097a34027fc804d80179c1842afbf3ae3b8ec431c60abebd57dd636002407e000f800ff0088027c733e94516bfdf37e6e39f65711d200a1787f8c05fc03a462ec7dc0f66d7db55d101442),
  (54, 0x200000008000800000000000004800001000008190b0000010000040000000000000000007baf03e000000040000001de63b830800001000010000001090000004001030000000000016842c4bc125008000040a00004240a81c000464082a2418818084400e00060008004f216000100849c02101392480246121d524005dd0408801b2a33d9000000928ef0ed74800153bb5acc95283910d94a3322f00f1021b230007159a7828d0601f217720507d4c02081d500058aa11033c0006183beec06bc0cd5bcda0d3ed4fc8d037e0038f255beffea24e81fbdaa0a89237ff6cf3fb9c33ffa71c183fab9ff67fdc97bdd7af2f),
  (58, 0x4000002810000c0000000000000000000007572000000a800250000000000000000000000000000000000000003fe87a1200010000000004007000fdc0800018015604800000008001344212aa0440002ca121c2000000000041df51e5d2c413102001048a603016020a122000a04804020a1394816830101ab820023d810440072a33d8a7c76a000000000d4000e9e74dd494d73888d89104d9e813928a4ca8d0b159a7a162f90205a02507f6e7c62440f821d85a5c5c13978c1c751d9c01ae4034bcdb90006cdddc6f39db4771aa69a3e910d80bedaa6432dfeb9ecf3fba30003edd9d786cf837107ec985de903dd),
  (50, 0x1000000400000040000000000000002883200000000000000008060440000000000000000000000000000edb36b600000000000000005000000008000000009401a000011edf50f2a208828c8e6020014000000120000840390085200c18041522055058410490160043a360000e9a05f0180041446f303a78380c1b780040011c401008004007a7404001b3da1b6e0375f773bd8be064585830f8c36008418e402d0084781b07f1b001fd80dc07af1dcc7f001e322513a1ce711e007e7d03dd6720ae40e77ae9fb82720d8623c08f8a450037df37e6f57d2170f4a6a9bc8fee3ef69f802800d7dca69f5fbbccb2ef4bf),
  (36, 0x3221300207000041c0002007ffab47021c0081c00500c00007d5ac0001003000003fffffaaca7f000011ff0000207f000001e000000000000003fffc014878f80000000010c0410070000001fff000000001ffffffc1c081380301038000380060000000000007ffffc09480088110060400000001fff746481825110000000000fffffffffc2380c70600e30f80c0030f0020600040000000000000000000007ffffffffff9900618408481c00000c30202001c404000000ffffff04008114100000003fffff0810e30200003ffc01000800000000000000003fffffffffffc88280122201003fdc0001ff800007fff801fc16),
  (47, 0x62a030a001060400020012000010004800088000089f7ce8406a9028029fe0000784000000008e00000c1c00003c0c000781e77abcbaf7c7c613bc0000003d281244080100000009e07e200f000004991814530e0a1a004004802c2000a00221f1c5cf0e4e00011c081901304c806bce77b955a020213044c8ce25535e05c0367aa2d8c0840218281c0410020700a0421418300bfff0055314210002120c24340016214822004412100000019200011079da2b07ffb3218003ab35110208a6618610efc9410c40031127c3f0f1a4300bff965c2184201412e3fede0014600180e24442002bf9c3900fca07807ffe0a5fe1e),
  (11, 0xf8007000013c40005c1000600000470183ffffe020300021062180336604000001780000e0a0f5003884a0000ffffffe20980004200800c10003e005f816574004000e007c0f124f5000000000000000c0a140801011200300413fff07fffc18000000000003029c805e00400c00000c10000018480048743000603201fff800498f1c20010968fa85a0004451b01ffffe03fffd300000c1e00470000303e00bc900c0ec8004139c26e03060dc07f807fb01cc73841a3024136104400e00724001ffe310fe18e1f0287f82718f0602008d98678007c03fe7e11c032000c7f80c1f0600341f802880e4d0e486508088020e090)]

private def packPart10 : List (ℕ × ℕ) := [
  (41, 0x2910c80118001000001003ffc254a0d10308402082002081f802032400000c9ffffff004552500e00e0800801c1000000c001001e000003ffffc01804020000701004200002038000e01e07f2008000001feeac49334326a8640c4804c200020102100000ffff9005128001804304cc06a0007fffe4400001041488e000fffffffdb9338e0c39c6228898c14d0423700200204003022000000000000ffffffffdfd8000629086e01441252200051820000100fe00100000ffe0003a335010208a001ffff730a496c000b01000cf0f1a4300a000000003ffffffffff5760000600584e244420027d9c003ff4a0003fffe0a57e1e),
  (9, 0x1f800403800403c00000006000800020003fd0000010000001c89ffffea0000680000300008244000c04fc0034054006816000002006f8000000000000341810e1fe03f1fffffff87e2008000004300000020800038007feb000ac0007fffe00418f5afc00011000137533e4fffe0667b9f4a020212075cbdde81e1a07400040001080000000200003f001fff00043fe1033ff721000431001b11cde1800040000204800000002063c06fff807f907fffa2f7afbbf7100012b04ff1fffbc41841c0a880000403f917fce60319ff7fbe9041421a4e01c1c60800e000420000003c47fe07db97e802280668024aa0b5e25c),
  (24, 0x1c420604007e00000f0002001001fffc80413008081808018000005fcc010203e0000380000fffffffe400040c4c001c0dc00380200000bf10000000000000001c7ffff18a00800c0008207e201800000088101041020813fffffff02406008202014004cfe608000000080bfff04400230037f840000000303ffe8a054f4e05c024688218000000102011fffffffff080431218120801e005110421fffa120c0024001020400000041207ffffffd20001100e800d050cbfc08002a035fffffea26086108cc100004fff90204110c03fff82ff965c00bf201410006e8a001460000003ffffc02c58bf9301c87f8300fe01ebc62),
  (0, 0xf8000e10020f900103c01a00004801283c130003fffe009443a8007e4280000055000008028af0038a4f0000024c001fffffffd220000a10443e401f07f55c000400c03fc7e106af0000000000000001ec2a0fca120c4240281024047fff000012080000c0322f860c0e0044c1f058441800e0649328a40800407b2606001ff8f0e143fea3158a2c560928670e81fe48003fffc000020198203460003200f938920a0c8f9590390a4e6007016072007f8205c0387d0002a21503048000182007c07e21ffc1cd0853c7f8201874600008051e79fc6003c07e108122c00c7f24e1f05813c1f802083e0d3e4c6d0802a000e800),
  (25, 0x1c420604007e00000f80000000c3fffca0013200091900000231801fcc01400000200001ff0fffffffe60300004f830001de60000000000000023003f8000808007ffff1f300800d90000001dff800000001040000fc4001fffffff400064002a0000000000004fc00ff1083fff310020000000001900ff6483fff100000000000000000003ffffe010201fffffffff4110143a002c0000000000000000000007c03fe000007ffffc80007ffffffe041060400034c4000000f7f800fc0ffffff0000000000003ffe0fffc0400208381fff800000000000000003ff8001fc0003fffff9ffffd003873c001c0778007f007df036d),
  (31, 0x1d40418102007880000400fe190064000e4001074000043ffff12250d000003c0001fff08f0000023f000003bf00003fe000000000000003c003ffffffffffd5800871420003b00000011ff000000001f80000fffffe4805010c8001d801e00000000000070000fffffe428310060400000001e00fffffe825110000000000fff000003fffffffffff210381400d1700e1e001c0000000000000000000007ffc00000007fffffffff900c48020c306060013f04000000f80000fff08114100000003ff003ffff610604003f03ff000800000000000000003fffffe000003ffffff22201003fbc0001fc780007ffe7e1fb9f),
  (20, 0x78401880007e00008e0000000318807fffe1400102a0000011c00187f83800000000001fcef8100007fffffff8d850001eea000000000000000080387401018007f800ffffc801f900000011ff00000000180000003fe01fff4013ffff28807000000000000028380c0d483fa8fff820400000000080f4fc83e25ff0000000000000000003f8081fffa01ffffff001fffff82a003c0000000000000000000000383c1e00007fe023ff087fffc803ffe04060002ffc000000cf0700c7efff141f000000000003f01ffffffc0038707dff8fc0000000000000003007001f3e003fff807ffffff8076fc000327f8007ce07ffe3fd)]

private def packPart11 : List (ℕ × ℕ) := [
  (1, 0xf8000e00000f800003c21800004801203c1203e3fffe818400a00007c284c0083c0000000708c0101c0e002f0408001fffffffa7a010007f40714000000e4c080000000036fe048c1488000040000001e4280fea120c0240280c24037ffffffff01c11801f0001b000014001000f9488c4c01860630000040000079e07007ff810ff0bfea3350a6c54a928c60ac400881fffffffe801001dac0002000185f9280001ed1f9580480603e0120054003ffffa06c0078314598000d30820040000c7d07fe40fffcd9892e007d8c6079c0380f001fffe904011ffd0a0010001ffecf3298c01380710140fe281f203c4801de507bd),
  (15, 0xf8007000033cc0009c2000000000070003ffffe0200000000620067fe6000000030001c0ecb100007cc50000fffffffee2a00000000000000007e265f830780065ff0fa3c3ff1ed00000011ff0000000018300000001018008013fff0ffffc00000000000003427cf8bc83cfef107ffc000000004f87ce7839fdf1f000000000000e0000304181fb0601fc0481801fffffffffff400000000000000000000062023ddfe007e1e63c4e87c147803ffbfffe000dfbf800000bec6f0a40f81fc1c000000000fc1081ffe07ff80387061c07fc0000000000000002e04e01ebdff3e82807ffa03ff26ebc0000f8f800609963ee0fd),
  (3, 0xf8000e00020f800103c00800000800203c0203e3fffe01800020047fc080c20005000000000a0027c008004f4000005fffffffa480020a7c40180002000050000401d83ffbff40a01607e201c0000001e428002202043840080904067fff7ffffc1410e2e7900412000130f3e5ff8688447bfc60000000079f896381e7207ff81001080021040208108108040251fe003fffffffe94d0044110018cdbf81f9288000229004801000253a205f13707ffffcee003f82d997a00038315ff9e7dbc0107fe40000848000a7ffdcc60319ff77baa0000211cfc1ffdaa64320000000504a27c423ffd997c00f8021802c9840ad025c),
  (19, 0x78401880027f00004f0000000018007fffe1000102800014002001e7f830001e0003180000f0060067fffffff8c000c0dc011802000303ef8000080682000030c7e524ffffc981c0608207e200900000100000001080003fff0003ffff20006000180004f1f0d00503c080bfd2fffc0220237bf41440000303fc9fe001f8600c000a00a28000020000091fffffe111fffff020812283e4004011021fe07e20c600c000028400001400247fff850bffc01104d800f800c3fa30002a301ffe209f221fa11944300200fffffa00010c03ff87e1e925c003ffff410f48faa001460000461ffffffae883f93d4c87b83831e01e1c62),
  (4, 0xf8000e10020f840003c01000004001003c1003e3fffe00045380047fc20000017800100807b00007ded0000f46d0001fffffff80000000001461401cf7ff80000001d83ffcff4700000011ff8000000018000fc810085a00201120047fff7ffff0000000002049ac1d7e30b8f1f7e04000000004e374e4eb9bd1738000000000e0fe03ff86381870600820e80c01fed01fffffffe0000000000000000000061724cbcd0ff105e12cd85a3c5e03787ffff801dc3f8000005dc5c3448ff9f7db80000001ffff0810c307ff8038f461fc7f20000000000000002509bccdffffd9868053e603ff266bc0003f89800367ba08ec42),
  (10, 0x1f800403804803e002000e7200c80028803fd480000091c401c89fffe0003a80013313570000475b0000fedb0001556000000000000003a419120fe8a8001880e1fe83f1fffffff8011ff00000000106ff0042c0f9d007fe39008d2007fffe0000000000396286b7837e83f07ff60000000117cf464f39e399c800000000f001ffc0347e814507ff43f981fffa1b01ff6003fe000000000000000000007c73b31f1f069f9c3b49ffbd86fff8c7fe078001c47800000eff8ec471ee1fffb8000003e003e0ff0a3fe0780008803fc7f200000000000000039f6df11f380e9faff9e27ff072463c001c1f60005b55d101442),
  (14, 0xf8007010023c80001c0000400000470103ffffe0202003600001067ce6040460007004000c00e00e7c00801cfffffffec01000e000943af7440000000000070161ff0f8223fe1c0e00e07e200a000000d0204083101023820840bfff2ffffc100131840f8ec8000000001b87ec4c7ffacc57f9f80000000001fdeff013fff84049911860410862008985fc4042331ffffffffffe22cf8000030001c1e71fe409c8000009080401401057e00751bffbfff84bc00bfb658f740000a135f11f89e001ffe3310249640fc97ffd8c30d0bc177e62000c003ffffff11db1760000000484e1ffc23ffc917d13ff0279839f6601f1e62)]

private def packs : List (ℕ × ℕ) := packPart0 ++ (packPart1 ++ (packPart2 ++ (packPart3 ++ (packPart4 ++ (packPart5 ++ (packPart6 ++ (packPart7 ++ (packPart8 ++ (packPart9 ++ (packPart10 ++ (packPart11)))))))))))
private def seed : ℕ := 4569443901766555902714246
private theorem seedIn : seed ∈ options := by decide +kernel


private def oneBad : List ℕ := [
  0x800000000004000000, 0x2000004000000, 0xa00002000000000000, 0x2a000000000000, 0x1200008000000000000, 0x20010000000000, 0x100010000000000, 0x20000040000000000, 0x2040000000000,
  0x800000080000000000, 0x840800000000000000000, 0x800000000000200000, 0x2000000200000, 0x800000000000400000, 0x2800100000000000000, 0x8000000000010000, 0x200000000000010000, 0x200004000000000,
  0x2000004000000000, 0x2000000400000, 0x200000000000400000, 0x810200000000000000000, 0x1800020000000000000, 0x800000000000000020, 0x20000000000000020, 0x20000040000000, 0x100000040000000,
  0x1000000800000, 0x10000000000800000, 0x10000002400000000000, 0x1200000000000, 0x10000200000000000, 0x200000000008000000, 0x200000000004000000, 0x8200000080, 0x248000000020,
  0x28002000000000000, 0x400000000000014000000, 0x100000000010000020, 0x100000008000000020, 0x400000000008000000020, 0x100000000020000020, 0x100000008004000000, 0x80000010000000, 0x80000200000000,
  0x400100000000010000000, 0x400000000000030000000, 0x20000002400000000100, 0x2000000000020, 0x20000000000200000000, 0x80000000200000100, 0x80000400200000000, 0x200000000000000040, 0x1008000000000,
  0x20000000000040, 0x1000000000000000040, 0x2000008000000, 0x10000000000002000, 0x80000040000080, 0x40020080, 0x800000008200002000, 0x800200010000000, 0x110000000010000000,
  0x2018000000000, 0x2400050000000, 0x20000000000100, 0x100000000000100, 0x80000400010000000, 0x20000400050000000, 0x100400000000000, 0xa0100000000000000, 0x20080000000000,
  0x20400000000000, 0x60020000000000000, 0x80020000200000040000, 0x800000000000010000, 0x20000000000010000, 0x50000002000000000000, 0x8000000000040, 0x800000040000000000, 0x4000400010000000,
  0x184000000000000000, 0x180000000010000000, 0x1000000010000001000, 0x200010000000000, 0x200000000001000, 0x2080000000000, 0x1040000008000000000, 0x8000008000000000, 0x48008000000000000,
  0x800000000008000000, 0x80000100200000000, 0x10000008000000000, 0x20000400002000, 0x800000008400002000, 0x800000008000002080, 0x20000000002080, 0x1000000008000000080, 0x1000000008400000000,
  0x1000008008000000000, 0x20000000000010000000, 0x20000000040000002000, 0x40014002000, 0x200000040000000000, 0x200000000000000020, 0x20000000100020000000, 0x80000000030000000, 0x80000000014000000,
  0x80000008004000000, 0x80108004000000, 0x80000100010000000, 0x800000400050000000, 0x400800000008050000000, 0x400800000008000002000, 0x20000000004000000, 0x20000800000000, 0x100000800000000,
  0x100100010000000, 0x10000000410000000, 0x80000000410000000, 0x90080000000000000, 0x1000020000000, 0x10000000020000000, 0x4800000000040000000, 0x20000500040000000, 0x800000500040000000,
  0x400000008100400000000, 0x8000040000000000, 0x40000000010000000020, 0x220000210000000000, 0x40020000200000000000, 0x40000000200000000020, 0x100000200002000, 0x2600000000000, 0x2000000000040,
  0x801000000100000000000, 0x80000000440000000, 0x100000200000000020, 0x8000000000000020, 0x8000200000000000, 0x200010000020, 0x248000000040, 0x220000010000000004, 0x40000020100000000000,
  0x20000000000004, 0x80000000004002000, 0x80100004002000, 0x120000000020000, 0x2000000000040020000, 0x20000000400000800000, 0x420010000000000000000, 0x20000008000000200, 0x401000000000200,
  0x4000000040020000, 0x100000000020080, 0x4000000000000080, 0x400020000000010000040, 0x2000000010000040, 0x440020000000000000000, 0x4408010000000000, 0x401000000100400000000, 0x1000000002000,
  0x18200002000, 0x800000000000000040, 0x200000010000040000, 0x20020000000040000, 0x80000000200000080, 0x20020000400000000, 0x420000020, 0x20000000020004000, 0x400004020,
  0x20000000040400000020, 0x10000000014000000, 0x20100000200000000, 0x20000018000000000, 0x20180008000000000, 0x6004000000000000000, 0x100000024000040, 0x10024000040, 0x800000000000014000000,
  0x800000000000024000040, 0x214000040, 0x200200000040, 0x8024000040, 0x800000000200000000040, 0x100002200040000000, 0x100000000000004, 0x180000000002000, 0x200402000,
  0x402100, 0x200400100, 0x200002100, 0x8000000000040000, 0x800200000200000000000, 0x200000000800040, 0x10000800040, 0x10014000020, 0x80010000000020,
  0x400000000200000000020, 0x400000800008010000000, 0x80018000000000, 0x20000008000000, 0x1000000020004, 0x100100000020000, 0x60000000000000002000, 0x48014000000, 0x20000000048000000000,
  0x40020000000200000000, 0x60020000008000000000, 0x400800000400800000000, 0x8008000040000200, 0x800000000010000020000, 0x2080000008000000000, 0x808000000800000004, 0x1000000000008000000, 0x80000048000000000,
  0x2000000440000000000, 0x80000440000000000, 0x80000010000020000, 0x2200000010000000, 0x42000000020000000, 0x208000000800000, 0x8000030800000, 0x40200000000800000, 0x2008000020000000,
  0x40000000030800000, 0x2000100000000000, 0x1000000080000000000, 0x1000000100040000000, 0x5002000000000000000, 0x8000000004000000, 0x202000000020040000, 0x142000000000000000, 0x2000000400000000,
  0x1000000100600000000, 0x804000000100000000000, 0x4000000100600000000, 0x800000000000028000040, 0x200000080000000000, 0x4000000280000000040, 0x4200000000020000000, 0x4000100000000000, 0x881000000000000000000,
  0x200100000000000, 0x8000000000800000, 0x20000110200020000, 0x80600000000000, 0x200200000080, 0x800000400a00000000, 0x3000000000000020000, 0x800800000400000000000, 0x10008000000200000000,
  0x20000400200000000, 0x100180000000000, 0x190004000000, 0x800000000000600020000, 0x801000000000000020000, 0x40000020000000020000, 0x440020000, 0x1000000000440000000, 0x20000000200400000,
  0x80008000400000, 0x2000000008200000000, 0x800000000008200000000, 0x40200000200000000, 0x40000100200000000, 0x100100200000000, 0x908000500000000004, 0x48000000000000004, 0x60100100000000000,
  0x80000000000002020, 0x8000000002020, 0x10000002020, 0x8000000000002000, 0x100000300000000000, 0x100008200040000000, 0x100240000000040, 0x250000000040, 0x200008010000000000,
  0x800001000000000104, 0x800000000060000004, 0x100000000004002000, 0x80800000010002000, 0x800008004000000, 0x400000800000004000020, 0x20020008000000080, 0x40000000040000080, 0x200a0108000000000,
  0xa0020100000000000, 0x20800000008000002000, 0x80000000000600000000, 0x300440000000, 0xa0000000000000000040, 0x80000000100040000000, 0x80000300000000000, 0x80080000000240000000, 0x180000000040000000,
  0x1000000400050000000, 0x80300000000000, 0x4000000400000000, 0x400000000000410000000, 0x400000000100440000000, 0x800008008010200000000, 0x50000001000, 0x80000000010000001000, 0x20000000018000040,
  0x20000100000000802000, 0x20000000018000002000, 0x80100000000002000, 0x80000018000000000, 0x410008000000000000000, 0x20000280000000000, 0x200000000000080, 0x200010000080, 0x10000000000040000,
  0x100204000000, 0x80000400000020, 0x100610000000, 0x8000000020000000, 0x220000080, 0x200000200030000000, 0x8018000000000, 0x8008000400000000, 0x800000000000024000020,
  0x1000000000000400000, 0x800000000100000400000, 0x200400000000000, 0xa0000000008000400000, 0xa0000000000400000, 0x20000000000000020000, 0x800200000000000820000, 0x820200000000000800000, 0x20100000000800000,
  0x200002010000000000, 0x200000010000800000, 0x800200000000200002000, 0x200000010000002000, 0x200000300020000000, 0x8000440000000, 0x21000000008040002000, 0x220000020, 0x1080000108000000000,
  0x2200000000000800000, 0x2000000100000020000, 0x22000000100000000080, 0x200000040000000, 0x120000000040000000, 0x80000000020000, 0x208200200000000, 0x4200208000010000000, 0x2202808000200000000,
  0x2002a00008000000000, 0x4200a08000200000000, 0x6000000000010000000, 0x880000040000000, 0x800008200000000, 0x800200200000000, 0x20000020000000042000, 0x21000000008000040000, 0x100000010001000,
  0x88008010000000000, 0x8002000800000000, 0x400010400000, 0x490000400000, 0x8014400000, 0x200400004000000000, 0x20000000000c000000200, 0x404000000010010002000, 0x400000000400000002000,
  0x800000000100000010000, 0x800000000400000010000, 0x100200010000, 0x400200010000, 0x880000000000000010000, 0x80000000000200010000, 0x40000000000040010000, 0x20100010000020, 0xc0000000000000010000,
  0x22008000000080, 0x400000820000, 0x22000000008000800000, 0x2000000400000020000, 0x820080, 0x22000000400000000080, 0x22000000800080, 0x2000400010000000, 0x804000000000010000000,
  0x20000000440000000, 0x20200000208000000, 0x5000200000220000000, 0x220000040, 0x8000000400000, 0x80000000402000, 0x400000008000000022000, 0x204002000, 0x8000008000000,
  0x100000040010000000, 0x100000048000000000, 0x4000000140000000000, 0x84000000004000000, 0x50014000000, 0x150004000000, 0x4000010004000000, 0x20100200010000000, 0x80200000000010000,
  0x450000010000, 0x200800000400040000000, 0xa04000000000000000000, 0x800000220000000, 0x28020040, 0x10028000040, 0x20000024000020, 0x80000060000000, 0x400100000100000000000,
  0x8300000000000, 0x4000400000020000, 0x4000010000020000, 0x400000000010000022000, 0x8200000020000, 0x200400020000, 0x9000000020000, 0x100012000000, 0x40000008000000020,
  0x80000000108004000040, 0x40000000000000060, 0x8200000040, 0x1000000100200000020, 0x820000000008000000000, 0x800000000000404020000, 0x820000000000000000040, 0x8404000000, 0x10001020,
  0x10000001020, 0xc0000000000000001000, 0x40000000000010001000, 0x800020000008010001000, 0x2500040000000, 0x10000820000, 0x200100200000022000, 0x40000000000012000, 0x400000012000,
  0x102000000800000, 0x40200000200000002000, 0x288000000002000, 0x8200000020, 0x80000000018000000080, 0x100000000200000080, 0x2000000000000080, 0x8004000080, 0x10000000004000080,
  0x40001000200020000, 0x8001000200000000, 0x4800020000000000080, 0x400040000000000020000, 0xc0000000000020000, 0xc0200000000000000, 0x20000800100000000000, 0x8000000200400000, 0x100000200000080,
  0x200001002000000000, 0x8002010400020000, 0x400000000012000020000, 0x3010000020000, 0x10000000400020000, 0x400200002000, 0x20000000400000002000, 0x40020000000002000, 0x20040000408000000000,
  0x40000400200000000, 0x100100000000802000, 0x1020000008040000000, 0x1080000008040000000, 0x9400010000000, 0x800300000000000, 0x14280000000200001000, 0x8020200, 0x20010000040000000000,
  0x2000080010000000, 0x188000400000, 0x1002000000004000000, 0x80000008000000020, 0x1082000008010000000, 0x50c4000000000000000, 0x20000210000020000, 0x20100200000020000, 0x30000010000020000,
  0x30100000000020000, 0x40000002200000000000, 0x200080010000000004, 0x200000010000020004, 0x108000000000020084, 0x108080000000000084, 0x320000000000000, 0x22000020000080, 0x2302000020000000,
  0x100000010000080, 0x22300000020000000, 0x20020000020000080, 0x40000008004000000, 0x800000000100004000000, 0x8204000000, 0x804004000000000020000, 0x804000000000000020080, 0x4000800008000000000,
  0x4020100008010000000, 0x80100040000000, 0x120020100000000000, 0x20820108000000000, 0x40230000000, 0x800000000050000100, 0x800000000040000180, 0x80000000000040000080, 0x2800000000020000,
  0x4020800010200000000, 0x2000000100010000000, 0x80000000060000000, 0x800100002000000000, 0x100000100200000000, 0x200214000000, 0x120100100000000000, 0x400002000000010020000, 0x40020000000000820000,
  0x800800100000010000000, 0x4800100100000000000, 0x800802020000010000000, 0x800808000000200000004, 0x4800020100000000000, 0x4808000000400000004, 0x24000000100000000080, 0x20000000000a200000000, 0x40000000200000080,
  0x400000800000010002000, 0x40000008000010000, 0x100040010000, 0x400050010000, 0x100010800000, 0x2000000010000, 0x2000000008400000000, 0x2200000200400000000, 0x2280000200000000000,
  0x8028000040, 0x8000080200000000, 0x840000000010000000000, 0x40000018000000000, 0x20000001040000000000, 0x1000014000000, 0x21000000400000000100, 0x100000400210000000, 0x100000014000000,
  0x40400004000, 0x10000040000004000, 0x10004004000, 0x50000020000, 0x40400020000, 0x40010004000, 0x100000400020000, 0x8140000000000, 0x200000400000000,
  0x200000000000600000000, 0x100010400000, 0x120000100000400000, 0x24000000008400000, 0x80000000000050000000, 0xc0000020000000000000, 0x10200000020000, 0x800000020104000000000, 0x800020004000000000,
  0x800000100104000000000, 0x40000100100000000000, 0x800100004000000000, 0x1000080100000000020, 0x1000000100020000020, 0x80000000100000400000, 0x20000000088000000000, 0x488000400000, 0x20000008100000000080,
  0xa0018008000000000000, 0x4800100000000000080, 0x100800000000000020, 0x4000080000000400020, 0x4000000480000400000, 0x1000080400000000020, 0x100000008000010000, 0x40000000100000010000, 0x100000820000,
  0x40000000010000010000, 0x2020000004000000, 0x2000010004000000, 0x40000000100004000000, 0x2000200000000010000, 0x20000000100000800000, 0x80100000012000, 0x10000012000, 0x40000300000000000,
  0x102000000000010000, 0x4002000000000010000, 0x4000000000010000020, 0x102008200000000, 0x102008400000000, 0x80002000000010000000, 0x20100000400000000, 0x8024000020, 0x200000200010000,
  0x50000000000020000, 0x18420000, 0x10000420000, 0x880000408000000000, 0x1000000000040000080, 0x188004000000, 0x4000000180000000000, 0x20020000408000000000, 0x80100200000000040,
  0x80000600000000000, 0x20000000040400000, 0x5000000000040000000, 0x200000000000040020000, 0x800000040002000, 0x800000080110000000000, 0x20040000100000000080, 0x800040000110000000000, 0x2800010000800000,
  0x800200000000010800000, 0x24200001100000000000, 0x3400000020000, 0x1020000408000000000, 0x80102008000000000, 0x1080000408000000000, 0x400020000400000000000, 0x1000002310000000000, 0x100220000000,
  0x80020000010200000000, 0x20000008400020000000, 0x20000600000000000, 0x1022000208010000000, 0x800000800000008000040, 0x80000800000008000040, 0x20000000090000000040, 0x800010008000040, 0x880000000010000000000,
  0x20020000080000000040]
private def blocksOf (encoded : ℕ) : List ℕ :=
  (List.range 17).flatMap fun j =>
    let i := (encoded >>> (10 * j)) &&& 1023
    if i == 0 then [] else [oneBad.getD (i - 1) 0]
private def rulesPart0 : List (ℕ × ℕ) := [
  (2951479614743548788736, 0x801), (2951479614743481679904, 0x3), (11821949026041856, 0x4),
  (5312664553824257572864, 0x5), (225181080880152576, 0x1c06), (46117427532273811456, 0x2408),
  (9975999195070921607020544, 0x2c0a), (2951479614743483777024, 0x340c), (11805988264768155222016, 0x3c0e)]

private def rulesPart1 : List (ℕ × ℕ) := [
  (38378451045352722202624, 0x4410), (2951479619141528190976, 0x3), (7061644490594844672, 0x4c12),
  (72621643507236864, 0x5007), (9747554716453306430980096, 0x5815), (7083558731503856779264, 0x17),
  (590304818657476280320, 0x5406), (5312664545028168744960, 0x5), (11830745114869760, 0x4)]

private def rulesPart2 : List (ℕ × ℕ) := [
  (40177008592539403419680, 0x6418), (225179982442266624, 0x6c1a), (27670397585549426688, 0x741c),
  (75557864359233025277952, 0x7814), (27670432769913126912, 0x801f), (590295810917252792448, 0x2308821),
  (11821949021847616, 0x4), (9223412169029189664, 0x24), (2951479623539574702080, 0x3)]

private def rulesPart3 : List (ℕ × ℕ) := [
  (46117423134227365888, 0x25), (7253850101622310638190624, 0xbc2e0b42c0ac2a0a42809c26), (151263302042143657361696, 0xd0330c8310c009),
  (590296092383438241856, 0xd835), (7083558731503722561600, 0xe037), (18447307023864373248, 0x3a0e402),
  (180143986168692864, 0xf03b), (2361183241993172623360, 0xf40e), (904466955548779085856, 0xfc3e08820)]

private def rulesPart4 : List (ℕ × ℕ) := [
  (639367420903424, 0x1044002402), (225179981368525056, 0x10c42), (184539586293405843456, 0x47118451101b),
  (9087463607762944, 0x4912006), (604573599318538518265888, 0x4b12808), (40177008592539403485184, 0x1344c),
  (10056869732920809396109312, 0x4e05c1602c0501003), (5312664545028164550720, 0x13c38), (2808516859997995466752, 0x14c52144500d001)]

private def rulesPart5 : List (ℕ × ℕ) := [
  (4722510599157236895744, 0x5615454), (4796154035858332254208, 0x5815c09), (83012600681262546944, 0x16859),
  (2508757211625476390912, 0x5c16c01), (608742554982372409344, 0x5d08821), (7102007727944181489792, 0x19063188611805f17817),
  (151134174763250691874816, 0x671986502402), (151853597236776656764960, 0x6b1a8691a06517032), (166056743602682331136, 0x6f1b86d1b02c)]

private def rulesPart6 : List (ℕ × ℕ) := [
  (158199286187730751455264, 0x1945005c01), (4838064461775269477294080, 0x721c47014001), (46117423134294409216, 0x1cc02),
  (564599355146240, 0x10039), (2951479614743485874176, 0x3), (225180015728263168, 0x1d474),
  (2361255396886871801856, 0x1d87016c4606c07), (2527239966912742948896, 0x791e0770b001), (27670397586077908992, 0x1ec7a)]

private def rulesPart7 : List (ℕ × ℕ) := [
  (590304817575140335712, 0x6917835), (21250649172914481463296, 0x1f00e), (40776600483441227595776, 0x7e1f4761c0461142506c03),
  (4838064463969360902422528, 0x7f16c01), (38378451049750768648192, 0x20068), (5138561922696964000972832, 0x21083208811a419),
  (2951479614743481745408, 0x3), (152148745124363353718816, 0x68194530c822), (40177008596937449930752, 0x14008)]

private def rulesPart8 : List (ℕ × ℕ) := [
  (590367867961337782272, 0x21415), (678948434346048, 0x21c8615c40), (9676128923980445186588672, 0x22014),
  (147574515558151946336, 0x224871e031), (5312664545028298768384, 0x5), (11821949156065280, 0x4),
  (4836007649770917546950688, 0x8d2308b22827), (2370406653603851796544, 0x23850), (302858653263238742999044, 0x2449023c8320806)]

private def rulesPart9 : List (ℕ × ℕ) := [
  (166056743052926525440, 0x932486f1b02c), (30700074889465487818752, 0x254941f01b0680f), (4986842064410807040475136, 0x25c961ec650bc1d),
  (627477810907143209504, 0x264980d821), (4683743613539254400, 0x9c26c9a0f01b), (5137973932693330960908384, 0x27c9e2747309819),
  (2366085410728865497088, 0xa016c0e), (4840425645521945864765440, 0xa10e402), (108369523890987008, 0xa3288850d807)]

private def rulesPart10 : List (ℕ × ℕ) := [
  (2508757194043021131872, 0x290891e018), (627198306804891385888, 0xa629406), (147574515548224028800, 0x29c14),
  (590304817592521523200, 0x7408821), (36902495364394795040, 0xab2a8a92a019), (4989198635900269439746080, 0x2b4ac1dc6506001),
  (37001576196333436928, 0xb02bcae0b407), (28929106393595142799360, 0xb108415), (2370478672165830918208, 0x2ccb201c01)]

private def rulesPart11 : List (ℕ × ℕ) := [
  (46117423134227300384, 0xc419), (9671996852763135693553728, 0x2e4b82dcb62d4b4), (153624484667852773720096, 0x6b1a865170500c818),
  (151115739278176050741280, 0x1940901002), (4835998427036598510092320, 0xba218410c42e09c09), (7083558731503726755840, 0x17),
  (2361219270240435765312, 0xa40b40e), (225179981368524804, 0x2ec91), (108649341014581312, 0xbc21c14)]

private def rulesPart12 : List (ℕ × ℕ) := [
  (8594202880, 0x300bf2f8bd), (9295430730404659232, 0xc122c07), (10014414540193759980683264, 0x3088c20c2502c03),
  (2370550729759340363840, 0x310c315401), (4836298798485675175837728, 0x324c831cc6314680f82c0a42609022), (9008299978522624, 0xca06806),
  (4796154022664394047488, 0x580e402), (9295763882427744260, 0xcc32cbb2301f), (453347182927231987032128, 0xcd21c57)]

private def rulesPart13 : List (ℕ × ℕ) := [
  (151724470011209199910912, 0xcf3386819422), (166057393972064616480, 0x860d0310b420), (453384075845291217059840, 0x344d02bc32),
  (4989198635970655036702752, 0x348972585007418), (9673776965783405612630560, 0x350d316c18), (10182602729237432565760, 0x35415),
  (2370415620706432778244, 0x3587406801), (52093605902422407905280, 0x368d9360d735409), (184539517581177061376, 0xdb330af2b85c11c07)]

private def rulesPart14 : List (ℕ × ℕ) := [
  (85462558329609912320, 0xe2384e037cde374dc), (151558449876954601488416, 0x6514c3202402), (23614138283746796765184, 0x398e5390e3),
  (38378451045352789245952, 0x39c22), (961536816867447209984, 0x3a4e83747a0d822), (40177008592539470528512, 0x1cc01),
  (9732799627054965954969600, 0xed3b0eb3a8e638c88), (39199354796199968768, 0x38caf1cc08), (12108737957932110169768000, 0x3c4f03bcee308b90d421)]

private def rulesPart15 : List (ℕ × ℕ) := [
  (627198310120610332672, 0x2a0a61a008), (10280596444910828382060544, 0x3ccf235c88), (9672052192999745540588064, 0x308981742108008),
  (9976082351795037290954752, 0xf53d0e01680b), (302268492525693076439040, 0x3d8f434055), (2361219375828041793696, 0x3e4f83dc5b0b418),
  (16786618172418740584448, 0x3e8d52505812847), (9787740949051209972449280, 0xfd3f0fb0941e05803), (2365867012535145725952, 0x3fcfe01c01)]

private def rulesPart16 : List (ℕ × ℕ) := [
  (9980726182238239684952064, 0x41103409014001a05c0b), (9481662483242078502912, 0x41d064142d), (9671480560084260881498112, 0x10b42909420f4),
  (41147841209022801772548, 0x4390d430e938c8f1182501c03), (18447320217802579968, 0x570e809), (594916531064245583872, 0xff3bc4808806),
  (156799577525856509984, 0x1114410f), (599519182395564695552, 0x44815), (564599220928576, 0x21c40)]

private def rulesPart17 : List (ℕ × ℕ) := [
  (4838359611984475379007520, 0x11444c7e1c0500b818), (2370478711747645538368, 0x4591514007), (9976001500922726980845568, 0xe302c01),
  (627263609550384726016, 0x1172bc2206c07), (2361255580505447923972, 0x1194607a10c1b), (2314877696393347072, 0xe332806),
  (156797343326827388928, 0x448f536c5c), (461781091392396730368, 0x46d1a2486c14c2c), (4838069685916751292792864, 0x11d470ce324c831cc6314500f82c0982406001)]

private def rulesPart18 : List (ℕ × ℕ) := [
  (2370478671101215965188, 0x3587506c01), (110689473291853299840, 0x47d1e2bc4a06806), (774880371624147681312, 0x485202c06911c19),
  (153486134109830545154112, 0x488a423059), (755735434636573167059008, 0x4a12749925491232dc8917032), (7526280677243614134272, 0x12a4a4701243406817),
  (588322284079415328, 0xf80901002), (756352588595937214496, 0x12b1bc690b020), (2384532154803254525984, 0x37ca01ec1d0600e)]

private def rulesPart19 : List (ℕ × ℕ) := [
  (4838069073403580656975968, 0x4b92d4b0f229018), (9671415782541978168000544, 0x12f3048b), (609185420410869866565632, 0x1314c054),
  (36965617768058650624, 0xfd2bcae11807), (4906833941199396601952, 0x13235c731bc6c0e019), (174729865717982448058432, 0xe619438),
  (4986837524713662368980992, 0x4d1331743a07407), (166128784703710306304, 0x1364d4c92f007), (4911860661366826784063488, 0x13708821)]

private def rulesPart20 : List (ℕ × ℕ) := [
  (2527240037273299910656, 0x7b16c340b401), (306990714923052869681248, 0x4e0e420c3806408), (590476275951220097152, 0x4e9391a0360b01f),
  (2527239966895433383936, 0x13b1e45b03801), (4648295383691165728, 0x4f93d4f02d0b002), (7254440397432119588028448, 0x690bc2e0b42c0a82709822),
  (13871139629664567328, 0x4fd2b2348c22c2c), (2365830956259400024192, 0x5009c0b40e), (5312674451078980304896, 0x142505171e84007c0601404)]

private def rulesPart21 : List (ℕ × ℕ) := [
  (2370553007964541681696, 0x1433d0550600a), (9713907855280461588725792, 0x146515444f088), (2368244956019690569728, 0x51cdc16c51),
  (755763176762422174220320, 0x1495204706408), (9976008427722837137227780, 0x4fd0232c911e80b), (9823223476834037315862528, 0x14c52d4a438f4380cc),
  (38415417155143652605952, 0x53d4e534f509407), (9671996999113080280522752, 0x151541173d055), (627189357330667929664, 0x548af208680d408)]

private def rulesPart22 : List (ℕ × ℕ) := [
  (4993921013638290600894464, 0x15454d221906317c5e1743a06817), (564599225122816, 0x10014), (13871650910892982304, 0x5553f3188b0c42d),
  (4869941016551221166080, 0x55814), (161150900360706913403008, 0x5655855d4a4e4f4), (332185510165256142848, 0x56d5a2bc731542b),
  (7083558740299815583744, 0x17), (627189361728647331904, 0x1522bc820d422), (2379629985508733558784, 0x5b0e801)]

private def rulesPart23 : List (ℕ × ℕ) := [
  (627227580752224976928, 0x15c45caf), (28927523414069506801664, 0x1625856057d5e575073c4e13703e), (590917347249188044832, 0x165591631a4680b4240881a),
  (590304817575144529920, 0x17815), (21250649190531363569664, 0x3b40e), (2951479614743481679936, 0x29087),
  (590304817559038394368, 0x6815), (4993921011386472533860352, 0x1675993b4885d0e817), (590367867953150496768, 0x16808415)]

private def rulesPart24 : List (ℕ × ℕ) := [
  (7253850102184710835798048, 0x310bc2e0b42c0a82709802), (7083558823863773036544, 0x1f84906817), (4836293583276076538331232, 0x1a4350bc1a),
  (2517982818960683368448, 0x5a40e), (2508757195673967853568, 0x13616c01), (9223935021369327616, 0x16a0e402),
  (2370480923966252778016, 0xd316c1b06007), (38074224527088988192768, 0x16d5b16b51c550ac02), (2418442367412394199613984, 0x5bd6e3d0ef1a412)]

private def rulesPart25 : List (ℕ × ℕ) := [
  (4854592745024413958742016, 0x5c5700e402), (10313648470732869778604032, 0x5dd765d5745cd724990b1181b), (944473305598721825767456, 0x5e9795e1262401a),
  (160560470059735165632640, 0x605805fd7e5f57c5ed4a2584910006), (9676128959991658609573888, 0x1010b414), (39343518363055882272, 0x608dc2bc7315419),
  (2361867789678906703936, 0x1632905b06c07), (9690886895159205808832576, 0x183308680f835), (36902497014194962432, 0x1842bca806806)]

private def rulesPart26 : List (ℕ × ℕ) := [
  (774844324686327709696, 0x470881a), (23648906116858745257984, 0x6198551cfd35c2d), (9223376435975233664, 0x1122003c),
  (2522594504988300410944, 0x61d694fce72cca413c01), (4835703316739122327134208, 0x6318b629896215c2f42d), (61685984895937732935744, 0x18f6398d1d8460e009),
  (37931117577432440242240, 0x64590368b31b06b14444), (37783544170749481713728, 0x64d92458f223802), (42648872955374748041280, 0x1923686d0e002)]

private def rulesPart27 : List (ℕ × ℕ) := [
  (9672033827319925300002880, 0x194308ae1a03506808), (4722439126504857141248, 0xe51d81b02407), (37926650006601216360448, 0x6599536855),
  (37926515462112104480768, 0x658da3604902406), (12110508854396774223249408, 0x661973ec7c1241a), (9673777539992366151237696, 0x66d9a665873b8d42905b),
  (2363561239895817060352, 0x38c7e16c4606c07), (151161844883767557095488, 0x870c825), (590367885553523818496, 0x42c15)]

private def rulesPart28 : List (ℕ × ℕ) := [
  (9268408043396136992, 0x19d671550b41a), (4838359611909707250335776, 0x19f679130600e), (4835707890783351451361280, 0x1a2685a05c40d02402),
  (7088172986549321990144, 0x1a5691a354d0440c630d81f06817), (2361255326517020327936, 0x6987601c01), (609263674970648097063008, 0x1ab6a9a96a1a74f10a16038),
  (9823149482675134426906688, 0x1af6b9ad6b14a1cc37), (911421342880959733698592, 0x1b36c9b16c13120454), (151152620946023380090912, 0x528af06408)]

private def rulesPart29 : List (ℕ × ℕ) := [
  (9822559321977145610276896, 0x6d1ac1945606408), (144766100033306624, 0x6d55a51cf4), (151152693016811565940736, 0x6d94d528cc2bc07),
  (590403950625832509440, 0x1b7571514accc2f007), (9709259383949329082425344, 0x1b96e1733dcbc11807), (151115800091614100258816, 0x6e9b6528cc10007),
  (302821933216453535801344, 0x1bc6ed5151d173dc55), (604758066791719796539552, 0x1bf6f9bd1242808c06), (20752587632746233984, 0x709c17005d)]

private def rulesPart30 : List (ℕ × ℕ) := [
  (156943692715081662464, 0x5a55a3d4e737855), (19553549039748671275008, 0x1c3504f11e8680d81f), (21262187676643367125120, 0x1c5711c01f01a),
  (21398223223361024163840, 0x36c7c1c06f11001), (4835777102026567300874240, 0x718390b402), (151346311757156652875808, 0x1c75288b20032),
  (151337088948069751521312, 0x1c7528320c409), (9672181536394787382427648, 0xf43085511c07), (2582688360274606489600, 0x1c851c5b14044)]

private def rulesPart31 : List (ℕ × ℕ) := [
  (10431708137137390900740160, 0x724f322038), (9439544827562754176, 0x1cb72939), (151854173698077977739296, 0x725641a05c0c822),
  (151263878450669225508896, 0x725641703202402), (1051500511367543193632, 0x791a4440fc2c09c22), (7254172967776516485283840, 0x1d073dce735cc6954e50d172500701804),
  (9824957263664718049976320, 0x1d5751d3749d16b10812432), (7563246417040023494656, 0x761d77595b4d529288470d81c06c1a), (2361221909061090476064, 0x764f71c02c07c18)]

private def rulesPart32 : List (ℕ × ℕ) := [
  (595529051399826505760, 0x7692b3c8691a006), (95185199420349880537088, 0x76c15), (4987464641957873116643840, 0x1dd7714a33c981a05d08408),
  (9671406557480541701079040, 0x42014), (57646088424817500160, 0x778730e808), (42796446912362408050720, 0x77d6c390310a014),
  (5241181160492821905440, 0x1e2785e03a46d1b05814c2b0a027), (23837805592201327083520, 0x78c3905002), (55412326099050496032, 0x1e7799e57902006407)]

private def rulesPart33 : List (ℕ × ℕ) := [
  (9824892691052702466252800, 0x14a448fb), (302602840413481178562560, 0x1e851ce92185510002), (38749871914920733442180, 0x7b1eb7a9e97015c4e50d3a455),
  (453939930482494981349376, 0x6ed5151d17384cd15422), (48648446125614825600, 0x1f27c5f07bdee7b5c04e4dc), (9709259348396079767879680, 0x7d5f47cd3c429082d07601c02),
  (9692661817775965367042240, 0x1f77d8a42705b), (19517303788463624159296, 0x7e5f8795941a03e0d408), (2361291355314743943200, 0x1fa2f01b06007)]

private def rulesPart34 : List (ℕ × ℕ) := [
  (332086457360659251232, 0x7ed201cc2b06406), (332626889315943710752, 0x7f1fb1cc2b06406), (13880098460071362564, 0x7f59d4fc912002d0b01a),
  (2361255299030202777984, 0x1ff7f9f010c1b), (625713703099815186989184, 0x200569391f050), (18929313822221831176192, 0x80a017e1e5791652bcae02007),
  (774844324686260731936, 0x941a44706819), (10071922362653182263328, 0x80caf1a44508419), (4842934411230572907069440, 0x810e51f8701bc6b1244406817)]

private def rulesPart35 : List (ℕ × ℕ) := [
  (2361399415453887037568, 0x8153915407), (304371299764785971200, 0x20620059), (9259717502148018176, 0x81c2d0b01f),
  (332113474569168289792, 0x208818af2b87602007), (7085864596503235919872, 0xe305c01), (2361291631291424309508, 0x460bb1d8430b001),
  (4835742621910909057171456, 0x209370af1cc5509808), (9823297128689700148609056, 0x6b0470841b06808), (302286795136977942544416, 0x20a799b607419)]

private def rulesPart36 : List (ℕ × ℕ) := [
  (9976084513522858957275136, 0x13f38cdd1680b), (9702111234502943798525956, 0x8320b60cec358761d40f), (9692668744329810357059588, 0x21083e0e835833d4ed3b0ea38c91),
  (170007499243934397300864, 0x845c03b4ea38c32), (151125527618877929881600, 0x1c97108c0c81f), (12089368885619728555507840, 0x84e12479082bc4a08c06),
  (2418478828568996764188736, 0x458b32bc8e2083508808), (631801043348491337792, 0x649162bc8e2083508808), (9673915314204517861556224, 0xd41c06f14044)]

private def rulesPart37 : List (ℕ × ℕ) := [
  (4840463114890286536400992, 0x8513235c9d1cc3809819), (37852791536212049461248, 0x2156584602407), (37778977550965718188032, 0x8661885e167e9b5674491042c06806),
  (153495357441735498211328, 0x194500e80e), (10219505268582820872192, 0x8721b868d52a01a), (33058871249486351433728, 0x203588e6394e3),
  (2517980628192484925440, 0x8c1705b1643d), (2422583229093519959261248, 0x87a1d61d3f390d716438), (2674777891787677827104, 0x1b60fc1d0600e)]

private def rulesPart38 : List (ℕ × ℕ) := [
  (10124975253325449040887808, 0x22087dac36cd40c806), (151143397853812569931776, 0x222885dd2b465), (5313241045363222118432, 0x1a03e08805),
  (155838238130150720930112, 0x22351ce415438), (2517982818960880500736, 0x16916c01), (38378451045352722137120, 0x22c69),
  (304371356939730288640, 0x8921e7d4e71642b), (2417870158036441170591744, 0x22c8ae2a8a62889e26895d0644ad1dc07), (9369761032160935936, 0x22e8b5433d080)]

private def rulesPart39 : List (ℕ × ℕ) := [
  (2439111511796224614465536, 0x8bced30450), (9673777107717162010673216, 0x1472d4b315401), (2370478716145759158336, 0x2908c01c01),
  (4836000732787247476178944, 0x678e305002), (4840757686352305574707296, 0x8c63067945274380b819), (189151184349766418432, 0x8c9491cc47),
  (932667389378353573134336, 0x2348cc7c06817), (608747098164217184288, 0x2351a46817420), (9975999420259973946408960, 0x23a8e6388de362400b)]

private def rulesPart40 : List (ℕ × ℕ) := [
  (10318370801116564605108256, 0x8f63c8ed46515443cc88), (193635473185493225570336, 0x23f8f96c3905d0c414), (776857030883949403963552, 0x90a41902118301802801),
  (61686524751748660199456, 0x91a45912438fdf85150639028), (9976008598648516811882496, 0x571474fcfb02c01), (340305582576965683183616, 0x24a9264891e197a19f571424ad13408c92404001804),
  (340012740514245855281152, 0x24d9324b925a367d5c4ad0238c9001802), (198339536413305369460864, 0x93e4e5fd595614a4e4f4), (340084353940770458247168, 0x94a51942486e12b3d055)]

private def rulesPart41 : List (ℕ × ℕ) := [
  (523426939235605741568, 0xe915c5205009), (56965995728181397618720, 0x255952536094737027), (604511405150319558000640, 0x25996257958ea38caf2b87610007),
  (74507570385816453152, 0x1bd5913c4710a424f4), (37797522740370351390752, 0x96e5a5553c3d0ad1ec5d), (2882868360805285920, 0x804400c402),
  (151927384195470316404768, 0x1c75286819421), (682565559524746526720, 0x25c0b02208415), (166056726560323600384, 0x97a5d570db1e42c)]

private def rulesPart42 : List (ℕ × ℕ) := [
  (9672181905663027448905760, 0x7f1214205c08819), (19664310327082536140832, 0x1f91a44911c4611019), (2582688360824093868032, 0x25f7214716c50),
  (5312806412815547170944, 0x260569391a03c), (774880354033035378720, 0xb01a44706819), (9842154231776245805219840, 0x2629863e7d1ac3bcec2d06f1b46c19422),
  (151300267021086937317376, 0x2633f4ae11c460d032), (774835414243290906688, 0x99664894731b04711844), (10427764578147428217126976, 0x9863e7d1ae6b1a8495211cc6d120370d422)]

private def rulesPart43 : List (ℕ × ℕ) := [
  (23648725902496790282240, 0x99e6651473), (9295733096102428676, 0xcc32cc12ec80), (36929839651436363776, 0xaf1cc360b01f),
  (83190545101935935488, 0x428f42302d), (664082817448463630336, 0x428ef1a015), (147574533132222791680, 0x6f0e414),
  (2417852216261757911638016, 0x2699a0570e414), (9673767920321145012813888, 0x26a29055), (9822635279702754223784064, 0x26c9adc06b11e38caf12806)]

private def rulesPart44 : List (ℕ × ℕ) := [
  (9671520128711686478823424, 0x9b6497f164429083d8e3350af12806), (9842075833387710876286976, 0x9be6e9b24f60d4f3b0650d81c), (230728468894593384448, 0x424f42305c),
  (7268099145178286260224, 0x2739ca719c0941244711836), (21398223218962977652736, 0x36c7c1c06f11001), (9690886318716045959888960, 0x548f13b0c21a035),
  (4835740316138268251979776, 0x27451caf15408), (9823112580188575591563328, 0x6b108194350c821), (155884211420504816484416, 0x9d54a230390e025)]

private def rulesPart45 : List (ℕ × ℕ) := [
  (609231393177865558163520, 0x2779d93f35c38), (9671997429232683620237376, 0x1083083e0d421), (9673915314208941677871104, 0x4f8d41e0701bc5c16c34),
  (151118107684496732061760, 0x9e18c3844f11807), (151300267038679190470656, 0x26342cfd2b85c11c460d032), (774835431835544059968, 0x9e5941d86f11c4611035),
  (4770789794643221413888, 0x27a230400e425), (12847198593117517846151232, 0x9fe7e9f67c9edae494a416c0a), (151742916760780534710336, 0x2bc650d421)]

private def rulesPart46 : List (ℕ × ℕ) := [
  (627765822480480993344, 0x1da2bc820d421), (191292736053164545933376, 0xa01322906516c0a), (590331839156131528768, 0xd42c08415)]

private def badPart0 : List ℕ := rulesPart0.map Prod.fst
private def badPart1 : List ℕ := rulesPart1.map Prod.fst
private def badPart2 : List ℕ := rulesPart2.map Prod.fst
private def badPart3 : List ℕ := rulesPart3.map Prod.fst
private def badPart4 : List ℕ := rulesPart4.map Prod.fst
private def badPart5 : List ℕ := rulesPart5.map Prod.fst
private def badPart6 : List ℕ := rulesPart6.map Prod.fst
private def badPart7 : List ℕ := rulesPart7.map Prod.fst
private def badPart8 : List ℕ := rulesPart8.map Prod.fst
private def badPart9 : List ℕ := rulesPart9.map Prod.fst
private def badPart10 : List ℕ := rulesPart10.map Prod.fst
private def badPart11 : List ℕ := rulesPart11.map Prod.fst
private def badPart12 : List ℕ := rulesPart12.map Prod.fst
private def badPart13 : List ℕ := rulesPart13.map Prod.fst
private def badPart14 : List ℕ := rulesPart14.map Prod.fst
private def badPart15 : List ℕ := rulesPart15.map Prod.fst
private def badPart16 : List ℕ := rulesPart16.map Prod.fst
private def badPart17 : List ℕ := rulesPart17.map Prod.fst
private def badPart18 : List ℕ := rulesPart18.map Prod.fst
private def badPart19 : List ℕ := rulesPart19.map Prod.fst
private def badPart20 : List ℕ := rulesPart20.map Prod.fst
private def badPart21 : List ℕ := rulesPart21.map Prod.fst
private def badPart22 : List ℕ := rulesPart22.map Prod.fst
private def badPart23 : List ℕ := rulesPart23.map Prod.fst
private def badPart24 : List ℕ := rulesPart24.map Prod.fst
private def badPart25 : List ℕ := rulesPart25.map Prod.fst
private def badPart26 : List ℕ := rulesPart26.map Prod.fst
private def badPart27 : List ℕ := rulesPart27.map Prod.fst
private def badPart28 : List ℕ := rulesPart28.map Prod.fst
private def badPart29 : List ℕ := rulesPart29.map Prod.fst
private def badPart30 : List ℕ := rulesPart30.map Prod.fst
private def badPart31 : List ℕ := rulesPart31.map Prod.fst
private def badPart32 : List ℕ := rulesPart32.map Prod.fst
private def badPart33 : List ℕ := rulesPart33.map Prod.fst
private def badPart34 : List ℕ := rulesPart34.map Prod.fst
private def badPart35 : List ℕ := rulesPart35.map Prod.fst
private def badPart36 : List ℕ := rulesPart36.map Prod.fst
private def badPart37 : List ℕ := rulesPart37.map Prod.fst
private def badPart38 : List ℕ := rulesPart38.map Prod.fst
private def badPart39 : List ℕ := rulesPart39.map Prod.fst
private def badPart40 : List ℕ := rulesPart40.map Prod.fst
private def badPart41 : List ℕ := rulesPart41.map Prod.fst
private def badPart42 : List ℕ := rulesPart42.map Prod.fst
private def badPart43 : List ℕ := rulesPart43.map Prod.fst
private def badPart44 : List ℕ := rulesPart44.map Prod.fst
private def badPart45 : List ℕ := rulesPart45.map Prod.fst
private def badPart46 : List ℕ := rulesPart46.map Prod.fst


private def bad : List ℕ := badPart0 ++ (badPart1 ++ (badPart2 ++ (badPart3 ++ (badPart4 ++ (badPart5 ++ (badPart6 ++ (badPart7 ++ (badPart8 ++ (badPart9 ++ (badPart10 ++ (badPart11 ++ (badPart12 ++ (badPart13 ++ (badPart14 ++ (badPart15 ++ (badPart16 ++ (badPart17 ++ (badPart18 ++ (badPart19 ++ (badPart20 ++ (badPart21 ++ (badPart22 ++ (badPart23 ++ (badPart24 ++ (badPart25 ++ (badPart26 ++ (badPart27 ++ (badPart28 ++ (badPart29 ++ (badPart30 ++ (badPart31 ++ (badPart32 ++ (badPart33 ++ (badPart34 ++ (badPart35 ++ (badPart36 ++ (badPart37 ++ (badPart38 ++ (badPart39 ++ (badPart40 ++ (badPart41 ++ (badPart42 ++ (badPart43 ++ (badPart44 ++ (badPart45 ++ (badPart46))))))))))))))))))))))))))))))))))))))))))))))
private theorem within : ∀ d ∈ bad, d &&& target = d := by decide +kernel

private def demandTable : List ℕ := [
  0x0, 0x1f, 0x7e0, 0x79e, 0xf800, 0xd81b, 0xd680, 0xd69a,
  0x1f0000, 0x1a0019, 0x190620, 0x180618, 0x1ee800, 0x1ac819, 0x18c600, 0x18c618,
  0x3e00000, 0x3000018, 0x3600660, 0x3000618, 0x380e000, 0x300c018, 0x300c600, 0x300c618,
  0x3bd0000, 0x3180018, 0x3390620, 0x3180618, 0x39ce000, 0x318c018, 0x318c600, 0x318c618,
  0xfc000000, 0xd0000015, 0xcc000560, 0xc0000514, 0xb000a800, 0x90008811, 0x80008400, 0x80008410,
  0xb4170000, 0x90120011, 0x84110420, 0x80100410, 0xb016a800, 0x90128811, 0x80108400, 0x80108410,
  0xaee00000, 0x82000010, 0x8e600460, 0x82000410, 0xa280a000, 0x82008010, 0x82008400, 0x82008410,
  0xa6b50000, 0x82100010, 0x86310420, 0x82100410, 0xa294a000, 0x82108010, 0x82108400, 0x82108410,
  0x1f00000000, 0x1e00000017, 0x1d000005c0, 0x1c00000596, 0x1600009800, 0x1600009813, 0x1400009480, 0x1400009492,
  0x1200120000, 0x1200120011, 0x1000100400, 0x1000100410, 0x1200128800, 0x1200128811, 0x1000108400, 0x1000108410,
  0x1102400000, 0x1002000010, 0x1102400440, 0x1002000410, 0x1002008000, 0x1002008010, 0x1002008400, 0x1002008410,
  0x1002100000, 0x1002100010, 0x1002100400, 0x1002100410, 0x1002108000, 0x1002108010, 0x1002108400, 0x1002108410,
  0x1bd8000000, 0x1ad0000015, 0x19c8000540, 0x18c0000514, 0x1290008800, 0x1290008811, 0x1080008400, 0x1080008410,
  0x1290120000, 0x1290120011, 0x1080100400, 0x1080100410, 0x1290128800, 0x1290128811, 0x1080108400, 0x1080108410,
  0x118a400000, 0x1082000010, 0x118a400440, 0x1082000410, 0x1082008000, 0x1082008010, 0x1082008400, 0x1082008410,
  0x1082100000, 0x1082100010, 0x1082100400, 0x1082100410, 0x1082108000, 0x1082108010, 0x1082108400, 0x1082108410,
  0x3e000000000, 0x3600000000f, 0x34000000380, 0x3400000038e, 0x2e000007800, 0x2600000580b, 0x24000005280, 0x2400000528a,
  0x2a0000e0000, 0x220000a0009, 0x20000080200, 0x20000080208, 0x2a0000e6800, 0x220000a4809, 0x20000084200, 0x20000084208,
  0x28001800000, 0x20001000008, 0x20001000200, 0x20001000208, 0x28001806000, 0x20001004008, 0x20001004200, 0x20001004208,
  0x280018c0000, 0x20001080008, 0x20001080200, 0x20001080208, 0x280018c6000, 0x20001084008, 0x20001084200, 0x20001084208,
  0x1a070000000, 0x12050000005, 0x10040000100, 0x10040000104, 0xa030002800, 0x2010000801, 0x0, 0x0,
  0xa030060000, 0x2010020001, 0x0, 0x0, 0xa030062800, 0x2010020801, 0x0, 0x0,
  0x8020800000, 0x0, 0x0, 0x0, 0x8020802000, 0x0, 0x0, 0x0,
  0x8020840000, 0x0, 0x0, 0x0, 0x8020842000, 0x0, 0x0, 0x0,
  0x16e00000000, 0x16e00000007, 0x14c00000180, 0x14c00000186, 0x6600001800, 0x6600001803, 0x4400001080, 0x4400001082,
  0x2200020000, 0x2200020001, 0x0, 0x0, 0x2200020800, 0x2200020801, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x12a50000000, 0x12a50000005, 0x10840000100, 0x10840000104, 0x2210000800, 0x2210000801, 0x0, 0x0,
  0x2210020000, 0x2210020001, 0x0, 0x0, 0x2210020800, 0x2210020801, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0xfc0000000000, 0xd0000000000e, 0xdc00000003e0, 0xd0000000038e, 0xb00000007000, 0x90000000500a, 0x900000005280, 0x90000000528a,
  0xa400000d0000, 0x800000080008, 0x840000090220, 0x800000080208, 0xa000000c6000, 0x800000084008, 0x800000084200, 0x800000084208,
  0xac0001e00000, 0x800001000008, 0x8c0001600260, 0x800001000208, 0xa00001806000, 0x800001004008, 0x800001004200, 0x800001004208,
  0xa40001ad0000, 0x800001080008, 0x840001290220, 0x800001080208, 0xa000018c6000, 0x800001084008, 0x800001084200, 0x800001084208,
  0x6c006c000000, 0x400040000004, 0x4c004c000160, 0x400040000104, 0x200020002000, 0x0, 0x0, 0x0,
  0x240024050000, 0x0, 0x40004010020, 0x0, 0x200020042000, 0x0, 0x0, 0x0,
  0x2c002ce00000, 0x0, 0xc000c600060, 0x0, 0x200020802000, 0x0, 0x0, 0x0,
  0x240024a50000, 0x0, 0x40004210020, 0x0, 0x200020842000, 0x0, 0x0, 0x0,
  0x580d00000000, 0x500c00000006, 0x580d000001c0, 0x500c00000186, 0x100400001000, 0x100400001002, 0x100400001080, 0x100400001082,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x80100400000, 0x0, 0x80100400040, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x480948000000, 0x400840000004, 0x480948000140, 0x400840000104, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x80108400000, 0x0, 0x80108400040, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0xf3c000000000, 0xd3400000000e, 0xd34000000380, 0xd3400000038e, 0xb2c000007000, 0x92400000500a, 0x924000005280, 0x92400000528a,
  0xa280000c0000, 0x820000080008, 0x820000080200, 0x820000080208, 0xa280000c6000, 0x820000084008, 0x820000084200, 0x820000084208,
  0xa28001800000, 0x820001000008, 0x820001000200, 0x820001000208, 0xa28001806000, 0x820001004008, 0x820001004200, 0x820001004208,
  0xa280018c0000, 0x820001080008, 0x820001080200, 0x820001080208, 0xa280018c6000, 0x820001084008, 0x820001084200, 0x820001084208,
  0x618060000000, 0x410040000004, 0x410040000100, 0x410040000104, 0x208020002000, 0x0, 0x0, 0x0,
  0x208020040000, 0x0, 0x0, 0x0, 0x208020042000, 0x0, 0x0, 0x0,
  0x208020800000, 0x0, 0x0, 0x0, 0x208020802000, 0x0, 0x0, 0x0,
  0x208020840000, 0x0, 0x0, 0x0, 0x208020842000, 0x0, 0x0, 0x0,
  0x514c00000000, 0x514c00000006, 0x514c00000180, 0x514c00000186, 0x104400001000, 0x104400001002, 0x104400001080, 0x104400001082,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x410840000000, 0x410840000004, 0x410840000100, 0x410840000104, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
private def demandAt (m : ℕ) : ℕ := demandTable.getD m 0

private def demandWord (m : ℕ) : ℕ :=
  bitpack (demandRequirements.map (itemValue row (m, 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem demandCorrect : ∀ m : Fin (2 ^ 9), demandAt m.val = demandWord m.val := by
  decide +kernel

private theorem demandSplit (a b : ℕ) :
    bitpack (demandRequirements.map (itemValue row (a, b))) = demandWord a ||| demandWord b := by
  have eqMap :
      demandRequirements.map (itemValue row (a, b)) =
        demandRequirements.map (fun e => itemValue row (a, 0) e || itemValue row (b, 0) e) := by
    apply List.map_congr_left
    intro e he
    simp only [demandRequirements, List.mem_flatMap, List.mem_map] at he
    obtain ⟨r, _, v, _, rfl⟩ := he
    simp [itemValue]
  rw [eqMap, bitpackMappedOr]
  rfl

private theorem pairInput (a b : ℕ) :
    pairRequirements.map (itemValue row (a, b)) = columnList a b 1 ++ columnList a b 2 ++ columnList a b 3 ++ columnList a b 4 ++ columnList a b 5 ++ columnList a b 6 ++ columnList a b 7 ++ columnList a b 8 := by rfl

private theorem pairFast (a b : ℕ) :
    bitpack (pairRequirements.map (itemValue row (a, b))) = packTriangle a b 9 := by
  rw [pairInput]
  simp only [bitpackAppend, columnListWord, columnListLength, List.length_append]
  have zero : pairColumn a b 0 = 0 := by simp [pairColumn]
  simp only [packTriangle, zero, Nat.zero_shiftLeft, Nat.zero_or]
  rfl

private theorem demandLength : demandRequirements.length = 48 := by rfl

private def fastCovered (p : ℕ × ℕ) : ℕ :=
  (demandAt p.1 ||| demandAt p.2) ||| (packTriangle p.1 p.2 9 <<< 48)

private theorem fastCorrect (p : ℕ × ℕ) (hp : p ∈ allChoices 9) :
    fastCovered p = covered row requirements p := by
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := allChoicesBound hp
  unfold fastCovered covered requirements
  simp only [List.map_append, bitpackAppend, List.length_map, demandLength,
    demandSplit, pairFast]
  rw [demandCorrect ⟨a, ha⟩, demandCorrect ⟨b, hb⟩]


private def sources : List ℕ := (allChoices 9).map fastCovered

private def indexPart0 : List ℕ := [
  0, 1164, 1164, 1045, 269, 1915, 1045, 1915, 269, 1047, 527, 1935, 104, 104, 1891, 1920, 1710, 1785, 1047, 1935, 527, 1920, 1785, 1710, 104, 1891, 104, 1059, 107, 1934, 114, 6,
  1556, 1919, 1376, 1784, 270, 107, 1777, 6, 6, 1554, 1709, 1376, 1182, 1939, 1897, 1805, 1583, 1582, 773, 1587, 1715, 1587, 1059, 1934, 107, 1919, 1784, 1376, 114, 1556, 6, 1939,
  1805, 1897, 1587, 1587, 1715, 1583, 773, 1582, 270, 1777, 107, 1709, 1182, 1376, 6, 1554, 6, 1072, 6, 1933, 275, 6, 1776, 1918, 1374, 1783, 5, 6, 1555, 6, 6, 1554,
  1375, 1374, 757, 1938, 1582, 1804, 1801, 1582, 1198, 1586, 1387, 1586, 279, 6, 1775, 114, 6, 1556, 1708, 1374, 1181, 5, 6, 1555, 6, 6, 1554, 1375, 1374, 757, 1800, 1582,
  1197, 1583, 1582, 773, 780, 1387, 780, 1942, 1614, 1617, 1819, 1614, 800, 1902, 1403, 1618, 1901, 1614, 1718, 1614, 1614, 1397, 1719, 1403, 1404, 1822, 1216, 1617, 1217, 1216, 800, 1618,
  1722, 1618, 1072, 1933, 6, 1918, 1783, 1374, 275, 1776, 6, 1938, 1804, 1582, 1586, 1586, 1387, 1801, 1198, 1582, 5, 1555, 6, 1375, 757, 1374, 6, 1554, 6, 1942, 1617, 1614,
  1902, 1618, 1403, 1819, 800, 1614, 1822, 1617, 1216, 1618, 1618, 1722, 1217, 800, 1216, 1901, 1718, 1614, 1719, 1404, 1403, 1614, 1397, 1614, 279, 1775, 6, 1708, 1181, 1374, 114, 1556,
  6, 1800, 1197, 1582, 780, 780, 1387, 1583, 773, 1582, 5, 1555, 6, 1375, 757, 1374, 6, 1554, 6, 978, 11, 1914, 289, 1, 1774, 1893, 1369, 1712, 7, 13, 1553, 26,
  32, 1545, 1373, 1046, 756, 1922, 1577, 1714, 1799, 1575, 1196, 1389, 1054, 1389, 290, 13, 1773, 24, 34, 1550, 1707, 1046, 1180, 7, 13, 1553, 26, 93, 1545, 1373, 1046, 756,
  1798, 1574, 1195, 1579, 1572, 534, 779, 956, 779, 1924, 1609, 1407, 1818, 1607, 799, 1424, 336, 1085, 1900, 1606, 1717, 1604, 1604, 1064, 1082, 121, 977, 1721, 790, 1407, 1215, 547,
  799, 1085, 132, 1085, 295, 25, 1772, 135, 37, 1552, 1706, 1368, 1179, 0, 25, 1549, 26, 93, 1545, 1371, 1368, 526, 1797, 1572, 1194, 1581, 1572, 772, 778, 1053, 778, 8,
  25, 1551, 24, 40, 1550, 1372, 1368, 755, 0, 25, 1549, 26, 93, 1545, 1371, 1368, 526, 1580, 1572, 771, 1579, 1572, 534, 322, 1053, 322, 1817, 1604, 798, 1613, 1604, 330,
  1402, 1068, 553, 1875, 1604, 1396, 1604, 1604, 1064, 1401, 1068, 1069, 1214, 788, 798, 792, 788, 330, 553, 964, 553, 1926, 1639, 1085, 1832, 1637, 580, 1724, 810, 1085, 1643, 1220,
  563, 1636, 1636, 975, 812, 275, 563, 1426, 342, 1085, 836, 125, 580, 1085, 132, 1085, 1831, 1220, 566, 1879, 1636, 1077, 1230, 275, 566, 1643, 1220, 563, 1636, 1636, 1328, 812,
  275, 563, 1420, 966, 566, 1419, 1075, 1077, 566, 420, 566, 1728, 821, 1085, 1242, 571, 580, 1424, 336, 1085, 1422, 570, 977, 819, 819, 975, 1082, 121, 977, 1426, 342, 1085,
  836, 125, 580, 1085, 132, 1085, 978, 1914, 11, 1893, 1712, 1369, 289, 1774, 1, 1922, 1714, 1577, 1389, 1389, 1054, 1799, 1196, 1575, 7, 1553, 13, 1373, 756, 1046, 26, 1545,
  32, 1924, 1407, 1609, 1424, 1085, 336, 1818, 799, 1607, 1721, 1407, 790, 1085, 1085, 132, 1215, 799, 547, 1900, 1717, 1606, 1082, 977, 121, 1604, 1064, 1604, 290, 1773, 13, 1707,
  1180, 1046, 24, 1550, 34, 1798, 1195, 1574, 779, 779, 956, 1579, 534, 1572, 7, 1553, 13, 1373, 756, 1046, 26, 1545, 93, 1926, 1085, 1639, 1724, 1085, 810, 1832, 580, 1637,
  1426, 1085, 342, 1085, 1085, 132, 836, 580, 125, 1643, 563, 1220, 812, 563, 275, 1636, 975, 1636, 1728, 1085, 821, 1424, 1085, 336, 1242, 580, 571, 1426, 1085, 342, 1085, 1085,
  132, 836, 580, 125, 1422, 977, 570, 1082, 977, 121, 819, 975, 819, 1831, 566, 1220, 1230, 566, 275, 1879, 1077, 1636, 1420, 566, 966, 566, 566, 420, 1419, 1077, 1075, 1643]

private def indexPart1 : List ℕ := [
  563, 1220, 812, 563, 275, 1636, 1328, 1636, 295, 1772, 25, 1706, 1179, 1368, 135, 1552, 37, 1797, 1194, 1572, 778, 778, 1053, 1581, 772, 1572, 0, 1549, 25, 1371, 526, 1368,
  26, 1545, 93, 1817, 798, 1604, 1402, 553, 1068, 1613, 330, 1604, 1214, 798, 788, 553, 553, 964, 792, 330, 788, 1875, 1396, 1604, 1401, 1069, 1068, 1604, 1064, 1604, 8, 1551,
  25, 1372, 755, 1368, 24, 1550, 40, 1580, 771, 1572, 322, 322, 1053, 1579, 534, 1572, 0, 1549, 25, 1371, 526, 1368, 26, 1545, 93, 1108, 298, 1932, 299, 10, 1771, 1917,
  1705, 1782, 151, 151, 1890, 28, 28, 1865, 1370, 1370, 1380, 1937, 1796, 1803, 1795, 1578, 1193, 1585, 1386, 1585, 4, 13, 1547, 34, 34, 1545, 1046, 1046, 525, 4, 13, 1547,
  42, 94, 1545, 1046, 1046, 525, 1574, 1574, 1191, 1572, 1572, 769, 541, 956, 541, 1941, 1816, 1616, 1815, 1612, 797, 1645, 829, 1244, 1611, 1611, 1716, 1610, 1610, 1395, 337, 337,
  976, 1821, 1213, 1616, 1212, 791, 797, 1244, 582, 1244, 36, 37, 1546, 36, 37, 1546, 1780, 1368, 1177, 2, 41, 1545, 42, 94, 1545, 1368, 1368, 754, 1573, 1572, 533, 1573,
  1572, 533, 540, 1053, 540, 2, 38, 1545, 39, 40, 1545, 1368, 1368, 754, 2, 41, 1545, 42, 94, 1545, 1368, 1368, 754, 1572, 1572, 769, 1572, 1572, 769, 498, 1053, 498,
  1605, 1604, 112, 1605, 1604, 112, 1400, 1068, 412, 1604, 1604, 1064, 1604, 1604, 1064, 1068, 1068, 960, 546, 788, 112, 546, 788, 112, 412, 964, 412, 1944, 1830, 1244, 1829, 1642,
  579, 1834, 1229, 1244, 1641, 1641, 976, 1640, 1640, 1079, 811, 811, 976, 1647, 835, 1244, 834, 343, 579, 1244, 582, 1244, 1220, 1220, 418, 1636, 1636, 969, 275, 275, 418, 1220,
  1220, 418, 1636, 1636, 1328, 275, 275, 418, 966, 966, 424, 1075, 1075, 969, 420, 420, 424, 1836, 1241, 1244, 1240, 823, 579, 1645, 829, 1244, 822, 822, 976, 572, 572, 1079,
  337, 337, 976, 1647, 835, 1244, 834, 343, 579, 1244, 582, 1244, 181, 11, 1770, 12, 1, 1548, 1704, 1369, 1178, 4, 13, 1547, 32, 32, 1545, 1046, 1046, 525, 1794, 1577,
  1192, 1576, 1575, 770, 777, 1054, 777, 4, 13, 1547, 34, 34, 1545, 1046, 1046, 525, 4, 13, 1547, 42, 98, 1545, 1046, 1046, 525, 1574, 1574, 1191, 1572, 1572, 769, 541,
  956, 541, 1814, 1609, 796, 1608, 1607, 329, 828, 336, 288, 1606, 1606, 1394, 1604, 1604, 1064, 121, 121, 431, 1211, 790, 796, 789, 547, 329, 288, 132, 288, 36, 37, 1546,
  36, 37, 1546, 1780, 1368, 1177, 2, 41, 1545, 42, 101, 1545, 1368, 1368, 754, 1573, 1572, 533, 1573, 1572, 533, 540, 1053, 540, 2, 38, 1545, 39, 40, 1545, 1368, 1368,
  754, 2, 41, 1545, 42, 112, 1545, 1368, 1368, 754, 1572, 1572, 769, 1572, 1572, 769, 498, 1053, 498, 1605, 1604, 112, 1605, 1604, 112, 1400, 1068, 412, 1604, 1604, 1064, 1604,
  1604, 1064, 1068, 1068, 960, 546, 788, 112, 546, 788, 112, 412, 964, 412, 1828, 1639, 288, 1638, 1637, 129, 1228, 810, 288, 1220, 1220, 418, 1636, 1636, 975, 275, 275, 418,
  833, 342, 288, 341, 125, 129, 288, 132, 288, 1220, 1220, 418, 1636, 1636, 969, 275, 275, 418, 1220, 1220, 418, 1636, 1636, 1328, 275, 275, 418, 966, 966, 424, 1075, 1075,
  969, 420, 420, 424, 1239, 821, 288, 820, 571, 129, 828, 336, 288, 570, 570, 431, 819, 819, 975, 121, 121, 431, 833, 342, 288, 341, 125, 129, 288, 132, 288, 1928,
  1735, 1908, 1734, 1443, 1450, 1839, 1251, 1882, 1442, 1442, 1737, 1441, 1441, 1449, 846, 846, 1455, 1650, 859, 1651, 858, 348, 600, 1660, 881, 1660, 1440, 1440, 1448, 1439, 1439, 1091,
  587, 587, 1094, 1440, 1440, 1448, 1439, 1439, 1091, 587, 587, 1094, 1458, 1458, 1742, 1096, 1096, 986, 997, 997, 1336, 1841, 1260, 1651, 1259, 854, 600, 1657, 616, 1660, 853, 853]

private def indexPart2 : List ℕ := [
  1460, 594, 594, 1099, 151, 151, 1107, 1650, 859, 1651, 858, 348, 600, 1660, 881, 1660, 1837, 1439, 1447, 1837, 1439, 1447, 1739, 845, 1740, 1439, 1439, 1091, 1439, 1439, 1091, 845,
  845, 983, 599, 506, 442, 599, 506, 442, 1333, 1329, 1333, 1439, 1439, 1091, 1439, 1439, 1091, 845, 845, 983, 1439, 1439, 1091, 1439, 1439, 1091, 845, 845, 983, 1096, 1096, 986,
  1096, 1096, 986, 1329, 1329, 1330, 1258, 852, 442, 1258, 852, 442, 1744, 990, 1333, 852, 852, 989, 852, 852, 989, 990, 990, 1331, 599, 506, 442, 599, 506, 442, 1333, 1332,
  1333, 1843, 1267, 1660, 1266, 869, 880, 1653, 873, 1660, 868, 868, 1107, 606, 606, 998, 355, 355, 1107, 1659, 620, 1660, 619, 155, 880, 1660, 881, 1660, 605, 605, 994, 867,
  867, 1334, 143, 143, 994, 605, 605, 994, 867, 867, 1334, 143, 143, 994, 1106, 1106, 1336, 996, 996, 1335, 997, 997, 1336, 1655, 879, 1660, 878, 361, 880, 1657, 616, 1660,
  360, 360, 1107, 145, 145, 998, 151, 151, 1107, 1659, 620, 1660, 619, 155, 880, 1660, 881, 1660, 1108, 1932, 298, 1917, 1782, 1705, 299, 1771, 10, 1937, 1803, 1796, 1585, 1585,
  1386, 1795, 1193, 1578, 151, 1890, 151, 1370, 1380, 1370, 28, 1865, 28, 1941, 1616, 1816, 1645, 1244, 829, 1815, 797, 1612, 1821, 1616, 1213, 1244, 1244, 582, 1212, 797, 791, 1611,
  1716, 1611, 337, 976, 337, 1610, 1395, 1610, 4, 1547, 13, 1046, 525, 1046, 34, 1545, 34, 1574, 1191, 1574, 541, 541, 956, 1572, 769, 1572, 4, 1547, 13, 1046, 525, 1046,
  42, 1545, 94, 1944, 1244, 1830, 1834, 1244, 1229, 1829, 579, 1642, 1647, 1244, 835, 1244, 1244, 582, 834, 579, 343, 1641, 976, 1641, 811, 976, 811, 1640, 1079, 1640, 1836, 1244,
  1241, 1645, 1244, 829, 1240, 579, 823, 1647, 1244, 835, 1244, 1244, 582, 834, 579, 343, 822, 976, 822, 337, 976, 337, 572, 1079, 572, 1220, 418, 1220, 275, 418, 275, 1636,
  969, 1636, 966, 424, 966, 420, 424, 420, 1075, 969, 1075, 1220, 418, 1220, 275, 418, 275, 1636, 1328, 1636, 36, 1546, 37, 1780, 1177, 1368, 36, 1546, 37, 1573, 533, 1572,
  540, 540, 1053, 1573, 533, 1572, 2, 1545, 41, 1368, 754, 1368, 42, 1545, 94, 1605, 112, 1604, 1400, 412, 1068, 1605, 112, 1604, 546, 112, 788, 412, 412, 964, 546, 112,
  788, 1604, 1064, 1604, 1068, 960, 1068, 1604, 1064, 1604, 2, 1545, 38, 1368, 754, 1368, 39, 1545, 40, 1572, 769, 1572, 498, 498, 1053, 1572, 769, 1572, 2, 1545, 41, 1368,
  754, 1368, 42, 1545, 94, 1928, 1908, 1735, 1839, 1882, 1251, 1734, 1450, 1443, 1650, 1651, 859, 1660, 1660, 881, 858, 600, 348, 1442, 1737, 1442, 846, 1455, 846, 1441, 1449, 1441,
  1841, 1651, 1260, 1657, 1660, 616, 1259, 600, 854, 1650, 1651, 859, 1660, 1660, 881, 858, 600, 348, 853, 1460, 853, 151, 1107, 151, 594, 1099, 594, 1440, 1448, 1440, 587, 1094,
  587, 1439, 1091, 1439, 1458, 1742, 1458, 997, 1336, 997, 1096, 986, 1096, 1440, 1448, 1440, 587, 1094, 587, 1439, 1091, 1439, 1843, 1660, 1267, 1653, 1660, 873, 1266, 880, 869, 1659,
  1660, 620, 1660, 1660, 881, 619, 880, 155, 868, 1107, 868, 355, 1107, 355, 606, 998, 606, 1655, 1660, 879, 1657, 1660, 616, 878, 880, 361, 1659, 1660, 620, 1660, 1660, 881,
  619, 880, 155, 360, 1107, 360, 151, 1107, 151, 145, 998, 145, 605, 994, 605, 143, 994, 143, 867, 1334, 867, 1106, 1336, 1106, 997, 1336, 997, 996, 1335, 996, 605, 994,
  605, 143, 994, 143, 867, 1334, 867, 1837, 1447, 1439, 1739, 1740, 845, 1837, 1447, 1439, 599, 442, 506, 1333, 1333, 1329, 599, 442, 506, 1439, 1091, 1439, 845, 983, 845, 1439,
  1091, 1439, 1258, 442, 852, 1744, 1333, 990, 1258, 442, 852, 599, 442, 506, 1333, 1333, 1332, 599, 442, 506, 852, 989, 852, 990, 1331, 990, 852, 989, 852, 1439, 1091, 1439]

private def indexPart3 : List ℕ := [
  845, 983, 845, 1439, 1091, 1439, 1096, 986, 1096, 1329, 1330, 1329, 1096, 986, 1096, 1439, 1091, 1439, 845, 983, 845, 1439, 1091, 1439, 181, 1770, 11, 1704, 1178, 1369, 12, 1548,
  1, 1794, 1192, 1577, 777, 777, 1054, 1576, 770, 1575, 4, 1547, 13, 1046, 525, 1046, 32, 1545, 32, 1814, 796, 1609, 828, 288, 336, 1608, 329, 1607, 1211, 796, 790, 288,
  288, 132, 789, 329, 547, 1606, 1394, 1606, 121, 431, 121, 1604, 1064, 1604, 4, 1547, 13, 1046, 525, 1046, 34, 1545, 34, 1574, 1191, 1574, 541, 541, 956, 1572, 769, 1572,
  4, 1547, 13, 1046, 525, 1046, 42, 1545, 98, 1828, 288, 1639, 1228, 288, 810, 1638, 129, 1637, 833, 288, 342, 288, 288, 132, 341, 129, 125, 1220, 418, 1220, 275, 418,
  275, 1636, 975, 1636, 1239, 288, 821, 828, 288, 336, 820, 129, 571, 833, 288, 342, 288, 288, 132, 341, 129, 125, 570, 431, 570, 121, 431, 121, 819, 975, 819, 1220,
  418, 1220, 275, 418, 275, 1636, 969, 1636, 966, 424, 966, 420, 424, 420, 1075, 969, 1075, 1220, 418, 1220, 275, 418, 275, 1636, 1328, 1636, 36, 1546, 37, 1780, 1177, 1368,
  36, 1546, 37, 1573, 533, 1572, 540, 540, 1053, 1573, 533, 1572, 2, 1545, 41, 1368, 754, 1368, 42, 1545, 101, 1605, 112, 1604, 1400, 412, 1068, 1605, 112, 1604, 546, 112,
  788, 412, 412, 964, 546, 112, 788, 1604, 1064, 1604, 1068, 960, 1068, 1604, 1064, 1604, 2, 1545, 38, 1368, 754, 1368, 39, 1545, 40, 1572, 769, 1572, 498, 498, 1053, 1572,
  769, 1572, 2, 1545, 41, 1368, 754, 1368, 42, 1545, 112, 1243, 471, 1931, 2, 2, 1532, 1916, 1703, 1781, 470, 150, 1769, 9, 9, 1530, 1702, 1367, 1176, 1936, 1793, 1802,
  1047, 1047, 761, 1584, 1385, 1584, 188, 43, 1544, 18, 18, 1529, 1366, 1365, 753, 188, 43, 1544, 18, 18, 1529, 1366, 1365, 753, 1896, 1872, 1383, 1558, 1558, 760, 1058, 1384,
  1058, 1940, 1813, 1615, 1059, 1059, 324, 1644, 827, 1243, 1812, 1603, 1393, 1201, 1201, 958, 826, 335, 577, 1820, 1210, 1615, 271, 271, 324, 1243, 581, 1243, 1, 18, 1164, 13,
  18, 1529, 1045, 1353, 269, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1559, 1558, 528, 1558, 1558, 760, 105, 1049, 105, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269,
  1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1559, 1558, 528, 1558, 1558, 760, 105, 1049, 105, 1591, 1590, 549, 1590, 1590, 500, 959, 1066, 409, 1591, 1590, 957, 1590, 1590,
  1062, 959, 1066, 409, 1206, 781, 549, 781, 781, 500, 411, 963, 411, 1943, 1827, 1243, 1072, 1072, 126, 1833, 1227, 1243, 1826, 1635, 577, 1219, 1219, 428, 1226, 809, 577, 1646,
  832, 1243, 18, 18, 126, 1243, 581, 1243, 1634, 1633, 562, 1621, 1621, 967, 808, 560, 562, 1634, 1633, 562, 1621, 1621, 1327, 808, 560, 562, 1726, 1418, 972, 1073, 1073, 967,
  972, 1078, 972, 1835, 1238, 1243, 281, 281, 126, 1644, 827, 1243, 1237, 818, 577, 280, 280, 428, 826, 335, 577, 1646, 832, 1243, 18, 18, 126, 1243, 581, 1243, 435, 51,
  1889, 17, 17, 1761, 1869, 1361, 1379, 78, 53, 1543, 0, 0, 1887, 1364, 1360, 524, 1895, 1570, 1382, 1557, 1557, 758, 1057, 955, 1057, 78, 54, 1543, 0, 0, 1887, 1364,
  1360, 524, 78, 54, 1543, 0, 0, 1887, 1364, 1360, 524, 1871, 1792, 1190, 1894, 1894, 952, 539, 1051, 539, 1899, 1600, 1071, 1588, 1588, 107, 1081, 119, 435, 1874, 1811, 1392,
  1898, 1898, 1202, 576, 118, 430, 1405, 545, 1071, 410, 410, 107, 435, 58, 435, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 27, 0, 1528, 0, 0, 1887, 1352, 1866,
  407, 1786, 1894, 759, 1894, 1894, 952, 104, 1199, 104, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1786, 1894, 759, 1894]

private def indexPart4 : List ℕ := [
  1894, 952, 104, 1199, 104, 1806, 1898, 499, 1898, 1898, 323, 1065, 1203, 273, 1806, 1898, 1061, 1898, 1898, 1202, 1065, 1203, 408, 1204, 961, 499, 961, 961, 323, 273, 551, 273,
  1906, 1629, 435, 1619, 1619, 19, 1411, 557, 435, 1632, 1628, 417, 1903, 1903, 573, 559, 413, 417, 1083, 124, 435, 17, 17, 19, 435, 58, 435, 1632, 1628, 417, 1903, 1903,
  564, 559, 413, 417, 1632, 1628, 417, 1903, 1903, 1408, 559, 413, 417, 1417, 1074, 423, 1231, 1231, 564, 423, 419, 423, 1421, 568, 435, 425, 425, 19, 1081, 119, 435, 1236,
  816, 430, 973, 973, 573, 576, 118, 430, 1083, 124, 435, 17, 17, 19, 435, 58, 435, 1927, 1733, 1678, 978, 978, 373, 1838, 1250, 1680, 1732, 1438, 911, 1088, 1088, 182,
  1249, 844, 658, 1649, 857, 1291, 21, 21, 14, 1340, 471, 1340, 1437, 1436, 376, 1245, 1245, 29, 843, 586, 188, 1437, 1436, 376, 1245, 1245, 29, 843, 586, 188, 1741, 1457,
  1010, 589, 589, 31, 666, 469, 666, 1840, 1257, 1291, 292, 292, 14, 1656, 615, 1340, 1256, 851, 660, 291, 291, 69, 614, 150, 470, 1649, 857, 1291, 21, 21, 14, 1340,
  471, 1340, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 598, 133, 66, 133, 133, 13, 32, 190, 32, 1087, 1245, 11,
  1245, 1245, 29, 289, 436, 1, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 984, 589, 66, 589, 589, 31, 32, 190, 32, 592, 438, 68, 438, 438, 13, 441, 440,
  34, 592, 438, 68, 438, 438, 33, 441, 440, 34, 598, 133, 91, 133, 133, 13, 98, 194, 98, 1842, 1265, 1340, 297, 297, 41, 1652, 872, 1340, 1264, 866, 470, 296,
  296, 38, 871, 354, 470, 1658, 618, 1340, 3, 3, 41, 1340, 471, 1340, 865, 604, 200, 444, 444, 195, 353, 142, 200, 865, 604, 200, 444, 444, 195, 353, 142, 200,
  1466, 1105, 666, 445, 445, 202, 666, 469, 666, 1654, 877, 1340, 23, 23, 41, 1656, 615, 1340, 876, 359, 470, 9, 9, 38, 614, 150, 470, 1658, 618, 1340, 3, 3,
  41, 1340, 471, 1340, 131, 131, 1888, 0, 0, 1527, 1363, 1363, 1378, 48, 48, 1864, 22, 22, 1762, 1362, 1362, 1175, 1571, 1571, 1381, 1183, 1183, 527, 1052, 1052, 1056, 50,
  50, 1768, 0, 0, 1887, 1360, 1360, 752, 50, 50, 1768, 0, 0, 1887, 1360, 1360, 752, 1792, 1792, 1188, 1894, 1894, 952, 497, 1051, 497, 1602, 1602, 1070, 1200, 1200, 108,
  334, 334, 434, 1601, 1601, 1391, 1589, 1589, 1060, 120, 120, 429, 787, 787, 1070, 270, 270, 108, 131, 131, 434, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0,
  1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866,
  1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1898, 1898, 323, 1898, 1898, 323, 1203, 1203, 272, 1898, 1898, 1202, 1898, 1898, 1202, 1203, 1203, 542, 961, 961, 323,
  961, 961, 323, 272, 551, 272, 1631, 1631, 434, 1218, 1218, 55, 807, 807, 434, 1630, 1630, 429, 1620, 1620, 427, 558, 558, 429, 340, 340, 434, 5, 5, 55, 131, 131,
  434, 1628, 1628, 278, 1903, 1903, 564, 413, 413, 278, 1628, 1628, 416, 1903, 1903, 1408, 413, 413, 416, 1074, 1074, 278, 1231, 1231, 564, 278, 419, 278, 817, 817, 434, 279,
  279, 55, 334, 334, 434, 569, 569, 429, 426, 426, 427, 120, 120, 429, 340, 340, 434, 5, 5, 55, 131, 131, 434, 51, 51, 1863, 17, 17, 1761, 1361, 1361, 1174,
  53, 53, 1768, 0, 0, 1887, 1360, 1360, 752, 1570, 1570, 1189, 1557, 1557, 758, 538, 955, 538, 54, 54, 1768, 0, 0, 1887, 1360, 1360, 752, 54, 54, 1768, 0, 0]

private def indexPart5 : List ℕ := [
  1887, 1360, 1360, 752, 1792, 1792, 1188, 1894, 1894, 952, 497, 1051, 497, 1600, 1600, 550, 1588, 1588, 107, 119, 119, 89, 1811, 1811, 1390, 1898, 1898, 1202, 118, 118, 285, 545,
  545, 550, 410, 410, 107, 58, 58, 89, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952,
  319, 1199, 319, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1898, 1898,
  323, 1898, 1898, 323, 1203, 1203, 272, 1898, 1898, 1202, 1898, 1898, 1202, 1203, 1203, 542, 961, 961, 323, 961, 961, 323, 272, 551, 272, 1629, 1629, 89, 1619, 1619, 19, 557,
  557, 89, 1628, 1628, 285, 1903, 1903, 573, 413, 413, 285, 124, 124, 89, 17, 17, 19, 58, 58, 89, 1628, 1628, 278, 1903, 1903, 564, 413, 413, 278, 1628, 1628, 416,
  1903, 1903, 1408, 413, 413, 416, 1074, 1074, 278, 1231, 1231, 564, 278, 419, 278, 568, 568, 89, 425, 425, 19, 119, 119, 89, 816, 816, 285, 973, 973, 573, 118, 118,
  285, 124, 124, 89, 17, 17, 19, 58, 58, 89, 1435, 1435, 1736, 1086, 1086, 979, 842, 842, 1454, 1434, 1434, 1446, 1427, 1427, 1089, 585, 585, 1093, 347, 347, 991, 7,
  7, 59, 157, 157, 622, 1731, 1731, 1445, 1880, 1880, 1246, 841, 841, 982, 1731, 1731, 1445, 1880, 1880, 1246, 841, 841, 982, 1456, 1456, 1459, 1252, 1252, 590, 612, 612, 874,
  850, 850, 991, 290, 290, 59, 149, 149, 622, 593, 593, 1098, 437, 437, 439, 62, 62, 446, 347, 347, 991, 7, 7, 59, 157, 157, 622, 1880, 1880, 1246, 1880, 1880,
  1246, 980, 980, 588, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 344, 344, 293, 344, 344, 293, 507, 601, 507, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1880,
  1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1252, 1252, 590, 1252, 1252, 590, 591, 1097, 591, 987, 987, 293, 987, 987, 293, 596, 596, 507, 987, 987, 595, 987, 987, 595,
  596, 596, 597, 344, 344, 293, 344, 344, 293, 507, 601, 507, 864, 864, 622, 295, 295, 25, 352, 352, 622, 603, 603, 446, 443, 443, 146, 141, 141, 446, 154, 154,
  622, 0, 0, 25, 157, 157, 622, 863, 863, 608, 992, 992, 610, 140, 140, 608, 863, 863, 608, 992, 992, 1100, 140, 140, 608, 995, 995, 874, 609, 609, 610, 612,
  612, 874, 358, 358, 622, 8, 8, 25, 149, 149, 622, 144, 144, 446, 22, 22, 146, 62, 62, 446, 154, 154, 622, 0, 0, 25, 157, 157, 622, 1945, 1851, 1852,
  1108, 1108, 883, 1853, 1283, 1675, 1850, 1674, 1275, 1269, 1269, 623, 1282, 896, 900, 1676, 1476, 1676, 367, 452, 367, 1677, 1285, 1677, 1673, 1672, 889, 1337, 1337, 449, 895, 631,
  365, 1673, 1672, 889, 1337, 1337, 449, 895, 631, 365, 1112, 1475, 1112, 161, 633, 161, 1006, 1114, 1006, 1291, 661, 1291, 4, 4, 14, 1340, 471, 1340, 660, 659, 660, 69,
  90, 69, 470, 204, 470, 1291, 661, 1291, 4, 4, 14, 1340, 471, 1340, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10,
  162, 633, 162, 161, 633, 161, 63, 453, 63, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 162, 633, 162, 161, 633,
  161, 63, 453, 63, 68, 35, 68, 13, 35, 13, 34, 193, 34, 68, 96, 68, 33, 96, 33, 34, 193, 34, 91, 35, 91, 13, 35, 13, 98, 194, 98, 1681,
  664, 1340, 100, 100, 41, 1681, 664, 1340, 663, 199, 470, 92, 92, 38, 663, 199, 470, 1340, 471, 1340, 2, 2, 41, 1340, 471, 1340, 198, 72, 200, 99, 99, 195]

private def indexPart6 : List ℕ := [
  198, 72, 200, 198, 72, 200, 99, 99, 195, 198, 72, 200, 666, 469, 666, 201, 201, 202, 666, 469, 666, 1340, 471, 1340, 2, 2, 41, 1340, 471, 1340, 470, 204,
  470, 16, 16, 38, 470, 204, 470, 1340, 471, 1340, 2, 2, 41, 1340, 471, 1340, 1910, 1884, 1470, 1844, 1844, 1270, 1471, 1281, 1109, 1671, 1849, 627, 1909, 1909, 1000, 630,
  894, 159, 1111, 1474, 1111, 510, 1110, 510, 1005, 1113, 1005, 1671, 1849, 627, 1909, 1909, 1000, 630, 894, 159, 1671, 1849, 627, 1909, 1909, 1000, 630, 894, 159, 635, 1473, 635,
  366, 1284, 366, 455, 1004, 455, 1007, 1117, 1007, 302, 457, 302, 653, 465, 653, 1115, 1748, 1115, 641, 1479, 641, 464, 652, 464, 1007, 1117, 1007, 302, 457, 302, 653, 465,
  653, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 160, 1284, 160, 366, 1284, 366, 28, 636, 28, 1661, 1909, 448, 1909,
  1909, 1000, 450, 1002, 27, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 160, 1284, 160, 366, 1284, 366, 28, 636, 28, 301, 642, 301, 300, 642, 300, 169, 644, 169,
  456, 1479, 456, 641, 1479, 641, 169, 1116, 169, 301, 642, 301, 300, 642, 300, 172, 644, 172, 1481, 1121, 653, 1338, 1338, 178, 1481, 1121, 653, 461, 460, 303, 1480, 1480,
  650, 461, 460, 303, 653, 465, 653, 177, 177, 178, 653, 465, 653, 461, 460, 303, 1480, 1480, 646, 461, 460, 303, 461, 460, 303, 1480, 1480, 1118, 461, 460, 303, 463,
  649, 463, 646, 1122, 646, 463, 649, 463, 653, 465, 653, 177, 177, 178, 653, 465, 653, 464, 652, 464, 650, 1123, 650, 464, 652, 464, 653, 465, 653, 177, 177, 178,
  653, 465, 653, 1854, 1290, 1678, 306, 306, 373, 1679, 915, 1680, 1289, 908, 911, 305, 305, 182, 914, 381, 658, 1291, 661, 1291, 4, 4, 14, 1340, 471, 1340, 907, 655,
  376, 181, 181, 29, 380, 185, 188, 907, 655, 376, 181, 181, 29, 380, 185, 188, 1010, 1124, 1010, 31, 95, 31, 666, 469, 666, 1291, 661, 1291, 4, 4, 14, 1340,
  471, 1340, 660, 659, 660, 69, 90, 69, 470, 204, 470, 1291, 661, 1291, 4, 4, 14, 1340, 471, 1340, 304, 181, 11, 181, 181, 29, 12, 30, 1, 304, 181, 11,
  181, 181, 29, 12, 30, 1, 66, 35, 66, 13, 35, 13, 32, 190, 32, 304, 181, 11, 181, 181, 29, 12, 30, 1, 304, 181, 11, 181, 181, 29, 12, 30,
  1, 66, 95, 66, 31, 95, 31, 32, 190, 32, 68, 35, 68, 13, 35, 13, 34, 193, 34, 68, 96, 68, 33, 96, 33, 34, 193, 34, 91, 35, 91, 13,
  35, 13, 98, 194, 98, 1681, 664, 1340, 100, 100, 41, 1681, 664, 1340, 663, 199, 470, 92, 92, 38, 663, 199, 470, 1340, 471, 1340, 2, 2, 41, 1340, 471, 1340,
  198, 72, 200, 99, 99, 195, 198, 72, 200, 198, 72, 200, 99, 99, 195, 198, 72, 200, 666, 469, 666, 201, 201, 202, 666, 469, 666, 1340, 471, 1340, 2, 2,
  41, 1340, 471, 1340, 470, 204, 470, 16, 16, 38, 470, 204, 470, 1340, 471, 1340, 2, 2, 41, 1340, 471, 1340, 1243, 1931, 471, 1916, 1781, 1703, 2, 1532, 2, 1936,
  1802, 1793, 1584, 1584, 1385, 1047, 761, 1047, 470, 1769, 150, 1702, 1176, 1367, 9, 1530, 9, 1940, 1615, 1813, 1644, 1243, 827, 1059, 324, 1059, 1820, 1615, 1210, 1243, 1243, 581,
  271, 324, 271, 1812, 1393, 1603, 826, 577, 335, 1201, 958, 1201, 188, 1544, 43, 1366, 753, 1365, 18, 1529, 18, 1896, 1383, 1872, 1058, 1058, 1384, 1558, 760, 1558, 188, 1544,
  43, 1366, 753, 1365, 18, 1529, 18, 1943, 1243, 1827, 1833, 1243, 1227, 1072, 126, 1072, 1646, 1243, 832, 1243, 1243, 581, 18, 126, 18, 1826, 577, 1635, 1226, 577, 809, 1219]

private def indexPart7 : List ℕ := [
  428, 1219, 1835, 1243, 1238, 1644, 1243, 827, 281, 126, 281, 1646, 1243, 832, 1243, 1243, 581, 18, 126, 18, 1237, 577, 818, 826, 577, 335, 280, 428, 280, 1634, 562, 1633,
  808, 562, 560, 1621, 967, 1621, 1726, 972, 1418, 972, 972, 1078, 1073, 967, 1073, 1634, 562, 1633, 808, 562, 560, 1621, 1327, 1621, 1, 1164, 18, 1045, 269, 1353, 13, 1529,
  18, 1559, 528, 1558, 105, 105, 1049, 1558, 760, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1591, 549, 1590, 959, 409, 1066, 1590, 500, 1590, 1206, 549, 781, 411,
  411, 963, 781, 500, 781, 1591, 957, 1590, 959, 409, 1066, 1590, 1062, 1590, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1559, 528, 1558, 105, 105, 1049, 1558, 760, 1558,
  1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1927, 1678, 1733, 1838, 1680, 1250, 978, 373, 978, 1649, 1291, 857, 1340, 1340, 471, 21, 14, 21, 1732, 911, 1438, 1249, 658,
  844, 1088, 182, 1088, 1840, 1291, 1257, 1656, 1340, 615, 292, 14, 292, 1649, 1291, 857, 1340, 1340, 471, 21, 14, 21, 1256, 660, 851, 614, 470, 150, 291, 69, 291, 1437,
  376, 1436, 843, 188, 586, 1245, 29, 1245, 1741, 1010, 1457, 666, 666, 469, 589, 31, 589, 1437, 376, 1436, 843, 188, 586, 1245, 29, 1245, 1842, 1340, 1265, 1652, 1340, 872,
  297, 41, 297, 1658, 1340, 618, 1340, 1340, 471, 3, 41, 3, 1264, 470, 866, 871, 470, 354, 296, 38, 296, 1654, 1340, 877, 1656, 1340, 615, 23, 41, 23, 1658, 1340,
  618, 1340, 1340, 471, 3, 41, 3, 876, 470, 359, 614, 470, 150, 9, 38, 9, 865, 200, 604, 353, 200, 142, 444, 195, 444, 1466, 666, 1105, 666, 666, 469, 445,
  202, 445, 865, 200, 604, 353, 200, 142, 444, 195, 444, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 598, 66, 133, 32, 32, 190, 133, 13, 133, 1087, 11, 1245,
  289, 1, 436, 1245, 29, 1245, 592, 68, 438, 441, 34, 440, 438, 13, 438, 598, 91, 133, 98, 98, 194, 133, 13, 133, 592, 68, 438, 441, 34, 440, 438, 33,
  438, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 984, 66, 589, 32, 32, 190, 589, 31, 589, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 435, 1889, 51, 1869,
  1379, 1361, 17, 1761, 17, 1895, 1382, 1570, 1057, 1057, 955, 1557, 758, 1557, 78, 1543, 53, 1364, 524, 1360, 0, 1887, 0, 1899, 1071, 1600, 1081, 435, 119, 1588, 107, 1588,
  1405, 1071, 545, 435, 435, 58, 410, 107, 410, 1874, 1392, 1811, 576, 430, 118, 1898, 1202, 1898, 78, 1543, 54, 1364, 524, 1360, 0, 1887, 0, 1871, 1190, 1792, 539, 539,
  1051, 1894, 952, 1894, 78, 1543, 54, 1364, 524, 1360, 0, 1887, 0, 1906, 435, 1629, 1411, 435, 557, 1619, 19, 1619, 1083, 435, 124, 435, 435, 58, 17, 19, 17, 1632,
  417, 1628, 559, 417, 413, 1903, 573, 1903, 1421, 435, 568, 1081, 435, 119, 425, 19, 425, 1083, 435, 124, 435, 435, 58, 17, 19, 17, 1236, 430, 816, 576, 430, 118,
  973, 573, 973, 1632, 417, 1628, 559, 417, 413, 1903, 564, 1903, 1417, 423, 1074, 423, 423, 419, 1231, 564, 1231, 1632, 417, 1628, 559, 417, 413, 1903, 1408, 1903, 27, 1528,
  0, 1352, 407, 1866, 0, 1887, 0, 1786, 759, 1894, 104, 104, 1199, 1894, 952, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1806, 499, 1898, 1065, 273, 1203, 1898,
  323, 1898, 1204, 499, 961, 273, 273, 551, 961, 323, 961, 1806, 1061, 1898, 1065, 408, 1203, 1898, 1202, 1898, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1786, 759, 1894,
  104, 104, 1199, 1894, 952, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1945, 1852, 1851, 1853, 1675, 1283, 1108, 883, 1108, 1676, 1676, 1476, 1677, 1677, 1285, 367, 367]

private def indexPart8 : List ℕ := [
  452, 1850, 1275, 1674, 1282, 900, 896, 1269, 623, 1269, 1291, 1291, 661, 1340, 1340, 471, 4, 14, 4, 1291, 1291, 661, 1340, 1340, 471, 4, 14, 4, 660, 660, 659, 470,
  470, 204, 69, 69, 90, 1673, 889, 1672, 895, 365, 631, 1337, 449, 1337, 1112, 1112, 1475, 1006, 1006, 1114, 161, 161, 633, 1673, 889, 1672, 895, 365, 631, 1337, 449, 1337,
  1681, 1340, 664, 1681, 1340, 664, 100, 41, 100, 1340, 1340, 471, 1340, 1340, 471, 2, 41, 2, 663, 470, 199, 663, 470, 199, 92, 38, 92, 1340, 1340, 471, 1340, 1340,
  471, 2, 41, 2, 1340, 1340, 471, 1340, 1340, 471, 2, 41, 2, 470, 470, 204, 470, 470, 204, 16, 38, 16, 198, 200, 72, 198, 200, 72, 99, 195, 99, 666,
  666, 469, 666, 666, 469, 201, 202, 201, 198, 200, 72, 198, 200, 72, 99, 195, 99, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 162, 162, 633, 63, 63, 453,
  161, 161, 633, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 68, 68, 35, 34, 34, 193, 13, 13, 35, 91, 91, 35, 98, 98, 194, 13, 13, 35, 68, 68,
  96, 34, 34, 193, 33, 33, 96, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 162, 162, 633, 63, 63, 453, 161, 161, 633, 1268, 298, 1337, 299, 10, 451, 1337,
  449, 1337, 1854, 1678, 1290, 1679, 1680, 915, 306, 373, 306, 1291, 1291, 661, 1340, 1340, 471, 4, 14, 4, 1289, 911, 908, 914, 658, 381, 305, 182, 305, 1291, 1291, 661,
  1340, 1340, 471, 4, 14, 4, 1291, 1291, 661, 1340, 1340, 471, 4, 14, 4, 660, 660, 659, 470, 470, 204, 69, 69, 90, 907, 376, 655, 380, 188, 185, 181, 29,
  181, 1010, 1010, 1124, 666, 666, 469, 31, 31, 95, 907, 376, 655, 380, 188, 185, 181, 29, 181, 1681, 1340, 664, 1681, 1340, 664, 100, 41, 100, 1340, 1340, 471, 1340,
  1340, 471, 2, 41, 2, 663, 470, 199, 663, 470, 199, 92, 38, 92, 1340, 1340, 471, 1340, 1340, 471, 2, 41, 2, 1340, 1340, 471, 1340, 1340, 471, 2, 41, 2,
  470, 470, 204, 470, 470, 204, 16, 38, 16, 198, 200, 72, 198, 200, 72, 99, 195, 99, 666, 666, 469, 666, 666, 469, 201, 202, 201, 198, 200, 72, 198, 200,
  72, 99, 195, 99, 304, 11, 181, 12, 1, 30, 181, 29, 181, 66, 66, 35, 32, 32, 190, 13, 13, 35, 304, 11, 181, 12, 1, 30, 181, 29, 181, 68,
  68, 35, 34, 34, 193, 13, 13, 35, 91, 91, 35, 98, 98, 194, 13, 13, 35, 68, 68, 96, 34, 34, 193, 33, 33, 96, 304, 11, 181, 12, 1, 30,
  181, 29, 181, 66, 66, 95, 32, 32, 190, 31, 31, 95, 304, 11, 181, 12, 1, 30, 181, 29, 181, 1910, 1470, 1884, 1471, 1109, 1281, 1844, 1270, 1844, 1111, 1111,
  1474, 1005, 1005, 1113, 510, 510, 1110, 1671, 627, 1849, 630, 159, 894, 1909, 1000, 1909, 1007, 1007, 1117, 653, 653, 465, 302, 302, 457, 1007, 1007, 1117, 653, 653, 465, 302,
  302, 457, 1115, 1115, 1748, 464, 464, 652, 641, 641, 1479, 1671, 627, 1849, 630, 159, 894, 1909, 1000, 1909, 635, 635, 1473, 455, 455, 1004, 366, 366, 1284, 1671, 627, 1849,
  630, 159, 894, 1909, 1000, 1909, 1481, 653, 1121, 1481, 653, 1121, 1338, 178, 1338, 653, 653, 465, 653, 653, 465, 177, 178, 177, 461, 303, 460, 461, 303, 460, 1480, 650,
  1480, 653, 653, 465, 653, 653, 465, 177, 178, 177, 653, 653, 465, 653, 653, 465, 177, 178, 177, 464, 464, 652, 464, 464, 652, 650, 650, 1123, 461, 303, 460, 461,
  303, 460, 1480, 646, 1480, 463, 463, 649, 463, 463, 649, 646, 646, 1122, 461, 303, 460, 461, 303, 460, 1480, 1118, 1480, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909]

private def indexPart9 : List ℕ := [
  160, 160, 1284, 28, 28, 636, 366, 366, 1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 301, 301, 642, 169, 169, 644, 300, 300, 642, 301, 301, 642, 172, 172,
  644, 300, 300, 642, 456, 456, 1479, 169, 169, 1116, 641, 641, 1479, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 160, 160, 1284, 28, 28, 636, 366, 366, 1284, 1661,
  448, 1909, 450, 27, 1002, 1909, 1000, 1909, 131, 1888, 131, 1363, 1378, 1363, 0, 1527, 0, 1571, 1381, 1571, 1052, 1056, 1052, 1183, 527, 1183, 48, 1864, 48, 1362, 1175, 1362,
  22, 1762, 22, 1602, 1070, 1602, 334, 434, 334, 1200, 108, 1200, 787, 1070, 787, 131, 434, 131, 270, 108, 270, 1601, 1391, 1601, 120, 429, 120, 1589, 1060, 1589, 50, 1768,
  50, 1360, 752, 1360, 0, 1887, 0, 1792, 1188, 1792, 497, 497, 1051, 1894, 952, 1894, 50, 1768, 50, 1360, 752, 1360, 0, 1887, 0, 1631, 434, 1631, 807, 434, 807, 1218,
  55, 1218, 340, 434, 340, 131, 434, 131, 5, 55, 5, 1630, 429, 1630, 558, 429, 558, 1620, 427, 1620, 817, 434, 817, 334, 434, 334, 279, 55, 279, 340, 434, 340,
  131, 434, 131, 5, 55, 5, 569, 429, 569, 120, 429, 120, 426, 427, 426, 1628, 278, 1628, 413, 278, 413, 1903, 564, 1903, 1074, 278, 1074, 278, 278, 419, 1231, 564,
  1231, 1628, 416, 1628, 413, 416, 413, 1903, 1408, 1903, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866,
  951, 1866, 0, 1887, 0, 1898, 323, 1898, 1203, 272, 1203, 1898, 323, 1898, 961, 323, 961, 272, 272, 551, 961, 323, 961, 1898, 1202, 1898, 1203, 542, 1203, 1898, 1202, 1898,
  0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1435, 1736, 1435, 842, 1454,
  842, 1086, 979, 1086, 347, 991, 347, 157, 622, 157, 7, 59, 7, 1434, 1446, 1434, 585, 1093, 585, 1427, 1089, 1427, 850, 991, 850, 149, 622, 149, 290, 59, 290, 347,
  991, 347, 157, 622, 157, 7, 59, 7, 593, 1098, 593, 62, 446, 62, 437, 439, 437, 1731, 1445, 1731, 841, 982, 841, 1880, 1246, 1880, 1456, 1459, 1456, 612, 874, 612,
  1252, 590, 1252, 1731, 1445, 1731, 841, 982, 841, 1880, 1246, 1880, 864, 622, 864, 352, 622, 352, 295, 25, 295, 154, 622, 154, 157, 622, 157, 0, 25, 0, 603, 446,
  603, 141, 446, 141, 443, 146, 443, 358, 622, 358, 149, 622, 149, 8, 25, 8, 154, 622, 154, 157, 622, 157, 0, 25, 0, 144, 446, 144, 62, 446, 62, 22,
  146, 22, 863, 608, 863, 140, 608, 140, 992, 610, 992, 995, 874, 995, 612, 874, 612, 609, 610, 609, 863, 608, 863, 140, 608, 140, 992, 1100, 992, 1880, 1246, 1880,
  980, 588, 980, 1880, 1246, 1880, 344, 293, 344, 507, 507, 601, 344, 293, 344, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 987, 293, 987, 596, 507, 596, 987, 293,
  987, 344, 293, 344, 507, 507, 601, 344, 293, 344, 987, 595, 987, 596, 597, 596, 987, 595, 987, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 1252, 590, 1252, 591,
  591, 1097, 1252, 590, 1252, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 51, 1863, 51, 1361, 1174, 1361, 17, 1761, 17, 1570, 1189, 1570, 538, 538, 955, 1557, 758, 1557,
  53, 1768, 53, 1360, 752, 1360, 0, 1887, 0, 1600, 550, 1600, 119, 89, 119, 1588, 107, 1588, 545, 550, 545, 58, 89, 58, 410, 107, 410, 1811, 1390, 1811, 118, 285,
  118, 1898, 1202, 1898, 54, 1768, 54, 1360, 752, 1360, 0, 1887, 0, 1792, 1188, 1792, 497, 497, 1051, 1894, 952, 1894, 54, 1768, 54, 1360, 752, 1360, 0, 1887, 0, 1629]

private def indexPart10 : List ℕ := [
  89, 1629, 557, 89, 557, 1619, 19, 1619, 124, 89, 124, 58, 89, 58, 17, 19, 17, 1628, 285, 1628, 413, 285, 413, 1903, 573, 1903, 568, 89, 568, 119, 89, 119,
  425, 19, 425, 124, 89, 124, 58, 89, 58, 17, 19, 17, 816, 285, 816, 118, 285, 118, 973, 573, 973, 1628, 278, 1628, 413, 278, 413, 1903, 564, 1903, 1074, 278,
  1074, 278, 278, 419, 1231, 564, 1231, 1628, 416, 1628, 413, 416, 413, 1903, 1408, 1903, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894,
  952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1898, 323, 1898, 1203, 272, 1203, 1898, 323, 1898, 961, 323, 961, 272, 272, 551, 961, 323, 961, 1898, 1202, 1898,
  1203, 542, 1203, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887,
  0, 1084, 2, 1913, 97, 2, 1542, 1892, 1356, 1711, 40, 9, 1531, 9, 9, 1530, 1355, 1354, 749, 1921, 1047, 1713, 1569, 1047, 953, 1388, 1050, 1388, 168, 18, 1540, 53,
  18, 1539, 1359, 1353, 751, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1567, 1558, 767, 1566, 1558, 532, 321, 1049, 321, 1923, 1059, 1406, 1599, 1059, 501, 1423, 333, 1084,
  1592, 1201, 1063, 1201, 1201, 958, 332, 117, 122, 1720, 271, 1406, 962, 271, 501, 1084, 130, 1084, 308, 18, 1767, 15, 18, 1541, 1701, 1353, 1173, 1, 18, 1164, 18, 18,
  1529, 1045, 1353, 269, 1791, 1558, 1187, 1568, 1558, 768, 776, 1049, 776, 168, 18, 1540, 53, 18, 1539, 1359, 1353, 751, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1567,
  1558, 767, 1566, 1558, 532, 321, 1049, 321, 1810, 1590, 795, 1598, 1590, 328, 1399, 1066, 552, 1591, 1590, 957, 1590, 1590, 1062, 959, 1066, 409, 1209, 781, 795, 786, 781, 328,
  552, 963, 552, 1925, 1072, 1084, 1627, 1072, 432, 1723, 806, 1084, 1623, 1219, 122, 1219, 1219, 428, 805, 556, 122, 1425, 18, 1084, 503, 18, 432, 1084, 130, 1084, 1905, 1621,
  971, 1878, 1621, 1076, 1410, 804, 971, 1622, 1621, 415, 1621, 1621, 1327, 555, 804, 415, 1725, 1073, 971, 1416, 1073, 1076, 971, 970, 971, 1727, 281, 1084, 974, 281, 432, 1423,
  333, 1084, 813, 280, 122, 280, 280, 428, 332, 117, 122, 1425, 18, 1084, 503, 18, 432, 1084, 130, 1084, 287, 17, 1766, 128, 17, 1538, 1700, 1697, 1172, 27, 0, 1528,
  0, 0, 1887, 1352, 1866, 407, 1790, 1557, 1186, 1565, 1557, 766, 775, 1048, 775, 49, 0, 1535, 48, 0, 1765, 1357, 1866, 523, 27, 0, 1528, 0, 0, 1887, 1352, 1866,
  407, 1562, 1894, 530, 1789, 1894, 764, 106, 1199, 106, 1809, 1588, 794, 1597, 1588, 327, 825, 114, 287, 1806, 1898, 1061, 1898, 1898, 1202, 502, 331, 284, 1208, 410, 794, 785,
  410, 327, 287, 20, 287, 113, 0, 1537, 50, 0, 1536, 1358, 1866, 750, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1564, 1894, 765, 1563, 1894, 531, 320, 1199, 320,
  49, 0, 1535, 48, 0, 1765, 1357, 1866, 523, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1562, 1894, 530, 1789, 1894, 764, 106, 1199, 106, 1596, 1898, 326, 1595, 1898,
  111, 1067, 1203, 113, 1806, 1898, 1061, 1898, 1898, 1202, 1065, 1203, 408, 784, 961, 326, 544, 961, 111, 113, 551, 113, 1825, 1619, 287, 1626, 1619, 128, 1225, 801, 287, 1823,
  1903, 284, 1903, 1903, 573, 803, 965, 284, 831, 17, 287, 339, 17, 128, 287, 20, 287, 1877, 1903, 422, 1904, 1903, 968, 1224, 965, 422, 1823, 1903, 414, 1903, 1903, 1408,
  803, 965, 414, 1415, 1231, 422, 1414, 1231, 968, 422, 565, 422, 1235, 425, 287, 815, 425, 128, 825, 114, 287, 1232, 973, 284, 973, 973, 573, 502, 331, 284, 831, 17]

private def indexPart11 : List ℕ := [
  287, 339, 17, 128, 287, 20, 287, 1907, 978, 1482, 1433, 978, 512, 1738, 839, 1484, 1428, 1088, 372, 1088, 1088, 182, 838, 584, 186, 1462, 21, 1125, 505, 21, 97, 1292,
  42, 1292, 1431, 1245, 374, 1430, 1245, 183, 840, 436, 187, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 1095, 589, 189, 985, 589, 67, 191, 190, 191, 1743, 292, 1125,
  988, 292, 97, 1468, 148, 1292, 847, 291, 192, 291, 291, 69, 147, 61, 40, 1462, 21, 1125, 505, 21, 97, 1292, 42, 1292, 1730, 1245, 910, 1432, 1245, 375, 1248, 436,
  657, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 856, 133, 308, 346, 133, 15, 467, 190, 467, 1431, 1245, 374, 1430, 1245, 183, 840, 436, 187, 1087, 1245, 11, 1245,
  1245, 29, 289, 436, 1, 1095, 589, 189, 985, 589, 67, 191, 190, 191, 1255, 438, 308, 849, 438, 15, 1261, 440, 467, 592, 438, 68, 438, 438, 33, 441, 440, 34,
  856, 133, 308, 346, 133, 15, 467, 194, 467, 1745, 297, 1292, 993, 297, 309, 1464, 351, 1292, 861, 296, 40, 296, 296, 38, 350, 139, 40, 1469, 3, 1292, 447, 3,
  309, 1292, 42, 1292, 1463, 444, 665, 1263, 444, 468, 1102, 137, 665, 602, 444, 37, 444, 444, 195, 138, 137, 37, 1465, 445, 665, 1104, 445, 468, 665, 203, 665, 1467,
  23, 1292, 509, 23, 309, 1468, 148, 1292, 356, 9, 40, 9, 9, 38, 147, 61, 40, 1469, 3, 1292, 447, 3, 309, 1292, 42, 1292, 127, 0, 1534, 127, 0, 1534,
  1868, 1351, 1377, 22, 22, 1762, 22, 22, 1762, 1698, 1698, 1166, 1561, 1183, 763, 1561, 1183, 763, 1055, 954, 1055, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0,
  1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1594, 1200, 325, 1594, 1200, 325, 1080, 116, 433, 1589, 1589, 1060, 1589, 1589, 1060, 115,
  115, 283, 783, 270, 325, 783, 270, 325, 433, 57, 433, 43, 0, 1764, 43, 0, 1764, 1867, 1866, 1170, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1788, 1894, 762,
  1788, 1894, 762, 496, 1199, 496, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199,
  319, 1808, 1898, 109, 1808, 1898, 109, 1398, 1203, 274, 1898, 1898, 1202, 1898, 1898, 1202, 1203, 1203, 542, 782, 961, 109, 782, 961, 109, 274, 551, 274, 1625, 1218, 127, 1625,
  1218, 127, 1409, 554, 433, 1620, 1620, 283, 1620, 1620, 427, 802, 802, 283, 338, 5, 127, 338, 5, 127, 433, 57, 433, 1903, 1903, 276, 1903, 1903, 564, 965, 965, 276,
  1903, 1903, 561, 1903, 1903, 1408, 965, 965, 561, 1231, 1231, 276, 1231, 1231, 564, 276, 565, 276, 814, 279, 127, 814, 279, 127, 1080, 116, 433, 426, 426, 283, 426, 426,
  427, 115, 115, 283, 338, 5, 127, 338, 5, 127, 433, 57, 433, 45, 17, 1533, 45, 17, 1533, 1779, 1697, 1171, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1560,
  1557, 529, 1560, 1557, 529, 537, 1048, 537, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952,
  319, 1199, 319, 1593, 1588, 110, 1593, 1588, 110, 575, 114, 88, 1898, 1898, 1202, 1898, 1898, 1202, 331, 331, 282, 543, 410, 110, 543, 410, 110, 88, 20, 88, 43, 0,
  1764, 43, 0, 1764, 1867, 1866, 1170, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1788, 1894, 762, 1788, 1894, 762, 496, 1199, 496, 0, 0, 1887, 0, 0, 1887, 1866,
  1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1808, 1898, 109, 1808, 1898, 109, 1398, 1203, 274, 1898, 1898, 1202]

private def indexPart12 : List ℕ := [
  1898, 1898, 1202, 1203, 1203, 542, 782, 961, 109, 782, 961, 109, 274, 551, 274, 1624, 1619, 56, 1624, 1619, 56, 1223, 801, 88, 1903, 1903, 282, 1903, 1903, 573, 965, 965,
  282, 123, 17, 56, 123, 17, 56, 88, 20, 88, 1903, 1903, 276, 1903, 1903, 564, 965, 965, 276, 1903, 1903, 561, 1903, 1903, 1408, 965, 965, 561, 1231, 1231, 276, 1231,
  1231, 564, 276, 565, 276, 567, 425, 56, 567, 425, 56, 575, 114, 88, 973, 973, 282, 973, 973, 573, 331, 331, 282, 123, 17, 56, 123, 17, 56, 88, 20, 88,
  1429, 1086, 1090, 1429, 1086, 1090, 1451, 583, 1453, 1427, 1427, 1089, 1427, 1427, 1089, 837, 837, 981, 345, 7, 134, 345, 7, 134, 621, 26, 621, 1880, 1880, 1246, 1880, 1880,
  1246, 980, 980, 588, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1252, 1252, 590, 1252, 1252, 590, 508, 611, 508, 848, 290, 134, 848, 290, 134, 999, 60, 621, 437,
  437, 439, 437, 437, 439, 24, 24, 152, 345, 7, 134, 345, 7, 134, 621, 26, 621, 1881, 1880, 1444, 1881, 1880, 1444, 1648, 980, 1452, 1880, 1880, 1246, 1880, 1880, 1246,
  980, 980, 588, 504, 344, 294, 504, 344, 294, 860, 601, 860, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1252, 1252,
  590, 1252, 1252, 590, 591, 1097, 591, 1254, 987, 294, 1254, 987, 294, 1461, 596, 860, 987, 987, 595, 987, 987, 595, 596, 596, 597, 504, 344, 294, 504, 344, 294, 860,
  601, 860, 862, 295, 156, 862, 295, 156, 1101, 136, 621, 443, 443, 146, 443, 443, 146, 135, 135, 152, 153, 0, 156, 153, 0, 156, 621, 26, 621, 992, 992, 508,
  992, 992, 610, 349, 349, 508, 992, 992, 607, 992, 992, 1100, 349, 349, 607, 609, 609, 508, 609, 609, 610, 508, 611, 508, 357, 8, 156, 357, 8, 156, 999, 60,
  621, 22, 22, 146, 22, 22, 146, 24, 24, 152, 153, 0, 156, 153, 0, 156, 621, 26, 621, 1929, 1108, 1746, 1670, 1108, 1001, 1747, 891, 1472, 1662, 1269, 882, 1269,
  1269, 623, 890, 628, 362, 1477, 452, 1477, 511, 452, 511, 1478, 637, 1478, 1668, 1337, 887, 1667, 1337, 626, 893, 451, 364, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10,
  370, 633, 370, 166, 633, 166, 168, 453, 168, 1125, 4, 1125, 97, 4, 97, 1292, 42, 1292, 192, 90, 192, 69, 90, 69, 40, 39, 40, 1125, 4, 1125, 97, 4,
  97, 1292, 42, 1292, 1848, 1337, 1274, 1669, 1337, 888, 1280, 451, 899, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 903, 633, 903, 371, 633, 371, 640, 453, 640, 1668,
  1337, 887, 1667, 1337, 626, 893, 451, 364, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 370, 633, 370, 166, 633, 166, 168, 453, 168, 308, 35, 308, 15, 35, 15,
  467, 193, 467, 68, 96, 68, 33, 96, 33, 34, 193, 34, 308, 35, 308, 15, 35, 15, 467, 194, 467, 1485, 100, 1292, 1011, 100, 309, 1485, 197, 1292, 196, 71,
  40, 92, 92, 38, 196, 71, 40, 1292, 2, 1292, 309, 2, 309, 1292, 42, 1292, 1012, 36, 665, 1126, 99, 468, 1012, 36, 665, 70, 36, 37, 99, 99, 195, 70,
  36, 37, 665, 201, 665, 468, 201, 468, 665, 203, 665, 1292, 2, 1292, 309, 2, 309, 1292, 42, 1292, 40, 16, 40, 16, 16, 38, 40, 39, 40, 1292, 2, 1292,
  309, 2, 309, 1292, 42, 1292, 1847, 1844, 1273, 1666, 1844, 886, 1279, 1276, 898, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 902, 1110, 902, 369, 1110, 369, 639, 1003,
  639, 1663, 1909, 624, 1846, 1909, 884, 629, 1002, 158, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 164, 1284, 164, 163, 1284, 163, 64, 636, 64, 643, 457, 643, 171]

private def indexPart13 : List ℕ := [
  457, 171, 466, 180, 466, 456, 1479, 456, 641, 1479, 641, 169, 651, 169, 643, 457, 643, 171, 457, 171, 466, 180, 466, 1665, 1909, 885, 1664, 1909, 625, 892, 1002, 363,
  1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 368, 1284, 368, 165, 1284, 165, 167, 636, 167, 1663, 1909, 624, 1846, 1909, 884, 629, 1002, 158, 1661, 1909, 448, 1909, 1909,
  1000, 450, 1002, 27, 164, 1284, 164, 163, 1284, 163, 64, 636, 64, 170, 642, 170, 65, 642, 65, 173, 644, 173, 456, 1479, 456, 641, 1479, 641, 169, 1116, 169, 170,
  642, 170, 65, 642, 65, 173, 644, 173, 1286, 1008, 466, 1339, 1338, 179, 1286, 1008, 466, 459, 645, 174, 1480, 1480, 650, 459, 645, 174, 466, 177, 466, 179, 177, 179,
  466, 180, 466, 1120, 645, 462, 1749, 1480, 647, 1120, 645, 462, 459, 645, 174, 1480, 1480, 1118, 459, 645, 174, 462, 648, 462, 647, 1122, 647, 462, 648, 462, 466, 177,
  466, 179, 177, 179, 466, 180, 466, 176, 651, 176, 650, 1123, 650, 176, 651, 176, 466, 177, 466, 179, 177, 179, 466, 180, 466, 1750, 306, 1482, 1009, 306, 512, 1483,
  378, 1484, 904, 305, 372, 305, 305, 182, 377, 184, 186, 1125, 4, 1125, 97, 4, 97, 1292, 42, 1292, 905, 181, 374, 654, 181, 183, 379, 30, 187, 304, 181, 11,
  181, 181, 29, 12, 30, 1, 189, 95, 189, 67, 95, 67, 191, 190, 191, 1125, 4, 1125, 97, 4, 97, 1292, 42, 1292, 192, 90, 192, 69, 90, 69, 40, 39,
  40, 1125, 4, 1125, 97, 4, 97, 1292, 42, 1292, 1288, 181, 910, 906, 181, 375, 913, 30, 657, 304, 181, 11, 181, 181, 29, 12, 30, 1, 308, 35, 308, 15,
  35, 15, 467, 190, 467, 905, 181, 374, 654, 181, 183, 379, 30, 187, 304, 181, 11, 181, 181, 29, 12, 30, 1, 189, 95, 189, 67, 95, 67, 191, 190, 191,
  308, 35, 308, 15, 35, 15, 467, 193, 467, 68, 96, 68, 33, 96, 33, 34, 193, 34, 308, 35, 308, 15, 35, 15, 467, 194, 467, 1485, 100, 1292, 1011, 100,
  309, 1485, 197, 1292, 196, 71, 40, 92, 92, 38, 196, 71, 40, 1292, 2, 1292, 309, 2, 309, 1292, 42, 1292, 1012, 36, 665, 1126, 99, 468, 1012, 36, 665, 70,
  36, 37, 99, 99, 195, 70, 36, 37, 665, 201, 665, 468, 201, 468, 665, 203, 665, 1292, 2, 1292, 309, 2, 309, 1292, 42, 1292, 40, 16, 40, 16, 16, 38,
  40, 39, 40, 1292, 2, 1292, 309, 2, 309, 1292, 42, 1292, 205, 2, 1763, 2, 2, 1532, 1699, 1356, 1169, 40, 9, 1531, 9, 9, 1530, 1355, 1354, 749, 1787, 1047,
  1185, 1047, 1047, 761, 774, 1050, 774, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1559, 1558, 528, 1558, 1558, 760, 105,
  1049, 105, 1807, 1059, 793, 1059, 1059, 324, 824, 333, 286, 1592, 1201, 1063, 1201, 1201, 958, 332, 117, 122, 1207, 271, 793, 271, 271, 324, 286, 130, 286, 1, 18, 1164,
  13, 18, 1529, 1045, 1353, 269, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1559, 1558, 528, 1558, 1558, 760, 105, 1049, 105, 1, 18, 1164, 18, 18, 1529, 1045, 1353,
  269, 1, 18, 1164, 18, 18, 1529, 1045, 1353, 269, 1559, 1558, 528, 1558, 1558, 760, 105, 1049, 105, 1591, 1590, 549, 1590, 1590, 500, 959, 1066, 409, 1591, 1590, 957, 1590,
  1590, 1062, 959, 1066, 409, 1206, 781, 549, 781, 781, 500, 411, 963, 411, 1824, 1072, 286, 1072, 1072, 126, 1222, 806, 286, 1623, 1219, 122, 1219, 1219, 428, 805, 556, 122,
  830, 18, 286, 18, 18, 126, 286, 130, 286, 1622, 1621, 415, 1621, 1621, 967, 555, 804, 415, 1622, 1621, 415, 1621, 1621, 1327, 555, 804, 415, 1413, 1073, 421, 1073, 1073]

private def indexPart14 : List ℕ := [
  967, 421, 970, 421, 1234, 281, 286, 281, 281, 126, 824, 333, 286, 813, 280, 122, 280, 280, 428, 332, 117, 122, 830, 18, 286, 18, 18, 126, 286, 130, 286, 87,
  17, 1862, 17, 17, 1761, 1778, 1697, 1168, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1870, 1557, 1184, 1557, 1557, 758, 536, 1048, 536, 27, 0, 1528, 0, 0, 1887,
  1352, 1866, 407, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1786, 1894, 759, 1894, 1894, 952, 104, 1199, 104, 1873, 1588, 548, 1588, 1588, 107, 574, 114, 87, 1806, 1898,
  1061, 1898, 1898, 1202, 502, 331, 284, 1205, 410, 548, 410, 410, 107, 87, 20, 87, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 27, 0, 1528, 0, 0, 1887, 1352,
  1866, 407, 1786, 1894, 759, 1894, 1894, 952, 104, 1199, 104, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 27, 0, 1528, 0, 0, 1887, 1352, 1866, 407, 1786, 1894, 759,
  1894, 1894, 952, 104, 1199, 104, 1806, 1898, 499, 1898, 1898, 323, 1065, 1203, 273, 1806, 1898, 1061, 1898, 1898, 1202, 1065, 1203, 408, 1204, 961, 499, 961, 961, 323, 273, 551,
  273, 1876, 1619, 87, 1619, 1619, 19, 1221, 801, 87, 1823, 1903, 284, 1903, 1903, 573, 803, 965, 284, 578, 17, 87, 17, 17, 19, 87, 20, 87, 1823, 1903, 277, 1903,
  1903, 564, 803, 965, 277, 1823, 1903, 414, 1903, 1903, 1408, 803, 965, 414, 1412, 1231, 277, 1231, 1231, 564, 277, 565, 277, 1233, 425, 87, 425, 425, 19, 574, 114, 87,
  1232, 973, 284, 973, 973, 573, 502, 331, 284, 578, 17, 87, 17, 17, 19, 87, 20, 87, 1729, 978, 909, 978, 978, 373, 1247, 839, 656, 1428, 1088, 372, 1088, 1088,
  182, 838, 584, 186, 855, 21, 307, 21, 21, 14, 205, 42, 205, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 984,
  589, 66, 589, 589, 31, 32, 190, 32, 1253, 292, 307, 292, 292, 14, 613, 148, 205, 847, 291, 192, 291, 291, 69, 147, 61, 40, 855, 21, 307, 21, 21, 14,
  205, 42, 205, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 598, 133, 66, 133, 133, 13, 32, 190, 32, 1087, 1245,
  11, 1245, 1245, 29, 289, 436, 1, 1087, 1245, 11, 1245, 1245, 29, 289, 436, 1, 984, 589, 66, 589, 589, 31, 32, 190, 32, 592, 438, 68, 438, 438, 13, 441,
  440, 34, 592, 438, 68, 438, 438, 33, 441, 440, 34, 598, 133, 91, 133, 133, 13, 98, 194, 98, 1262, 297, 205, 297, 297, 41, 870, 351, 205, 861, 296, 40,
  296, 296, 38, 350, 139, 40, 617, 3, 205, 3, 3, 41, 205, 42, 205, 602, 444, 37, 444, 444, 195, 138, 137, 37, 602, 444, 37, 444, 444, 195, 138, 137,
  37, 1103, 445, 101, 445, 445, 202, 101, 203, 101, 875, 23, 205, 23, 23, 41, 613, 148, 205, 356, 9, 40, 9, 9, 38, 147, 61, 40, 617, 3, 205, 3,
  3, 41, 205, 42, 205, 0, 0, 1527, 0, 0, 1527, 1351, 1351, 1167, 22, 22, 1762, 22, 22, 1762, 1698, 1698, 1166, 1183, 1183, 527, 1183, 1183, 527, 535, 954, 535,
  0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1200, 1200, 108, 1200, 1200,
  108, 116, 116, 86, 1589, 1589, 1060, 1589, 1589, 1060, 115, 115, 283, 270, 270, 108, 270, 270, 108, 57, 57, 86, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0,
  0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887]

private def indexPart15 : List ℕ := [
  1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1898, 1898, 323, 1898, 1898, 323, 1203, 1203, 272, 1898, 1898, 1202, 1898, 1898, 1202, 1203, 1203, 542, 961, 961,
  323, 961, 961, 323, 272, 551, 272, 1218, 1218, 55, 1218, 1218, 55, 554, 554, 86, 1620, 1620, 283, 1620, 1620, 427, 802, 802, 283, 5, 5, 55, 5, 5, 55, 57,
  57, 86, 1903, 1903, 276, 1903, 1903, 564, 965, 965, 276, 1903, 1903, 561, 1903, 1903, 1408, 965, 965, 561, 1231, 1231, 276, 1231, 1231, 564, 276, 565, 276, 279, 279, 55,
  279, 279, 55, 116, 116, 86, 426, 426, 283, 426, 426, 427, 115, 115, 283, 5, 5, 55, 5, 5, 55, 57, 57, 86, 6, 17, 1761, 17, 17, 1761, 1697, 1697,
  1165, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1557, 1557, 758, 1557, 1557, 758, 495, 1048, 495, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0,
  0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1588, 1588, 107, 1588, 1588, 107, 114, 114, 6, 1898, 1898, 1202, 1898, 1898, 1202, 331, 331, 282,
  410, 410, 107, 410, 410, 107, 6, 20, 6, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894,
  952, 319, 1199, 319, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 0, 0, 1887, 0, 0, 1887, 1866, 1866, 951, 1894, 1894, 952, 1894, 1894, 952, 319, 1199, 319, 1898,
  1898, 323, 1898, 1898, 323, 1203, 1203, 272, 1898, 1898, 1202, 1898, 1898, 1202, 1203, 1203, 542, 961, 961, 323, 961, 961, 323, 272, 551, 272, 1619, 1619, 6, 1619, 1619, 19,
  801, 801, 6, 1903, 1903, 282, 1903, 1903, 573, 965, 965, 282, 17, 17, 6, 17, 17, 19, 6, 20, 6, 1903, 1903, 276, 1903, 1903, 564, 965, 965, 276, 1903, 1903,
  561, 1903, 1903, 1408, 965, 965, 561, 1231, 1231, 276, 1231, 1231, 564, 276, 565, 276, 425, 425, 6, 425, 425, 19, 114, 114, 6, 973, 973, 282, 973, 973, 573, 331,
  331, 282, 17, 17, 6, 17, 17, 19, 6, 20, 6, 1086, 1086, 979, 1086, 1086, 979, 583, 583, 1092, 1427, 1427, 1089, 1427, 1427, 1089, 837, 837, 981, 7, 7, 59,
  7, 7, 59, 26, 26, 93, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1252, 1252, 590, 1252, 1252, 590, 508, 611,
  508, 290, 290, 59, 290, 290, 59, 60, 60, 93, 437, 437, 439, 437, 437, 439, 24, 24, 152, 7, 7, 59, 7, 7, 59, 26, 26, 93, 1880, 1880, 1246, 1880,
  1880, 1246, 980, 980, 588, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 344, 344, 293, 344, 344, 293, 507, 601, 507, 1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588,
  1880, 1880, 1246, 1880, 1880, 1246, 980, 980, 588, 1252, 1252, 590, 1252, 1252, 590, 591, 1097, 591, 987, 987, 293, 987, 987, 293, 596, 596, 507, 987, 987, 595, 987, 987,
  595, 596, 596, 597, 344, 344, 293, 344, 344, 293, 507, 601, 507, 295, 295, 25, 295, 295, 25, 136, 136, 93, 443, 443, 146, 443, 443, 146, 135, 135, 152, 0,
  0, 25, 0, 0, 25, 26, 26, 93, 992, 992, 508, 992, 992, 610, 349, 349, 508, 992, 992, 607, 992, 992, 1100, 349, 349, 607, 609, 609, 508, 609, 609, 610,
  508, 611, 508, 8, 8, 25, 8, 8, 25, 60, 60, 93, 22, 22, 146, 22, 22, 146, 24, 24, 152, 0, 0, 25, 0, 0, 25, 26, 26, 93, 1845, 1108,
  1272, 1108, 1108, 883, 1278, 891, 897, 1662, 1269, 882, 1269, 1269, 623, 890, 628, 362, 901, 452, 901, 367, 452, 367, 638, 637, 638, 1268, 1337, 298, 1337, 1337, 449, 299]

private def indexPart16 : List ℕ := [
  451, 10, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 162, 633, 162, 161, 633, 161, 63, 453, 63, 307, 4, 307, 4, 4, 14, 205, 42, 205, 192, 90, 192,
  69, 90, 69, 40, 39, 40, 307, 4, 307, 4, 4, 14, 205, 42, 205, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 1268, 1337, 298, 1337, 1337, 449, 299, 451,
  10, 162, 633, 162, 161, 633, 161, 63, 453, 63, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 1268, 1337, 298, 1337, 1337, 449, 299, 451, 10, 162, 633, 162, 161,
  633, 161, 63, 453, 63, 68, 35, 68, 13, 35, 13, 34, 193, 34, 68, 96, 68, 33, 96, 33, 34, 193, 34, 91, 35, 91, 13, 35, 13, 98, 194, 98,
  662, 100, 205, 100, 100, 41, 662, 197, 205, 196, 71, 40, 92, 92, 38, 196, 71, 40, 205, 2, 205, 2, 2, 41, 205, 42, 205, 70, 36, 37, 99, 99,
  195, 70, 36, 37, 70, 36, 37, 99, 99, 195, 70, 36, 37, 101, 201, 101, 201, 201, 202, 101, 203, 101, 205, 2, 205, 2, 2, 41, 205, 42, 205, 40,
  16, 40, 16, 16, 38, 40, 39, 40, 205, 2, 205, 2, 2, 41, 205, 42, 205, 1883, 1844, 1271, 1844, 1844, 1270, 1277, 1276, 632, 1661, 1909, 448, 1909, 1909, 1000,
  450, 1002, 27, 634, 1110, 634, 510, 1110, 510, 454, 1003, 454, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 160, 1284,
  160, 366, 1284, 366, 28, 636, 28, 458, 457, 458, 302, 457, 302, 94, 180, 94, 456, 1479, 456, 641, 1479, 641, 169, 651, 169, 458, 457, 458, 302, 457, 302, 94,
  180, 94, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 160, 1284, 160, 366, 1284, 366, 28, 636, 28, 1661, 1909, 448,
  1909, 1909, 1000, 450, 1002, 27, 1661, 1909, 448, 1909, 1909, 1000, 450, 1002, 27, 160, 1284, 160, 366, 1284, 366, 28, 636, 28, 301, 642, 301, 300, 642, 300, 169, 644,
  169, 456, 1479, 456, 641, 1479, 641, 169, 1116, 169, 301, 642, 301, 300, 642, 300, 172, 644, 172, 1119, 1008, 94, 1338, 1338, 178, 1119, 1008, 94, 459, 645, 174, 1480,
  1480, 650, 459, 645, 174, 94, 177, 94, 177, 177, 178, 94, 180, 94, 459, 645, 174, 1480, 1480, 646, 459, 645, 174, 459, 645, 174, 1480, 1480, 1118, 459, 645, 174,
  175, 648, 175, 646, 1122, 646, 175, 648, 175, 94, 177, 94, 177, 177, 178, 94, 180, 94, 176, 651, 176, 650, 1123, 650, 176, 651, 176, 94, 177, 94, 177, 177,
  178, 94, 180, 94, 1287, 306, 909, 306, 306, 373, 912, 378, 656, 904, 305, 372, 305, 305, 182, 377, 184, 186, 307, 4, 307, 4, 4, 14, 205, 42, 205, 304,
  181, 11, 181, 181, 29, 12, 30, 1, 304, 181, 11, 181, 181, 29, 12, 30, 1, 66, 95, 66, 31, 95, 31, 32, 190, 32, 307, 4, 307, 4, 4, 14,
  205, 42, 205, 192, 90, 192, 69, 90, 69, 40, 39, 40, 307, 4, 307, 4, 4, 14, 205, 42, 205, 304, 181, 11, 181, 181, 29, 12, 30, 1, 304, 181,
  11, 181, 181, 29, 12, 30, 1, 66, 35, 66, 13, 35, 13, 32, 190, 32, 304, 181, 11, 181, 181, 29, 12, 30, 1, 304, 181, 11, 181, 181, 29, 12,
  30, 1, 66, 95, 66, 31, 95, 31, 32, 190, 32, 68, 35, 68, 13, 35, 13, 34, 193, 34, 68, 96, 68, 33, 96, 33, 34, 193, 34, 91, 35, 91,
  13, 35, 13, 98, 194, 98, 662, 100, 205, 100, 100, 41, 662, 197, 205, 196, 71, 40, 92, 92, 38, 196, 71, 40, 205, 2, 205, 2, 2, 41, 205, 42]

private def indexPart17 : List ℕ := [
  205, 70, 36, 37, 99, 99, 195, 70, 36, 37, 70, 36, 37, 99, 99, 195, 70, 36, 37, 101, 201, 101, 201, 201, 202, 101, 203, 101, 205, 2, 205, 2,
  2, 41, 205, 42, 205, 40, 16, 40, 16, 16, 38, 40, 39, 40, 205, 2, 205, 2, 2, 41, 205, 42, 205, 1930, 1695, 1751, 1696, 1695, 1014, 1491, 1752, 1491,
  1912, 1694, 1486, 1694, 1694, 1296, 1130, 1490, 1130, 1753, 936, 1492, 1016, 936, 514, 1494, 1493, 1494, 1692, 1689, 923, 1691, 1689, 671, 384, 1127, 384, 1690, 1689, 670, 1689, 1689,
  922, 208, 1127, 208, 934, 933, 389, 677, 933, 214, 216, 1018, 216, 1498, 396, 1499, 516, 396, 473, 1505, 1143, 1505, 1754, 1020, 1497, 1020, 1020, 1135, 1142, 1030, 1142, 1498,
  396, 1499, 516, 396, 473, 1505, 1143, 1505, 1861, 1689, 1295, 1693, 1689, 924, 926, 1127, 926, 1690, 1689, 670, 1689, 1689, 922, 208, 1127, 208, 1299, 933, 938, 935, 933, 390,
  680, 1018, 680, 1692, 1689, 923, 1691, 1689, 671, 384, 1127, 384, 1690, 1689, 670, 1689, 1689, 922, 208, 1127, 208, 934, 933, 389, 677, 933, 214, 216, 1018, 216, 940, 515,
  685, 395, 515, 225, 941, 1341, 941, 1496, 1133, 1134, 1133, 1133, 1023, 1024, 1341, 1024, 940, 515, 685, 395, 515, 225, 941, 1342, 941, 1504, 230, 1505, 477, 230, 519, 1505,
  1143, 1505, 1503, 476, 1142, 476, 476, 1029, 1142, 1030, 1142, 1504, 230, 1505, 477, 230, 519, 1505, 1143, 1505, 1501, 1027, 1141, 1140, 1027, 1028, 1141, 1345, 1141, 1756, 1343, 1025,
  1343, 1343, 1344, 1025, 1345, 1025, 1501, 1027, 1141, 1140, 1027, 1028, 1141, 1346, 1141, 1504, 230, 1505, 477, 230, 519, 1505, 1143, 1505, 1503, 476, 1142, 476, 476, 1029, 1142, 1030,
  1142, 1504, 230, 1505, 477, 230, 519, 1505, 1143, 1505, 1860, 1856, 1294, 1688, 1856, 921, 925, 1487, 925, 1858, 1911, 918, 1911, 1911, 1013, 206, 1297, 206, 1298, 928, 937, 932,
  928, 388, 679, 1017, 679, 1685, 1911, 668, 1859, 1911, 919, 207, 1297, 207, 1858, 1911, 918, 1911, 1911, 1013, 206, 1297, 206, 675, 1015, 212, 930, 1015, 211, 73, 678, 73,
  939, 218, 684, 394, 218, 224, 479, 233, 479, 1495, 1300, 1022, 1300, 1300, 681, 683, 696, 683, 939, 218, 684, 394, 218, 224, 479, 233, 479, 1687, 1911, 920, 1686, 1911,
  669, 383, 1297, 383, 1858, 1911, 918, 1911, 1911, 1013, 206, 1297, 206, 931, 1015, 387, 676, 1015, 213, 215, 678, 215, 1685, 1911, 668, 1859, 1911, 919, 207, 1297, 207, 1858,
  1911, 918, 1911, 1911, 1013, 206, 1297, 206, 675, 1015, 212, 930, 1015, 211, 73, 678, 73, 393, 391, 223, 221, 391, 75, 227, 686, 227, 1495, 1300, 1022, 1300, 1300, 681,
  683, 1136, 683, 393, 391, 223, 221, 391, 75, 227, 686, 227, 698, 44, 479, 229, 44, 232, 479, 233, 479, 1502, 693, 688, 693, 693, 694, 688, 696, 688, 698, 44,
  479, 229, 44, 232, 479, 233, 479, 1139, 689, 474, 1026, 689, 691, 474, 692, 474, 1755, 1500, 688, 1500, 1500, 1137, 688, 1138, 688, 1139, 689, 474, 1026, 689, 691, 474,
  692, 474, 698, 44, 479, 229, 44, 232, 479, 233, 479, 1502, 693, 943, 693, 693, 694, 943, 696, 943, 698, 44, 479, 229, 44, 232, 479, 233, 479, 1885, 1148, 1524,
  1302, 1148, 491, 1760, 1525, 1760, 1757, 1034, 1042, 1034, 1034, 490, 1160, 1043, 1160, 1511, 236, 1526, 485, 236, 317, 1886, 1326, 1886, 1146, 700, 259, 1033, 700, 85, 262, 261,
  262, 1032, 700, 84, 700, 700, 51, 52, 261, 52, 705, 480, 264, 481, 480, 53, 405, 738, 405, 1511, 236, 1526, 485, 236, 317, 1886, 1326, 1886, 1510, 484, 1161, 484,
  484, 493, 1325, 747, 1325, 1511, 236, 1526, 485, 236, 317, 1886, 1326, 1886, 1507, 700, 737, 1147, 700, 260, 950, 261, 950, 1032, 700, 84, 700, 700, 51, 52, 261, 52]

private def indexPart18 : List ℕ := [
  710, 314, 494, 235, 314, 54, 1044, 738, 1044, 1146, 700, 259, 1033, 700, 85, 262, 261, 262, 1032, 700, 84, 700, 700, 51, 52, 261, 52, 705, 480, 264, 481, 480,
  53, 405, 738, 405, 710, 314, 494, 235, 314, 54, 1044, 739, 1044, 1150, 483, 492, 483, 483, 266, 740, 739, 740, 710, 314, 494, 235, 314, 54, 1044, 1162, 1044, 1758,
  241, 1886, 520, 241, 748, 1886, 1326, 1886, 1515, 315, 1325, 315, 315, 746, 1325, 747, 1325, 1758, 241, 1886, 520, 241, 748, 1886, 1326, 1886, 1513, 712, 1324, 1037, 712, 745,
  1324, 742, 1324, 1512, 944, 743, 944, 944, 741, 743, 742, 743, 1513, 712, 1324, 1037, 712, 745, 1324, 1163, 1324, 1758, 241, 1886, 520, 241, 748, 1886, 1326, 1886, 1515, 315,
  1325, 315, 315, 746, 1325, 747, 1325, 1758, 241, 1886, 520, 241, 748, 1886, 1326, 1886, 1684, 1683, 917, 1684, 1683, 917, 1129, 1489, 1129, 1857, 1857, 1293, 1857, 1857, 1293, 1128,
  1488, 1128, 929, 674, 386, 929, 674, 386, 1019, 1131, 1019, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 1015, 1015, 385,
  1015, 1015, 385, 310, 678, 310, 392, 220, 222, 392, 220, 222, 699, 478, 699, 1132, 1132, 1021, 1132, 1132, 1021, 697, 697, 942, 392, 220, 222, 392, 220, 222, 699, 478,
  699, 1855, 1911, 916, 1855, 1911, 916, 513, 1297, 513, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 927, 1015, 209, 927, 1015, 209, 311, 678, 311, 1911, 1911, 1013, 1911,
  1911, 1013, 382, 1297, 382, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 1015, 1015, 385, 1015, 1015, 385, 310, 678, 310, 217, 391, 43, 217, 391, 43, 226, 686, 226,
  1300, 1300, 681, 1300, 1300, 681, 682, 1136, 682, 217, 391, 43, 217, 391, 43, 226, 686, 226, 228, 77, 231, 228, 77, 231, 699, 478, 699, 475, 475, 695, 475, 475,
  695, 697, 697, 942, 228, 77, 231, 228, 77, 231, 699, 478, 699, 689, 689, 517, 689, 689, 690, 517, 692, 517, 1500, 1500, 687, 1500, 1500, 1137, 687, 1138, 687, 689,
  689, 517, 689, 689, 690, 517, 692, 517, 228, 77, 231, 228, 77, 231, 699, 478, 699, 475, 475, 695, 475, 475, 695, 697, 697, 942, 228, 77, 231, 228, 77, 231,
  699, 478, 699, 1682, 1856, 667, 1682, 1856, 667, 672, 1487, 672, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 673, 928, 210, 673, 928, 210, 472, 1017, 472, 1911, 1911,
  1013, 1911, 1911, 1013, 382, 1297, 382, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 1015, 1015, 385, 1015, 1015, 385, 310, 678, 310, 219, 218, 74, 219, 218, 74, 102,
  233, 102, 1300, 1300, 681, 1300, 1300, 681, 518, 696, 518, 219, 218, 74, 219, 218, 74, 102, 233, 102, 1855, 1911, 916, 1855, 1911, 916, 513, 1297, 513, 1911, 1911, 1013,
  1911, 1911, 1013, 382, 1297, 382, 927, 1015, 209, 927, 1015, 209, 311, 678, 311, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297, 382, 1911, 1911, 1013, 1911, 1911, 1013, 382, 1297,
  382, 1015, 1015, 385, 1015, 1015, 385, 310, 678, 310, 217, 391, 43, 217, 391, 43, 226, 686, 226, 1300, 1300, 681, 1300, 1300, 681, 682, 1136, 682, 217, 391, 43, 217,
  391, 43, 226, 686, 226, 76, 44, 45, 76, 44, 45, 102, 233, 102, 693, 693, 518, 693, 693, 694, 518, 696, 518, 76, 44, 45, 76, 44, 45, 102, 233, 102,
  689, 689, 517, 689, 689, 690, 517, 692, 517, 1500, 1500, 687, 1500, 1500, 1137, 687, 1138, 687, 689, 689, 517, 689, 689, 690, 517, 692, 517, 76, 44, 45, 76, 44,
  45, 102, 233, 102, 693, 693, 518, 693, 693, 694, 518, 696, 518, 76, 44, 45, 76, 44, 45, 102, 233, 102, 1145, 1031, 702, 1145, 1031, 702, 1509, 1508, 1509, 1144]

private def indexPart19 : List ℕ := [
  1144, 1036, 1144, 1144, 1036, 1347, 1347, 1349, 234, 78, 238, 234, 78, 238, 1313, 715, 1313, 1301, 1301, 701, 1301, 1301, 701, 703, 1149, 703, 1301, 1301, 701, 1301, 1301, 701,
  703, 1149, 703, 704, 704, 706, 704, 704, 706, 1303, 1303, 1304, 234, 78, 238, 234, 78, 238, 1313, 715, 1313, 482, 482, 709, 482, 482, 709, 714, 714, 1153, 234, 78,
  238, 234, 78, 238, 1313, 715, 1313, 1506, 1301, 1035, 1506, 1301, 1035, 1348, 1149, 1348, 1301, 1301, 701, 1301, 1301, 701, 703, 1149, 703, 313, 312, 237, 313, 312, 237, 1151,
  1303, 1151, 1301, 1301, 701, 1301, 1301, 701, 703, 1149, 703, 1301, 1301, 701, 1301, 1301, 701, 703, 1149, 703, 704, 704, 706, 704, 704, 706, 1303, 1303, 1304, 313, 312, 237,
  313, 312, 237, 1151, 1305, 1151, 707, 707, 708, 707, 707, 708, 1305, 1305, 1306, 313, 312, 237, 313, 312, 237, 1151, 1307, 1151, 240, 46, 397, 240, 46, 397, 1313, 715,
  1313, 239, 239, 713, 239, 239, 713, 714, 714, 1153, 240, 46, 397, 240, 46, 397, 1313, 715, 1313, 711, 711, 1308, 711, 711, 1308, 1309, 1309, 1310, 1152, 1152, 1308, 1152,
  1152, 1308, 1309, 1309, 1310, 711, 711, 1311, 711, 711, 1311, 1312, 1312, 1514, 240, 46, 397, 240, 46, 397, 1313, 715, 1313, 239, 239, 713, 239, 239, 713, 714, 714, 1153,
  240, 46, 397, 240, 46, 397, 1313, 715, 1313, 1517, 1154, 1517, 521, 1154, 521, 1520, 1519, 1520, 1155, 1038, 1155, 717, 1038, 717, 1039, 1156, 1039, 1521, 722, 1521, 488, 722,
  488, 1759, 1522, 1759, 401, 716, 401, 248, 716, 248, 250, 486, 250, 247, 716, 247, 246, 716, 246, 80, 486, 80, 253, 487, 253, 83, 487, 83, 256, 726, 256, 1526,
  268, 1526, 317, 268, 317, 1886, 1326, 1886, 1161, 316, 1161, 316, 316, 493, 1325, 747, 1325, 1526, 268, 1526, 317, 268, 317, 1886, 1326, 1886, 946, 716, 946, 402, 716, 402,
  720, 486, 720, 247, 716, 247, 246, 716, 246, 80, 486, 80, 724, 487, 724, 254, 487, 254, 948, 726, 948, 401, 716, 401, 248, 716, 248, 250, 486, 250, 247, 716,
  247, 246, 716, 246, 80, 486, 80, 253, 487, 253, 83, 487, 83, 256, 726, 256, 494, 265, 494, 54, 265, 54, 1044, 739, 1044, 492, 265, 492, 265, 265, 266, 740,
  739, 740, 494, 267, 494, 54, 267, 54, 1044, 1162, 1044, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 1325, 318, 1325, 318, 318, 746, 1325, 747, 1325, 1886, 406, 1886,
  748, 406, 748, 1886, 1326, 1886, 1324, 522, 1324, 745, 522, 745, 1324, 742, 1324, 743, 522, 743, 522, 522, 741, 743, 742, 743, 1324, 744, 1324, 745, 744, 745, 1324, 1163,
  1324, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 1325, 318, 1325, 318, 318, 746, 1325, 747, 1325, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 945, 1516, 945, 400,
  1516, 400, 719, 1518, 719, 242, 1314, 242, 398, 1314, 398, 47, 718, 47, 723, 1040, 723, 252, 1040, 252, 947, 1350, 947, 244, 1314, 244, 243, 1314, 243, 79, 718, 79,
  242, 1314, 242, 398, 1314, 398, 47, 718, 47, 81, 721, 81, 48, 721, 48, 49, 725, 49, 949, 731, 949, 258, 731, 258, 1041, 1159, 1041, 728, 1157, 728, 727, 1157,
  727, 729, 1315, 729, 949, 731, 949, 258, 731, 258, 1041, 1159, 1041, 399, 1314, 399, 245, 1314, 245, 249, 718, 249, 242, 1314, 242, 398, 1314, 398, 47, 718, 47, 251,
  721, 251, 82, 721, 82, 255, 725, 255, 244, 1314, 244, 243, 1314, 243, 79, 718, 79, 242, 1314, 242, 398, 1314, 398, 47, 718, 47, 81, 721, 81, 48, 721, 48,
  49, 725, 49, 257, 730, 257, 50, 730, 50, 403, 1315, 403, 728, 1157, 728, 727, 1157, 727, 729, 1315, 729, 257, 730, 257, 50, 730, 50, 403, 1316, 403, 1041, 735]

private def indexPart20 : List ℕ := [
  1041, 404, 735, 404, 1041, 1159, 1041, 732, 1318, 732, 1317, 1321, 1317, 732, 1318, 732, 1041, 735, 1041, 404, 735, 404, 1041, 1159, 1041, 734, 1318, 734, 733, 1319, 733, 734,
  1318, 734, 732, 1318, 732, 1317, 1523, 1317, 732, 1318, 732, 734, 1319, 734, 733, 1319, 733, 734, 1320, 734, 1041, 735, 1041, 404, 735, 404, 1041, 1159, 1041, 1158, 1321, 1158,
  1321, 1321, 1322, 1158, 1323, 1158, 1041, 735, 1041, 404, 735, 404, 1041, 1159, 1041, 1524, 736, 1524, 491, 736, 491, 1760, 1525, 1760, 1042, 489, 1042, 489, 489, 490, 1160, 1043,
  1160, 1526, 268, 1526, 317, 268, 317, 1886, 1326, 1886, 259, 103, 259, 85, 103, 85, 262, 261, 262, 84, 103, 84, 51, 103, 51, 52, 261, 52, 264, 263, 264, 53,
  263, 53, 405, 738, 405, 1526, 268, 1526, 317, 268, 317, 1886, 1326, 1886, 1161, 316, 1161, 316, 316, 493, 1325, 747, 1325, 1526, 268, 1526, 317, 268, 317, 1886, 1326, 1886,
  737, 103, 737, 260, 103, 260, 950, 261, 950, 84, 103, 84, 51, 103, 51, 52, 261, 52, 494, 263, 494, 54, 263, 54, 1044, 738, 1044, 259, 103, 259, 85, 103,
  85, 262, 261, 262, 84, 103, 84, 51, 103, 51, 52, 261, 52, 264, 263, 264, 53, 263, 53, 405, 738, 405, 494, 265, 494, 54, 265, 54, 1044, 739, 1044, 492,
  265, 492, 265, 265, 266, 740, 739, 740, 494, 267, 494, 54, 267, 54, 1044, 1162, 1044, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 1325, 318, 1325, 318, 318, 746,
  1325, 747, 1325, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 1324, 522, 1324, 745, 522, 745, 1324, 742, 1324, 743, 522, 743, 522, 522, 741, 743, 742, 743, 1324, 744,
  1324, 745, 744, 745, 1324, 1163, 1324, 1886, 406, 1886, 748, 406, 748, 1886, 1326, 1886, 1325, 318, 1325, 318, 318, 746, 1325, 747, 1325, 1886, 406, 1886, 748, 406, 748, 1886,
  1326, 1886, 1084, 1913, 2, 1892, 1711, 1356, 97, 1542, 2, 1921, 1713, 1047, 1388, 1388, 1050, 1569, 953, 1047, 40, 1531, 9, 1355, 749, 1354, 9, 1530, 9, 1923, 1406, 1059,
  1423, 1084, 333, 1599, 501, 1059, 1720, 1406, 271, 1084, 1084, 130, 962, 501, 271, 1592, 1063, 1201, 332, 122, 117, 1201, 958, 1201, 168, 1540, 18, 1359, 751, 1353, 53, 1539,
  18, 1567, 767, 1558, 321, 321, 1049, 1566, 532, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1925, 1084, 1072, 1723, 1084, 806, 1627, 432, 1072, 1425, 1084, 18, 1084,
  1084, 130, 503, 432, 18, 1623, 122, 1219, 805, 122, 556, 1219, 428, 1219, 1727, 1084, 281, 1423, 1084, 333, 974, 432, 281, 1425, 1084, 18, 1084, 1084, 130, 503, 432, 18,
  813, 122, 280, 332, 122, 117, 280, 428, 280, 1905, 971, 1621, 1410, 971, 804, 1878, 1076, 1621, 1725, 971, 1073, 971, 971, 970, 1416, 1076, 1073, 1622, 415, 1621, 555, 415,
  804, 1621, 1327, 1621, 308, 1767, 18, 1701, 1173, 1353, 15, 1541, 18, 1791, 1187, 1558, 776, 776, 1049, 1568, 768, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1810,
  795, 1590, 1399, 552, 1066, 1598, 328, 1590, 1209, 795, 781, 552, 552, 963, 786, 328, 781, 1591, 957, 1590, 959, 409, 1066, 1590, 1062, 1590, 168, 1540, 18, 1359, 751, 1353,
  53, 1539, 18, 1567, 767, 1558, 321, 321, 1049, 1566, 532, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1907, 1482, 978, 1738, 1484, 839, 1433, 512, 978, 1462, 1125,
  21, 1292, 1292, 42, 505, 97, 21, 1428, 372, 1088, 838, 186, 584, 1088, 182, 1088, 1743, 1125, 292, 1468, 1292, 148, 988, 97, 292, 1462, 1125, 21, 1292, 1292, 42, 505,
  97, 21, 847, 192, 291, 147, 40, 61, 291, 69, 291, 1431, 374, 1245, 840, 187, 436, 1430, 183, 1245, 1095, 189, 589, 191, 191, 190, 985, 67, 589, 1087, 11, 1245]

private def indexPart21 : List ℕ := [
  289, 1, 436, 1245, 29, 1245, 1745, 1292, 297, 1464, 1292, 351, 993, 309, 297, 1469, 1292, 3, 1292, 1292, 42, 447, 309, 3, 861, 40, 296, 350, 40, 139, 296, 38,
  296, 1467, 1292, 23, 1468, 1292, 148, 509, 309, 23, 1469, 1292, 3, 1292, 1292, 42, 447, 309, 3, 356, 40, 9, 147, 40, 61, 9, 38, 9, 1463, 665, 444, 1102,
  665, 137, 1263, 468, 444, 1465, 665, 445, 665, 665, 203, 1104, 468, 445, 602, 37, 444, 138, 37, 137, 444, 195, 444, 1730, 910, 1245, 1248, 657, 436, 1432, 375, 1245,
  856, 308, 133, 467, 467, 190, 346, 15, 133, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 1255, 308, 438, 1261, 467, 440, 849, 15, 438, 856, 308, 133, 467, 467,
  194, 346, 15, 133, 592, 68, 438, 441, 34, 440, 438, 33, 438, 1431, 374, 1245, 840, 187, 436, 1430, 183, 1245, 1095, 189, 589, 191, 191, 190, 985, 67, 589, 1087,
  11, 1245, 289, 1, 436, 1245, 29, 1245, 287, 1766, 17, 1700, 1172, 1697, 128, 1538, 17, 1790, 1186, 1557, 775, 775, 1048, 1565, 766, 1557, 27, 1528, 0, 1352, 407, 1866,
  0, 1887, 0, 1809, 794, 1588, 825, 287, 114, 1597, 327, 1588, 1208, 794, 410, 287, 287, 20, 785, 327, 410, 1806, 1061, 1898, 502, 284, 331, 1898, 1202, 1898, 49, 1535,
  0, 1357, 523, 1866, 48, 1765, 0, 1562, 530, 1894, 106, 106, 1199, 1789, 764, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1825, 287, 1619, 1225, 287, 801, 1626,
  128, 1619, 831, 287, 17, 287, 287, 20, 339, 128, 17, 1823, 284, 1903, 803, 284, 965, 1903, 573, 1903, 1235, 287, 425, 825, 287, 114, 815, 128, 425, 831, 287, 17,
  287, 287, 20, 339, 128, 17, 1232, 284, 973, 502, 284, 331, 973, 573, 973, 1877, 422, 1903, 1224, 422, 965, 1904, 968, 1903, 1415, 422, 1231, 422, 422, 565, 1414, 968,
  1231, 1823, 414, 1903, 803, 414, 965, 1903, 1408, 1903, 113, 1537, 0, 1358, 750, 1866, 50, 1536, 0, 1564, 765, 1894, 320, 320, 1199, 1563, 531, 1894, 27, 1528, 0, 1352,
  407, 1866, 0, 1887, 0, 1596, 326, 1898, 1067, 113, 1203, 1595, 111, 1898, 784, 326, 961, 113, 113, 551, 544, 111, 961, 1806, 1061, 1898, 1065, 408, 1203, 1898, 1202, 1898,
  49, 1535, 0, 1357, 523, 1866, 48, 1765, 0, 1562, 530, 1894, 106, 106, 1199, 1789, 764, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1929, 1746, 1108, 1747, 1472,
  891, 1670, 1001, 1108, 1477, 1477, 452, 1478, 1478, 637, 511, 511, 452, 1662, 882, 1269, 890, 362, 628, 1269, 623, 1269, 1125, 1125, 4, 1292, 1292, 42, 97, 97, 4, 1125,
  1125, 4, 1292, 1292, 42, 97, 97, 4, 192, 192, 90, 40, 40, 39, 69, 69, 90, 1668, 887, 1337, 893, 364, 451, 1667, 626, 1337, 370, 370, 633, 168, 168, 453,
  166, 166, 633, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 1485, 1292, 100, 1485, 1292, 197, 1011, 309, 100, 1292, 1292, 2, 1292, 1292, 42, 309, 309, 2, 196, 40,
  71, 196, 40, 71, 92, 38, 92, 1292, 1292, 2, 1292, 1292, 42, 309, 309, 2, 1292, 1292, 2, 1292, 1292, 42, 309, 309, 2, 40, 40, 16, 40, 40, 39, 16,
  38, 16, 1012, 665, 36, 1012, 665, 36, 1126, 468, 99, 665, 665, 201, 665, 665, 203, 468, 468, 201, 70, 37, 36, 70, 37, 36, 99, 195, 99, 1848, 1274, 1337,
  1280, 899, 451, 1669, 888, 1337, 903, 903, 633, 640, 640, 453, 371, 371, 633, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 308, 308, 35, 467, 467, 193, 15, 15,
  35, 308, 308, 35, 467, 467, 194, 15, 15, 35, 68, 68, 96, 34, 34, 193, 33, 33, 96, 1668, 887, 1337, 893, 364, 451, 1667, 626, 1337, 370, 370, 633, 168]

private def indexPart22 : List ℕ := [
  168, 453, 166, 166, 633, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 1750, 1482, 306, 1483, 1484, 378, 1009, 512, 306, 1125, 1125, 4, 1292, 1292, 42, 97, 97, 4,
  904, 372, 305, 377, 186, 184, 305, 182, 305, 1125, 1125, 4, 1292, 1292, 42, 97, 97, 4, 1125, 1125, 4, 1292, 1292, 42, 97, 97, 4, 192, 192, 90, 40, 40,
  39, 69, 69, 90, 905, 374, 181, 379, 187, 30, 654, 183, 181, 189, 189, 95, 191, 191, 190, 67, 67, 95, 304, 11, 181, 12, 1, 30, 181, 29, 181, 1485,
  1292, 100, 1485, 1292, 197, 1011, 309, 100, 1292, 1292, 2, 1292, 1292, 42, 309, 309, 2, 196, 40, 71, 196, 40, 71, 92, 38, 92, 1292, 1292, 2, 1292, 1292, 42,
  309, 309, 2, 1292, 1292, 2, 1292, 1292, 42, 309, 309, 2, 40, 40, 16, 40, 40, 39, 16, 38, 16, 1012, 665, 36, 1012, 665, 36, 1126, 468, 99, 665, 665,
  201, 665, 665, 203, 468, 468, 201, 70, 37, 36, 70, 37, 36, 99, 195, 99, 1288, 910, 181, 913, 657, 30, 906, 375, 181, 308, 308, 35, 467, 467, 190, 15,
  15, 35, 304, 11, 181, 12, 1, 30, 181, 29, 181, 308, 308, 35, 467, 467, 193, 15, 15, 35, 308, 308, 35, 467, 467, 194, 15, 15, 35, 68, 68, 96,
  34, 34, 193, 33, 33, 96, 905, 374, 181, 379, 187, 30, 654, 183, 181, 189, 189, 95, 191, 191, 190, 67, 67, 95, 304, 11, 181, 12, 1, 30, 181, 29,
  181, 1847, 1273, 1844, 1279, 898, 1276, 1666, 886, 1844, 902, 902, 1110, 639, 639, 1003, 369, 369, 1110, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 643, 643, 457, 466,
  466, 180, 171, 171, 457, 643, 643, 457, 466, 466, 180, 171, 171, 457, 456, 456, 1479, 169, 169, 651, 641, 641, 1479, 1663, 624, 1909, 629, 158, 1002, 1846, 884, 1909,
  164, 164, 1284, 64, 64, 636, 163, 163, 1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 1286, 466, 1008, 1286, 466, 1008, 1339, 179, 1338, 466, 466, 177, 466, 466,
  180, 179, 179, 177, 459, 174, 645, 459, 174, 645, 1480, 650, 1480, 466, 466, 177, 466, 466, 180, 179, 179, 177, 466, 466, 177, 466, 466, 180, 179, 179, 177, 176,
  176, 651, 176, 176, 651, 650, 650, 1123, 1120, 462, 645, 1120, 462, 645, 1749, 647, 1480, 462, 462, 648, 462, 462, 648, 647, 647, 1122, 459, 174, 645, 459, 174, 645,
  1480, 1118, 1480, 1665, 885, 1909, 892, 363, 1002, 1664, 625, 1909, 368, 368, 1284, 167, 167, 636, 165, 165, 1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 170, 170,
  642, 173, 173, 644, 65, 65, 642, 170, 170, 642, 173, 173, 644, 65, 65, 642, 456, 456, 1479, 169, 169, 1116, 641, 641, 1479, 1663, 624, 1909, 629, 158, 1002, 1846,
  884, 1909, 164, 164, 1284, 64, 64, 636, 163, 163, 1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 127, 1534, 0, 1868, 1377, 1351, 127, 1534, 0, 1561, 763, 1183,
  1055, 1055, 954, 1561, 763, 1183, 22, 1762, 22, 1698, 1166, 1698, 22, 1762, 22, 1594, 325, 1200, 1080, 433, 116, 1594, 325, 1200, 783, 325, 270, 433, 433, 57, 783, 325,
  270, 1589, 1060, 1589, 115, 283, 115, 1589, 1060, 1589, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866,
  951, 1866, 0, 1887, 0, 1625, 127, 1218, 1409, 433, 554, 1625, 127, 1218, 338, 127, 5, 433, 433, 57, 338, 127, 5, 1620, 283, 1620, 802, 283, 802, 1620, 427, 1620,
  814, 127, 279, 1080, 433, 116, 814, 127, 279, 338, 127, 5, 433, 433, 57, 338, 127, 5, 426, 283, 426, 115, 283, 115, 426, 427, 426, 1903, 276, 1903, 965, 276]

private def indexPart23 : List ℕ := [
  965, 1903, 564, 1903, 1231, 276, 1231, 276, 276, 565, 1231, 564, 1231, 1903, 561, 1903, 965, 561, 965, 1903, 1408, 1903, 43, 1764, 0, 1867, 1170, 1866, 43, 1764, 0, 1788,
  762, 1894, 496, 496, 1199, 1788, 762, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1808, 109, 1898, 1398, 274, 1203, 1808, 109, 1898, 782, 109, 961, 274, 274, 551,
  782, 109, 961, 1898, 1202, 1898, 1203, 542, 1203, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887,
  0, 1866, 951, 1866, 0, 1887, 0, 1429, 1090, 1086, 1451, 1453, 583, 1429, 1090, 1086, 345, 134, 7, 621, 621, 26, 345, 134, 7, 1427, 1089, 1427, 837, 981, 837, 1427,
  1089, 1427, 848, 134, 290, 999, 621, 60, 848, 134, 290, 345, 134, 7, 621, 621, 26, 345, 134, 7, 437, 439, 437, 24, 152, 24, 437, 439, 437, 1880, 1246, 1880,
  980, 588, 980, 1880, 1246, 1880, 1252, 590, 1252, 508, 508, 611, 1252, 590, 1252, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 862, 156, 295, 1101, 621, 136, 862, 156,
  295, 153, 156, 0, 621, 621, 26, 153, 156, 0, 443, 146, 443, 135, 152, 135, 443, 146, 443, 357, 156, 8, 999, 621, 60, 357, 156, 8, 153, 156, 0, 621,
  621, 26, 153, 156, 0, 22, 146, 22, 24, 152, 24, 22, 146, 22, 992, 508, 992, 349, 508, 349, 992, 610, 992, 609, 508, 609, 508, 508, 611, 609, 610, 609,
  992, 607, 992, 349, 607, 349, 992, 1100, 992, 1881, 1444, 1880, 1648, 1452, 980, 1881, 1444, 1880, 504, 294, 344, 860, 860, 601, 504, 294, 344, 1880, 1246, 1880, 980, 588,
  980, 1880, 1246, 1880, 1254, 294, 987, 1461, 860, 596, 1254, 294, 987, 504, 294, 344, 860, 860, 601, 504, 294, 344, 987, 595, 987, 596, 597, 596, 987, 595, 987, 1880,
  1246, 1880, 980, 588, 980, 1880, 1246, 1880, 1252, 590, 1252, 591, 591, 1097, 1252, 590, 1252, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 45, 1533, 17, 1779, 1171, 1697,
  45, 1533, 17, 1560, 529, 1557, 537, 537, 1048, 1560, 529, 1557, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1593, 110, 1588, 575, 88, 114, 1593, 110, 1588, 543, 110,
  410, 88, 88, 20, 543, 110, 410, 1898, 1202, 1898, 331, 282, 331, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894,
  952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1624, 56, 1619, 1223, 88, 801, 1624, 56, 1619, 123, 56, 17, 88, 88, 20, 123, 56, 17, 1903, 282, 1903,
  965, 282, 965, 1903, 573, 1903, 567, 56, 425, 575, 88, 114, 567, 56, 425, 123, 56, 17, 88, 88, 20, 123, 56, 17, 973, 282, 973, 331, 282, 331, 973, 573,
  973, 1903, 276, 1903, 965, 276, 965, 1903, 564, 1903, 1231, 276, 1231, 276, 276, 565, 1231, 564, 1231, 1903, 561, 1903, 965, 561, 965, 1903, 1408, 1903, 43, 1764, 0, 1867,
  1170, 1866, 43, 1764, 0, 1788, 762, 1894, 496, 496, 1199, 1788, 762, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1808, 109, 1898, 1398, 274, 1203, 1808, 109, 1898,
  782, 109, 961, 274, 274, 551, 782, 109, 961, 1898, 1202, 1898, 1203, 542, 1203, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319,
  1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1930, 1751, 1695, 1491, 1491, 1752, 1696, 1014, 1695, 1753, 1492, 936, 1494, 1494, 1493, 1016, 514, 936, 1912,
  1486, 1694, 1130, 1130, 1490, 1694, 1296, 1694, 1498, 1499, 396, 1505, 1505, 1143, 516, 473, 396, 1498, 1499, 396, 1505, 1505, 1143, 516, 473, 396, 1754, 1497, 1020, 1142, 1142, 1030]

private def indexPart24 : List ℕ := [
  1020, 1135, 1020, 1692, 923, 1689, 384, 384, 1127, 1691, 671, 1689, 934, 389, 933, 216, 216, 1018, 677, 214, 933, 1690, 670, 1689, 208, 208, 1127, 1689, 922, 1689, 1504, 1505,
  230, 1505, 1505, 1143, 477, 519, 230, 1504, 1505, 230, 1505, 1505, 1143, 477, 519, 230, 1503, 1142, 476, 1142, 1142, 1030, 476, 1029, 476, 1504, 1505, 230, 1505, 1505, 1143, 477,
  519, 230, 1504, 1505, 230, 1505, 1505, 1143, 477, 519, 230, 1503, 1142, 476, 1142, 1142, 1030, 476, 1029, 476, 1501, 1141, 1027, 1141, 1141, 1345, 1140, 1028, 1027, 1501, 1141, 1027,
  1141, 1141, 1346, 1140, 1028, 1027, 1756, 1025, 1343, 1025, 1025, 1345, 1343, 1344, 1343, 1861, 1295, 1689, 926, 926, 1127, 1693, 924, 1689, 1299, 938, 933, 680, 680, 1018, 935, 390,
  933, 1690, 670, 1689, 208, 208, 1127, 1689, 922, 1689, 940, 685, 515, 941, 941, 1341, 395, 225, 515, 940, 685, 515, 941, 941, 1342, 395, 225, 515, 1496, 1134, 1133, 1024,
  1024, 1341, 1133, 1023, 1133, 1692, 923, 1689, 384, 384, 1127, 1691, 671, 1689, 934, 389, 933, 216, 216, 1018, 677, 214, 933, 1690, 670, 1689, 208, 208, 1127, 1689, 922, 1689,
  1885, 1524, 1148, 1760, 1760, 1525, 1302, 491, 1148, 1511, 1526, 236, 1886, 1886, 1326, 485, 317, 236, 1757, 1042, 1034, 1160, 1160, 1043, 1034, 490, 1034, 1511, 1526, 236, 1886, 1886,
  1326, 485, 317, 236, 1511, 1526, 236, 1886, 1886, 1326, 485, 317, 236, 1510, 1161, 484, 1325, 1325, 747, 484, 493, 484, 1146, 259, 700, 262, 262, 261, 1033, 85, 700, 705,
  264, 480, 405, 405, 738, 481, 53, 480, 1032, 84, 700, 52, 52, 261, 700, 51, 700, 1758, 1886, 241, 1886, 1886, 1326, 520, 748, 241, 1758, 1886, 241, 1886, 1886, 1326,
  520, 748, 241, 1515, 1325, 315, 1325, 1325, 747, 315, 746, 315, 1758, 1886, 241, 1886, 1886, 1326, 520, 748, 241, 1758, 1886, 241, 1886, 1886, 1326, 520, 748, 241, 1515, 1325,
  315, 1325, 1325, 747, 315, 746, 315, 1513, 1324, 712, 1324, 1324, 742, 1037, 745, 712, 1513, 1324, 712, 1324, 1324, 1163, 1037, 745, 712, 1512, 743, 944, 743, 743, 742, 944,
  741, 944, 1507, 737, 700, 950, 950, 261, 1147, 260, 700, 710, 494, 314, 1044, 1044, 738, 235, 54, 314, 1032, 84, 700, 52, 52, 261, 700, 51, 700, 710, 494, 314,
  1044, 1044, 739, 235, 54, 314, 710, 494, 314, 1044, 1044, 1162, 235, 54, 314, 1150, 492, 483, 740, 740, 739, 483, 266, 483, 1146, 259, 700, 262, 262, 261, 1033, 85,
  700, 705, 264, 480, 405, 405, 738, 481, 53, 480, 1032, 84, 700, 52, 52, 261, 700, 51, 700, 1860, 1294, 1856, 925, 925, 1487, 1688, 921, 1856, 1298, 937, 928, 679,
  679, 1017, 932, 388, 928, 1858, 918, 1911, 206, 206, 1297, 1911, 1013, 1911, 939, 684, 218, 479, 479, 233, 394, 224, 218, 939, 684, 218, 479, 479, 233, 394, 224, 218,
  1495, 1022, 1300, 683, 683, 696, 1300, 681, 1300, 1685, 668, 1911, 207, 207, 1297, 1859, 919, 1911, 675, 212, 1015, 73, 73, 678, 930, 211, 1015, 1858, 918, 1911, 206, 206,
  1297, 1911, 1013, 1911, 698, 479, 44, 479, 479, 233, 229, 232, 44, 698, 479, 44, 479, 479, 233, 229, 232, 44, 1502, 688, 693, 688, 688, 696, 693, 694, 693, 698,
  479, 44, 479, 479, 233, 229, 232, 44, 698, 479, 44, 479, 479, 233, 229, 232, 44, 1502, 943, 693, 943, 943, 696, 693, 694, 693, 1139, 474, 689, 474, 474, 692,
  1026, 691, 689, 1139, 474, 689, 474, 474, 692, 1026, 691, 689, 1755, 688, 1500, 688, 688, 1138, 1500, 1137, 1500, 1687, 920, 1911, 383, 383, 1297, 1686, 669, 1911, 931, 387,
  1015, 215, 215, 678, 676, 213, 1015, 1858, 918, 1911, 206, 206, 1297, 1911, 1013, 1911, 393, 223, 391, 227, 227, 686, 221, 75, 391, 393, 223, 391, 227, 227, 686, 221]

private def indexPart25 : List ℕ := [
  75, 391, 1495, 1022, 1300, 683, 683, 1136, 1300, 681, 1300, 1685, 668, 1911, 207, 207, 1297, 1859, 919, 1911, 675, 212, 1015, 73, 73, 678, 930, 211, 1015, 1858, 918, 1911,
  206, 206, 1297, 1911, 1013, 1911, 1517, 1517, 1154, 1520, 1520, 1519, 521, 521, 1154, 1521, 1521, 722, 1759, 1759, 1522, 488, 488, 722, 1155, 1155, 1038, 1039, 1039, 1156, 717, 717,
  1038, 1526, 1526, 268, 1886, 1886, 1326, 317, 317, 268, 1526, 1526, 268, 1886, 1886, 1326, 317, 317, 268, 1161, 1161, 316, 1325, 1325, 747, 316, 493, 316, 401, 401, 716, 250,
  250, 486, 248, 248, 716, 253, 253, 487, 256, 256, 726, 83, 83, 487, 247, 247, 716, 80, 80, 486, 246, 246, 716, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406,
  1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1325, 1325, 318, 1325, 1325, 747, 318, 746, 318, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1886, 1886, 406, 1886, 1886,
  1326, 748, 748, 406, 1325, 1325, 318, 1325, 1325, 747, 318, 746, 318, 1324, 1324, 522, 1324, 1324, 742, 745, 745, 522, 1324, 1324, 744, 1324, 1324, 1163, 745, 745, 744, 743,
  743, 522, 743, 743, 742, 522, 741, 522, 946, 946, 716, 720, 720, 486, 402, 402, 716, 724, 724, 487, 948, 948, 726, 254, 254, 487, 247, 247, 716, 80, 80, 486,
  246, 246, 716, 494, 494, 265, 1044, 1044, 739, 54, 54, 265, 494, 494, 267, 1044, 1044, 1162, 54, 54, 267, 492, 492, 265, 740, 740, 739, 265, 266, 265, 401, 401,
  716, 250, 250, 486, 248, 248, 716, 253, 253, 487, 256, 256, 726, 83, 83, 487, 247, 247, 716, 80, 80, 486, 246, 246, 716, 1524, 1524, 736, 1760, 1760, 1525, 491,
  491, 736, 1526, 1526, 268, 1886, 1886, 1326, 317, 317, 268, 1042, 1042, 489, 1160, 1160, 1043, 489, 490, 489, 1526, 1526, 268, 1886, 1886, 1326, 317, 317, 268, 1526, 1526, 268,
  1886, 1886, 1326, 317, 317, 268, 1161, 1161, 316, 1325, 1325, 747, 316, 493, 316, 259, 259, 103, 262, 262, 261, 85, 85, 103, 264, 264, 263, 405, 405, 738, 53, 53,
  263, 84, 84, 103, 52, 52, 261, 51, 51, 103, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1325, 1325, 318, 1325,
  1325, 747, 318, 746, 318, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1886, 1886, 406, 1886, 1886, 1326, 748, 748, 406, 1325, 1325, 318, 1325, 1325, 747, 318, 746, 318,
  1324, 1324, 522, 1324, 1324, 742, 745, 745, 522, 1324, 1324, 744, 1324, 1324, 1163, 745, 745, 744, 743, 743, 522, 743, 743, 742, 522, 741, 522, 737, 737, 103, 950, 950,
  261, 260, 260, 103, 494, 494, 263, 1044, 1044, 738, 54, 54, 263, 84, 84, 103, 52, 52, 261, 51, 51, 103, 494, 494, 265, 1044, 1044, 739, 54, 54, 265, 494,
  494, 267, 1044, 1044, 1162, 54, 54, 267, 492, 492, 265, 740, 740, 739, 265, 266, 265, 259, 259, 103, 262, 262, 261, 85, 85, 103, 264, 264, 263, 405, 405, 738,
  53, 53, 263, 84, 84, 103, 52, 52, 261, 51, 51, 103, 945, 945, 1516, 719, 719, 1518, 400, 400, 1516, 723, 723, 1040, 947, 947, 1350, 252, 252, 1040, 242, 242,
  1314, 47, 47, 718, 398, 398, 1314, 949, 949, 731, 1041, 1041, 1159, 258, 258, 731, 949, 949, 731, 1041, 1041, 1159, 258, 258, 731, 728, 728, 1157, 729, 729, 1315, 727,
  727, 1157, 244, 244, 1314, 79, 79, 718, 243, 243, 1314, 81, 81, 721, 49, 49, 725, 48, 48, 721, 242, 242, 1314, 47, 47, 718, 398, 398, 1314, 1041, 1041, 735,
  1041, 1041, 1159, 404, 404, 735, 1041, 1041, 735, 1041, 1041, 1159, 404, 404, 735, 732, 732, 1318, 732, 732, 1318, 1317, 1317, 1321, 1041, 1041, 735, 1041, 1041, 1159, 404, 404]

private def indexPart26 : List ℕ := [
  735, 1041, 1041, 735, 1041, 1041, 1159, 404, 404, 735, 1158, 1158, 1321, 1158, 1158, 1323, 1321, 1322, 1321, 734, 734, 1318, 734, 734, 1318, 733, 733, 1319, 734, 734, 1319, 734,
  734, 1320, 733, 733, 1319, 732, 732, 1318, 732, 732, 1318, 1317, 1317, 1523, 399, 399, 1314, 249, 249, 718, 245, 245, 1314, 251, 251, 721, 255, 255, 725, 82, 82, 721,
  242, 242, 1314, 47, 47, 718, 398, 398, 1314, 257, 257, 730, 403, 403, 1315, 50, 50, 730, 257, 257, 730, 403, 403, 1316, 50, 50, 730, 728, 728, 1157, 729, 729,
  1315, 727, 727, 1157, 244, 244, 1314, 79, 79, 718, 243, 243, 1314, 81, 81, 721, 49, 49, 725, 48, 48, 721, 242, 242, 1314, 47, 47, 718, 398, 398, 1314, 1684,
  917, 1683, 1129, 1129, 1489, 1684, 917, 1683, 929, 386, 674, 1019, 1019, 1131, 929, 386, 674, 1857, 1293, 1857, 1128, 1128, 1488, 1857, 1293, 1857, 392, 222, 220, 699, 699, 478,
  392, 222, 220, 392, 222, 220, 699, 699, 478, 392, 222, 220, 1132, 1021, 1132, 697, 942, 697, 1132, 1021, 1132, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 1015, 385,
  1015, 310, 310, 678, 1015, 385, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 228, 231, 77, 699, 699, 478, 228, 231, 77, 228, 231, 77, 699, 699, 478, 228,
  231, 77, 475, 695, 475, 697, 942, 697, 475, 695, 475, 228, 231, 77, 699, 699, 478, 228, 231, 77, 228, 231, 77, 699, 699, 478, 228, 231, 77, 475, 695, 475,
  697, 942, 697, 475, 695, 475, 689, 517, 689, 517, 517, 692, 689, 690, 689, 689, 517, 689, 517, 517, 692, 689, 690, 689, 1500, 687, 1500, 687, 687, 1138, 1500, 1137,
  1500, 1855, 916, 1911, 513, 513, 1297, 1855, 916, 1911, 927, 209, 1015, 311, 311, 678, 927, 209, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 217, 43, 391, 226,
  226, 686, 217, 43, 391, 217, 43, 391, 226, 226, 686, 217, 43, 391, 1300, 681, 1300, 682, 682, 1136, 1300, 681, 1300, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911,
  1015, 385, 1015, 310, 310, 678, 1015, 385, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 1145, 702, 1031, 1509, 1509, 1508, 1145, 702, 1031, 234, 238, 78, 1313, 1313,
  715, 234, 238, 78, 1144, 1036, 1144, 1347, 1349, 1347, 1144, 1036, 1144, 234, 238, 78, 1313, 1313, 715, 234, 238, 78, 234, 238, 78, 1313, 1313, 715, 234, 238, 78, 482,
  709, 482, 714, 1153, 714, 482, 709, 482, 1301, 701, 1301, 703, 703, 1149, 1301, 701, 1301, 704, 706, 704, 1303, 1304, 1303, 704, 706, 704, 1301, 701, 1301, 703, 703, 1149,
  1301, 701, 1301, 240, 397, 46, 1313, 1313, 715, 240, 397, 46, 240, 397, 46, 1313, 1313, 715, 240, 397, 46, 239, 713, 239, 714, 1153, 714, 239, 713, 239, 240, 397,
  46, 1313, 1313, 715, 240, 397, 46, 240, 397, 46, 1313, 1313, 715, 240, 397, 46, 239, 713, 239, 714, 1153, 714, 239, 713, 239, 711, 1308, 711, 1309, 1310, 1309, 711,
  1308, 711, 711, 1311, 711, 1312, 1514, 1312, 711, 1311, 711, 1152, 1308, 1152, 1309, 1310, 1309, 1152, 1308, 1152, 1506, 1035, 1301, 1348, 1348, 1149, 1506, 1035, 1301, 313, 237, 312,
  1151, 1151, 1303, 313, 237, 312, 1301, 701, 1301, 703, 703, 1149, 1301, 701, 1301, 313, 237, 312, 1151, 1151, 1305, 313, 237, 312, 313, 237, 312, 1151, 1151, 1307, 313, 237,
  312, 707, 708, 707, 1305, 1306, 1305, 707, 708, 707, 1301, 701, 1301, 703, 703, 1149, 1301, 701, 1301, 704, 706, 704, 1303, 1304, 1303, 704, 706, 704, 1301, 701, 1301, 703,
  703, 1149, 1301, 701, 1301, 1682, 667, 1856, 672, 672, 1487, 1682, 667, 1856, 673, 210, 928, 472, 472, 1017, 673, 210, 928, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911]

private def indexPart27 : List ℕ := [
  219, 74, 218, 102, 102, 233, 219, 74, 218, 219, 74, 218, 102, 102, 233, 219, 74, 218, 1300, 681, 1300, 518, 518, 696, 1300, 681, 1300, 1911, 1013, 1911, 382, 382,
  1297, 1911, 1013, 1911, 1015, 385, 1015, 310, 310, 678, 1015, 385, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 76, 45, 44, 102, 102, 233, 76, 45, 44, 76,
  45, 44, 102, 102, 233, 76, 45, 44, 693, 518, 693, 518, 518, 696, 693, 694, 693, 76, 45, 44, 102, 102, 233, 76, 45, 44, 76, 45, 44, 102, 102, 233,
  76, 45, 44, 693, 518, 693, 518, 518, 696, 693, 694, 693, 689, 517, 689, 517, 517, 692, 689, 690, 689, 689, 517, 689, 517, 517, 692, 689, 690, 689, 1500, 687,
  1500, 687, 687, 1138, 1500, 1137, 1500, 1855, 916, 1911, 513, 513, 1297, 1855, 916, 1911, 927, 209, 1015, 311, 311, 678, 927, 209, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911,
  1013, 1911, 217, 43, 391, 226, 226, 686, 217, 43, 391, 217, 43, 391, 226, 226, 686, 217, 43, 391, 1300, 681, 1300, 682, 682, 1136, 1300, 681, 1300, 1911, 1013, 1911,
  382, 382, 1297, 1911, 1013, 1911, 1015, 385, 1015, 310, 310, 678, 1015, 385, 1015, 1911, 1013, 1911, 382, 382, 1297, 1911, 1013, 1911, 205, 1763, 2, 1699, 1169, 1356, 2, 1532,
  2, 1787, 1185, 1047, 774, 774, 1050, 1047, 761, 1047, 40, 1531, 9, 1355, 749, 1354, 9, 1530, 9, 1807, 793, 1059, 824, 286, 333, 1059, 324, 1059, 1207, 793, 271, 286,
  286, 130, 271, 324, 271, 1592, 1063, 1201, 332, 122, 117, 1201, 958, 1201, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1559, 528, 1558, 105, 105, 1049, 1558, 760, 1558,
  1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1824, 286, 1072, 1222, 286, 806, 1072, 126, 1072, 830, 286, 18, 286, 286, 130, 18, 126, 18, 1623, 122, 1219, 805, 122,
  556, 1219, 428, 1219, 1234, 286, 281, 824, 286, 333, 281, 126, 281, 830, 286, 18, 286, 286, 130, 18, 126, 18, 813, 122, 280, 332, 122, 117, 280, 428, 280, 1622,
  415, 1621, 555, 415, 804, 1621, 967, 1621, 1413, 421, 1073, 421, 421, 970, 1073, 967, 1073, 1622, 415, 1621, 555, 415, 804, 1621, 1327, 1621, 1, 1164, 18, 1045, 269, 1353,
  13, 1529, 18, 1559, 528, 1558, 105, 105, 1049, 1558, 760, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1591, 549, 1590, 959, 409, 1066, 1590, 500, 1590, 1206, 549,
  781, 411, 411, 963, 781, 500, 781, 1591, 957, 1590, 959, 409, 1066, 1590, 1062, 1590, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1559, 528, 1558, 105, 105, 1049, 1558,
  760, 1558, 1, 1164, 18, 1045, 269, 1353, 18, 1529, 18, 1729, 909, 978, 1247, 656, 839, 978, 373, 978, 855, 307, 21, 205, 205, 42, 21, 14, 21, 1428, 372, 1088,
  838, 186, 584, 1088, 182, 1088, 1253, 307, 292, 613, 205, 148, 292, 14, 292, 855, 307, 21, 205, 205, 42, 21, 14, 21, 847, 192, 291, 147, 40, 61, 291, 69,
  291, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 984, 66, 589, 32, 32, 190, 589, 31, 589, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 1262, 205, 297, 870,
  205, 351, 297, 41, 297, 617, 205, 3, 205, 205, 42, 3, 41, 3, 861, 40, 296, 350, 40, 139, 296, 38, 296, 875, 205, 23, 613, 205, 148, 23, 41, 23,
  617, 205, 3, 205, 205, 42, 3, 41, 3, 356, 40, 9, 147, 40, 61, 9, 38, 9, 602, 37, 444, 138, 37, 137, 444, 195, 444, 1103, 101, 445, 101, 101,
  203, 445, 202, 445, 602, 37, 444, 138, 37, 137, 444, 195, 444, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 598, 66, 133, 32, 32, 190, 133, 13, 133, 1087]

private def indexPart28 : List ℕ := [
  11, 1245, 289, 1, 436, 1245, 29, 1245, 592, 68, 438, 441, 34, 440, 438, 13, 438, 598, 91, 133, 98, 98, 194, 133, 13, 133, 592, 68, 438, 441, 34, 440,
  438, 33, 438, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 984, 66, 589, 32, 32, 190, 589, 31, 589, 1087, 11, 1245, 289, 1, 436, 1245, 29, 1245, 87, 1862,
  17, 1778, 1168, 1697, 17, 1761, 17, 1870, 1184, 1557, 536, 536, 1048, 1557, 758, 1557, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1873, 548, 1588, 574, 87, 114, 1588,
  107, 1588, 1205, 548, 410, 87, 87, 20, 410, 107, 410, 1806, 1061, 1898, 502, 284, 331, 1898, 1202, 1898, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1786, 759, 1894,
  104, 104, 1199, 1894, 952, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1876, 87, 1619, 1221, 87, 801, 1619, 19, 1619, 578, 87, 17, 87, 87, 20, 17, 19,
  17, 1823, 284, 1903, 803, 284, 965, 1903, 573, 1903, 1233, 87, 425, 574, 87, 114, 425, 19, 425, 578, 87, 17, 87, 87, 20, 17, 19, 17, 1232, 284, 973, 502,
  284, 331, 973, 573, 973, 1823, 277, 1903, 803, 277, 965, 1903, 564, 1903, 1412, 277, 1231, 277, 277, 565, 1231, 564, 1231, 1823, 414, 1903, 803, 414, 965, 1903, 1408, 1903,
  27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1786, 759, 1894, 104, 104, 1199, 1894, 952, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1806, 499, 1898, 1065, 273,
  1203, 1898, 323, 1898, 1204, 499, 961, 273, 273, 551, 961, 323, 961, 1806, 1061, 1898, 1065, 408, 1203, 1898, 1202, 1898, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1786,
  759, 1894, 104, 104, 1199, 1894, 952, 1894, 27, 1528, 0, 1352, 407, 1866, 0, 1887, 0, 1845, 1272, 1108, 1278, 897, 891, 1108, 883, 1108, 901, 901, 452, 638, 638, 637,
  367, 367, 452, 1662, 882, 1269, 890, 362, 628, 1269, 623, 1269, 307, 307, 4, 205, 205, 42, 4, 14, 4, 307, 307, 4, 205, 205, 42, 4, 14, 4, 192, 192,
  90, 40, 40, 39, 69, 69, 90, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 162, 162, 633, 63, 63, 453, 161, 161, 633, 1268, 298, 1337, 299, 10, 451, 1337,
  449, 1337, 662, 205, 100, 662, 205, 197, 100, 41, 100, 205, 205, 2, 205, 205, 42, 2, 41, 2, 196, 40, 71, 196, 40, 71, 92, 38, 92, 205, 205, 2,
  205, 205, 42, 2, 41, 2, 205, 205, 2, 205, 205, 42, 2, 41, 2, 40, 40, 16, 40, 40, 39, 16, 38, 16, 70, 37, 36, 70, 37, 36, 99, 195,
  99, 101, 101, 201, 101, 101, 203, 201, 202, 201, 70, 37, 36, 70, 37, 36, 99, 195, 99, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 162, 162, 633, 63,
  63, 453, 161, 161, 633, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 68, 68, 35, 34, 34, 193, 13, 13, 35, 91, 91, 35, 98, 98, 194, 13, 13, 35,
  68, 68, 96, 34, 34, 193, 33, 33, 96, 1268, 298, 1337, 299, 10, 451, 1337, 449, 1337, 162, 162, 633, 63, 63, 453, 161, 161, 633, 1268, 298, 1337, 299, 10,
  451, 1337, 449, 1337, 1287, 909, 306, 912, 656, 378, 306, 373, 306, 307, 307, 4, 205, 205, 42, 4, 14, 4, 904, 372, 305, 377, 186, 184, 305, 182, 305, 307,
  307, 4, 205, 205, 42, 4, 14, 4, 307, 307, 4, 205, 205, 42, 4, 14, 4, 192, 192, 90, 40, 40, 39, 69, 69, 90, 304, 11, 181, 12, 1, 30,
  181, 29, 181, 66, 66, 95, 32, 32, 190, 31, 31, 95, 304, 11, 181, 12, 1, 30, 181, 29, 181, 662, 205, 100, 662, 205, 197, 100, 41, 100, 205, 205]

private def indexPart29 : List ℕ := [
  2, 205, 205, 42, 2, 41, 2, 196, 40, 71, 196, 40, 71, 92, 38, 92, 205, 205, 2, 205, 205, 42, 2, 41, 2, 205, 205, 2, 205, 205, 42, 2,
  41, 2, 40, 40, 16, 40, 40, 39, 16, 38, 16, 70, 37, 36, 70, 37, 36, 99, 195, 99, 101, 101, 201, 101, 101, 203, 201, 202, 201, 70, 37, 36,
  70, 37, 36, 99, 195, 99, 304, 11, 181, 12, 1, 30, 181, 29, 181, 66, 66, 35, 32, 32, 190, 13, 13, 35, 304, 11, 181, 12, 1, 30, 181, 29,
  181, 68, 68, 35, 34, 34, 193, 13, 13, 35, 91, 91, 35, 98, 98, 194, 13, 13, 35, 68, 68, 96, 34, 34, 193, 33, 33, 96, 304, 11, 181, 12,
  1, 30, 181, 29, 181, 66, 66, 95, 32, 32, 190, 31, 31, 95, 304, 11, 181, 12, 1, 30, 181, 29, 181, 1883, 1271, 1844, 1277, 632, 1276, 1844, 1270, 1844,
  634, 634, 1110, 454, 454, 1003, 510, 510, 1110, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 458, 458, 457, 94, 94, 180, 302, 302, 457, 458, 458, 457, 94, 94,
  180, 302, 302, 457, 456, 456, 1479, 169, 169, 651, 641, 641, 1479, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 160, 160, 1284, 28, 28, 636, 366, 366, 1284, 1661,
  448, 1909, 450, 27, 1002, 1909, 1000, 1909, 1119, 94, 1008, 1119, 94, 1008, 1338, 178, 1338, 94, 94, 177, 94, 94, 180, 177, 178, 177, 459, 174, 645, 459, 174, 645,
  1480, 650, 1480, 94, 94, 177, 94, 94, 180, 177, 178, 177, 94, 94, 177, 94, 94, 180, 177, 178, 177, 176, 176, 651, 176, 176, 651, 650, 650, 1123, 459, 174,
  645, 459, 174, 645, 1480, 646, 1480, 175, 175, 648, 175, 175, 648, 646, 646, 1122, 459, 174, 645, 459, 174, 645, 1480, 1118, 1480, 1661, 448, 1909, 450, 27, 1002, 1909,
  1000, 1909, 160, 160, 1284, 28, 28, 636, 366, 366, 1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 301, 301, 642, 169, 169, 644, 300, 300, 642, 301, 301, 642,
  172, 172, 644, 300, 300, 642, 456, 456, 1479, 169, 169, 1116, 641, 641, 1479, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 160, 160, 1284, 28, 28, 636, 366, 366,
  1284, 1661, 448, 1909, 450, 27, 1002, 1909, 1000, 1909, 0, 1527, 0, 1351, 1167, 1351, 0, 1527, 0, 1183, 527, 1183, 535, 535, 954, 1183, 527, 1183, 22, 1762, 22, 1698,
  1166, 1698, 22, 1762, 22, 1200, 108, 1200, 116, 86, 116, 1200, 108, 1200, 270, 108, 270, 57, 86, 57, 270, 108, 270, 1589, 1060, 1589, 115, 283, 115, 1589, 1060, 1589,
  0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1218, 55, 1218, 554, 86,
  554, 1218, 55, 1218, 5, 55, 5, 57, 86, 57, 5, 55, 5, 1620, 283, 1620, 802, 283, 802, 1620, 427, 1620, 279, 55, 279, 116, 86, 116, 279, 55, 279, 5,
  55, 5, 57, 86, 57, 5, 55, 5, 426, 283, 426, 115, 283, 115, 426, 427, 426, 1903, 276, 1903, 965, 276, 965, 1903, 564, 1903, 1231, 276, 1231, 276, 276, 565,
  1231, 564, 1231, 1903, 561, 1903, 965, 561, 965, 1903, 1408, 1903, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887,
  0, 1866, 951, 1866, 0, 1887, 0, 1898, 323, 1898, 1203, 272, 1203, 1898, 323, 1898, 961, 323, 961, 272, 272, 551, 961, 323, 961, 1898, 1202, 1898, 1203, 542, 1203, 1898,
  1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1086, 979, 1086]

private def indexPart30 : List ℕ := [
  583, 1092, 583, 1086, 979, 1086, 7, 59, 7, 26, 93, 26, 7, 59, 7, 1427, 1089, 1427, 837, 981, 837, 1427, 1089, 1427, 290, 59, 290, 60, 93, 60, 290, 59,
  290, 7, 59, 7, 26, 93, 26, 7, 59, 7, 437, 439, 437, 24, 152, 24, 437, 439, 437, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 1252, 590, 1252, 508,
  508, 611, 1252, 590, 1252, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 295, 25, 295, 136, 93, 136, 295, 25, 295, 0, 25, 0, 26, 93, 26, 0, 25, 0,
  443, 146, 443, 135, 152, 135, 443, 146, 443, 8, 25, 8, 60, 93, 60, 8, 25, 8, 0, 25, 0, 26, 93, 26, 0, 25, 0, 22, 146, 22, 24, 152,
  24, 22, 146, 22, 992, 508, 992, 349, 508, 349, 992, 610, 992, 609, 508, 609, 508, 508, 611, 609, 610, 609, 992, 607, 992, 349, 607, 349, 992, 1100, 992, 1880,
  1246, 1880, 980, 588, 980, 1880, 1246, 1880, 344, 293, 344, 507, 507, 601, 344, 293, 344, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 987, 293, 987, 596, 507, 596,
  987, 293, 987, 344, 293, 344, 507, 507, 601, 344, 293, 344, 987, 595, 987, 596, 597, 596, 987, 595, 987, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 1252, 590,
  1252, 591, 591, 1097, 1252, 590, 1252, 1880, 1246, 1880, 980, 588, 980, 1880, 1246, 1880, 6, 1761, 17, 1697, 1165, 1697, 17, 1761, 17, 1557, 758, 1557, 495, 495, 1048, 1557,
  758, 1557, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1588, 107, 1588, 114, 6, 114, 1588, 107, 1588, 410, 107, 410, 6, 6, 20, 410, 107, 410, 1898, 1202, 1898,
  331, 282, 331, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887,
  0, 1619, 6, 1619, 801, 6, 801, 1619, 19, 1619, 17, 6, 17, 6, 6, 20, 17, 19, 17, 1903, 282, 1903, 965, 282, 965, 1903, 573, 1903, 425, 6, 425, 114,
  6, 114, 425, 19, 425, 17, 6, 17, 6, 6, 20, 17, 19, 17, 973, 282, 973, 331, 282, 331, 973, 573, 973, 1903, 276, 1903, 965, 276, 965, 1903, 564, 1903,
  1231, 276, 1231, 276, 276, 565, 1231, 564, 1231, 1903, 561, 1903, 965, 561, 965, 1903, 1408, 1903, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319,
  1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1898, 323, 1898, 1203, 272, 1203, 1898, 323, 1898, 961, 323, 961, 272, 272, 551, 961, 323, 961, 1898,
  1202, 1898, 1203, 542, 1203, 1898, 1202, 1898, 0, 1887, 0, 1866, 951, 1866, 0, 1887, 0, 1894, 952, 1894, 319, 319, 1199, 1894, 952, 1894, 0, 1887, 0, 1866, 951, 1866,
  0, 1887, 0]

private def sourcePart0 : List ℕ := (sources.drop 0).take 640
private def sourcePart1 : List ℕ := (sources.drop 640).take 640
private def sourcePart2 : List ℕ := (sources.drop 1280).take 640
private def sourcePart3 : List ℕ := (sources.drop 1920).take 640
private def sourcePart4 : List ℕ := (sources.drop 2560).take 640
private def sourcePart5 : List ℕ := (sources.drop 3200).take 640
private def sourcePart6 : List ℕ := (sources.drop 3840).take 640
private def sourcePart7 : List ℕ := (sources.drop 4480).take 640
private def sourcePart8 : List ℕ := (sources.drop 5120).take 640
private def sourcePart9 : List ℕ := (sources.drop 5760).take 640
private def sourcePart10 : List ℕ := (sources.drop 6400).take 640
private def sourcePart11 : List ℕ := (sources.drop 7040).take 640
private def sourcePart12 : List ℕ := (sources.drop 7680).take 640
private def sourcePart13 : List ℕ := (sources.drop 8320).take 640
private def sourcePart14 : List ℕ := (sources.drop 8960).take 640
private def sourcePart15 : List ℕ := (sources.drop 9600).take 640
private def sourcePart16 : List ℕ := (sources.drop 10240).take 640
private def sourcePart17 : List ℕ := (sources.drop 10880).take 640
private def sourcePart18 : List ℕ := (sources.drop 11520).take 640
private def sourcePart19 : List ℕ := (sources.drop 12160).take 640
private def sourcePart20 : List ℕ := (sources.drop 12800).take 640
private def sourcePart21 : List ℕ := (sources.drop 13440).take 640
private def sourcePart22 : List ℕ := (sources.drop 14080).take 640
private def sourcePart23 : List ℕ := (sources.drop 14720).take 640
private def sourcePart24 : List ℕ := (sources.drop 15360).take 640
private def sourcePart25 : List ℕ := (sources.drop 16000).take 640
private def sourcePart26 : List ℕ := (sources.drop 16640).take 640
private def sourcePart27 : List ℕ := (sources.drop 17280).take 640
private def sourcePart28 : List ℕ := (sources.drop 17920).take 640
private def sourcePart29 : List ℕ := (sources.drop 18560).take 640
private def sourcePart30 : List ℕ := (sources.drop 19200).take 483

private def sourceBlocks : List ℕ := sourcePart0 ++ (sourcePart1 ++ (sourcePart2 ++ (sourcePart3 ++ (sourcePart4 ++ (sourcePart5 ++ (sourcePart6 ++ (sourcePart7 ++ (sourcePart8 ++ (sourcePart9 ++ (sourcePart10 ++ (sourcePart11 ++ (sourcePart12 ++ (sourcePart13 ++ (sourcePart14 ++ (sourcePart15 ++ (sourcePart16 ++ (sourcePart17 ++ (sourcePart18 ++ (sourcePart19 ++ (sourcePart20 ++ (sourcePart21 ++ (sourcePart22 ++ (sourcePart23 ++ (sourcePart24 ++ (sourcePart25 ++ (sourcePart26 ++ (sourcePart27 ++ (sourcePart28 ++ (sourcePart29 ++ (sourcePart30))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem sourceBlocksCover : sources = sourceBlocks := by
  let sizes : List ℕ := [640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 483]
  have size : sources.length ≤ sizes.sum := by
    rw [sources, List.length_map, allChoicesLength]
    decide +kernel
  have same : flattenChunks sizes sources = sourceBlocks := by
    simp only [sizes, flattenChunks, sourceBlocks, sourcePart0, sourcePart1, sourcePart2, sourcePart3, sourcePart4, sourcePart5, sourcePart6, sourcePart7, sourcePart8, sourcePart9, sourcePart10, sourcePart11, sourcePart12, sourcePart13, sourcePart14, sourcePart15, sourcePart16, sourcePart17, sourcePart18, sourcePart19, sourcePart20, sourcePart21, sourcePart22, sourcePart23, sourcePart24, sourcePart25, sourcePart26, sourcePart27, sourcePart28, sourcePart29, sourcePart30,
      List.drop_drop, List.drop_zero, List.append_nil, List.append_assoc]
  exact (flattenChunks_full sizes sources size).symm.trans same

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates0 :
    ∀ x ∈ sourcePart0, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart0 indexPart0 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates1 :
    ∀ x ∈ sourcePart1, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart1 indexPart1 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates2 :
    ∀ x ∈ sourcePart2, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart2 indexPart2 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates3 :
    ∀ x ∈ sourcePart3, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart3 indexPart3 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates4 :
    ∀ x ∈ sourcePart4, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart4 indexPart4 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates5 :
    ∀ x ∈ sourcePart5, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart5 indexPart5 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates6 :
    ∀ x ∈ sourcePart6, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart6 indexPart6 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates7 :
    ∀ x ∈ sourcePart7, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart7 indexPart7 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates8 :
    ∀ x ∈ sourcePart8, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart8 indexPart8 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates9 :
    ∀ x ∈ sourcePart9, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart9 indexPart9 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates10 :
    ∀ x ∈ sourcePart10, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart10 indexPart10 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates11 :
    ∀ x ∈ sourcePart11, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart11 indexPart11 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates12 :
    ∀ x ∈ sourcePart12, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart12 indexPart12 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates13 :
    ∀ x ∈ sourcePart13, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart13 indexPart13 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates14 :
    ∀ x ∈ sourcePart14, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart14 indexPart14 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates15 :
    ∀ x ∈ sourcePart15, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart15 indexPart15 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates16 :
    ∀ x ∈ sourcePart16, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart16 indexPart16 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates17 :
    ∀ x ∈ sourcePart17, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart17 indexPart17 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates18 :
    ∀ x ∈ sourcePart18, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart18 indexPart18 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates19 :
    ∀ x ∈ sourcePart19, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart19 indexPart19 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates20 :
    ∀ x ∈ sourcePart20, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart20 indexPart20 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates21 :
    ∀ x ∈ sourcePart21, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart21 indexPart21 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates22 :
    ∀ x ∈ sourcePart22, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart22 indexPart22 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates23 :
    ∀ x ∈ sourcePart23, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart23 indexPart23 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates24 :
    ∀ x ∈ sourcePart24, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart24 indexPart24 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates25 :
    ∀ x ∈ sourcePart25, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart25 indexPart25 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates26 :
    ∀ x ∈ sourcePart26, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart26 indexPart26 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates27 :
    ∀ x ∈ sourcePart27, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart27 indexPart27 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates28 :
    ∀ x ∈ sourcePart28, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart28 indexPart28 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates29 :
    ∀ x ∈ sourcePart29, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart29 indexPart29 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominates30 :
    ∀ x ∈ sourcePart30, ∃ w ∈ options, x &&& w = x := by
  have verified : dominanceCheck optionCount optionAt sourcePart30 indexPart30 = true := by decide +kernel
  exact dominanceSound verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem dominatesAll :
    ∀ x ∈ sourceBlocks, ∃ w ∈ options, x &&& w = x := by
  exact appendForall dominates0 (appendForall dominates1 (appendForall dominates2 (appendForall dominates3 (appendForall dominates4 (appendForall dominates5 (appendForall dominates6 (appendForall dominates7 (appendForall dominates8 (appendForall dominates9 (appendForall dominates10 (appendForall dominates11 (appendForall dominates12 (appendForall dominates13 (appendForall dominates14 (appendForall dominates15 (appendForall dominates16 (appendForall dominates17 (appendForall dominates18 (appendForall dominates19 (appendForall dominates20 (appendForall dominates21 (appendForall dominates22 (appendForall dominates23 (appendForall dominates24 (appendForall dominates25 (appendForall dominates26 (appendForall dominates27 (appendForall dominates28 (appendForall dominates29 (dominates30))))))))))))))))))))))))))))))

private theorem optionsComplete : ∀ p ∈ allChoices 9,
    ∃ w ∈ options, covered row requirements p &&& w = covered row requirements p := by
  intro p hp
  rw [← fastCorrect p hp]
  apply dominatesAll
  rw [← sourceBlocksCover]
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest0 :
    ∀ e ∈ tablePart0, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail0, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest1 :
    ∀ e ∈ tablePart1, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail1, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest2 :
    ∀ e ∈ tablePart2, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail2, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest3 :
    ∀ e ∈ tablePart3, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail3, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest4 :
    ∀ e ∈ tablePart4, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail4, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest5 :
    ∀ e ∈ tablePart5, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail5, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest6 :
    ∀ e ∈ tablePart6, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail6, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest7 :
    ∀ e ∈ tablePart7, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail7, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest8 :
    ∀ e ∈ tablePart8, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail8, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest9 :
    ∀ e ∈ tablePart9, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail9, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest10 :
    ∀ e ∈ tablePart10, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail10, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest11 :
    ∀ e ∈ tablePart11, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail11, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest12 :
    ∀ e ∈ tablePart12, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail12, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest13 :
    ∀ e ∈ tablePart13, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail13, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest14 :
    ∀ e ∈ tablePart14, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail14, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest15 :
    ∀ e ∈ tablePart15, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail15, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest16 :
    ∀ e ∈ tablePart16, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail16, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest17 :
    ∀ e ∈ tablePart17, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail17, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest18 :
    ∀ e ∈ tablePart18, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail18, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest19 :
    ∀ e ∈ tablePart19, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail19, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest20 :
    ∀ e ∈ tablePart20, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail20, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest21 :
    ∀ e ∈ tablePart21, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail21, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest22 :
    ∀ e ∈ tablePart22, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail22, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest23 :
    ∀ e ∈ tablePart23, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail23, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest24 :
    ∀ e ∈ tablePart24, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail24, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest25 :
    ∀ e ∈ tablePart25, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail25, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest26 :
    ∀ e ∈ tablePart26, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail26, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest27 :
    ∀ e ∈ tablePart27, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail27, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest28 :
    ∀ e ∈ tablePart28, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail28, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest29 :
    ∀ e ∈ tablePart29, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail29, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest30 :
    ∀ e ∈ tablePart30, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail30, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest31 :
    ∀ e ∈ tablePart31, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail31, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest32 :
    ∀ e ∈ tablePart32, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail32, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest33 :
    ∀ e ∈ tablePart33, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail33, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest34 :
    ∀ e ∈ tablePart34, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail34, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest35 :
    ∀ e ∈ tablePart35, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail35, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest36 :
    ∀ e ∈ tablePart36, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail36, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest37 :
    ∀ e ∈ tablePart37, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail37, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest38 :
    ∀ e ∈ tablePart38, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail38, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest39 :
    ∀ e ∈ tablePart39, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail39, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest40 :
    ∀ e ∈ tablePart40, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail40, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest41 :
    ∀ e ∈ tablePart41, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail41, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest42 :
    ∀ e ∈ tablePart42, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail42, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest43 :
    ∀ e ∈ tablePart43, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail43, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest44 :
    ∀ e ∈ tablePart44, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail44, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest45 :
    ∀ e ∈ tablePart45, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail45, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest46 :
    ∀ e ∈ tablePart46, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail46, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest47 :
    ∀ e ∈ tablePart47, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail47, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest48 :
    ∀ e ∈ tablePart48, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail48, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest49 :
    ∀ e ∈ tablePart49, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail49, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest50 :
    ∀ e ∈ tablePart50, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail50, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest51 :
    ∀ e ∈ tablePart51, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail51, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest52 :
    ∀ e ∈ tablePart52, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail52, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest53 :
    ∀ e ∈ tablePart53, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail53, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest54 :
    ∀ e ∈ tablePart54, e.2 &&& avoidsWord bad e.1 = e.2 := by
  have checked : ∀ r ∈ detail54, r.2.1 = indexWord r.2.2 ∧
      ∀ j ∈ r.2.2, j < bad.length ∧ bad.getD j 0 &&& r.1 = 0 := by
    decide +kernel
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact sparseWordSound bad r.1 r.2.1 r.2.2 (checked r hr).1 (checked r hr).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem honest : ∀ e ∈ table, e.2 &&& avoidsWord bad e.1 = e.2 := by
  exact appendForall honest0 (appendForall honest1 (appendForall honest2 (appendForall honest3 (appendForall honest4 (appendForall honest5 (appendForall honest6 (appendForall honest7 (appendForall honest8 (appendForall honest9 (appendForall honest10 (appendForall honest11 (appendForall honest12 (appendForall honest13 (appendForall honest14 (appendForall honest15 (appendForall honest16 (appendForall honest17 (appendForall honest18 (appendForall honest19 (appendForall honest20 (appendForall honest21 (appendForall honest22 (appendForall honest23 (appendForall honest24 (appendForall honest25 (appendForall honest26 (appendForall honest27 (appendForall honest28 (appendForall honest29 (appendForall honest30 (appendForall honest31 (appendForall honest32 (appendForall honest33 (appendForall honest34 (appendForall honest35 (appendForall honest36 (appendForall honest37 (appendForall honest38 (appendForall honest39 (appendForall honest40 (appendForall honest41 (appendForall honest42 (appendForall honest43 (appendForall honest44 (appendForall honest45 (appendForall honest46 (appendForall honest47 (appendForall honest48 (appendForall honest49 (appendForall honest50 (appendForall honest51 (appendForall honest52 (appendForall honest53 (honest54))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK0 :
    packing options orderPart0 = packPart0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK1 :
    packing options orderPart1 = packPart1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK2 :
    packing options orderPart2 = packPart2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK3 :
    packing options orderPart3 = packPart3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK4 :
    packing options orderPart4 = packPart4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK5 :
    packing options orderPart5 = packPart5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK6 :
    packing options orderPart6 = packPart6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK7 :
    packing options orderPart7 = packPart7 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK8 :
    packing options orderPart8 = packPart8 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK9 :
    packing options orderPart9 = packPart9 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK10 :
    packing options orderPart10 = packPart10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem packOK11 :
    packing options orderPart11 = packPart11 := by decide +kernel

private theorem packsCorrect : packing options order = packs := by
  simp only [order, packs, packingAppend, packOK0, packOK1, packOK2, packOK3, packOK4, packOK5, packOK6, packOK7, packOK8, packOK9, packOK10, packOK11]


private theorem orderFull : ∀ i : Fin 84, i.val ∈ order := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard0 :
    ∀ d ∈ badPart0, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart0, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard1 :
    ∀ d ∈ badPart1, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart1, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard2 :
    ∀ d ∈ badPart2, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart2, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard3 :
    ∀ d ∈ badPart3, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart3, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard4 :
    ∀ d ∈ badPart4, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart4, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard5 :
    ∀ d ∈ badPart5, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart5, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard6 :
    ∀ d ∈ badPart6, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart6, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard7 :
    ∀ d ∈ badPart7, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart7, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard8 :
    ∀ d ∈ badPart8, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart8, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard9 :
    ∀ d ∈ badPart9, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart9, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard10 :
    ∀ d ∈ badPart10, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart10, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard11 :
    ∀ d ∈ badPart11, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart11, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard12 :
    ∀ d ∈ badPart12, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart12, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard13 :
    ∀ d ∈ badPart13, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart13, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard14 :
    ∀ d ∈ badPart14, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart14, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard15 :
    ∀ d ∈ badPart15, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart15, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard16 :
    ∀ d ∈ badPart16, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart16, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard17 :
    ∀ d ∈ badPart17, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart17, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard18 :
    ∀ d ∈ badPart18, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart18, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard19 :
    ∀ d ∈ badPart19, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart19, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard20 :
    ∀ d ∈ badPart20, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart20, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard21 :
    ∀ d ∈ badPart21, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart21, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard22 :
    ∀ d ∈ badPart22, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart22, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard23 :
    ∀ d ∈ badPart23, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart23, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard24 :
    ∀ d ∈ badPart24, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart24, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard25 :
    ∀ d ∈ badPart25, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart25, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard26 :
    ∀ d ∈ badPart26, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart26, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard27 :
    ∀ d ∈ badPart27, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart27, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard28 :
    ∀ d ∈ badPart28, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart28, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard29 :
    ∀ d ∈ badPart29, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart29, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard30 :
    ∀ d ∈ badPart30, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart30, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard31 :
    ∀ d ∈ badPart31, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart31, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard32 :
    ∀ d ∈ badPart32, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart32, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard33 :
    ∀ d ∈ badPart33, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart33, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard34 :
    ∀ d ∈ badPart34, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart34, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard35 :
    ∀ d ∈ badPart35, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart35, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard36 :
    ∀ d ∈ badPart36, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart36, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard37 :
    ∀ d ∈ badPart37, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart37, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard38 :
    ∀ d ∈ badPart38, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart38, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard39 :
    ∀ d ∈ badPart39, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart39, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard40 :
    ∀ d ∈ badPart40, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart40, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard41 :
    ∀ d ∈ badPart41, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart41, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard42 :
    ∀ d ∈ badPart42, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart42, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard43 :
    ∀ d ∈ badPart43, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart43, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard44 :
    ∀ d ∈ badPart44, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart44, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard45 :
    ∀ d ∈ badPart45, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart45, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard46 :
    ∀ d ∈ badPart46, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  have verified : ∀ p ∈ rulesPart46, checksBlocks optionCount packs p.1 (blocksOf p.2) = true := by decide +kernel
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact ⟨p.2, verified p hp⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem hard : ∀ d ∈ bad, ∃ r : ℕ, checksBlocks optionCount packs d (blocksOf r) = true := by
  exact appendForall hard0 (appendForall hard1 (appendForall hard2 (appendForall hard3 (appendForall hard4 (appendForall hard5 (appendForall hard6 (appendForall hard7 (appendForall hard8 (appendForall hard9 (appendForall hard10 (appendForall hard11 (appendForall hard12 (appendForall hard13 (appendForall hard14 (appendForall hard15 (appendForall hard16 (appendForall hard17 (appendForall hard18 (appendForall hard19 (appendForall hard20 (appendForall hard21 (appendForall hard22 (appendForall hard23 (appendForall hard24 (appendForall hard25 (appendForall hard26 (appendForall hard27 (appendForall hard28 (appendForall hard29 (appendForall hard30 (appendForall hard31 (appendForall hard32 (appendForall hard33 (appendForall hard34 (appendForall hard35 (appendForall hard36 (appendForall hard37 (appendForall hard38 (appendForall hard39 (appendForall hard40 (appendForall hard41 (appendForall hard42 (appendForall hard43 (appendForall hard44 (appendForall hard45 (hard46))))))))))))))))))))))))))))))))))))))))))))))

private def firstOptions : List (ℕ × ℕ) := tableAvailable table order target
private def rootPart0 : List (ℕ × ℕ) := ((firstOptions.drop 0).take 19)
private def rootPart1 : List (ℕ × ℕ) := ((firstOptions.drop 19).take 19)
private def rootPart2 : List (ℕ × ℕ) := ((firstOptions.drop 38).take 19)
private def rootPart3 : List (ℕ × ℕ) := ((firstOptions.drop 57).take 19)
private def rootPart4 : List (ℕ × ℕ) := ((firstOptions.drop 76).take 19)
private def rootPart5 : List (ℕ × ℕ) := ((firstOptions.drop 95).take 19)
private def rootPart6 : List (ℕ × ℕ) := ((firstOptions.drop 114).take 19)
private def rootPart7 : List (ℕ × ℕ) := ((firstOptions.drop 133).take 19)
private def rootPart8 : List (ℕ × ℕ) := ((firstOptions.drop 152).take 19)
private def rootPart9 : List (ℕ × ℕ) := ((firstOptions.drop 171).take 19)
private def rootPart10 : List (ℕ × ℕ) := ((firstOptions.drop 190).take 19)
private def rootPart11 : List (ℕ × ℕ) := ((firstOptions.drop 209).take 19)
private def rootPart12 : List (ℕ × ℕ) := ((firstOptions.drop 228).take 19)
private def rootPart13 : List (ℕ × ℕ) := ((firstOptions.drop 247).take 19)
private def rootPart14 : List (ℕ × ℕ) := ((firstOptions.drop 266).take 19)
private def rootPart15 : List (ℕ × ℕ) := ((firstOptions.drop 285).take 19)
private def rootPart16 : List (ℕ × ℕ) := ((firstOptions.drop 304).take 19)
private def rootPart17 : List (ℕ × ℕ) := ((firstOptions.drop 323).take 4)

private def roots : List (ℕ × ℕ) := rootPart0 ++ (rootPart1 ++ (rootPart2 ++ (rootPart3 ++ (rootPart4 ++ (rootPart5 ++ (rootPart6 ++ (rootPart7 ++ (rootPart8 ++ (rootPart9 ++ (rootPart10 ++ (rootPart11 ++ (rootPart12 ++ (rootPart13 ++ (rootPart14 ++ (rootPart15 ++ (rootPart16 ++ (rootPart17)))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rootsAreFirst :
    tableAvailable table order target = roots := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal0 :
    (rootPart0.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal1 :
    (rootPart1.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal2 :
    (rootPart2.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal3 :
    (rootPart3.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal4 :
    (rootPart4.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal5 :
    (rootPart5.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal6 :
    (rootPart6.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal7 :
    (rootPart7.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal8 :
    (rootPart8.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal9 :
    (rootPart9.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal10 :
    (rootPart10.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal11 :
    (rootPart11.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal12 :
    (rootPart12.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal13 :
    (rootPart13.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal14 :
    (rootPart14.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal15 :
    (rootPart15.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal16 :
    (rootPart16.all (sealOne table order target)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seal17 :
    (rootPart17.all (sealOne table order target)) = true := by decide +kernel

private theorem checked : (tableAvailable table order target).all (sealOne table order target) = true := by
  simp only [rootsAreFirst, roots, List.all_append, seal0, seal1, seal2, seal3, seal4, seal5, seal6, seal7, seal8, seal9, seal10, seal11, seal12, seal13, seal14, seal15, seal16, seal17, Bool.and_self]

end PEqualNP.Outside.L_meta_139075_aux

open PEqualNP.AndCount PEqualNP.Outside.L_meta_139075_aux in
theorem PEqualNP.Outside.L_meta_139075 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 4 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, sep⟩
  have boundary r := sep (row r) (rowOK r)
  obtain ⟨chosen, count, inside, cover⟩ := masksOfCircuit row requirements options optionsComplete C small
    (fun r => (boundary r).1) (fun r => (boundary r).2) rowCover rowAntichain required
  have excludesTwo : ∀ d ∈ bad, ∀ tail : List ℕ, tail.length ≤ 2 →
      (∀ w ∈ tail, w ∈ options) → covers d tail → False := by
    intro d hd tail smallTail allowed tailCover
    obtain ⟨q, hq⟩ := hard d hd
    have width : requirements.length = 84 := by rfl
    have all : ∀ j, d.testBit j = true → j ∈ order := by
      intro j hj
      have use := congrArg (fun w : ℕ => w.testBit j) (within d hd)
      have ht : target.testBit j = true := by
        simpa only [Nat.testBit_and, hj, Bool.true_and] using use
      exact orderFull ⟨j, by simpa only [target, fullBits, width, decide_eq_true_eq] using ht⟩
    rw [← packsCorrect] at hq
    exact checkedBlocksExclude optionCount optionAt order seed seedIn all hq tail smallTail allowed tailCover

  have seals := sealsOfCheck table order bad target honest checked
  rw [optionsMatch] at seals
  exact excludesFour options order bad target seed seedIn excludesTwo within
    seals chosen count inside cover
