import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_5060

namespace Anchor

open PEqualNP.AndCount

private theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (val val' : Fin k → Bool) (h : ∀ j : Fin k, j < i → val j = val' j) :
    AndCountCircuit.sideTrue U B F i val = AndCountCircuit.sideTrue U B F i val' := by
  unfold AndCountCircuit.sideTrue
  rw [decide_eq_decide]
  constructor
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [← h j hlt]; exact hv⟩
  · rintro (h1 | ⟨j, hj, hlt, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hlt, by rw [h j hlt]; exact hv⟩

private theorem fuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d d' : ℕ) (i : Fin C.size), i.val < d → i.val < d' →
      C.gateValFuel U d i = C.gateValFuel U d' i := by
  intro d
  induction d with
  | zero =>
    intro d' i h
    exact absurd h (Nat.not_lt_zero _)
  | succ e ih =>
    intro d' i h h'
    cases d' with
    | zero => exact absurd h' (Nat.not_lt_zero _)
    | succ e' =>
      have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateValFuel U e' j := by
        intro j hj
        have hji : j.val < i.val := hj
        exact ih e' j (by omega) (by omega)
      show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) =
        (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e') &&
          AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e'))
      rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

private theorem gateVal_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have hi : i.val < C.size := i.2
  obtain ⟨e, he⟩ : ∃ e, C.size = e + 1 := ⟨C.size - 1, by omega⟩
  have key : ∀ j : Fin C.size, j < i → C.gateValFuel U e j = C.gateVal U j := by
    intro j hj
    have hji : j.val < i.val := hj
    exact fuel_indep C U e C.size j (by omega) j.2
  have h1 : C.gateVal U i = C.gateValFuel U (e + 1) i :=
    fuel_indep C U C.size (e + 1) i i.2 (by omega)
  rw [h1]
  show (AndCountCircuit.sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U e) &&
      AndCountCircuit.sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U e)) = _
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ key,
    sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ key]

def signal {n k : ℕ} (U A : Finset (Fin n)) (P : Finset (Fin k))
    (val : Fin k → Bool) : Prop :=
  (∃ v ∈ A, v ∈ U) ∨ ∃ j ∈ P, val j = true

private theorem gate_spec {n : ℕ} (C : AndCountCircuit n) (hw : C.WellFormed)
    (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = true ↔ signal U (C.leftVars i) (C.leftGates i) (C.gateVal U) ∧
      signal U (C.rightVars i) (C.rightGates i) (C.gateVal U) := by
  rw [gateVal_eq, Bool.and_eq_true]
  simp only [signal, AndCountCircuit.sideTrue, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
    · rcases hr with h | ⟨j, hj, _, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, hv⟩
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_⟩
    · rcases hl with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).1 j hj, hv⟩
    · rcases hr with h | ⟨j, hj, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, (hw i).2 j hj, hv⟩

private def expandVars {n m : ℕ} (i : Fin (m + 1)) (B A : Finset (Fin n))
    (P : Finset (Fin (m + 1))) : Finset (Fin n) :=
  A ∪ if i ∈ P then B else ∅

private def expandRefs {m : ℕ} (i : Fin (m + 1)) (F P : Finset (Fin (m + 1))) :
    Finset (Fin m) :=
  Finset.univ.filter (fun k => i.succAbove k ∈ P ∨ i ∈ P ∧ i.succAbove k ∈ F)

private theorem mem_expandVars {n m : ℕ} (i : Fin (m + 1)) (B A : Finset (Fin n))
    (P : Finset (Fin (m + 1))) (v : Fin n) :
    v ∈ expandVars i B A P ↔ v ∈ A ∨ i ∈ P ∧ v ∈ B := by
  by_cases h : i ∈ P <;> simp [expandVars, h]

private theorem mem_expandRefs {m : ℕ} (i : Fin (m + 1)) (F P : Finset (Fin (m + 1)))
    (k : Fin m) :
    k ∈ expandRefs i F P ↔ i.succAbove k ∈ P ∨ i ∈ P ∧ i.succAbove k ∈ F := by
  simp [expandRefs]

private theorem signal_expand {n m : ℕ} (i : Fin (m + 1)) (U B A : Finset (Fin n))
    (F P : Finset (Fin (m + 1))) (val : Fin (m + 1) → Bool) (val' : Fin m → Bool)
    (before : ∀ j ∈ F, j < i) (expand : val i = true ↔ signal U B F val)
    (agree : ∀ k ∈ expandRefs i F P, val' k = val (i.succAbove k)) :
    signal U (expandVars i B A P) (expandRefs i F P) val' ↔ signal U A P val := by
  constructor
  · rintro (⟨v, hv, hu⟩ | ⟨k, hk, ht⟩)
    · rcases (mem_expandVars i B A P v).mp hv with hvA | ⟨hi, hvB⟩
      · exact Or.inl ⟨v, hvA, hu⟩
      · exact Or.inr ⟨i, hi, expand.mpr (Or.inl ⟨v, hvB, hu⟩)⟩
    · rw [agree k hk] at ht
      rcases (mem_expandRefs i F P k).mp hk with hP | ⟨hi, hF⟩
      · exact Or.inr ⟨_, hP, ht⟩
      · exact Or.inr ⟨i, hi, expand.mpr (Or.inr ⟨_, hF, ht⟩)⟩
  · rintro (⟨v, hv, hu⟩ | ⟨j, hj, ht⟩)
    · exact Or.inl ⟨v, (mem_expandVars i B A P v).mpr (Or.inl hv), hu⟩
    · by_cases hji : j = i
      · subst j
        rcases expand.mp ht with ⟨v, hv, hu⟩ | ⟨l, hl, ht'⟩
        · exact Or.inl ⟨v, (mem_expandVars i B A P v).mpr (Or.inr ⟨hj, hv⟩), hu⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt (before l hl))
          have hk := (mem_expandRefs i F P k).mpr (Or.inr ⟨hj, hl⟩)
          exact Or.inr ⟨k, hk, (agree k hk).trans ht'⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        have hk := (mem_expandRefs i F P k).mpr (Or.inl hj)
        exact Or.inr ⟨k, hk, (agree k hk).trans ht⟩

variable {n : ℕ}

def vars (C : AndCountCircuit n) (i : Fin C.size) (left : Bool) :=
  if left then C.leftVars i else C.rightVars i

def refs (C : AndCountCircuit n) (i : Fin C.size) (left : Bool) :=
  if left then C.leftGates i else C.rightGates i

def fires (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (left : Bool) := signal U (vars C i left) (refs C i left) (C.gateVal U)

private def Removal {n : ℕ} (C : AndCountCircuit n) (D : Set (Finset (Fin n)))
    (i : Fin C.size) (B : Finset (Fin n)) : Prop :=
  ∃ C' : AndCountCircuit n, ∃ f : Fin C'.size → Fin C.size,
    C'.WellFormed ∧ C'.size + 1 = C.size ∧ StrictMono f ∧
    (∀ j, j ≠ i ↔ ∃ k, f k = j) ∧
    (∀ k v, v ∉ B → (v ∈ C'.leftVars k ↔ v ∈ C.leftVars (f k)) ∧
      (v ∈ C'.rightVars k ↔ v ∈ C.rightVars (f k))) ∧
    ∀ U ∈ D, C'.eval U = C.eval U ∧ (∀ j, C'.gateVal U j = C.gateVal U (f j)) ∧
      ∀ j b, fires C' U j b ↔ fires C U (f j) b

private theorem eliminate {n m : ℕ}
    (lv rv : Fin (m + 1) → Finset (Fin n)) (lg rg : Fin (m + 1) → Finset (Fin (m + 1)))
    (ov : Finset (Fin n)) (og : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (D : Set (Finset (Fin n))) (B : Finset (Fin n)) (F : Finset (Fin (m + 1)))
    (hw : (AndCountCircuit.mk (m + 1) lv lg rv rg ov og).WellFormed) (before : ∀ j ∈ F, j < i)
    (same : ∀ U ∈ D, (AndCountCircuit.mk (m + 1) lv lg rv rg ov og).gateVal U i = true ↔
      signal U B F ((AndCountCircuit.mk (m + 1) lv lg rv rg ov og).gateVal U)) :
    Removal (AndCountCircuit.mk (m + 1) lv lg rv rg ov og) D i B := by
  let C : AndCountCircuit n := ⟨m + 1, lv, lg, rv, rg, ov, og⟩
  let C' : AndCountCircuit n :=
    ⟨m, fun j => expandVars i B (lv (i.succAbove j)) (lg (i.succAbove j)),
      fun j => expandRefs i F (lg (i.succAbove j)),
      fun j => expandVars i B (rv (i.succAbove j)) (rg (i.succAbove j)),
      fun j => expandRefs i F (rg (i.succAbove j)),
      expandVars i B ov og, expandRefs i F og⟩
  have lt_ref (j k : Fin m) (P : Finset (Fin (m + 1)))
      (old : ∀ l ∈ P, l < i.succAbove j) (hk : k ∈ expandRefs i F P) : k < j := by
    apply Fin.succAbove_lt_succAbove_iff.mp
    rcases (mem_expandRefs i F P k).mp hk with hp | ⟨hi, hf⟩
    · exact old _ hp
    · exact (before _ hf).trans (old i hi)
  have hw' : C'.WellFormed := by
    intro j
    exact ⟨fun k hk => lt_ref j k _ (hw (i.succAbove j)).1 hk,
      fun k hk => lt_ref j k _ (hw (i.succAbove j)).2 hk⟩
  refine ⟨C', i.succAbove, hw', rfl, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    exact Fin.succAbove_lt_succAbove_iff.mpr hjk
  · intro j
    exact ⟨Fin.exists_succAbove_eq, by rintro ⟨k, rfl⟩; exact Fin.succAbove_ne i k⟩
  · intro k v hv
    change (v ∈ expandVars i B _ _ ↔ v ∈ lv _) ∧ (v ∈ expandVars i B _ _ ↔ v ∈ rv _)
    simp only [mem_expandVars, hv, and_false, or_false, and_self]
  intro U hU
  have values (j : Fin m) : C'.gateVal U j = C.gateVal U (i.succAbove j) := by
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin m → Fin m → Prop)).induction with
    | h j ih =>
      rw [Bool.eq_iff_iff, gate_spec C' hw', gate_spec C hw]
      exact and_congr
        (signal_expand i U B _ F _ _ _ before (same U hU)
          (fun k hk => ih k (lt_ref j k _ (hw (i.succAbove j)).1 hk)))
        (signal_expand i U B _ F _ _ _ before (same U hU)
          (fun k hk => ih k (lt_ref j k _ (hw (i.succAbove j)).2 hk)))
  refine ⟨?_, values, ?_⟩
  · unfold AndCountCircuit.eval
    rw [decide_eq_decide]
    exact signal_expand i U B ov F og _ _ before (same U hU) (fun k _ => values k)
  · intro j b
    cases b
    · exact signal_expand i U B _ F _ _ _ before (same U hU) (fun k _ => values k)
    · exact signal_expand i U B _ F _ _ _ before (same U hU) (fun k _ => values k)

private theorem remove_one {n : ℕ} (C : AndCountCircuit n) (D : Set (Finset (Fin n)))
    (i : Fin C.size) (hw : C.WellFormed) (B : Finset (Fin n)) (F : Finset (Fin C.size))
    (before : ∀ j ∈ F, j < i)
    (same : ∀ U ∈ D, C.gateVal U i = true ↔ signal U B F (C.gateVal U)) :
    Removal C D i B := by
  rcases C with ⟨s, lv, lg, rv, rg, ov, og⟩
  cases s with
  | zero => exact Fin.elim0 i
  | succ m => exact eliminate lv rv lg rg ov og i D B F hw before same

theorem gate_sides (C : AndCountCircuit n) (hw : C.WellFormed)
    (U : Finset (Fin n)) (i : Fin C.size) (b : Bool) :
    C.gateVal U i = true ↔ fires C U i b ∧ fires C U i (!b) := by
  cases b <;> simpa [fires, vars, refs, and_comm] using gate_spec C hw U i

theorem refs_lt (C : AndCountCircuit n) (hw : C.WellFormed) (i : Fin C.size)
    (b : Bool) : ∀ j ∈ refs C i b, j < i := by
  cases b
  · exact (hw i).2
  · exact (hw i).1

theorem contract_readers (C : AndCountCircuit n) (wf : C.WellFormed)
    (domain : Set (Finset (Fin n))) (T : Finset (Fin C.size))
    (side : Fin C.size → Bool) (on : ∀ i ∈ T, ∀ U ∈ domain, fires C U i (!(side i))) :
    ∃ D : AndCountCircuit n, ∃ f : Fin D.size → Fin C.size,
      D.WellFormed ∧ D.size + T.card = C.size ∧ StrictMono f ∧
      (∀ j, j ∉ T ↔ ∃ k, f k = j) ∧
      ∀ U ∈ domain, D.eval U = C.eval U ∧ (∀ k, D.gateVal U k = C.gateVal U (f k)) ∧
        ∀ k b, fires D U k b ↔ fires C U (f k) b := by
  classical
  generalize count : T.card = m
  induction m generalizing C with
  | zero =>
    have empty := Finset.card_eq_zero.mp count
    subst T
    exact ⟨C, id, wf, by simp, strictMono_id, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨E, f, ew, es, mono, ran, _, sem⟩ := remove_one C domain i wf
      (vars C i (side i)) (refs C i (side i)) (refs_lt C wf i (side i)) (by
        intro U hu
        exact (gate_sides C wf U i (side i)).trans (and_iff_left (on i hi U hu)))
    let S := Finset.univ.filter fun j => f j ∈ T
    have nf (j) : f j ≠ i := (ran _).mpr ⟨j,rfl⟩
    have img : S.image f = T.erase i := by
      ext j
      constructor
      · intro h
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_erase.mpr ⟨nf k, (Finset.mem_filter.mp hk).2⟩
      · intro h
        obtain ⟨ne, hj⟩ := Finset.mem_erase.mp h
        obtain ⟨k, rfl⟩ := (ran _).mp ne
        exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
    have sz : S.card = m := by
      have eq := congrArg Finset.card img
      rw [Finset.card_image_of_injective _ mono.injective, Finset.card_erase_of_mem hi] at eq
      omega
    obtain ⟨D, g, dw, ds, monog, rang, semg⟩ := ih E ew S (fun j => side (f j)) (by
      intro j hj U hU
      exact ((sem U hU).2.2 j _).mpr (on (f j) (Finset.mem_filter.mp hj).2 U hU)) sz
    refine ⟨D, f ∘ g, dw, by omega, mono.comp monog, ?_, ?_⟩
    · intro j
      constructor
      · intro hj
        obtain ⟨k, rfl⟩ := (ran j).mp (fun eq => hj (eq.symm ▸ hi))
        obtain ⟨z, hz⟩ := (rang k).mp (fun h => hj (Finset.mem_filter.mp h).2)
        exact ⟨z,congrArg f hz⟩
      · rintro ⟨z,rfl⟩ h
        exact (rang _).mpr ⟨z,rfl⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · intro U hu
      have a := sem U hu
      have b := semg U hu
      exact ⟨b.1.trans a.1, fun j => (b.2.1 j).trans (a.2.1 _),
        fun j t => (b.2.2 j t).trans (a.2.2 _ t)⟩

private theorem signal_transport {m : ℕ} {U V B : Finset (Fin n)} {F : Finset (Fin m)}
    {u v : Fin m → Bool} (h : U ⊆ V) (step : ∀ j ∈ F, u j = true → v j = true) :
    signal U B F u → signal V B F v := by
  rintro (⟨x, hx, hu⟩ | ⟨j, hj, ht⟩)
  · exact Or.inl ⟨x, hx, h hu⟩
  · exact Or.inr ⟨j, hj, step j hj ht⟩

private noncomputable def cleanVars (C : AndCountCircuit n) (i : Fin C.size) (b : Bool) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => fires C {x} i b ∧ C.gateVal {x} i = false

private noncomputable def clean (C : AndCountCircuit n) : AndCountCircuit n where
  size := C.size
  leftVars i := cleanVars C i true
  rightVars i := cleanVars C i false
  leftGates := C.leftGates
  rightGates := C.rightGates
  outVars := Finset.univ.filter fun x => C.eval {x} = true
  outGates := C.outGates

private theorem clean_raw (C : AndCountCircuit n) (i : Fin C.size) (b : Bool) (x : Fin n) :
    x ∈ vars (clean C) i b ↔ fires C {x} i b ∧ C.gateVal {x} i = false := by
  cases b <;> simp [clean, cleanVars, vars]

private theorem clean_refs (C : AndCountCircuit n) (i : Fin C.size) (b : Bool) :
    refs (clean C) i b = refs C i b := by cases b <;> rfl

private theorem gate_mono (C : AndCountCircuit n) (wf : C.WellFormed) {U V : Finset (Fin n)}
    (sub : U ⊆ V) (i : Fin C.size) : C.gateVal U i = true → C.gateVal V i = true := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
  | h i ih =>
    rw [gate_spec C wf, gate_spec C wf]
    intro h
    exact ⟨signal_transport sub (fun j hj => ih j ((wf i).1 _ hj)) h.1,
      signal_transport sub (fun j hj => ih j ((wf i).2 _ hj)) h.2⟩

theorem clean_semantics (C : AndCountCircuit n) (wf : C.WellFormed) :
    (clean C).WellFormed ∧ (∀ U, (clean C).eval U = C.eval U) ∧
    (∀ i, Disjoint ((clean C).leftVars i) ((clean C).rightVars i)) ∧
    ∀ x i, (clean C).gateVal {x} i = false := by
  classical
  have cw : (clean C).WellFormed := wf
  have monoSide {U V : Finset (Fin n)} (sub : U ⊆ V) (i : Fin C.size) (b : Bool) :
      fires C U i b → fires C V i b :=
    signal_transport sub (fun j _ => gate_mono C wf sub j)
  have main (U : Finset (Fin n)) (i : Fin C.size) :
      C.gateVal U i = true ↔
        (∃ x ∈ U, C.gateVal {x} i = true) ∨ (clean C).gateVal U i = true := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      have sideEq (b : Bool) : fires C U i b ↔
          (∃ x ∈ U, C.gateVal {x} i = true) ∨ fires (clean C) U i b := by
        have put (x : Fin n) (hx : x ∈ U) (h : fires C {x} i b) :
            (∃ x ∈ U, C.gateVal {x} i = true) ∨ fires (clean C) U i b := by
          cases eq : C.gateVal {x} i with
          | true => exact Or.inl ⟨_, hx, eq⟩
          | false => exact Or.inr (Or.inl ⟨_, (clean_raw C i b x).mpr ⟨h,eq⟩, hx⟩)
        constructor
        · rintro (⟨x,hx,hu⟩ | ⟨j,hj,hv⟩)
          · exact put x hu (Or.inl ⟨_,hx,by simp⟩)
          · rcases (ih j (refs_lt C wf i b _ hj)).mp hv with ⟨x,hu,ht⟩ | new
            · exact put x hu (Or.inr ⟨_,hj,ht⟩)
            · exact Or.inr (Or.inr ⟨j,(clean_refs C i b).symm ▸ hj,new⟩)
        · rintro (⟨x,hu,ht⟩ | ⟨x,hx,hu⟩ | ⟨j,hj,ht⟩)
          · exact monoSide (Finset.singleton_subset_iff.mpr hu) i b ((gate_sides C wf _ i b).mp ht).1
          · exact monoSide (Finset.singleton_subset_iff.mpr hu) i b ((clean_raw C i b x).mp hx).1
          · rw [clean_refs] at hj
            exact Or.inr ⟨_,hj,(ih j (refs_lt C wf i b _ hj)).mpr (Or.inr ht)⟩
      rw [gate_sides C wf U i true, gate_sides (clean C) cw U i true, sideEq, sideEq, or_and_left]
  have dis (i : Fin C.size) : Disjoint ((clean C).leftVars i) ((clean C).rightVars i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a := (clean_raw C i true x).mp hx
    have b := (clean_raw C i false x).mp hy
    have on := (gate_sides C wf {x} i true).mpr ⟨a.1,b.1⟩
    rw [a.2] at on
    contradiction
  refine ⟨cw, ?_, dis, ?_⟩
  · intro U
    rw [Bool.eq_iff_iff]
    simp only [AndCountCircuit.eval, decide_eq_true_eq]
    constructor
    · rintro (⟨x,hx,hu⟩ | ⟨j,hj,ht⟩)
      · have e : C.eval {x} = true := (Finset.mem_filter.mp hx).2
        simp only [AndCountCircuit.eval, decide_eq_true_eq, Finset.mem_singleton] at e
        rcases e with ⟨y,hy,rfl⟩ | ⟨j,hj,on⟩
        · exact Or.inl ⟨_,hy,hu⟩
        · exact Or.inr ⟨_,hj,gate_mono C wf (Finset.singleton_subset_iff.mpr hu) j on⟩
      · exact Or.inr ⟨_,hj,(main U j).mpr (Or.inr ht)⟩
    · rintro (⟨x,hx,hu⟩ | ⟨j,hj,ht⟩)
      · exact Or.inl ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [AndCountCircuit.eval,hx]⟩,hu⟩
      · rcases (main U j).mp ht with ⟨x,hu,h⟩ | h
        · refine Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu⟩
          exact decide_eq_true (Or.inr ⟨j,hj,h⟩)
        · exact Or.inr ⟨_,hj,h⟩
  · intro x i
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      cases eq : (clean C).gateVal {x} i with
      | false => rfl
      | true =>
        have pair := (gate_spec (clean C) cw _ i).mp eq
        have raw (b : Bool) (lit : fires (clean C) {x} i b) : x ∈ vars (clean C) i b := by
          rcases lit with ⟨v,hv,hu⟩ | ⟨j,hj,on⟩
          · exact (Finset.mem_singleton.mp hu) ▸ hv
          · rw [ih j (refs_lt (clean C) cw i b _ hj)] at on
            contradiction
        exact (Finset.disjoint_left.mp (dis i) (raw true pair.1) (raw false pair.2)).elim

noncomputable def litGates (C : AndCountCircuit n) (P : Finset (Fin n)) :
    Finset (Fin C.size) := by
  classical
  exact Finset.univ.filter fun i => fires C P i true ∨ fires C P i false

private def masked (C : AndCountCircuit n) (A : Finset (Fin n)) : AndCountCircuit n where
  size := C.size
  leftVars i := C.leftVars i ∩ A
  rightVars i := C.rightVars i ∩ A
  leftGates := C.leftGates
  rightGates := C.rightGates
  outVars := C.outVars ∩ A
  outGates := C.outGates

private theorem masked_semantics (C : AndCountCircuit n) (wf : C.WellFormed)
    (A P U : Finset (Fin n)) (neg : C.eval P = false)
    (dead : ∀ i b, ¬ fires C P i b) :
    (masked C A).eval U = C.eval (P ∪ (U ∩ A)) ∧
    ∀ i b, fires (masked C A) U i b ↔ fires C (P ∪ (U ∩ A)) i b := by
  let V := P ∪ (U ∩ A)
  have move (B : Finset (Fin n)) (F : Finset (Fin C.size))
      (miss : ∀ x ∈ B, x ∉ P) (refsAgree : ∀ j ∈ F, (masked C A).gateVal U j = C.gateVal V j) :
      signal U (B ∩ A) F ((masked C A).gateVal U) ↔ signal V B F (C.gateVal V) := by
    constructor
    · rintro (⟨x,h,hu⟩ | ⟨j,hj,h⟩)
      · obtain ⟨hb,ha⟩ := Finset.mem_inter.mp h
        exact Or.inl ⟨_,hb,Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,ha⟩)⟩
      · exact Or.inr ⟨_,hj,(refsAgree j hj) ▸ h⟩
    · rintro (⟨x,hb,hu⟩ | ⟨j,hj,h⟩)
      · obtain ⟨hu,ha⟩ := Finset.mem_inter.mp ((Finset.mem_union.mp hu).resolve_left (miss x hb))
        exact Or.inl ⟨_,Finset.mem_inter.mpr ⟨hb,ha⟩,hu⟩
      · exact Or.inr ⟨_,hj,(refsAgree j hj).symm ▸ h⟩
  have step (i : Fin C.size) (b : Bool) (eq : ∀ j, j < i → (masked C A).gateVal U j = C.gateVal V j) :
      fires (masked C A) U i b ↔ fires C V i b := by
    have miss : ∀ x ∈ vars C i b, x ∉ P := fun x hx hp => dead i b (Or.inl ⟨x,hx,hp⟩)
    have h := move _ _ miss (fun j hj => eq j (refs_lt C wf i b j hj))
    cases b <;> exact h
  have value (i : Fin C.size) : (masked C A).gateVal U i = C.gateVal V i := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      rw [Bool.eq_iff_iff,gate_sides (masked C A) wf _ i true,gate_sides C wf _ i true]
      exact and_congr (step i _ ih) (step i _ ih)
  refine ⟨?_, fun i b => step i b (fun j _ => value j)⟩
  unfold AndCountCircuit.eval
  rw [decide_eq_decide]
  apply move _ _ _ (fun j _ => value j)
  intro x hx hp
  have yes : C.eval P = true := decide_eq_true (Or.inl ⟨x,hx,hp⟩)
  rw [neg] at yes
  contradiction

theorem normalized_restriction (C : AndCountCircuit n) (wf : C.WellFormed)
    (P A : Finset (Fin n)) (neg : C.eval P = false) :
    ∃ D : AndCountCircuit n, ∃ f : Fin D.size → Fin C.size,
      D.WellFormed ∧ D.size + (litGates C P).card = C.size ∧ StrictMono f ∧
      (∀ j, j ∉ litGates C P ↔ ∃ k, f k = j) ∧
      (∀ U, D.eval U = C.eval (P ∪ (U ∩ A))) ∧
      (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧
      (∀ x i, D.gateVal {x} i = false) ∧
      (∀ x, x ∈ D.outVars ↔ C.eval (P ∪ ({x} ∩ A)) = true) ∧
      ∀ i b x, x ∈ vars D i b ↔ fires C (P ∪ ({x} ∩ A)) (f i) b ∧
        C.gateVal (P ∪ ({x} ∩ A)) (f i) = false := by
  classical
  let T := litGates C P
  let b := fun i => decide (¬ fires C P i true)
  let dom : Set (Finset (Fin n)) := {U | P ⊆ U}
  have alit (i : Fin C.size) (hi : i ∈ T) : fires C P i (!(b i)) := by
    obtain h | h := (Finset.mem_filter.mp hi).2
    · simp [b,h]
    · by_cases a : fires C P i true
      · simp [b,a]
      · simpa [b,a] using h
  obtain ⟨E,f,ew,size,mono,ran,sem⟩ := contract_readers C wf dom T b (by
    intro i hi U hu
    exact signal_transport hu (fun j _ => gate_mono C wf hu j) (alit i hi))
  have base := sem P (Finset.Subset.rfl : P ⊆ P)
  have dead (i : Fin E.size) (t : Bool) : ¬ fires E P i t := by
    intro h
    have orig := (base.2.2 i t).mp h
    apply (ran (f i)).mpr ⟨i,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases t
    · exact Or.inr orig
    · exact Or.inl orig
  let M := masked E A
  have mw : M.WellFormed := ew
  have mp (U) := masked_semantics E ew A P U (base.1.trans neg) dead
  have tr (U : Finset (Fin n)) := sem (P ∪ (U ∩ A)) (Finset.subset_union_left : P ⊆ _)
  have val (U) (i : Fin E.size) : M.gateVal U i = C.gateVal (P ∪ (U ∩ A)) (f i) := by
    rw [Bool.eq_iff_iff,gate_sides M mw _ i true,gate_sides C wf _ (f i) true]
    exact and_congr (((mp U).2 i _).trans ((tr U).2.2 i _))
      (((mp U).2 i _).trans ((tr U).2.2 i _))
  obtain ⟨dw,ev,dis,single⟩ := clean_semantics M mw
  refine ⟨clean M,f,dw,size,mono,ran,fun U => (ev U).trans ((mp U).1.trans (tr U).1),
    dis,single,?_,?_⟩
  · intro x
    change x ∈ (Finset.univ.filter fun y => M.eval {y} = true) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [(mp {x}).1,(tr {x}).1]
  · intro i t x
    exact (clean_raw M i t x).trans (and_congr (((mp {x}).2 i t).trans ((tr {x}).2.2 i t))
      (by rw [val {x} i]))

private def bypass (C : AndCountCircuit n) (i : Fin C.size) (b : Bool) :
    AndCountCircuit n where
  size := C.size
  leftVars j := if j = i then vars C i (!b) else C.leftVars j
  rightVars j := if j = i then vars C i (!b) else C.rightVars j
  leftGates j := if j = i then refs C i (!b) else C.leftGates j
  rightGates j := if j = i then refs C i (!b) else C.rightGates j
  outVars := C.outVars
  outGates := C.outGates

private theorem bypass_wf (C : AndCountCircuit n) (hw : C.WellFormed) (i : Fin C.size)
    (b : Bool) : (bypass C i b).WellFormed := by
  intro (j : Fin C.size)
  change (∀ k ∈ (if j = i then refs C i (!b) else C.leftGates j), k < j) ∧
    (∀ k ∈ (if j = i then refs C i (!b) else C.rightGates j), k < j)
  by_cases hj : j = i
  · subst j
    simpa [bypass] using And.intro (refs_lt C hw i (!b)) (refs_lt C hw i (!b))
  · simpa [bypass, hj] using hw j

private theorem eval_transport (C D : AndCountCircuit n) (hs : D.size = C.size)
    (hv : C.outVars = D.outVars) (hg : ∀ j, j ∈ C.outGates → j.cast hs.symm ∈ D.outGates)
    {U V : Finset (Fin n)} (hUV : U ⊆ V)
    (h : ∀ j, C.gateVal U j = true → D.gateVal V (j.cast hs.symm) = true) :
    C.eval U = true → D.eval V = true := by
  simp only [AndCountCircuit.eval, decide_eq_true_eq]
  rintro (⟨x, hx, hu⟩ | ⟨j, hj, ht⟩)
  · exact Or.inl ⟨x, hv ▸ hx, hUV hu⟩
  · exact Or.inr ⟨_, hg j hj, h j ht⟩

private theorem bypass_lower (C : AndCountCircuit n) (hw : C.WellFormed)
    (i : Fin C.size) (b : Bool) (U : Finset (Fin n)) :
    C.eval U = true → (bypass C i b).eval U = true := by
  apply eval_transport C (bypass C i b) rfl rfl (fun _ h => h) (Finset.Subset.rfl)
  intro j
  induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
  | h j ih =>
    intro hj
    apply (gate_spec _ (bypass_wf C hw i b) U j).mpr
    by_cases e : j = i
    · subst j
      have t := ((gate_sides C hw U i b).mp hj).2
      have h' := signal_transport (Finset.Subset.rfl) (fun k hk => ih k (refs_lt C hw i (!b) k hk)) t
      simpa [bypass] using And.intro h' h'
    · have t := (gate_spec C hw U j).mp hj
      simpa [bypass, e] using And.intro
        (signal_transport (Finset.Subset.rfl) (fun k hk => ih k ((hw j).1 k hk)) t.1)
        (signal_transport (Finset.Subset.rfl) (fun k hk => ih k ((hw j).2 k hk)) t.2)

private theorem bypass_upper (C : AndCountCircuit n) (hw : C.WellFormed)
    (i : Fin C.size) (b : Bool) {U V : Finset (Fin n)} (hUV : U ⊆ V)
    (on : fires C V i (!b) → fires C V i b) :
    (bypass C i b).eval U = true → C.eval V = true := by
  apply eval_transport (bypass C i b) C rfl rfl (fun _ h => h) hUV
  intro j
  induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
  | h j ih =>
    intro hj
    have t := (gate_spec _ (bypass_wf C hw i b) U j).mp hj
    by_cases e : j = i
    · subst j
      apply (gate_sides C hw V i b).mpr
      have kept : fires C V i (!b) := signal_transport hUV (fun k hk => ih k (refs_lt C hw i (!b) k hk))
        (by simpa [bypass] using t.1)
      exact ⟨on kept,kept⟩
    · apply (gate_spec C hw V j).mpr
      have tl := t.1
      have tr := t.2
      simp only [bypass, ite_eq_right e] at tl tr
      exact ⟨signal_transport hUV (fun k hk => ih k ((hw j).1 k hk)) tl,
             signal_transport hUV (fun k hk => ih k ((hw j).2 k hk)) tr⟩

def readers (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter fun j => v ∈ C.leftVars j ∨ v ∈ C.rightVars j

theorem mask_inputs (C : AndCountCircuit n) (wf : C.WellFormed) (A : Finset (Fin n))
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zero : ∀ x i, C.gateVal {x} i = false) (w : Fin n) :
    ∃ D : AndCountCircuit n, D.size = C.size ∧ D.WellFormed ∧
      (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧
      (∀ U, D.eval U = C.eval (U ∩ A)) ∧
      ∀ x ∈ A, (readers D x).card = (readers C x).card := by
  have gates (j : Fin C.size) : C.gateVal ∅ j = false :=
    Bool.eq_false_iff.mpr (fun on => by
      have h := gate_mono C wf (Finset.empty_subset {w}) j on
      rw [zero] at h
      contradiction)
  have dead (j : Fin C.size) (b : Bool) : ¬fires C ∅ j b := by
    simp [fires,signal,gates]
  have neg : C.eval ∅ = false := by simp [AndCountCircuit.eval,gates]
  refine ⟨masked C A,rfl,wf,fun i => (dis i).mono Finset.inter_subset_left Finset.inter_subset_left,
    fun U => by simpa using (masked_semantics C wf A ∅ U neg dead).1,?_⟩
  intro x hx
  change (Finset.univ.filter fun i : Fin C.size => x ∈ C.leftVars i ∩ A ∨ x ∈ C.rightVars i ∩ A).card = _
  simp [readers,hx]

private def mute (C : AndCountCircuit n) (i : Fin C.size) : AndCountCircuit n where
  size := C.size
  leftVars j := if j = i then ∅ else C.leftVars j
  leftGates j := if j = i then ∅ else C.leftGates j
  rightVars := C.rightVars
  rightGates := C.rightGates
  outVars := C.outVars
  outGates := C.outGates

theorem drop_gate (C : AndCountCircuit n) (wf : C.WellFormed) (i : Fin C.size) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 = C.size ∧
      (∀ U, D.eval U = true → C.eval U = true) ∧
      (∀ U, C.gateVal U i = false → D.eval U = C.eval U) ∧
      ∀ U V, U ⊆ V → D.eval U = true → D.eval V = true := by
  let E := mute C i
  have ew : E.WellFormed := by
    intro (j : Fin C.size)
    change (∀ k ∈ (if j = i then ∅ else C.leftGates j), k < j) ∧ (∀ k ∈ C.rightGates j, k < j)
    by_cases eq : j = i
    · simp only [eq,ite_true]
      exact ⟨fun k hk => (Finset.notMem_empty k hk).elim,(wf i).2⟩
    · rw [ite_eq_right eq]
      exact wf j
  have off (U) : E.gateVal U i = false := Bool.eq_false_iff.mpr (fun h => by
    have l := ((gate_spec E ew U i).mp h).1
    rcases l with ⟨x,h,_⟩ | ⟨k,h,_⟩
    · change x ∈ (if i = i then ∅ else C.leftVars i) at h
      simp at h
    · change k ∈ (if i = i then ∅ else C.leftGates i) at h
      simp only [ite_true,eq_self] at h
      exact Finset.notMem_empty (α := Fin C.size) k h)
  obtain ⟨D,f,dw,sz,_,_,_,agree⟩ := remove_one E Set.univ i ew ∅ ∅ (by simp)
    (fun U _ => by simp [off,signal])
  have compare (U : Finset (Fin n)) (forward : Bool)
      (safe : forward = false → C.gateVal U i = false) :
      ∀ j : Fin C.size, (if forward then E.gateVal U j else C.gateVal U j) = true →
        (if forward then C.gateVal U j else E.gateVal U j) = true := by
    intro j
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h j ih =>
      by_cases eq : j = i
      · subst j
        cases forward <;> simp_all
      · have step {X Y : Fin C.size → Bool} (prior : ∀ k < j, X k = true → Y k = true)
            (L : signal U (C.leftVars j) (C.leftGates j) X)
            (R : signal U (C.rightVars j) (C.rightGates j) X) :=
          And.intro (signal_transport Finset.Subset.rfl (fun k hk => prior k ((wf j).1 k hk)) L)
            (signal_transport Finset.Subset.rfl (fun k hk => prior k ((wf j).2 k hk)) R)
        cases forward
        · simp only [Bool.false_eq_true,ite_false] at ih ⊢
          intro yes
          have h := (gate_spec C wf U j).mp yes
          apply (gate_spec E ew U j).mpr
          simpa only [E,mute,ite_eq_right eq] using step ih h.1 h.2
        · simp only [ite_true] at ih ⊢
          intro yes
          have h := (gate_spec E ew U j).mp yes
          simp only [E,mute,ite_eq_right eq] at h
          exact (gate_spec C wf U j).mpr (step ih h.1 h.2)
  have down (U) : E.eval U = true → C.eval U = true :=
    eval_transport E C rfl rfl (fun _ h => h) Finset.Subset.rfl (compare U true (by simp))
  refine ⟨D,dw,sz,fun U h => down U ((agree U (Set.mem_univ U)).1 ▸ h),?_,?_⟩
  · intro U quiet
    rw [(agree U (Set.mem_univ U)).1,Bool.eq_iff_iff]
    exact ⟨down U,eval_transport C E rfl rfl (fun _ h => h) Finset.Subset.rfl
      (compare U false (fun _ => quiet))⟩
  · intro U V sub
    exact eval_transport D D rfl rfl (fun _ h => h) sub (gate_mono D dw sub)

theorem drop_gate_keep (C : AndCountCircuit n) (wf : C.WellFormed) (i : Fin C.size) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 = C.size ∧
      (∀ U, D.eval U = true → C.eval U = true) ∧
      (∀ U, ∀ j ∈ C.outGates, (j < i ∨ C.gateVal U i = false) → C.gateVal U j = true →
        D.eval U = true) ∧
      ∀ U V, U ⊆ V → D.eval U = true → D.eval V = true := by
  let E := mute C i
  have ew : E.WellFormed := by
    intro (j : Fin C.size)
    change (∀ k ∈ (if j = i then ∅ else C.leftGates j), k < j) ∧ (∀ k ∈ C.rightGates j, k < j)
    by_cases eq : j = i
    · simp only [eq,ite_true]
      exact ⟨fun k hk => (Finset.notMem_empty k hk).elim,(wf i).2⟩
    · rw [ite_eq_right eq]
      exact wf j
  have off (U) : E.gateVal U i = false := Bool.eq_false_iff.mpr (fun h => by
    have l := ((gate_spec E ew U i).mp h).1
    rcases l with ⟨x,h,_⟩ | ⟨k,h,_⟩
    · change x ∈ (if i = i then ∅ else C.leftVars i) at h
      simp at h
    · change k ∈ (if i = i then ∅ else C.leftGates i) at h
      simp only [ite_true,eq_self] at h
      exact Finset.notMem_empty (α := Fin C.size) k h)
  obtain ⟨D,f,dw,sz,_,_,_,agree⟩ := remove_one E Set.univ i ew ∅ ∅ (by simp)
    (fun U _ => by simp [off,signal])
  have compare (U : Finset (Fin n)) (forward : Bool)
      (safe : forward = false → C.gateVal U i = false) :
      ∀ j : Fin C.size, (if forward then E.gateVal U j else C.gateVal U j) = true →
        (if forward then C.gateVal U j else E.gateVal U j) = true := by
    intro j
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h j ih =>
      by_cases eq : j = i
      · subst j
        cases forward <;> simp_all
      · have step {X Y : Fin C.size → Bool} (prior : ∀ k < j, X k = true → Y k = true)
            (L : signal U (C.leftVars j) (C.leftGates j) X)
            (R : signal U (C.rightVars j) (C.rightGates j) X) :=
          And.intro (signal_transport Finset.Subset.rfl (fun k hk => prior k ((wf j).1 k hk)) L)
            (signal_transport Finset.Subset.rfl (fun k hk => prior k ((wf j).2 k hk)) R)
        cases forward
        · simp only [Bool.false_eq_true,ite_false] at ih ⊢
          intro yes
          have h := (gate_spec C wf U j).mp yes
          apply (gate_spec E ew U j).mpr
          simpa only [E,mute,ite_eq_right eq] using step ih h.1 h.2
        · simp only [ite_true] at ih ⊢
          intro yes
          have h := (gate_spec E ew U j).mp yes
          simp only [E,mute,ite_eq_right eq] at h
          exact (gate_spec C wf U j).mpr (step ih h.1 h.2)

  have below (U : Finset (Fin n)) : ∀ j : Fin C.size, j < i → C.gateVal U j = true →
      E.gateVal U j = true := by
    intro j
    induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h j ih =>
      intro lt yes
      have eq : j ≠ i := lt.ne
      have h := (gate_spec C wf U j).mp yes
      apply (gate_spec E ew U j).mpr
      have L := signal_transport Finset.Subset.rfl
        (fun k hk => ih k ((wf j).1 k hk) (((wf j).1 k hk).trans lt)) h.1
      have R := signal_transport Finset.Subset.rfl
        (fun k hk => ih k ((wf j).2 k hk) (((wf j).2 k hk).trans lt)) h.2
      simpa only [E,mute,ite_eq_right eq] using And.intro L R
  have down (U) : E.eval U = true → C.eval U = true :=
    eval_transport E C rfl rfl (fun _ h => h) Finset.Subset.rfl (compare U true (by simp))
  refine ⟨D,dw,sz,fun U h => down U ((agree U (Set.mem_univ U)).1 ▸ h),?_,?_⟩
  · intro U j hj cond yes
    rw [(agree U (Set.mem_univ U)).1]
    have ej : E.gateVal U j = true := by
      rcases cond with lt | quiet
      · exact below U j lt yes
      · simpa using compare U false (fun _ => quiet) j (by simpa using yes)
    exact decide_eq_true (Or.inr ⟨j,hj,ej⟩)
  · intro U V sub
    exact eval_transport D D rfl rfl (fun _ h => h) sub (gate_mono D dw sub)

theorem bypass_comparison (C : AndCountCircuit n) (hw : C.WellFormed)
    (i : Fin C.size) (b : Bool) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 = C.size ∧
      (∀ v, v ∉ vars C i (!b) → (readers D v).card = ((readers C v).erase i).card) ∧
      (∀ U, C.eval U = true → D.eval U = true) ∧
      ∀ U V, U ⊆ V → (fires C V i (!b) → fires C V i b) → D.eval U = true → C.eval V = true := by
  let E := bypass C i b
  have ew := bypass_wf C hw i b
  obtain ⟨D, f, wd, sz, mono, ran, slots, same⟩ := remove_one E Set.univ i ew
    (vars C i (!b)) (refs C i (!b)) (refs_lt C hw i (!b)) (by
      intro U _
      simpa [E, bypass] using gate_spec E ew U i)
  refine ⟨D, wd, sz, ?_, ?_, ?_⟩
  · intro v hv
    let g : Fin D.size → Fin C.size := f
    have inj : Function.Injective g := mono.injective
    have mem (j : Fin D.size) : g j ≠ i := (ran (f j)).mpr ⟨j, rfl⟩
    have raw (j : Fin D.size) : j ∈ readers D v ↔ g j ∈ readers C v := by
      have h := slots j v hv
      have hr := or_congr h.1 h.2
      change (_ ↔ (v ∈ (if g j = i then vars C i (!b) else C.leftVars (g j))) ∨
                  (v ∈ (if g j = i then vars C i (!b) else C.rightVars (g j)))) at hr
      simpa only [readers, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right (mem j)]
        using hr
    have image : (readers D v).image g = (readers C v).erase i := by
      ext k
      constructor
      · intro hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_erase.mpr ⟨mem j, (raw j).mp hj⟩
      · intro hk
        obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hk
        obtain ⟨j, hj⟩ := (ran k).mp hne
        change g j = k at hj
        exact Finset.mem_image.mpr ⟨j, (raw j).mpr (hj ▸ hr), hj⟩
    rw [← image, Finset.card_image_of_injective _ inj]
  · intro U hU
    rw [(same U (Set.mem_univ U)).1]
    exact bypass_lower C hw i b U hU
  · intro U V hUV on hU
    rw [(same U (Set.mem_univ U)).1] at hU
    exact bypass_upper C hw i b hUV on hU

theorem bypass_sandwich (C : AndCountCircuit n) (hw : C.WellFormed)
    (i : Fin C.size) (b : Bool) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 = C.size ∧
      (∀ v, v ∉ vars C i (!b) → (readers D v).card = ((readers C v).erase i).card) ∧
      (∀ U, C.eval U = true → D.eval U = true) ∧
      ∀ U V, U ⊆ V → fires C V i b → D.eval U = true → C.eval V = true := by
  obtain ⟨D,dw,sz,reads,up,guard⟩ := bypass_comparison C hw i b
  exact ⟨D,dw,sz,reads,up,fun U V sub fire => guard U V sub (fun _ => fire)⟩

private def hasEdge (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∃ a ∈ U, ∃ c ∈ U, G.Adj a c

private theorem edge_insert {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {v : Fin n}
    (h : hasEdge G (insert v U)) : hasEdge G U ∨ ∃ x ∈ U, G.Adj v x := by
  obtain ⟨x, hx, y, hy, adj⟩ := h
  have hx' := Finset.mem_insert.mp hx
  have hy' := Finset.mem_insert.mp hy
  rcases hx' with ex | hxu <;> rcases hy' with ey | hyu
  · subst x
    subst y
    exact (G.loopless.irrefl _ adj).elim
  · exact Or.inr ⟨y, hyu, ex ▸ adj⟩
  · exact Or.inr ⟨x, hxu, ey ▸ adj.symm⟩
  · exact Or.inl ⟨x, hxu, y, hyu, adj⟩

theorem anchor_sandwich (G : SimpleGraph (Fin n)) (C : AndCountCircuit n)
    (hw : C.WellFormed) (hc : C.Computes G) (i : Fin C.size) (b : Bool) (p l : Fin n)
    (hp : p ∈ vars C i b) (hl : l ∈ vars C i b) :
    ∃ D : AndCountCircuit n, D.WellFormed ∧ D.size + 1 = C.size ∧
      (∀ v, v ∉ vars C i (!b) → (readers D v).card = ((readers C v).erase i).card) ∧
      (∀ U, hasEdge G U → D.eval U = true) ∧
      ∀ U, D.eval U = true → hasEdge G U ∨
        (∃ x ∈ U, G.Adj p x) ∧ (∃ y ∈ U, G.Adj l y) := by
  obtain ⟨D, wf, sz, counts, lower, upper⟩ := bypass_sandwich C hw i b
  refine ⟨D, wf, sz, counts, fun U h => lower U ((hc U).mpr h), ?_⟩
  intro U hU
  by_cases h : hasEdge G U
  · exact Or.inl h
  · have neighbor (v : Fin n) (hv : v ∈ vars C i b) : ∃ x ∈ U, G.Adj v x := by
      have hfire : fires C (insert v U) i b := Or.inl ⟨v, hv, Finset.mem_insert_self _ _⟩
      exact (edge_insert ((hc _).mp (upper U _ (Finset.subset_insert _ _) hfire hU))).resolve_left h
    exact Or.inr ⟨neighbor p hp, neighbor l hl⟩

theorem twenty_to_nineteen (G : SimpleGraph (Fin 42)) (C : AndCountCircuit 42)
    (hw : C.WellFormed) (hc : C.Computes G) (sz : C.size = 20)
    (disj : ∀ j, Disjoint (C.leftVars j) (C.rightVars j))
    (i : Fin C.size) (b : Bool) (p l : Fin 42)
    (pair : (if b = true then C.leftVars i else C.rightVars i) = {p, l}) :
    ∃ D : AndCountCircuit 42, D.WellFormed ∧ D.size = 19 ∧
      (readers D p).card + 1 = (readers C p).card ∧
      (readers D l).card + 1 = (readers C l).card ∧
      (∀ U, hasEdge G U → D.eval U = true) ∧
      ∀ U, D.eval U = true → hasEdge G U ∨
        (∃ x ∈ U, G.Adj p x) ∧ (∃ y ∈ U, G.Adj l y) := by
  have eq : vars C i b = {p, l} := by cases b <;> simpa [vars] using pair
  have hp : p ∈ vars C i b := eq ▸ (by simp)
  have hl : l ∈ vars C i b := eq ▸ (by simp)
  obtain ⟨D, wf, size, counts, lower, upper⟩ := anchor_sandwich G C hw hc i b p l hp hl
  have count (v : Fin 42) (h : v ∈ vars C i b) :
      (readers D v).card + 1 = (readers C v).card := by
    have ne : v ∉ vars C i (!b) := by
      cases b
      · exact fun ht => Finset.disjoint_left.mp (disj i) ht h
      · exact Finset.disjoint_left.mp (disj i) h
    have mem : i ∈ readers C v := by
      simp only [readers, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b
      · exact Or.inr h
      · exact Or.inl h
    rw [counts v ne]
    exact Finset.card_erase_add_one mem
  exact ⟨D, wf, by omega, count p hp, count l hl, lower, upper⟩

def dominatesReads (C : AndCountCircuit n) (x p : Fin n) : Prop :=
  ∀ i b, p ∈ vars C i b → x ∈ vars C i b

theorem replace_dominated (C : AndCountCircuit n) (x p : Fin n)
    (slots : dominatesReads C x p) (out : p ∈ C.outVars → x ∈ C.outVars)
    (U : Finset (Fin n)) (hx : x ∈ U) : C.eval (insert p U) = C.eval U := by
  have hit (B : Finset (Fin n)) (hb : p ∈ B → x ∈ B) :
      (∃ y ∈ B, y ∈ insert p U) ↔ ∃ y ∈ B, y ∈ U := by
    constructor
    · rintro ⟨y, hy, ht⟩
      rcases Finset.mem_insert.mp ht with e | hyu
      · exact ⟨x, hb (e ▸ hy), hx⟩
      · exact ⟨y, hy, hyu⟩
    · rintro ⟨y, hy, hyu⟩
      exact ⟨y, hy, Finset.mem_insert_of_mem hyu⟩
  have gates (d : ℕ) (j : Fin C.size) :
      C.gateValFuel (insert p U) d j = C.gateValFuel U d j := by
    induction d generalizing j with
    | zero => rfl
    | succ d ih =>
      have hl := hit (C.leftVars j) (slots j true)
      have hr := hit (C.rightVars j) (slots j false)
      simp only [AndCountCircuit.gateValFuel, AndCountCircuit.sideTrue, ih, hl, hr]
  simp only [AndCountCircuit.eval, AndCountCircuit.gateVal, gates, hit _ out]
  rfl

theorem live_gain (C : AndCountCircuit n) (wf : C.WellFormed)
    (P : Finset (Fin n)) (x y : Fin n) (neg : C.eval P = false)
    (nx : C.eval (P ∪ {x}) = false) (ny : C.eval (P ∪ {y}) = false)
    (yes : C.eval (P ∪ {x,y}) = true) :
    (litGates C P).card < (litGates C (P ∪ {x})).card := by
  classical
  obtain ⟨D,f,_,_,_,ran,ev,_,_,out,raw⟩ := normalized_restriction C wf P Finset.univ neg
  have noOut : x ∉ D.outVars := by
    intro h
    have on := (out x).mp h
    rw [Finset.inter_univ,nx] at on
    contradiction
  have has : ∃ i b, x ∈ vars D i b := by
    by_contra! none
    have same := replace_dominated D y x (fun i b h => (none i b h).elim)
      (fun h => (noOut h).elim) {y} (by simp)
    simp only [ev,Finset.inter_univ] at same
    rw [yes,ny] at same
    contradiction
  obtain ⟨i,b,hx⟩ := has
  have lit := ((raw i b x).mp hx).1
  rw [Finset.inter_univ] at lit
  have mem (U : Finset (Fin n)) (j : Fin C.size) (b : Bool) (h : fires C U j b) :
      j ∈ litGates C U := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by cases b <;> first | exact Or.inl h | exact Or.inr h⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,fun eq => ((ran _).mpr ⟨i,rfl⟩) (eq.symm ▸ mem _ _ b lit)⟩
  intro j h
  have side (t) (h : fires C P j t) : fires C (P ∪ {x}) j t :=
    signal_transport Finset.subset_union_left (fun k _ => gate_mono C wf Finset.subset_union_left k) h
  rcases (Finset.mem_filter.mp h).2 with h | h
  · exact mem _ _ true (side true h)
  · exact mem _ _ false (side false h)

theorem live_bound_of_floor (C : AndCountCircuit n) (wf : C.WellFormed)
    (P A : Finset (Fin n)) (neg : C.eval P = false) (k : ℕ)
    (floor : ∀ D : AndCountCircuit n, D.WellFormed →
      (∀ U, D.eval U = C.eval (P ∪ (U ∩ A))) → k ≤ D.size) :
    (litGates C P).card + k ≤ C.size := by
  obtain ⟨D,_,dw,size,_,_,ev,_⟩ := normalized_restriction C wf P A neg
  have h := floor D dw ev
  omega

theorem forced_pairs (C : AndCountCircuit n) (G : SimpleGraph (Fin n))
    (accept : ∀ U, hasEdge G U → C.eval U = true) (p x : Fin n)
    (slots : dominatesReads C x p) (out : p ∈ C.outVars → x ∈ C.outVars) :
    ∀ y, G.Adj p y → C.eval {x, y} = true := by
  intro y hy
  rw [← replace_dominated C x p slots out {x, y} (by simp)]
  apply accept
  exact ⟨p, by simp, y, by simp, hy⟩

private def allowed (G : SimpleGraph (Fin n)) (p l x y : Fin n) : Prop :=
  G.Adj x y ∨ (G.Adj p x ∨ G.Adj p y) ∧ (G.Adj l x ∨ G.Adj l y)

private theorem allowed_pair (G : SimpleGraph (Fin n)) (p l x y : Fin n)
    (upper : hasEdge G {x, y} ∨ (∃ a ∈ ({x, y} : Finset _), G.Adj p a) ∧
      (∃ b ∈ ({x, y} : Finset _), G.Adj l b)) : allowed G p l x y := by
  unfold hasEdge at upper
  simp only [Finset.mem_insert, Finset.mem_singleton] at upper
  unfold allowed
  rcases upper with ⟨a, ha, b, hb, hab⟩ | ⟨⟨a, ha, hpa⟩, ⟨b, hb, hlb⟩⟩
  · left
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.loopless.irrefl _ hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.loopless.irrefl _ hab).elim
  · exact Or.inr ⟨ha.elim (fun e => Or.inl (e ▸ hpa)) (fun e => Or.inr (e ▸ hpa)),
                  hb.elim (fun e => Or.inl (e ▸ hlb)) (fun e => Or.inr (e ▸ hlb))⟩

theorem rectangle_floor {m : ℕ} (C : AndCountCircuit n) (wf : C.WellFormed)
    (flat : ∀ j ∈ C.outGates, C.leftGates j = ∅ ∧ C.rightGates j = ∅)
    (G : SimpleGraph (Fin n)) (p l : Fin n)
    (lower : ∀ U, hasEdge G U → C.eval U = true)
    (upper : ∀ x y, C.eval {x, y} = true → allowed G p l x y)
    (a b : Fin m → Fin n) (required : ∀ k, G.Adj (a k) (b k))
    (monoA : ∀ i j, ¬allowed G p l (a i) (a j))
    (monoB : ∀ i j, ¬allowed G p l (b i) (b j))
    (cross : ∀ i j, i ≠ j → ¬allowed G p l (a i) (b j) ∨ ¬allowed G p l (a j) (b i)) :
    m ≤ C.size := by
  have raw (j : Fin C.size) (hj : j ∈ C.outGates) (x y : Fin n) :
      C.gateVal {x, y} j = true ↔
        (x ∈ C.leftVars j ∨ y ∈ C.leftVars j) ∧
        (x ∈ C.rightVars j ∨ y ∈ C.rightVars j) := by
    rw [gate_spec C wf, (flat j hj).1, (flat j hj).2]
    simp [signal]
    grind
  have good (j : Fin C.size) (hj : j ∈ C.outGates) (x y : Fin n)
      (hl : x ∈ C.leftVars j) (hr : y ∈ C.rightVars j) : allowed G p l x y := by
    apply upper
    apply decide_eq_true
    exact Or.inr ⟨j, hj, (raw j hj x y).mpr ⟨Or.inl hl, Or.inr hr⟩⟩
  have flip (x y : Fin n) : allowed G p l y x → allowed G p l x y := by
    rintro (h | ⟨hp, hl⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hp.symm, hl.symm⟩
  have get (k : Fin m) : ∃ j ∈ C.outGates,
      (a k ∈ C.leftVars j ∧ b k ∈ C.rightVars j) ∨
      (b k ∈ C.leftVars j ∧ a k ∈ C.rightVars j) := by
    have he := lower {a k, b k} ⟨a k, by simp, b k, by simp, required k⟩
    obtain hv | ⟨j, hj, hval⟩ := of_decide_eq_true he
    · obtain ⟨v, hout, huv⟩ := hv
      have singleton : C.eval {v, v} = true := decide_eq_true (Or.inl ⟨v, hout, by simp⟩)
      have acc := upper v v singleton
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with e | e
      · exact (monoA k k (e ▸ acc)).elim
      · exact (monoB k k (e ▸ acc)).elim
    · refine ⟨j, hj, ?_⟩
      obtain ⟨ha | hb, hc | hd⟩ := (raw j hj _ _).mp hval
      · exact (monoA k k (good j hj _ _ ha hc)).elim
      · exact Or.inl ⟨ha, hd⟩
      · exact Or.inr ⟨hb, hc⟩
      · exact (monoB k k (good j hj _ _ hb hd)).elim
  choose output hout orient using get
  have inj : Function.Injective output := by
    intro i j eq
    by_contra ne
    have hi := orient i
    rw [eq] at hi
    have g := good (output j) (hout j)
    rcases hi with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases orient j with ⟨hc, hd⟩ | ⟨hd, hc⟩
    · exact (cross i j ne).elim (fun h => h (g _ _ ha hd)) (fun h => h (g _ _ hc hb))
    · exact monoA i j (g _ _ ha hc)
    · exact monoB i j (g _ _ hb hd)
    · exact (cross i j ne).elim (fun h => h (flip _ _ (g _ _ hd ha)))
        (fun h => h (flip _ _ (g _ _ hb hc)))
  simpa using Fintype.card_le_of_injective output inj

private def rel (v w : Fin 42) : Prop :=
  v.val < 21 ∧ 21 ≤ w.val ∧ (w.val + 21 - v.val) % 21 ∈ ([0,5,7,17,20] : List ℕ)

private def plane : SimpleGraph (Fin 42) := SimpleGraph.fromRel rel

def adjb (v w : Fin 42) : Bool :=
  decide (v ≠ w ∧ ((v.val < 21 ∧ 21 ≤ w.val ∧ (w.val + 21 - v.val) % 21 ∈ [0,5,7,17,20]) ∨
    (w.val < 21 ∧ 21 ≤ v.val ∧ (v.val + 21 - w.val) % 21 ∈ [0,5,7,17,20])))

private def permitted (x y : Fin 42) : Bool :=
  adjb x y || ((adjb 0 x || adjb 0 y) && (adjb 22 x || adjb 22 y))

private lemma adjb_spec (v w : Fin 42) : plane.Adj v w ↔ adjb v w = true := by
  simp [adjb, plane, SimpleGraph.fromRel_adj, rel]

private lemma permitted_spec (x y : Fin 42) : allowed plane 0 22 x y ↔ permitted x y = true := by
  simp [permitted, allowed, adjb_spec]

private def point (i : Fin 21) : Fin 42 := ⟨i.val, by omega⟩
private def line : Fin 21 → Fin 42 := ![21,29,22,31,25,33,26,27,36,37,38,28,32,30,34,35,23,24,39,40,41]

theorem flat_anchor_floor (C : AndCountCircuit 42) (wf : C.WellFormed)
    (flat : ∀ j ∈ C.outGates, C.leftGates j = ∅ ∧ C.rightGates j = ∅)
    (lower : ∀ U, hasEdge plane U → C.eval U = true)
    (upper : ∀ U, C.eval U = true → hasEdge plane U ∨
      (∃ x ∈ U, plane.Adj 0 x) ∧ (∃ y ∈ U, plane.Adj 22 y)) : 21 ≤ C.size := by
  apply rectangle_floor C wf flat plane 0 22 lower
    (fun x y h => allowed_pair plane 0 22 x y (upper _ h)) point line
  all_goals simp only [permitted_spec, adjb_spec]
  all_goals decide +kernel

theorem bare_birth (C : AndCountCircuit n) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v w : Fin n) (yes : C.eval {v,w} = true) :
    ∃ i b, v ∈ vars C i b ∧ w ∈ vars C i (!b) := by
  simp only [AndCountCircuit.eval, out, decide_eq_true_eq, Finset.notMem_empty, false_and,
    exists_false, false_or, AndCountCircuit.gateVal] at yes
  obtain ⟨i, _, hi⟩ := yes
  have birth (d : ℕ) (j : Fin C.size) (h : C.gateValFuel {v,w} d j = true) :
      ∃ i b, v ∈ vars C i b ∧ w ∈ vars C i (!b) := by
    induction d generalizing j with
    | zero => simp [AndCountCircuit.gateValFuel] at h
    | succ d ih =>
      simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true, AndCountCircuit.sideTrue,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨a, ha, ma⟩ | ⟨k, _, _, hk⟩, ⟨c, hc, mc⟩ | ⟨k, _, _, hk⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ma mc
        rcases ma with rfl | rfl <;> rcases mc with rfl | rfl
        · exact (Finset.disjoint_left.mp (hd j) ha hc).elim
        · exact ⟨j, true, ha, hc⟩
        · exact ⟨j, false, hc, ha⟩
        · exact (Finset.disjoint_left.mp (hd j) ha hc).elim
      · exact ih k hk
      · exact ih k hk
      · exact ih k hk
  exact birth _ i hi

private theorem reader_of_slot (C : AndCountCircuit n) {v : Fin n} {i : Fin C.size}
    {b : Bool} (h : v ∈ vars C i b) : i ∈ readers C v := by
  simp only [readers, Finset.mem_filter, Finset.mem_univ, true_and]
  cases b
  · exact Or.inr h
  · exact Or.inl h

theorem one_reader_slot (C : AndCountCircuit n) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : Fin n) (hood : Finset (Fin n)) (nonempty : hood.Nonempty)
    (edges : ∀ w ∈ hood, C.eval {v,w} = true) (cap : (readers C v).card ≤ 1) :
    ∃ i b, v ∈ vars C i b ∧ hood ⊆ vars C i (!b) ∧
      ∀ j t, v ∈ vars C j t → j = i ∧ t = b := by
  obtain ⟨w, hw⟩ := nonempty
  obtain ⟨i, b, hv, _⟩ := bare_birth C out hd v w (edges w hw)
  have only (j : Fin C.size) (t : Bool) (mem : v ∈ vars C j t) : j = i ∧ t = b := by
    have eq := Finset.card_le_one.mp cap j (reader_of_slot C mem) i (reader_of_slot C hv)
    subst j
    refine ⟨rfl, ?_⟩
    cases t <;> cases b
    · rfl
    · exact (Finset.disjoint_left.mp (hd i) hv mem).elim
    · exact (Finset.disjoint_left.mp (hd i) mem hv).elim
    · rfl
  refine ⟨i, b, hv, ?_, only⟩
  intro y hy
  obtain ⟨j, t, h1, h2⟩ := bare_birth C out hd v y (edges y hy)
  obtain ⟨rfl, rfl⟩ := only j t h1
  exact h2

theorem naked_star (C : AndCountCircuit n) (out : C.outVars = ∅)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : Fin n) (hood : Finset (Fin n)) (nonempty : hood.Nonempty)
    (lower : ∀ w ∈ hood, ∀ U : Finset (Fin n), v ∈ U → w ∈ U → C.eval U = true)
    (separate : ∀ x, x ≠ v → ∃ w ∈ hood, C.eval {x,w} = false)
    (cap : (readers C v).card ≤ 1) :
    ∃ i b, vars C i b = {v} ∧ hood ⊆ vars C i (!b) := by
  obtain ⟨i, b, hv, star, only⟩ := one_reader_slot C out hd v hood nonempty
    (fun w hw => lower w hw _ (by simp) (by simp)) cap
  refine ⟨i, b, ?_, star⟩
  ext x
  rw [Finset.mem_singleton]
  refine ⟨fun hx => ?_, fun e => e ▸ hv⟩
  by_contra ne
  obtain ⟨w, hw, no⟩ := separate x ne
  have dom : dominatesReads C x v := by
    intro j t hj
    obtain ⟨rfl, rfl⟩ := only j t hj
    exact hx
  have eq := replace_dominated C x v dom (by simp [out]) {x,w} (by simp)
  rw [no] at eq
  have yes := lower w hw (insert v {x,w}) (by simp) (by simp)
  simp [yes] at eq

theorem raw_star_family {m : ℕ} (C : AndCountCircuit n)
    (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (center : Fin m → Fin n) (distinct : Function.Injective center)
    (hood : Fin m → Finset (Fin n)) (many : ∀ k, 1 < (hood k).card)
    (stars : ∀ k, ∃ i b, vars C i b = {center k} ∧ hood k ⊆ vars C i (!b))
    (size : C.size = m)
    (cap : ∀ v, (readers C v).card ≤ (Finset.univ.filter fun k => v ∈ hood k).card +
      (Finset.univ.filter fun k => center k = v).card)
    (off : ∀ k, center k ∉ hood k) :
    ∃ gate : Fin m ≃ Fin C.size, ∃ side : Fin m → Bool,
      ∀ k, vars C (gate k) (side k) = {center k} ∧ vars C (gate k) (!(side k)) = hood k := by
  classical
  choose g b single leaves using stars
  have inj : Function.Injective g := by
    intro k j eq
    by_cases same : b k = b j
    · have s := single k
      rw [eq, same, single j] at s
      exact distinct (Finset.singleton_injective s.symm)
    · have flip : (!(b k)) = b j := by cases h : b k <;> cases h' : b j <;> simp_all
      have h := leaves k
      rw [eq, flip, single j] at h
      have bd := Finset.card_le_card h
      simp only [Finset.card_singleton] at bd
      exact (Nat.not_lt_of_ge bd (many k)).elim
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, by simp [size]⟩
  let e := Equiv.ofBijective g bij
  refine ⟨e, b, fun k => ⟨single k, Finset.Subset.antisymm ?_ (leaves k)⟩⟩
  intro v hv
  let A := Finset.univ.filter fun j => v ∈ hood j
  let B := Finset.univ.filter fun j => center j = v
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    exact off j ((Finset.mem_filter.mp hb).2 ▸ (Finset.mem_filter.mp ha).2)
  have inside : (A ∪ B).image g ⊆ readers C v := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp hj with a | h
    · exact reader_of_slot C (leaves j (Finset.mem_filter.mp a).2)
    · apply reader_of_slot C (b := b j)
      rw [single j, Finset.mem_singleton, (Finset.mem_filter.mp h).2]
  have equal : (A ∪ B).image g = readers C v := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [Finset.card_image_of_injective _ inj, Finset.card_union_of_disjoint dis]
    exact cap v
  have present := reader_of_slot C hv
  rw [← equal] at present
  obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp present
  have jk : j = k := inj ej
  subst j
  rcases Finset.mem_union.mp hj with ha | hb
  · exact (Finset.mem_filter.mp ha).2
  · have left : v ∈ vars C (g k) (b k) := by simp [single, (Finset.mem_filter.mp hb).2]

    change v ∈ vars C (g k) (!(b k)) at hv
    cases h : b k <;> simp [h, vars] at left hv
    · exact (Finset.disjoint_left.mp (hd _) hv left).elim
    · exact (Finset.disjoint_left.mp (hd _) left hv).elim

def inner (x : Fin 42) : Bool :=
  decide (x ≠ 0 ∧ x ≠ 22) && !(adjb 0 x) && !(adjb 22 x)

def centersAfter (pin : Fin 42) : Finset (Fin 42) :=
  Finset.univ.filter fun x => inner x && !(adjb pin x) &&
    decide ((x.val < 21) ≠ (pin.val < 21))

def leavesAfter (pin w : Fin 42) : Finset (Fin 42) :=
  Finset.univ.filter fun x => inner x && decide (x ≠ pin) && adjb w x

theorem eleven_centers : ∀ pin, inner pin = true → (centersAfter pin).card = 11 := by
  decide +kernel

theorem many_leaves : ∀ pin, inner pin = true → ∀ w ∈ centersAfter pin,
    1 < (leavesAfter pin w).card := by decide +kernel

theorem distinguish_leaves : ∀ pin, inner pin = true → ∀ w ∈ centersAfter pin,
    ∀ x : Fin 42, x ≠ w → ∃ y ∈ leavesAfter pin w, adjb x y = false := by
  decide +kernel

theorem raw_stars_of_geometry (W : Finset (Fin 42)) (L : Fin 42 → Finset (Fin 42))
    (more : ∀ w ∈ W, 1 < (L w).card)
    (distinguish : ∀ w ∈ W, ∀ x : Fin 42, x ≠ w → ∃ y ∈ L w, adjb x y = false)
    (apart : ∀ w ∈ W, w ∉ L w) (C : AndCountCircuit 42)
    (out : C.outVars = ∅) (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (size : C.size = W.card)
    (required : ∀ w ∈ W, ∀ y ∈ L w, ∀ U : Finset (Fin 42),
      w ∈ U → y ∈ U → C.eval U = true)
    (reject : ∀ x y, adjb x y = false → C.eval {x,y} = false)
    (one : ∀ w ∈ W, (readers C w).card ≤ 1)
    (cap : ∀ v, (readers C v).card ≤ ((W).filter fun w =>
      v ∈ L w ∨ w = v).card) :
    ∃ g : ↥(W) ≃ Fin C.size, ∃ b : ↥(W) → Bool,
      ∀ w, vars C (g w) (b w) = {w.val} ∧ vars C (g w) (!(b w)) = L w.val := by
  classical
  let e := (W).equivFin
  let label := fun k => (e.symm k).val
  have distinct : Function.Injective label :=
    Subtype.val_injective.comp e.symm.injective
  have inside (k) : label k ∈ W := (e.symm k).property
  have many (k) := more (label k) (inside k)
  have stars (k) := naked_star C out hd (label k) (L (label k))
    (Finset.card_pos.mp (by have := many k; omega))
    (required _ (inside k)) (fun x ne => by
      obtain ⟨y, hy, no⟩ := distinguish _ (inside k) x ne
      exact ⟨y, hy, reject x y no⟩) (one _ (inside k))
  have off (k) : label k ∉ L (label k) := by
    exact apart _ (inside k)
  have counts (v : Fin 42) : (readers C v).card ≤
      (Finset.univ.filter fun k => v ∈ L (label k)).card +
      (Finset.univ.filter fun k => label k = v).card := by
    apply le_trans (cap v)
    let pool := Finset.univ.filter fun k => v ∈ L (label k) ∨ label k = v
    have image_eq : pool.image label =
        (W).filter (fun w => v ∈ L w ∨ w = v) := by
      ext w
      constructor
      · intro h
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨inside k, (Finset.mem_filter.mp hk).2⟩
      · intro h
        obtain ⟨hw, hv⟩ := Finset.mem_filter.mp h
        let k := e ⟨w,hw⟩
        have eq : label k = w := by simp [label, k]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hv⟩, eq⟩
    rw [← image_eq, Finset.card_image_of_injective _ distinct]
    simpa [pool, Finset.filter_or] using
      (Finset.card_union_le (Finset.univ.filter fun k => v ∈ L (label k))
        (Finset.univ.filter fun k => label k = v))
  obtain ⟨g, b, spec⟩ := raw_star_family C hd label distinct (fun k => L (label k))
    many stars size counts off
  refine ⟨e.trans g, fun w => b (e w), fun w => ?_⟩
  simpa [label] using spec (e w)

theorem eleven_raw_stars (pin : Fin 42) (active : inner pin = true) (C : AndCountCircuit 42)
    (out : C.outVars = ∅) (hd : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (size : C.size = 11)
    (required : ∀ w ∈ centersAfter pin, ∀ y ∈ leavesAfter pin w, ∀ U : Finset (Fin 42),
      w ∈ U → y ∈ U → C.eval U = true)
    (reject : ∀ x y, adjb x y = false → C.eval {x,y} = false)
    (one : ∀ w ∈ centersAfter pin, (readers C w).card ≤ 1)
    (cap : ∀ v, (readers C v).card ≤ ((centersAfter pin).filter fun w =>
      v ∈ leavesAfter pin w ∨ w = v).card) :
    ∃ g : ↥(centersAfter pin) ≃ Fin C.size, ∃ b : ↥(centersAfter pin) → Bool,
      ∀ w, vars C (g w) (b w) = {w.val} ∧ vars C (g w) (!(b w)) = leavesAfter pin w.val := by
  apply raw_stars_of_geometry (centersAfter pin) (leavesAfter pin) (many_leaves pin active)
    (distinguish_leaves pin active) (fun w _ => by simp [leavesAfter,adjb]) C out hd
    (size.trans (eleven_centers pin active).symm) required reject one cap

end Anchor


namespace PinFloors

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor

abbrev V := Fin 42

def edgeOn (U : Finset V) : Prop := ∃ v ∈ U, ∃ w ∈ U, adjb v w = true

def Floor (k : ℕ) (A : Finset V) : Prop :=
  ∀ C : AndCountCircuit 42, C.WellFormed →
    (∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) → k ≤ C.size

def pin (A : Finset V) (v : V) := A.filter fun z => z ≠ v ∧ adjb v z = false

def hood (A : Finset V) (v : V) := A.filter fun z => adjb v z = true

private theorem sym_adj : ∀ x y, adjb x y = adjb y x := by decide +kernel

private theorem irr_adj : ∀ x, adjb x x = false := by decide +kernel

private theorem unique_common : ∀ v w : V, v ≠ w → ∀ a b : V, a ≠ b →
    adjb v a = true → adjb w a = true → adjb v b = true → adjb w b = false := by
  have codeg : ∀ x y : V, x ≠ y →
      ((hood Finset.univ x) ∩ (hood Finset.univ y)).card ≤ 1 := by decide +kernel
  intro v w ne a b diff va wa vb
  cases wb : adjb w b with
  | false => rfl
  | true =>
    have eq := Finset.card_le_one.mp (codeg v w ne) a (by simp [hood,va,wa]) b (by simp [hood,vb,wb])
    exact (diff eq).elim

private theorem pair_edge (x y : V) (A : Finset V) :
    edgeOn ({x,y} ∩ A) ↔ x ∈ A ∧ y ∈ A ∧ adjb x y = true := by
  simp only [edgeOn,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨v,⟨h,hv⟩,w,⟨g,hw⟩,e⟩
    rcases h with rfl | rfl <;> rcases g with rfl | rfl
    · simp [irr_adj] at e
    · exact ⟨hv,hw,e⟩
    · exact ⟨hw,hv,(sym_adj _ _).trans e⟩
    · simp [irr_adj] at e
  · rintro ⟨hx,hy,e⟩
    exact ⟨x,⟨Or.inl rfl,hx⟩,y,⟨Or.inr rfl,hy⟩,e⟩

private theorem singleton_off (A : Finset V) (v : V) : ¬edgeOn ({v} ∩ A) := by
  simpa [irr_adj] using (pair_edge v v A).mp

private theorem pin_view (A U : Finset V) (v : V) (hv : v ∈ A) :
    edgeOn (({v} ∪ (U ∩ pin A v)) ∩ A) ↔ edgeOn (U ∩ pin A v) := by
  have sub : U ∩ pin A v ⊆ A := fun _ h => (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1
  have incl : {v} ∪ (U ∩ pin A v) ⊆ A := Finset.union_subset (by simpa using hv) sub
  rw [Finset.inter_eq_left.mpr incl]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain rfl := Finset.mem_singleton.mp hx
      obtain rfl := Finset.mem_singleton.mp hy
      simp [irr_adj] at e
    · obtain rfl := Finset.mem_singleton.mp hx
      simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.2] at e
    · obtain rfl := Finset.mem_singleton.mp hy
      rw [sym_adj, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.2] at e
      contradiction
    · exact ⟨x,hx,y,hy,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,Finset.mem_union_right _ hx,y,Finset.mem_union_right _ hy,e⟩

theorem pin_bound (C : AndCountCircuit 42) (wf : C.WellFormed)
    (A : Finset V) (v : V) (hv : v ∈ A) (k : ℕ) (h : Floor k (pin A v))
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) :
    (readers C v).card + k ≤ C.size := by
  classical
  have neg : C.eval {v} = false := Bool.eq_false_iff.mpr (fun e => singleton_off A v ((ev _).mp e))
  have bound := live_bound_of_floor C wf {v} (pin A v) neg k (by
    intro D dw sem
    apply h D dw
    intro U
    rw [sem]
    exact (ev _).trans (pin_view A U v hv))
  have sub : readers C v ⊆ litGates C {v} := by
    intro i hi
    apply Finset.mem_filter.mpr
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact ⟨Finset.mem_univ _, Or.inl (Or.inl ⟨v,h,by simp⟩)⟩
    · exact ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨v,h,by simp⟩)⟩
  exact (Nat.add_le_add_right (Finset.card_le_card sub) k).trans bound

theorem pair_live_bound (C : AndCountCircuit 42) (wf : C.WellFormed)
    (A : Finset V) (v w : V) (hv : v ∈ A) (hw : w ∈ pin A v) (k : ℕ)
    (h : Floor k (pin (pin A v) w)) (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) :
    (litGates C {v,w}).card + k ≤ C.size := by
  let B := pin A v
  let T := pin B w
  have no : C.eval {v,w} = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have e := ((pair_edge v w A).mp ((ev _).mp yes)).2.2
    rw [(Finset.mem_filter.mp hw).2.2] at e
    contradiction
  apply live_bound_of_floor C wf {v,w} T no k
  intro D dw sem
  apply h D dw
  intro U
  let W := {w} ∪ (U ∩ T)
  have sub : W ⊆ B := Finset.union_subset (by simpa using hw)
    (fun _ ht => (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).1)
  have first := pin_view A W v hv
  change edgeOn (({v} ∪ (W ∩ B)) ∩ A) ↔ edgeOn (W ∩ B) at first
  rw [Finset.inter_eq_left.mpr sub] at first
  have next := pin_view B U w hw
  change edgeOn (W ∩ B) ↔ edgeOn (U ∩ T) at next
  rw [Finset.inter_eq_left.mpr sub] at next
  rw [sem,ev]
  simpa only [W,Finset.insert_union,Finset.singleton_union] using first.trans next

theorem chain_step (A : Finset V) (v : V) (hv : v ∈ A) (live : (hood A v).Nonempty)
    (k : ℕ) (h : Floor k (pin A v)) : Floor (k+1) A := by
  intro C wf ev
  obtain ⟨w,hw⟩ := live
  have hw := Finset.mem_filter.mp hw
  have yes := (ev _).mpr ((pair_edge v w A).mpr ⟨hv,hw.1,hw.2⟩)
  have off : v ∉ C.outVars := by
    intro out
    exact singleton_off A v ((ev _).mp (show C.eval {v} = true by simp [AndCountCircuit.eval,out]))
  have liveRead : (readers C v).Nonempty := by
    by_contra! empty
    have dom : dominatesReads C w v := by
      intro i b mem
      have hi : i ∈ readers C v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by cases b <;> first | exact Or.inl mem | exact Or.inr mem⟩
      simp [empty] at hi
    have eq := replace_dominated C w v dom (fun h => (off h).elim) {w} (by simp)
    exact singleton_off A w ((ev _).mp (eq ▸ yes))
  have := Finset.card_pos.mpr liveRead
  have := pin_bound C wf A v hv k h ev
  omega

set_option maxHeartbeats 1000000 in
theorem pack_step (A T : Finset V) (k : ℕ) (enough : k ≤ T.card)
    (active : T ⊆ A) (many : ∀ v ∈ T, 1 < (hood A v).card)
    (pins : ∀ v ∈ T, Floor (k-2) (pin A v)) : Floor k A := by
  classical
  intro C wf ev
  by_contra! small
  obtain ⟨D,size,dw,eq,dis⟩ : ∃ D : AndCountCircuit 42, D.size = C.size ∧ D.WellFormed ∧
      (∀ U, D.eval U = C.eval U) ∧ ∀ i, Disjoint (D.leftVars i) (D.rightVars i) := by
    obtain ⟨dw,eq,dis,_⟩ := clean_semantics C wf
    exact ⟨_,by rfl,dw,eq,dis⟩
  have sem (U) : D.eval U = true ↔ edgeOn (U ∩ A) := (eq U) ▸ ev U
  have out : D.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact singleton_off A x ((sem _).mp (show D.eval {x} = true by simp [AndCountCircuit.eval,hx]))
  have stars (v : ↥T) : ∃ i b, vars D i b = {v.val} ∧ hood A v.val ⊆ vars D i (!b) := by
    have m := many v.val v.property
    have h := pin_bound D dw A v.val (active v.property) _ (pins v.val v.property) sem
    apply naked_star D out dis v.val (hood A v.val) (Finset.card_pos.mp (by omega))
    · intro w hw U hv hu
      obtain ⟨wa,edge⟩ := Finset.mem_filter.mp hw
      exact (sem _).mpr ⟨v.val,Finset.mem_inter.mpr ⟨hv,active v.property⟩,
        w,Finset.mem_inter.mpr ⟨hu,wa⟩,edge⟩
    · intro x ne
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp m
      have ea := (Finset.mem_filter.mp ha).2
      have eb := (Finset.mem_filter.mp hb).2
      by_cases hit : adjb x a = true
      · refine ⟨b,hb,Bool.eq_false_iff.mpr (fun e => ?_)⟩
        have bad := ((pair_edge x b A).mp ((sem _).mp e)).2.2
        rw [unique_common v.val x ne.symm a b ab ea hit eb] at bad
        contradiction
      · exact ⟨a,ha,Bool.eq_false_iff.mpr (fun e => hit ((pair_edge x a A).mp ((sem _).mp e)).2.2)⟩
    · omega
  choose g side single leaves using stars
  have inj : Function.Injective g := by
    intro x y eqg
    by_cases same : side x = side y
    · have hx := single x
      rw [eqg,same,single y] at hx
      exact Subtype.ext (Finset.singleton_injective hx.symm)
    · have flip : (!(side x)) = side y := by
        cases a : side x <;> cases b : side y <;> simp [a,b] at same ⊢
      have hx := leaves x
      rw [eqg,flip,single y] at hx
      have := Finset.card_le_card hx
      simp only [Finset.card_singleton] at this
      exact (Nat.not_lt_of_ge this (many x.val x.property)).elim
  have count := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe,Fintype.card_fin] at count
  omega

end PinFloors


namespace Certificates

open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Anchor

def base : Finset V := Finset.univ.filter fun x => inner x

def pair (a b : V) := pin (pin base a) b

def chainOK : Finset V → List V → Bool
  | _, [] => true
  | A, v :: rest => decide (v ∈ A ∧ (hood A v).Nonempty) && chainOK (pin A v) rest

theorem chain_sound (A : Finset V) (vs : List V) (pass : chainOK A vs = true) :
    Floor vs.length A := by
  induction vs generalizing A with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons v rest ih =>
    simp only [chainOK,Bool.and_eq_true,decide_eq_true_eq] at pass
    exact chain_step A v pass.1.1 pass.1.2 _ (ih _ pass.2)

abbrev Pack (α : Type) := List (V × α)

def packOK {α : Type} (child : Finset V → α → Bool) (k : ℕ) (A : Finset V)
    (entries : Pack α) : Bool :=
  decide (k ≤ (entries.map Prod.fst).toFinset.card) &&
    entries.all fun (v,c) => decide (v ∈ A ∧ 1 < (hood A v).card) && child (pin A v) c

theorem pack_sound {α : Type} (child : Finset V → α → Bool) (k : ℕ)
    (sound : ∀ A c, child A c = true → Floor (k-2) A)
    (A : Finset V) (entries : Pack α) (pass : packOK child k A entries = true) : Floor k A := by
  simp only [packOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let T := (entries.map Prod.fst).toFinset
  have facts (v : V) (hv : v ∈ T) : v ∈ A ∧ 1 < (hood A v).card ∧ Floor (k-2) (pin A v) := by
    obtain ⟨⟨w,c⟩,hw,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    change w = v at eq
    subst w
    have h := pass.2 (v,c) hw
    exact ⟨h.1.1,h.1.2,sound _ _ h.2⟩
  exact pack_step A T k pass.1 (fun _ h => (facts _ h).1) (fun v h => (facts v h).2.1)
    (fun v h => (facts v h).2.2)

def chainOf (k : ℕ) (A : Finset V) (vs : List V) : Bool := decide (vs.length = k) && chainOK A vs

theorem chainOf_sound (k : ℕ) (A : Finset V) (vs : List V) (h : chainOf k A vs = true) : Floor k A := by
  simp only [chainOf,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1 ▸ chain_sound A vs h.2

private def cert7 : Pack (List V) :=
  [(4,[6,7,8,9,12]),
    (6,[4,7,8,9,12]),
    (7,[6,4,8,9,12]),
    (8,[4,6,7,9,12]),
    (9,[7,6,4,8,12]),
    (10,[6,4,7,9,12]),
    (11,[4,6,7,8,12])]

theorem base7 : Floor 7 (pair 3 13) := by
  apply pack_sound _ 7 (chainOf_sound 5)
    _ cert7
  decide +kernel

private def cert8 : Pack (Pack (List V)) :=
  [(6,[(7,[8,9,11,12]),
    (9,[7,8,11,12]),
    (11,[8,9,7,12]),
    (12,[7,8,9,11]),
    (13,[7,8,9,12]),
    (14,[7,8,9,11])]),
    (8,[(9,[6,7,11,12]),
    (11,[6,9,7,12]),
    (12,[6,7,9,11]),
    (13,[6,7,9,12]),
    (14,[6,7,9,11]),
    (16,[6,7,11,12])]),
    (9,[(6,[7,8,11,12]),
    (7,[6,8,11,12]),
    (8,[6,7,11,12]),
    (10,[6,7,11,12]),
    (12,[7,6,8,11]),
    (14,[6,7,8,11])]),
    (10,[(7,[6,9,11,12]),
    (9,[6,7,11,12]),
    (11,[6,9,7,12]),
    (12,[6,7,9,11]),
    (16,[6,7,11,12]),
    (18,[6,7,9,12])]),
    (11,[(6,[8,9,7,12]),
    (8,[6,9,7,12]),
    (10,[6,9,7,12]),
    (12,[9,7,6,8]),
    (13,[6,7,8,12]),
    (16,[8,6,7,12])]),
    (12,[(6,[7,8,9,11]),
    (7,[6,8,9,11]),
    (8,[6,7,9,11]),
    (9,[7,6,8,11]),
    (10,[6,7,9,11]),
    (11,[9,7,6,8])]),
    (18,[(6,[7,8,9,12]),
    (7,[6,8,9,12]),
    (8,[6,7,9,12]),
    (10,[6,7,9,12]),
    (12,[7,6,8,9]),
    (13,[6,8,9,12])]),
    (27,[(8,[9,11,13,12]),
    (9,[11,8,13,12]),
    (11,[9,8,13,12]),
    (12,[8,13,11,9]),
    (13,[8,11,9,12]),
    (14,[8,9,11,12])])]

theorem base8 : Floor 8 (pair 3 4) := by
  apply pack_sound _ 8 (pack_sound _ 6 (chainOf_sound 4))
    _ cert8
  decide +kernel

end Certificates


namespace FloorOrbits

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates

private def pre (f : V → V) (B : Finset V) := Finset.univ.filter fun x => f x ∈ B

private def pull (C : AndCountCircuit 42) (f : V → V) : AndCountCircuit 42 where
  size := C.size
  leftVars i := pre f (C.leftVars i)
  rightVars i := pre f (C.rightVars i)
  leftGates := C.leftGates
  rightGates := C.rightGates
  outVars := pre f C.outVars
  outGates := C.outGates

private theorem hit_pre (f : V → V) (U B : Finset V) :
    (∃ x ∈ pre f B, x ∈ U) ↔ ∃ y ∈ B, y ∈ U.image f := by
  constructor
  · rintro ⟨x,hx,hu⟩
    exact ⟨f x,(Finset.mem_filter.mp hx).2,Finset.mem_image.mpr ⟨x,hu,rfl⟩⟩
  · rintro ⟨y,hy,hu⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,hx⟩

private theorem pull_eval (C : AndCountCircuit 42) (f : V → V) (U : Finset V) :
    (pull C f).eval U = C.eval (U.image f) := by
  have gav (d : ℕ) (i : Fin C.size) :
      (pull C f).gateValFuel U d i = C.gateValFuel (U.image f) d i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      have side (B : Finset V) (F : Finset (Fin C.size)) :
          AndCountCircuit.sideTrue U (pre f B) F i ((pull C f).gateValFuel U d) =
            AndCountCircuit.sideTrue (U.image f) B F i (C.gateValFuel (U.image f) d) := by
        rw [Bool.eq_iff_iff]
        simp only [AndCountCircuit.sideTrue,decide_eq_true_eq,hit_pre,ih]
      exact congrArg₂ (· && ·) (side _ _) (side _ _)
  rw [Bool.eq_iff_iff]
  simp only [AndCountCircuit.eval,decide_eq_true_eq]
  change ((∃ v ∈ pre f C.outVars, v ∈ U) ∨
    ∃ j ∈ C.outGates, (pull C f).gateValFuel U C.size j = true) ↔ _
  simp only [hit_pre,gav,AndCountCircuit.gateVal]

theorem induced_floor_transport (A B : Finset V) (f : V → V)
    (mask : ∀ x, f x ∈ B ↔ x ∈ A)
    (adj : ∀ x ∈ A, ∀ y ∈ A, adjb (f x) (f y) = adjb x y) (k : ℕ) (h : Floor k A) : Floor k B := by
  intro C wf ev
  apply h (pull C f) wf
  intro U
  rw [pull_eval,ev]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨im,xa⟩ := Finset.mem_inter.mp hx
    obtain ⟨jm,ya⟩ := Finset.mem_inter.mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp jm
    exact ⟨u,Finset.mem_inter.mpr ⟨hu,(mask _).mp xa⟩,v,Finset.mem_inter.mpr ⟨hv,(mask _).mp ya⟩,
      (adj u ((mask _).mp xa) v ((mask _).mp ya)).symm.trans e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    have mem (v) (hv : v ∈ U ∩ A) : f v ∈ U.image f ∩ B := by
      obtain ⟨u,a⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v,u,rfl⟩,(mask _).mpr a⟩
    exact ⟨f x,mem x hx,f y,mem y hy,(adj x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2).trans e⟩

private theorem pair_comm (a b : V) : pair a b = pair b a := by
  ext x
  simp only [pair,pin,Finset.mem_filter]
  tauto

def generator (i : Nat) (v : V) : V :=
  if i = 1 then Fin.ofNat 42 ((2434070619079254240140762302015272800153641506396184348782855095420938375296 >>> (6*v.val)) % 64) else
  if i = 2 then Fin.ofNat 42 ((3011525932850359434314669581980947993000601535457963518304231488190871511104 >>> (6*v.val)) % 64) else
  if i = 3 then Fin.ofNat 42 ((231569591413755933780447138701551979768118353556915374129511100294285661526 >>> (6*v.val)) % 64) else
  v

private def rowCode (a : V) : Nat :=
  match a.val with
  | 3 => 1301901835703442088224054421676017521515935029087858585934105831928523372432232074730286486070185170413325894415666957164382328119217920317521007707152550329621014631289470141962546682859475181922585324598097757215916032
  | 4 => 144868606816616958039495773417808935163617994387417770771121646606400867780184153377284143933629746796142419700331848529468214282657213540976032029049213554055879156710610041760264608631883493460520612488046386563954769920
  | 6 => 4125785574487281081744659177061221779221253717763327289763321113813122437234684327683856207845005364433438653457200074098554576778463872890223827331720909679950719272821886786269183540568583722168182483514424928394805248
  | 7 => 3651417766019508268535542109088428316630894993504708388816847163717696559674974963305394931584647138502403769440381421698074819643880209052773184754794435553729074113818137641713277614018938277710983185852509141491253248
  | 8 => 827399788567462833988554614049944963229771627740709206971008475096050291393205430432957838535333228704859754618932736264954490877353844193356154998500903678655605892586066818884843122210699768607241831188367728875405312
  | 9 => 18957305349701690854096726214254841661673130434339867174428860439612567616881327609343452621955959460648920048408814652592678508230626599088111534872925524515805843957380242842605328592747948290980239607791334998811869184
  | 10 => 7881885515488939626750349759279702633224753890608884113663599135732649612153289069952740127072395728629232435613472199789509434673465735181218350970276665049647379575869957525043408281283799518072534979617454299635777536
  | 11 => 121344349788243720572055380709455818529237758383183073481557282698933565012550734782621522040145318641985019081533903481841305222403735994862511233146871360123927146902516471491479367014309436634274644651269666004533248
  | 12 => 7174825369895094378308615335016806970557371081403762293675872111868681190852523699323605994228170629616349850544951546487513293746180671408256131086822416922117184821647947077107647519876206380321571261185305608192
  | 13 => 7528865339134213159084723891543963969422553253281802194374280119474725273591950722184454887362348040945822569591769066943365323838103333622400407893755407934749381128596264424700651879020313305723686799830916053837283328
  | 14 => 19988516429559516739922917487978705282603656918270661979082621429926891463991442142762857775208936026141253058046758926366737554749910606752519808141023642423061684917786350486951917799827663294962795768354265104384
  | 16 => 1897391995183869072807521055481079681673581535081770389084642010394877495344491816250624445381837081197331014542705493569888061431994308260293440939180874181012827499798134369832872207248454674398019994740976175670099968
  | 18 => 15421763727633156495212961567912926477721177345235135010627919395441922992636979019937597744297636966885250119006162975410430816467282954592027082630416714338143610963170693403102381356051462450441280399436733349846056960
  | 19 => 17037091433645006424734374638307657801531942133396886375643866441589073575277119942326751567818832722207858346286584568145960995126959739377713344310542674861942571583632620381593854141748801707192044486656
  | 20 => 1851567837345027579678109096592717283790891999763970779626772502289042041075199421241877253046970270747149809554203189472578799309931300963232151885889591841989500319831659018099349707003541811446689208546090811392
  | 23 => 4722202864481189128783244460553731140237583014321961497937936741935934887305480310544218512817463258755106145541916261302261424988125975513567589223202382293487916658888125153899427613817837992599816783337206100562804736
  | 24 => 122729373259328435916481502313695297850021173304282500025056199651974524151614086747513328251077361098126390895857075514437948473839906930799102400409410974066406965700910221188857747417932826217211131757603724492781125632
  | 25 => 1030197787651395563384171888584891160284937653195971056543796088049048242133750857757476904436946775097749775403076307132521116377338408159594285848849501270995580339895407413070849511926656464453804410124357262578907348992
  | 27 => 265043652758895975430591869707078608780544575323685587216426162474853957225196286157341416349544815490397839589389093674941881102280052313073413192586029492077987307143650549795041962431576717710409605286963411419723202560
  | 29 => 84306745977703249070800941160710896988907357501942269229856491466971675280563450074291190656626147626548380370332715299303438288001803662707773096909351715764076641255229114992645849241103550962311014745188902633690103808
  | 30 => 78201241137334306656380784500827992985453522324334961453208473794933150856468411700071427884123667450963016723168588999925538608569201514849324499874603528191930743286757130092312809896924529166853219055501148824797184
  | 31 => 75394005013300203196081038106736147943701635604564286796758770416195399616936410112938041635987003701272024220613766145414339389356829164399430616674659017198160628221157848556113743505785019385497121224353111715860185088
  | 32 => 326080672215108922073001544168193363104064040856475555015868786189133296461370527628259351413541290052231167172869254148662643820978188882139499840014217835842650201446577179505044202969120889501967740640363065751302569984
  | 33 => 307239532821805892573202011206058054638882016124032092686712923838202376872697703718454602722965106950119285511539940845369022540409203568765641525192862648292626285287507783239698091082929822318284820387599125271359258624
  | 34 => 61576167647795029594189007530603224537284329304423657127973360920400720472248302218949186347514990468292570770219824150760035153533282523994837363673218290811023213230555157991129008215957577370324752341951483143562199040
  | 35 => 257546349602806397679493241697756991277897702527150476635379187820846112288041718337376706454682317124090281176991021097628369555483396357713705268619267990154947260183954107326909728347655905685722393479163358342071451648
  | 36 => 301591333550202327483277278898359768325845646179784127259780387355649933786942675291260511994085160403866360431642105374873174684583059727080358629553853819858762876605030428897550909704310592199005148111177942115251388416
  | 37 => 1030189879941810933713777005163505164290766077012959421724253017330009425392547675319584318840419375713180787645324264788591281025418664897949906948171283756405757163265939864675232920442739808371998298261536488021349629952
  | 39 => 1210911813493673450716858568442842033008879005392465829742231925982256759547402641544771187158187840622421963176802750001013147923085681813988796579953340218127875496064551265087443271791574743910003581962665182876997255168
  | 40 => 4619304064991724519249285162600345984006375010893013414789304082775870373683791732094032041230802873796629028905977837696518102364048398219409071881264177139455321190309644736448595639581525941017447140432928378454016
  | _ => 0

theorem generator_facts : ∀ i : Fin 4,
    (∀ x y : V, generator i x = generator i y → x = y) ∧
    (∀ x, inner (generator i x) = inner x) ∧
    (∀ x y, adjb (generator i x) (generator i y) = adjb x y) := by decide +kernel

private theorem move_pin (i : Fin 4) (a b : V) (k) (h : Floor k (pair a b)) :
    Floor k (pair (generator i a) (generator i b)) := by
  obtain ⟨inj,initial,adj⟩ := generator_facts i
  apply induced_floor_transport _ _ (generator i) _ (fun x _ y _ => adj x y) _ h
  intro x
  have ne (v : V) : generator i x ≠ generator i v ↔ x ≠ v :=
    not_congr ⟨inj x v,congrArg (generator i)⟩
  simp only [pair,pin,base,Finset.mem_filter,Finset.mem_univ,true_and,ne,initial,adj]

private def code (a b : V) : Nat := (rowCode a >>> (18*b.val)) % 262144

def target (a b : V) := if (code a b).testBit 0 then 8 else 7

private def start (c : Nat) : V × V :=
  let y : V := if c.testBit 0 then 4 else 13
  if c.testBit 1 then (y,3) else (3,y)

private def walk : ℕ → Nat → V × V → V × V
  | 0, _, t => t
  | n+1, path, (a,b) =>
    let i := path % 4
    walk n (path >>> 2) (generator i a,generator i b)

private theorem walk_floor (k : ℕ) (a b : V) (h : Floor k (pair a b)) (n path : Nat) :
    let t := walk n path (a,b)
    Floor k (pair t.1 t.2) := by
  induction n generalizing path a b with
  | zero => exact h
  | succ n ih => exact ih _ _ (move_pin ⟨path % 4,Nat.mod_lt _ (by decide)⟩ a b k h) _

private theorem arrive : ∀ a b : V, inner a = true → inner b = true → a ≠ b →
    (a.val < 21 ↔ b.val < 21) →
    walk 8 ((code a b) >>> 2) (start (code a b)) = (a,b) := by decide +kernel

theorem same_color_floor (a b : V) (ha : inner a = true) (hb : inner b = true)
    (ne : a ≠ b) (side : a.val < 21 ↔ b.val < 21) : Floor (target a b) (pair a b) := by
  let c := code a b
  have seed : Floor (target a b) (pair (start c).1 (start c).2) := by
    change Floor (if c.testBit 0 then 8 else 7) _
    cases h : c.testBit 0 <;> cases s : c.testBit 1 <;> simp [start,h,s]
    · exact base7
    · rw [pair_comm]; exact base7
    · exact base8
    · rw [pair_comm]; exact base8
  have w := walk_floor _ _ _ seed 8 (c >>> 2)
  change Floor _ (pair (walk 8 (c >>> 2) (start c)).1 (walk 8 (c >>> 2) (start c)).2) at w
  rwa [arrive a b ha hb ne side] at w

private def between (v : V) : V := Fin.ofNat 42 ((62530068703634017828971119658465680240283937009986604321273755775201705984 >>> (6*v.val)) % 64)

private theorem equivalent_one_high (k : ℕ) (h : Floor k (pair 3 25)) : Floor k (pair 3 30) := by
  apply induced_floor_transport _ _ between _ _ k h
  · decide +kernel
  · decide +kernel

private def h4start (c : Nat) : V × V :=
  (3, if c % 4 = 0 then 25 else if c % 4 = 1 then 30 else 32)

private theorem h4arrive : ∀ a b : V, inner a = true → inner b = true →
    (a.val < 21) ≠ (b.val < 21) → adjb a b = false →
    walk 8 ((code a b) >>> 2) (h4start (code a b)) = (a,b) := by decide +kernel

theorem opposite_color_floor (k : ℕ) (one : Floor k (pair 3 25)) (two : Floor k (pair 3 32))
    (a b : V) (ha : inner a = true) (hb : inner b = true) (diff : (a.val < 21) ≠ (b.val < 21))
    (off : adjb a b = false) : Floor k (pair a b) := by
  let c := code a b
  have seed : Floor k (pair (h4start c).1 (h4start c).2) := by
    by_cases h : c % 4 = 0
    · simpa [h4start,h] using one
    · by_cases t : c % 4 = 1
      · simpa [h4start,h,t] using equivalent_one_high k one
      · simpa [h4start,h,t] using two
  have w := walk_floor _ _ _ seed 8 (c >>> 2)
  change Floor k (pair (walk 8 (c >>> 2) (h4start c)).1 (walk 8 (c >>> 2) (h4start c)).2) at w
  rwa [h4arrive a b ha hb diff off] at w

end FloorOrbits


namespace SlotPivot

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor

variable {n : ℕ}

abbrev Slot (C : AndCountCircuit n) := Fin C.size × Bool

def raw (C : AndCountCircuit n) (s : Slot C) := vars C s.1 s.2

def pivots (C : AndCountCircuit n) (U : Finset (Fin n)) (s : Slot C) : Prop :=
  ¬fires C U s.1 s.2 ∧ fires C U s.1 (!s.2)

theorem sensitive_pivot (C : AndCountCircuit n) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (U : Finset (Fin n)) (v : Fin n)
    (out : v ∉ C.outVars) (off : C.eval U = false) (on : C.eval (insert v U) = true) :
    ∃ s : Slot C, v ∈ raw C s ∧ pivots C U s := by
  classical
  by_contra! none
  have back (i : Fin C.size) : C.gateVal (insert v U) i = true → C.gateVal U i = true := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      intro yes
      have old (b : Bool) (s : fires C (insert v U) i b) : v ∈ vars C i b ∨ fires C U i b := by
        rcases s with ⟨w,hw,hv⟩ | ⟨j,hj,on⟩
        · rcases Finset.mem_insert.mp hv with rfl | h
          · exact Or.inl hw
          · exact Or.inr (Or.inl ⟨w,hw,h⟩)
        · exact Or.inr (Or.inr ⟨j,hj,ih j (refs_lt C wf i b j hj) on⟩)
      obtain ⟨left,right⟩ := (gate_sides C wf _ i true).mp yes
      apply (gate_sides C wf _ i true).mpr
      rcases old true left with l | l <;> rcases old false right with r | r
      · exact (Finset.disjoint_left.mp (dis i) l r).elim
      · refine ⟨?_,r⟩
        by_contra no
        exact none (i,true) l ⟨no,r⟩
      · refine ⟨l,?_⟩
        by_contra no
        exact none (i,false) r ⟨no,l⟩
      · exact ⟨l,r⟩
  have old : C.eval U = true := by
    rcases of_decide_eq_true on with ⟨x,hx,hu⟩ | ⟨i,hi,yes⟩
    · rcases Finset.mem_insert.mp hu with rfl | h
      · exact (out hx).elim
      · exact decide_eq_true (Or.inl ⟨x,hx,h⟩)
    · exact decide_eq_true (Or.inr ⟨i,hi,back i yes⟩)
  rw [off] at old
  contradiction

theorem pivot_gate_injective (C : AndCountCircuit n) (U : Finset (Fin n)) (s t : Slot C)
    (a : pivots C U s) (b : pivots C U t) (same : s.1 = t.1) : s = t := by
  rcases s with ⟨i,p⟩
  rcases t with ⟨j,q⟩
  change i = j at same
  subst j
  cases p <;> cases q <;> first | rfl | exact (a.1 b.2).elim

theorem pivot_is_live (C : AndCountCircuit n) (U : Finset (Fin n)) (s : Slot C)
    (h : pivots C U s) : s.1 ∈ litGates C U := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases s with ⟨i,b⟩
  cases b <;> first | exact Or.inl h.2 | exact Or.inr h.2

theorem distinct_last_gates (C : AndCountCircuit n) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (U : Finset (Fin n)) (off : C.eval U = false)
    (v w : Fin n) (s t : Slot C) (diff : s ≠ t)
    (vo : v ∉ C.outVars) (wo : w ∉ C.outVars)
    (vp : C.eval (insert v U) = true) (wp : C.eval (insert w U) = true)
    (vr : ∀ u, v ∈ raw C u → ¬fires C U u.1 u.2 → u = s)
    (wr : ∀ u, w ∈ raw C u → ¬fires C U u.1 u.2 → u = t) : s.1 ≠ t.1 := by
  obtain ⟨u,hu,pu⟩ := sensitive_pivot C wf dis U v vo off vp
  obtain ⟨z,hz,pz⟩ := sensitive_pivot C wf dis U w wo off wp
  obtain rfl := vr u hu pu.1
  obtain rfl := wr z hz pz.1
  exact fun eq => diff (pivot_gate_injective C U u z pu pz eq)

end SlotPivot


namespace H4Slots

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot

def color (v : V) := decide (v.val < 21)

def privateAt (C : AndCountCircuit 42) (A : Finset V) (v : V) (s : Slot C) : Prop :=
  v ∈ raw C s ∧ ∀ x ∈ A, x ∈ raw C s → color x = color v → x = v

def pureAt (C : AndCountCircuit 42) (A : Finset V) (v : V) (s : Slot C) : Prop :=
  v ∈ raw C s ∧ ∀ x ∈ A, x ∈ raw C s → color x = color v

theorem cross : ∀ x y : V, adjb x y = true → color x ≠ color y := by decide +kernel

theorem symmetric : ∀ x y : V, adjb x y = adjb y x := by decide +kernel

theorem common_bound (A : Finset V) (v x : V) (ne : v ≠ x) :
    (hood A v ∩ hood A x).card ≤ 1 := by
  have h : ∀ a b : V, a ≠ b → (hood Finset.univ a ∩ hood Finset.univ b).card ≤ 1 := by decide +kernel
  apply le_trans (Finset.card_le_card _) (h v x ne)
  intro z hz
  obtain ⟨vz,xz⟩ := Finset.mem_inter.mp hz
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp vz).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp xz).2⟩⟩

theorem avoid_companions (A B : Finset V) (v : V) (apart : v ∉ B)
    (few : B.card < (hood A v).card) :
    ∃ w ∈ hood A v, ∀ x ∈ B, adjb x w = false := by
  let seen := fun x => hood A v ∩ hood A x
  have bound := Finset.card_biUnion_le_card_mul B seen 1 (fun x hx =>
    common_bound A v x (fun e => apart (e ▸ hx)))
  by_contra! bad
  have incl : hood A v ⊆ B.biUnion seen := by
    intro w hw
    obtain ⟨x,hx,hit⟩ := bad w hw
    exact Finset.mem_biUnion.mpr ⟨x,hx, Finset.mem_inter.mpr ⟨hw,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,by simpa using hit⟩⟩⟩
  have := Finset.card_le_card incl
  omega

theorem no_output (C : AndCountCircuit 42) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (v : V) : v ∉ C.outVars := by
  intro present
  have yes := (ev {v}).mp (show C.eval {v} = true by simp [AndCountCircuit.eval,present])
  obtain ⟨x,hx,y,hy,ed⟩ := yes
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
  exact (cross _ _ ed) rfl

theorem yes_edge (C : AndCountCircuit 42) (A U : Finset V)
    (ev : ∀ X, C.eval X = true ↔ edgeOn (X ∩ A))
    (v w : V) (hv : v ∈ A) (hw : w ∈ hood A v) (wu : w ∈ U) :
    C.eval (insert v U) = true := by
  obtain ⟨wa,hit⟩ := Finset.mem_filter.mp hw
  exact (ev _).mpr ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,hv⟩,
    w,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem wu,wa⟩,hit⟩

theorem negative (C : AndCountCircuit 42) (A U : Finset V)
    (ev : ∀ X, C.eval X = true ↔ edgeOn (X ∩ A))
    (miss : ∀ x ∈ U, ∀ y ∈ U, adjb x y = false) : C.eval U = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨x,hx,y,hy,ed⟩ := (ev _).mp on
  rw [miss x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1] at ed
  contradiction

theorem mono_miss (x y : V) (eq : color x = color y) : adjb x y = false :=
  Bool.eq_false_iff.mpr (fun hit => cross x y hit eq)

theorem pure_exists (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (v : V) (hv : v ∈ A)
    (neighbors : (hood A v).Nonempty) : ∃ s, pureAt C A v s := by
  let U := A.filter fun w => color w ≠ color v
  obtain ⟨w,hw⟩ := neighbors
  have wu : w ∈ U := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
    (cross _ _ (Finset.mem_filter.mp hw).2).symm⟩
  have off := negative C A U ev (by
    intro x hx y hy
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    apply mono_miss
    cases t : color v <;> cases t' : color x <;> cases t'' : color y <;> simp_all)
  obtain ⟨s,has,piv⟩ := sensitive_pivot C wf dis U v (no_output C A ev v) off
    (yes_edge C A U ev v w hv hw wu)
  refine ⟨s,has,fun x hx xr => ?_⟩
  by_contra ne
  exact piv.1 (Or.inl ⟨x,xr,Finset.mem_filter.mpr ⟨hx,ne⟩⟩)

theorem leftRight (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) (i : Fin C.size) (b t : Bool) (a : v ∈ vars C i b) (c : v ∈ vars C i t) : b = t := by
  cases b <;> cases t <;> first | rfl | exact (Finset.disjoint_left.mp (dis i) a c).elim |
    exact (Finset.disjoint_left.mp (dis i) c a).elim

theorem readerMem (C : AndCountCircuit 42) {v : V} (s : Slot C) (h : v ∈ raw C s) :
    s.1 ∈ readers C v := by
  rcases s with ⟨i,b⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,by cases b <;> first | exact Or.inl h | exact Or.inr h⟩

theorem private_exists (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (v : V) (hv : v ∈ A)
    (few : (readers C v).card < (hood A v).card) : ∃ s, privateAt C A v s := by
  classical
  by_contra! none
  let R := readers C v
  have companions (i : ↥R) : ∃ b, ∃ x ∈ A, v ∈ vars C i b ∧ x ∈ vars C i b ∧
      color x = color v ∧ x ≠ v := by
    have present : ∃ b, v ∈ vars C i b := by
      rcases (Finset.mem_filter.mp i.property).2 with hl | hr
      · exact ⟨true,hl⟩
      · exact ⟨false,hr⟩
    obtain ⟨b,hb⟩ := present
    have h := none (i.val,b)
    simp only [privateAt,raw,hb,true_and,not_forall] at h
    push Not at h
    obtain ⟨x,ha,hx,col,ne⟩ := h
    exact ⟨b,x,ha,hb,hx,col,ne⟩
  choose b other active orig member col ne using companions
  let B := Finset.univ.image other
  have small : B.card < (hood A v).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    simpa [R] using few
  have absent : v ∉ B := by
    rintro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact ne i eq
  obtain ⟨w,hw,miss⟩ := avoid_companions A B v absent small
  let U := insert w B
  have same (x) (hx : x ∈ B) : color x = color v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact col i
  have off := negative C A U ev (by
    intro x hx y hy
    change x ∈ insert w B at hx
    change y ∈ insert w B at hy
    rcases Finset.mem_insert.mp hx with ex | xb <;> rcases Finset.mem_insert.mp hy with ey | yb
    · rw [ex,ey]; exact mono_miss _ _ rfl
    · rw [ex]; exact (symmetric _ _).trans (miss _ yb)
    · rw [ey]; exact miss _ xb
    · exact mono_miss _ _ ((same _ xb).trans (same _ yb).symm))
  obtain ⟨s,has,piv⟩ := sensitive_pivot C wf dis U v (no_output C A ev v) off
    (yes_edge C A U ev v w hv hw (Finset.mem_insert_self _ _))
  let i : ↥R := ⟨s.1,readerMem C s has⟩
  have eq : b i = s.2 := leftRight C dis v s.1 _ _ (orig i) has
  have placed : other i ∈ vars C s.1 s.2 := eq ▸ member i
  exact piv.1 (Or.inl ⟨_,placed,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)

def onlyTwo (C : AndCountCircuit 42) (v : V) (s t : Slot C) : Prop :=
  ∀ u, v ∈ raw C u → u = s ∨ u = t

theorem only_two (C : AndCountCircuit 42) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) (s t : Slot C) (distinct : s ≠ t) (sv : v ∈ raw C s) (tv : v ∈ raw C t)
    (few : (readers C v).card ≤ 2) : onlyTwo C v s t := by
  have eqOf (a b : Slot C) (va : v ∈ raw C a) (vb : v ∈ raw C b) (h : a.1 = b.1) : a = b := by
    rcases a with ⟨i,x⟩
    rcases b with ⟨j,y⟩
    cases h
    exact Prod.ext rfl (leftRight C dis v i x y va vb)
  have ne : s.1 ≠ t.1 := fun e => distinct (eqOf s t sv tv e)
  have sub : {s.1,t.1} ⊆ readers C v := Finset.insert_subset (readerMem C s sv)
    (Finset.singleton_subset_iff.mpr (readerMem C t tv))
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ne] using few)
  intro u vu
  have h := readerMem C u vu
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h
  exact h.imp (eqOf u s vu sv) (eqOf u t vu tv)

theorem one_avoided (A : Finset V) (v z : V) (ne : v ≠ z)
    (deg : 1 < (hood A v).card) : ∃ w ∈ hood A v, adjb z w = false := by
  obtain ⟨w,hw,ok⟩ := avoid_companions A {z} v (by simpa using ne) (by simpa using deg)
  exact ⟨w,hw,ok z (by simp)⟩

private theorem three_off (C : AndCountCircuit 42) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (z a b : V)
    (za : adjb z a = false) (zb : adjb z b = false) (same : color a = color b) :
    C.eval {z,a,b} = false := by
  have za' := (symmetric a z).trans za
  have zb' := (symmetric b z).trans zb
  have ab := mono_miss _ _ same
  have ba := mono_miss _ _ same.symm
  apply negative C A _ ev
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | assumption | exact mono_miss _ _ rfl

private theorem other_color_eq {v z x w : V} (vz : color v = color z)
    (vx : color v ≠ color x) (zw : color z ≠ color w) : color x = color w := by
  cases a : color v <;> cases b : color z <;> cases c : color x <;> cases d : color w <;> simp_all

theorem companion_incidence (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A))
    (v z x : V) (s t : Slot C) (hv : v ∈ A) (vz : v ≠ z) (vx : color v ≠ color x)
    (xs : x ∈ raw C s) (zt : z ∈ raw C t) (two : onlyTwo C v s t)
    (deg : 1 < (hood A v).card) : adjb z x = true := by
  by_contra! no
  obtain ⟨w,hw,zw⟩ := one_avoided A v z vz deg
  have wc := cross _ _ (Finset.mem_filter.mp hw).2
  let U : Finset V := {z,x,w}
  have off := three_off C A ev z x w (by simpa using no) zw (other_color_eq rfl vx wc)
  obtain ⟨u,vu,piv⟩ := sensitive_pivot C wf dis U v (no_output C A ev v) off
    (yes_edge C A U ev v w hv hw (by simp [U]))
  rcases two u vu with rfl | rfl
  · exact piv.1 (Or.inl ⟨x,xs,by simp [U]⟩)
  · exact piv.1 (Or.inl ⟨z,zt,by simp [U]⟩)

theorem private_gates_distinct (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A))
    (v w z : V) (s t shared : Slot C) (diff : s ≠ t) (vz : v ≠ z) (wz : w ≠ z)
    (same : color v = color w) (hv : v ∈ A) (hw : w ∈ A)
    (vd : 1 < (hood A v).card) (wd : 1 < (hood A w).card)
    (other : z ∈ raw C shared) (twoV : onlyTwo C v s shared)
    (twoW : onlyTwo C w t shared) : s.1 ≠ t.1 := by
  obtain ⟨x,hx,zx⟩ := one_avoided A v z vz vd
  obtain ⟨y,hy,zy⟩ := one_avoided A w z wz wd
  let U : Finset V := {z,x,y}
  have off := three_off C A ev z x y zx zy (other_color_eq same
    (cross _ _ (Finset.mem_filter.mp hx).2) (cross _ _ (Finset.mem_filter.mp hy).2))
  have hit : fires C U shared.1 shared.2 := Or.inl ⟨z,other,by simp [U]⟩
  apply distinct_last_gates C wf dis U off v w s t diff (no_output C A ev v) (no_output C A ev w)
    (yes_edge C A U ev v x hv hx (by simp [U])) (yes_edge C A U ev w y hw hy (by simp [U]))
  · intro u hu no
    exact (twoV u hu).resolve_right (fun e => no (e.symm ▸ hit))
  · intro u hu no
    exact (twoW u hu).resolve_right (fun e => no (e.symm ▸ hit))

def jointThree (C : AndCountCircuit 42) (A : Finset V) : Prop :=
  ∀ v ∈ A, ∀ w ∈ A, color v ≠ color w → adjb v w = false →
    (hood A v).card = 3 → (hood A w).card = 3 → (litGates C {v,w}).card ≤ 3

private theorem three_indices : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide +kernel

theorem raw_live (C : AndCountCircuit 42) (U : Finset V) (s : Slot C)
    (v : V) (vu : v ∈ U) (vs : v ∈ raw C s) : s.1 ∈ litGates C U := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases s with ⟨i,b⟩
  cases b <;> first | exact Or.inl (Or.inl ⟨v,vs,vu⟩) | exact Or.inr (Or.inl ⟨v,vs,vu⟩)

theorem no_three_low (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (joint : jointThree C A)
    (high : ∀ c : Bool, (A.filter fun y => color y = c ∧ (hood A y).card ≠ 3).card ≤ 2)
    (a x : Fin 3 → V) (f : Fin 3 → Slot C) (shared : Slot C)
    (ai : Function.Injective a) (xi : Function.Injective x) (fi : Function.Injective f)
    (active : ∀ i, a i ∈ A) (mates : ∀ i, x i ∈ A)
    (deg : ∀ i, (hood A (a i)).card = 3) (colored : ∀ i, color (a i) ≠ color (x i))
    (assigned : ∀ i, a i ∈ raw C (f i) ∧ x i ∈ raw C (f i))
    (pure : ∀ i, pureAt C A (a i) shared)
    (two : ∀ i, onlyTwo C (a i) (f i) shared) : False := by
  classical
  have same (i j) : color (a i) = color (a j) := (pure j).2 _ (active i) (pure i).1
  have mx (i j) : color (x i) = color (x j) := other_color_eq (same i j) (colored i) (colored j)
  have edges (i j) (ne : i ≠ j) : adjb (a j) (x i) = true :=
    companion_incidence C wf dis A ev _ _ _ _ _ (active i) (fun e => ne (ai e)) (colored i)
      (assigned i).2 (pure j).1 (two i) (by rw [deg i]; decide)
  have separate (i j) (ne : i ≠ j) : (f i).1 ≠ (f j).1 := by
    obtain ⟨k,ki,kj⟩ := three_indices i j ne
    exact private_gates_distinct C wf dis A ev _ _ _ _ _ shared (fun e => ne (fi e))
      (fun e => ki (ai e).symm) (fun e => kj (ai e).symm) (same i j) (active i) (active j)
      (by rw [deg i]; decide) (by rw [deg j]; decide) (pure k).1 (two i) (two j)
  have outside (i) : shared.1 ≠ (f i).1 := by
    intro gates
    have side := leftRight C dis (a i) shared.1 shared.2 (f i).2 (pure i).1
      (gates.symm ▸ (assigned i).1)
    have eq := Prod.ext gates side
    have inc : x i ∈ raw C shared := eq ▸ (assigned i).2
    exact colored i ((pure i).2 _ (mates i) inc).symm
  have low : ∃ i, (hood A (x i)).card = 3 := by
    by_contra! allHigh
    let H := A.filter fun y => color y = color (x 0) ∧ (hood A y).card ≠ 3
    have inside : Finset.univ.image x ⊆ H := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨mates i,mx i 0,allHigh i⟩
    have h := (Finset.card_le_card inside).trans (high (color (x 0)))
    simp [Finset.card_image_of_injective _ xi] at h
  obtain ⟨i,lo⟩ := low
  obtain ⟨j,ji⟩ : ∃ j : Fin 3, j ≠ i := by exact exists_ne i
  obtain ⟨k,ki,kj⟩ := three_indices i j ji.symm
  have off : adjb (a i) (x i) = false := by
    apply Bool.eq_false_iff.mpr
    intro diag
    let B := hood A (a i) ∩ hood A (a j)
    have cap : B.card ≤ 1 := common_bound A _ _ (fun e => ji (ai e).symm)
    have mem (u) (hu : adjb (a i) (x u) = true) (hv : adjb (a j) (x u) = true) : x u ∈ B :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mates u,hu⟩,Finset.mem_filter.mpr ⟨mates u,hv⟩⟩
    exact ki (xi (Finset.card_le_one.mp cap _ (mem k (edges k i ki) (edges k j kj))
      _ (mem i diag (edges i j ji.symm))))
  let U : Finset V := {a i,x i}
  have neg : C.eval U = false := by
    apply negative C A U ev
    intro u hu v hv
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact mono_miss _ _ rfl | exact off | exact (symmetric _ _).trans off
  have hit : fires C U shared.1 shared.2 := Or.inl ⟨a i,(pure i).1,by simp [U]⟩
  have on (u) (ne : u ≠ i) : (f u).1 ∈ litGates C U := by
    have hw : x i ∈ hood A (a u) := Finset.mem_filter.mpr ⟨mates i,edges i u ne.symm⟩
    have yes := yes_edge C A U ev (a u) (x i) (active u) hw (by simp [U])
    obtain ⟨s,sa,piv⟩ := sensitive_pivot C wf dis U (a u) (no_output C A ev _) neg yes
    rcases two u s sa with e | e
    · exact e ▸ pivot_is_live C U s piv
    · exact (piv.1 (e.symm ▸ hit)).elim
  let ids : Finset (Fin C.size) := {shared.1,(f i).1,(f j).1,(f k).1}
  have allIds : ids ⊆ litGates C U := by
    intro g hg
    simp only [ids,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact raw_live C U shared _ (by simp [U]) (pure i).1
    · exact raw_live C U (f i) _ (by simp [U]) (assigned i).1
    · exact on j ji
    · exact on k ki
  have card : ids.card = 4 := by
    simp [ids,outside,separate i j ji.symm,separate i k ki.symm,separate j k kj.symm]
  have bd := (Finset.card_le_card allIds).trans (joint (a i) (active i) (x i) (mates i) (colored i) off (deg i) lo)
  omega

end H4Slots


namespace H4Data

def witness (l v w : Nat) : Nat :=
  match l, v, w with
  | 25, 6, 42 => 4622249437416419393009139054390540301935667946287693509147672640254032373546562387141154177756045452085129017886015847112047013778919166591073170580109220628179562739004830244104013648479027426004344913136610757717981010557366634023288211485516391778606952559190599
  | 25, 7, 42 => 6133214587144065363258437525633359521878249608814809444817107112474092997741052929561900402252864568974232223326742522643011342904167346013100348788710366430064571874709337367409256444643368658894161052166627943138473318088018342661102250909989658312940364535472710
  | 25, 9, 42 => 7156723755364187959310871143412514941433575799108642194982422781891661678344504469099672158910514659840261213196598498017994142035241431986446919744776386401212058003271818755020206832620334942590500730843492383860922387605700959665700849515843960134298343215767943
  | 25, 10, 42 => 4621757424302312338886520461968490671559886654696855157842072496818224010845194591028038541446306144680100065008052464803143614843502292333666805318143140404525601279671167966064046206623804702780359208753654609541690363183198703839848989292866566843356072488243654
  | 25, 11, 42 => 3575486965160275590245540396525717913140535929274090088498235245380789902097996297889582929320414177476723686387842239887853926570827949589699154602074970914501113213246089010461533796909426595724788208250667482196370955494234475225894028501259059812410035723080134
  | 25, 12, 42 => 6621906124854080144364003200623639916515746747467000469048171487904183236186150417785521582969724994650310339307131475525996825323107530277513377655538783111375986481358182779967683323411001960721894136459401527931280279807987611432785032440508041028536858981986950
  | 25, 13, 42 => 84523035498950382139642003602283006129213619288201730634977353447848985998649360519022575351437348773699595643901964093700372332601129607750
  | 25, 14, 42 => 5590155654626189779322495097468656323997157706529616045858903996719057818955595723882925580829065369588535310369694477794696511065713101248561276424326148856499225126077979777296138442996988846910926570063751068014072751225074087685479323537474445409700002023371334
  | 25, 16, 42 => 5637630908788538669105379734605006233314867432468134532297152957031045319510159419832308545394238628933579035071953331137602001198421999010275487796688190457853482008506330075409297434773296198210145680103171715082843578950640541354939120541724695473218221104730503
  | 25, 19, 42 => 5597900737008067828771017184193644857594799940354152622104997518874696246760434290170517449452650476814579669686016779999319668712107634100433478244404029964127521578233916243439734679978572656755939725515464378035798084749746570886029924627738615443800220156342666
  | 25, 27, 42 => 6133579542596016594603926654214865325169219260909541070965704294106564019249717419960332576878335036347943614444326961667206711072622825909260576793944165245547939827607262490268926620454375265058528794587101349461802604854435533085020751049281452269200813753418441
  | 25, 30, 42 => 5597900737008067828771017184193644853419051863702531446843051335823789546498176162517213853567368387125604715229592091653736153717839220615644054556546086863751827089410619689679861276204679147042826602052195276729744352999746701225358831158496216141726981305450950
  | 25, 32, 42 => 4613998554900849546187665591940128386474615018602319611974903281978617484681812017008451561404345546416282330015889077305808209694193546485175582011642393027504247212288777662324915273661851391808245689350325225249838735464186051518669038498753200631499354040214087
  | 25, 33, 42 => 120234165846263358410160614417503959859866263640707468674021260115718628227291207207609337206167898905037718903355126389120650856190794572358
  | 25, 34, 42 => 4590870117790714018682100721145248368006757997932584034812264668517878481307223509369275255861506182525113067590031416184629818090983784627247871082775613664875172940312380764928378903349342286491325657791258754957655874261969747611280542872805235246212329887277639
  | 25, 35, 42 => 5590518715830578797704689806645423029906541489083444036662322787594439818817222269399212708233873662967514273373190272003551593266137619425837257942512312799604003879430490264200390940494889309287132050125981472100812963642669097044510702665570092804470060742914694
  | 25, 36, 42 => 5613641357584602180125795680802893819533968544203085795111473655962915631954756882587950277986824455705690830996395027164391440489398995245090212024895724075713486201714471745730085058600834803164666130218331831004138336523304074093434019100961226749590219128095174
  | 25, 37, 42 => 3575235012895271956695879601628605204211987456494080218607897936119373531863030412698473902732770434488459785490686863284608301133328805938655431191539678979884915544250877036491878766179984244428710123140784666375979759845972419805867350089589808755310947662873030
  | 25, 39, 42 => 4590255191596309834885781657622521227936702200942079591260967164643989716114710739868010218438050547741401983570829858066871444445358476331030801786971455725325265354913359307350394137359788238426089515906042254018169192693051670812835004694253617967998603891098054
  | 25, 40, 42 => 4590253239641932555732120272199159927581288326609248266440610966354504797250691711113142112390052236293587259131659962091716896487417203212991662281817325148867383321502700647230737771748587369340943235631722324338153345620687453708555487805227917814951481249927622
  | 25, 6, 30 => 441960333258650660248063003464469496772051036900965293637025916932290674457531685689784849239397694234281380114944948674729400838984701100743
  | 25, 6, 35 => 132901514006119668067887107878637124865892421535531176677360394471560272523389198874978070304407025202291311782531125603201983846643022222026
  | 25, 6, 36 => 358599517975339355161538572738045785269475417013239482982655133312797136687277865609846515005915007970833574949062969255355793897382518764103
  | 25, 6, 37 => 144818807157090749438662678036664038560385550194709725556176386251466658218403179879456536885268654981560583954040009964901986153373453566599
  | 25, 6, 39 => 358600335654694128614171750084796849970325146646814055223114249550532383043901551492693689672042438729980587867686308340216566900778901480007
  | 25, 6, 40 => 108526157530091211778459203920748032826096050557990728664858947082191223509728392346584605653935200066641927268558758074269108609602460361287
  | 25, 7, 30 => 441774261835424835503744178255584548062856404855555947293935802310156057446374695408149024987843024322010331931479661841590436382640735044294
  | 25, 7, 32 => 156727378254634254820191360913331501743471386273637619409946369134012564606301551187779371435118121324296311568501320704017455150676374496073
  | 25, 7, 34 => 109094456048831736144693835938503584730596593046930755504285980921365384162368955788549616837787664621241002600248342165678375340545934402249
  | 25, 7, 36 => 358413446552113530417219785699851990765890768538052081305467612631966990719316413182825120386367271687471626531620055756939294046378867601990
  | 25, 7, 37 => 156727378254634254820178635296184719021689260523411759266022242652705540690935665249240010332622126296294490998490096986729435495276299469446
  | 25, 7, 39 => 144106366096193162399143039218446447614859020053608010436540757866138150124294386992331105878805358963550052961834398258021740015842086658630
  | 25, 7, 40 => 382794435972628421989040298285068608177027212549701391307029522758943847432430748858000252517846889549951387183147534268457886193927775363654
  | 25, 9, 27 => 144990341805830662045173196102214676726924836629379661321855349036156405101344885601180196220521538939145209947708949149169667533999507034891
  | 25, 9, 32 => 85277403311500990794502397838621447677310887827179886947104854023805466898206320849476979563309372008444105703414465788471103072583401644871
  | 25, 9, 34 => 85277403311500990794497313132547761779542696985763188937178840216161329744946020427220697624239081068638769716767036001058988709709368828615
  | 25, 9, 36 => 72791766935439194937894987335216971080884160942888171089589451986526877830807785187008163677225831231288521344067526320227464893635184603527
  | 25, 9, 39 => 382422293137267451276885983646994712602408106256009178338117300158455463196092576335367128639261752425372517525026191365010430098904032780679
  | 25, 9, 40 => 382422293126176772500402724208681019169857915601119244263479708561212368332370016624701680199849126855383286911769400947590383603290364223879
  | 25, 10, 32 => 156169163984956780587234999798752466784119175960611851437953787260303417407645147698274329827283236273818617761177580804484306793616631173959
  | 25, 10, 34 => 145004878613255564607167070193322933821750229341818552269498515497329305826813440476928121958456945423960866655422634652568397413594545558279
  | 25, 10, 35 => 132157228313216369090611959725861946851553827638375028776686345749042423787055749561414643119663261871283239665418711350026849925214338339526
  | 25, 10, 37 => 84517129247039896589656133491984260704265435288597745211255772090116851159867449608062827835430307172338642489183656598613233605870892663238
  | 25, 10, 39 => 382422247709847140483544322225848445595483774819041247468349831299153632506262794596171899778394405182576996445269995787154612410049044189638
  | 25, 10, 40 => 382422158263522808146056952226206828443625646118697673581164366819377803166177443176421787201203136592659232919592624229758725536401347875270
  | 25, 11, 27 => 359545229592802081393862381883259993659628596675851543492955722457298770839586963996768924483201349490851647519015584522710668494558063547145
  | 25, 11, 30 => 323819516333443730515319606058802999552994407091661439700438441012491543662032034104361243773742275073349015532019588519850583258292484620742
  | 25, 11, 34 => 323819516333443730515309361536590718149970708163068712582579923344163901016792043559477152162481321425505562202580492917292894095947150172617
  | 25, 11, 35 => 323819516333443730515147970919210278300206885236417017142680393732888836283671270089233415372885580168218580779118064282599817069885953987206
  | 25, 11, 36 => 84514221858350800281830923394410853243661269070349774830080604070082734866680163179075889292157855343919706768845683198647550193837079040454
  | 25, 11, 40 => 84514221858350800281820954706533383724171132053076125986506577705981220017902149744596642508925040449227457222093246503322510895475172348358
  | 25, 12, 27 => 359359158169578922017042148232449970706795754594073082317716878902367143733967509178346542608694568609019916965769390771512516301328383791691
  | 25, 12, 30 => 407015652948689812864092178971792350246859279686542871752067533050783983370781426991630129217738676275441514214613695071954429227788012647110
  | 25, 12, 34 => 323633444910220571138489127885780695205956827362377655760915097169046559784685136093222355946523657933795840390656747919731076187412664984135
  | 25, 12, 35 => 323633444910220571138327737268400255347374043155587677927973929889067082916639926044716621572316637148811033391625451160425916854848294015622
  | 25, 12, 36 => 441772899006058229579416771921945229963837008153367556071330106651093916244498527009631496581132639872189367991040943024652169944548224824006
  | 25, 12, 37 => 120257379291628382285183963273717159417970953924028137160257375519280905670741554436014636237641355773953153146281961760134673433987336401542
  | 25, 12, 39 => 108526157530091211778446515892011395695816814435931261796927917408671944479028664005700578850632081378919828082744946914630203486682833252998
  | 25, 14, 27 => 132706720506938324747449902286033105674201447406912446851156209278151398740170444892259594302360262634657372572152231961220701476603950056137
  | 25, 14, 30 => 441767084296263864724307548383581657353894379325963511239688219161485689920935375002551158782468537640053259036088551826893079614324119466694
  | 25, 14, 32 => 108526157530091211778459243380622392998971925981782510987978653109206828528219480004888360530495539823588948416483208982122891293004882289223
  | 25, 14, 36 => 441767084296263864724292377322158374604595364018373972869830265569679052356843283476571764694192518076497139344749376636090595708083930690118
  | 25, 14, 37 => 120443450714854207029495184511062477419385642112924787226275374687336347128729819031589535773290076185045761973696331072371461031180318831238
  | 25, 14, 39 => 108526157530091211778441433648868334234706456453111363735649925920675672329699706817808405041895116166595986025735125529643246542364269376070
  | 25, 16, 27 => 156541306831408430075860951510423194136164034049729561921782762232028819418538771181435455081286898710079218354762384543762012569903738176201
  | 25, 16, 30 => 323633444865847022647349800057243956455051831502524878939346912348234484630111539607953642976490015020721272497394575266128591562976556790151
  | 25, 16, 32 => 108536242422416296315270197894456175512357372169839016020478982144619034727513581017433508577237770868371776172757597609416700469197969593223
  | 25, 16, 34 => 359381550978696438595278662240998578862154624314438732831834638026397160688567314222813971398831063502360025803382900767748921569286917493447
  | 25, 16, 35 => 323633444865847022647178164918400381296832674662145610863870683921606692639663192887699054132284440603386889700192443592465357479916570980746
  | 25, 16, 39 => 108521478509962579215607995608590881694942906993072797186335861755199193794617249009566215813895319640954437866918953437312613465596649050503
  | 25, 16, 40 => 108512665590083909948188129704028707426409375435384268358306217846583475189074322329619596903951179381399356216752578573773752570392141926791
  | 25, 19, 27 => 156532584765863961289275459965804921207013845291265220620076045196636691059223568212574252935976693441767970416675015239576639421325073760843
  | 25, 19, 30 => 323624722801155474713936238864937402732937845250488738495788029513212179787421074634633526592103101897351379956232485880240435325713543643531
  | 25, 19, 32 => 120428779787517814550190720221649503309367734753928516932552669867770311111323966746567439951096441667839706610242007473386140008047615185354
  | 25, 19, 34 => 323624722801155474713925994346031785547014621068271040367757481142735744458674435773902987620033164708624818033993953192529550512326919885258
  | 25, 19, 35 => 323624722801155475364491573003698875802580816768154388196202204414099388279413116285057179876640951773491830859392079326713708954317875097994
  | 25, 19, 37 => 73350115369223124703271141619798225383257730011688316735958480552073785995695011495901763822560558155174731506488359344545058610296200675722
  | 32, 7, 42 => 8125871477054580875404729774281301708815554525686377344775223685469846718565518209732310875907018955041009992070765810637951059053672025981238984311884803822014649803150891009481536895045390312460872768442977845357990758256507120100553239303460798247971797996708681
  | 32, 8, 42 => 8117999271847750901435885614528954650019715087672138605657166251605736238198490663376134513165598130087847892984559372068202085176388500416544455029133251467266349110145929167942645096077671654886799511533844382121827060141650139697056905207818946471689058300236234
  | 32, 9, 42 => 7156850633813813213097887177305444259303187188488195431726186294669899785162309865362706449782576302124612893645762076413066860392138661376844929159081954208327753601229351369978690193396581660308406506087477877696140739348841372946411292421721995973008471963509575
  | 32, 10, 42 => 4645620126617931210894925958867524118775027467464740191745872221146318133954118852536663198437049973781832158745550801801864313620074474140549486600868396206263522087773422706400797137328631077909558669142049226499809289898845890914867485914788287879358692063482375
  | 32, 13, 42 => 85107641058767160813961150033711217884171572872939852852096220181325058573920554134894203212128231278145135887755876814177062736778675917319
  | 32, 14, 42 => 6621540868199768961763864814523623032439800174077824603254786237775026388040330005998297133156124232686481960749710683343999781404832436032683297426575668441804470207986574868159492255221993626048480010082752588142582345453930239371325395710379400396985426709357063
  | 32, 16, 42 => 7125361794041516304204739026808623234474057328898577403027241605335975964790869954582645208386302957502681956763926836759488738446764831352974153330549743036681394355185927455504174592603011278658777421642609988349962632479768290886217811639442613853096010690368007
  | 32, 18, 42 => 8117261193270943453280507253380881220214371446966198089816817142657558758942394759129483738024145031670269077271624895393361769556297335586051030261108495033868027345292521047516733149174482186350853405972413115712223084701956589990981046501649264539164885278564871
  | 32, 19, 42 => 4637742128848184464302883148659385166636425646726916732369724238433859392171177821929491757102548790516975108586381299002208829764715211144896802297739815192204145558476857899074668330489072691643012717865196084558865947491494611358332424607990849490414459323994760
  | 32, 20, 42 => 96658335638846918825522168827946960045138118311345175770900895433470251722412054405455715635834623405169355986343626448406516776829921300999
  | 32, 25, 42 => 4613998554900849546187665591940128386474615018602319611974903281978617484681812017008451561404345546416282330015889077305808209694193546485175582011642393027504247212288777662324915273661851391808245689350325225249838735464186051518669038498753200631499354040214087
  | 32, 27, 42 => 4637742128848184464302883148659385163633684635522597406563385324294543404490939540136864092123627383912032256001191489607140272199342748530487801964091096529635258460703110566343393314745022136401339853084221110490722475275004505071052847273434504182825724223218248
  | 32, 30, 42 => 4141674395339422750424942503590186492175308878987948215357241576541470748263621288706262948953824915919215708464717949487048936942801120833330180172004848300021895355406509037583769196361162279500282811010342074729600449078153145047200871064468942831836265220989447
  | 32, 33, 42 => 4110431594262068431798148784495342627900484198668732016517872794042784041099292399939597544569302828174362698029233069475851304266103621267573629424656611775870289005187594494420895305207595885501217852175256116416653154658701825914770025266298261832271887735497288
  | 32, 34, 42 => 5109955237661170758950334387958847882845063029897182431064174256233648463463434624598426533382512780388794934111131755633747042809997048656551938084239102177977731317552529301327802922104003873232142804550614143396442958292348561976819265325987597246328432935608903
  | 32, 35, 42 => 120629522171871945654049285275284191818875822231597808258662454050607970485731413274605396550362851328719622866607883320188711061902449496712
  | 32, 36, 42 => 108531972284941461807222959918464438011302954734478224511130652013743111100434027433376019092880390074550829066461423407502521548434973446727
  | 32, 37, 42 => 5094325819332549259015054095530791558406682519746626338844797851341281450911684112873195477461455880304171145404345800938716907156192709367451981870828690608577499738840023312384723188405217769058188403234548205552053894630021016682258018798039552408075769293873671
  | 32, 39, 42 => 4598254091831577377303426169806731321649834995493817604954398616307933919748590902365378547521723932392870142950877626947689442493681778286342312938856614380878566983025194546680274310446818508527025065892920740483866616307820512681644377174431504535487137355964935
  | 32, 40, 42 => 4598252229490852472534560747849118071505485994068412451619524085687451687765282053617875840873998829761848582742658219056399659611897733154795380156835760356930417333787730396586852495374844549343483595435120119190566936674160808621370664117612030562085349190050311
  | 32, 7, 25 => 156727378254634254820191360913331501743471386273637619409946369134012564606301551187779371435118121324296311568501320704017455150676374496073
  | 32, 7, 30 => 97931984199249976849389366639443646477984479937699481236797961356087480895807266675610554825306032363814925573698358916995082056187375059470
  | 32, 7, 34 => 217389569636603912621266433878592329571863812026202791241345084863289288462576802784082773160145889061614524266060428720467454763060312188041
  | 32, 7, 37 => 120626525347949195785267881228165784735067317251863148383933729278753153414672739021778739388131040634224810352979126726978181290547039752714
  | 32, 7, 39 => 97931984199249976849367692428295988203883790952173124557668419950840900751675822439900812267064050509358084197974012349983375353069803971465
  | 32, 7, 40 => 120813367653064247754748574119748683632743595699750329008525850835942908558160987217887444823336447122741838709934466828907287236897390240585
  | 32, 8, 27 => 359917372461435174393075074227974167205009516397891219224004585700789089531509200446725549364552141662622055538501765804137339263804228567630
  | 32, 8, 30 => 217017835638321019547021466075015839255053526864403954938052709422933753841097882403548586313450428070836255284795655116851567036885778366926
  | 32, 8, 33 => 217017835638321019547013782683356629071733404090090887337563360276380604588451667417431358595841063779458796753537494707105686119922742649418
  | 32, 8, 37 => 324191659202076823514524615011857962915046593875261250842930617240182313779072571263088380900077950864666092721544645141356660020301023203786
  | 32, 8, 39 => 108526157529579458615831600074318174981119984416819999941400880086027532964996963300042802798066086592430407364536398801896043593622953169354
  | 32, 8, 40 => 108526157529579458615829115881270891914272697751660141956061580922292392326630504196716701130408687896266720308348761485135688758761536917962
  | 32, 9, 25 => 85277403311500990794502397838621447677310887827179886947104854023805466898206320849476979563309372008444105703414465788471103072583401644871
  | 32, 9, 27 => 156352328074448690173586680932248863385242737836333272140069068368176353570828904146037495060046651819935926964767959281309272933538421080590
  | 32, 9, 33 => 97187519613362089633257046629272843922233199330988411723314795270230747030120588334467984993048001864107140640467777770475453119195647631882
  | 32, 9, 34 => 216273141097248964155361201724554352619555693692730326657138868999881905398483214123656722405364066202243476670472204941719308019079679091847
  | 32, 9, 39 => 97187519613362089633242544804335334284363115011231784576478586410395854364118860523981168285740903107140525235039243623423667540439934739335
  | 32, 9, 40 => 156352328074448690173554918576197500688074867550442031662250437569914616375636129280761093274452411541103394242831747639621001361128557683527
  | 32, 10, 25 => 156169163984956780587234999798752466784119175960611851437953787260303417407645147698274329827283236273818617761177580804484306793616631173959
  | 32, 10, 33 => 108723858417961651406714093837512220701533083788569783705622908207286631451195768402386163863302527471389245725424351838311879401159331996232
  | 32, 10, 34 => 216087069674023139411042492259062605819003729506813261816074837057349147151719104060814498283333948228759970665747898703244255007998619718791
  | 32, 10, 37 => 96623401187397956425749872706191653631215249516300542873582655318506867671397742598287428722387056215476769035700813491427310066902289142279
  | 32, 10, 39 => 108723858417961651406699750861987475246699779250143866531620651968886095707113418825732158234615031577716682293900743912829153803082711732743
  | 32, 10, 40 => 108532699147753332653439876686515754328083304365633593820758664619326501155699242146188875793736031908529477311962365786348213511830243676679
  | 32, 14, 25 => 108526157530091211778459243380622392998971925981782510987978653109206828528219480004888360530495539823588948416483208982122891293004882289223
  | 32, 14, 27 => 394526657178828462799269558753788736426538760839563340827173920666965882054547134834339041087460495157024256720215211905984581751535033451080
  | 32, 14, 30 => 215901407098966071081108743845853072233545636019439541814764933609694507831055892004005448972023194261160935298472530130610607360991499452935
  | 32, 14, 33 => 215901407098966071081101060454193855133220215549596982758173385246863388221187888368902934334967526849021829406083286473580724770122511196744
  | 32, 14, 37 => 358800943918284016876431757524186604867346819584838156344677112638209770926694851549313473503801970708248572319991050133923845276345415541255
  | 32, 14, 39 => 108723858372905766233011609819011020712155426993705098538299750323915208595304964025502503150201529973593463291897705690177967906939503682055
  | 32, 16, 25 => 108536242422416296315270197894456175512357372169839016020478982144619034727513581017433508577237770868371776172757597609416700469197969593223
  | 32, 16, 27 => 108718043696903315258170441818159779336931254879211347563495938630358803990446634460039425018092078644960572778917493771124412885201222947400
  | 32, 16, 30 => 96629215908456292574293681728131079793674928649318454819548239742113428196200466039792152879561009935688068032473712650385238249513677283847
  | 32, 16, 34 => 215714926827571489922397354228802479636369521991262579387953545827360187541890209933401467075957228195509013934302146738044116763731502601351
  | 32, 16, 39 => 96629215908456292574270631499192992449438177307680107501234971703052525000915970933719946830354826598681787309556553230822419738884522414599
  | 32, 16, 40 => 108718043696903315258137384095903070233201440335256134933211769150711872988388011530700738347172943175156592444201052298106570709326173082119
  | 32, 18, 27 => 358800943874933806781684405640410920044746006600203134432945342179866535208311262574204490889429604012207905712372840781181669599486211052104
  | 32, 18, 30 => 97932574790891721045747284174510622592729677752434336832911231453370237976407326214687980101598772929910447960163497218727163017918228259335
  | 32, 18, 33 => 97932574790891721045739600785707148987263068945349562007730916057253414512220533509766001149801803922279195322256600563752500674105030779464
  | 32, 18, 34 => 108526157530091211778461766349956207021222297300709319270615623761278059276372901454177476468674155018103464897919005045172545662411353137735
  | 32, 18, 37 => 323075230618364318762453640759703418269845233677484697427419195793003481401195519210573484439862984507054459728281312623901767295985811759623
  | 32, 18, 40 => 96608864379120130407665785917686065693777952801051880373659257943177509562779944548802636628538675463175020265587689232114651540103677387271
  | 32, 19, 25 => 120428779787517814550190720221649503309367734753928516932552669867770311111323966746567439951096441667839706610242007473386140008047615185354
  | 32, 19, 27 => 394522886683364114967316575960692595329937352622913030639434389039977211041396779043704074208973494942840579255853908001633209047228285772616
  | 32, 19, 30 => 168267304452438329853940990968283758217448889228243670064278084282869590754607639466512099185510050468722328228374482966544227351605918098440
  | 32, 19, 33 => 168267304452438329853933307579480281225488230248318928876245040667265028268439472205416190157969991667038162366468127099603008951724194194056
  | 32, 19, 34 => 109096046027083347482026883955752115203492758656912906480578282094595454286143183722905548515136266086708786383161255347253341721572040806858
  | 32, 19, 37 => 358798036520036793584434181367496696693109634114332344141806154372115195667853281887608741289732318100544397566664787211336908622824900186760
  | _, _, _ => 0

end H4Data


namespace H4Pins

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.H4Data

private def digit (c i : Nat) := Fin.ofNat 42 ((c >>> (6*i)) % 64)

def leaf (c i k : Nat) : List V := (List.range k).map fun j => digit c (i+j)

def branch (c i k : Nat) : Pack (List V) :=
  (List.range k).map fun j =>
    let z := i+j*(1+(k-2))
    (digit c z,leaf c (z+1) (k-2))

private def tree (c k : Nat) : Pack (Pack (List V)) :=
  (List.range k).map fun j =>
    let z := j*(1+(k-2)*(1+(k-4)))
    (digit c z,branch c (z+1) (k-2))

def verified (k : Nat) (A : Finset V) (c : Nat) : Bool :=
  packOK (packOK (chainOf (k-2-2)) (k-2)) k A (tree c k)

theorem verified_sound (k : Nat) (A : Finset V) (c : Nat) (h : verified k A c = true) :
    Floor k A := pack_sound _ k (pack_sound _ (k-2) (chainOf_sound _)) A _ h

private def singleTest (l v : V) : Bool :=
  let A := pair 3 l
  verified (10-(hood A v).card) (pin A v) (witness l v 42)

private def doubleTest (l v w : V) : Bool :=
  verified 6 (pin (pin (pair 3 l) v) w) (witness l v w)

def doubleDomain (l v w : V) : Bool :=
  let A := pair 3 l
  decide (v ∈ A ∧ w ∈ A ∧ v.val < 21 ∧ 21 ≤ w.val ∧ adjb v w = false ∧
    (hood A v).card = 3 ∧ (hood A w).card = 3)

private theorem single25 : ∀ v ∈ pair 3 25, singleTest 25 v = true := by decide +kernel
private theorem single32 : ∀ v ∈ pair 3 32, singleTest 32 v = true := by decide +kernel

private theorem double25 : ∀ v w, doubleDomain 25 v w → doubleTest 25 v w = true := by decide +kernel
private theorem double32 : ∀ v w, doubleDomain 32 v w → doubleTest 32 v w = true := by decide +kernel

theorem single_floor (l v : V) (canonical : l = 25 ∨ l = 32) (inA : v ∈ pair 3 l) :
    Floor (10 - (hood (pair 3 l) v).card) (pin (pair 3 l) v) := by
  apply verified_sound _ _ (witness l v 42)
  rcases canonical with rfl | rfl
  · exact single25 v inA
  · exact single32 v inA

theorem double_floor (l v w : V) (canonical : l = 25 ∨ l = 32) (inA : doubleDomain l v w) :
    Floor 6 (pin (pin (pair 3 l) v) w) := by
  apply verified_sound _ _ (witness l v w)
  rcases canonical with rfl | rfl
  · exact double25 v w inA
  · exact double32 v w inA

theorem reader_budget (l : V) (canonical : l = 25 ∨ l = 32) (C : AndCountCircuit 42)
    (wf : C.WellFormed) (size : C.size ≤ 9)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ pair 3 l)) (v : V) (hv : v ∈ pair 3 l) :
    (readers C v).card < (hood (pair 3 l) v).card := by
  have h := pin_bound C wf _ v hv _ (single_floor l v canonical hv) ev
  omega

theorem joint_budget (l : V) (canonical : l = 25 ∨ l = 32) (C : AndCountCircuit 42)
    (wf : C.WellFormed) (size : C.size ≤ 9)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ pair 3 l))
    (v w : V) (domain : doubleDomain l v w) : (litGates C {v,w}).card ≤ 3 := by
  have data := of_decide_eq_true domain
  obtain ⟨hv,hw,vc,wc,off,_,_⟩ := data
  have inPin : w ∈ pin (pair 3 l) v := Finset.mem_filter.mpr ⟨hw,by
    refine ⟨?_,off⟩
    rintro rfl
    omega⟩
  have h := pair_live_bound C wf _ v w hv inPin 6 (double_floor l v w canonical domain) ev
  omega

end H4Pins


namespace H4Packing

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots

def low (A : Finset V) := Finset.univ.filter fun v : ↥A => (hood A v.val).card = 3

def sharedAt {A : Finset V} {S : Type*} (f : ↥A → S) (v : ↥A) : Prop :=
  ∃ x : ↥A, x ≠ v ∧ f x = f v

noncomputable def second {A : Finset V} {S : Type*} (f g : ↥A → S) (v : ↥A) : S := by
  classical
  exact if sharedAt f v then g v else f v

def primaryFiber {A : Finset V} {S : Type*} [DecidableEq S] (f : ↥A → S) (s : S) :=
  Finset.univ.filter fun v => f v = s

noncomputable def extraFiber {A : Finset V} {S : Type*} [DecidableEq S] (f g : ↥A → S) (s : S) :=
  (low A).filter fun v => second f g v = s

def cap {A : Finset V} {S : Type*} [DecidableEq S] (f g : ↥A → S) : Prop :=
  ∀ s, (primaryFiber f s).card + (extraFiber f g s).card ≤ 2

def preferred (C : AndCountCircuit 42) (A : Finset V) (v : ↥A) (s : Slot C) : Prop :=
  privateAt C A v s ∧ ((∃ t, privateAt C A v t ∧ pureAt C A v t) → pureAt C A v s)

theorem preferred_exists (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A))
    (few : ∀ v ∈ A, (readers C v).card < (hood A v).card) (v : ↥A) :
    ∃ s, preferred C A v s := by
  classical
  by_cases naked : ∃ t, privateAt C A v t ∧ pureAt C A v t
  · obtain ⟨s,pr,pu⟩ := naked
    exact ⟨s,pr,fun _ => pu⟩
  · obtain ⟨s,pr⟩ := private_exists C wf dis A ev v v.property (few _ v.property)
    exact ⟨s,pr,fun h => (naked h).elim⟩

theorem mate_color {C : AndCountCircuit 42} {A : Finset V} {f : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) {v x : ↥A} (ne : x ≠ v) (eq : f x = f v) :
    color v ≠ color x := by
  intro same
  exact ne (Subtype.ext ((pr v).1.2 x x.property (eq ▸ (pr x).1.1) same.symm))

theorem pure_unused {C : AndCountCircuit 42} {A : Finset V} {f g : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) (pu : ∀ v : ↥A, pureAt C A v (g v))
    (v : ↥A) (shared : sharedAt f v) (u : ↥A) : f u ≠ g v := by
  rintro eq
  obtain ⟨x,ne,fx⟩ := shared
  have uv : u = v := by
    apply Subtype.ext
    apply Eq.symm
    exact (pr u).1.2 v v.property (eq.symm ▸ (pu v).1)
      ((pu v).2 u u.property (eq ▸ (pr u).1.1)).symm
  subst u
  have naked : ∃ t, privateAt C A v t ∧ pureAt C A v t := ⟨g v,eq ▸ (pr v).1,pu v⟩
  have p := (pr v).2 naked
  exact mate_color pr ne fx ((p.2 x x.property (fx ▸ (pr x).1.1)).symm)

private theorem three_in {α : Type*} [LinearOrder α] (B : Finset α) (many : 2 < B.card) :
    ∃ a : Fin 3 → α, Function.Injective a ∧ ∀ i, a i ∈ B := by
  obtain ⟨T,sub,num⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
  exact ⟨T.orderEmbOfFin num,(T.orderEmbOfFin num).injective,fun i => sub (T.orderEmbOfFin_mem num i)⟩

theorem capacity_of_choices (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A))
    (few : ∀ v ∈ A, (readers C v).card < (hood A v).card) (joint : jointThree C A)
    (high : ∀ c : Bool, (A.filter fun y => color y = c ∧ (hood A y).card ≠ 3).card ≤ 2)
    (f g : ↥A → Slot C) (pr : ∀ v, preferred C A v (f v)) (pu : ∀ v : ↥A, pureAt C A v (g v)) :
    cap f g := by
  classical
  intro s
  let P := primaryFiber f s
  let E := extraFiber f g s
  change P.card + E.card ≤ 2
  have primary {v : ↥A} (hv : v ∈ P) : f v = s := (Finset.mem_filter.mp hv).2
  have secondAt {v : ↥A} (hv : v ∈ E) := (Finset.mem_filter.mp hv).2
  have lo {v : ↥A} (hv : v ∈ E) : (hood A v.val).card = 3 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  by_cases present : P.Nonempty
  · obtain ⟨v,hv⟩ := present
    have anyExtra {w : ↥A} (hw : w ∈ E) : f w = s ∧ ¬sharedAt f w := by
      have e := secondAt hw
      by_cases h : sharedAt f w
      · simp [second,h] at e
        exact (pure_unused pr pu w h v ((primary hv).trans e.symm)).elim
      · exact ⟨by simpa [second,h] using e,h⟩
    by_cases extra : E.Nonempty
    · obtain ⟨w,hw⟩ := extra
      obtain ⟨fw,unique⟩ := anyExtra hw
      have singleton {u : ↥A} (fu : f u = s) : u = w := by
        by_contra ne
        exact unique ⟨u,ne,fu.trans fw.symm⟩
      have p1 : P.card ≤ 1 := Finset.card_le_one.mpr
        (fun u hu z hz => (singleton (primary hu)).trans (singleton (primary hz)).symm)
      have e1 : E.card ≤ 1 := Finset.card_le_one.mpr
        (fun u hu z hz => (singleton (anyExtra hu).1).trans (singleton (anyExtra hz).1).symm)
      omega
    · have ee := Finset.not_nonempty_iff_eq_empty.mp extra
      rw [ee,Finset.card_empty,Nat.add_zero]
      let c : ↥P → Bool := fun u => color u.val.val
      have inj : Function.Injective c := by
        intro x y e
        apply Subtype.ext
        by_contra ne
        exact mate_color pr ne ((primary x.property).trans (primary y.property).symm) e.symm
      simpa using Fintype.card_le_of_injective c inj
  · have emp := Finset.not_nonempty_iff_eq_empty.mp present
    rw [emp,Finset.card_empty,Nat.zero_add]
    by_contra! many
    obtain ⟨a,ai,mem⟩ := three_in E many
    have share (i) : sharedAt f (a i) := by
      by_contra n
      have fe : f (a i) = s := by simpa [second,n] using secondAt (mem i)
      exact present ⟨a i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fe⟩⟩
    choose x xd xf using (fun i => share i)
    have gs (i) : g (a i) = s := by simpa [second,share i] using secondAt (mem i)
    have atS (i) : pureAt C A (a i) s := gs i ▸ pu (a i)
    have same (i j) : color (a i) = color (a j) := (atS j).2 _ (a i).property (atS i).1
    have fi : Function.Injective (fun i => f (a i)) := by
      intro i j eq
      by_contra ne
      exact mate_color pr (fun e => ne (ai e)) eq (same j i)
    have xi : Function.Injective x := fun i j e => fi ((xf i).symm.trans ((congrArg f e).trans (xf j)))
    apply no_three_low C wf dis A ev joint high (fun i => (a i).val) (fun i => (x i).val)
      (fun i => f (a i)) s (Subtype.val_injective.comp ai) (Subtype.val_injective.comp xi) fi
      (fun i => (a i).property) (fun i => (x i).property) (fun i => lo (mem i))
      (fun i => mate_color pr (xd i) (xf i))
      (fun i => ⟨(pr (a i)).1.1,xf i ▸ (pr (x i)).1.1⟩) atS
    intro i
    have bound := few (a i) (a i).property
    rw [lo (mem i)] at bound
    exact only_two C dis (a i) _ _ (fun eq => pure_unused pr pu _ (share i) _ (eq.trans (gs i).symm))
      (pr (a i)).1.1 (atS i).1 (by omega)

theorem total_le {C : AndCountCircuit 42} {A : Finset V} (f g : ↥A → Slot C) (h : cap f g) :
    A.card + (low A).card ≤ 4 * C.size := by
  classical
  have primary : ∑ s, (primaryFiber f s).card = A.card := by
    simp [primaryFiber,Finset.sum_card_fiberwise_eq_card_filter]
  have extra : ∑ s, (extraFiber f g s).card = (low A).card := by
    simp [extraFiber,Finset.sum_card_fiberwise_eq_card_filter]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun s _ => h s)
  rw [Finset.sum_add_distrib,primary,extra] at bound
  simpa [Slot,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound

private theorem geometric : ∀ l ∈ ({25,32} : Finset V), ∀ c : Bool,
    ((pair 3 l).filter fun y => color y = c ∧ (hood (pair 3 l) y).card ≠ 3).card ≤ 2 := by decide +kernel

theorem joint_from_pins (l : V) (canon : l = 25 ∨ l = 32) (C : AndCountCircuit 42)
    (wf : C.WellFormed) (size : C.size ≤ 9)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ pair 3 l)) : jointThree C (pair 3 l) := by
  intro v hv w hw diff off vd wd
  by_cases vp : v.val < 21
  · have wl : 21 ≤ w.val := by by_contra! h; exact diff (by simp [color,vp,h])
    exact H4Pins.joint_budget l canon C wf size ev v w (decide_eq_true ⟨hv,hw,vp,wl,off,vd,wd⟩)
  · have wp : w.val < 21 := by by_contra h; exact diff (by simp [color,vp,h])
    have wo : adjb w v = false := (show ∀ a b, adjb a b = adjb b a by decide +kernel) w v |>.trans off
    rw [Finset.pair_comm]
    exact H4Pins.joint_budget l canon C wf size ev w v (decide_eq_true ⟨hw,hv,wp,by omega,wo,wd,vd⟩)

theorem nine_choices (l : V) (canon : l = 25 ∨ l = 32) (C : AndCountCircuit 42)
    (wf : C.WellFormed) (size : C.size ≤ 9) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ pair 3 l)) :
    ∃ f g : ↥(pair 3 l) → Slot C, (∀ v, preferred C _ v (f v)) ∧
      (∀ v : ↥(pair 3 l), pureAt C (pair 3 l) v (g v)) ∧ cap f g := by
  let A := pair 3 l
  have few := H4Pins.reader_budget l canon C wf size ev
  choose f pr using preferred_exists C wf dis A ev few
  have pure (v : ↥A) : ∃ s, pureAt C A v s :=
    pure_exists C wf dis A ev v v.property (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (few v v.property)))
  choose g pu using pure
  refine ⟨f,g,pr,pu,capacity_of_choices C wf dis A ev few (joint_from_pins l canon C wf size ev) ?_ f g pr pu⟩
  apply geometric
  simpa using canon

theorem one_high_floor : Floor 10 (pair 3 25) := by
  intro C wf ev
  by_contra! small
  obtain ⟨D,size,dw,eq,dis⟩ : ∃ D : AndCountCircuit 42, D.size = C.size ∧ D.WellFormed ∧
      (∀ U, D.eval U = C.eval U) ∧ ∀ i, Disjoint (D.leftVars i) (D.rightVars i) := by
    obtain ⟨dw,eq,dis,_⟩ := clean_semantics C wf
    exact ⟨_,by rfl,dw,eq,dis⟩
  obtain ⟨f,g,_,_,h⟩ := nine_choices 25 (Or.inl rfl) D dw (by omega) dis (fun U => (eq U) ▸ ev U)
  have total := total_le f g h
  have counts : (pair 3 25).card = 20 ∧ (low (pair 3 25)).card = 18 := by decide +kernel
  omega

end H4Packing


namespace H4Tight

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots
open PEqualNP.Outside.L_meta_5060.H4Packing

private def flip {C : AndCountCircuit 42} (s : Slot C) : Slot C := (s.1,!s.2)

private theorem side_cases {C : AndCountCircuit 42} {s t : Slot C} (eq : t.1 = s.1) :
    t = s ∨ t = flip s := by
  rcases t with ⟨i,b⟩
  rcases s with ⟨j,c⟩
  change i = j at eq
  subst j
  cases b <;> cases c <;> simp [flip]

private theorem at_gate {C : AndCountCircuit 42}
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) {s t : Slot C} {v : V}
    (vs : v ∈ raw C s) (vt : v ∈ raw C t) (eq : s.1 = t.1) : s = t := by
  apply Prod.ext eq
  apply leftRight C dis v s.1 s.2 t.2 vs
  exact eq.symm ▸ vt

private theorem saturated {C : AndCountCircuit 42} {A : Finset V} (f g : ↥A → Slot C)
    (bound : cap f g) (eq : A.card + (low A).card = 4 * C.size) (s : Slot C) :
    (primaryFiber f s).card + (extraFiber f g s).card = 2 := by
  have same : ∑ t, ((primaryFiber f t).card + (extraFiber f g t).card) = ∑ _ : Slot C, 2 := by
    rw [Finset.sum_add_distrib]
    simpa [primaryFiber,extraFiber,Finset.sum_card_fiberwise_eq_card_filter,Slot,
      Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using eq
  exact (Finset.sum_eq_sum_iff_of_le (fun t _ => bound t)).mp same _ (Finset.mem_univ s)

private theorem high_is_shared {C : AndCountCircuit 42} {A : Finset V} {f g : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) (pu : ∀ v : ↥A, pureAt C A v (g v)) (h : ↥A)
    (high : (hood A h.val).card ≠ 3)
    (tight : ∀ s, (primaryFiber f s).card + (extraFiber f g s).card = 2) : sharedAt f h := by
  classical
  by_contra ns
  have primary {v : ↥A} (eq : f v = f h) : v = h := by
    by_contra ne
    exact ns ⟨v,ne,eq⟩
  have p1 : (primaryFiber f (f h)).card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    (primary (Finset.mem_filter.mp hx).2).trans (primary (Finset.mem_filter.mp hy).2).symm)
  have empty : extraFiber f g (f h) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨lowV,eq⟩ := Finset.mem_filter.mp hv
    by_cases sh : sharedAt f v
    · have gs : g v = f h := by simpa [second,sh] using eq
      exact pure_unused pr pu v sh h gs.symm
    · have fs : f v = f h := by simpa [second,sh] using eq
      obtain rfl := primary fs
      exact high (Finset.mem_filter.mp lowV).2
  have count := tight (f h)
  rw [empty,Finset.card_empty] at count
  omega

private theorem high_pure_pair {C : AndCountCircuit 42} {A : Finset V} {f g : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) (pu : ∀ v : ↥A, pureAt C A v (g v)) (h : ↥A)
    (hs : sharedAt f h) (tight : ∀ s, (primaryFiber f s).card + (extraFiber f g s).card = 2) :
    ∃ a b : ↥A, a ≠ b ∧
      ((hood A a.val).card = 3 ∧ sharedAt f a ∧ g a = g h) ∧
      ((hood A b.val).card = 3 ∧ sharedAt f b ∧ g b = g h) := by
  classical
  have empty : primaryFiber f (g h) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun v hv => pure_unused pr pu h hs v (Finset.mem_filter.mp hv).2
  have count := tight (g h)
  rw [empty,Finset.card_empty,Nat.zero_add] at count
  have info (v : ↥A) (hv : v ∈ extraFiber f g (g h)) :
      (hood A v.val).card = 3 ∧ sharedAt f v ∧ g v = g h := by
    obtain ⟨l,e⟩ := Finset.mem_filter.mp hv
    have sh : sharedAt f v := by
      by_contra ns
      exact pure_unused pr pu h hs v (by simpa [second,ns] using e)
    exact ⟨(Finset.mem_filter.mp l).2,sh,by simpa [second,sh] using e⟩
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < (extraFiber f g (g h)).card by omega)
  exact ⟨a,b,ne,info a ha,info b hb⟩

private theorem slot_pair {C : AndCountCircuit 42} {A : Finset V} {f : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) {v x : ↥A} (ne : x ≠ v) (eq : f x = f v)
    {z : V} (za : z ∈ A) (zs : z ∈ raw C (f v)) : z ∈ ({v.val,x.val} : Finset V) := by
  have diff := mate_color pr ne eq
  by_cases a : color z = color v
  · exact Finset.mem_insert.mpr (Or.inl ((pr v).1.2 z za zs a))
  · have b : color z = color x := by
      cases hz : color z <;> cases hv : color v <;> cases hx : color x <;> simp_all
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((pr x).1.2 z za (eq.symm ▸ zs) b)))

private theorem active_pair {C : AndCountCircuit 42} (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    {A : Finset V} {f g : ↥A → Slot C} (pr : ∀ v, preferred C A v (f v))
    (pu : ∀ v : ↥A, pureAt C A v (g v)) {v : ↥A} (sh : sharedAt f v)
    (few : (readers C v).card ≤ 2) : onlyTwo C v (f v) (g v) :=
  only_two C dis v _ _ (pure_unused pr pu v sh v) (pr v).1.1 (pu v).1 few

private theorem high_pivot (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (U : Finset V) (h b : V) (t s r : Slot C)
    (neg : C.eval U = false) (oh : h ∉ C.outVars) (ob : b ∉ C.outVars)
    (hp : C.eval (insert h U) = true) (bp : C.eval (insert b U) = true)
    (ht : h ∈ raw C t) (hr : h ∉ raw C r) (btwo : onlyTwo C b r t)
    (tOn : fires C U t.1 t.2) (sOn : fires C U s.1 s.2)
    (ts : t.1 ≠ s.1) (tr : t.1 ≠ r.1) (sr : s.1 ≠ r.1) (budget : (litGates C U).card ≤ 3) :
    h ∈ raw C (flip s) ∧ pivots C U r ∧ litGates C U = {t.1,s.1,r.1} := by
  classical
  obtain ⟨u,bu,bpiv⟩ := sensitive_pivot C wf dis U b ob neg bp
  have ur : u = r := (btwo u bu).resolve_right (fun eq => bpiv.1 (eq.symm ▸ tOn))
  subst u
  have lit (q : Slot C) (on : fires C U q.1 q.2) : q.1 ∈ litGates C U := by
    rcases q with ⟨i,k⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases k <;> first | exact Or.inl on | exact Or.inr on
  have sub : {t.1,s.1,r.1} ⊆ litGates C U :=
    Finset.insert_subset (lit t tOn) (Finset.insert_subset (lit s sOn)
      (Finset.singleton_subset_iff.mpr (pivot_is_live C U r bpiv)))
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ts,tr,sr] using budget)
  obtain ⟨u,hu,pu⟩ := sensitive_pivot C wf dis U h oh neg hp
  have mem := pivot_is_live C U u pu
  rw [← eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  refine ⟨?_,bpiv,eq.symm⟩
  rcases mem with a | a | a
  · exact (pu.1 ((at_gate dis hu ht a).symm ▸ tOn)).elim
  · rcases side_cases a with e | e
    · exact (pu.1 (e.symm ▸ sOn)).elim
    · exact e ▸ hu
  · exact (hr (pivot_gate_injective C U _ _ pu bpiv a ▸ hu)).elim

private abbrev Board := pair 3 32

private def mark {C : AndCountCircuit 42} (f g : ↥Board → Slot C) (h a x : ↥Board) : Prop :=
  (hood Board a).card = 3 ∧ g a = g h ∧ x ≠ a ∧ f x = f a

private def rowData {C : AndCountCircuit 42} (f g : ↥Board → Slot C) (h a b x : ↥Board) : Prop :=
  let U : Finset V := {a.val,x.val}
  (hood Board x).card = 3 ∧ adjb a x = false ∧ adjb b x = true ∧
    h.val ∈ raw C (flip (f a)) ∧ pivots C U (f b) ∧
    litGates C U = {(g h).1,(f a).1,(f b).1} ∧
    (g h).1 ≠ (f a).1 ∧ (g h).1 ≠ (f b).1 ∧ (f a).1 ≠ (f b).1

private theorem pair_negative (C : AndCountCircuit 42)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ Board)) {a x : V} (off : adjb a x = false) :
    C.eval {a,x} = false := by
  apply negative C Board _ ev
  intro u hu v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact mono_miss _ _ rfl | exact off | exact (symmetric _ _).trans off

private theorem no_high_edge : ∀ h ∈ Board, (hood Board h).card = 4 → ∀ x ∈ Board,
    adjb h x = true → (hood Board x).card = 3 := by decide +kernel

private theorem marked_row (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ Board))
    (few : ∀ v ∈ Board, (readers C v).card < (hood Board v).card) (joint : jointThree C Board)
    (f g : ↥Board → Slot C) (pr : ∀ v, preferred C Board v (f v))
    (pu : ∀ v : ↥Board, pureAt C Board v (g v))
    (h a b x y : ↥Board) (high : (hood Board h).card = 4)
    (ne : a ≠ b) (ma : mark f g h a x) (mb : mark f g h b y) : rowData f g h a b x := by
  obtain ⟨da,ga,xa,fx⟩ := ma
  obtain ⟨db,gb,yb,fy⟩ := mb
  have ha : h ≠ a := fun e => by rw [e,da] at high; contradiction
  have hb : h ≠ b := fun e => by rw [e,db] at high; contradiction
  have shA : sharedAt f a := ⟨x,xa,fx⟩
  have shB : sharedAt f b := ⟨y,yb,fy⟩
  have twoA := active_pair dis pr pu shA (by have := few a a.property; omega)
  have twoB := active_pair dis pr pu shB (by have := few b b.property; omega)
  rw [ga] at twoA
  rw [gb] at twoB
  have pureA : pureAt C Board a (g h) := ga ▸ pu a
  have pureB : pureAt C Board b (g h) := gb ▸ pu b
  have sa := (pu h).2 a a.property pureA.1
  have sb := (pu h).2 b b.property pureB.1
  have fa : f a ≠ f b := fun e => mate_color pr ne e (sb.trans sa.symm)
  have xy : x ≠ y := fun e => fa (fx.symm.trans ((congrArg f e).trans fy))
  have hx : adjb h x = true := companion_incidence C wf dis Board ev a h x _ _ a.property
    (fun e => ha (Subtype.ext e.symm)) (mate_color pr xa fx) (fx ▸ (pr x).1.1)
    (pu h).1 twoA (by omega)
  have bx : adjb b x = true := companion_incidence C wf dis Board ev a b x _ _ a.property
    (fun e => ne (Subtype.ext e)) (mate_color pr xa fx) (fx ▸ (pr x).1.1)
    pureB.1 twoA (by omega)
  have hy : adjb h y = true := companion_incidence C wf dis Board ev b h y _ _ b.property
    (fun e => hb (Subtype.ext e.symm)) (mate_color pr yb fy) (fy ▸ (pr y).1.1)
    (pu h).1 twoB (by omega)
  have ay : adjb a y = true := companion_incidence C wf dis Board ev b a y _ _ b.property
    (fun e => ne (Subtype.ext e.symm)) (mate_color pr yb fy) (fy ▸ (pr y).1.1)
    pureA.1 twoB (by omega)
  have dx := no_high_edge h h.property high x x.property hx
  have off : adjb a x = false := by
    apply Bool.eq_false_iff.mpr
    intro ax
    have bc := common_bound Board h a (fun e => ha (Subtype.ext e))
    have mem (v : ↥Board) (hv : adjb h v = true) (av : adjb a v = true) :
        v.val ∈ hood Board h ∩ hood Board a :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨v.property,hv⟩, Finset.mem_filter.mpr ⟨v.property,av⟩⟩
    exact xy (Subtype.ext (Finset.card_le_one.mp bc _ (mem x hx ax) _ (mem y hy ay)))
  have ts : (g h).1 ≠ (f a).1 := fun e => pure_unused pr pu a shA a ((at_gate dis pureA.1 (pr a).1.1 e).symm.trans ga.symm)
  have tr : (g h).1 ≠ (f b).1 := fun e => pure_unused pr pu b shB b ((at_gate dis pureB.1 (pr b).1.1 e).symm.trans gb.symm)
  have sr := private_gates_distinct C wf dis Board ev a b h (f a) (f b) (g h) fa
    (fun e => ha (Subtype.ext e.symm)) (fun e => hb (Subtype.ext e.symm))
    (sa.trans sb.symm) a.property b.property (by omega) (by omega) (pu h).1 twoA twoB
  let U : Finset V := {a.val,x.val}
  have pos (v : ↥Board) (vx : adjb v x = true) : C.eval (insert v.val U) = true :=
    yes_edge C Board U ev v x v.property (Finset.mem_filter.mpr ⟨x.property,vx⟩) (by simp [U])
  have notIn : h.val ∉ raw C (f b) := fun ht => hb (Subtype.ext ((pr b).1.2 h h.property ht sb.symm))
  have result := high_pivot C wf dis U h b (g h) (f a) (f b) (pair_negative C ev off)
    (no_output C Board ev _) (no_output C Board ev _) (pos h hx) (pos b bx) (pu h).1 notIn twoB
    (Or.inl ⟨a.val,pureA.1,by simp [U]⟩) (Or.inl ⟨a.val,(pr a).1.1,by simp [U]⟩) ts tr sr
    (joint a a.property x x.property (mate_color pr xa fx) off da dx)
  exact ⟨dx,off,bx,result.1,result.2.1,result.2.2,ts,tr,sr⟩

private theorem six_neighbors : ∀ a ∈ Board, ∀ x ∈ Board, color a ≠ color x →
    (hood Board a).card = 3 → (hood Board x).card = 3 → (hood Board a ∪ hood Board x).card = 6 := by
  decide +kernel

private theorem final_row (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ Board))
    (few : ∀ v ∈ Board, (readers C v).card < (hood Board v).card)
    (f g : ↥Board → Slot C) (pr : ∀ v, preferred C Board v (f v))
    (pu : ∀ v : ↥Board, pureAt C Board v (g v))
    (h a b x y : ↥Board) (hs : sharedAt f h) (ma : mark f g h a x) (mb : mark f g h b y)
    (row : rowData f g h a b x) (otherRow : rowData f g h b a y)
    (assigned : f h = flip (f a)) : False := by
  classical
  obtain ⟨da,ga,xa,fx⟩ := ma
  obtain ⟨db,gb,yb,fy⟩ := mb
  obtain ⟨dx,off,bx,hAcross,bPivot,live,_,_,sr⟩ := row
  have acrossB := otherRow.2.2.2.1
  obtain ⟨z,zh,fz⟩ := hs
  let U : Finset V := {a.val,x.val}
  have ta : a.val ∈ raw C (g h) := ga ▸ (pu a).1
  have tx : x.val ∉ raw C (flip (g h)) := by
    intro wrong
    let N := hood Board a ∪ hood Board x
    let D : Finset V := {h.val,z.val} ∪ {b.val,y.val}
    have cover : N ⊆ D := by
      intro v hv
      have ax : v ∈ Board ∧ C.eval (insert v U) = true := by
        rcases Finset.mem_union.mp hv with n | n
        · have m := Finset.mem_filter.mp n
          exact ⟨m.1,yes_edge C Board U ev v a m.1
            (Finset.mem_filter.mpr ⟨a.property,(symmetric _ _).trans m.2⟩) (by simp [U])⟩
        · have m := Finset.mem_filter.mp n
          exact ⟨m.1,yes_edge C Board U ev v x m.1
            (Finset.mem_filter.mpr ⟨x.property,(symmetric _ _).trans m.2⟩) (by simp [U])⟩
      obtain ⟨s,sv,piv⟩ := sensitive_pivot C wf dis U v (no_output C Board ev v) (pair_negative C ev off) ax.2
      have mem := pivot_is_live C U s piv
      rw [show litGates C U = _ from live,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with hit | hit | hit
      · rcases side_cases hit with e | e
        · exact (piv.1 (e.symm ▸ (Or.inl ⟨a.val,ta,by simp [U]⟩ : fires C U (g h).1 (g h).2))).elim
        · exact (piv.1 (e.symm ▸ (Or.inl ⟨x.val,wrong,by simp [U]⟩ :
            fires C U (flip (g h)).1 (flip (g h)).2))).elim
      · rcases side_cases hit with e | e
        · exact (piv.1 (e.symm ▸ (Or.inl ⟨a.val,(pr a).1.1,by simp [U]⟩ : fires C U (f a).1 (f a).2))).elim
        · exact Finset.mem_union_left _ (slot_pair pr zh fz ax.1 ((e.trans assigned.symm) ▸ sv))
      · have e := pivot_gate_injective C U s (f b) piv bPivot hit
        exact Finset.mem_union_right _ (slot_pair pr yb fy ax.1 (e ▸ sv))
    have lower := Finset.card_le_card cover
    have count := six_neighbors a a.property x x.property (mate_color pr xa fx) da dx
    have upper : D.card ≤ 4 := by
      have add := Finset.card_union_le ({h.val,z.val} : Finset V) {b.val,y.val}
      have p := Finset.card_insert_le h.val ({z.val} : Finset V)
      have q := Finset.card_insert_le b.val ({y.val} : Finset V)
      simp only [Finset.card_singleton] at p q
      dsimp only [D]
      omega
    change N.card = 6 at count
    omega
  have out : C.outVars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (no_output C Board ev)
  have yes : C.eval {b.val,x.val} = true := yes_edge C Board {x.val} ev b x b.property
    (Finset.mem_filter.mpr ⟨x.property,bx⟩) (by simp)
  obtain ⟨i,t,bi,xi⟩ := bare_birth C out dis b x yes
  let s : Slot C := (i,t)
  have bs : b.val ∈ raw C s := bi
  have xs : x.val ∈ raw C (flip s) := xi
  have twoB := active_pair dis pr pu (show sharedAt f b from ⟨y,yb,fy⟩)
    (by have := few b b.property; omega)
  have twoX := active_pair dis pr pu (show sharedAt f x from ⟨a,xa.symm,fx.symm⟩)
    (by have := few x x.property; omega)
  rcases twoB s bs with sb | sb
  · rw [sb] at xs
    rcases twoX _ xs with xf | gx
    · have eq := congrArg Prod.fst (xf.trans fx)
      exact sr eq.symm
    · have hraw : h.val ∈ raw C (g x) := gx ▸ acrossB
      have colorH := (pu x).2 h h.property hraw
      have colorA := (pu h).2 a a.property ta
      exact mate_color pr xa fx (colorA.trans colorH)
  · exact tx ((congrArg flip (sb.trans gb)) ▸ xs)

theorem two_high_floor : Floor 10 Board := by
  classical
  intro orig well sem
  by_contra! small
  obtain ⟨C,sz,wf,eq,dis⟩ : ∃ C : AndCountCircuit 42, C.size = orig.size ∧ C.WellFormed ∧
      (∀ U, C.eval U = orig.eval U) ∧ ∀ i, Disjoint (C.leftVars i) (C.rightVars i) := by
    obtain ⟨wf,eq,dis,_⟩ := clean_semantics orig well
    exact ⟨_,by rfl,wf,eq,dis⟩
  have ev (U) : C.eval U = true ↔ edgeOn (U ∩ Board) := (eq U) ▸ sem U
  have size : C.size ≤ 9 := by omega
  have few := H4Pins.reader_budget 32 (Or.inr rfl) C wf size ev
  have joint := joint_from_pins 32 (Or.inr rfl) C wf size ev
  obtain ⟨f,g,pr,pu,capC⟩ := nine_choices 32 (Or.inr rfl) C wf size dis ev
  have counts : Board.card = 20 ∧ (low Board).card = 16 := by decide +kernel
  have total := total_le f g capC
  change Board.card + (low Board).card ≤ 4*C.size at total
  have balance : Board.card + (low Board).card = 4*C.size := by
    rw [counts.1,counts.2] at total ⊢
    omega
  have tight := saturated f g capC balance
  let h : ↥Board := ⟨13,by decide +kernel⟩
  have high : (hood Board h).card = 4 := by decide +kernel
  have hs := high_is_shared pr pu h (by rw [high]; decide) tight
  obtain ⟨a,b,ab,⟨da,as',ga⟩,db,bs',gb⟩ := high_pure_pair pr pu h hs tight
  obtain ⟨x,xa,fx⟩ := as'
  obtain ⟨y,yb,fy⟩ := bs'
  have ma : mark f g h a x := ⟨da,ga,xa,fx⟩
  have mb : mark f g h b y := ⟨db,gb,yb,fy⟩
  have ra := marked_row C wf dis ev few joint f g pr pu h a b x y high ab ma mb
  have rb := marked_row C wf dis ev few joint f g pr pu h b a y x high ab.symm mb ma
  obtain ⟨_,_,_,ha,_,_,ts,tr,sr⟩ := ra
  have hb := rb.2.2.2.1
  let R : Finset (Fin C.size) := {(g h).1,(f a).1,(f b).1}
  have sub : R ⊆ readers C h :=
    Finset.insert_subset (readerMem C _ (pu h).1) (Finset.insert_subset (readerMem C (flip (f a)) ha)
      (Finset.singleton_subset_iff.mpr (readerMem C (flip (f b)) hb)))
  have card : R.card = 3 := by simp [R,ts,tr,sr]
  have limit := few h h.property
  change (readers C h.val).card < (hood Board h.val).card at limit
  rw [high] at limit
  have allReaders := Finset.eq_of_subset_of_card_le sub (by rw [card]; omega)
  have actual := readerMem C (f h) (pr h).1.1
  rw [← allReaders] at actual
  simp only [R,Finset.mem_insert,Finset.mem_singleton] at actual
  rcases actual with same | same | same
  · exact pure_unused pr pu h hs h (at_gate dis (pr h).1.1 (pu h).1 same)
  · exact final_row C wf dis ev few f g pr pu h a b x y hs ma mb
      (marked_row C wf dis ev few joint f g pr pu h a b x y high ab ma mb) rb
      (at_gate dis (pr h).1.1 ha same)
  · exact final_row C wf dis ev few f g pr pu h b a y x hs mb ma rb
      (marked_row C wf dis ev few joint f g pr pu h a b x y high ab ma mb)
      (at_gate dis (pr h).1.1 hb same)

end H4Tight


namespace Fanout

theorem shortage_bound {V S L : Type*} [DecidableEq V] [DecidableEq S] [DecidableEq L]
    (low : Finset V) (removed : Finset S) (stars : V → Finset L)
    (sources : V → Finset S) (dest : S → Finset L)
    (cover : ∀ x ∈ low, stars x ⊆ (sources x).biUnion dest)
    (inside : ∀ x ∈ low, ∀ s ∈ sources x, dest s ⊆ stars x)
    (outer : ∀ s, s ∉ removed → (dest s).card ≤ 1)
    (codegree : ∀ x ∈ low, ∀ y ∈ low, x ≠ y → (stars x ∩ stars y).card ≤ 1)
    (short : ∀ x ∈ low, (sources x).card < (stars x).card) :
    low.card ≤ removed.card := by
  classical
  have exists_source (x : V) (hx : x ∈ low) : ∃ s ∈ sources x, 1 < (dest s).card := by
    by_contra! h
    have hc := Finset.card_biUnion_le_card_mul (sources x) dest 1 h
    have hle := (Finset.card_le_card (cover x hx)).trans hc
    have hlt := short x hx
    omega
  choose charge hsrc hmany using exists_source
  let counts := fun x : {v // v ∈ low} => charge x.1 x.2
  have within (x : {v // v ∈ low}) : counts x ∈ removed := by
    by_contra h
    exact (Nat.not_lt_of_ge (outer _ h)) (hmany x.1 x.2)
  let f : {v // v ∈ low} → {s // s ∈ removed} := fun x => ⟨counts x, within x⟩
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have eq : counts x = counts y := congrArg Subtype.val he
    have sx := inside x.1 x.2 _ (hsrc x.1 x.2)
    have sy := inside y.1 y.2 _ (hsrc y.1 y.2)
    have sub : dest (counts x) ⊆ stars x.1 ∩ stars y.1 := by
      intro w hw
      have hyw : w ∈ dest (counts y) := eq ▸ hw
      exact Finset.mem_inter.mpr ⟨sx hw, sy hyw⟩
    have hle := (Finset.card_le_card sub).trans (codegree x.1 x.2 y.1 y.2 hne)
    exact (Nat.not_lt_of_ge hle) (hmany x.1 x.2)
  simpa using Fintype.card_le_of_injective f inj

open PEqualNP.AndCount

open PEqualNP.Outside.L_meta_5060.Anchor

variable {n : ℕ}

private def via (C : AndCountCircuit n) (T : Finset (Fin C.size))
    (side : Fin C.size → Bool) (i j : Fin C.size) : Prop :=
  j ∈ refs C i (side i) ∧ j ∈ T

theorem pin_trace_shortage (C : AndCountCircuit n) (wf : C.WellFormed) (p : Fin n)
    (T : Finset (Fin C.size)) (side : Fin C.size → Bool)
    (pinned : ∀ i ∈ T, p ∈ vars C i (!(side i)))
    (clear : ∀ i, p ∉ vars C i (side i))
    (low : Finset (Fin n)) (stars : Fin n → Finset (Fin C.size))
    (separate : ∀ x ∈ low, Disjoint T (stars x))
    (leaf : ∀ x ∈ low, ∀ i ∈ stars x,
      fires C {p,x} i (side i) ∧ C.gateVal {p,x} i = false)
    (budget : ∀ x ∈ low, (litGates C {p,x}).card ≤ T.card + (stars x).card)
    (codegree : ∀ x ∈ low, ∀ y ∈ low, x ≠ y → (stars x ∩ stars y).card ≤ 1)
    (short : ∀ x ∈ low,
      (Finset.univ.filter fun i => x ∈ C.leftVars i ∨ x ∈ C.rightVars i).card < (stars x).card) :
    low.card ≤ T.card := by
  classical
  let source := fun x : Fin n => Finset.univ.filter fun i => x ∈ vars C i (side i)
  let dest := fun s => Finset.univ.filter fun i =>
    i ∉ T ∧ Relation.ReflTransGen (via C T side) i s
  have pinOn (x : Fin n) (i : Fin C.size) (hi : i ∈ T) : fires C {p,x} i (!(side i)) :=
    Or.inl ⟨p, pinned i hi, Finset.mem_insert_self _ _⟩
  have live_of {U i b} (h : fires C U i b) : i ∈ litGates C U := by
    apply Finset.mem_filter.mpr
    cases b with
    | true => exact ⟨Finset.mem_univ _, Or.inl h⟩
    | false => exact ⟨Finset.mem_univ _, Or.inr h⟩
  have exact_live (x : Fin n) (hx : x ∈ low) : T ∪ stars x = litGates C {p,x} := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact live_of (pinOn x i h)
      · exact live_of (leaf x hx i h).1
    · rw [Finset.card_union_of_disjoint (separate x hx)]
      exact budget x hx
  have findStar (x : Fin n) (hx : x ∈ low) (i : Fin C.size) (outside : i ∉ T)
      (lit : fires C {p,x} i (side i)) : i ∈ stars x := by
    have h := live_of lit
    rw [← exact_live x hx] at h
    exact (Finset.mem_union.mp h).resolve_left outside
  have previous (x : Fin n) (hx : x ∈ low) (j : Fin C.size)
      (yes : C.gateVal {p,x} j = true) : j ∈ T := by
    by_contra out
    have lit := ((gate_sides C wf {p,x} j (side j)).mp yes).1
    have no := (leaf x hx j (findStar x hx j out lit)).2
    rw [no] at yes
    contradiction
  have trace (x : Fin n) (hx : x ∈ low) (i : Fin C.size) :
      fires C {p,x} i (side i) →
      ∃ s ∈ source x, Relation.ReflTransGen (via C T side) i s := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      rintro (⟨v, hv, hu⟩ | ⟨j, hj, on⟩)
      · rcases Finset.mem_insert.mp hu with e | e
        · exact (clear i (e ▸ hv)).elim
        · have eq := Finset.mem_singleton.mp e
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hv⟩, .refl⟩
      · have step := ih j (refs_lt C wf i (side i) j hj)
          (((gate_sides C wf {p,x} j (side j)).mp on).1)
        obtain ⟨s, hs, path⟩ := step
        exact ⟨s, hs, path.head ⟨hj, previous x hx j on⟩⟩
  have forward (x : Fin n) {i s : Fin C.size} (path : Relation.ReflTransGen (via C T side) i s)
      (hs : fires C {p,x} s (side s)) : fires C {p,x} i (side i) := by
    induction path with
    | refl => exact hs
    | tail pre edge ih =>
      exact ih (Or.inr ⟨_, edge.1, (gate_sides C wf _ _ _).mpr ⟨hs, pinOn x _ edge.2⟩⟩)
  apply shortage_bound low T stars source dest
  · intro x hx i hi
    obtain ⟨s, hs, path⟩ := trace x hx i (leaf x hx i hi).1
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp (separate x hx) h hi, path⟩⟩
  · intro x hx s hs i hi
    obtain ⟨out, path⟩ := (Finset.mem_filter.mp hi).2
    apply findStar x hx i out
    exact forward x path (Or.inl ⟨x, (Finset.mem_filter.mp hs).2, by simp⟩)
  · intro s out
    apply Finset.card_le_one.mpr
    have sole (i : Fin C.size) (hi : i ∈ dest s) : i = s := by
      have path := (Finset.mem_filter.mp hi).2.2
      cases path with
      | refl => rfl
      | tail _ edge => exact (out edge.2).elim
    exact fun i hi j hj => (sole i hi).trans (sole j hj).symm
  · exact codegree
  · intro x hx
    apply lt_of_le_of_lt (Finset.card_le_card _) (short x hx)
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases b : side i <;> simp [vars, b] at h
    · exact Or.inr h
    · exact Or.inl h

private def incident (p l : Fin 21) : Bool :=
  ((l.val + 21 - p.val) % 21) ∈ [0, 5, 7, 17, 20]

private def retained (point : Bool) : Finset (Fin 21) :=
  if point then Finset.univ.filter fun x => x ≠ 0 ∧ incident x 1 = false
  else Finset.univ.filter fun x => x ≠ 1 ∧ incident 0 x = false

private def hood (point : Bool) (v : Fin 21) : Finset (Fin 21) :=
  (retained (!point)).filter fun w => if point then incident v w else incident w v

private def regular (point : Bool) (p l : Fin 21) : Finset (Fin 21) :=
  ((retained point).erase p) \ hood (!point) l

private theorem pencil_size : ∀ side : Bool, ∀ x ∈ retained side, (hood side x).card = 4 := by
  decide +kernel

private theorem small_inter : ∀ side : Bool, ∀ x ∈ retained side, ∀ y ∈ retained side,
    x ≠ y → (hood side x ∩ hood side y).card ≤ 1 := by
  decide +kernel

private theorem regular_count : ∀ side : Bool, ∀ p ∈ retained side, ∀ l ∈ retained (!side),
    p ∉ hood (!side) l → (regular side p l).card = 10 := by
  decide +kernel

theorem no_saturated_anchor {S : Type*} [DecidableEq S] (side : Bool) (p l : Fin 21)
    (hp : p ∈ retained side) (hl : l ∈ retained (!side)) (off : p ∉ hood (!side) l)
    (removed : Finset S) (limit : removed.card ≤ 2) (sources : Fin 21 → Finset S)
    (dest : S → Finset (Fin 21))
    (few : ∀ x ∈ regular side p l, (sources x).card ≤ 2)
    (cover : ∀ x ∈ regular side p l, hood side x \ hood side p ⊆ (sources x).biUnion dest)
    (inside : ∀ x ∈ regular side p l, ∀ s ∈ sources x, dest s ⊆ hood side x \ hood side p)
    (outside : ∀ s, s ∉ removed → (dest s).card ≤ 1) : False := by
  have retained_x (x : Fin 21) (hx : x ∈ regular side p l) : x ∈ retained side :=
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
  have short (x : Fin 21) (hx : x ∈ regular side p l) :
      (sources x).card < (hood side x \ hood side p).card := by
    have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
    have hc := Finset.card_sdiff_add_card_inter (hood side x) (hood side p)
    have h1 := small_inter side x (retained_x x hx) p hp hne
    have h4 := pencil_size side x (retained_x x hx)
    have h2 := few x hx
    omega
  have bd := shortage_bound (regular side p l) removed (fun x => hood side x \ hood side p)
    sources dest cover inside outside (by
      intro x hx y hy ne
      apply le_trans (Finset.card_le_card _) (small_inter side x (retained_x x hx) y (retained_x y hy) ne)
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩) short
  rw [regular_count side p hp l hl off] at bd
  omega

def activeAfter (p : Fin 42) : Finset (Fin 42) :=
  Finset.univ.filter fun x => inner x && decide (x ≠ p) && !(adjb p x)

private def targetStars (p x : Fin 42) := (centersAfter p).filter fun w => x ∈ leavesAfter p w

def need (p x : Fin 42) :=
  ((centersAfter p).filter fun w => x ∈ leavesAfter p w ∨ w = x).card

def regularAfter (p l : Fin 42) : Finset (Fin 42) :=
  (activeAfter p).filter fun x => (x.val < 21 ↔ p.val < 21) ∧ adjb x l = false

private theorem center_cap : ∀ p, inner p = true → ∀ w ∈ centersAfter p, need p w = 1 := by
  decide +kernel

private theorem star_edges : ∀ p, ∀ w ∈ centersAfter p, ∀ x ∈ leavesAfter p w,
    x ≠ w ∧ adjb x w = true ∧ adjb w x = true := by decide +kernel

private theorem regular_degrees : ∀ p x, inner p = true → x ∈ activeAfter p →
    (x.val < 21 ↔ p.val < 21) →
    2 < (targetStars p x).card ∧ need p x = (targetStars p x).card := by decide +kernel

private theorem ten_regular : ∀ p l, inner p = true → inner l = true →
    ((p.val < 21) ≠ (l.val < 21)) → adjb p l = false → (regularAfter p l).card = 10 := by
  decide +kernel

private theorem inter_stars : ∀ p x y, x ≠ y →
    (targetStars p x ∩ targetStars p y).card ≤ 1 := by decide +kernel

def starAt (C : AndCountCircuit 42) (p : Fin 42) (i : Fin C.size) : Prop :=
  ∃ w ∈ centersAfter p, ∃ b : Bool, ∀ x ∈ activeAfter p,
    (x ∈ vars C i b → x = w) ∧ (x ∈ vars C i (!b) → x ∈ leavesAfter p w)

set_option maxHeartbeats 1000000 in
theorem saturated_geometry (C : AndCountCircuit 42) (wf : C.WellFormed)
    (p : Fin 42) (R W : Finset (Fin 42)) (L : Fin 42 → Finset (Fin 42))
    (k : Nat) (size : C.size = k + W.card) (S : Finset (Fin 42))
    (shape : ∀ x ∈ S, x ∈ R ∧ (W.filter fun w => x ∈ L w ∨ w = x).card = (W.filter fun w => x ∈ L w).card)
    (more : ∀ w ∈ W, 1 < (L w).card)
    (distinguish : ∀ w ∈ W, ∀ x : Fin 42, x ≠ w → ∃ y ∈ L w, adjb x y = false)
    (edges : ∀ w ∈ W, ∀ x ∈ L w, x ≠ w ∧ adjb x w = true ∧ adjb w x = true)
    (centerCount : ∀ w ∈ W, (W.filter fun z => w ∈ L z ∨ z = w).card = 1)
    (inter : ∀ x y : Fin 42, x ≠ y → ((W.filter fun w => x ∈ L w) ∩ (W.filter fun w => y ∈ L w)).card ≤ 1)
    (dis : ∀ j, Disjoint (C.leftVars j) (C.rightVars j))
    (zero : ∀ j, C.gateVal {p} j = false)
    (ordinary : ∀ U : Finset (Fin 42), C.eval ({p} ∪ (U ∩ R)) = true ↔ ∃ w ∈ W, ∃ x ∈ L w, w ∈ U ∧ x ∈ U)
    (few : ∀ x ∈ S, (readers C x).card < (W.filter fun w => x ∈ L w).card)
    (budget : ∀ x ∈ R, (litGates C {p,x}).card ≤ k + (W.filter fun w => x ∈ L w ∨ w = x).card)
    (reads : (readers C p).card = k) : S.card ≤ k ∧ ∀ i ∉ readers C p,
      ∃ w ∈ W, ∃ b : Bool, ∀ x ∈ R, (x ∈ vars C i b → x = w) ∧ (x ∈ vars C i (!b) → x ∈ L w) := by
  classical
  let T := litGates C {p}
  have Tread : T = readers C p := by
    ext i
    have bare (b : Bool) : fires C {p} i b ↔ p ∈ vars C i b := by
      constructor
      · rintro (⟨x,h,hp'⟩ | ⟨j,_,h⟩)
        · exact (Finset.mem_singleton.mp hp') ▸ h
        · rw [zero j] at h
          contradiction
      · exact fun h => Or.inl ⟨p,h,by simp⟩
    simp only [T, litGates,readers,Finset.mem_filter,Finset.mem_univ,true_and,bare]
    rfl
  have tsize : T.card = k := Tread ▸ reads
  have base : C.eval {p} = false := by
    have e := ordinary ∅
    simpa using e
  obtain ⟨D,f,dw,ds,mon,ran,eval,dd,_,out,raw⟩ :=
    normalized_restriction C wf {p} (R) base
  have dsize : D.size = W.card := by change D.size + T.card = C.size at ds; omega
  have output : D.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    obtain ⟨w,hw,x,hx,h1,h2⟩ := (ordinary {v}).mp ((out v).mp h)
    exact (edges w hw x hx).1 ((Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h1).symm)
  have pos (w) (hw : w ∈ W) (x) (hx : x ∈ L w) (U)
      (h1 : w ∈ U) (h2 : x ∈ U) : D.eval U = true := by
    rw [eval]
    exact (ordinary U).mpr ⟨w,hw,x,hx,h1,h2⟩
  have neg (x y) (no : adjb x y = false) : D.eval {x,y} = false := by
    cases h : D.eval {x,y} with
    | false => rfl
    | true =>
      rw [eval] at h
      obtain ⟨w,hw,v,hv,hwxy,hvxy⟩ := (ordinary _).mp h
      have geo := edges w hw v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hwxy hvxy
      rcases hwxy with rfl | rfl <;> rcases hvxy with rfl | rfl <;> simp_all
  have outside (j) : f j ∉ T := (ran _).mpr ⟨j,rfl⟩
  have observed (x i b) (h : x ∈ vars D i b) : x ∈ R ∧
      fires C {p,x} (f i) b ∧ C.gateVal {p,x} (f i) = false := by
    have h' := (raw i b x).mp h
    by_cases a : x ∈ R
    · exact ⟨a,by simpa [Finset.singleton_inter_of_mem a] using h'⟩
    · have fire : fires C {p} (f i) b := by simpa [Finset.singleton_inter_of_notMem a] using h'.1
      exfalso
      apply outside i
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by cases b <;> simp_all⟩
  let visible (v : Fin 42) := (readers D v).image f
  have inside (v) : ∀ j ∈ visible v, j ∈ litGates C {p,v} ∧ j ∉ T := by
    intro j h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,outside _⟩
    rcases (Finset.mem_filter.mp hj).2 with a | a
    · exact Or.inl (observed v j true a).2.1
    · exact Or.inr (observed v j false a).2.1
  have incl (v) : T ∪ visible v ⊆ litGates C {p,v} := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · rw [Tread] at h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp h).2 with h | h
      · exact Or.inl (Or.inl ⟨p,h,by simp⟩)
      · exact Or.inr (Or.inl ⟨p,h,by simp⟩)
    · exact (inside v j h).1
  have measured (v) : (T ∪ visible v).card = k + (readers D v).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hT hS => (inside _ _ hS).2 hT),
      tsize]
    change k + ((readers D v).image f).card = _
    rw [Finset.card_image_of_injective _ mon.injective]
  have cap (v) : (readers D v).card ≤ (W.filter fun z => v ∈ L z ∨ z = v).card := by
    by_cases active : v ∈ R
    · have count := (Finset.card_le_card (incl v)).trans (budget v active)
      rw [measured] at count
      omega
    · have empty : readers D v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k h
        rcases (Finset.mem_filter.mp h).2 with h | h
        · exact active (observed v k true h).1
        · exact active (observed v k false h).1
      simp [empty]
  obtain ⟨g,b,exactSlots⟩ := raw_stars_of_geometry W L more distinguish
    (fun w hw bad => (edges w hw w bad).1 rfl) D output dd dsize pos neg
    (fun w hw => (cap w).trans (le_of_eq (centerCount w hw))) cap
  let gate := fun w : ↥(W) => f (g w)
  have inj : Function.Injective gate := mon.injective.comp g.injective
  let sel := fun i => if h : ∃ w, gate w = i then !(b h.choose) else decide (p ∈ C.rightVars i)
  have pick (w : ↥(W)) : sel (gate w) = !(b w) := by
    have h : ∃ u, gate u = gate w := ⟨w,rfl⟩
    simp only [sel,dite_eq_left h,inj h.choose_spec]
  let near := fun x => Finset.univ.filter fun w : ↥(W) => x ∈ L w.val
  let stars := fun x => (near x).image gate
  have project (x) : (near x).image Subtype.val = (W.filter fun w => x ∈ L w) := by
    ext w
    simp [near,and_comm]
  have count (x) : (stars x).card = ((W.filter fun w => x ∈ L w)).card := by
    rw [← project,Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_image_of_injective _ inj
  have split (i) (h : i ∈ T) :
      p ∈ vars C i (!(sel i)) ∧ p ∉ vars C i (sel i) := by
    have none : ¬ ∃ w, gate w = i := by
      rintro ⟨w,rfl⟩
      exact outside (g w) h
    rw [Tread] at h
    have lr := (Finset.mem_filter.mp h).2
    have which : sel i = decide (p ∈ C.rightVars i) := by dsimp only [sel]; rw [dite_eq_right none]
    rw [which]
    by_cases right : p ∈ C.rightVars i
    · exact ⟨by simp [right,vars],by simpa only [right,decide_true,vars,ite_true] using
        (fun hl => Finset.disjoint_left.mp (dis i) hl right : p ∉ C.leftVars i)⟩
    · have left := lr.resolve_right right
      simp [right,left,vars]
  have charge := pin_trace_shortage C wf p T sel (fun i hi => (split i hi).1) (by
    intro i
    by_cases h : i ∈ T
    · exact (split i h).2
    · rw [Tread] at h
      have both : p ∉ C.leftVars i ∧ p ∉ C.rightVars i := by simpa [readers] using h
      cases sel i <;> simp [vars,both]) S stars (by
    intro x hx
    apply Finset.disjoint_left.mpr
    rintro i hi hs
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
    exact outside (g w) hi) (by
    intro x hx i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    have slot : x ∈ vars D (g w) (!(b w)) := (exactSlots w).2.symm ▸ (Finset.mem_filter.mp hw).2
    rw [pick]
    exact (observed x (g w) (!(b w)) slot).2) (by
    intro x hx
    obtain ⟨act,col⟩ := shape x hx
    rw [tsize,count,← col]
    exact budget x act) (by
    intro x hx y hy ne
    have h := inter x y ne
    rw [← project, ← project, ← Finset.image_inter _ _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective] at h
    simpa [stars,← Finset.image_inter _ _ inj,Finset.card_image_of_injective _ inj] using h) (by
    intro x hx
    rw [count]
    obtain ⟨act,col⟩ := shape x hx
    exact few x hx)
  refine ⟨tsize ▸ charge,?_⟩
  intro i free
  obtain ⟨j,rfl⟩ := (ran i).mp (show i ∉ T by rwa [Tread])
  obtain ⟨w,rfl⟩ := g.surjective j
  refine ⟨w.val,w.property,b w,?_⟩
  intro x hx
  let labels := (W).filter fun z => x ∈ L z ∨ z = x
  have freq : (W.filter fun z => x ∈ L z ∨ z = x).card ≤ (readers D x).card := by
    let labelGate (u : ↥labels) := g ⟨u.val,(Finset.mem_filter.mp u.property).1⟩
    have injLabel : Function.Injective labelGate := by
      intro u v h
      exact Subtype.ext (congrArg (fun z : ↥(W) => z.val) (g.injective h))
    have sub : Finset.univ.image labelGate ⊆ readers D x := by
      intro y hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
      let z : ↥(W) := ⟨u.val,(Finset.mem_filter.mp u.property).1⟩
      have side (t : Bool) (h : x ∈ vars D (g z) t) : labelGate u ∈ readers D x := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        cases t <;> first | exact Or.inr h | exact Or.inl h
      rcases (Finset.mem_filter.mp u.property).2 with leaf | center
      · exact side (!(b z)) ((exactSlots z).2.symm ▸ leaf)
      · exact side (b z) ((exactSlots z).1.symm ▸ Finset.mem_singleton.mpr center.symm)
    change labels.card ≤ (readers D x).card
    simpa only [Finset.card_image_of_injective _ injLabel,Finset.card_univ,Fintype.card_coe]
      using Finset.card_le_card sub
  have full : T ∪ visible x = litGates C {p,x} := by
    apply Finset.eq_of_subset_of_card_le (incl x)
    rw [measured]
    exact (budget _ hx).trans (Nat.add_le_add_left freq _)
  have transfer (t : Bool) (h : x ∈ vars C (f (g w)) t) : x ∈ vars D (g w) t := by
    have hit : fires C {p,x} (f (g w)) t := Or.inl ⟨x,h,by simp⟩
    have lit : f (g w) ∈ litGates C {p,x} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      cases t <;> first | exact Or.inr hit | exact Or.inl hit
    rw [← full] at lit
    obtain ⟨u,read,eq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp lit).resolve_left (outside _))
    obtain rfl := mon.injective eq
    have no : C.gateVal {p,x} (f (g w)) = false := by
      rcases (Finset.mem_filter.mp read).2 with l | r
      · exact (observed x (g w) true l).2.2
      · exact (observed x (g w) false r).2.2
    apply (raw (g w) t x).mpr
    simpa [Finset.singleton_inter_of_mem hx] using And.intro hit no
  exact ⟨fun h => Finset.mem_singleton.mp ((exactSlots w).1 ▸ transfer (b w) h),
    fun h => (exactSlots w).2 ▸ transfer (!(b w)) h⟩

theorem saturated_shortage (C : AndCountCircuit 42) (wf : C.WellFormed) (k : Nat) (size : C.size = k+11)
    (p : Fin 42) (hp : inner p = true) (S : Finset (Fin 42))
    (shape : ∀ x ∈ S, x ∈ activeAfter p ∧ (x.val < 21 ↔ p.val < 21))
    (dis : ∀ j, Disjoint (C.leftVars j) (C.rightVars j))
    (zero : ∀ j, C.gateVal {p} j = false)
    (ordinary : ∀ U : Finset (Fin 42), C.eval ({p} ∪ (U ∩ activeAfter p)) = true ↔
      ∃ w ∈ centersAfter p, ∃ x ∈ leavesAfter p w, w ∈ U ∧ x ∈ U)
    (few : ∀ x ∈ S, (readers C x).card < (targetStars p x).card)
    (budget : ∀ x ∈ activeAfter p, (litGates C {p,x}).card ≤ k + need p x)
    (reads : (readers C p).card = k) : S.card ≤ k ∧ ∀ i ∉ readers C p, starAt C p i := by
  apply saturated_geometry C wf p (activeAfter p) (centersAfter p) (leavesAfter p) k
    (by simpa [eleven_centers p hp] using size) S
    (fun x hx => ⟨(shape x hx).1,(regular_degrees p x hp (shape x hx).1 (shape x hx).2).2⟩)
    (many_leaves p hp) (distinguish_leaves p hp) (star_edges p) (center_cap p hp) (inter_stars p)
    dis zero ordinary few budget reads

theorem no_two_reader_anchor (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 13)
    (p l : Fin 42) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ j, Disjoint (C.leftVars j) (C.rightVars j))
    (zero : ∀ j, C.gateVal {p} j = false)
    (ordinary : ∀ U : Finset (Fin 42), C.eval ({p} ∪ (U ∩ activeAfter p)) = true ↔
      ∃ w ∈ centersAfter p, ∃ x ∈ leavesAfter p w, w ∈ U ∧ x ∈ U)
    (few : ∀ x ∈ regularAfter p l, (readers C x).card ≤ 2)
    (budget : ∀ x ∈ activeAfter p, (litGates C {p,x}).card ≤ 2 + need p x) :
    (readers C p).card ≠ 2 := by
  classical
  intro two
  have charge := saturated_shortage C wf 2 size p hp (regularAfter p l)
    (fun x hx => ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩)
    dis zero ordinary (fun x hx => (few x hx).trans_lt (regular_degrees p x hp
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.1).1) budget two
  have sc := charge.1
  rw [ten_regular p l hp hl opp off] at sc
  omega

def edgeOn (U : Finset (Fin 42)) : Prop := ∃ v ∈ U, ∃ w ∈ U, adjb v w = true

private def pairMask (a v : Fin 42) := (activeAfter a).filter fun z => z ≠ v ∧ adjb v z = false

private def ordinaryFloor (k : ℕ) (A : Finset (Fin 42)) : Prop :=
  ∀ D : AndCountCircuit 42, D.WellFormed →
    (∀ U, D.eval U = true ↔ edgeOn (U ∩ A)) → k ≤ D.size

private theorem sym_adj : ∀ a b, adjb a b = adjb b a := by decide +kernel
private theorem irr_adj : ∀ a, adjb a a = false := by decide +kernel

private theorem active_info (a x : Fin 42) (hx : x ∈ activeAfter a) :
    inner x = true ∧ x ≠ a ∧ adjb a x = false := by simpa [activeAfter,and_assoc] using hx

theorem edge_pin_iff (P A U : Finset (Fin 42)) (indep : ¬edgeOn P)
    (apart : ∀ a ∈ P, ∀ x ∈ A, adjb a x = false) :
    edgeOn (P ∪ (U ∩ A)) ↔ edgeOn (U ∩ A) := by
  constructor
  · rintro ⟨v,hv,w,hw,e⟩
    rcases Finset.mem_union.mp hv with p | v'
    · rcases Finset.mem_union.mp hw with q | w'
      · exact (indep ⟨v,p,w,q,e⟩).elim
      · rw [apart v p w (Finset.mem_inter.mp w').2] at e
        contradiction
    · rcases Finset.mem_union.mp hw with q | w'
      · rw [sym_adj v w,apart w q v (Finset.mem_inter.mp v').2] at e
        contradiction
      · exact ⟨v,v',w,w',e⟩
  · rintro ⟨v,hv,w,hw,e⟩
    exact ⟨v,Finset.mem_union_right _ hv,w,Finset.mem_union_right _ hw,e⟩

private theorem active_star_facts : ∀ a, inner a = true →
    (∀ w ∈ centersAfter a, w ∈ activeAfter a ∧ ∀ x ∈ leavesAfter a w, x ∈ activeAfter a) ∧
    (∀ x ∈ activeAfter a, ∀ y ∈ activeAfter a, adjb x y = true →
      (x ∈ centersAfter a ∧ y ∈ leavesAfter a x) ∨
      (y ∈ centersAfter a ∧ x ∈ leavesAfter a y)) := by
  have colors : ∀ x y : Fin 42, adjb x y = true → (x.val < 21) ≠ (y.val < 21) := by
    decide +kernel
  intro a _
  simp only [centersAfter, activeAfter, leavesAfter, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro w hw
    obtain ⟨⟨wi, aw⟩, diff⟩ := hw
    refine ⟨⟨⟨wi, fun eq => diff (eq ▸ rfl)⟩, aw⟩, ?_⟩
    intro x hx
    obtain ⟨⟨xi, ne⟩, wx⟩ := hx
    refine ⟨⟨xi,ne⟩, ?_⟩
    cases h : adjb a x with
    | false => rfl
    | true =>
      have c := colors w x wx
      have d := colors a x h
      by_cases w.val < 21 <;> by_cases x.val < 21 <;> by_cases a.val < 21 <;> simp_all
  · intro x hx y hy edge
    have c := colors x y edge
    have back := (sym_adj y x).trans edge
    by_cases x.val < 21 <;> by_cases y.val < 21 <;> by_cases a.val < 21 <;> simp_all

private theorem edge_stars (p : Fin 42) (hp : inner p = true) (U : Finset (Fin 42)) :
    edgeOn (U ∩ activeAfter p) ↔ ∃ w ∈ centersAfter p, ∃ x ∈ leavesAfter p w, w ∈ U ∧ x ∈ U := by
  obtain ⟨inside,orient⟩ := active_star_facts p hp
  constructor
  · rintro ⟨v,hv,z,hz,adj⟩
    obtain ⟨hv,va⟩ := Finset.mem_inter.mp hv
    obtain ⟨hz,za⟩ := Finset.mem_inter.mp hz
    rcases orient v va z za adj with ⟨c,h⟩ | ⟨c,h⟩
    · exact ⟨v,c,z,h,hv,hz⟩
    · exact ⟨z,c,v,h,hz,hv⟩
  · rintro ⟨w,hw,x,hx,wu,xu⟩
    obtain ⟨wa,leaves⟩ := inside w hw
    exact ⟨w,Finset.mem_inter.mpr ⟨wu,wa⟩,x,Finset.mem_inter.mpr ⟨xu,leaves x hx⟩,
      (star_edges p w hw x hx).2.2⟩

private theorem no_single (v : Fin 42) : ¬edgeOn {v} := by
  simp [edgeOn,irr_adj]

private theorem no_pair (v w : Fin 42) (h : adjb v w = false) : ¬edgeOn {v,w} := by
  have h' : adjb w v = false := (sym_adj w v).trans h
  simp [edgeOn,irr_adj,h,h']

def protectedOrdinary (C : AndCountCircuit 42) (a : Fin 42) : Prop :=
  ∀ U : Finset (Fin 42), (∀ z ∈ U, inner z = true ∧ adjb a z = false) →
    (C.eval U = true ↔ edgeOn U)

theorem protected_slice_bound (C : AndCountCircuit 42) (wf : C.WellFormed) (a : Fin 42)
    (P A : Finset (Fin 42)) (safe : protectedOrdinary C a)
    (okP : ∀ v ∈ P, inner v = true ∧ adjb a v = false)
    (okA : ∀ v ∈ A, inner v = true ∧ adjb a v = false)
    (indep : ¬edgeOn P) (apart : ∀ u ∈ P, ∀ v ∈ A, adjb u v = false)
    (k : Nat) (floor : PinFloors.Floor k A) : (litGates C P).card + k ≤ C.size := by
  apply live_bound_of_floor C wf P A (Bool.eq_false_iff.mpr (fun h => indep ((safe P okP).mp h))) k
  intro D dw ev
  apply floor D dw
  intro U
  rw [ev]
  refine (safe _ ?_).trans (edge_pin_iff P A U indep apart)
  intro v hv
  rcases Finset.mem_union.mp hv with original | retained
  · exact okP v original
  · exact okA v (Finset.mem_inter.mp retained).2

private theorem pair_view (C : AndCountCircuit 42) (a v : Fin 42) (ha : inner a = true)
    (hv : v ∈ activeAfter a) (safe : protectedOrdinary C a) (U) :
    C.eval ({a,v} ∪ (U ∩ pairMask a v)) = true ↔ edgeOn (U ∩ pairMask a v) := by
  have va := active_info a v hv
  have pin (z) (hz : z ∈ ({a,v} : Finset _)) : inner z = true ∧ adjb a z = false := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨ha,irr_adj _⟩
    · exact ⟨va.1,va.2.2⟩
  refine (safe _ ?_).trans (edge_pin_iff _ _ _ (no_pair a v va.2.2) ?_)
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact pin z h
    · have h := active_info a z (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1
      exact ⟨h.1,h.2.2⟩
  · intro w hw z hz
    obtain ⟨h,hz'⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact (active_info _ z h).2.2
    · exact (Finset.mem_singleton.mp h').symm ▸ hz'.2

private theorem one_view (C : AndCountCircuit 42) (a : Fin 42) (ha : inner a = true)
    (safe : protectedOrdinary C a) (U) :
    C.eval ({a} ∪ (U ∩ activeAfter a)) = true ↔ edgeOn (U ∩ activeAfter a) := by
  refine (safe _ ?_).trans (edge_pin_iff _ _ _ (no_single a) ?_)
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨ha,irr_adj _⟩
    · have h := active_info a z (Finset.mem_inter.mp h).2
      exact ⟨h.1,h.2.2⟩
  · intro w hw z hz
    obtain rfl := Finset.mem_singleton.mp hw
    exact (active_info _ z hz).2.2

private theorem gain_geometry : ∀ p l, inner p = true → inner l = true →
    (p.val < 21) ≠ (l.val < 21) → adjb p l = false →
    ∀ x : Fin 42, (x = p ∨ x ∈ regularAfter p l) →
      x ∈ activeAfter l ∧ need l x = 1 ∧ adjb p x = false ∧
      ∃ y : Fin 42, inner y = true ∧ adjb l y = true ∧ adjb p y = false ∧ adjb x y = false := by
  decide +kernel

theorem reader_bounds_of_pin_floors (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : Fin 42) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zero : ∀ i, C.gateVal {p} i = false)
    (positive : ∀ U : Finset (Fin 42), (∀ v ∈ U, inner v = true) → edgeOn U → C.eval U = true)
    (safeP : protectedOrdinary C p) (safeL : protectedOrdinary C l)
    (floor : ∀ a ∈ ({p,l} : Finset (Fin 42)), ∀ v ∈ activeAfter a,
      ordinaryFloor (11 - need a v) (pairMask a v)) :
    (readers C p).card = 1 ∧ (∀ x ∈ regularAfter p l, (readers C x).card ≤ 2) ∧
      ∀ x ∈ activeAfter p, (litGates C {p,x}).card ≤ 2 + need p x := by
  classical
  have budget (a : Fin 42) (ha : a ∈ ({p,l} : Finset _)) (x : Fin 42) (hx : x ∈ activeAfter a) :
      (litGates C {a,x}).card ≤ 2 + need a x := by
    have info : inner a = true ∧ protectedOrdinary C a := by
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact ⟨hp,safeP⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact ⟨hl,safeL⟩
    have view := pair_view C a x info.1 hx info.2
    have bad : C.eval {a,x} = false := by simpa [edgeOn] using view ∅
    have h := live_bound_of_floor C wf {a,x} (pairMask a x) bad _ (by
      intro D dw ev
      apply floor a ha x hx D dw
      intro U
      rw [ev]
      exact view U)
    omega
  have atMost (x : Fin 42) (hx : x = p ∨ x ∈ regularAfter p l) : (readers C x).card ≤ 2 := by
    obtain ⟨xa,needx,px,y,hy,ly,py,xy⟩ := gain_geometry p l hp hl opp off x hx
    have xi := active_info l x xa
    have sx : C.eval {x} = false := by
      have safe := safeP {x} (by simpa using And.intro xi.1 px)
      simpa [no_single] using safe
    have sl : C.eval {x,l} = false := by
      have safe := safeL {x,l} (by simp [xi.1,xi.2.2,hl,irr_adj])
      simpa [no_pair x l ((sym_adj x l).trans xi.2.2)] using safe
    have sy : C.eval {x,y} = false := by
      have safe := safeP {x,y} (by simp [xi.1,px,hy,py])
      simpa [no_pair x y xy] using safe
    have yes : C.eval ({x} ∪ {l,y}) = true := by
      apply positive _ (by simp [xi.1,hl,hy])
      exact ⟨l,by simp,y,by simp,ly⟩
    have more := live_gain C wf {x} l y sx (by simpa using sl) (by simpa using sy) yes
    have bound := budget l (by simp) x xa
    rw [needx] at bound
    have incl : readers C x ⊆ litGates C {x} := by
      intro j hj
      apply Finset.mem_filter.mpr
      rcases (Finset.mem_filter.mp hj).2 with h | h
      · exact ⟨Finset.mem_univ _,Or.inl (Or.inl ⟨x,h,by simp⟩)⟩
      · exact ⟨Finset.mem_univ _,Or.inr (Or.inl ⟨x,h,by simp⟩)⟩
    have le := Finset.card_le_card incl
    rw [Finset.singleton_union,Finset.pair_comm x l] at more
    omega
  have maxp := atMost p (Or.inl rfl)
  have ne := no_two_reader_anchor C wf size p l hp hl opp off dis zero
    (fun U => (one_view C p hp safeP U).trans (edge_stars p hp U))
    (fun x hx => atMost x (Or.inr hx)) (budget p (by simp))
  have nonzero : (readers C p).Nonempty := by
    obtain ⟨_,_,_,w,hw,pw,lw,_⟩ := gain_geometry l p hl hp (Ne.symm opp)
      ((sym_adj l p).trans off) l (Or.inl rfl)
    have yes : C.eval {p,w} = true :=
      positive _ (by simp [hp,hw]) ⟨p,by simp,w,by simp,pw⟩
    have negw : C.eval {w} = false := by
      have t := safeL {w} (by simp [hw,lw])
      simpa [no_single] using t
    have negp : C.eval {p} = false := by
      have t := safeP {p} (by simp [hp,irr_adj])
      simpa [no_single] using t
    by_contra! empty
    have hit (i b) (h : p ∈ vars C i b) : False := by
      apply Finset.notMem_empty i
      rw [← empty]
      apply Finset.mem_filter.mpr
      cases b
      · exact ⟨Finset.mem_univ _,Or.inr h⟩
      · exact ⟨Finset.mem_univ _,Or.inl h⟩
    have noOut (h : p ∈ C.outVars) : False := by
      have t : C.eval {p} = true := by simp [AndCountCircuit.eval,h]
      rw [negp] at t
      contradiction
    have eq := replace_dominated C w p (fun i b h => (hit i b h).elim)
      (fun h => (noOut h).elim) {w} (by simp)
    rw [yes,negw] at eq
    contradiction
  have := Finset.card_pos.mpr nonzero
  exact ⟨by omega,fun x hx => atMost x (Or.inr hx),budget p (by simp)⟩

theorem anchor_one_reader_of_pin_floors (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : Fin 42) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zero : ∀ i, C.gateVal {p} i = false)
    (positive : ∀ U : Finset (Fin 42), (∀ v ∈ U, inner v = true) → edgeOn U → C.eval U = true)
    (safeP : protectedOrdinary C p) (safeL : protectedOrdinary C l)
    (floor : ∀ a ∈ ({p,l} : Finset (Fin 42)), ∀ v ∈ activeAfter a,
      ordinaryFloor (11 - need a v) (pairMask a v)) : (readers C p).card = 1 := (reader_bounds_of_pin_floors C wf size p l hp hl opp off dis zero positive safeP safeL floor).1

private theorem pairMask_eq (a v : Fin 42) : pairMask a v = Certificates.pair a v := by
  ext x
  simp only [pairMask,activeAfter,Certificates.pair,Certificates.base,PinFloors.pin,Finset.mem_filter,
    Finset.mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  tauto

theorem ordinary_pair_view (C : AndCountCircuit 42) (a v : Fin 42) (ha : inner a = true)
    (hv : v ∈ activeAfter a) (safe : protectedOrdinary C a) (U : Finset (Fin 42)) :
    C.eval ({a,v} ∪ (U ∩ Certificates.pair a v)) = true ↔ PinFloors.edgeOn (U ∩ Certificates.pair a v) := by
  rw [← pairMask_eq]
  exact pair_view C a v ha hv safe U

private theorem same_target : ∀ a, inner a = true → ∀ v ∈ activeAfter a,
    (a.val < 21 ↔ v.val < 21) → FloorOrbits.target a v = 11 - need a v := by decide +kernel

private theorem other_target : ∀ a, inner a = true → ∀ v ∈ activeAfter a,
    (a.val < 21) ≠ (v.val < 21) → 11 - need a v = 10 := by decide +kernel

private theorem checked_floor (a v : Fin 42) (act : inner a = true) (hv : v ∈ activeAfter a) :
    PinFloors.Floor (11 - need a v) (Certificates.pair a v) := by
  obtain ⟨inside,ne,apart⟩ := active_info a v hv
  by_cases side : a.val < 21 ↔ v.val < 21
  · rw [← same_target a act v hv side]
    exact FloorOrbits.same_color_floor a v act inside ne.symm side
  · have diff : (a.val < 21) ≠ (v.val < 21) := fun e => side (Iff.of_eq e)
    rw [other_target a act v hv diff]
    exact FloorOrbits.opposite_color_floor 10 H4Packing.one_high_floor H4Tight.two_high_floor a v act inside diff apart

theorem large_population (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 14)
    (p : Fin 42) (hp : inner p = true) (three : (readers C p).card = 3)
    (dis : ∀ j, Disjoint (C.leftVars j) (C.rightVars j)) (zero : ∀ j, C.gateVal {p} j = false)
    (safe : protectedOrdinary C p) :
    12 ≤ (Certificates.base.filter fun x => (x.val < 21 ↔ p.val < 21) ∧ 3 ≤ (readers C x).card).card ∧
    ∀ i ∉ readers C p, starAt C p i := by
  classical
  let B := Certificates.base.filter fun x => (x.val < 21 ↔ p.val < 21)
  let H := B.filter fun x => 3 ≤ (readers C x).card
  let S := B \ H
  have bsize : B.card = 15 := by
    have g : ∀ a ∈ Certificates.base, (Certificates.base.filter fun x => (x.val < 21 ↔ a.val < 21)).card = 15 := by decide +kernel
    exact g p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  have shape (x) (hx : x ∈ S) : x ∈ activeAfter p ∧ (x.val < 21 ↔ p.val < 21) := by
    obtain ⟨xb,outside⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨xa,col⟩ := Finset.mem_filter.mp xb
    have ne : x ≠ p := by rintro rfl; exact outside (Finset.mem_filter.mpr ⟨xb,three.ge⟩)
    have same : ∀ a b : Fin 42, (b.val < 21 ↔ a.val < 21) → adjb a b = false := by decide +kernel
    exact ⟨by simp [activeAfter,(Finset.mem_filter.mp xa).2,ne,same _ _ col],col⟩
  have cap (x) (hx : x ∈ activeAfter p) : (litGates C {p,x}).card ≤ 3 + need p x := by
    have view := ordinary_pair_view C p x hp hx safe
    have bad : C.eval {p,x} = false := by simpa [PinFloors.edgeOn] using view ∅
    have b := live_bound_of_floor C wf _ _ bad _ (fun D dw ev => checked_floor p x hp hx D dw (fun U => (ev U) ▸ view U))
    omega
  have scarce := saturated_shortage C wf 3 size p hp S shape dis zero
    (fun U => (one_view C p hp safe U).trans (edge_stars p hp U)) (by
      intro x hx
      have xb := Finset.mem_sdiff.mp hx
      have few : (readers C x).card < 3 := Nat.lt_of_not_ge (fun h => xb.2 (Finset.mem_filter.mpr ⟨xb.1,h⟩))
      exact few.trans_le (regular_degrees p x hp (shape x hx).1 (shape x hx).2).1) cap three
  have split := Finset.card_sdiff_add_card_eq_card (show H ⊆ B from Finset.filter_subset _ _)
  change S.card + H.card = B.card at split
  have count := scarce.1
  have enough : 12 ≤ H.card := by omega
  refine ⟨?_,scarce.2⟩
  simpa [H,B,Finset.filter_filter] using enough

theorem reader_bounds (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : Fin 42) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zero : ∀ i, C.gateVal {p} i = false)
    (positive : ∀ U : Finset (Fin 42), (∀ v ∈ U, inner v = true) → edgeOn U → C.eval U = true)
    (safeP : protectedOrdinary C p) (safeL : protectedOrdinary C l) :
    (readers C p).card = 1 ∧ (∀ x ∈ regularAfter p l, (readers C x).card ≤ 2) ∧
      ∀ x ∈ activeAfter p, (litGates C {p,x}).card ≤ 2 + need p x := by
  apply reader_bounds_of_pin_floors C wf size p l hp hl opp off dis zero positive safeP safeL
  intro a ha v hv
  have act : inner a = true := by
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hp
    · exact (Finset.mem_singleton.mp h).symm ▸ hl
  rw [pairMask_eq]
  exact checked_floor a v act hv

theorem anchor_one_reader (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : Fin 42) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zero : ∀ i, C.gateVal {p} i = false)
    (positive : ∀ U : Finset (Fin 42), (∀ v ∈ U, inner v = true) → edgeOn U → C.eval U = true)
    (safeP : protectedOrdinary C p) (safeL : protectedOrdinary C l) :
    (readers C p).card = 1 := (reader_bounds C wf size p l hp hl opp off dis zero positive safeP safeL).1

end Fanout


namespace H2Outer

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots

private def outer (C : AndCountCircuit 42) (J : Finset (Fin C.size)) (v : V) := readers C v \ J

private theorem outer_birth (C : AndCountCircuit 42) (out : C.outVars = ∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (R : Finset V)
    (J : Finset (Fin C.size)) (hidden : ∀ i ∈ J, ∃ t, ∀ x ∈ R, x ∉ vars C i t)
    (v w : V) (hv : v ∈ R) (hw : w ∈ R) (yes : C.eval {v,w} = true) :
    ∃ i ∈ outer C J v, ∃ b, v ∈ vars C i b ∧ w ∈ vars C i (!b) := by
  obtain ⟨i,b,vb,wb⟩ := bare_birth C out dis v w yes
  have free : i ∉ J := by
    intro mem
    obtain ⟨t,miss⟩ := hidden i mem
    cases b <;> cases t <;> first | exact miss v hv vb | exact miss w hw wb
  exact ⟨i,Finset.mem_sdiff.mpr ⟨readerMem C (i,b) vb,free⟩,b,vb,wb⟩

private theorem outer_star (C : AndCountCircuit 42) (wf : C.WellFormed) (out : C.outVars = ∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (R : Finset V)
    (J : Finset (Fin C.size)) (hidden : ∀ i ∈ J, ∃ t, ∀ x ∈ R, x ∉ vars C i t)
    (v : V) (hv : v ∈ R) (live : (hood R v).Nonempty)
    (edges : ∀ w ∈ hood R v, C.eval {v,w} = true)
    (probe : ∀ x ∈ R, x ≠ v → ∃ U : Finset V, x ∈ U ∧ C.eval U = false ∧
        C.eval (insert v U) = true ∧ ∀ i ∈ J, ∀ b, v ∈ vars C i b → fires C U i b)
    (cap : (outer C J v).card ≤ 1) :
    ∃ i ∉ J, ∃ b, vars C i b ∩ R = {v} ∧ hood R v ⊆ vars C i (!b) := by
  classical
  obtain ⟨w,hw⟩ := live
  obtain ⟨i,ie,b,vb,_⟩ := outer_birth C out dis R J hidden v w hv (Finset.mem_filter.mp hw).1 (edges w hw)
  have sole (j) (t) (ext : j ∉ J) (vt : v ∈ vars C j t) : j = i ∧ t = b := by
    have je : j ∈ outer C J v := Finset.mem_sdiff.mpr ⟨readerMem C (j,t) vt,ext⟩
    obtain rfl := Finset.card_le_one.mp cap j je i ie
    exact ⟨rfl,leftRight C dis v _ _ _ vt vb⟩
  refine ⟨i,(Finset.mem_sdiff.mp ie).2,b,?_,?_⟩
  · ext x
    rw [Finset.mem_inter,Finset.mem_singleton]
    refine ⟨fun ⟨xb,xr⟩ => ?_,fun e => e ▸ ⟨vb,hv⟩⟩
    by_contra ne
    obtain ⟨U,xu,neg,pos,hit⟩ := probe x xr ne
    obtain ⟨⟨j,t⟩,vt,piv⟩ := sensitive_pivot C wf dis U v (by simp [out]) neg pos
    by_cases inside : j ∈ J
    · exact piv.1 (hit j inside t vt)
    · obtain ⟨rfl,rfl⟩ := sole j t inside vt
      exact piv.1 (Or.inl ⟨x,xb,xu⟩)
  · intro y hy
    obtain ⟨j,je,t,vt,yt⟩ := outer_birth C out dis R J hidden v y hv
      (Finset.mem_filter.mp hy).1 (edges y hy)
    obtain ⟨rfl,rfl⟩ := sole j t (Finset.mem_sdiff.mp je).2 vt
    exact yt

private theorem count_stars (C : AndCountCircuit 42) (R S : Finset V) (J : Finset (Fin C.size))
    (many : ∀ v ∈ S, 1 < (hood R v).card)
    (stars : ∀ v ∈ S, ∃ i ∉ J, ∃ b, vars C i b ∩ R = {v} ∧ hood R v ⊆ vars C i (!b)) :
    S.card + J.card ≤ C.size := by
  classical
  choose gate free side single leaves using (fun v : ↥S => stars v v.property)
  have inj : Function.Injective gate := by
    intro x y eq
    by_cases same : side x = side y
    · have s := single x
      rw [eq,same,single y] at s
      exact Subtype.ext (Finset.singleton_injective s.symm)
    · have flip : (!(side x)) = side y := by
        cases a : side x <;> cases b : side y <;> simp [a,b] at same ⊢
      have sub : hood R x.val ⊆ vars C (gate y) (side y) ∩ R := by
        intro w hw
        exact Finset.mem_inter.mpr ⟨(eq ▸ flip ▸ leaves x) hw,(Finset.mem_filter.mp hw).1⟩
      rw [single y] at sub
      have bd := Finset.card_le_card sub
      simp only [Finset.card_singleton] at bd
      exact (Nat.not_lt_of_ge bd (many x x.property)).elim
  let g : ↥S → ↥(Finset.univ \ J) := fun v => ⟨gate v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,free v⟩⟩
  have le := Fintype.card_le_of_injective g (fun _ _ h => inj (congrArg Subtype.val h))
  have jmax := Finset.card_le_univ J
  simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin] at le
  simp only [Fintype.card_fin] at jmax
  omega

private theorem apart_info {p l x : V} (hx : x ∈ pair p l) :
    inner x = true ∧ x ≠ p ∧ x ≠ l ∧ adjb p x = false ∧ adjb l x = false := by
  simpa [pair,pin,base,and_assoc,and_left_comm,and_comm] using hx

private theorem geom : ∀ p, inner p = true →
    (hood base p).card = 4 := by decide +kernel

private theorem regular_size : ∀ p l, inner p = true → inner l = true →
    (p.val < 21) ≠ (l.val < 21) → adjb p l = false → (pair p l).card = 20 := by decide +kernel

private theorem degree_regular (p l : V) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false) :
    ∀ x ∈ pair p l, 1 < (hood (pair p l) x).card := by
  have fact : ∀ a b, inner a = true → inner b = true → (a.val < 21) ≠ (b.val < 21) →
      adjb a b = false → ∀ v ∈ pair a b, 1 < (hood (pair a b) v).card := by decide +kernel
  exact fact p l hp hl opp off

private theorem in_regular_color (p l x : V) (hx : x ∈ pair p l)
    (opp : (p.val < 21) ≠ (l.val < 21)) :
    x ∈ Fanout.regularAfter p l ∨ x ∈ Fanout.regularAfter l p := by
  obtain ⟨i,np,nl,pm,lm⟩ := apart_info hx
  by_cases col : x.val < 21 ↔ p.val < 21
  · exact Or.inl (by simp [Fanout.regularAfter,Fanout.activeAfter,i,np,pm,col,(symmetric x l).trans lm])
  · have same : x.val < 21 ↔ l.val < 21 := by
      by_cases xp : x.val < 21 <;> by_cases pp : p.val < 21 <;> by_cases lp : l.val < 21 <;> simp_all; omega
    exact Or.inr (by simp [Fanout.regularAfter,Fanout.activeAfter,i,nl,lm,same,(symmetric x p).trans pm])

private def strongPos (C : AndCountCircuit 42) : Prop :=
  ∀ U : Finset V, (∀ w ∈ U, inner w = true) → edgeOn U → C.eval U = true

private theorem neg (C : AndCountCircuit 42) (a : V) (safe : Fanout.protectedOrdinary C a)
    (U : Finset V) (ok : ∀ x ∈ U, inner x = true ∧ adjb a x = false)
    (miss : ∀ x ∈ U, ∀ y ∈ U, adjb x y = false) : C.eval U = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x,hx,y,hy,e⟩ := (safe U ok).mp yes
  rw [miss x hx y hy] at e
  contradiction

private theorem pos (C : AndCountCircuit 42) (positive : strongPos C) (v w : V)
    (U : Finset V) (va : inner v = true) (wa : w ∈ U) (ok : ∀ z ∈ U, inner z = true)
    (edge : adjb v w = true) : C.eval (insert v U) = true := by
  apply positive _ (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | h; exact va; exact ok z h)
  exact ⟨v,Finset.mem_insert_self _ _,w,Finset.mem_insert_of_mem wa,edge⟩

private def anchorSlot (C : AndCountCircuit 42) (R : Finset V) (a : V) (s : Slot C) : Prop :=
  (∀ x ∈ R, x ∉ raw C s) ∧ hood base a ⊆ raw C (s.1,!s.2) ∧ a ∈ raw C s

private theorem neighbor_safe : ∀ a o w : V, (a.val < 21) ≠ (o.val < 21) →
    adjb a w = true → adjb o w = false := by decide +kernel

theorem anchor_operand (C : AndCountCircuit 42) (out : C.outVars = ∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (p l : V)
    (hp : inner p = true) (opp : (p.val < 21) ≠ (l.val < 21))
    (positive : strongPos C) (safe : Fanout.protectedOrdinary C l) (one : (readers C p).card = 1) :
    ∃ s : Slot C, (∀ x, inner x = true → x ≠ p → adjb l x = false → x ∉ raw C s) ∧
      hood base p ⊆ raw C (s.1,!s.2) ∧ p ∈ raw C s := by
  have neighbors := geom p hp
  have inside (w : V) (hw : w ∈ hood base p) : inner w = true :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have away (w : V) (hw : w ∈ hood base p) : adjb l w = false :=
    neighbor_safe p l w opp (Finset.mem_filter.mp hw).2
  obtain ⟨i,b,pb,leaf,only⟩ := one_reader_slot C out dis p (hood base p) (Finset.card_pos.mp (by omega))
    (fun w hw => pos C positive p w {w} hp (by simp) (by simpa using inside w hw) (Finset.mem_filter.mp hw).2) one.le
  refine ⟨(i,b),?_,leaf,pb⟩
  intro x xi xp xl xb
  obtain ⟨w,hw,xw⟩ := one_avoided base p x xp.symm (by omega)
  have negative := neg C l safe {x,w} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with e | e
    · exact e ▸ ⟨xi,xl⟩
    · exact (Finset.mem_singleton.mp e) ▸ ⟨inside w hw,away w hw⟩) (by
    intro u hu v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact mono_miss _ _ rfl | exact xw | exact (symmetric _ _).trans xw)
  have dom : dominatesReads C x p := by
    intro j t h
    obtain ⟨rfl,rfl⟩ := only j t h
    exact xb
  have same := replace_dominated C x p dom (by simp [out]) {x,w} (by simp)
  have positiveRow := pos C positive p w {x,w} hp (by simp) (by simp [xi,inside w hw]) (Finset.mem_filter.mp hw).2
  rw [positiveRow,negative] at same
  contradiction

private theorem make_anchor (C : AndCountCircuit 42) (out : C.outVars = ∅)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (p l : V)
    (hp : inner p = true) (opp : (p.val < 21) ≠ (l.val < 21))
    (positive : strongPos C) (safe : Fanout.protectedOrdinary C l) (one : (readers C p).card = 1) :
    ∃ s, anchorSlot C (pair p l) p s := by
  obtain ⟨s,miss,le,mem⟩ := anchor_operand C out dis p l hp opp positive safe one
  exact ⟨s,fun x hx => miss x (apart_info hx).1 (apart_info hx).2.1 (apart_info hx).2.2.2.2,le,mem⟩

private theorem probe_at (C : AndCountCircuit 42) (positive : strongPos C)
    (R : Finset V) (v x a o : V) (s : Slot C) (J : Finset (Fin C.size))
    (xa : x ∈ R) (va : v ∈ R) (ne : x ≠ v)
    (geomR : ∀ u ∈ R, inner u = true ∧ u ≠ a ∧ adjb o u = false)
    (active : inner a = true) (opp : (a.val < 21) ≠ (o.val < 21))
    (degree : 1 < (hood R v).card) (safe : Fanout.protectedOrdinary C o)
    (slot : anchorSlot C R a s) (used : ∀ j ∈ J, j ∈ readers C v → j = s.1) :
    ∃ U : Finset V, x ∈ U ∧ C.eval U = false ∧ C.eval (insert v U) = true ∧
      ∀ i ∈ J, ∀ b, v ∈ vars C i b → fires C U i b := by
  obtain ⟨w,hw,xw⟩ := one_avoided R v x ne.symm degree
  obtain ⟨wr,vw⟩ := Finset.mem_filter.mp hw
  have nn : a ∉ ({x,w} : Finset V) := by
    simp [(geomR x xa).2.1.symm,(geomR w wr).2.1.symm]
  obtain ⟨z,hz,away⟩ := avoid_companions base {x,w} a nn (by
    rw [geom a active]; have := Finset.card_insert_le x ({w} : Finset V)
    simp only [Finset.card_singleton] at this; omega)
  have xz := away x (by simp)
  have wz := away w (by simp)
  have za := Finset.mem_filter.mp hz
  have zi := (Finset.mem_filter.mp za.1).2
  have zo := neighbor_safe a o z opp za.2
  let U : Finset V := {x,w,z}
  have ok : ∀ y ∈ U, inner y = true ∧ adjb o y = false := by
    intro y hy
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨(geomR _ xa).1,(geomR _ xa).2.2⟩
    · exact ⟨(geomR _ wr).1,(geomR _ wr).2.2⟩
    · exact ⟨zi,zo⟩
  refine ⟨U,by simp [U],neg C o safe U ok ?_,pos C positive v w U (geomR _ va).1
    (by simp [U]) (fun y hy => (ok y hy).1) vw,?_⟩
  · intro i hi j hj
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact mono_miss _ _ rfl | assumption | exact (symmetric _ _).trans xw |
        exact (symmetric _ _).trans xz | exact (symmetric _ _).trans wz
  · intro i hi b vb
    have eq := used i hi (readerMem C (i,b) vb)
    subst i
    have other : b = !s.2 := by
      by_contra notFlip
      have same : b = s.2 := by cases h : s.2 <;> cases b <;> simp_all
      apply slot.1 v va
      change v ∈ vars C s.1 s.2
      rwa [← same]
    rw [other]
    exact Or.inl ⟨z, slot.2.1 hz,by simp [U]⟩

def disjointRegular (C : AndCountCircuit 42) (p l : V) : Finset V :=
  (pair p l).filter fun v => (readers C v).card = 2 ∧ Disjoint (readers C v) (readers C p ∪ readers C l)

theorem many_disjoint (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : V) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (out : C.outVars = ∅) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (zp : ∀ i, C.gateVal {p} i = false) (zl : ∀ i, C.gateVal {l} i = false)
    (positive : strongPos C) (safeP : Fanout.protectedOrdinary C p) (safeL : Fanout.protectedOrdinary C l) :
    7 + (readers C p ∪ readers C l).card ≤ (disjointRegular C p l).card := by
  classical
  obtain ⟨oneP,capP,_⟩ := Fanout.reader_bounds C wf size p l hp hl opp off dis zp positive safeP safeL
  obtain ⟨oneL,capL,_⟩ := Fanout.reader_bounds C wf size l p hl hp opp.symm ((symmetric _ _).trans off)
    dis zl positive safeL safeP
  obtain ⟨sp,hsp⟩ := make_anchor C out dis p l hp opp positive safeL oneP
  obtain ⟨sl,hsl⟩ := make_anchor C out dis l p hl opp.symm positive safeP oneL
  let R := pair p l
  have comm : pair l p = R := by ext z; simp only [R,pair,pin,Finset.mem_filter]; tauto
  rw [comm] at hsl
  let J := readers C p ∪ readers C l
  have one (v : V) (s : Slot C) (has : v ∈ raw C s) (sz : (readers C v).card = 1) :
      readers C v = {s.1} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (readerMem C s has))
    simp [sz]
  have js : J = {sp.1,sl.1} := by
    simp [J,one p sp hsp.2.2 oneP,one l sl hsl.2.2 oneL]
  have hidden (i) (hi : i ∈ J) : ∃ t, ∀ x ∈ R, x ∉ vars C i t := by
    rw [js,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨sp.2,hsp.1⟩
    · exact ⟨sl.2,hsl.1⟩
  have cap (v : V) (hv : v ∈ R) : (readers C v).card ≤ 2 := by
    exact (in_regular_color p l v hv opp).elim (capP v) (capL v)
  have degree := degree_regular p l hp hl opp off
  have edge (v : V) (hv : v ∈ R) (w : V) (hw : w ∈ hood R v) : C.eval {v,w} = true := by
    obtain ⟨wr,e⟩ := Finset.mem_filter.mp hw
    exact pos C positive v w {w} (apart_info hv).1 (by simp) (by simpa using (apart_info wr).1) e
  let S := R \ disjointRegular C p l
  have stars (v : V) (hv : v ∈ S) : ∃ i ∉ J, ∃ b, vars C i b ∩ R = {v} ∧ hood R v ⊆ vars C i (!b) := by
    obtain ⟨vr,notBoth⟩ := Finset.mem_sdiff.mp hv
    have bound := cap v vr
    have split := Finset.card_sdiff_add_card_inter (readers C v) J
    change (outer C J v).card + (readers C v ∩ J).card = (readers C v).card at split
    have limited : (outer C J v).card ≤ 1 := by
      by_contra! large
      exact notBoth (Finset.mem_filter.mpr ⟨vr,by omega,Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp (show (readers C v ∩ J).card = 0 by omega))⟩)
    have nonempty : (hood R v).Nonempty := Finset.card_pos.mp (lt_trans (by decide : 0 < 1) (degree v vr))
    apply outer_star C wf out dis R J hidden v vr nonempty (edge v vr) _ limited
    intro x xr ne
    obtain ⟨w,hw⟩ := nonempty
    obtain ⟨i,ei,_⟩ := outer_birth C out dis R J hidden v w vr (Finset.mem_filter.mp hw).1 (edge v vr w hw)
    have extPos := Finset.card_pos.mpr (show (outer C J v).Nonempty from ⟨i,ei⟩)
    have capHidden : (readers C v ∩ J).card ≤ 1 := by omega
    have first := Finset.card_le_one.mp capHidden
    have chooseGate : ∃ j ∈ J, ∀ k ∈ J, k ∈ readers C v → k = j := by
      by_cases occupied : (readers C v ∩ J).Nonempty
      · obtain ⟨j,hj⟩ := occupied
        exact ⟨j,(Finset.mem_inter.mp hj).2,fun k hk kr => first k (Finset.mem_inter.mpr ⟨kr,hk⟩) j hj⟩
      · exact ⟨sp.1,by simp [js],fun k hk kr => (occupied ⟨k,Finset.mem_inter.mpr ⟨kr,hk⟩⟩).elim⟩
    obtain ⟨j,hj,sole⟩ := chooseGate
    rw [js,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact probe_at C positive R v x p l sp J xr vr ne (fun u hu => by
        obtain ⟨a,b,_,_,c⟩ := apart_info hu
        exact ⟨a,b,c⟩) hp opp (degree v vr) safeL hsp sole
    · exact probe_at C positive R v x l p sl J xr vr ne (fun u hu => by
        obtain ⟨a,_,b,c,_⟩ := apart_info hu
        exact ⟨a,b,c⟩) hl opp.symm (degree v vr) safeP hsl sole
  have count := count_stars C R S J (fun v h => degree v (Finset.mem_sdiff.mp h).1) stars
  have total := Finset.card_sdiff_add_card_eq_card
    (show disjointRegular C p l ⊆ R from Finset.filter_subset _ _)
  change S.card + (disjointRegular C p l).card = R.card at total
  rw [show R.card = 20 from regular_size _ _ hp hl opp off] at total
  change 7 + J.card ≤ _
  omega

theorem companion_obstruction (C : AndCountCircuit 42) (wf : C.WellFormed)
    (out : C.outVars = ∅) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (p l v a x y : V) (vr : v ∈ pair p l) (anchor : a = p ∨ a = l)
    (degree : 2 < (hood (pair p l) v).card)
    (xi : inner x = true) (yi : inner y = true) (xv : x ≠ v) (yv : y ≠ v)
    (awayX : adjb a x = false) (awayY : adjb a y = false) (xy : adjb x y = false)
    (positive : strongPos C) (safe : Fanout.protectedOrdinary C a) :
    ∃ s : Slot C, v ∈ raw C s ∧ x ∉ raw C s ∧ y ∉ raw C s := by
  obtain ⟨w,hw,avoid⟩ := avoid_companions (pair p l) {x,y} v
    (by simp [Ne.symm xv,Ne.symm yv]) (by
      have := Finset.card_insert_le x ({y} : Finset V)
      simp only [Finset.card_singleton] at this
      omega)
  obtain ⟨wr,vw⟩ := Finset.mem_filter.mp hw
  obtain ⟨wi,_,_,pw,lw⟩ := apart_info wr
  have aw : adjb a w = false := anchor.elim (fun h => h ▸ pw) (fun h => h ▸ lw)
  have xw := avoid x (by simp)
  have yw := avoid y (by simp)
  let U : Finset V := {x,y,w}
  have ok : ∀ z ∈ U, inner z = true ∧ adjb a z = false := by
    intro z hz
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨xi,awayX⟩
    · exact ⟨yi,awayY⟩
    · exact ⟨wi,aw⟩
  have no := neg C a safe U ok (by
    intro u hu z hz
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu hz
    rcases hu with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      first | exact mono_miss _ _ rfl | assumption | exact (symmetric _ _).trans xy |
        exact (symmetric _ _).trans xw | exact (symmetric _ _).trans yw)
  have yes := pos C positive v w U (apart_info vr).1 (by simp [U]) (fun z hz => (ok z hz).1) vw
  obtain ⟨s,member,off,_⟩ := sensitive_pivot C wf dis U v (by simp [out]) no yes
  exact ⟨s,member,fun h => off (Or.inl ⟨x,h,by simp [U]⟩),fun h => off (Or.inl ⟨y,h,by simp [U]⟩)⟩

theorem regular_three : ∀ p l, inner p = true → inner l = true →
    (p.val < 21) ≠ (l.val < 21) → adjb p l = false →
    ∀ v ∈ pair p l, 2 < (hood (pair p l) v).card := by decide +kernel

theorem untouched (C : AndCountCircuit 42) (wf : C.WellFormed)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (P : Finset V) (x : V)
    (away : Disjoint (readers C x) (litGates C P)) :
    (∀ i, C.gateVal (insert x P) i = C.gateVal P i) ∧
    ∀ i ∉ litGates C P, ∀ b, fires C (insert x P) i b ↔ x ∈ vars C i b := by
  classical
  have extend (i : Fin C.size) (b : Bool)
      (prev : ∀ j ∈ refs C i b, C.gateVal (insert x P) j = C.gateVal P j) :
      fires C (insert x P) i b ↔ fires C P i b ∨ x ∈ vars C i b := by
    constructor
    · rintro (⟨z,hz,mem⟩ | ⟨j,hj,on⟩)
      · rcases Finset.mem_insert.mp mem with rfl | old
        · exact Or.inr hz
        · exact Or.inl (Or.inl ⟨z,hz,old⟩)
      · exact Or.inl (Or.inr ⟨j,hj,(prev j hj) ▸ on⟩)
    · rintro ((⟨z,hz,mem⟩ | ⟨j,hj,on⟩) | raw)
      · exact Or.inl ⟨z,hz,Finset.mem_insert_of_mem mem⟩
      · exact Or.inr ⟨j,hj,(prev j hj).symm ▸ on⟩
      · exact Or.inl ⟨x,raw,Finset.mem_insert_self _ _⟩
  have live (i b) (on : fires C P i b) : i ∈ litGates C P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    cases b <;> first | exact Or.inl on | exact Or.inr on
  have unchanged (i : Fin C.size) : C.gateVal (insert x P) i = C.gateVal P i := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
    | h i ih =>
      have both (b) := extend i b (fun j hj => ih j (refs_lt C wf i b j hj))
      rw [Bool.eq_iff_iff,gate_sides C wf _ i true,gate_sides C wf P i true,both,both]
      constructor
      · rintro ⟨l | l,r | r⟩
        · exact ⟨l,r⟩
        · exact (Finset.disjoint_left.mp away (readerMem C (i,false) r) (live i true l)).elim
        · exact (Finset.disjoint_left.mp away (readerMem C (i,true) l) (live i false r)).elim
        · exact (Finset.disjoint_left.mp (dis i) l r).elim
      · exact fun h => ⟨Or.inl h.1,Or.inl h.2⟩
  refine ⟨unchanged,?_⟩
  intro i outside b
  rw [extend i b (fun j _ => unchanged j)]
  exact or_iff_right (fun h => outside (live i b h))

theorem pivot_opposite_birth (C : AndCountCircuit 42) (wf : C.WellFormed)
    (U : Finset V) (s : Slot C) (piv : pivots C U s) :
    (∃ v ∈ vars C s.1 (!s.2), v ∈ U) ∨
      ∃ i : Fin C.size, (∃ v ∈ vars C i true, v ∈ U) ∧ (∃ v ∈ vars C i false, v ∈ U) := by
  rcases piv.2 with hit | ⟨j,hj,on⟩
  · exact Or.inl hit
  clear hj
  right
  induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction with
  | h j ih =>
    obtain ⟨l,r⟩ := (gate_sides C wf U j true).mp on
    rcases l with l | ⟨u,hu,on⟩
    · rcases r with r | ⟨u,hu,on⟩
      · exact ⟨j,l,r⟩
      · exact ih u (refs_lt C wf j false u hu) on
    · exact ih u (refs_lt C wf j true u hu) on

private theorem opposite_info : ∀ a x : V, inner a = true → inner x = true → x ≠ a →
    adjb a x = false → (a.val < 21) ≠ (x.val < 21) →
      x ∈ Fanout.activeAfter a ∧ Fanout.need a x = 1 := by decide +kernel

private theorem read_live (C : AndCountCircuit 42) (a x : V) :
    readers C a ∪ readers C x ⊆ litGates C {a,x} := by
  classical
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp hi with ar | xr
  · rcases (Finset.mem_filter.mp ar).2 with l | r
    · exact Or.inl (Or.inl ⟨a,l,by simp⟩)
    · exact Or.inr (Or.inl ⟨a,r,by simp⟩)
  · rcases (Finset.mem_filter.mp xr).2 with l | r
    · exact Or.inl (Or.inl ⟨x,l,by simp⟩)
    · exact Or.inr (Or.inl ⟨x,r,by simp⟩)

theorem ten_gate_restriction (C : AndCountCircuit 42) (wf : C.WellFormed)
    (size : C.size = 13) (p l : V) (hp : inner p = true) (hl : inner l = true)
    (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (zp : ∀ i, C.gateVal {p} i = false)
    (positive : strongPos C) (safeP : Fanout.protectedOrdinary C p) (safeL : Fanout.protectedOrdinary C l)
    (v : V) (good : v ∈ disjointRegular C p l) (opposite : (p.val < 21) ≠ (v.val < 21)) :
    let P : Finset V := {p,v}
    let T := readers C p ∪ readers C v
    litGates C P = T ∧ T.card = 3 ∧ ∃ D : AndCountCircuit 42, ∃ f : Fin D.size → Fin C.size,
      D.WellFormed ∧ D.size = 10 ∧ StrictMono f ∧ (∀ i, i ∉ T ↔ ∃ k, f k = i) ∧
      (∀ U, D.eval U = true ↔ edgeOn (U ∩ pair p v)) ∧
      (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧ (∀ x i, D.gateVal {x} i = false) ∧
      ∀ x ∈ pair p v, Disjoint (readers C x) T → ∀ j b, x ∈ vars D j b ↔ x ∈ vars C (f j) b := by
  classical
  obtain ⟨vr,two,free⟩ := Finset.mem_filter.mp good
  obtain ⟨vi,np,_,pv,_⟩ := apart_info vr
  obtain ⟨one,_,bud⟩ := Fanout.reader_bounds C wf size p l hp hl opp off dis zp positive safeP safeL
  obtain ⟨xa,need⟩ := opposite_info p v hp vi np pv opposite
  have b := bud v xa
  rw [need] at b
  let P : Finset V := {p,v}
  let T := readers C p ∪ readers C v
  have td : Disjoint (readers C p) (readers C v) := (free.mono_right Finset.subset_union_left).symm
  have count : T.card = 3 := by simp only [T,Finset.card_union_of_disjoint td,one,two]
  have lit : litGates C P = T := (Finset.eq_of_subset_of_card_le (read_live C p v) (by change _ ≤ T.card; rw [count]; exact b)).symm
  have view (U : Finset V) : C.eval (P ∪ (U ∩ pair p v)) = true ↔ edgeOn (U ∩ pair p v) :=
    Fanout.ordinary_pair_view C p v hp xa safeP U
  have bad : C.eval P = false := by simpa [edgeOn] using view ∅
  obtain ⟨D,f,dw,ds,mono,ran,ev,dd,single,_,raw⟩ := normalized_restriction C wf P (pair p v) bad
  rw [lit] at ds ran
  refine ⟨lit,count,D,f,dw,by omega,mono,ran,fun U => (ev U) ▸ view U,dd,single,?_⟩
  intro x xr away j t
  have cold := untouched C wf dis P x (lit.symm ▸ away)
  have outside : f j ∉ litGates C P := lit.symm ▸ (ran _).mpr ⟨j,rfl⟩
  have no : C.gateVal P (f j) = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    apply outside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ((gate_sides C wf P (f j) true).mp on).1⟩
  rw [raw,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr xr),Finset.union_comm,Finset.singleton_union,
    cold.2 _ outside t,cold.1,no]
  simp

end H2Outer


namespace H2Ordinary

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.H2Outer

private def other (v : V) := (pin base v).filter fun w => (v.val < 21) ≠ (w.val < 21)

theorem per_pin (v : V) (hv : v ∈ base) : Floor 11 (pin base v) := by
  apply pack_step _ (other v) 11
  · have g : ∀ x ∈ base, (other x).card = 11 := by decide +kernel
    exact (g v hv).ge
  · exact Finset.filter_subset _ _
  · have g : ∀ x ∈ base, ∀ w ∈ other x, 1 < (hood (pin base x) w).card := by decide +kernel
    exact g v hv
  · intro w hw
    obtain ⟨wp,opp⟩ := Finset.mem_filter.mp hw
    obtain ⟨wb,_,off⟩ := Finset.mem_filter.mp wp
    have ten := FloorOrbits.opposite_color_floor 10 H4Packing.one_high_floor H4Tight.two_high_floor
      v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp wb).2 opp off
    intro C wf sem
    have h := ten C wf sem
    omega

theorem base_thirteen : Floor 13 base := by
  apply pack_step base base 13 (by decide +kernel) (fun _ h => h) _ per_pin
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem base_fourteen : Floor 14 base := by
  intro C wf ev
  by_contra! small
  have lb := base_thirteen C wf ev
  obtain ⟨D,ds,dw,copy,dis,zero⟩ : ∃ D : AndCountCircuit 42, D.size = C.size ∧ D.WellFormed ∧
      (∀ U, D.eval U = C.eval U) ∧ (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧
      ∀ x i, D.gateVal {x} i = false := by
    obtain ⟨dw,copy,dis,zero⟩ := clean_semantics C wf
    exact ⟨_,by rfl,dw,copy,dis,zero⟩
  have size : D.size = 13 := by omega
  have eq (U) : D.eval U = true ↔ edgeOn (U ∩ base) := (copy U) ▸ ev U
  have innerEq (U : Finset V) (ok : ∀ x ∈ U, inner x = true) : D.eval U = true ↔ edgeOn U := by
    rw [eq,Finset.inter_eq_left.mpr (show U ⊆ base from fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok x hx⟩)]
  have positive U ok := (innerEq U ok).2
  have safe (a : V) : Fanout.protectedOrdinary D a := fun U ok => innerEq U (fun x hx => (ok x hx).1)
  have every (v : V) (hv : inner v = true) : (readers D v).card = 1 := by
    have geo : ∀ x, inner x = true → ∃ y, inner y = true ∧
        (x.val < 21) ≠ (y.val < 21) ∧ adjb x y = false := by decide +kernel
    obtain ⟨w,hw,opp,off⟩ := geo v hv
    exact Fanout.anchor_one_reader D dw size v w hv hw opp off dis (zero v) positive (safe v) (safe w)
  have out : D.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨x,hx,y,hy,e⟩ := (eq {v}).mp (show D.eval {v} = true by simp [AndCountCircuit.eval,hv])
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
    have ir : ∀ z : V, adjb z z = false := by decide +kernel
    rw [ir] at e
    contradiction
  have count := many_disjoint D dw size 3 25 (by decide) (by decide) (by decide) (by decide)
    out dis (zero _) (zero _) positive (safe _) (safe _)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (disjointRegular D 3 25).card by omega)
  obtain ⟨xr,two,_⟩ := Finset.mem_filter.mp hx
  have inside := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp xr).1).1).2
  have one := every x inside
  omega

end H2Ordinary


namespace H2Pairs

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots
open PEqualNP.Outside.L_meta_5060.H4Packing

def matched {A : Finset V} {C : AndCountCircuit 42} (f : ↥A → Slot C) :=
  Finset.univ.filter fun s => (primaryFiber f s).card = 2

theorem read_cap (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 14)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ base)) (x : V) (hx : x ∈ base) : (readers C x).card ≤ 3 := by
  have h := pin_bound C wf base x hx 11 (H2Ordinary.per_pin x hx) ev
  omega

theorem paired_slots (C : AndCountCircuit 42) (wf : C.WellFormed) (A : Finset V)
    (num : 2*C.size + 2 ≤ A.card) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A))
    (few : ∀ v ∈ A, (readers C v).card < (hood A v).card) :
    ∃ f : ↥A → Slot C, (∀ v, preferred C A v (f v)) ∧ 4 ≤ (matched f).card := by
  classical
  choose f pr using preferred_exists C wf dis A ev few
  have pures (v : ↥A) : ∃ s, pureAt C A v (s : Slot C) :=
    pure_exists C wf dis A ev v v.property (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (few v v.property)))
  choose g pu using pures
  let used := Finset.univ.image f
  have bound (s : Slot C) : (primaryFiber f s).card ≤ 2 := by
    let c : ↥(primaryFiber f s) → Bool := fun v => color v.val.val
    have inj : Function.Injective c := by
      intro x y eq
      apply Subtype.ext
      by_contra ne
      exact mate_color pr ne ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) eq.symm
    simpa using Fintype.card_le_of_injective c inj
  have occupied (s : Slot C) (h : s ∉ used) : primaryFiber f s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun u hu => h (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,(Finset.mem_filter.mp hu).2⟩)
  have total : A.card ≤ used.card + (matched f).card := by
    calc
      A.card = ∑ s : Slot C, (primaryFiber f s).card := by
        simp [primaryFiber,Finset.sum_card_fiberwise_eq_card_filter]
      _ ≤ ∑ s : Slot C, ((if s ∈ used then 1 else 0) + (if s ∈ matched f then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases u : s ∈ used
        · by_cases two : (primaryFiber f s).card = 2
          · simp [u,matched,two]
          · have bd := bound s
            simp [u,matched,two]
            omega
        · simp [u,occupied s u]
      _ = _ := by simp [Finset.sum_add_distrib]
  have all : Fintype.card (Slot C) = 2*C.size := by simp [Slot,Nat.mul_comm]
  have lim := Finset.card_le_univ used
  rw [all] at lim
  have existsMatch : (matched f).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s,hs⟩ := existsMatch
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (primaryFiber f s).card by rw [(Finset.mem_filter.mp hs).2]; decide)
  have eq := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have different : g x ≠ g y := by
    intro e
    exact mate_color pr ne eq ((pu y).2 x x.property (e ▸ (pu x).1)).symm
  have unused (v : ↥A) (h : sharedAt f v) : g v ∉ used := by
    rintro gv
    obtain ⟨u,_,e⟩ := Finset.mem_image.mp gv
    exact pure_unused pr pu v h u e
  have missX := unused x ⟨y,ne.symm,eq.symm⟩
  have missY := unused y ⟨x,ne,eq⟩
  have sum := Finset.card_le_univ (insert (g x) (insert (g y) used))
  rw [all, Finset.card_insert_of_notMem (by simp [different,missX]),Finset.card_insert_of_notMem missY] at sum
  exact ⟨f,pr,by omega⟩

theorem four_slots (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 14)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ base)) :
    ∃ f : ↥base → Slot C, (∀ v, preferred C base v (f v)) ∧ 4 ≤ (matched f).card := by
  classical
  have num : base.card = 30 := by decide +kernel
  have degree : ∀ x ∈ base, (hood base x).card = 4 := by decide +kernel
  have few (v) (hv : v ∈ base) : (readers C v).card < (hood base v).card := by
    rw [degree v hv]
    exact Nat.lt_succ_of_le (read_cap C wf size ev v hv)
  exact paired_slots C wf base (by omega) dis ev few

theorem slot_pair {A : Finset V} {C : AndCountCircuit 42} {f : ↥A → Slot C}
    (pr : ∀ v, preferred C A v (f v)) (s : Slot C) (hs : s ∈ matched f) (p : V) :
    ∃ a b : ↥A, f a = s ∧ f b = s ∧ color a = color p ∧ color b ≠ color p := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (primaryFiber f s).card by
    rw [(Finset.mem_filter.mp hs).2]; decide)
  have fx := (Finset.mem_filter.mp hx).2
  have fy := (Finset.mem_filter.mp hy).2
  have diff := mate_color pr ne (fx.trans fy.symm)
  by_cases same : color x = color p
  · exact ⟨x,y,fx,fy,same,fun e => diff (e.trans same.symm)⟩
  · have eq : color y = color p := by
      cases a : color x <;> cases b : color y <;> cases c : color p <;> simp_all
    exact ⟨y,x,fy,fx,eq,same⟩

private theorem active_same (p x : V) (xb : x ∈ base) (diff : x ≠ p) (col : color x = color p) :
    x ∈ Fanout.activeAfter p := by
  have geo : ∀ a b : V, b ∈ base → b ≠ a → color b = color a → b ∈ Fanout.activeAfter a := by decide +kernel
  exact geo p x xb diff col

private theorem raw_reader (C : AndCountCircuit 42) (x : V) (s : Slot C) (rx : x ∈ raw C s) :
    s.1 ∈ readers C x := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases h : s.2 <;> first | exact Or.inl (by simpa [raw,vars,h] using rx) |
    exact Or.inr (by simpa [raw,vars,h] using rx)

private theorem small_support (C : AndCountCircuit 42) (p : V) (H : Finset V)
    (members : ∀ x ∈ H, x ∈ base ∧ color x = color p)
    (i : Fin C.size) (st : Fanout.starAt C p i) (absent : i ∉ readers C p) :
    (H.filter fun x => i ∈ readers C x).card ≤ 4 := by
  obtain ⟨w,cw,b,slots⟩ := st
  have geom : ∀ a w : V, w ∈ centersAfter a →
      color w ≠ color a ∧ (hood base w).card = 4 := by decide +kernel
  obtain ⟨col,degree⟩ := geom p w cw
  apply (Finset.card_le_card (t := hood base w) _).trans degree.le
  intro x hx
  obtain ⟨inH,r⟩ := Finset.mem_filter.mp hx
  obtain ⟨xb,xc⟩ := members x inH
  have active := active_same p x xb (fun e => absent (e ▸ r)) xc
  have left : x ∉ vars C i b := fun h => col ((slots x active).1 h ▸ xc)
  have right : x ∈ vars C i (!b) := by
    have lr := (Finset.mem_filter.mp r).2
    cases b <;> simp_all [vars]
  have leaf := (slots x active).2 right
  exact Finset.mem_filter.mpr ⟨xb,(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp leaf).2).2⟩

private theorem must_read (C : AndCountCircuit 42) (H : Finset V) (p : V)
    (members : ∀ x ∈ H, x ∈ base ∧ color x = color p)
    (large : 12 ≤ H.card) (stars : ∀ x ∈ H, ∀ i ∉ readers C x, Fanout.starAt C x i)
    (s : Slot C) (a b : ↥base) (ar : a.val ∈ raw C s) (br : b.val ∈ raw C s)
    (ac : color a = color p) (bc : color b ≠ color p) :
    ∀ x ∈ H, s.1 ∈ readers C x := by
  classical
  have off (x) (hx : x ∈ H) (miss : adjb x b = false) : s.1 ∈ readers C x := by
    by_contra free
    obtain ⟨w,hw,t,which⟩ := stars x hx _ free
    have xc := (members _ hx).2
    have na : a.val ≠ x := fun e => free (e ▸ raw_reader C _ s ar)
    have nb : b.val ≠ x := fun e => bc (e ▸ xc)
    have ax := active_same x a a.property na (ac.trans xc.symm)
    have bx : b.val ∈ Fanout.activeAfter x := by
      simp [Fanout.activeAfter,(Finset.mem_filter.mp b.property).2,nb,miss]
    by_cases same : s.2 = t
    · have aw := (which a ax).1 (same ▸ ar)
      have bw := (which b bx).1 (same ▸ br)
      exact bc ((bw.trans aw.symm) ▸ ac)
    · have flip : s.2 = !t := by cases h : s.2 <;> cases t <;> simp_all
      have aw := (which a ax).2 (flip ▸ ar)
      have bw := (which b bx).2 (flip ▸ br)
      have uniform : ∀ z w u : V, w ∈ centersAfter z → u ∈ leavesAfter z w → color u = color z := by decide +kernel
      exact bc ((uniform x w b hw bw).trans xc)
  let seen := H.filter fun x => s.1 ∈ readers C x
  have all : H ⊆ seen ∪ hood base b := by
    intro x hx
    cases edge : adjb x b with
    | true => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(members _ hx).1,(symmetric b x).trans edge⟩)
    | false => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,off x hx edge⟩)
  have deg : ∀ u ∈ base, (hood base u).card = 4 := by decide +kernel
  have count := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  rw [deg b b.property] at count
  intro x hx
  by_contra free
  have bound := small_support C x H (fun z hz => ⟨(members z hz).1,((members z hz).2).trans (members x hx).2.symm⟩)
    s.1 (stars x hx _ free) free
  change seen.card ≤ 4 at bound
  omega

theorem no_three (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 14)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (zero : ∀ x i, C.gateVal {x} i = false)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ base)) (p : V) (pb : p ∈ base) :
    (readers C p).card ≤ 2 := by
  classical
  have cap := read_cap C wf size ev
  by_contra! many
  have three : (readers C p).card = 3 := by have := cap p pb; omega
  let H := base.filter fun x => color x = color p ∧ (readers C x).card = 3
  have member (x) (hx : x ∈ H) := Finset.mem_filter.mp hx
  have safe (a : V) : Fanout.protectedOrdinary C a := by
    intro U ok
    rw [ev,Finset.inter_eq_left.mpr (show U ⊆ base from fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ok x hx).1⟩)]
    rfl
  have pop (x) (hx : x ∈ H) := Fanout.large_population C wf size x (Finset.mem_filter.mp (member x hx).1).2
    (member x hx).2.2 dis (zero x) (safe x)
  have ph : p ∈ H := Finset.mem_filter.mpr ⟨pb,rfl,three⟩
  have large : 12 ≤ H.card := by
    have eq : (base.filter fun x => (x.val < 21 ↔ p.val < 21) ∧ 3 ≤ (readers C x).card) = H := by
      ext x
      simp only [H,Finset.mem_filter]
      constructor
      · rintro ⟨xb,side,n⟩
        exact ⟨xb,by simp [color,side],Nat.le_antisymm (cap x xb) n⟩
      · rintro ⟨xb,side,n⟩
        exact ⟨xb,by simpa [color] using side,n.ge⟩
    exact eq ▸ (pop p ph).1
  obtain ⟨f,pr,four⟩ := four_slots C wf size dis ev
  have all (s) (hs : s ∈ matched f) : ∀ x ∈ H, s.1 ∈ readers C x := by
    obtain ⟨a,b,fa,fb,ac,bc⟩ := slot_pair pr s hs p
    exact must_read C H p (fun x h => ⟨(member x h).1,(member x h).2.1⟩) large
      (fun x hx => (pop x hx).2) s a b (fa ▸ (pr a).1.1) (fb ▸ (pr b).1.1) ac bc
  have inj {s t : Slot C} (hs : s ∈ matched f) (ht : t ∈ matched f) (eq : s.1 = t.1) : s = t := by
    by_contra diff
    obtain ⟨a,_,fa,_,ac,_⟩ := slot_pair pr s hs p
    obtain ⟨b,_,fb,_,bc,_⟩ := slot_pair pr t ht p
    have sides : s.2 ≠ t.2 := fun same => diff (Prod.ext eq same)
    have sub : H ⊆ {a.val,b.val} := by
      intro x hx
      have read := (Finset.mem_filter.mp (all s hs x hx)).2
      have either : x ∈ raw C s ∨ x ∈ raw C t := by
        cases l : s.2 <;> cases r : t.2 <;>
          simp only [raw,vars,l,r,Bool.false_eq_true,ite_false,ite_true,eq] at * <;> tauto
      rcases either with ax | bx
      · exact Finset.mem_insert.mpr (Or.inl ((pr a).1.2 x (member x hx).1 (fa.symm ▸ ax) ((member x hx).2.1.trans ac.symm)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          ((pr b).1.2 x (member x hx).1 (fb.symm ▸ bx) ((member x hx).2.1.trans bc.symm))))
    have le := Finset.card_le_card sub
    have upper := Finset.card_insert_le a.val ({b.val} : Finset V)
    simp only [Finset.card_singleton] at upper
    omega
  let assign (s : ↥(matched f)) : ↥(readers C p) := ⟨s.val.1,all s s.property p ph⟩
  have bound := Fintype.card_le_of_injective assign (by
    intro s t eq
    exact Subtype.ext (inj s.property t.property (congrArg Subtype.val eq)))
  simp only [Fintype.card_coe,three] at bound
  omega

end H2Pairs


namespace H2Triangles

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots
open PEqualNP.Outside.L_meta_5060.H4Packing

private abbrev V3 := Fin 3

def flip {C : AndCountCircuit 42} (s : Slot C) : Slot C := (s.1,!s.2)

theorem flip_twice {C : AndCountCircuit 42} (s : Slot C) : flip (flip s) = s := by simp [flip]

private theorem distinct_others : ∀ i : V3, ∃ j k : V3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide +kernel
private theorem third : ∀ i j : V3, i ≠ j → ∃ k : V3, k ≠ i ∧ k ≠ j := by decide +kernel

private theorem common_unique (a b x y : V) (ab : a ≠ b)
    (ax : adjb a x = true) (bx : adjb b x = true) (ay : adjb a y = true) (byy : adjb b y = true) : x = y := by
  let S := hood Finset.univ a ∩ hood Finset.univ b
  have le := Finset.card_le_one.mp (common_bound Finset.univ a b ab)
  exact le x (by simp [hood,ax,bx]) y (by simp [hood,ay,byy])

private theorem birth_faces (C : AndCountCircuit 42) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) (hv : v ∈ A) (s t : Slot C) (two : onlyTwo C v s t) :
    ∀ w ∈ hood A v, w ∈ raw C (flip s) ∨ w ∈ raw C (flip t) := by
  intro w hw
  have out := Finset.eq_empty_iff_forall_notMem.mpr (no_output C A ev)
  have yes : C.eval {v,w} = true := (ev _).mpr ⟨v,by simp [hv],w,by simp [(Finset.mem_filter.mp hw).1],
    (Finset.mem_filter.mp hw).2⟩
  obtain ⟨i,b,vr,wr⟩ := bare_birth C out dis v w yes
  have hit : w ∈ raw C (flip (i,b)) := wr
  rcases two (i,b) vr with eq | eq
  · exact Or.inl (eq ▸ hit)
  · exact Or.inr (eq ▸ hit)

def block (C : AndCountCircuit 42) (A : Finset V) (s : Slot C) (c : Bool) :=
  A.filter fun z => color z = c ∧ z ∈ raw C s

def wide (C : AndCountCircuit 42) (A : Finset V) (s : Slot C) := ∀ c, 2 ≤ (block C A s c).card

private theorem tight_side (C : AndCountCircuit 42) (wf : C.WellFormed) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (a x : V3 → V) (s : V3 → Slot C) (t : Slot C) (ai : Function.Injective a) (xi : Function.Injective x)
    (act : ∀ i, a i ∈ A) (colored : ∀ i, color (a i) ≠ color (x i))
    (mates : ∀ i, x i ∈ raw C (s i)) (all : ∀ i, a i ∈ raw C t)
    (two : ∀ i, onlyTwo C (a i) (s i) t) (degree : ∀ i, 1 < (hood A (a i)).card) :
    (∀ z ∈ raw C t, ∃ i, a i = z) ∧ ∀ i, adjb (a i) (x i) = false := by
  have inc (i) (z) (ne : a i ≠ z) (zt : z ∈ raw C t) :=
    companion_incidence C wf dis A ev (a i) z (x i) (s i) t (act i) ne (colored i) (mates i) zt (two i) (degree i)
  have edges (i j : V3) (ne : i ≠ j) := inc i (a j) (fun e => ne (ai e)) (all j)
  constructor
  · intro z zt
    by_contra! none
    have eq := common_unique z (a 0) (x 1) (x 2) (none 0).symm (inc 1 z (none 1) zt) (edges 1 0 (by decide))
      (inc 2 z (none 2) zt) (edges 2 0 (by decide))
    exact (by decide : (1 : V3) ≠ 2) (xi eq)
  · intro i
    obtain ⟨j,k,ji,ki,jk⟩ := distinct_others i
    apply Bool.eq_false_iff.mpr
    intro diag
    have eq := common_unique (a i) (a j) (x i) (x k) (fun e => ji (ai e).symm) diag (edges i j ji.symm)
      (edges k i ki) (edges k j jk.symm)
    exact ki (xi eq).symm

private theorem two_outer (C : AndCountCircuit 42) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (v : V) (hv : v ∈ A) (s t : Slot C) (two : onlyTwo C v s t)
    (degree : 4 ≤ (hood A v).card) (x : V3 → V) (i : V3)
    (cover : ∀ z ∈ raw C (flip t), ∃ j, x j = z) (miss : adjb v (x i) = false) :
    2 ≤ (block C A (flip s) (!(color v))).card := by
  let N := hood A v
  let D := raw C (flip t)
  let J := Finset.univ.erase i
  have small : (N ∩ D).card ≤ 2 := by
    have sub : N ∩ D ⊆ J.image x := by
      intro z hz
      obtain ⟨j,rfl⟩ := cover z (Finset.mem_inter.mp hz).2
      have ne : j ≠ i := by rintro rfl; have yes := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2; simp_all
      exact Finset.mem_image.mpr ⟨j,by simp [J,ne],rfl⟩
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    simpa [J] using le
  have outside : N \ D ⊆ block C A (flip s) (!(color v)) := by
    intro z hz
    obtain ⟨zn,no⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨za,hit⟩ := Finset.mem_filter.mp zn
    have diff := cross v z hit
    have opp : color z = !(color v) := by cases h : color v <;> cases r : color z <;> simp_all
    exact Finset.mem_filter.mpr ⟨za,opp,(birth_faces C A ev dis v hv s t two z zn).resolve_right no⟩
  have sum := Finset.card_sdiff_add_card_inter N D
  have bound := Finset.card_le_card outside
  change 4 ≤ N.card at degree
  omega

theorem triple_wide (C : AndCountCircuit 42) (wf : C.WellFormed) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (a x : V3 → V) (s : V3 → Slot C) (t : Slot C)
    (ai : Function.Injective a) (xi : Function.Injective x) (si : Function.Injective s)
    (act : ∀ i, a i ∈ A) (mx : ∀ i, x i ∈ A) (col : ∀ i, color (a i) ≠ color (x i))
    (m : ∀ i, a i ∈ raw C (s i) ∧ x i ∈ raw C (s i)) (pure : ∀ i, pureAt C A (a i) t)
    (two : ∀ i, onlyTwo C (a i) (s i) t) (capX : ∀ i, (readers C (x i)).card ≤ 2)
    (da : ∀ i, 4 ≤ (hood A (a i)).card) (dx : ∀ i, 4 ≤ (hood A (x i)).card) :
    (∀ z ∈ raw C t, ∃ i, a i = z) ∧ ∀ i, wide C A (flip (s i)) := by
  have adeg (i) : 1 < (hood A (a i)).card := by have := da i; omega
  have xdeg (i) : 1 < (hood A (x i)).card := by have := dx i; omega
  have same (i j) := (pure j).2 _ (act i) (pure i).1
  have edges (i j : V3) (ne : i ≠ j) := companion_incidence C wf dis A ev (a i) (a j) (x i) _ _
    (act i) (fun e => ne (ai e)) (col i) (m i).2 (pure j).1 (two i) (adeg i)
  have distinct (i j : V3) (ne : i ≠ j) : (s i).1 ≠ (s j).1 := by
    obtain ⟨k,ki,kj⟩ := third i j ne
    exact private_gates_distinct C wf dis A ev _ _ _ _ _ t (fun e => ne (si e))
      (fun e => ki (ai e).symm) (fun e => kj (ai e).symm) (same i j) (act i) (act j)
      (adeg i) (adeg j) (pure k).1 (two i) (two j)
  have on (i) : x i ∈ raw C (flip t) := by
    by_contra absent
    obtain ⟨j,k,ji,ki,jk⟩ := distinct_others i
    have face (u : V3) (ui : u ≠ i) : x i ∈ raw C (flip (s u)) :=
      (birth_faces C A ev dis (a u) (act u) _ t (two u) _ (Finset.mem_filter.mpr ⟨mx i,edges i u ui.symm⟩)).resolve_right absent
    have sub : {(s i).1,(s j).1,(s k).1} ⊆ readers C (x i) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨readerMem C _ (m i).2,readerMem C (flip (s j)) (face j ji),readerMem C (flip (s k)) (face k ki)⟩
    have h := (Finset.card_le_card sub).trans (capX i)
    simp [distinct i j ji.symm,distinct i k ki.symm,distinct j k jk] at h
  have different (i) : s i ≠ flip t := by
    intro eq
    have a1 : a i ∈ raw C t := (pure i).1
    have a2 : a i ∈ raw C (flip t) := eq ▸ (m i).1
    have bad := leftRight C dis (a i) t.1 t.2 (!t.2) a1 a2
    cases h : t.2 <;> simp_all
  have xTwo (i) := only_two C dis (x i) _ _ (different i) (m i).2 (on i) (capX i)
  obtain ⟨onlyA,miss⟩ := tight_side C wf A ev dis a x s t ai xi act col (fun i => (m i).2) (fun i => (pure i).1) two adeg
  obtain ⟨onlyX,rev⟩ := tight_side C wf A ev dis x a s (flip t) xi ai mx (fun i => (col i).symm)
    (fun i => (m i).1) on xTwo xdeg
  refine ⟨onlyA,?_⟩
  intro i c
  have left := two_outer C A ev dis (a i) (act i) (s i) t (two i) (da i) x i onlyX (miss i)
  have right := two_outer C A ev dis (x i) (mx i) (s i) (flip t) (xTwo i) (dx i) a i (by simpa only [flip_twice] using onlyA) (rev i)
  have d := col i
  cases h : color (a i) <;> cases r : color (x i) <;> cases c <;> simp_all

end H2Triangles


namespace H2Fifteen

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates
open PEqualNP.Outside.L_meta_5060.SlotPivot
open PEqualNP.Outside.L_meta_5060.H4Slots
open PEqualNP.Outside.L_meta_5060.H4Packing
open PEqualNP.Outside.L_meta_5060.H2Triangles

noncomputable def groupAt {A : Finset V} {C : AndCountCircuit 42} (f g : ↥A → Slot C) (s : Slot C) : Finset ↥A := by
  classical
  exact Finset.univ.filter fun v => sharedAt f v ∧ g v = s

noncomputable def destination {A : Finset V} {C : AndCountCircuit 42} (f g : ↥A → Slot C) (v : ↥A) : Slot C := by
  classical
  exact if sharedAt f v then (if 3 ≤ (groupAt f g (g v)).card then flip (f v) else g v) else f v

private theorem crowded (C : AndCountCircuit 42) (wf : C.WellFormed) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (few : ∀ v ∈ A, (readers C v).card ≤ 2) (degree : ∀ v ∈ A, 4 ≤ (hood A v).card)
    (f g : ↥A → Slot C) (pr : ∀ v, preferred C A v (f v)) (pu : ∀ v : ↥A, pureAt C A v (g v))
    (t : Slot C) (dense : 3 ≤ (groupAt f g t).card) : ∀ v ∈ groupAt f g t, wide C A (flip (f v)) := by
  classical
  let E := groupAt f g t
  obtain ⟨B,sub,num⟩ := Finset.exists_subset_card_eq dense
  let a := B.orderEmbOfFin num
  have mem (i : Fin 3) : a i ∈ E := sub (B.orderEmbOfFin_mem num i)
  have share (i) : sharedAt f (a i) := (Finset.mem_filter.mp (mem i)).2.1
  have gs (i) : g (a i) = t := (Finset.mem_filter.mp (mem i)).2.2
  have pure (i) : pureAt C A (a i) t := gs i ▸ pu (a i)
  choose x ne eq using (fun i => share i)
  have col (i) := mate_color pr (ne i) (eq i)
  have same (i j) := (pure j).2 _ (a i).property (pure i).1
  have fi : Function.Injective (fun i => f (a i)) := by
    intro i j eq
    by_contra diff
    exact mate_color pr (fun h => diff (a.injective h)) eq (same j i)
  have xi : Function.Injective x := fun i j e => fi ((eq i).symm.trans ((congrArg f e).trans (eq j)))
  have reads (i) := only_two C dis (a i) (f (a i)) t
    (fun e => pure_unused pr pu _ (share i) _ (e.trans (gs i).symm))
    (pr _).1.1 (pure i).1 (few _ (a i).property)
  obtain ⟨cover,wide⟩ := triple_wide C wf A ev dis (fun i => (a i).val) (fun i => (x i).val) (fun i => f (a i)) t
    (Subtype.val_injective.comp a.injective) (Subtype.val_injective.comp xi) fi (fun i => (a i).property)
    (fun i => (x i).property) col (fun i => ⟨(pr _).1.1,eq i ▸ (pr _).1.1⟩)
    pure reads (fun i => few _ (x i).property) (fun i => degree _ (a i).property) (fun i => degree _ (x i).property)
  intro v hv
  have atT : g v = t := (Finset.mem_filter.mp hv).2.2
  obtain ⟨i,same⟩ := cover v (atT ▸ (pu v).1)
  exact (Subtype.ext same : a i = v) ▸ wide i

private theorem primary_cap {A : Finset V} {C : AndCountCircuit 42} (f : ↥A → Slot C)
    (pr : ∀ v, preferred C A v (f v)) (s : Slot C) : (primaryFiber f s).card ≤ 2 := by
  let c : ↥(primaryFiber f s) → Bool := fun u => color u.val.val
  have inj : Function.Injective c := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    exact mate_color pr ne ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) eq.symm
  simpa using Fintype.card_le_of_injective c inj

private theorem wide_not_private {A : Finset V} {C : AndCountCircuit 42} {s : Slot C}
    (w : wide C A s) (v : ↥A) (pr : privateAt C A v s) : False := by
  have sub : block C A s (color v) ⊆ {v.val} := by
    intro x hx
    obtain ⟨xa,xc,xs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_singleton.mpr (pr.2 x xa xs xc)
  have h := Finset.card_le_card sub
  have many := w (color v)
  simp only [Finset.card_singleton] at h
  omega

private theorem wide_not_pure {A : Finset V} {C : AndCountCircuit 42} {s : Slot C}
    (w : wide C A s) (v : ↥A) (pu : pureAt C A v s) : False := by
  have enough := w (!(color v))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (block C A s (!(color v))).card by omega)
  obtain ⟨xa,xc,xs⟩ := Finset.mem_filter.mp hx
  have bad := xc.symm.trans (pu.2 _ xa xs)
  cases h : color v <;> simp_all

theorem two_read_bound (C : AndCountCircuit 42) (wf : C.WellFormed) (A : Finset V)
    (ev : ∀ U, C.eval U = true ↔ edgeOn (U ∩ A)) (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (few : ∀ v ∈ A, (readers C v).card ≤ 2) (degree : ∀ v ∈ A, 4 ≤ (hood A v).card) :
    A.card ≤ 2 * C.size := by
  classical
  have strict (v) (hv : v ∈ A) : (readers C v).card < (hood A v).card := by
    have := few v hv; have := degree v hv; omega
  choose f pr using preferred_exists C wf dis A ev strict
  have existsPure (v : ↥A) : ∃ s, pureAt C A v s :=
    pure_exists C wf dis A ev v v.property (Finset.card_pos.mp (by have := degree v v.property; omega))
  choose g pu using existsPure
  let d := destination f g
  have shareWide (v : ↥A) (h : sharedAt f v) (many : 3 ≤ (groupAt f g (g v)).card) :
      wide C A (flip (f v)) := crowded C wf A ev dis few degree f g pr pu (g v) many v
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,rfl⟩)
  have cap (s : Slot C) : (primaryFiber f s).card + (primaryFiber d s).card ≤ 2 := by
    let P := primaryFiber f s
    let K := primaryFiber d s
    have placed (v) (h : v ∈ K) : d v = s := (Finset.mem_filter.mp h).2
    change P.card + K.card ≤ 2
    by_cases present : P.Nonempty
    · obtain ⟨u,hu⟩ := present
      have us : f u = s := (Finset.mem_filter.mp hu).2
      have single (v) (h : v ∈ K) : ¬sharedAt f v ∧ f v = s := by
        have dv := placed v h
        by_cases sh : sharedAt f v
        · by_cases many : 3 ≤ (groupAt f g (g v)).card
          · have ds : flip (f v) = s := by simpa [d,destination,sh,many] using dv
            exact (wide_not_private (ds ▸ shareWide v sh many) u (us ▸ (pr u).1)).elim
          · have ds : g v = s := by simpa [d,destination,sh,many] using dv
            exact (pure_unused pr pu v sh u (us.trans ds.symm)).elim
        · exact ⟨sh,by simpa [d,destination,sh] using dv⟩
      by_cases has : K.Nonempty
      · obtain ⟨v,hv⟩ := has
        have only (z : ↥A) (e : f z = s) : z = v := by
          by_contra ne
          exact (single v hv).1 ⟨z,ne,e.trans (single v hv).2.symm⟩
        have leP : P.card ≤ 1 := Finset.card_le_one.mpr (fun _ hx _ hy =>
          (only _ (Finset.mem_filter.mp hx).2).trans (only _ (Finset.mem_filter.mp hy).2).symm)
        have leK : K.card ≤ 1 := Finset.card_le_one.mpr (fun _ hx _ hy =>
          (only _ (single _ hx).2).trans (only _ (single _ hy).2).symm)
        omega
      · simpa [Finset.not_nonempty_iff_eq_empty.mp has] using primary_cap f pr s
    · have emp := Finset.not_nonempty_iff_eq_empty.mp present
      rw [emp,Finset.card_empty,Nat.zero_add]
      have shared (v) (h : v ∈ K) : sharedAt f v := by
        by_contra n
        have fs : f v = s := by simpa [d,destination,n] using placed v h
        exact present ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fs⟩⟩
      by_cases w : wide C A s
      · apply (Finset.card_le_card (t := primaryFiber f (flip s)) _).trans (primary_cap f pr _)
        intro v hv
        have sh := shared v hv
        have dv := placed v hv
        by_cases many : 3 ≤ (groupAt f g (g v)).card
        · have e : flip (f v) = s := by simpa [d,destination,sh,many] using dv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←e,flip_twice]⟩
        · have e : g v = s := by simpa [d,destination,sh,many] using dv
          exact (wide_not_pure w v (e ▸ pu v)).elim
      · have fits (v) (hv : v ∈ K) : v ∈ groupAt f g s ∧ (groupAt f g s).card ≤ 2 := by
          have sh := shared v hv
          have dv := placed v hv
          by_cases many : 3 ≤ (groupAt f g (g v)).card
          · have e : flip (f v) = s := by simpa [d,destination,sh,many] using dv
            exact (w (e ▸ shareWide v sh many)).elim
          · have e : g v = s := by simpa [d,destination,sh,many] using dv
            rw [e] at many
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sh,e⟩,by omega⟩
        by_cases h : K.Nonempty
        · obtain ⟨v,hv⟩ := h
          exact (Finset.card_le_card (fun _ hx => (fits _ hx).1)).trans (fits v hv).2
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun s _ => cap s)
  simp only [Finset.sum_add_distrib] at bound
  simp [primaryFiber,Finset.sum_card_fiberwise_eq_card_filter,Slot] at bound
  omega

theorem base_fifteen : Floor 15 base := by
  intro C wf ev
  by_contra! small
  have lower := H2Ordinary.base_fourteen C wf ev
  obtain ⟨D,ds,dw,copy,dis,zero⟩ : ∃ D : AndCountCircuit 42, D.size = C.size ∧ D.WellFormed ∧
      (∀ U, D.eval U = C.eval U) ∧ (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧
      ∀ v i, D.gateVal {v} i = false := by
    obtain ⟨dw,copy,dis,zero⟩ := clean_semantics C wf
    exact ⟨_,by rfl,dw,copy,dis,zero⟩
  have size : D.size = 14 := by omega
  have sem (U) : D.eval U = true ↔ edgeOn (U ∩ base) := (copy U) ▸ ev U
  have lim := two_read_bound D dw base sem dis (H2Pairs.no_three D dw size dis zero sem) (by decide +kernel)
  have num : base.card = 30 := by decide +kernel
  omega

end H2Fifteen


namespace PlanePins

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.Certificates

def fullPair (p l : V) := pin (pin Finset.univ p) l

private def word (d : Nat) : Nat :=
  match d with
  | 1 => 4707973897876518275756807182105570957375017328147580252423146288555550842944
  | 2 => 3228896805464094313354621524239446837254850252390737446927973314004384817344
  | 3 => 2423468147840281959219728199604072665993860362225348088338714766825249338560
  | 4 => 4336845772466412390590912753523539800855540977577551191599967526890180203008
  | 6 => 4348857890874131791230017512785448715471910990588304123814457452024471753088
  | 8 => 3229151717872644265949245776559017017587366812063593798266120900762544149248
  | 9 => 2437409736015414784151604184027527811483821604502262144430554393955413562176
  | 10 => 2439143814426463139818371084748126846536297918355466740804124107302968271552
  | 11 => 3226879324967111254715574870319212154548456712615339919137479826447871534016
  | 12 => 4677739847462260907713927359572652520477747269820359125943222959753151972096
  | 13 => 2428465026741308481361986888592734886227638266293515369287957226508395794944
  | 14 => 3227302129681950696901166658894621524315607478782983375332084782941849838144
  | 15 => 2437238979386292421817381980548862874933689201003896243089706436057996784256
  | 16 => 3009702496434600756944699019428875637696920438999074008623492750986544723200
  | 18 => 4358047922710581200302632182855663766364250281066701395664589949699196245184
  | 19 => 4342011291312040295330989641641095467641360947286761963023019213427656967040
  | _ => 4707973897876518275756807182105570957375017328147580252423146288555550842944

private def fix (d : Fin 21) (x : V) : V := Fin.ofNat 42 ((word d.val >>> (6*x.val)) % 64)

private def shift (t : Fin 21) (x : V) : V :=
  Fin.ofNat 42 ((x.val + t.val) % 21 + (if x.val < 21 then 0 else 21))

private def offset (p l : V) := Fin.ofNat 21 (l.val + 21 - p.val)

private def move (p l x : V) := shift (Fin.ofNat 21 p.val) (fix (offset p l) x)

private theorem reflected (p l : V) (x y : V) :
    adjb (move p l x) (move p l y) = adjb x y := by
  have f : ∀ (d : Fin 21) (a b : V), adjb (fix d a) (fix d b) = adjb a b := by decide +kernel
  have s : ∀ (d : Fin 21) (a b : V), adjb (shift d a) (shift d b) = adjb a b := by decide +kernel
  simp only [move,s,f]

private theorem move_inj (p l : V) : Function.Injective (move p l) := by
  have f : ∀ d, ∀ x y, fix d x = fix d y → x = y := by decide +kernel
  have s : ∀ d, ∀ x y, shift d x = shift d y → x = y := by decide +kernel
  exact fun _ _ h => f _ _ _ (s _ _ _ h)

private theorem endpoints : ∀ p l : V, p.val < 21 → 21 ≤ l.val → adjb p l = false →
    move p l 0 = p ∧ move p l 22 = l := by decide +kernel

private theorem point_frame (p l : V) (pc : p.val < 21) (lc : 21 ≤ l.val) (off : adjb p l = false) :
    ∃ g : V ≃ V, (∀ x, g x ∈ fullPair p l ↔ x ∈ base) ∧ ∀ x y, adjb (g x) (g y) = adjb x y := by
  classical
  let g := Equiv.ofBijective (move p l) (⟨move_inj p l,Finite.surjective_of_injective (move_inj p l)⟩)
  refine ⟨g,?_,reflected p l⟩
  obtain ⟨hp,hl⟩ := endpoints p l pc lc off
  intro x
  change move p l x ∈ fullPair p l ↔ _
  have ix (y : V) : move p l x = move p l y ↔ x = y := ⟨fun h => move_inj p l h, congrArg _⟩
  have ep : move p l x = p ↔ x = 0 := (congrArg (move p l x = ·) hp) ▸ ix 0
  have el : move p l x = l ↔ x = 22 := (congrArg (move p l x = ·) hl) ▸ ix 22
  have ap : adjb p (move p l x) = adjb 0 x := (congrArg (adjb · (move p l x)) hp) ▸ reflected p l 0 x
  have al : adjb l (move p l x) = adjb 22 x := (congrArg (adjb · (move p l x)) hl) ▸ reflected p l 22 x
  simp only [fullPair,pin,Finset.mem_filter,Finset.mem_univ,true_and,base,Anchor.inner,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',ne_eq,ep,el,ap,al]
  tauto

private theorem frame (v w : V) (colors : (v.val < 21) ≠ (w.val < 21)) (off : adjb v w = false) :
    ∃ g : V ≃ V, (∀ x, g x ∈ fullPair v w ↔ x ∈ base) ∧ ∀ x y, adjb (g x) (g y) = adjb x y := by
  by_cases pc : v.val < 21
  · exact point_frame v w pc (by by_contra! h; exact colors (propext ⟨fun _ => h,fun _ => pc⟩)) off
  · have wc : w.val < 21 := by by_contra h; exact colors (propext ⟨fun hv => (pc hv).elim,fun hw => (h hw).elim⟩)
    have comm : fullPair v w = fullPair w v := by ext z; simp only [fullPair,pin,Finset.mem_filter]; tauto
    have sym : ∀ x y : V, adjb x y = adjb y x := by decide +kernel
    rw [comm]
    exact point_frame w v wc (by omega) ((sym _ _).trans off)

theorem antiflag_floor (k : Nat) (floor : Floor k base) (v w : V)
    (colors : (v.val < 21) ≠ (w.val < 21)) (off : adjb v w = false) : Floor k (fullPair v w) := by
  obtain ⟨g,mask,adj⟩ := frame v w colors off
  exact FloorOrbits.induced_floor_transport _ _ g mask (fun x _ y _ => adj x y) k floor

theorem antipin_eleven (p l x : V) (colors : (p.val < 21) ≠ (l.val < 21))
    (off : adjb p l = false) (hx : x ∈ fullPair p l) : Floor 11 (pin (fullPair p l) x) := by
  obtain ⟨g,mask,adj⟩ := frame p l colors off
  obtain ⟨v,rfl⟩ := g.surjective x
  apply FloorOrbits.induced_floor_transport _ _ g _ (fun a _ b _ => adj a b) 11 (H2Ordinary.per_pin v ((mask v).mp hx))
  intro z
  simp only [pin,Finset.mem_filter,mask,ne_eq,Equiv.apply_eq_iff_eq,adj]

private def sameRow (v : Nat) : Nat :=
  match v with
  | 0 => 151985953518295037497557077606142510315927162593693073767668727598142812160
  | 1 => 266859064764022588521542065174011102089734438355187888738437040737578123415
  | 2 => 37112849114525645645030264015987041220970017757710773999788143041984692440
  | 3 => 37112849114524829621756024972997370119227182129843882794703100338313990230
  | 4 => 151985953518295037497557077606142510315927162593693073767644520746958024790
  | 5 => 37112849114525645645005944628741854996411108442094375026164901100166672535
  | 6 => 37112849114524829621756024972997370119227182129843783625006961518873247830
  | 7 => 37112849114524829621756024972997370119227182129437683719312586378721194070
  | 8 => 37112849114524829621756024972997370119227180466052469995152012316999512150
  | 9 => 37112849114524829621756024972997370119220367240217055833440655504990367830
  | 10 => 37112849114524829621756024972997370091313394218360649463723153515535233110
  | 11 => 37112849114524829621756024972997255784351896694520159100835004707303419990
  | 12 => 37112849114524829621756024972529054470058039043871632710977486189796880470
  | 13 => 37112849114524829621756023054776471122417101987507539854581638483011006550
  | 14 => 151985953518295037497524901186095033157279990268415992080707982587276652630
  | 15 => 37112849114525645612823538270558188970885820871937882194382731131054813335
  | 16 => 151985953521636928898478744281006877383398941712397568202326653529981026390
  | 17 => 37112849113986122473747724030409405059696986305963961497569124466492534935
  | 18 => 37112846902966704582055104316718788762148103433046879383171765440892207190
  | 19 => 37103790572444667006785016855928131523320840049317909162349450968378732630
  | 20 => 9060754178758700506777457396081286850020295455884674149371554277453910
  | 21 => 18033827361552464211655616009053303313809402274774455574614258912719396101529374352547509000488166969559532487523044765581753339133791612865038010810368
  | 22 => 17240644074353005171938504072214708908025186152811323204566473052212480251424028253724354071413176424384150621235586898507979370956823550634353038983168
  | 23 => 17202284028142533066654729208137528984133634587912768927466166210393924972416574488559564972356592053274184280332245090371740049514065266336077350699008
  | 24 => 17202284028142533066654729208137528984133634587912768927466165542154679424588577656951061476560638986729950800454804448048499741768370944446974436311040
  | 25 => 17202284028142533066654729208137528984133634587912768927463428434204915610041879922779580781639394908221930453769281715268152397707853004758720666664960
  | 26 => 17202287200192695811106833442399890497626678549781124510783072478916690142048275450175668580392046797608521999093688046937364464221332036266513966039040
  | 27 => 18033418362190757434710044553256402329539397752885687433220059806310513099590525070033019018916945718368003157594793308847763122456225358653260038144000
  | 28 => 17202287249732162551961202348601994974324874283979869475760674832741362313274313751721612224234694555138220136372108154182447015627835020889422705983488
  | 29 => 18033418362190757434710044553256402329539396982252420418930216027403804402534070405978264513798236869316049401282541454152358270320418492324903458439168
  | 30 => 17202284028142533066654729208137528984130478146681520895607882748635024290847437158965667247889874609275072808814291966988234266131202235187103321292800
  | 31 => 17202284028142533066654729208137528971204851304720830435937106177697485879550035265663328297967314308474890015817614456161778571290621984652156343418880
  | 32 => 17202284028142533066654729208137476027837306633732707624436271617540155132172245208224481263381512775492956579839074947258238120848113685183812180377600
  | 33 => 17202284028142533066654729207920619994374334266381671717017913213113413872744169938707027599938433681493602811741246478356553108334119062846120363294720
  | 34 => 17202284028142533066654728319678306930039517596538594931421888681181215255347865995216822137086464660140568683035837857054741851012145967660437591818240
  | 35 => 17202284028142533066651090079163995414630437919296081130105405886895678400086913459335246295421353198112777505682125004835831860210348087103805624156160
  | 36 => 17202284028142533051748856932544028299040079933959550937791880493336719251225326488400598835124804732280115064874282316180509536046229327139266080276480
  | 37 => 17202284028142472012201888377158722840933771995531883221591868475840045514165093540084601460462288681694757515950629583980269759815788512385294349107200
  | 38 => 17202287199942430701557370077845947324094680828512478728693490762344411424249617241422336822044238251939641645304380367845103999987450917002827519754240
  | 39 => 18033417337867014362275093631169811303656703679126967803541621373900047545062192739846097333499554408120865061959316143649198171781746032663508906147840
  | 40 => 17198088398090908373095752341460686968618708472009027206239411503603372660195256311317958338393587875131573290348618830235077995505718400868526587904000
  | 41 => 4199826675856689357848511801762139300961550062678655384149327449202411232342504364215625354902863904118847904957015652785167754273607417331930103808
  | _ => 0

private def witness (v x : V) (offset : Nat) :=
  Fin.ofNat 42 ((sameRow v.val >>> (12*x.val+offset)) % 64)

private theorem same_witness : ∀ v x : V, v ≠ x → (v.val < 21 ↔ x.val < 21) →
    let w := witness v x 0
    let z := witness v x 6
    (v.val < 21) ≠ (w.val < 21) ∧ w ∈ fullPair v x ∧ z ∈ fullPair v x ∧ adjb w z = true := by decide +kernel

theorem same_twelve (v x : V) (ne : v ≠ x) (color : v.val < 21 ↔ x.val < 21) : Floor 12 (fullPair v x) := by
  let w := witness v x 0
  let z := witness v x 6
  obtain ⟨opp,inside,haveZ,edge⟩ := same_witness v x ne color
  obtain ⟨vp,wx,xw⟩ := Finset.mem_filter.mp inside
  obtain ⟨_,_,vw⟩ := Finset.mem_filter.mp vp
  have sym : ∀ u z : V, adjb u z = adjb z u := by decide +kernel
  have same : ∀ u z : V, (u.val < 21 ↔ z.val < 21) → adjb u z = false := by decide +kernel
  have keep : x ∈ fullPair v w := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne.symm,
    same _ _ color⟩,wx.symm,(sym w x).trans xw⟩
  have bound := antipin_eleven v w x opp vw keep
  have comm : pin (fullPair v x) w = pin (fullPair v w) x := by ext y; simp only [fullPair,pin,Finset.mem_filter]; tauto
  exact chain_step _ w inside ⟨z,Finset.mem_filter.mpr ⟨haveZ,edge⟩⟩ 11 (comm.symm ▸ bound)

theorem single_sixteen (v : V) : Floor 16 (pin Finset.univ v) := by
  let T := (pin Finset.univ v).filter (fun w => (v.val < 21) ≠ (w.val < 21))
  apply pack_step _ T 16
  · have fact : ∀ x : V, 16 ≤ ((pin Finset.univ x).filter (fun w => (x.val < 21) ≠ (w.val < 21))).card := by decide +kernel
    exact fact v
  · exact Finset.filter_subset _ _
  · have fact : ∀ x : V, ∀ u ∈ pin Finset.univ x, 1 < (hood (pin Finset.univ x) u).card := by decide +kernel
    exact fun w hw => fact v w (Finset.mem_filter.mp hw).1
  · intro w hw
    obtain ⟨rest,opp⟩ := Finset.mem_filter.mp hw
    exact antiflag_floor 14 H2Ordinary.base_fourteen v w opp (Finset.mem_filter.mp rest).2.2

def protectedFull (C : AndCountCircuit 42) (a : V) : Prop :=
  ∀ U : Finset V, (∀ v ∈ U, adjb a v = false) → (C.eval U = true ↔ edgeOn U)

theorem protected_bound (C : AndCountCircuit 42) (wf : C.WellFormed)
    (a : V) (safe : protectedFull C a) (P A : Finset V)
    (okP : ∀ v ∈ P, adjb a v = false) (okA : ∀ v ∈ A, adjb a v = false)
    (indep : ¬edgeOn P) (apart : ∀ u ∈ P, ∀ v ∈ A, adjb u v = false)
    (k : Nat) (floor : Floor k A) : (litGates C P).card + k ≤ C.size := by
  apply live_bound_of_floor C wf P A (Bool.eq_false_iff.mpr (fun h => indep ((safe P okP).mp h))) k
  intro D dw ev
  apply floor D dw
  intro U
  rw [ev]
  refine (safe _ ?_).trans (Fanout.edge_pin_iff P A U indep apart)
  intro v hv
  exact (Finset.mem_union.mp hv).elim (okP v) (fun h => okA v (Finset.mem_inter.mp h).2)

theorem anchor_live (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 19)
    (a : V) (safe : protectedFull C a) :
    (litGates C {a}).card ≤ 3 ∧ ∀ x : V, (a.val < 21) ≠ (x.val < 21) → adjb a x = false →
      (litGates C {a,x}).card ≤ 4 := by
  have ir : ∀ v : V, adjb v v = false := by decide +kernel
  have sym : ∀ x y : V, adjb x y = adjb y x := by decide +kernel
  constructor
  · have b := protected_bound C wf a safe {a} (pin Finset.univ a)
      (by simpa using ir a) (fun _ h => (Finset.mem_filter.mp h).2.2)
      (by simp [edgeOn,ir]) (by simpa using (show ∀ v ∈ pin Finset.univ a, adjb a v = false from
        fun _ h => (Finset.mem_filter.mp h).2.2)) 16 (single_sixteen a)
    omega
  · intro x col off
    have b := protected_bound C wf a safe {a,x} (fullPair a x)
      (by simp [ir,off]) (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2)
      (by simp [edgeOn,ir,off,(sym x a).trans off]) (by
        intro u hu v hv
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
        · exact (Finset.mem_singleton.mp h).symm ▸ (Finset.mem_filter.mp hv).2.2)
      15 (antiflag_floor 15 H2Fifteen.base_fifteen a x col off)
    omega

set_option maxHeartbeats 1000000 in
theorem regular_live (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 19)
    (a b x : V) (opp : (a.val < 21) ≠ (x.val < 21)) (color : x.val < 21 ↔ b.val < 21)
    (off : adjb a x = false) (safeA : protectedFull C a) (safeB : protectedFull C b)
    (positive : ∀ U, edgeOn U → C.eval U = true) : (litGates C {x}).card ≤ 3 := by
  have neighbor : ∀ z : V, ∃ y, adjb z y = true := by decide +kernel
  have cross : ∀ u v : V, adjb u v = true → (u.val < 21) ≠ (v.val < 21) := by decide +kernel
  have mono : ∀ u v : V, (u.val < 21 ↔ v.val < 21) → adjb u v = false := by decide +kernel
  obtain ⟨y,ay⟩ := neighbor a
  have cy := cross _ _ ay
  have cyx : x.val < 21 ↔ y.val < 21 := by
    by_cases aa : a.val < 21 <;> by_cases xx : x.val < 21 <;> by_cases yy : y.val < 21 <;> simp_all <;> omega
  have xy := mono x y cyx
  have byy := mono b y (color.symm.trans cyx)
  have bx := mono b x color.symm
  have ir : ∀ v : V, adjb v v = false := by decide +kernel
  have sym : ∀ u v : V, adjb u v = adjb v u := by decide +kernel
  have n (U : Finset V) (z : V) (safe : protectedFull C z)
      (ok : ∀ u ∈ U, adjb z u = false) (no : ¬edgeOn U) : C.eval U = false :=
    Bool.eq_false_iff.mpr (fun yes => no ((safe U ok).mp yes))
  have gain := live_gain C wf {x} a y (n _ b safeB (by simpa using bx) (by simp [edgeOn,ir]))
    (n _ a safeA (by simp [ir,off]) (by simp [edgeOn,ir,off,(sym x a).trans off]))
    (n _ b safeB (by simp [bx,byy]) (by simp [edgeOn,ir,xy,(sym y x).trans xy]))
    (positive _ ⟨a,by simp,y,by simp,ay⟩)
  have bound := (anchor_live C wf size a safeA).2 x opp off
  rw [Finset.singleton_union,Finset.pair_comm x a] at gain
  omega

theorem bypass_live (G : SimpleGraph V) (graph : ∀ u v, G.Adj u v ↔ adjb u v = true)
    (C : AndCountCircuit 42) (wf : C.WellFormed) (computes : C.Computes G) (size : C.size = 20)
    (dis : ∀ j, Disjoint (C.leftVars j) (C.rightVars j))
    (i : Fin C.size) (b : Bool) (p l : V)
    (pairSide : (if b = true then C.leftVars i else C.rightVars i) = {p,l}) :
    ∃ D : AndCountCircuit 42, D.WellFormed ∧ D.size = 19 ∧
      (∀ U, edgeOn U → D.eval U = true) ∧
      ∀ a ∈ ({p,l} : Finset V), protectedFull D a ∧
        (litGates D {a}).card ≤ 3 ∧ ∀ x : V, (a.val < 21) ≠ (x.val < 21) → adjb a x = false →
        (litGates D {a,x}).card ≤ 4 := by
  obtain ⟨D,dw,sz,_,_,yes,upper⟩ := twenty_to_nineteen G C wf computes size dis i b p l pairSide
  have pos (U : Finset V) (e : edgeOn U) : D.eval U = true := by
    obtain ⟨u,hu,v,hv,hit⟩ := e
    exact yes U ⟨u,hu,v,hv,(graph _ _).mpr hit⟩
  refine ⟨D,dw,sz,pos,?_⟩
  intro a ha
  have safe : protectedFull D a := by
    intro U h
    refine ⟨?_,pos U⟩
    intro on
    rcases upper U on with ⟨u,hu,v,hv,e⟩ | ⟨hp,hl⟩
    · exact ⟨u,hu,v,hv,(graph _ _).mp e⟩
    · have misses (z : V) (eq : z = a) : ¬ ∃ x ∈ U, G.Adj z x := by
        rintro ⟨x,hx,hit⟩
        have e := (graph _ _).mp hit
        rw [eq,h x hx] at e
        contradiction
      rcases Finset.mem_insert.mp ha with rfl | eq
      · exact (misses _ rfl hp).elim
      · exact (misses _ (Finset.mem_singleton.mp eq).symm hl).elim
  exact ⟨safe,anchor_live D dw sz a safe⟩

end PlanePins


namespace FullSaturation

open PEqualNP.AndCount
open PEqualNP.Outside.L_meta_5060.Anchor
open PEqualNP.Outside.L_meta_5060.PinFloors
open PEqualNP.Outside.L_meta_5060.PlanePins

def retained (p : V) := pin Finset.univ p
def centers (p : V) := (retained p).filter fun w => (p.val < 21) ≠ (w.val < 21)
def leaves (p w : V) := hood (retained p) w
private def regular (p l : V) := (retained p).filter fun x => (x.val < 21 ↔ p.val < 21) ∧ adjb l x = false
private def need (p x : V) := ((centers p).filter fun w => x ∈ leaves p w ∨ w = x).card
private def target (p x : V) := (centers p).filter fun w => x ∈ leaves p w

private theorem geo_more : ∀ p : V, ∀ w ∈ centers p, 1 < (leaves p w).card := by decide +kernel
private theorem geo_distinguish : ∀ p : V, ∀ w ∈ centers p, ∀ x : V, x ≠ w →
    ∃ y ∈ leaves p w, adjb x y = false := by
  intro p w hw x ne
  exact H4Slots.one_avoided (retained p) w x ne.symm (geo_more p w hw)
private theorem geo_edges : ∀ p : V, ∀ w ∈ centers p, ∀ x ∈ leaves p w,
    x ≠ w ∧ adjb x w = true ∧ adjb w x = true := by
  intro p w _ x hx
  have wx := (Finset.mem_filter.mp hx).2
  have ir : ∀ z : V, adjb z z = false := by decide +kernel
  exact ⟨fun eq => by subst x; rw [ir] at wx; contradiction,(H4Slots.symmetric x w).trans wx,wx⟩
private theorem geo_center : ∀ p : V, ∀ w ∈ centers p, need p w = 1 := by decide +kernel
private theorem geo_inter : ∀ p x y : V, x ≠ y → (target p x ∩ target p y).card ≤ 1 := by
  intro p x y ne
  apply (Finset.card_le_card _).trans (H4Slots.common_bound Finset.univ x y ne)
  intro z hz
  have proj (v : V) (h : z ∈ target p v) : z ∈ hood Finset.univ v := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(H4Slots.symmetric v z).trans (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩
  exact Finset.mem_inter.mpr ⟨proj x (Finset.mem_inter.mp hz).1,proj y (Finset.mem_inter.mp hz).2⟩
private theorem geo_degree : ∀ p : V, ∀ x ∈ retained p, (x.val < 21 ↔ p.val < 21) →
    (target p x).card = 4 ∧ need p x = 4 := by decide +kernel
private theorem geo_cover : ∀ p : V, ∀ u ∈ retained p, ∀ v ∈ retained p, adjb u v = true →
    (u ∈ centers p ∧ v ∈ leaves p u) ∨ (v ∈ centers p ∧ u ∈ leaves p v) := by decide +kernel

private theorem view (C : AndCountCircuit 42) (p : V) (safe : protectedFull C p) (U : Finset V) :
    C.eval ({p} ∪ (U ∩ retained p)) = true ↔ ∃ w ∈ centers p, ∃ x ∈ leaves p w, w ∈ U ∧ x ∈ U := by
  have ir : ∀ z : V, adjb z z = false := by decide +kernel
  have ok (v) (hv : v ∈ retained p) := (Finset.mem_filter.mp hv).2.2
  have clean := Fanout.edge_pin_iff {p} (retained p) U (by simp [Fanout.edgeOn,ir]) (by simpa using ok)
  refine (safe _ ?_).trans (clean.trans ?_)
  · intro z hz
    rcases Finset.mem_union.mp hz with a | b
    · exact (Finset.mem_singleton.mp a) ▸ ir p
    · exact ok _ (Finset.mem_inter.mp b).2
  · constructor
    · rintro ⟨u,hu,v,hv,e⟩
      obtain ⟨uu,ur⟩ := Finset.mem_inter.mp hu
      obtain ⟨vu,vr⟩ := Finset.mem_inter.mp hv
      rcases geo_cover p u ur v vr e with h | h
      · exact ⟨u,h.1,v,h.2,uu,vu⟩
      · exact ⟨v,h.1,u,h.2,vu,uu⟩
    · rintro ⟨w,hw,x,hx,wu,xu⟩
      exact ⟨w,Finset.mem_inter.mpr ⟨wu,(Finset.mem_filter.mp hw).1⟩,x,Finset.mem_inter.mpr ⟨xu,(Finset.mem_filter.mp hx).1⟩,
        (Finset.mem_filter.mp hx).2⟩

private theorem budget (C : AndCountCircuit 42) (wf : C.WellFormed) (p : V) (safe : protectedFull C p)
    (k : Nat) (size : C.size = k+16) (x : V) (hx : x ∈ retained p) :
    (litGates C {p,x}).card ≤ k + need p x := by
  obtain ⟨_,ne,off⟩ := Finset.mem_filter.mp hx
  have ir : ∀ a : V, adjb a a = false := by decide +kernel
  have sym : ∀ a b : V, adjb a b = adjb b a := by decide +kernel
  have applyFloor (n : Nat) (floor : Floor n (fullPair p x)) : (litGates C {p,x}).card + n ≤ C.size := by
    apply protected_bound C wf p safe {p,x} (fullPair p x) (by simp [ir,off])
      (fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2)
      (by simp [edgeOn,ir,off,(sym x p).trans off]) _ n floor
    intro u hu z hz
    rcases Finset.mem_insert.mp hu with rfl | eq
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
    · exact (Finset.mem_singleton.mp eq).symm ▸ (Finset.mem_filter.mp hz).2.2
  by_cases col : p.val < 21 ↔ x.val < 21
  · have b := applyFloor 12 (same_twelve p x ne.symm col)
    rw [(geo_degree p x hx col.symm).2]
    omega
  · have opp : (p.val < 21) ≠ (x.val < 21) := fun e => col (Iff.of_eq e)
    have b := applyFloor 15 (antiflag_floor 15 H2Fifteen.base_fifteen p x opp off)
    rw [geo_center p x (Finset.mem_filter.mpr ⟨hx,opp⟩)]
    omega

theorem shortage (C : AndCountCircuit 42) (wf : C.WellFormed) (p : V) (safe : protectedFull C p)
    (k : Nat) (size : C.size = k+16) (reads : (readers C p).card = k)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (zero : ∀ i, C.gateVal {p} i = false)
    (S : Finset V) (shape : ∀ x ∈ S, x ∈ retained p ∧ (x.val < 21 ↔ p.val < 21))
    (few : ∀ x ∈ S, (readers C x).card < 4) :
    S.card ≤ k ∧ ∀ i ∉ readers C p, ∃ w ∈ centers p, ∃ b : Bool, ∀ x ∈ retained p,
      (x ∈ vars C i b → x = w) ∧ (x ∈ vars C i (!b) → x ∈ leaves p w) := by
  have count : ∀ z : V, (centers z).card = 16 := by decide +kernel
  apply Fanout.saturated_geometry C wf p (retained p) (centers p) (leaves p) k
    (by rwa [count]) S _ (geo_more p) (geo_distinguish p) (geo_edges p) (geo_center p) (geo_inter p)
    dis zero (view C p safe) _ (budget C wf p safe k size) reads
  · intro x hx
    obtain ⟨hr,col⟩ := shape x hx
    have d := geo_degree p x hr col
    exact ⟨hr,d.2.trans d.1.symm⟩
  · intro x hx
    have sh := shape x hx
    change (readers C x).card < (target p x).card
    rw [(geo_degree p x sh.1 sh.2).1]
    exact few x hx

private theorem readers_live (C : AndCountCircuit 42) (x : V) : readers C x ⊆ litGates C {x} := by
  classical
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hi).2 with l | r
  · exact Or.inl (Or.inl ⟨x,l,by simp⟩)
  · exact Or.inr (Or.inl ⟨x,r,by simp⟩)

theorem anchor_two (C : AndCountCircuit 42) (wf : C.WellFormed) (size : C.size = 19)
    (p l : V) (opp : (p.val < 21) ≠ (l.val < 21)) (off : adjb p l = false)
    (safeP : protectedFull C p) (safeL : protectedFull C l) (pos : ∀ U, edgeOn U → C.eval U = true)
    (dis : ∀ i, Disjoint (C.leftVars i) (C.rightVars i)) (zero : ∀ i, C.gateVal {p} i = false) :
    (readers C p).card ≤ 2 := by
  have le := (Finset.card_le_card (readers_live C p)).trans (anchor_live C wf size p safeP).1
  by_contra! extra
  have three : (readers C p).card = 3 := by omega
  have h := shortage C wf p safeP 3 size three dis zero (regular p l)
    (fun x hx => ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩) (by
      intro x hx
      obtain ⟨_,col,lx⟩ := Finset.mem_filter.mp hx
      have diff : (l.val < 21) ≠ (x.val < 21) := fun e => opp ((propext col).symm.trans e.symm)
      have bound := regular_live C wf size l p x diff col lx safeL safeP pos
      exact Nat.lt_succ_of_le ((Finset.card_le_card (readers_live C x)).trans bound))
  have card : ∀ p l : V, (p.val < 21) ≠ (l.val < 21) → adjb p l = false → (regular p l).card = 15 := by decide +kernel
  have short := h.1
  rw [card p l opp off] at short
  omega

theorem plane_twenty : Floor 20 Finset.univ := by
  intro C wf ev
  by_contra! small
  obtain ⟨D,ds,dw,copy,dis,zero⟩ : ∃ D : AndCountCircuit 42, D.size = C.size ∧ D.WellFormed ∧
      (∀ U, D.eval U = C.eval U) ∧ (∀ i, Disjoint (D.leftVars i) (D.rightVars i)) ∧
      ∀ v i, D.gateVal {v} i = false := by
    obtain ⟨dw,copy,dis,zero⟩ := clean_semantics C wf
    exact ⟨_,by rfl,dw,copy,dis,zero⟩
  have sem (U) : D.eval U = true ↔ edgeOn (U ∩ Finset.univ) := (copy U) ▸ ev U
  have whole (U) : D.eval U = true ↔ edgeOn U := by simpa using sem U
  have safe (p : V) : protectedFull D p := fun U _ => whole U
  have cap (p : V) (_ : p ∈ (Finset.univ : Finset V)) : (readers D p).card ≤ 2 := by
    by_cases size : D.size = 19
    · have geo : ∀ z : V, ∃ l : V, (z.val < 21) ≠ (l.val < 21) ∧ adjb z l = false := by decide +kernel
      obtain ⟨l,opp,off⟩ := geo p
      exact anchor_two D dw size p l opp off (safe p) (safe l) (fun U => (whole U).2) dis (zero p)
    · have b := pin_bound D dw Finset.univ p (Finset.mem_univ _) 16 (single_sixteen p) sem
      omega
  have bound := H2Fifteen.two_read_bound D dw Finset.univ sem dis cap (by decide +kernel)
  simp only [Finset.card_univ,Fintype.card_fin] at bound
  omega
end FullSaturation


end PEqualNP.Outside.L_meta_5060

open PEqualNP.Outside.L_meta_5060

theorem PEqualNP.Outside.L_meta_5060 : have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)), x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ → (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) → (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) → x2.size = (19 : ℕ) → (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (3 : ℕ)) → (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (5 : ℕ)) → False := by
  intro G C wf computes _ _ _ size _ _
  have graph (u v : Fin 42) : G.Adj u v ↔ Anchor.adjb u v = true := by
    simp [G, SimpleGraph.fromRel_adj, Anchor.adjb]
  have floor := FullSaturation.plane_twenty C wf (fun U => by
    simpa only [Finset.inter_univ, PinFloors.edgeOn, ← graph] using computes U)
  omega
