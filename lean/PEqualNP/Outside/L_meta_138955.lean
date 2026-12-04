import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138955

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

def rel : V → V → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def adjB (a b : V) : Bool :=
  (([162, 193, 176, 208, 204, 197, 186, 127] : List ℕ).getD a.val 0).testBit b.val

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 0 in
theorem hadj : ∀ a b : V, rel a b ↔ adjB a b = true := by
  intro a b
  unfold rel adjB
  fin_cases a <;> fin_cases b <;> decide

theorem sideTrue_iff {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v : Fin k → Bool) :
    sideTrue U B F i v = true ↔ ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ v j = true) := by
  unfold sideTrue
  exact decide_eq_true_iff

theorem sideTrue_mono {n k : ℕ} (U U' B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v w : Fin k → Bool) (hU : U ⊆ U') (h : ∀ j, j < i → v j = true → w j = true)
    (hs : sideTrue U B F i v = true) : sideTrue U' B F i w = true := by
  rw [sideTrue_iff] at hs ⊢
  rcases hs with ⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩
  · exact Or.inl ⟨x, hx, hU hxU⟩
  · exact Or.inr ⟨j, hj, hji, h j hji hv⟩

theorem gateValFuel_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U') :
    ∀ (d : ℕ) (i : Fin C.size), C.gateValFuel U d i = true → C.gateValFuel U' d i = true := by
  intro d
  induction d with
  | zero => intro _ h; exact Bool.noConfusion h
  | succ d ih =>
    intro i h
    simp only [gateValFuel, Bool.and_eq_true] at h ⊢
    exact ⟨sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) h.1,
      sideTrue_mono U U' _ _ i _ _ hU (fun j _ => ih j) h.2⟩

theorem gateVal_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (i : Fin C.size) (h : C.gateVal U i = true) : C.gateVal U' i = true :=
  gateValFuel_mono C hU C.size i h

theorem eval_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    C.eval U = true ↔ ((∃ x ∈ C.outVars, x ∈ U) ∨ ∃ j ∈ C.outGates, C.gateVal U j = true) := by
  unfold eval
  exact decide_eq_true_iff

theorem eval_mono {n : ℕ} (C : AndCountCircuit n) {U U' : Finset (Fin n)} (hU : U ⊆ U')
    (h : C.eval U = true) : C.eval U' = true := by
  rw [eval_iff] at h ⊢
  rcases h with ⟨x, hx, hxU⟩ | ⟨j, hj, hv⟩
  · exact Or.inl ⟨x, hx, hU hxU⟩
  · exact Or.inr ⟨j, hj, gateVal_mono C hU j hv⟩

def varsOf {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (s : Bool) : Finset (Fin n) :=
  if s then C.rightVars i else C.leftVars i

def gatesOf {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (s : Bool) : Finset (Fin C.size) :=
  if s then C.rightGates i else C.leftGates i

def sv {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) (s : Bool) : Bool :=
  sideTrue U (varsOf C i s) (gatesOf C i s) i (C.gateVal U)

theorem gate_false_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = false ↔ sv C U i false = false ∨ sv C U i true = false := by
  rw [gateVal_unfold, Bool.and_eq_false_iff]
  rfl

theorem sv_hit_mem {n : ℕ} (C : AndCountCircuit n) {X : Finset (Fin n)} {v : Fin n}
    (hvX : v ∈ X) (i : Fin C.size) (s : Bool) (hv : v ∈ varsOf C i s) :
    sv C X i s = true :=
  (sideTrue_iff _ _ _ _ _).mpr (Or.inl ⟨v, hv, hvX⟩)

theorem sv_merge {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n)) (i : Fin C.size)
    (s : Bool) (hX : sv C X i s = false) (hY : sv C Y i s = false)
    (ih : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
      C.gateVal (X ∪ Y) j = false) : sv C (X ∪ Y) i s = false := by
  rw [← Bool.not_eq_true] at hX hY ⊢
  unfold sv at hX hY ⊢
  rw [sideTrue_iff] at hX hY ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hji, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact hX (Or.inl ⟨x, hx, h⟩)
    · exact hY (Or.inl ⟨x, hx, h⟩)
  · have h1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hX (Or.inr ⟨j, hj, hji, hh⟩)
    have h2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => hY (Or.inr ⟨j, hj, hji, hh⟩)
    rw [ih j hji h1 h2] at hv
    exact Bool.noConfusion hv

theorem merge_eval_gen {n : ℕ} (C : AndCountCircuit n) (X Y : Finset (Fin n))
    (f : Fin C.size → Bool)
    (hfX : ∀ i : Fin C.size, C.gateVal X i = false → sv C X i (f i) = false)
    (hfY : ∀ i : Fin C.size, C.gateVal Y i = false → sv C Y i (f i) = false)
    (h1 : C.eval X = false) (h2 : C.eval Y = false) : C.eval (X ∪ Y) = false := by
  have hgate : ∀ m : ℕ, ∀ i : Fin C.size, i.val < m →
      C.gateVal X i = false → C.gateVal Y i = false → C.gateVal (X ∪ Y) i = false := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi hX hY
      have ih' : ∀ j : Fin C.size, j < i → C.gateVal X j = false → C.gateVal Y j = false →
          C.gateVal (X ∪ Y) j = false := by
        intro j hji; exact ih j (by have : j.val < i.val := hji; omega)
      have hm := sv_merge C X Y i (f i) (hfX i hX) (hfY i hY) ih'
      rw [gate_false_iff]
      cases hfi : f i with
      | false => rw [hfi] at hm; exact Or.inl hm
      | true => rw [hfi] at hm; exact Or.inr hm
  rw [← Bool.not_eq_true, eval_iff] at h1 h2 ⊢
  rintro (⟨x, hx, hxU⟩ | ⟨j, hj, hv⟩)
  · rcases Finset.mem_union.mp hxU with h | h
    · exact h1 (Or.inl ⟨x, hx, h⟩)
    · exact h2 (Or.inl ⟨x, hx, h⟩)
  · have g1 : C.gateVal X j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h1 (Or.inr ⟨j, hj, hh⟩)
    have g2 : C.gateVal Y j = false := by
      rw [← Bool.not_eq_true]; exact fun hh => h2 (Or.inr ⟨j, hj, hh⟩)
    rw [hgate (j.val + 1) j (Nat.lt_succ_self _) g1 g2] at hv
    exact Bool.noConfusion hv

def singSet {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) : Finset (Fin n) :=
  Finset.univ.filter (fun v => C.gateVal {v} i = true)

def stripCircuit {n : ℕ} (C : AndCountCircuit n) : AndCountCircuit n where
  size := C.size
  leftVars i := (C.leftVars i ∪ ((C.leftGates i).filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i
  leftGates := C.leftGates
  rightVars i := (C.rightVars i ∪ ((C.rightGates i).filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i
  rightGates := C.rightGates
  outVars := C.outVars ∪ C.outGates.biUnion (singSet C)
  outGates := C.outGates

theorem strip_sing_false {n : ℕ} (C : AndCountCircuit n) (v : Fin n) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m → (stripCircuit C).gateVal {v} i = false := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rw [Bool.eq_false_iff]
    intro htrue
    rw [gateVal_unfold (stripCircuit C) {v} i, Bool.and_eq_true] at htrue
    unfold sideTrue at htrue
    simp only [decide_eq_true_eq] at htrue
    have hLv : v ∈ (stripCircuit C).leftVars i := by
      rcases htrue.1 with ⟨w, hw, hwv⟩ | ⟨j, _, hji, hjv⟩
      · rwa [Finset.mem_singleton.mp hwv] at hw
      · rw [ih j (by have : j.val < i.val := hji; omega)] at hjv; exact Bool.noConfusion hjv
    have hRv : v ∈ (stripCircuit C).rightVars i := by
      rcases htrue.2 with ⟨w, hw, hwv⟩ | ⟨j, _, hji, hjv⟩
      · rwa [Finset.mem_singleton.mp hwv] at hw
      · rw [ih j (by have : j.val < i.val := hji; omega)] at hjv; exact Bool.noConfusion hjv
    simp only [stripCircuit, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, singSet, Finset.mem_univ, true_and] at hLv hRv
    have hCv : C.gateVal {v} i = true := by
      rw [gateVal_unfold C {v} i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff]
      constructor
      · rcases hLv.1 with hv | ⟨j, ⟨hjF, hji⟩, hjv⟩
        · exact Or.inl ⟨v, hv, Finset.mem_singleton_self v⟩
        · exact Or.inr ⟨j, hjF, hji, hjv⟩
      · rcases hRv.1 with hv | ⟨j, ⟨hjF, hji⟩, hjv⟩
        · exact Or.inl ⟨v, hv, Finset.mem_singleton_self v⟩
        · exact Or.inr ⟨j, hjF, hji, hjv⟩
    exact hLv.2 hCv

theorem strip_disjoint {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) :
    Disjoint ((stripCircuit C).leftVars i) ((stripCircuit C).rightVars i) := by
  rw [Finset.disjoint_left]
  intro v hL hR
  have hf := strip_sing_false C v C.size i i.isLt
  have ht : (stripCircuit C).gateVal {v} i = true := by
    rw [gateVal_unfold (stripCircuit C) {v} i, Bool.and_eq_true]
    unfold sideTrue
    simp only [decide_eq_true_eq]
    exact ⟨Or.inl ⟨v, hL, Finset.mem_singleton_self v⟩, Or.inl ⟨v, hR, Finset.mem_singleton_self v⟩⟩
  rw [hf] at ht
  exact Bool.noConfusion ht

theorem strip_gateVal_iff {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      (C.gateVal U i = true ↔ (∃ v ∈ U, v ∈ singSet C i) ∨ (stripCircuit C).gateVal U i = true) := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    constructor
    · intro hC
      by_cases hsing : ∃ v ∈ U, v ∈ singSet C i
      · exact Or.inl hsing
      · right
        rw [gateVal_unfold C U i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff] at hC
        rw [gateVal_unfold (stripCircuit C) U i, Bool.and_eq_true]
        unfold sideTrue
        simp only [decide_eq_true_eq]
        have liftSide : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateVal U j = true) →
            ((∃ x ∈ (B ∪ (F.filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i, x ∈ U) ∨
              ∃ j ∈ F, j < i ∧ (stripCircuit C).gateVal U j = true) := by
          intro B F hs
          rcases hs with ⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjval⟩
          · left
            refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxB, fun hxs => hsing ⟨x, hxU, hxs⟩⟩, hxU⟩
          · rcases (ih j (by have : j.val < i.val := hji; omega)).mp hjval with ⟨x, hxU, hxs⟩ | hjstrip
            · left
              refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_filter.mpr ⟨hjF, hji⟩, hxs⟩), fun hx2 => hsing ⟨x, hxU, hx2⟩⟩, hxU⟩
            · exact Or.inr ⟨j, hjF, hji, hjstrip⟩
        exact ⟨liftSide (C.leftVars i) (C.leftGates i) hC.1,
          liftSide (C.rightVars i) (C.rightGates i) hC.2⟩
    · rintro (⟨v, hvU, hvs⟩ | hS)
      · simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvs
        exact gateVal_mono C (Finset.singleton_subset_iff.mpr hvU) i hvs
      · rw [gateVal_unfold (stripCircuit C) U i, Bool.and_eq_true] at hS
        unfold sideTrue at hS
        simp only [decide_eq_true_eq] at hS
        rw [gateVal_unfold C U i, Bool.and_eq_true, sideTrue_iff, sideTrue_iff]
        have dropSide : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            ((∃ x ∈ (B ∪ (F.filter (fun j => j < i)).biUnion (singSet C)) \ singSet C i, x ∈ U) ∨
              ∃ j ∈ F, j < i ∧ (stripCircuit C).gateVal U j = true) →
            ((∃ x ∈ B, x ∈ U) ∨ ∃ j ∈ F, j < i ∧ C.gateVal U j = true) := by
          intro B F hs
          rcases hs with ⟨x, hx, hxU⟩ | ⟨j, hjF, hji, hjstrip⟩
          · have hx1 := (Finset.mem_sdiff.mp hx).1
            rcases Finset.mem_union.mp hx1 with hxB | hxb
            · exact Or.inl ⟨x, hxB, hxU⟩
            · obtain ⟨j, hjf, hxs⟩ := Finset.mem_biUnion.mp hxb
              obtain ⟨hjF, hji⟩ := Finset.mem_filter.mp hjf
              simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
              exact Or.inr ⟨j, hjF, hji, gateVal_mono C (Finset.singleton_subset_iff.mpr hxU) j hxs⟩
          · exact Or.inr ⟨j, hjF, hji, (ih j (by have : j.val < i.val := hji; omega)).mpr (Or.inr hjstrip)⟩
        exact ⟨dropSide (C.leftVars i) (C.leftGates i) hS.1,
          dropSide (C.rightVars i) (C.rightGates i) hS.2⟩

theorem strip_eval {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    (stripCircuit C).eval U = C.eval U := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_iff, eval_iff]
  constructor
  · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hjval⟩)
    · rcases Finset.mem_union.mp hv with hv0 | hvb
      · exact Or.inl ⟨v, hv0, hvU⟩
      · obtain ⟨j, hjO, hvs⟩ := Finset.mem_biUnion.mp hvb
        simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvs
        exact Or.inr ⟨j, hjO, gateVal_mono C (Finset.singleton_subset_iff.mpr hvU) j hvs⟩
    · exact Or.inr ⟨j, hj, (strip_gateVal_iff C U C.size j j.isLt).mpr (Or.inr hjval)⟩
  · rintro (⟨v, hv, hvU⟩ | ⟨j, hj, hjval⟩)
    · exact Or.inl ⟨v, Finset.mem_union_left _ hv, hvU⟩
    · rcases (strip_gateVal_iff C U C.size j j.isLt).mp hjval with ⟨v, hvU, hvs⟩ | hjs
      · exact Or.inl ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hvs⟩), hvU⟩
      · exact Or.inr ⟨j, hj, hjs⟩

theorem hit_side_fix {n : ℕ} (C : AndCountCircuit n) {v : Fin n} {I : Finset (Fin n)}
    (hvI : v ∈ I) (i : Fin C.size) (s : Bool) (hv : v ∈ varsOf C i s)
    (hg : C.gateVal I i = false) : sv C I i (!s) = false := by
  have hhit : sv C I i s = true := sv_hit_mem C hvI i s hv
  rw [gate_false_iff] at hg
  cases s with
  | false =>
    rcases hg with h0 | h1
    · rw [hhit] at h0; exact Bool.noConfusion h0
    · exact h1
  | true =>
    rcases hg with h0 | h1
    · exact h0
    · rw [hhit] at h1; exact Bool.noConfusion h1

def usedGates {n : ℕ} (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter (fun i : Fin C.size => v ∈ C.leftVars i ∨ v ∈ C.rightVars i)

theorem eval_insert_unused {n : ℕ} (C : AndCountCircuit n) (v : Fin n)
    (hov : v ∉ C.outVars) (hg : usedGates C v = ∅) (U : Finset (Fin n)) :
    C.eval (insert v U) = C.eval U := by
  have hno : ∀ i : Fin C.size, v ∉ C.leftVars i ∧ v ∉ C.rightVars i := by
    intro i
    have hi : i ∉ usedGates C v := by rw [hg]; simp
    simp only [usedGates, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact hi
  have hgate : ∀ d : ℕ, ∀ i : Fin C.size,
      gateValFuel C (insert v U) d i = gateValFuel C U d i := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro i
      simp only [gateValFuel]
      have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)), v ∉ B →
          sideTrue (insert v U) B F i (gateValFuel C (insert v U) d) =
          sideTrue U B F i (gateValFuel C U d) := by
        intro B F hvB
        unfold sideTrue
        refine decide_eq_decide.mpr ?_
        constructor
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · rcases Finset.mem_insert.mp hxU with rfl | hxU'
            · exact absurd hxB hvB
            · exact Or.inl ⟨x, hxB, hxU'⟩
          · rw [ih j] at hjv; exact Or.inr ⟨j, hjF, hji, hjv⟩
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · exact Or.inl ⟨x, hxB, Finset.mem_insert_of_mem hxU⟩
          · rw [← ih j] at hjv; exact Or.inr ⟨j, hjF, hji, hjv⟩
      rw [hside _ _ (hno i).1, hside _ _ (hno i).2]
  apply Bool.eq_iff_iff.mpr
  rw [eval_iff, eval_iff]
  constructor
  · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
    · rcases Finset.mem_insert.mp hxU with rfl | hxU'
      · exact absurd hxO hov
      · exact Or.inl ⟨x, hxO, hxU'⟩
    · exact Or.inr ⟨j, hjO, by unfold gateVal at hjv ⊢; rwa [hgate] at hjv⟩
  · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
    · exact Or.inl ⟨x, hxO, Finset.mem_insert_of_mem hxU⟩
    · exact Or.inr ⟨j, hjO, by unfold gateVal at hjv ⊢; rwa [hgate]⟩

theorem unique_read_trigger {n : ℕ} (C : AndCountCircuit n) (v : Fin n)
    (g : Fin C.size) (s : Bool) (hov : v ∉ C.outVars)
    (honly : ∀ i : Fin C.size, ∀ t : Bool, v ∈ varsOf C i t → i = g ∧ t = s)
    (I : Finset (Fin n)) (h0 : C.eval I = false) (h1 : C.eval (insert v I) = true) :
    sv C I g s = false ∧ sv C I g (!s) = true := by
  have hsame : ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      (sv C I g s = true ∨ sv C I g (!s) = false) →
      C.gateVal (insert v I) i = C.gateVal I i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi hcond
      have hside_eq : ∀ t : Bool, (i ≠ g ∨ t ≠ s) →
          sv C (insert v I) i t = sv C I i t := by
        intro t hne
        have hvnt : v ∉ varsOf C i t := by
          intro hmem
          have ⟨h1, h2⟩ := honly i t hmem
          rcases hne with h | h
          · exact h h1
          · exact h h2
        unfold sv
        refine decide_eq_decide.mpr ?_
        constructor
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · rcases Finset.mem_insert.mp hxU with rfl | hxU'
            · exact absurd hxB hvnt
            · exact Or.inl ⟨x, hxB, hxU'⟩
          · rw [ih j (by have : j.val < i.val := hji; omega) hcond] at hjv
            exact Or.inr ⟨j, hjF, hji, hjv⟩
        · rintro (⟨x, hxB, hxU⟩ | ⟨j, hjF, hji, hjv⟩)
          · exact Or.inl ⟨x, hxB, Finset.mem_insert_of_mem hxU⟩
          · rw [← ih j (by have : j.val < i.val := hji; omega) hcond] at hjv
            exact Or.inr ⟨j, hjF, hji, hjv⟩
      by_cases hig : i = g
      · subst i
        rw [gateVal_unfold C (insert v I) g, gateVal_unfold C I g]
        change (sv C (insert v I) g false && sv C (insert v I) g true) =
               (sv C I g false && sv C I g true)
        have hother : sv C (insert v I) g (!s) = sv C I g (!s) :=
          hside_eq (!s) (Or.inr (by cases s <;> decide))
        cases s with
        | false =>
          change sv C (insert v I) g true = sv C I g true at hother
          rw [hother]
          rcases hcond with hst | hsf
          · have hst' : sv C (insert v I) g false = true :=
              sideTrue_mono I (insert v I) _ _ g _ _ (Finset.subset_insert v I)
                (fun j _ => gateVal_mono C (Finset.subset_insert v I) j) hst
            rw [hst, hst']
          · change sv C I g true = false at hsf
            rw [hsf]; simp
        | true =>
          change sv C (insert v I) g false = sv C I g false at hother
          rw [hother]
          rcases hcond with hst | hsf
          · have hst' : sv C (insert v I) g true = true :=
              sideTrue_mono I (insert v I) _ _ g _ _ (Finset.subset_insert v I)
                (fun j _ => gateVal_mono C (Finset.subset_insert v I) j) hst
            rw [hst, hst']
          · change sv C I g false = false at hsf
            rw [hsf]; simp
      · rw [gateVal_unfold C (insert v I) i, gateVal_unfold C I i]
        change (sv C (insert v I) i false && sv C (insert v I) i true) =
               (sv C I i false && sv C I i true)
        rw [hside_eq false (Or.inl hig), hside_eq true (Or.inl hig)]
  by_contra hbad
  have hcond : sv C I g s = true ∨ sv C I g (!s) = false := by
    cases h1s : sv C I g s <;> cases h2s : sv C I g (!s)
    · exact Or.inr rfl
    · exact absurd ⟨h1s, h2s⟩ hbad
    · exact Or.inl rfl
    · exact Or.inl rfl
  have heq : C.eval (insert v I) = C.eval I := by
    apply Bool.eq_iff_iff.mpr
    rw [eval_iff, eval_iff]
    constructor
    · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
      · rcases Finset.mem_insert.mp hxU with rfl | hxU'
        · exact absurd hxO hov
        · exact Or.inl ⟨x, hxO, hxU'⟩
      · rw [hsame C.size j j.isLt hcond] at hjv
        exact Or.inr ⟨j, hjO, hjv⟩
    · rintro (⟨x, hxO, hxU⟩ | ⟨j, hjO, hjv⟩)
      · exact Or.inl ⟨x, hxO, Finset.mem_insert_of_mem hxU⟩
      · rw [← hsame C.size j j.isLt hcond] at hjv
        exact Or.inr ⟨j, hjO, hjv⟩
  rw [h0, h1] at heq
  exact Bool.noConfusion heq

def va : V := ⟨0, by decide⟩
def vb : V := ⟨1, by decide⟩

def rows (i : Fin 7) : Finset V :=
  Finset.univ.filter (fun (v : V) => (([13, 14, 17, 42, 50, 69, 128] : List ℕ).getD i.val 0).testBit v.val)

theorem rowGoodB : ∀ i : Fin 7,
    (∀ a ∈ rows i, ∀ b ∈ rows i, adjB a b = false) ∧
    (∀ u : V, u ∉ rows i → ∃ a ∈ rows i, adjB u a = true) := by
  decide +kernel

theorem rowGood : ∀ i : Fin 7,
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

theorem rowDiff : ∀ i j : Fin 7, i ≠ j → ∃ u ∈ rows j, u ∉ rows i := by
  decide +kernel

def idxA : Finset (Fin 7) := Finset.univ.filter (fun i => va ∈ rows i)
def idxB : Finset (Fin 7) := Finset.univ.filter (fun i => vb ∈ rows i)
def idxU : Finset (Fin 7) := Finset.univ.filter (fun i => va ∈ rows i ∨ vb ∈ rows i)
def idxQ : Finset (Fin 7) := Finset.univ.filter (fun i => decide (va ∈ rows i) = false ∧ decide (vb ∈ rows i) = true)

theorem cardA : 3 ≤ idxA.card := by decide +kernel
theorem cardB : 3 ≤ idxB.card := by decide +kernel
theorem cardU : 5 ≤ idxU.card := by decide +kernel
theorem cardQ : 3 ≤ idxQ.card := by decide +kernel
theorem hasI0 : ∃ i : Fin 7, va ∉ rows i ∧ vb ∉ rows i := by decide +kernel
theorem hasA : ∃ i : Fin 7, va ∈ rows i := by decide +kernel
theorem hasB : ∃ i : Fin 7, vb ∈ rows i := by decide +kernel

theorem idx_code_bound (D : AndCountCircuit 8)
    (hsep : ∀ i : Fin 7, D.eval (rows i) = false ∧ ∀ u : V, u ∉ rows i → D.eval (insert u (rows i)) = true)
    (S : Finset (Fin 7)) (F : Finset (Fin D.size)) (fixed : Fin D.size → Bool)
    (hfix : ∀ i ∈ S, ∀ g ∈ F, D.gateVal (rows i) g = false → sv D (rows i) g (fixed g) = false) :
    S.card ≤ 2 ^ (Finset.univ \ F).card := by
  let codeFn : {i : Fin 7 // i ∈ S} → ({g : Fin D.size // g ∈ Finset.univ \ F} → Bool) :=
    fun i g => sv D (rows i.1) g.1 false
  have hinj : Function.Injective codeFn := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Subtype.ext
    by_contra hne
    let f : Fin D.size → Bool := fun g => if g ∈ F then fixed g else sv D (rows i) g false
    have hfI : ∀ g : Fin D.size, D.gateVal (rows i) g = false → sv D (rows i) g (f g) = false := by
      intro g hg
      by_cases hgF : g ∈ F
      · simp only [f, hgF, ↓reduceIte]
        exact hfix i hi g hgF hg
      · simp only [f, hgF, ↓reduceIte]
        cases hb : sv D (rows i) g false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hg
          rcases hg with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have hfJ : ∀ g : Fin D.size, D.gateVal (rows j) g = false → sv D (rows j) g (f g) = false := by
      intro g hg
      by_cases hgF : g ∈ F
      · simp only [f, hgF, ↓reduceIte]
        exact hfix j hj g hgF hg
      · simp only [f, hgF, ↓reduceIte]
        have hgNF : g ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgF⟩
        have hEq := congrFun heq ⟨g, hgNF⟩
        change sv D (rows i) g false = sv D (rows j) g false at hEq
        rw [hEq]
        cases hb : sv D (rows j) g false with
        | false => exact hb
        | true =>
          rw [gate_false_iff] at hg
          rcases hg with h0 | h1
          · rw [hb] at h0; exact Bool.noConfusion h0
          · exact h1
    have h0 := merge_eval_gen D (rows i) (rows j) f hfI hfJ (hsep i).1 (hsep j).1
    obtain ⟨u, huJ, huI⟩ := rowDiff i j hne
    have h1 := eval_mono D
      (Finset.insert_subset (Finset.mem_union_right _ huJ) Finset.subset_union_left)
      ((hsep i).2 u huI)
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hcard := Fintype.card_le_of_injective codeFn hinj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hcard
  exact hcard

theorem vertex_idx_bound (D : AndCountCircuit 8)
    (hsep : ∀ i : Fin 7, D.eval (rows i) = false ∧ ∀ u : V, u ∉ rows i → D.eval (insert u (rows i)) = true)
    (v : V) (S : Finset (Fin 7)) (hS : ∀ i ∈ S, v ∈ rows i) :
    S.card ≤ 2 ^ (D.size - (usedGates D v).card) := by
  let F := usedGates D v
  let fixed : Fin D.size → Bool := fun g => if v ∈ D.leftVars g then true else false
  have hfix : ∀ i ∈ S, ∀ g ∈ F, D.gateVal (rows i) g = false → sv D (rows i) g (fixed g) = false := by
    intro i hi g hgF hg
    have hmem : v ∈ D.leftVars g ∨ v ∈ D.rightVars g := (Finset.mem_filter.mp hgF).2
    by_cases hL : v ∈ D.leftVars g
    · simp only [fixed, hL, ↓reduceIte]
      exact hit_side_fix D (hS i hi) g false hL hg
    · simp only [fixed, hL, ↓reduceIte]
      exact hit_side_fix D (hS i hi) g true (hmem.resolve_left hL) hg
  have hb := idx_code_bound D hsep S F fixed hfix
  have hcard : (Finset.univ \ F).card = D.size - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hb
  exact hb

theorem unique_var_fix (D : AndCountCircuit 8)
    (hsep : ∀ i : Fin 7, D.eval (rows i) = false ∧ ∀ u : V, u ∉ rows i → D.eval (insert u (rows i)) = true)
    (v : V) (g : Fin D.size) (s : Bool) (hov : v ∉ D.outVars)
    (honly : ∀ i : Fin D.size, ∀ t : Bool, v ∈ varsOf D i t → i = g ∧ t = s)
    (hmem : v ∈ varsOf D g s)
    (i : Fin 7) (p : Bool) (hp : decide (v ∈ rows i) = p) (hg : D.gateVal (rows i) g = false) :
    sv D (rows i) g (cond p (!s) s) = false := by
  cases p with
  | true =>
    have hv : v ∈ rows i := of_decide_eq_true hp
    exact hit_side_fix D hv g s hmem hg
  | false =>
    have hv : v ∉ rows i := of_decide_eq_false hp
    exact (unique_read_trigger D v g s hov honly (rows i) (hsep i).1 ((hsep i).2 v hv)).1

theorem refuteMain (C : AndCountCircuit 8) (small : C.size ≤ 3)
    (sep : ∀ I : Finset V, ((∀ a ∈ I, ∀ b ∈ I, ¬ rel a b) ∧
      (∀ u : V, u ∉ I → ∃ a ∈ I, rel u a)) →
      C.eval I = false ∧ ∀ u : V, u ∉ I → C.eval (insert u I) = true) : False := by
  let D := stripCircuit C
  have hsep : ∀ i : Fin 7, D.eval (rows i) = false ∧ ∀ u : V, u ∉ rows i → D.eval (insert u (rows i)) = true := by
    intro i
    have hci := sep (rows i) (rowGood i)
    refine ⟨by rw [strip_eval]; exact hci.1, fun u hu => by rw [strip_eval]; exact hci.2 u hu⟩
  obtain ⟨i0, ha0, hb0⟩ := hasI0
  have hov_a : va ∉ D.outVars := by
    intro hm
    obtain ⟨ia, hia⟩ := hasA
    have ht : D.eval (rows ia) = true := (eval_iff D (rows ia)).mpr (Or.inl ⟨va, hm, hia⟩)
    rw [(hsep ia).1] at ht; exact Bool.noConfusion ht
  have hov_b : vb ∉ D.outVars := by
    intro hm
    obtain ⟨ib, hib⟩ := hasB
    have ht : D.eval (rows ib) = true := (eval_iff D (rows ib)).mpr (Or.inl ⟨vb, hm, hib⟩)
    rw [(hsep ib).1] at ht; exact Bool.noConfusion ht
  have hua_ge : 1 ≤ (usedGates D va).card := by
    by_contra h0
    have hemp : usedGates D va = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq := eval_insert_unused D va hov_a hemp (rows i0)
    rw [(hsep i0).1, (hsep i0).2 va ha0] at heq
    exact Bool.noConfusion heq
  have hub_ge : 1 ≤ (usedGates D vb).card := by
    by_contra h0
    have hemp : usedGates D vb = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq := eval_insert_unused D vb hov_b hemp (rows i0)
    rw [(hsep i0).1, (hsep i0).2 vb hb0] at heq
    exact Bool.noConfusion heq
  have hba := vertex_idx_bound D hsep va idxA (fun i hi => (Finset.mem_filter.mp hi).2)
  have hbb := vertex_idx_bound D hsep vb idxB (fun i hi => (Finset.mem_filter.mp hi).2)
  have hca := cardA
  have hcb := cardB
  have hsz : D.size ≤ 3 := small
  have hua_le : (usedGates D va).card ≤ 1 := by
    by_contra hge
    have hd : D.size - (usedGates D va).card ≤ 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  have hub_le : (usedGates D vb).card ≤ 1 := by
    by_contra hge
    have hd : D.size - (usedGates D vb).card ≤ 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  obtain ⟨ga, hga_eq⟩ := Finset.card_eq_one.mp (by omega : (usedGates D va).card = 1)
  obtain ⟨gb, hgb_eq⟩ := Finset.card_eq_one.mp (by omega : (usedGates D vb).card = 1)
  have hga_mem : va ∈ D.leftVars ga ∨ va ∈ D.rightVars ga := by
    have : ga ∈ usedGates D va := by rw [hga_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hgb_mem : vb ∈ D.leftVars gb ∨ vb ∈ D.rightVars gb := by
    have : gb ∈ usedGates D vb := by rw [hgb_eq]; simp
    exact (Finset.mem_filter.mp this).2
  obtain ⟨sa, hsa⟩ : ∃ s : Bool, va ∈ varsOf D ga s := by
    rcases hga_mem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨sb, hsb⟩ : ∃ s : Bool, vb ∈ varsOf D gb s := by
    rcases hgb_mem with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have honly_a : ∀ i : Fin D.size, ∀ t : Bool, va ∈ varsOf D i t → i = ga ∧ t = sa := by
    intro i t ht
    have hi : i ∈ usedGates D va := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    rw [hga_eq, Finset.mem_singleton] at hi
    subst i
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hdisj := strip_disjoint C ga
    cases sa <;> cases t
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hsa ht
    · exact Finset.disjoint_left.mp hdisj ht hsa
    · exact hne rfl
  have honly_b : ∀ i : Fin D.size, ∀ t : Bool, vb ∈ varsOf D i t → i = gb ∧ t = sb := by
    intro i t ht
    have hi : i ∈ usedGates D vb := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases t with
      | false => exact Or.inl ht
      | true => exact Or.inr ht
    rw [hgb_eq, Finset.mem_singleton] at hi
    subst i
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hdisj := strip_disjoint C gb
    cases sb <;> cases t
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj hsb ht
    · exact Finset.disjoint_left.mp hdisj ht hsb
    · exact hne rfl
  by_cases hgab : ga = gb
  · subst gb
    by_cases hsab : sa = sb
    · subst sb
      have hUb := idx_code_bound D hsep idxU {ga} (fun _ => !sa) (by
        intro i hi g hg hgv
        rw [Finset.mem_singleton.mp hg] at hgv ⊢
        rcases (Finset.mem_filter.mp hi).2 with hva | hvb
        · exact hit_side_fix D hva ga sa hsa hgv
        · exact hit_side_fix D hvb ga sa hsb hgv)
      have hcu := cardU
      have hrem : (Finset.univ \ ({ga} : Finset (Fin D.size))).card ≤ 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
        omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hrem
      omega
    · have ht1 := unique_read_trigger D va ga sa hov_a honly_a (rows i0) (hsep i0).1 ((hsep i0).2 va ha0)
      have ht2 := unique_read_trigger D vb ga sb hov_b honly_b (rows i0) (hsep i0).1 ((hsep i0).2 vb hb0)
      have hsb_eq : sb = !sa := by
        cases sa <;> cases sb
        · exact absurd rfl hsab
        · rfl
        · rfl
        · exact absurd rfl hsab
      rw [hsb_eq] at ht2
      rw [ht1.2] at ht2
      exact Bool.noConfusion ht2.1
  · let fixQ : Fin D.size → Bool := fun g =>
      if g = ga then cond false (!sa) sa else cond true (!sb) sb
    have hQb := idx_code_bound D hsep idxQ {ga, gb} fixQ (by
      intro i hi g hg hgv
      have hq := (Finset.mem_filter.mp hi).2
      rcases Finset.mem_insert.mp hg with hga' | hgb'
      · rw [hga'] at hgv ⊢
        simp only [fixQ, ↓reduceIte]
        exact unique_var_fix D hsep va ga sa hov_a honly_a hsa i false hq.1 hgv
      · rw [Finset.mem_singleton.mp hgb'] at hgv ⊢
        simp only [fixQ, Ne.symm hgab, ↓reduceIte]
        exact unique_var_fix D hsep vb gb sb hov_b honly_b hsb i true hq.2 hgv)
    have hcq := cardQ
    have hcard2 : ({ga, gb} : Finset (Fin D.size)).card = 2 := Finset.card_pair hgab
    have hrem : (Finset.univ \ ({ga, gb} : Finset (Fin D.size))).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard2]
      omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hrem
    omega

end PEqualNP.Outside.L_meta_138955

theorem PEqualNP.Outside.L_meta_138955 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  dsimp only at h
  rcases h with ⟨C, _, small, sep⟩
  exact PEqualNP.Outside.L_meta_138955.refuteMain C (small) sep
