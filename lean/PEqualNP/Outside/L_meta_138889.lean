import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138889

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem side_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k) (v w : Fin k → Bool)
    (h : ∀ j : Fin k, j < i → v j = w j) : sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  congr 1
  apply propext
  constructor
  · rintro (h1 | ⟨j, hj, hl, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hl, (h j hl) ▸ hv⟩
  · rintro (h1 | ⟨j, hj, hl, hv⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hl, (h j hl).symm ▸ hv⟩

theorem fuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ d e : ℕ, ∀ i : Fin C.size, i.val < d → i.val < e → C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d with
  | zero => intro e i h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ d ih =>
    intro e i h1 h2
    cases e with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ e =>
      simp only [gateValFuel]
      have hc : ∀ j : Fin C.size, j < i → C.gateValFuel U d j = C.gateValFuel U e j :=
        fun j hj => ih e j (by have := Fin.lt_def.mp hj; omega) (by have := Fin.lt_def.mp hj; omega)
      rw [side_congr _ _ _ _ _ _ hc, side_congr _ _ _ _ _ _ hc]

theorem gate_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have key : ∀ d : ℕ, i.val < d → C.gateValFuel U d i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
    intro d hd
    cases d with
    | zero => exact absurd hd (Nat.not_lt_zero _)
    | succ d =>
      have hc : ∀ j : Fin C.size, j < i → C.gateValFuel U d j = C.gateVal U j := by
        intro j hj
        have := Fin.lt_def.mp hj
        exact fuel_eq C U _ _ j (by omega) j.isLt
      simp only [gateValFuel]
      rw [side_congr _ _ _ _ _ _ hc, side_congr _ _ _ _ _ _ hc]
  exact key C.size i.isLt

theorem side_up {n k : ℕ} {U W B : Finset (Fin n)} {F : Finset (Fin k)} {i : Fin k} {v w : Fin k → Bool}
    (hUW : U ⊆ W) (h : ∀ j : Fin k, j < i → v j = true → w j = true) :
    sideTrue U B F i v = true → sideTrue W B F i w = true := by
  unfold sideTrue
  simp only [decide_eq_true_eq]
  rintro (⟨x, hx, hu⟩ | ⟨j, hj, hl, hv⟩)
  · exact Or.inl ⟨x, hx, hUW hu⟩
  · exact Or.inr ⟨j, hj, hl, h j hl hv⟩

theorem gate_up {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} (hUW : U ⊆ W) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → C.gateVal U i = true → C.gateVal W i = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik h
    rw [gate_eq] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    have hj : ∀ j : Fin C.size, j < i → C.gateVal U j = true → C.gateVal W j = true :=
      fun j hl hv => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl hv
    exact ⟨side_up hUW hj h.1, side_up hUW hj h.2⟩

theorem eval_up {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} (hUW : U ⊆ W)
    (h : C.eval U = true) : C.eval W = true := by
  unfold eval at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  rcases h with ⟨x, hx, hu⟩ | ⟨j, hj, hv⟩
  · exact Or.inl ⟨x, hx, hUW hu⟩
  · exact Or.inr ⟨j, hj, gate_up C hUW _ j rfl hv⟩

def eleccion {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) : Fin C.size → Bool :=
  fun i => sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

theorem side_false_union {n k : ℕ} {U W B : Finset (Fin n)} {F : Finset (Fin k)} {i : Fin k}
    {u w z : Fin k → Bool}
    (h : ∀ j : Fin k, j < i → u j = false → w j = false → z j = false)
    (hu : sideTrue U B F i u = false) (hw : sideTrue W B F i w = false) :
    sideTrue (U ∪ W) B F i z = false := by
  unfold sideTrue at hu hw ⊢
  simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at hu hw ⊢
  refine ⟨fun x hx hm => ?_, fun j hj hl hz => ?_⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu.1 x hx hm
    · exact hw.1 x hx hm
  · have a1 : u j = false := by simpa using hu.2 j hj hl
    have a2 : w j = false := by simpa using hw.2 j hj hl
    rw [h j hl a1 a2] at hz
    exact Bool.false_ne_true hz

theorem gate_union {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (he : eleccion C U = eleccion C W) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → C.gateVal U i = false → C.gateVal W i = false →
      C.gateVal (U ∪ W) i = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik hu hw
    have hj : ∀ j : Fin C.size, j < i → C.gateVal U j = false → C.gateVal W j = false →
        C.gateVal (U ∪ W) j = false :=
      fun j hl a b => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl a b
    have hq : eleccion C U i = eleccion C W i := by rw [he]
    unfold eleccion at hq
    rw [gate_eq] at hu hw ⊢
    cases hl : sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
    · rw [hl] at hq
      have hl' := hq.symm
      rw [hl] at hu
      rw [side_false_union hj hl hl']
      rfl
    · rw [hl] at hq hu
      have hr : sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U) = false := by simpa using hu
      rw [← hq] at hw
      have hr' : sideTrue W (C.rightVars i) (C.rightGates i) i (C.gateVal W) = false := by simpa using hw
      rw [side_false_union hj hr hr']
      simp

theorem eval_union {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (he : eleccion C U = eleccion C W) (hu : C.eval U = false) (hw : C.eval W = false) :
    C.eval (U ∪ W) = false := by
  unfold eval at hu hw ⊢
  simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at hu hw ⊢
  refine ⟨fun x hx hm => ?_, fun j hj hz => ?_⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu.1 x hx hm
    · exact hw.1 x hx hm
  · have a1 : C.gateVal U j = false := by simpa using hu.2 j hj
    have a2 : C.gateVal W j = false := by simpa using hw.2 j hj
    rw [gate_union C he _ j rfl a1 a2] at hz
    exact Bool.false_ne_true hz

theorem cota {n m N : ℕ} (C : AndCountCircuit n) (filas : Fin m → Finset (Fin n))
    (hs : C.size ≤ N) (hm : 2 ^ N < m)
    (hd : ∀ a b : Fin m, a ≠ b → ∃ u ∈ filas b, u ∉ filas a)
    (hf : ∀ a, C.eval (filas a) = false)
    (ht : ∀ a, ∀ u, u ∉ filas a → C.eval (insert u (filas a)) = true) : False := by
  have hc : Fintype.card (Fin C.size → Bool) < Fintype.card (Fin m) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hs) hm
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => eleccion C (filas a)) hc
  obtain ⟨u, hub, hua⟩ := hd a b hab
  have h1 := eval_union C he (hf a) (hf b)
  have h2 := eval_up C (U := insert u (filas a)) (W := filas a ∪ filas b)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hub, Finset.subset_union_left⟩) (ht a u hua)
  rw [h1] at h2
  exact Bool.false_ne_true h2

def sL {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (j : Fin C.size) : Bool :=
  sideTrue U (C.leftVars j) (C.leftGates j) j (C.gateVal U)

def sR {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (j : Fin C.size) : Bool :=
  sideTrue U (C.rightVars j) (C.rightGates j) j (C.gateVal U)

def Adm {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (q : Fin C.size → Bool) : Prop :=
  ∀ j, C.gateVal U j = false → (if q j then sL C U j else sR C U j) = false

theorem gate_sides {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (j : Fin C.size) :
    C.gateVal U j = (sL C U j && sR C U j) := gate_eq C U j

theorem adm_union {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} {q : Fin C.size → Bool}
    (hU : Adm C U q) (hW : Adm C W q) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → C.gateVal U i = false → C.gateVal W i = false →
      C.gateVal (U ∪ W) i = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik hu hw
    have hj : ∀ j : Fin C.size, j < i → C.gateVal U j = false → C.gateVal W j = false →
        C.gateVal (U ∪ W) j = false :=
      fun j hl a b => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl a b
    have a1 := hU i hu
    have a2 := hW i hw
    rw [gate_sides]
    unfold sL sR at a1 a2 ⊢
    cases hq : q i
    · rw [hq] at a1 a2
      simp only [Bool.false_eq_true, ite_false] at a1 a2
      rw [side_false_union hj a1 a2]
      simp
    · rw [hq] at a1 a2
      simp only [ite_true] at a1 a2
      rw [side_false_union hj a1 a2]
      simp

theorem adm_eval {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} {q : Fin C.size → Bool}
    (hU : Adm C U q) (hW : Adm C W q) (hu : C.eval U = false) (hw : C.eval W = false) :
    C.eval (U ∪ W) = false := by
  unfold eval at hu hw ⊢
  simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at hu hw ⊢
  refine ⟨fun x hx hm => ?_, fun j hj hz => ?_⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact hu.1 x hx hm
    · exact hw.1 x hx hm
  · have a1 : C.gateVal U j = false := by simpa using hu.2 j hj
    have a2 : C.gateVal W j = false := by simpa using hw.2 j hj
    rw [adm_union C hU hW _ j rfl a1 a2] at hz
    exact Bool.false_ne_true hz

theorem adm_disj {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)} {q : Fin C.size → Bool}
    (hU : Adm C U q) (hW : Adm C W q) (hu : C.eval U = false) (hw : C.eval W = false)
    (u : Fin n) (huW : u ∈ W) (htrue : C.eval (insert u U) = true) : False := by
  have h1 := adm_eval C hU hW hu hw
  have h2 := eval_up C (U := insert u U) (W := U ∪ W)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ huW, Finset.subset_union_left⟩) htrue
  rw [h1] at h2
  exact Bool.false_ne_true h2

def f0 (s j : ℕ) : Bool := s.testBit (2 * j)

def f1 (s j : ℕ) : Bool := s.testBit (2 * j + 1)

def sepB (a b c d : Bool) : Bool := (a && !b && d && !c) || (b && !a && c && !d)

def sepg (s t j : ℕ) : Bool := sepB (f0 s j) (f1 s j) (f0 t j) (f1 t j)

def bcB (a b c d : Bool) : Bool := (a || b) && (!a || !c) && (!b || !d)

def bcj (s o j : ℕ) : Bool := bcB (f0 s j) (f1 s j) (f0 o j) (f1 o j)

def orl (L : List ℕ) : ℕ := L.foldr (fun x acc => x ||| acc) 0

def fac (s j : ℕ) : ℕ := if f0 s j = f1 s j then 2 else 1

theorem orl_bit (L : List ℕ) (i : ℕ) (h : ∀ x ∈ L, x.testBit i = false) : (orl L).testBit i = false := by
  induction L with
  | nil => simp [orl]
  | cons x L ih =>
    simp only [orl, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem choose_ok (a b c d : Bool) (h : sepB a b c d = false) :
    ((a || b) = true → (if (a && !b) || (!(b && !a) && c && !d) then a else b) = true) ∧
    ((c || d) = true → (if (a && !b) || (!(b && !a) && c && !d) then c else d) = true) := by
  revert a b c d; decide

theorem side_has {n k : ℕ} {W B : Finset (Fin n)} {F : Finset (Fin k)} {i : Fin k} {val : Fin k → Bool} {v : Fin n}
    (h1 : sideTrue W B F i val = false) (h2 : sideTrue (insert v W) B F i val = true) : v ∈ B := by
  unfold sideTrue at h1 h2
  simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_or, not_exists, not_and] at h1 h2
  rcases h2 with ⟨x, hx, hm⟩ | ⟨j, hj, hl, hv⟩
  · rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hx
    · exact absurd hm (h1.1 x hx)
  · exact absurd hv (by simpa using h1.2 j hj hl)

theorem exmin {k : ℕ} (P : Fin k → Prop) : ∀ n, ∀ j : Fin k, j.val = n → P j → ∃ j, P j ∧ ∀ i < j, ¬ P i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hP
    by_cases h : ∃ i < j, P i
    · obtain ⟨i, hi, hPi⟩ := h
      exact ih i.val (by have := Fin.lt_def.mp hi; omega) i rfl hPi
    · exact ⟨j, hP, fun i hi hPi => h ⟨i, hi, hPi⟩⟩

theorem first_flip {n : ℕ} (C : AndCountCircuit n) {W : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ C.outVars) (hw : C.eval W = false) (ht : C.eval (insert v W) = true) :
    ∃ j : Fin C.size, (sL C W j = false → v ∈ C.leftVars j) ∧ (sR C W j = false → v ∈ C.rightVars j) ∧
      (sL C W j = false ∨ sR C W j = false) := by
  have hex : ∃ j : Fin C.size, C.gateVal (insert v W) j = true ∧ C.gateVal W j = false := by
    unfold eval at hw ht
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_or, not_exists, not_and] at hw ht
    rcases ht with ⟨x, hx, hm⟩ | ⟨j, hj, hv'⟩
    · rcases Finset.mem_insert.mp hm with rfl | hm
      · exact absurd hx hv
      · exact absurd hm (hw.1 x hx)
    · exact ⟨j, hv', by simpa using hw.2 j hj⟩
  obtain ⟨j0, hj0⟩ := hex
  obtain ⟨j, ⟨hjt, hjf⟩, hmin⟩ := exmin (fun j => C.gateVal (insert v W) j = true ∧ C.gateVal W j = false) _ j0 rfl hj0
  have heq : ∀ i : Fin C.size, i < j → C.gateVal (insert v W) i = C.gateVal W i := by
    intro i hi
    cases hW : C.gateVal W i
    · cases hI : C.gateVal (insert v W) i
      · rfl
      · exact absurd ⟨hI, hW⟩ (hmin i hi)
    · exact gate_up C (Finset.subset_insert v W) _ i rfl hW
  rw [gate_sides] at hjt hjf
  simp only [Bool.and_eq_true] at hjt
  have eL : sideTrue (insert v W) (C.leftVars j) (C.leftGates j) j (C.gateVal (insert v W)) =
      sideTrue (insert v W) (C.leftVars j) (C.leftGates j) j (C.gateVal W) := side_congr _ _ _ _ _ _ heq
  have eR : sideTrue (insert v W) (C.rightVars j) (C.rightGates j) j (C.gateVal (insert v W)) =
      sideTrue (insert v W) (C.rightVars j) (C.rightGates j) j (C.gateVal W) := side_congr _ _ _ _ _ _ heq
  refine ⟨j, fun h => side_has h (eL ▸ hjt.1), fun h => side_has h (eR ▸ hjt.2), ?_⟩
  cases h1 : sL C W j
  · exact Or.inl rfl
  · rw [h1] at hjf
    exact Or.inr (by simpa using hjf)

theorem side_true_of {n : ℕ} (C : AndCountCircuit n) {U : Finset (Fin n)} {v : Fin n} (hU : v ∈ U) (j : Fin C.size) :
    (v ∈ C.leftVars j → sL C U j = true) ∧ (v ∈ C.rightVars j → sR C U j = true) := by
  unfold sL sR sideTrue
  exact ⟨fun h => by simp only [decide_eq_true_eq]; exact Or.inl ⟨v, h, hU⟩,
    fun h => by simp only [decide_eq_true_eq]; exact Or.inl ⟨v, h, hU⟩⟩

def enc3 (a b c d e f : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat

theorem bits3 : ∀ a b c d e f : Bool, f0 (enc3 a b c d e f) 0 = a ∧ f1 (enc3 a b c d e f) 0 = b ∧
    f0 (enc3 a b c d e f) 1 = c ∧ f1 (enc3 a b c d e f) 1 = d ∧ f0 (enc3 a b c d e f) 2 = e ∧
    f1 (enc3 a b c d e f) 2 = f ∧ enc3 a b c d e f < 64 := by
  decide +kernel

def cod3 {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) (U : Finset (Fin n)) : ℕ :=
  enc3 (!sL C U ⟨0, by omega⟩) (!sR C U ⟨0, by omega⟩) (!sL C U ⟨1, by omega⟩) (!sR C U ⟨1, by omega⟩)
    (!sL C U ⟨2, by omega⟩) (!sR C U ⟨2, by omega⟩)

theorem cod3_bits {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) (U : Finset (Fin n)) (j : Fin C.size) :
    f0 (cod3 C h U) j.val = !sL C U j ∧ f1 (cod3 C h U) j.val = !sR C U j := by
  obtain ⟨i, hi⟩ := j
  have hi3 : i < 3 := by omega
  have hb := bits3 (!sL C U ⟨0, by omega⟩) (!sR C U ⟨0, by omega⟩) (!sL C U ⟨1, by omega⟩) (!sR C U ⟨1, by omega⟩)
    (!sL C U ⟨2, by omega⟩) (!sR C U ⟨2, by omega⟩)
  unfold cod3
  interval_cases i
  · exact ⟨hb.1, hb.2.1⟩
  · exact ⟨hb.2.2.1, hb.2.2.2.1⟩
  · exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩

theorem cod3_lt {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) (U : Finset (Fin n)) : cod3 C h U < 64 :=
  (bits3 _ _ _ _ _ _).2.2.2.2.2.2

def sepc (s t : ℕ) : Bool := sepg s t 0 || sepg s t 1 || sepg s t 2

def bcc (s o : ℕ) : Bool := bcj s o 0 || bcj s o 1 || bcj s o 2

def vol (s : ℕ) : ℕ := fac s 0 * fac s 1 * fac s 2

theorem vol_pos (s : ℕ) : 1 ≤ vol s := by
  unfold vol fac
  split_ifs <;> norm_num

theorem bool_adm : ∀ x y c : Bool, (x && y) = false → ((!x || !y) = true → (if c then !x else !y) = true) →
    (if c then x else y) = false := by
  decide

theorem fin3_cases {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (j : Fin C.size) : P j.val := by
  obtain ⟨i, hi⟩ := j
  have hi3 : i < 3 := by omega
  interval_cases i <;> assumption

theorem sep3 {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) {U W : Finset (Fin n)}
    (hu : C.eval U = false) (hw : C.eval W = false) (u : Fin n) (huW : u ∈ W) (ht : C.eval (insert u U) = true) :
    sepc (cod3 C h U) (cod3 C h W) = true := by
  by_contra hne
  have hs : ∀ i, i < 3 → sepg (cod3 C h U) (cod3 C h W) i = false := by
    intro i hi
    unfold sepc at hne
    interval_cases i <;> simp_all
  let q : Fin C.size → Bool := fun j =>
    ((!sL C U j) && !(!sR C U j)) || (!((!sR C U j) && !(!sL C U j)) && (!sL C W j) && !(!sR C W j))
  have hq : ∀ j : Fin C.size, sepB (!sL C U j) (!sR C U j) (!sL C W j) (!sR C W j) = false := by
    intro j
    have := hs j.val (by omega)
    unfold sepg at this
    rw [(cod3_bits C h U j).1, (cod3_bits C h U j).2, (cod3_bits C h W j).1, (cod3_bits C h W j).2] at this
    exact this
  have aU : Adm C U q := by
    intro j hg
    rw [gate_sides] at hg
    exact bool_adm _ _ _ hg (choose_ok _ _ _ _ (hq j)).1
  have aW : Adm C W q := by
    intro j hg
    rw [gate_sides] at hg
    exact bool_adm _ _ _ hg (choose_ok _ _ _ _ (hq j)).2
  exact adm_disj C aU aW hu hw u huW ht

theorem bc3 {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) {W : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ C.outVars) (hw : C.eval W = false) (ht : C.eval (insert v W) = true)
    (L : List (Finset (Fin n))) (hL : ∀ U ∈ L, v ∈ U) :
    bcc (cod3 C h W) (orl (L.map (cod3 C h))) = true := by
  obtain ⟨j, hl, hr, hor⟩ := first_flip C hv hw ht
  have k0 : sL C W j = false → (orl (L.map (cod3 C h))).testBit (2 * j.val) = false := by
    intro hf
    apply orl_bit
    intro x hx
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hx
    have := (cod3_bits C h U j).1
    unfold f0 at this
    rw [this, (side_true_of C (hL U hU) j).1 (hl hf)]
    rfl
  have k1 : sR C W j = false → (orl (L.map (cod3 C h))).testBit (2 * j.val + 1) = false := by
    intro hf
    apply orl_bit
    intro x hx
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hx
    have := (cod3_bits C h U j).2
    unfold f1 at this
    rw [this, (side_true_of C (hL U hU) j).2 (hr hf)]
    rfl
  have e : bcj (cod3 C h W) (orl (L.map (cod3 C h))) j.val = true := by
    unfold bcj
    rw [(cod3_bits C h W j).1, (cod3_bits C h W j).2]
    unfold f0 f1
    cases h1 : sL C W j <;> cases h2 : sR C W j <;> simp_all [bcB]
  unfold bcc
  exact fin3_cases C h (fun i => bcj (cod3 C h W) (orl (L.map (cod3 C h))) i = true →
    (bcj (cod3 C h W) (orl (L.map (cod3 C h))) 0 || bcj (cod3 C h W) (orl (L.map (cod3 C h))) 1 ||
      bcj (cod3 C h W) (orl (L.map (cod3 C h))) 2) = true)
    (fun x => by simp [x]) (fun x => by simp [x]) (fun x => by simp [x]) j e

def cjB (a b x : Bool) : Bool := (!(a && !b) || !x) && (!(b && !a) || x)

def cube (s : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun p => (cjB (f0 s 0) (f1 s 0) (p.val.testBit 0) && cjB (f0 s 1) (f1 s 1) (p.val.testBit 1) &&
    cjB (f0 s 2) (f1 s 2) (p.val.testBit 2)) = true)

theorem card_cube : ∀ s : Fin 64, (cube s.val).card = vol s.val := by
  decide +kernel

theorem sep_cj : ∀ a b c d x : Bool, sepB a b c d = true → cjB a b x = true → cjB c d x = true → False := by
  decide

theorem disj_cube (s t : ℕ) (h : sepc s t = true) : Disjoint (cube s) (cube t) := by
  rw [Finset.disjoint_left]
  intro p hs ht
  simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hs ht
  unfold sepc sepg at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact sep_cj _ _ _ _ _ h hs.1.1 ht.1.1
  · exact sep_cj _ _ _ _ _ h hs.1.2 ht.1.2
  · exact sep_cj _ _ _ _ _ h hs.2 ht.2

theorem vol_sum {m : ℕ} (X : Fin m → ℕ) (hX : ∀ a, X a < 64) (hD : ∀ a b, a ≠ b → sepc (X a) (X b) = true) :
    ∑ a, vol (X a) ≤ 8 := by
  have e : ∀ a, vol (X a) = (cube (X a)).card := fun a => (card_cube ⟨X a, hX a⟩).symm
  simp only [e]
  rw [← Finset.card_biUnion]
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · intro a _ b _ hab
    exact disj_cube _ _ (hD a b hab)

def allb : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allb n p && p n

theorem allb_spec : ∀ (n : ℕ) (p : ℕ → Bool), allb n p = true → ∀ x, x < n → p x = true := by
  intro n
  induction n with
  | zero => intro p _ x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro p h x hx
    simp only [allb, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact ih p h.1 x hx
    · exact h.2

theorem imp_step {c r : Bool} (h : (!c || r) = true) (hc : c = true) : r = true := by
  rw [hc] at h
  simpa using h

theorem andt {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem allL_spec (L : List ℕ) (p : ℕ → Bool) (h : L.all p = true) (x : ℕ) (hx : x ∈ L) : p x = true :=
  List.all_eq_true.mp h x hx


def swapc {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) : AndCountCircuit n where
  size := C.size
  leftVars i := if sw i then C.rightVars i else C.leftVars i
  leftGates i := if sw i then C.rightGates i else C.leftGates i
  rightVars i := if sw i then C.leftVars i else C.rightVars i
  rightGates i := if sw i then C.leftGates i else C.rightGates i
  outVars := C.outVars
  outGates := C.outGates

theorem swap_gate {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) (U : Finset (Fin n)) :
    ∀ k : ℕ, ∀ i : Fin C.size, i.val = k → (swapc C sw).gateVal U i = C.gateVal U i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik
    have hc : ∀ j : Fin C.size, j < i → (swapc C sw).gateVal U j = C.gateVal U j :=
      fun j hl => ih j.val (by have := Fin.lt_def.mp hl; omega) j rfl
    rw [gate_eq (swapc C sw) U i, gate_eq C U i]
    show (sideTrue U (if sw i then C.rightVars i else C.leftVars i) (if sw i then C.rightGates i else C.leftGates i) i
        ((swapc C sw).gateVal U : Fin C.size → Bool) &&
      sideTrue U (if sw i then C.leftVars i else C.rightVars i) (if sw i then C.leftGates i else C.rightGates i) i
        ((swapc C sw).gateVal U : Fin C.size → Bool)) = _
    rw [side_congr (k := C.size) U _ _ i ((swapc C sw).gateVal U) (C.gateVal U) hc,
      side_congr (k := C.size) U _ _ i ((swapc C sw).gateVal U) (C.gateVal U) hc]
    cases sw i
    · rfl
    · simp only [ite_true]
      exact Bool.and_comm _ _

theorem swap_gv {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) (U : Finset (Fin n)) :
    (swapc C sw).gateVal U = C.gateVal U := funext (fun i => swap_gate C sw U _ i rfl)

theorem swap_eval {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) (U : Finset (Fin n)) :
    (swapc C sw).eval U = C.eval U := by
  unfold eval
  rw [swap_gv]
  rfl

theorem swap_sL {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) (U : Finset (Fin n)) (j : Fin C.size) :
    sL (swapc C sw) U j = if sw j then sR C U j else sL C U j := by
  unfold sL sR
  rw [swap_gv]
  show sideTrue U (if sw j then C.rightVars j else C.leftVars j) (if sw j then C.rightGates j else C.leftGates j) j (C.gateVal U) = _
  cases sw j <;> rfl

theorem swap_sR {n : ℕ} (C : AndCountCircuit n) (sw : Fin C.size → Bool) (U : Finset (Fin n)) (j : Fin C.size) :
    sR (swapc C sw) U j = if sw j then sL C U j else sR C U j := by
  unfold sL sR
  rw [swap_gv]
  show sideTrue U (if sw j then C.leftVars j else C.rightVars j) (if sw j then C.leftGates j else C.rightGates j) j (C.gateVal U) = _
  cases sw j <;> rfl

def canon (s : ℕ) : Bool := !(f1 s 0 && !f0 s 0) && !(f1 s 1 && !f0 s 1) && !(f1 s 2 && !f0 s 2)

theorem canon3 {n : ℕ} (C : AndCountCircuit n) (h : C.size = 3) (U : Finset (Fin n)) :
    canon (cod3 (swapc C (fun j => sL C U j && !sR C U j)) h U) = true := by
  have key : ∀ j : Fin C.size, (f1 (cod3 (swapc C (fun j => sL C U j && !sR C U j)) h U) j.val &&
      !f0 (cod3 (swapc C (fun j => sL C U j && !sR C U j)) h U) j.val) = false := by
    intro j
    rw [(cod3_bits (swapc C (fun j => sL C U j && !sR C U j)) h U j).1,
      (cod3_bits (swapc C (fun j => sL C U j && !sR C U j)) h U j).2, swap_sL, swap_sR]
    cases sL C U j <;> cases sR C U j <;> rfl
  have k0 := key ⟨0, by omega⟩
  have k1 := key ⟨1, by omega⟩
  have k2 := key ⟨2, by omega⟩
  unfold canon
  rw [k0, k1, k2]
  rfl

theorem cota3d {m : ℕ} (D : AndCountCircuit 8) (h3 : D.size = 3) (filas : Fin m → Finset (Fin 8))
    (hf : ∀ k, D.eval (filas k) = false) (ht : ∀ k u, u ∉ filas k → D.eval (insert u (filas k)) = true)
    (hd : ∀ a b : Fin m, a ≠ b → ∃ u ∈ filas b, u ∉ filas a) (hcov : ∀ v : Fin 8, ∃ k, v ∈ filas k) (k0 : Fin m)
    (hcan : canon (cod3 D h3 (filas k0)) = true)
    (fr : ∀ X : Fin m → ℕ, (∀ a, X a < 64) → canon (X k0) = true → (∀ a b : Fin m, a ≠ b → sepc (X a) (X b) = true) →
      (∀ w : Fin m, ∀ v : Fin 8, v ∉ filas w → ∀ L : List (Fin m), (∀ u ∈ L, v ∈ filas u) →
        bcc (X w) (orl (L.map X)) = true) → False) : False := by
  have hov : ∀ v, v ∉ D.outVars := by
    intro v hv
    obtain ⟨k, hk⟩ := hcov v
    have e := hf k
    unfold eval at e
    simp only [decide_eq_false_iff_not, not_or, not_exists, not_and] at e
    exact e.1 v hv hk
  refine fr (fun k => cod3 D h3 (filas k)) (fun k => cod3_lt D h3 (filas k)) hcan ?_ ?_
  · intro a b hab
    obtain ⟨u, hub, hua⟩ := hd a b hab
    exact sep3 D h3 (hf a) (hf b) u hub (ht a u hua)
  · intro w v hv L hL
    have e := bc3 D h3 (hov v) (hf w) (ht w v hv) (L.map filas)
      (fun U hU => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hU
        exact hL u hu)
    rw [List.map_map] at e
    exact e

theorem cota3 {m : ℕ} (C : AndCountCircuit 8) (h3 : C.size = 3) (filas : Fin m → Finset (Fin 8))
    (hf : ∀ k, C.eval (filas k) = false) (ht : ∀ k u, u ∉ filas k → C.eval (insert u (filas k)) = true)
    (hd : ∀ a b : Fin m, a ≠ b → ∃ u ∈ filas b, u ∉ filas a) (hcov : ∀ v : Fin 8, ∃ k, v ∈ filas k) (k0 : Fin m)
    (fr : ∀ X : Fin m → ℕ, (∀ a, X a < 64) → canon (X k0) = true → (∀ a b : Fin m, a ≠ b → sepc (X a) (X b) = true) →
      (∀ w : Fin m, ∀ v : Fin 8, v ∉ filas w → ∀ L : List (Fin m), (∀ u ∈ L, v ∈ filas u) →
        bcc (X w) (orl (L.map X)) = true) → False) : False :=
  cota3d (swapc C (fun j => sL C (filas k0) j && !sR C (filas k0) j)) h3 filas
    (fun k => (swap_eval C _ _).trans (hf k)) (fun k u hu => (swap_eval C _ _).trans (ht k u hu)) hd hcov k0
    (canon3 C h3 (filas k0)) fr

def filas : Fin 8 → Finset (Fin 8) := ![{1, 2}, {0, 1, 7}, {2, 3}, {0, 3, 4}, {0, 1, 4}, {2, 5}, {5, 6}, {0, 6}]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem filas_mis : ∀ k : Fin 8, (∀ x ∈ filas k, ∀ y ∈ filas k, ¬ ((x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 1) ∨ (x.val = 2 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 2) ∨ (x.val = 3 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 3) ∨ (x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 4) ∨ (x.val = 5 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 5) ∨ (x.val = 6 ∧ y.val = 7) ∨ (x.val = 7 ∧ y.val = 6))) ∧ (∀ u : Fin 8, u ∉ filas k → ∃ x ∈ filas k, ((u.val = 0 ∧ x.val = 2) ∨ (u.val = 2 ∧ x.val = 0) ∨ (u.val = 0 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 0) ∨ (u.val = 1 ∧ x.val = 3) ∨ (u.val = 3 ∧ x.val = 1) ∨ (u.val = 1 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 1) ∨ (u.val = 1 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 1) ∨ (u.val = 2 ∧ x.val = 4) ∨ (u.val = 4 ∧ x.val = 2) ∨ (u.val = 2 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 2) ∨ (u.val = 2 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 2) ∨ (u.val = 3 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 3) ∨ (u.val = 3 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 3) ∨ (u.val = 3 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 3) ∨ (u.val = 4 ∧ x.val = 5) ∨ (u.val = 5 ∧ x.val = 4) ∨ (u.val = 4 ∧ x.val = 6) ∨ (u.val = 6 ∧ x.val = 4) ∨ (u.val = 4 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 4) ∨ (u.val = 5 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 5) ∨ (u.val = 6 ∧ x.val = 7) ∨ (u.val = 7 ∧ x.val = 6))) := by
  decide +kernel

theorem filas_dist : ∀ a b : Fin 8, a ≠ b → ∃ u ∈ filas b, u ∉ filas a := by
  decide +kernel

theorem filas_cov : ∀ v : Fin 8, ∃ k : Fin 8, v ∈ filas k := by
  decide +kernel

def dom : List ℕ := [21, 22, 25, 26, 37, 38, 41, 42]

def dom0 : List ℕ := [21]

theorem dom_ok : ∀ t : Fin 64, vol t.val ≤ 1 → t.val ∈ dom := by
  decide +kernel

theorem dom0_ok : ∀ t : Fin 64, vol t.val ≤ 1 → canon t.val = true → t.val ∈ dom0 := by
  decide +kernel

def nestb : Bool := (dom0).all (fun s0 => !(decide (vol s0 + 7 ≤ 8) && canon s0) || (dom).all (fun s1 => !(decide (vol s0 + vol s1 + 6 ≤ 8) && (sepc s1 s0 && bcc s0 (orl [s1]))) || (dom).all (fun s2 => !(decide (vol s0 + vol s1 + vol s2 + 5 ≤ 8) && (sepc s2 s0 && (sepc s2 s1 && bcc s2 (orl [s1])))) || (dom).all (fun s3 => !(decide (vol s0 + vol s1 + vol s2 + vol s3 + 4 ≤ 8) && (sepc s3 s0 && (sepc s3 s1 && (sepc s3 s2 && (bcc s0 (orl [s2, s3]) && (bcc s1 (orl [s2, s3]) && bcc s3 (orl [s1]))))))) || (dom).all (fun s4 => !(decide (vol s0 + vol s1 + vol s2 + vol s3 + vol s4 + 3 ≤ 8) && (sepc s4 s0 && (sepc s4 s1 && (sepc s4 s2 && (sepc s4 s3 && (bcc s0 (orl [s3, s4]) && (bcc s1 (orl [s3, s4]) && (bcc s2 (orl [s0, s1, s4]) && (bcc s2 (orl [s3, s4]) && (bcc s3 (orl [s0, s1, s4]) && (bcc s4 (orl [s2, s3]) && bcc s4 (orl [s1])))))))))))) || (dom).all (fun s5 => !(decide (vol s0 + vol s1 + vol s2 + vol s3 + vol s4 + vol s5 + 2 ≤ 8) && (sepc s5 s0 && (sepc s5 s1 && (sepc s5 s2 && (sepc s5 s3 && (sepc s5 s4 && (bcc s1 (orl [s0, s2, s5]) && (bcc s3 (orl [s0, s2, s5]) && (bcc s4 (orl [s0, s2, s5]) && (bcc s5 (orl [s0, s1, s4]) && (bcc s5 (orl [s2, s3]) && (bcc s5 (orl [s3, s4]) && bcc s5 (orl [s1]))))))))))))) || (dom).all (fun s6 => !(decide (vol s0 + vol s1 + vol s2 + vol s3 + vol s4 + vol s5 + vol s6 + 1 ≤ 8) && (sepc s6 s0 && (sepc s6 s1 && (sepc s6 s2 && (sepc s6 s3 && (sepc s6 s4 && (sepc s6 s5 && (bcc s0 (orl [s5, s6]) && (bcc s1 (orl [s5, s6]) && (bcc s2 (orl [s5, s6]) && (bcc s3 (orl [s5, s6]) && (bcc s4 (orl [s5, s6]) && (bcc s6 (orl [s0, s1, s4]) && (bcc s6 (orl [s0, s2, s5]) && (bcc s6 (orl [s2, s3]) && (bcc s6 (orl [s3, s4]) && bcc s6 (orl [s1]))))))))))))))))) || (dom).all (fun s7 => !(decide (vol s0 + vol s1 + vol s2 + vol s3 + vol s4 + vol s5 + vol s6 + vol s7 + 0 ≤ 8) && (sepc s7 s0 && (sepc s7 s1 && (sepc s7 s2 && (sepc s7 s3 && (sepc s7 s4 && (sepc s7 s5 && (sepc s7 s6 && (bcc s0 (orl [s1, s3, s4, s7]) && (bcc s0 (orl [s6, s7]) && (bcc s1 (orl [s6, s7]) && (bcc s2 (orl [s1, s3, s4, s7]) && (bcc s2 (orl [s6, s7]) && (bcc s3 (orl [s6, s7]) && (bcc s4 (orl [s6, s7]) && (bcc s5 (orl [s1, s3, s4, s7]) && (bcc s5 (orl [s6, s7]) && (bcc s6 (orl [s1, s3, s4, s7]) && (bcc s7 (orl [s0, s1, s4]) && (bcc s7 (orl [s0, s2, s5]) && (bcc s7 (orl [s2, s3]) && (bcc s7 (orl [s3, s4]) && (bcc s7 (orl [s5, s6]) && bcc s7 (orl [s1])))))))))))))))))))))))) || false))))))))

theorem nest_ok : nestb = true := by
  decide +kernel

theorem fin_row (X : Fin 8 → ℕ) (hX : ∀ a, X a < 64) (hcan : canon (X 0) = true) (hD : ∀ a b : Fin 8, a ≠ b → sepc (X a) (X b) = true)
    (hB : ∀ w : Fin 8, ∀ v : Fin 8, v ∉ filas w → ∀ L : List (Fin 8), (∀ u ∈ L, v ∈ filas u) → bcc (X w) (orl (L.map X)) = true) :
    False := by
  have hV := vol_sum X hX hD
  rw [Fin.sum_univ_eight] at hV
  have p0 := vol_pos (X 0)
  have p1 := vol_pos (X 1)
  have p2 := vol_pos (X 2)
  have p3 := vol_pos (X 3)
  have p4 := vol_pos (X 4)
  have p5 := vol_pos (X 5)
  have p6 := vol_pos (X 6)
  have p7 := vol_pos (X 7)
  have r0 : _ := nest_ok
  have r1 := imp_step (allL_spec _ _ r0 (X 0) (dom0_ok ⟨X 0, hX 0⟩ (by simp only; omega) hcan)) (andt (decide_eq_true (by omega)) (hcan))
  have r2 := imp_step (allL_spec _ _ r1 (X 1) (dom_ok ⟨X 1, hX 1⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 1 0 (by decide)) ((hB 0 7 (by decide) [1] (by decide)))))
  have r3 := imp_step (allL_spec _ _ r2 (X 2) (dom_ok ⟨X 2, hX 2⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 2 0 (by decide)) (andt (hD 2 1 (by decide)) ((hB 2 7 (by decide) [1] (by decide))))))
  have r4 := imp_step (allL_spec _ _ r3 (X 3) (dom_ok ⟨X 3, hX 3⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 3 0 (by decide)) (andt (hD 3 1 (by decide)) (andt (hD 3 2 (by decide)) (andt (hB 0 3 (by decide) [2, 3] (by decide)) (andt (hB 1 3 (by decide) [2, 3] (by decide)) ((hB 3 7 (by decide) [1] (by decide)))))))))
  have r5 := imp_step (allL_spec _ _ r4 (X 4) (dom_ok ⟨X 4, hX 4⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 4 0 (by decide)) (andt (hD 4 1 (by decide)) (andt (hD 4 2 (by decide)) (andt (hD 4 3 (by decide)) (andt (hB 0 4 (by decide) [3, 4] (by decide)) (andt (hB 1 4 (by decide) [3, 4] (by decide)) (andt (hB 2 1 (by decide) [0, 1, 4] (by decide)) (andt (hB 2 4 (by decide) [3, 4] (by decide)) (andt (hB 3 1 (by decide) [0, 1, 4] (by decide)) (andt (hB 4 3 (by decide) [2, 3] (by decide)) ((hB 4 7 (by decide) [1] (by decide))))))))))))))
  have r6 := imp_step (allL_spec _ _ r5 (X 5) (dom_ok ⟨X 5, hX 5⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 5 0 (by decide)) (andt (hD 5 1 (by decide)) (andt (hD 5 2 (by decide)) (andt (hD 5 3 (by decide)) (andt (hD 5 4 (by decide)) (andt (hB 1 2 (by decide) [0, 2, 5] (by decide)) (andt (hB 3 2 (by decide) [0, 2, 5] (by decide)) (andt (hB 4 2 (by decide) [0, 2, 5] (by decide)) (andt (hB 5 1 (by decide) [0, 1, 4] (by decide)) (andt (hB 5 3 (by decide) [2, 3] (by decide)) (andt (hB 5 4 (by decide) [3, 4] (by decide)) ((hB 5 7 (by decide) [1] (by decide)))))))))))))))
  have r7 := imp_step (allL_spec _ _ r6 (X 6) (dom_ok ⟨X 6, hX 6⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 6 0 (by decide)) (andt (hD 6 1 (by decide)) (andt (hD 6 2 (by decide)) (andt (hD 6 3 (by decide)) (andt (hD 6 4 (by decide)) (andt (hD 6 5 (by decide)) (andt (hB 0 5 (by decide) [5, 6] (by decide)) (andt (hB 1 5 (by decide) [5, 6] (by decide)) (andt (hB 2 5 (by decide) [5, 6] (by decide)) (andt (hB 3 5 (by decide) [5, 6] (by decide)) (andt (hB 4 5 (by decide) [5, 6] (by decide)) (andt (hB 6 1 (by decide) [0, 1, 4] (by decide)) (andt (hB 6 2 (by decide) [0, 2, 5] (by decide)) (andt (hB 6 3 (by decide) [2, 3] (by decide)) (andt (hB 6 4 (by decide) [3, 4] (by decide)) ((hB 6 7 (by decide) [1] (by decide)))))))))))))))))))
  have r8 := imp_step (allL_spec _ _ r7 (X 7) (dom_ok ⟨X 7, hX 7⟩ (by simp only; omega))) (andt (decide_eq_true (by omega)) (andt (hD 7 0 (by decide)) (andt (hD 7 1 (by decide)) (andt (hD 7 2 (by decide)) (andt (hD 7 3 (by decide)) (andt (hD 7 4 (by decide)) (andt (hD 7 5 (by decide)) (andt (hD 7 6 (by decide)) (andt (hB 0 0 (by decide) [1, 3, 4, 7] (by decide)) (andt (hB 0 6 (by decide) [6, 7] (by decide)) (andt (hB 1 6 (by decide) [6, 7] (by decide)) (andt (hB 2 0 (by decide) [1, 3, 4, 7] (by decide)) (andt (hB 2 6 (by decide) [6, 7] (by decide)) (andt (hB 3 6 (by decide) [6, 7] (by decide)) (andt (hB 4 6 (by decide) [6, 7] (by decide)) (andt (hB 5 0 (by decide) [1, 3, 4, 7] (by decide)) (andt (hB 5 6 (by decide) [6, 7] (by decide)) (andt (hB 6 0 (by decide) [1, 3, 4, 7] (by decide)) (andt (hB 7 1 (by decide) [0, 1, 4] (by decide)) (andt (hB 7 2 (by decide) [0, 2, 5] (by decide)) (andt (hB 7 3 (by decide) [2, 3] (by decide)) (andt (hB 7 4 (by decide) [3, 4] (by decide)) (andt (hB 7 5 (by decide) [5, 6] (by decide)) ((hB 7 7 (by decide) [1] (by decide))))))))))))))))))))))))))
  exact Bool.false_ne_true r8

end PEqualNP.Outside.L_meta_138889

theorem PEqualNP.Outside.L_meta_138889 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  intro h
  obtain ⟨C, -, hs, hC⟩ := h
  have hf : ∀ k, C.eval (PEqualNP.Outside.L_meta_138889.filas k) = false := fun k => (hC (PEqualNP.Outside.L_meta_138889.filas k) (PEqualNP.Outside.L_meta_138889.filas_mis k)).1
  have ht : ∀ k u, u ∉ PEqualNP.Outside.L_meta_138889.filas k → C.eval (insert u (PEqualNP.Outside.L_meta_138889.filas k)) = true := fun k => (hC (PEqualNP.Outside.L_meta_138889.filas k) (PEqualNP.Outside.L_meta_138889.filas_mis k)).2
  rcases Nat.lt_or_ge C.size 3 with hlt | hge
  · exact PEqualNP.Outside.L_meta_138889.cota C PEqualNP.Outside.L_meta_138889.filas (N := 2) (by omega) (by norm_num) PEqualNP.Outside.L_meta_138889.filas_dist hf ht
  · exact PEqualNP.Outside.L_meta_138889.cota3 C (by omega) PEqualNP.Outside.L_meta_138889.filas hf ht PEqualNP.Outside.L_meta_138889.filas_dist PEqualNP.Outside.L_meta_138889.filas_cov 0 PEqualNP.Outside.L_meta_138889.fin_row
