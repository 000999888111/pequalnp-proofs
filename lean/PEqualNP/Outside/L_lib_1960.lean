import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1960_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private lemma list_getD_append_lt {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD, List.getElem?_append_left h]

private lemma list_getD_append_ge {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : a.length ≤ i) : (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp only [List.getD, List.getElem?_append_right h]

private lemma wires_length_aux (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp only [List.length_append, List.length_singleton]
      omega

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  exact wires_length_aux C.gates x

private lemma wires_append_gate (gs : List Gate) (g : Gate) (x : List Bool) :
    ({ gates := gs ++ [g], output := 0 } : Circuit).wires x =
    ({ gates := gs, output := 0 } : Circuit).wires x ++
      [g.op.eval (g.inputs.map fun i => (({ gates := gs, output := 0 } : Circuit).wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def unitVec (m : Nat) (l : Fin m) : List Bool :=
  List.ofFn (fun h : Fin m => decide (h = l))

private lemma unitVec_length (m : Nat) (l : Fin m) : (unitVec m l).length = m := by
  simp [unitVec]

private lemma unitVec_getD (m : Nat) (l : Fin m) (w : Nat) (hw : w < m) :
    (unitVec m l).getD w false = decide (w = l.val) := by
  simp only [unitVec, List.getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some, Fin.ext_iff]

private def Fits (n : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def Makes (n : Nat) (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) : Prop :=
  ReadsBack (2 * n) C ∧
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
    (C.wires (unitVec (2 * n) l)).getD w false =
      decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private def Shallow (n : Nat) (C : Circuit) (h : Nat) : Prop :=
  ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
    ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)

private def Valid (n h d : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ Fits n M ∧ ∃ C, Makes n M C ∧ Shallow n C h

private def Lost (n : Nat) (M B : Bool → Fin n → Finset (Fin n)) : Nat :=
  Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card + (M true i \ B true i).card)

private def targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (fun j : Fin n => ⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩)

private lemma targetLit_inj (n : Nat) (i : Fin n) :
    Function.Injective (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
  intro j1 j2 heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  apply Fin.ext
  by_cases h1 : j1 = i <;> by_cases h2 : j2 = i <;> simp only [h1, h2, ↓reduceIte] at hv <;> omega

private lemma card_targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) :
    (targetSupp n i S).card = S.card :=
  Finset.card_image_of_injective S (targetLit_inj n i)

private lemma fits_iff_or {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i z : Fin n) (hne : i ≠ z) :
    (∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ↔
    ((i ∈ M false i ∧ i ∈ M true z) ∨ (z ∈ M false i ∧ z ∈ M true z)) := by
  constructor
  · rintro ⟨j, h1, h2, hiff⟩
    by_cases hji : j = i
    · left; subst hji; exact ⟨h1, h2⟩
    · have hjz : j = z := by
        by_contra hnz
        exact hji (hiff.mpr hnz)
      right; subst hjz; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨i, h1, h2, by simp [hne]⟩
    · exact ⟨z, h1, h2, by simp [hne.symm]⟩

private structure Built (m H : Nat) where
  gates : List Gate
  lvl : Nat → Nat
  supp : Nat → Finset (Fin m)
  hRB : ReadsBack m { gates := gates, output := 0 }
  hOr2 : ∀ g ∈ gates, g.op = GateOp.or ∧ g.inputs.length = 2
  hLvl0 : ∀ w < m, lvl w = 0
  hSupp0 : ∀ w (hw : w < m), supp w = {⟨w, hw⟩}
  hLvlLe : ∀ j < gates.length, lvl (m + j) ≤ H
  hLvlG : ∀ j < gates.length, ∀ w ∈ (gateAt { gates := gates, output := 0 } j).inputs, lvl w < lvl (m + j)
  hEval : ∀ w < m + gates.length, ∀ l : Fin m,
    (({ gates := gates, output := 0 } : Circuit).wires (unitVec m l)).getD w false = decide (l ∈ supp w)

private def Built.init (m H : Nat) : Built m H where
  gates := []
  lvl := fun _ => 0
  supp := fun w => if hw : w < m then {⟨w, hw⟩} else ∅
  hRB := fun j hj => by simp at hj
  hOr2 := fun _ hg => by simp at hg
  hLvl0 := fun _ _ => rfl
  hSupp0 := fun w hw => by simp only [hw, ↓reduceDIte]
  hLvlLe := fun j hj => by simp at hj
  hLvlG := fun j hj => by simp at hj
  hEval := fun w hw l => by
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [Circuit.wires, List.foldl_nil, unitVec_getD m l w hw, hw, ↓reduceDIte,
      Finset.mem_singleton, Fin.ext_iff, eq_comm]

private def Built.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) : Built m H where
  gates := B.gates ++ [⟨GateOp.or, [u, v]⟩]
  lvl := fun w => if w = m + B.gates.length then max (B.lvl u) (B.lvl v) + 1 else B.lvl w
  supp := fun w => if w = m + B.gates.length then B.supp u ∪ B.supp v else B.supp w
  hRB := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      exact B.hRB j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  hOr2 := by
    intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact B.hOr2 g h1
    · exact ⟨rfl, rfl⟩
  hLvl0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hLvl0 w hw
  hSupp0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hSupp0 w hw
  hLvlLe := by
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hne : m + j ≠ m + B.gates.length := by omega
      simp only [hne, ↓reduceIte]
      exact B.hLvlLe j hlt
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      simp only [↓reduceIte]
      omega
  hLvlG := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      have hwm : w < m + j := B.hRB j hlt w hw
      have hne1 : w ≠ m + B.gates.length := by omega
      have hne2 : m + j ≠ m + B.gates.length := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact B.hLvlG j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw' | hw'
      · rw [hw']
        have hne : u ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_left _ _)
      · rw [hw']
        have hne : v ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_right _ _)
  hEval := by
    intro w hw l
    rw [List.length_append, List.length_singleton] at hw
    rw [wires_append_gate]
    have hlen : (({ gates := B.gates, output := 0 } : Circuit).wires (unitVec m l)).length =
        m + B.gates.length := by
      rw [wires_length, unitVec_length, Circuit.size]
    by_cases hlt : w < m + B.gates.length
    · have hne : w ≠ m + B.gates.length := by omega
      rw [list_getD_append_lt _ _ w false (by omega)]
      simp only [hne, ↓reduceIte]
      exact B.hEval w hlt l
    · have hweq : w = m + B.gates.length := by omega
      subst hweq
      rw [list_getD_append_ge _ _ (m + B.gates.length) false (by omega), hlen, Nat.sub_self]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [B.hEval u hu l, B.hEval v hv l]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, Finset.mem_union]
      by_cases h1 : l ∈ B.supp u <;> by_cases h2 : l ∈ B.supp v <;> simp [h1, h2]

private def Extends {m H : Nat} (B1 B2 : Built m H) : Prop :=
  B1.gates.length ≤ B2.gates.length ∧
  ∀ w < m + B1.gates.length, B2.lvl w = B1.lvl w ∧ B2.supp w = B1.supp w

private lemma Extends.refl {m H : Nat} (B : Built m H) : Extends B B :=
  ⟨le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma Extends.trans {m H : Nat} {B1 B2 B3 : Built m H}
    (h12 : Extends B1 B2) (h23 : Extends B2 B3) : Extends B1 B3 :=
  ⟨le_trans h12.1 h23.1, fun w hw => by
    have h1 := h12.2 w hw
    have hle := h12.1
    have h2 := h23.2 w (by omega)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

private lemma Extends.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    Extends B (B.pushOr u v hu hv hlu hlv) := by
  refine ⟨by simp [Built.pushOr], fun w hw => ?_⟩
  have hne : w ≠ m + B.gates.length := by omega
  simp [Built.pushOr, hne]

private lemma pushOr_len {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).gates.length = B.gates.length + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_lvl {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).lvl (m + B.gates.length) = max (B.lvl u) (B.lvl v) + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_supp {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).supp (m + B.gates.length) = B.supp u ∪ B.supp v := by
  simp [Built.pushOr]

private lemma pushOrArray {m H : Nat} (N : Nat) (B : Built m H)
    (u v : Fin N → Nat)
    (hu : ∀ q, u q < m + B.gates.length ∧ B.lvl (u q) < H)
    (hv : ∀ q, v q < m + B.gates.length ∧ B.lvl (v q) < H) :
    ∃ (B' : Built m H) (out : Fin N → Nat),
      Extends B B' ∧
      B'.gates.length = B.gates.length + N ∧
      ∀ q, out q < m + B'.gates.length ∧
        B'.lvl (out q) = max (B.lvl (u q)) (B.lvl (v q)) + 1 ∧
        B'.supp (out q) = B.supp (u q) ∪ B.supp (v q) := by
  induction N generalizing B with
  | zero =>
      exact ⟨B, fun q => Fin.elim0 q, Extends.refl B, by omega, fun q => Fin.elim0 q⟩
  | succ N ih =>
      rcases ih B (fun q => u q.castSucc) (fun q => v q.castSucc)
        (fun q => hu q.castSucc) (fun q => hv q.castSucc) with ⟨B1, out1, hE1, hLen1, hSp1⟩
      let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      have huL : u last < m + B1.gates.length := by have := (hu last).1; omega
      have hvL : v last < m + B1.gates.length := by have := (hv last).1; omega
      have hlu_eq : B1.lvl (u last) = B.lvl (u last) := (hE1.2 _ (hu last).1).1
      have hlv_eq : B1.lvl (v last) = B.lvl (v last) := (hE1.2 _ (hv last).1).1
      have hsu_eq : B1.supp (u last) = B.supp (u last) := (hE1.2 _ (hu last).1).2
      have hsv_eq : B1.supp (v last) = B.supp (v last) := (hE1.2 _ (hv last).1).2
      let B2 := B1.pushOr (u last) (v last) huL hvL (by rw [hlu_eq]; exact (hu last).2) (by rw [hlv_eq]; exact (hv last).2)
      have hE2 : Extends B1 B2 := Extends.pushOr B1 _ _ _ _ _ _
      have hLen2 : B2.gates.length = B1.gates.length + 1 := pushOr_len B1 _ _ _ _ _ _
      let out2 : Fin (N + 1) → Nat := fun q =>
        if hq : q.val < N then out1 ⟨q.val, hq⟩ else m + B1.gates.length
      refine ⟨B2, out2, hE1.trans hE2, by omega, fun q => ?_⟩
      by_cases hq : q.val < N
      · simp only [out2, hq, ↓reduceDIte]
        have h1 := hSp1 ⟨q.val, hq⟩
        have hqeq : (⟨q.val, hq⟩ : Fin N).castSucc = q := Fin.ext rfl
        rw [hqeq] at h1
        refine ⟨by omega, ?_, ?_⟩
        · rw [(hE2.2 _ h1.1).1]; exact h1.2.1
        · rw [(hE2.2 _ h1.1).2]; exact h1.2.2
      · simp only [out2, hq, ↓reduceDIte]
        have hqeq : q = last := Fin.ext (by have := q.isLt; dsimp [last]; omega)
        subst hqeq
        refine ⟨by omega, ?_, ?_⟩
        · dsimp [B2]; rw [pushOr_new_lvl, hlu_eq, hlv_eq]
        · dsimp [B2]; rw [pushOr_new_supp, hsu_eq, hsv_eq]

private lemma buildTreeWires {m H : Nat} : ∀ (k : Nat) (base : Nat), base + k ≤ H →
    ∀ (B : Built m H) (L : List Nat),
      1 ≤ L.length → L.length ≤ 2 ^ k →
      (∀ w ∈ L, w < m + B.gates.length ∧ B.lvl w ≤ base) →
      ∃ (B' : Built m H) (w : Nat),
        Extends B B' ∧
        B'.gates.length + 1 ≤ B.gates.length + L.length ∧
        w < m + B'.gates.length ∧
        B'.lvl w ≤ base + k ∧
        B'.supp w = L.toFinset.biUnion B.supp := by
  intro k
  induction k with
  | zero =>
      intro base _ B L hne hle hL
      have hlen1 : L.length = 1 := by simp only [Nat.pow_zero] at hle; omega
      cases L with
      | nil => simp at hne
      | cons a t =>
          cases t with
          | nil =>
              have ha := hL a (by simp)
              refine ⟨B, a, Extends.refl B, by simp, ha.1, by omega, by simp⟩
          | cons _ _ => simp at hlen1
  | succ k ih =>
      intro base hbase B L hne hle hL
      by_cases hle' : L.length ≤ 2 ^ k
      · rcases ih base (by omega) B L hne hle' hL with ⟨B', w, hE, hSz, hw, hlvl, hsupp⟩
        exact ⟨B', w, hE, hSz, hw, by omega, hsupp⟩
      · have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        let L1 := L.take (2 ^ k)
        let L2 := L.drop (2 ^ k)
        have hL1_len : L1.length = 2 ^ k := List.length_take_of_le (by omega)
        have hL2_len : L2.length = L.length - 2 ^ k := List.length_drop
        have hL1_mem : ∀ w ∈ L1, w ∈ L := fun w hw => List.mem_of_mem_take hw
        have hL2_mem : ∀ w ∈ L2, w ∈ L := fun w hw => List.mem_of_mem_drop hw
        rcases ih base (by omega) B L1 (by omega) (by omega) (fun w hw => hL w (hL1_mem w hw)) with
          ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
        rcases ih base (by omega) B1 L2 (by omega) (by omega) (fun w hw => by
          have h0 := hL w (hL2_mem w hw)
          exact ⟨by have := hE1.1; omega, by rw [(hE1.2 w h0.1).1]; exact h0.2⟩) with
          ⟨B2, w2, hE2, hSz2, hw2, hlvl2, hsupp2⟩
        have hw1' : w1 < m + B2.gates.length := by have := hE2.1; omega
        have hlu : B2.lvl w1 < H := by rw [(hE2.2 w1 hw1).1]; omega
        have hlv : B2.lvl w2 < H := by omega
        let B3 := B2.pushOr w1 w2 hw1' hw2 hlu hlv
        have hE3 : Extends B2 B3 := Extends.pushOr B2 _ _ _ _ _ _
        have hLen3 : B3.gates.length = B2.gates.length + 1 := pushOr_len B2 _ _ _ _ _ _
        refine ⟨B3, m + B2.gates.length, (hE1.trans hE2).trans hE3, by omega, by omega, ?_, ?_⟩
        · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
        · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
          have hcongr2 : L2.toFinset.biUnion B1.supp = L2.toFinset.biUnion B.supp := by
            refine Finset.biUnion_congr rfl (fun w hw => ?_)
            have h0 := hL w (hL2_mem w (List.mem_toFinset.mp hw))
            exact (hE1.2 w h0.1).2
          rw [hcongr2]
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro (⟨w, hw, hx⟩ | ⟨w, hw, hx⟩)
            · exact ⟨w, hL1_mem w hw, hx⟩
            · exact ⟨w, hL2_mem w hw, hx⟩
          · rintro ⟨w, hw, hx⟩
            have hmem : w ∈ L1 ++ L2 := by rw [List.take_append_drop]; exact hw
            rcases List.mem_append.mp hmem with hw1 | hw2
            · left; exact ⟨w, hw1, hx⟩
            · right; exact ⟨w, hw2, hx⟩

private lemma exists_depth_h_circuit {n h : Nat} (M : Bool → Fin n → Finset (Fin n))
    (hself : ∀ b i, i ∈ M b i) (hcard : ∀ b i, (M b i).card ≤ 2 ^ h) :
    ∃ C : Circuit, Makes n M C ∧ Shallow n C h := by
  have hbuild_side : ∀ (b : Bool) (B0 : Built (2 * n) h) (r : Nat), r ≤ n →
      ∃ (B' : Built (2 * n) h) (W : ∀ i : Fin n, i.val < r → Nat),
        Extends B0 B' ∧
        ∀ i (hi : i.val < r),
          W i hi < 2 * n + B'.gates.length ∧
          B'.supp (W i hi) = targetSupp n i (M b i) := by
    intro b B0 r
    induction r with
    | zero =>
        intro _
        exact ⟨B0, fun _ hi => False.elim (Nat.not_lt_zero _ hi), Extends.refl B0,
          fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ r0 ih =>
        intro hr0
        rcases ih (by omega) with ⟨B1, W1, hE1, hSp1⟩
        let i0 : Fin n := ⟨r0, by omega⟩
        let S0 : Finset (Fin (2 * n)) := targetSupp n i0 (M b i0)
        let L : List Nat := S0.toList.map Fin.val
        have hL_len : L.length = (M b i0).card := by
          dsimp [L, S0]; rw [List.length_map, Finset.length_toList, card_targetSupp]
        have hL_pos : 1 ≤ L.length := by
          rw [hL_len]; exact Finset.card_pos.mpr ⟨i0, hself b i0⟩
        have hL_le : L.length ≤ 2 ^ h := by rw [hL_len]; exact hcard b i0
        have hL_ok : ∀ w ∈ L, w < 2 * n + B1.gates.length ∧ B1.lvl w ≤ 0 := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
          exact ⟨by have := l.isLt; omega, by rw [B1.hLvl0 _ l.isLt]⟩
        rcases buildTreeWires h 0 (by omega) B1 L hL_pos hL_le hL_ok with
          ⟨B2, w0, hE12, _, hw0, _, hsupp0⟩
        have hsupp0' : B2.supp w0 = targetSupp n i0 (M b i0) := by
          rw [hsupp0]
          ext l
          simp only [Finset.mem_biUnion, List.mem_toFinset, L, S0, List.mem_map, Finset.mem_toList]
          constructor
          · rintro ⟨w, ⟨l', hl', rfl⟩, hl⟩
            rw [B1.hSupp0 _ l'.isLt, Finset.mem_singleton] at hl
            rwa [hl]
          · intro hl
            refine ⟨l.val, ⟨l, hl, rfl⟩, ?_⟩
            rw [B1.hSupp0 _ l.isLt]; simp
        let W2 : ∀ i : Fin n, i.val < r0 + 1 → Nat := fun i hi =>
          if hlt : i.val < r0 then W1 i hlt else w0
        refine ⟨B2, W2, hE1.trans hE12, fun i hi => ?_⟩
        by_cases hlt : i.val < r0
        · simp only [W2, hlt, ↓reduceDIte]
          have h1 := hSp1 i hlt
          refine ⟨by have := hE12.1; omega, ?_⟩
          rw [(hE12.2 _ h1.1).2]; exact h1.2
        · simp only [W2, hlt, ↓reduceDIte]
          have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst heq
          exact ⟨hw0, hsupp0'⟩
  rcases hbuild_side false (Built.init (2 * n) h) n (le_refl n) with ⟨B1, Wf, _, hSpF⟩
  rcases hbuild_side true B1 n (le_refl n) with ⟨B2, Wt, hE12, hSpT⟩
  let C : Circuit := { gates := B2.gates, output := 0 }
  refine ⟨C, ⟨B2.hRB, B2.hOr2, fun b i => ?_⟩,
    ⟨B2.lvl, B2.hLvl0, fun j hj => ⟨B2.hLvlLe j hj, B2.hLvlG j hj⟩⟩⟩
  cases b
  · have hi := hSpF i i.isLt
    have hw : Wf i i.isLt < 2 * n + B2.gates.length := by have := hE12.1; omega
    refine ⟨Wf i i.isLt, hw, fun l => ?_⟩
    rw [B2.hEval (Wf i i.isLt) hw l, (hE12.2 _ hi.1).2, hi.2]
    simp only [targetSupp, Finset.mem_image]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
  · have hi := hSpT i i.isLt
    refine ⟨Wt i i.isLt, hi.1, fun l => ?_⟩
    rw [B2.hEval (Wt i i.isLt) hi.1 l, hi.2]
    simp only [targetSupp, Finset.mem_image]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩

private def Pairs (m : Nat) : Finset (Fin m × Fin m) :=
  ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

private lemma mem_pairs {m : Nat} (p : Fin m × Fin m) :
    p ∈ Pairs m ↔ p.1 < p.2 := by
  rcases p with ⟨a, b⟩
  simp [Pairs]

private lemma card_pairs (m : Nat) : (Pairs m).card = m.choose 2 := by
  induction m with
  | zero => simp [Pairs]
  | succ m ih =>
      have hsplit : Pairs (m + 1) =
          (Pairs m).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
          (Finset.univ : Finset (Fin m)).image (fun a => (a.castSucc, Fin.last m)) := by
        ext ⟨a, b⟩
        simp only [mem_pairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · intro hlt
          by_cases hbm : b.val < m
          · left
            refine ⟨(⟨a.val, by omega⟩, ⟨b.val, hbm⟩), ?_, ?_, ?_⟩
            · exact hlt
            · exact Fin.ext rfl
            · exact Fin.ext rfl
          · right
            have hbeq : b = Fin.last m := Fin.ext (by have := b.isLt; dsimp [Fin.last]; omega)
            have ham : a.val < m := by
              have : a.val < b.val := hlt
              have := b.isLt; omega
            exact ⟨⟨a.val, ham⟩, Fin.ext rfl, hbeq.symm⟩
        · rintro (⟨⟨a1, b1⟩, hlt, rfl, rfl⟩ | ⟨a1, rfl, rfl⟩)
          · exact hlt
          · exact a1.isLt
      have hdisj : Disjoint ((Pairs m).image (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin m)).image (fun a => (a.castSucc, Fin.last m))) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a1, b1⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨a2, _, heq⟩
        have hb : b1.castSucc = Fin.last m := (Prod.mk.inj heq).2.symm
        have hv := congrArg Fin.val hb
        have := b1.isLt; dsimp [Fin.last] at hv; omega
      have hinj1 : Function.Injective (fun p : Fin m × Fin m => (p.1.castSucc, p.2.castSucc)) := by
        intro p1 p2 h
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
      have hinj2 : Function.Injective (fun a : Fin m => (a.castSucc, Fin.last m)) := by
        intro a1 a2 h
        exact Fin.ext (by simpa using congrArg Fin.val (Prod.mk.inj h).1)
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, ih, Finset.card_univ, Fintype.card_fin]
      rw [show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1, Nat.choose_one_right]
      omega

private lemma valid_regular {n h d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) :
    (∀ b i, ((M b i).erase i).card = d) ∧
    (∀ b i, (M b i).card = d + 1) ∧
    (∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) ∧
    (∀ z : Fin n, (Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i)).card = d) := by
  have hself : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  have hle : ∀ b i, ((M b i).erase i).card ≤ d := by
    intro b i
    rw [Finset.card_erase_of_mem (hself b i)]
    have := (hV.1 b i).2
    omega
  let offP : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  have hoff_card : offP.card = 2 * n * d := by
    have hbij : (Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i)).image
        (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) = offP := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase,
        offP, Finset.mem_filter, Finset.mem_product, and_self, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i1, j1⟩, ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
      · intro hne; exact ⟨⟨i, j⟩, ⟨hne.symm, trivial⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    rw [Finset.card_sigma _ _]
    have heach : ∀ i : Fin n, (Finset.univ.erase i).card = 2 * d := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hcov : ∀ p ∈ offP,
      1 ≤ (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
          (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0) := by
    intro ⟨i, z⟩ hp
    have hne : i ≠ z := (Finset.mem_filter.mp hp).2
    have hfit := (fits_iff_or M i z hne).mp (hV.2.1 i z hne)
    rcases hfit with ⟨_, hiz⟩ | ⟨hzi, _⟩
    · have hm : i ∈ (M true z).erase z := Finset.mem_erase.mpr ⟨hne, hiz⟩
      simp only [hm, ↓reduceIte]; split_ifs <;> omega
    · have hm : z ∈ (M false i).erase i := Finset.mem_erase.mpr ⟨hne.symm, hzi⟩
      simp only [hm, ↓reduceIte]; split_ifs <;> omega
  have hsum_f : offP.sum (fun p => if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) =
      Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) := by
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.sigma (fun i : Fin n => (M false i).erase i)).image
        (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) =
        offP.filter (fun p => p.2 ∈ (M false p.1).erase p.1) := by
      ext ⟨i, z⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        offP, Finset.mem_product, and_self, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i1, z1⟩, ⟨hne, hz⟩, rfl, rfl⟩; exact ⟨hne.symm, hne, hz⟩
      · rintro ⟨_, hne, hz⟩; exact ⟨⟨i, z⟩, ⟨hne, hz⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    exact Finset.card_sigma _ _
  have hsum_t : offP.sum (fun p => if p.1 ∈ (M true p.2).erase p.2 then 1 else 0) =
      Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) := by
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.sigma (fun z : Fin n => (M true z).erase z)).image
        (fun x : (_ : Fin n) × Fin n => (x.2, x.1)) =
        offP.filter (fun p => p.1 ∈ (M true p.2).erase p.2) := by
      ext ⟨i, z⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        offP, Finset.mem_product, and_self, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨z1, i1⟩, ⟨hne, hi⟩, rfl, rfl⟩; exact ⟨hne, hne, hi⟩
      · rintro ⟨_, hne, hi⟩; exact ⟨⟨z, i⟩, ⟨hne, hi⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    exact Finset.card_sigma _ _
  have hsum_le_f : Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) ≤ n * d := by
    calc Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card)
        ≤ Finset.univ.sum (fun _ : Fin n => d) := Finset.sum_le_sum (fun i _ => hle false i)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_le_t : Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) ≤ n * d := by
    calc Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card)
        ≤ Finset.univ.sum (fun _ : Fin n => d) := Finset.sum_le_sum (fun z _ => hle true z)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_ge : offP.card ≤
      Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) +
      Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) := by
    rw [← hsum_f, ← hsum_t, ← Finset.sum_add_distrib]
    calc offP.card = offP.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ offP.sum (fun p => (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
            (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) := Finset.sum_le_sum hcov
  have hsum_eq_f : Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) = n * d := by
    have : 2 * n * d = n * d + n * d := by ring
    omega
  have hsum_eq_t : Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) = n * d := by
    have : 2 * n * d = n * d + n * d := by ring
    omega
  have hreg_er : ∀ b i, ((M b i).erase i).card = d := by
    intro b i
    cases b
    · have hsum_diff : Finset.univ.sum (fun j : Fin n => d - ((M false j).erase j).card) = 0 := by
        have hadd : Finset.univ.sum (fun j : Fin n => ((M false j).erase j).card) +
            Finset.univ.sum (fun j : Fin n => d - ((M false j).erase j).card) =
            Finset.univ.sum (fun _ : Fin n => d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := hle false j; omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        omega
      have h0 := (Finset.sum_eq_zero_iff.mp hsum_diff) i (Finset.mem_univ i)
      have := hle false i; omega
    · have hsum_diff : Finset.univ.sum (fun j : Fin n => d - ((M true j).erase j).card) = 0 := by
        have hadd : Finset.univ.sum (fun j : Fin n => ((M true j).erase j).card) +
            Finset.univ.sum (fun j : Fin n => d - ((M true j).erase j).card) =
            Finset.univ.sum (fun _ : Fin n => d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := hle true j; omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        omega
      have h0 := (Finset.sum_eq_zero_iff.mp hsum_diff) i (Finset.mem_univ i)
      have := hle true i; omega
  have hreg_card : ∀ b i, (M b i).card = d + 1 := by
    intro b i
    have h1 := hreg_er b i
    rw [Finset.card_erase_of_mem (hself b i)] at h1
    have hpos : 1 ≤ (M b i).card := Finset.card_pos.mpr ⟨i, hself b i⟩
    omega
  have hcomp : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z) := by
    have hsum_exc : offP.sum (fun p =>
        ((if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
         (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) - 1) = 0 := by
      have hadd : offP.sum (fun _ => 1) + offP.sum (fun p =>
          ((if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
           (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) - 1) =
          offP.sum (fun p => (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
           (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have := hcov p hp; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_f, hsum_t] at hadd
      have : 2 * n * d = n * d + n * d := by ring
      omega
    intro i z hne
    have hp : (i, z) ∈ offP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hsum_exc) (i, z) hp
    have h1 := hcov (i, z) hp
    dsimp only at h0 h1
    by_cases hf : z ∈ (M false i).erase i <;> by_cases ht : i ∈ (M true z).erase z
    · simp only [hf, ht, ↓reduceIte] at h0; omega
    · constructor
      · intro _ hmem; exact ht (Finset.mem_erase.mpr ⟨hne, hmem⟩)
      · intro _; exact (Finset.mem_erase.mp hf).2
    · constructor
      · intro hmem; exact False.elim (hf (Finset.mem_erase.mpr ⟨hne.symm, hmem⟩))
      · intro hnot; exact False.elim (hnot (Finset.mem_erase.mp ht).2)
    · simp only [hf, ht, ↓reduceIte] at h1; omega
  have hindeg : ∀ z : Fin n, (Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i)).card = d := by
    intro z
    have heq : Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i) =
        (Finset.univ.erase z) \ ((M true z).erase z) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hiz : i = z
      · subst hiz; simp
      · have hc := hcomp i z hiz
        simp only [ne_eq, hiz, Ne.symm hiz, not_false_eq_true, true_and]
        exact hc
    rw [heq]
    have hsub : (M true z).erase z ⊆ Finset.univ.erase z := by
      intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin, hreg_er true z]
    omega
  exact ⟨hreg_er, hreg_card, hcomp, hindeg⟩

private def swBank {n : Nat} (M : Bool → Fin n → Finset (Fin n))
    (p : Fin n × Fin n) (j1 j2 : Fin n) : Bool → Fin n → Finset (Fin n) :=
  fun b u =>
    match b with
    | false =>
        if u = p.1 then insert j2 ((M false p.1).erase j1)
        else if u = p.2 then insert j1 ((M false p.2).erase j2)
        else M false u
    | true =>
        if u = j1 then insert p.1 ((M true j1).erase p.2)
        else if u = j2 then insert p.2 ((M true j2).erase p.1)
        else M true u

private lemma sdiff_insert_erase {α : Type} [DecidableEq α] (S : Finset α) (a b : α)
    (ha : a ∈ S) (hb : b ∉ S) (hab : a ≠ b) :
    S \ insert b (S.erase a) = {a} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hxS, hnot⟩
    by_contra hxa
    exact hnot (Or.inr ⟨hxa, hxS⟩)
  · rintro rfl
    refine ⟨ha, ?_⟩
    rintro (rfl | ⟨hne, _⟩)
    · exact hab rfl
    · exact hne rfl

private lemma card_insert_erase_eq {α : Type} [DecidableEq α] (S : Finset α) (a b : α)
    (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  have hb_not : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem ha]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma card_sdiff_eq_of_card_eq {α : Type} [DecidableEq α] {S T : Finset α}
    (h : S.card = T.card) : (S \ T).card = (T \ S).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  omega

private lemma near_card_eq_switch_sum {n h d : Nat} (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M)
    {F : Finset (Bool → Fin n → Finset (Fin n))}
    (hnear : ∀ B, B ∈ F ↔ Valid n h d B ∧ Lost n M B = 4) :
    let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
    let D1 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.1 \ A p.2).erase p.2
    let D2 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.2 \ A p.1).erase p.1
    F.card = (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) := by
  classical
  rcases valid_regular hn hV with ⟨hreg_er, hreg_card, hcomp, _⟩
  have hself : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let D1 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.1 \ A p.2).erase p.2
  let D2 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.2 \ A p.1).erase p.1
  let T : Finset ((_ : Fin n × Fin n) × (Fin n × Fin n)) :=
    (Pairs n).sigma (fun p => D1 p ×ˢ D2 p)
  let sw : ((_ : Fin n × Fin n) × (Fin n × Fin n)) → (Bool → Fin n → Finset (Fin n)) :=
    fun x => swBank M x.1 x.2.1 x.2.2
  have hsw_mem : ∀ x ∈ T, sw x ∈ F := by
    rintro ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ hx
    simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, D1, D2, Finset.mem_erase,
      Finset.mem_sdiff, A] at hx
    rcases hx with ⟨hi12, ⟨hj1_ne2, ⟨hj1_ne1, hj1_M1⟩, hj1_notA2⟩, ⟨hj2_ne1, ⟨hj2_ne2, hj2_M2⟩, hj2_notA1⟩⟩
    have hi_ne : i1 ≠ i2 := ne_of_lt hi12
    have hj1_notM2 : j1 ∉ M false i2 := fun h => hj1_notA2 ⟨hj1_ne2, h⟩
    have hj2_notM1 : j2 ∉ M false i1 := fun h => hj2_notA1 ⟨hj2_ne1, h⟩
    have hj12_ne : j1 ≠ j2 := fun h => hj2_notM1 (h ▸ hj1_M1)
    have hi1_notT1 : i1 ∉ M true j1 := (hcomp i1 j1 hj1_ne1.symm).mp hj1_M1
    have hi2_inT1 : i2 ∈ M true j1 := by
      by_contra h; exact hj1_notM2 ((hcomp i2 j1 hj1_ne2.symm).mpr h)
    have hi2_notT2 : i2 ∉ M true j2 := (hcomp i2 j2 hj2_ne2.symm).mp hj2_M2
    have hi1_inT2 : i1 ∈ M true j2 := by
      by_contra h; exact hj2_notM1 ((hcomp i1 j2 hj2_ne1.symm).mpr h)
    let B := swBank M (i1, i2) j1 j2
    have hB_self : ∀ b u, u ∈ B b u := by
      intro b u
      cases b
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne1.symm, hself false u⟩)
        · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne2.symm, hself false u⟩)
        · exact hself false u
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne2, hself true u⟩)
        · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne1, hself true u⟩)
        · exact hself true u
    have hB_card : ∀ b u, (B b u).card = d + 1 := by
      intro b u
      cases b
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; rw [card_insert_erase_eq _ _ _ hj1_M1 hj2_notM1, hreg_card false u]
        · subst h2; rw [card_insert_erase_eq _ _ _ hj2_M2 hj1_notM2, hreg_card false u]
        · exact hreg_card false u
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; rw [card_insert_erase_eq _ _ _ hi2_inT1 hi1_notT1, hreg_card true u]
        · subst h2; rw [card_insert_erase_eq _ _ _ hi1_inT2 hi2_notT2, hreg_card true u]
        · exact hreg_card true u
    have hB_comp : ∀ u v : Fin n, u ≠ v → (v ∈ B false u ↔ u ∉ B true v) := by
      intro u v huv
      dsimp only [B, swBank]
      by_cases hu1 : u = i1
      · subst hu1
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase]
        by_cases hv1 : v = j1
        · subst hv1; simp [hi_ne, hj12_ne]
        · by_cases hv2 : v = j2
          · subst hv2; simp [hi_ne, hj12_ne.symm]
          · simp only [ne_eq, hv1, hv2, ↓reduceIte, false_or, not_false_eq_true, true_and]
            exact hcomp u v huv
      · by_cases hu2 : u = i2
        · subst hu2
          simp only [hu1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          by_cases hv1 : v = j1
          · subst hv1; simp [hi_ne.symm, hj12_ne]
          · by_cases hv2 : v = j2
            · subst hv2; simp [hi_ne.symm, hj12_ne.symm]
            · simp only [ne_eq, hv1, hv2, ↓reduceIte, false_or, not_false_eq_true, true_and]
              exact hcomp u v huv
        · simp only [hu1, hu2, ↓reduceIte]
          by_cases hv1 : v = j1
          · subst hv1
            simp only [ne_eq, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, hu1, hu2, false_or,
              not_false_eq_true, true_and]
            exact hcomp u v huv
          · by_cases hv2 : v = j2
            · subst hv2
              simp only [ne_eq, hv1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, hu1, hu2, false_or,
                not_false_eq_true, true_and]
              exact hcomp u v huv
            · simp only [hv1, hv2, ↓reduceIte]
              exact hcomp u v huv
    have hB_fits : Fits n B := by
      intro u v huv
      rw [fits_iff_or B u v huv]
      by_cases hmem : v ∈ B false u
      · right; exact ⟨hmem, hB_self true v⟩
      · left
        have huT : u ∈ B true v := by
          by_contra hnot; exact hmem ((hB_comp u v huv).mpr hnot)
        exact ⟨hB_self false u, huT⟩
    have hB_circ : ∃ C, Makes n B C ∧ Shallow n C h :=
      exists_depth_h_circuit B hB_self (fun b u => by rw [hB_card b u]; exact hdh)
    have hB_lost : Lost n M B = 4 := by
      dsimp only [Lost]
      rw [Finset.sum_add_distrib]
      have hsf : Finset.univ.sum (fun u : Fin n => (M false u \ B false u).card) = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
        have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i2⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i1) _ hi2_mem]
        have h1 : M false i1 \ B false i1 = {j1} := by
          dsimp only [B, swBank]; simp only [↓reduceIte]
          exact sdiff_insert_erase (M false i1) j1 j2 hj1_M1 hj2_notM1 hj12_ne
        have h2 : M false i2 \ B false i2 = {j2} := by
          dsimp only [B, swBank]; simp only [hi_ne.symm, ↓reduceIte]
          exact sdiff_insert_erase (M false i2) j2 j1 hj2_M2 hj1_notM2 hj12_ne.symm
        have hrest : ((Finset.univ.erase i1).erase i2).sum (fun u => (M false u \ B false u).card) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          have hu2 : u ≠ i2 := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          dsimp only [B, swBank]; simp [hu1, hu2]
        rw [h1, h2, hrest, Finset.card_singleton, Finset.card_singleton]
        norm_num
      have hst : Finset.univ.sum (fun u : Fin n => (M true u \ B true u).card) = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
        have hj2_mem : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj12_ne.symm, Finset.mem_univ j2⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_mem]
        have h1 : M true j1 \ B true j1 = {i2} := by
          dsimp only [B, swBank]; simp only [↓reduceIte]
          exact sdiff_insert_erase (M true j1) i2 i1 hi2_inT1 hi1_notT1 hi_ne.symm
        have h2 : M true j2 \ B true j2 = {i1} := by
          dsimp only [B, swBank]; simp only [hj12_ne.symm, ↓reduceIte]
          exact sdiff_insert_erase (M true j2) i1 i2 hi1_inT2 hi2_notT2 hi_ne
        have hrest : ((Finset.univ.erase j1).erase j2).sum (fun u => (M true u \ B true u).card) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          have hu2 : u ≠ j2 := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ j1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          dsimp only [B, swBank]; simp [hu1, hu2]
        rw [h1, h2, hrest, Finset.card_singleton, Finset.card_singleton]
        norm_num
      omega
    exact (hnear B).mpr ⟨⟨fun b u => ⟨hB_self b u, le_of_eq (hB_card b u)⟩, hB_fits, hB_circ⟩, hB_lost⟩
  have hsw_inj : Set.InjOn sw (T : Set ((_ : Fin n × Fin n) × (Fin n × Fin n))) := by
    rintro ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ hx ⟨⟨i1', i2'⟩, ⟨j1', j2'⟩⟩ hy heq
    have hmemx := Finset.mem_coe.mp hx
    have hmemy := Finset.mem_coe.mp hy
    simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, D1, D2, Finset.mem_erase,
      Finset.mem_sdiff, A] at hmemx hmemy
    rcases hmemx with ⟨hi12, ⟨hj1_ne2, ⟨hj1_ne1, hj1_M1⟩, hj1_notA2⟩, ⟨hj2_ne1, ⟨hj2_ne2, hj2_M2⟩, hj2_notA1⟩⟩
    rcases hmemy with ⟨hi12', ⟨hj1'_ne2, ⟨hj1'_ne1, hj1'_M1⟩, hj1'_notA2⟩, ⟨hj2'_ne1, ⟨hj2'_ne2, hj2'_M2⟩, hj2'_notA1⟩⟩
    have hi_ne : i1 ≠ i2 := ne_of_lt hi12
    have hi'_ne : i1' ≠ i2' := ne_of_lt hi12'
    have hj1_notM2 : j1 ∉ M false i2 := fun h => hj1_notA2 ⟨hj1_ne2, h⟩
    have hj2_notM1 : j2 ∉ M false i1 := fun h => hj2_notA1 ⟨hj2_ne1, h⟩
    have hj12_ne : j1 ≠ j2 := fun h => hj2_notM1 (h ▸ hj1_M1)
    have hj1'_notM2 : j1' ∉ M false i2' := fun h => hj1'_notA2 ⟨hj1'_ne2, h⟩
    have hj2'_notM1 : j2' ∉ M false i1' := fun h => hj2'_notA1 ⟨hj2'_ne1, h⟩
    have hj12'_ne : j1' ≠ j2' := fun h => hj2'_notM1 (h ▸ hj1'_M1)
    have hdiff_set : ∀ (a1 a2 b1 b2 : Fin n), a1 ≠ a2 → b1 ∈ M false a1 → b2 ∉ M false a1 →
        b2 ∈ M false a2 → b1 ∉ M false a2 → b1 ≠ b2 →
        Finset.univ.filter (fun u : Fin n => swBank M (a1, a2) b1 b2 false u ≠ M false u) = {a1, a2} := by
      intro a1 a2 b1 b2 ha hb1 hb2n hb2 hb1n hbne
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        apply hne
        dsimp only [swBank]; simp [hnot.1, hnot.2]
      · rintro (rfl | rfl)
        · intro heq1
          have : b1 ∈ swBank M (u, a2) b1 b2 false u := by rw [heq1]; exact hb1
          dsimp only [swBank] at this; simp [hbne] at this
        · intro heq2
          have : b2 ∈ swBank M (a1, u) b1 b2 false u := by rw [heq2]; exact hb2
          dsimp only [swBank] at this; simp [ha.symm, hbne.symm] at this
    have hset_eq : ({i1, i2} : Finset (Fin n)) = {i1', i2'} := by
      rw [← hdiff_set i1 i2 j1 j2 hi_ne hj1_M1 hj2_notM1 hj2_M2 hj1_notM2 hj12_ne,
          ← hdiff_set i1' i2' j1' j2' hi'_ne hj1'_M1 hj2'_notM1 hj2'_M2 hj1'_notM2 hj12'_ne]
      have hsw_f : swBank M (i1, i2) j1 j2 false = swBank M (i1', i2') j1' j2' false := congrFun heq false
      rw [hsw_f]
    have hmem1 : i1 ∈ ({i1', i2'} : Finset (Fin n)) := by rw [← hset_eq]; simp
    have hmem2 : i2 ∈ ({i1', i2'} : Finset (Fin n)) := by rw [← hset_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hlt1 : i1.val < i2.val := hi12
    have hlt2 : i1'.val < i2'.val := hi12'
    have hpeq : i1 = i1' ∧ i2 = i2' := by
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exfalso; rw [h11, h21] at hlt1; omega
      · exact ⟨h11, h22⟩
      · exfalso; rw [h12, h21] at hlt1; omega
      · exfalso; rw [h12, h22] at hlt1; omega
    rcases hpeq with ⟨rfl, rfl⟩
    have hj1eq : j1 = j1' := by
      have h1 : ({j1} : Finset (Fin n)) = M false i1 \ swBank M (i1, i2) j1 j2 false i1 := by
        dsimp only [swBank]; simp only [↓reduceIte]
        exact (sdiff_insert_erase (M false i1) j1 j2 hj1_M1 hj2_notM1 hj12_ne).symm
      have h2 : ({j1'} : Finset (Fin n)) = M false i1 \ swBank M (i1, i2) j1' j2' false i1 := by
        dsimp only [swBank]; simp only [↓reduceIte]
        exact (sdiff_insert_erase (M false i1) j1' j2' hj1'_M1 hj2'_notM1 hj12'_ne).symm
      have hsw_i1 : swBank M (i1, i2) j1 j2 false i1 = swBank M (i1, i2) j1' j2' false i1 :=
        congrFun (congrFun heq false) i1
      have hsing : ({j1} : Finset (Fin n)) = {j1'} := by rw [h1, h2, hsw_i1]
      exact Finset.singleton_injective hsing
    have hj2eq : j2 = j2' := by
      have h1 : ({j2} : Finset (Fin n)) = M false i2 \ swBank M (i1, i2) j1 j2 false i2 := by
        dsimp only [swBank]; simp only [hi_ne.symm, ↓reduceIte]
        exact (sdiff_insert_erase (M false i2) j2 j1 hj2_M2 hj1_notM2 hj12_ne.symm).symm
      have h2 : ({j2'} : Finset (Fin n)) = M false i2 \ swBank M (i1, i2) j1' j2' false i2 := by
        dsimp only [swBank]; simp only [hi_ne.symm, ↓reduceIte]
        exact (sdiff_insert_erase (M false i2) j2' j1' hj2'_M2 hj1'_notM2 hj12'_ne.symm).symm
      have hsw_i2 : swBank M (i1, i2) j1 j2 false i2 = swBank M (i1, i2) j1' j2' false i2 :=
        congrFun (congrFun heq false) i2
      have hsing : ({j2} : Finset (Fin n)) = {j2'} := by rw [h1, h2, hsw_i2]
      exact Finset.singleton_injective hsing
    subst hj1eq; subst hj2eq; rfl
  have hsw_surj : ∀ B ∈ F, ∃ x ∈ T, sw x = B := by
    intro B hBF
    rcases (hnear B).mp hBF with ⟨hVB, hLost⟩
    rcases valid_regular hn hVB with ⟨_, hB_card, hB_comp, _⟩
    have hB_self : ∀ b u, u ∈ B b u := fun b u => (hVB.1 b u).1
    let Δm : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.2 ∈ M false p.1 ∧ p.2 ∉ B false p.1)
    let Δp : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.2 ∉ M false p.1 ∧ p.2 ∈ B false p.1)
    have hΔm_ne : ∀ p ∈ Δm, p.1 ≠ p.2 := by
      rintro ⟨u, v⟩ hp heq
      dsimp only at heq; subst heq
      exact (Finset.mem_filter.mp hp).2.2 (hB_self false u)
    have hΔp_ne : ∀ p ∈ Δp, p.1 ≠ p.2 := by
      rintro ⟨u, v⟩ hp heq
      dsimp only at heq; subst heq
      exact (Finset.mem_filter.mp hp).2.1 (hself false u)
    have hdisj_Δ : Disjoint Δm Δp := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hout_m : ∀ u : Fin n, (Δm.filter (fun p => p.1 = u)).card = (M false u \ B false u).card := by
      intro u
      have himg : (M false u \ B false u).image (fun v => (u, v)) = Δm.filter (fun p => p.1 = u) := by
        ext ⟨a, b⟩
        simp only [Δm, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨v, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h1, h2⟩, rfl⟩
        · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, ⟨h1, h2⟩, rfl, rfl⟩
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun v1 v2 h => (Prod.mk.inj h).2)
    have hout_p : ∀ u : Fin n, (Δp.filter (fun p => p.1 = u)).card = (B false u \ M false u).card := by
      intro u
      have himg : (B false u \ M false u).image (fun v => (u, v)) = Δp.filter (fun p => p.1 = u) := by
        ext ⟨a, b⟩
        simp only [Δp, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨v, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨h2, h1⟩, rfl⟩
        · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, ⟨h2, h1⟩, rfl, rfl⟩
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun v1 v2 h => (Prod.mk.inj h).2)
    have hin_m : ∀ v : Fin n, (Δm.filter (fun p => p.2 = v)).card = (B true v \ M true v).card := by
      intro v
      have himg : (B true v \ M true v).image (fun u => (u, v)) = Δm.filter (fun p => p.2 = v) := by
        ext ⟨a, b⟩
        simp only [Δm, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨u, ⟨h1, h2⟩, rfl, rfl⟩
          have huv : u ≠ v := fun h => h2 (h ▸ hself true v)
          exact ⟨⟨(hcomp u v huv).mpr h2, fun hm => (hB_comp u v huv).mp hm h1⟩, rfl⟩
        · rintro ⟨⟨h1, h2⟩, rfl⟩
          have hab : a ≠ b := fun h => h2 (h ▸ hB_self false a)
          exact ⟨a, ⟨by by_contra hnB; exact h2 ((hB_comp a b hab).mpr hnB), (hcomp a b hab).mp h1⟩, rfl, rfl⟩
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun u1 u2 h => (Prod.mk.inj h).1)
    have hin_p : ∀ v : Fin n, (Δp.filter (fun p => p.2 = v)).card = (M true v \ B true v).card := by
      intro v
      have himg : (M true v \ B true v).image (fun u => (u, v)) = Δp.filter (fun p => p.2 = v) := by
        ext ⟨a, b⟩
        simp only [Δp, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨u, ⟨h1, h2⟩, rfl, rfl⟩
          have huv : u ≠ v := fun h => h2 (h ▸ hB_self true v)
          exact ⟨⟨fun hm => (hcomp u v huv).mp hm h1, (hB_comp u v huv).mpr h2⟩, rfl⟩
        · rintro ⟨⟨h1, h2⟩, rfl⟩
          have hab : a ≠ b := fun h => h1 (h ▸ hself false a)
          exact ⟨a, ⟨by by_contra hnM; exact h1 ((hcomp a b hab).mpr hnM), (hB_comp a b hab).mp h2⟩, rfl, rfl⟩
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun u1 u2 h => (Prod.mk.inj h).1)
    have hout_eq : ∀ u : Fin n, (Δm.filter (fun p => p.1 = u)).card = (Δp.filter (fun p => p.1 = u)).card := by
      intro u
      rw [hout_m, hout_p]
      exact card_sdiff_eq_of_card_eq ((hreg_card false u).trans (hB_card false u).symm)
    have hin_eq : ∀ v : Fin n, (Δm.filter (fun p => p.2 = v)).card = (Δp.filter (fun p => p.2 = v)).card := by
      intro v
      rw [hin_m, hin_p]
      exact card_sdiff_eq_of_card_eq ((hB_card true v).trans (hreg_card true v).symm)
    have hsum_out_m : Finset.univ.sum (fun u : Fin n => (Δm.filter (fun p => p.1 = u)).card) = Δm.card := by
      have hbi : (Finset.univ : Finset (Fin n)).biUnion (fun u => Δm.filter (fun p => p.1 = u)) = Δm := by
        ext p; simp
      conv_rhs => rw [← hbi]
      rw [Finset.card_biUnion]
      intro u1 _ u2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_out_p : Finset.univ.sum (fun u : Fin n => (Δp.filter (fun p => p.1 = u)).card) = Δp.card := by
      have hbi : (Finset.univ : Finset (Fin n)).biUnion (fun u => Δp.filter (fun p => p.1 = u)) = Δp := by
        ext p; simp
      conv_rhs => rw [← hbi]
      rw [Finset.card_biUnion]
      intro u1 _ u2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_in_p : Finset.univ.sum (fun v : Fin n => (Δp.filter (fun p => p.2 = v)).card) = Δp.card := by
      have hbi : (Finset.univ : Finset (Fin n)).biUnion (fun v => Δp.filter (fun p => p.2 = v)) = Δp := by
        ext p; simp
      conv_rhs => rw [← hbi]
      rw [Finset.card_biUnion]
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hΔ_eq : Δm.card = Δp.card := by
      rw [← hsum_out_m, ← hsum_out_p]
      exact Finset.sum_congr rfl (fun u _ => hout_eq u)
    have hΔ_sum : Δm.card + Δp.card = 4 := by
      rw [← hsum_out_m, ← hsum_in_p]
      simp_rw [hout_m, hin_p]
      rw [← Finset.sum_add_distrib]
      exact hLost
    have hΔm2 : Δm.card = 2 := by omega
    have hΔp2 : Δp.card = 2 := by omega
    rcases Finset.card_eq_two.mp hΔm2 with ⟨⟨i1, j1⟩, ⟨i2, j2⟩, hne12, hΔm_eq⟩
    have he1_m : (i1, j1) ∈ Δm := by rw [hΔm_eq]; simp
    have he2_m : (i2, j2) ∈ Δm := by rw [hΔm_eq]; simp
    have hi_ne : i1 ≠ i2 := by
      intro hi_eq
      subst hi_eq
      have hfm : Δm.filter (fun p => p.1 = i1) = Δm := by
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp, hΔm_eq, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) <;> rfl
      have hfp_card : (Δp.filter (fun p => p.1 = i1)).card = Δp.card := by
        rw [← hout_eq i1, hfm, hΔm2, hΔp2]
      have hfp_eq : Δp.filter (fun p => p.1 = i1) = Δp :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfp_card.symm)
      have hin1_pos : 0 < (Δp.filter (fun p => p.2 = j1)).card := by
        rw [← hin_eq j1]
        exact Finset.card_pos.mpr ⟨(i1, j1), Finset.mem_filter.mpr ⟨he1_m, rfl⟩⟩
      rcases Finset.card_pos.mp hin1_pos with ⟨⟨u', v'⟩, hp'⟩
      have hp'_mem : (u', v') ∈ Δp := (Finset.mem_filter.mp hp').1
      have hv'_eq : v' = j1 := (Finset.mem_filter.mp hp').2
      have hp'_f : (u', v') ∈ Δp.filter (fun p => p.1 = i1) := by rwa [hfp_eq]
      have hu'_eq : u' = i1 := (Finset.mem_filter.mp hp'_f).2
      subst hu'_eq; subst hv'_eq
      exact Finset.disjoint_left.mp hdisj_Δ he1_m hp'_mem
    have hj_ne : j1 ≠ j2 := by
      intro hj_eq
      subst hj_eq
      have hfm : Δm.filter (fun p => p.2 = j1) = Δm := by
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp, hΔm_eq, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) <;> rfl
      have hfp_card : (Δp.filter (fun p => p.2 = j1)).card = Δp.card := by
        rw [← hin_eq j1, hfm, hΔm2, hΔp2]
      have hfp_eq : Δp.filter (fun p => p.2 = j1) = Δp :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfp_card.symm)
      have hout1_pos : 0 < (Δp.filter (fun p => p.1 = i1)).card := by
        rw [← hout_eq i1]
        exact Finset.card_pos.mpr ⟨(i1, j1), Finset.mem_filter.mpr ⟨he1_m, rfl⟩⟩
      rcases Finset.card_pos.mp hout1_pos with ⟨⟨u', v'⟩, hp'⟩
      have hp'_mem : (u', v') ∈ Δp := (Finset.mem_filter.mp hp').1
      have hu'_eq : u' = i1 := (Finset.mem_filter.mp hp').2
      have hp'_f : (u', v') ∈ Δp.filter (fun p => p.2 = j1) := by rwa [hfp_eq]
      have hv'_eq : v' = j1 := (Finset.mem_filter.mp hp'_f).2
      subst hu'_eq; subst hv'_eq
      exact Finset.disjoint_left.mp hdisj_Δ he1_m hp'_mem
    have hex1 : ∃ v1, (i1, v1) ∈ Δp := by
      have hpos : 0 < (Δp.filter (fun p => p.1 = i1)).card := by
        rw [← hout_eq i1]
        exact Finset.card_pos.mpr ⟨(i1, j1), Finset.mem_filter.mpr ⟨he1_m, rfl⟩⟩
      rcases Finset.card_pos.mp hpos with ⟨⟨u', v'⟩, hp'⟩
      have hu' : u' = i1 := (Finset.mem_filter.mp hp').2
      subst hu'
      exact ⟨v', (Finset.mem_filter.mp hp').1⟩
    have hex2 : ∃ v2, (i2, v2) ∈ Δp := by
      have hpos : 0 < (Δp.filter (fun p => p.1 = i2)).card := by
        rw [← hout_eq i2]
        exact Finset.card_pos.mpr ⟨(i2, j2), Finset.mem_filter.mpr ⟨he2_m, rfl⟩⟩
      rcases Finset.card_pos.mp hpos with ⟨⟨u', v'⟩, hp'⟩
      have hu' : u' = i2 := (Finset.mem_filter.mp hp').2
      subst hu'
      exact ⟨v', (Finset.mem_filter.mp hp').1⟩
    rcases hex1 with ⟨v1, hv1_p⟩
    rcases hex2 with ⟨v2, hv2_p⟩
    have hΔp_eq0 : Δp = {(i1, v1), (i2, v2)} := by
      have hsub : ({(i1, v1), (i2, v2)} : Finset (Fin n × Fin n)) ⊆ Δp := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hne_p : (i1, v1) ≠ (i2, v2) := fun h => hi_ne (Prod.mk.inj h).1
      have hcard_p : ({(i1, v1), (i2, v2)} : Finset (Fin n × Fin n)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_p]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hv2_eq : v2 = j1 := by
      have hpos : 0 < (Δp.filter (fun p => p.2 = j1)).card := by
        rw [← hin_eq j1]
        exact Finset.card_pos.mpr ⟨(i1, j1), Finset.mem_filter.mpr ⟨he1_m, rfl⟩⟩
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      have hpm : p ∈ Δp := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 = j1 := (Finset.mem_filter.mp hp).2
      rw [hΔp_eq0] at hpm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
      rcases hpm with rfl | rfl
      · exfalso
        have : v1 = j1 := hp2
        subst this
        exact Finset.disjoint_left.mp hdisj_Δ he1_m hv1_p
      · exact hp2
    have hv1_eq : v1 = j2 := by
      have hpos : 0 < (Δp.filter (fun p => p.2 = j2)).card := by
        rw [← hin_eq j2]
        exact Finset.card_pos.mpr ⟨(i2, j2), Finset.mem_filter.mpr ⟨he2_m, rfl⟩⟩
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      have hpm : p ∈ Δp := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 = j2 := (Finset.mem_filter.mp hp).2
      rw [hΔp_eq0] at hpm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
      rcases hpm with rfl | rfl
      · exact hp2
      · exfalso
        have : v2 = j2 := hp2
        subst this
        exact Finset.disjoint_left.mp hdisj_Δ he2_m hv2_p
    rw [hv1_eq] at hΔp_eq0 hv1_p
    rw [hv2_eq] at hΔp_eq0 hv2_p
    have hj1_D1 : j1 ∈ D1 (i1, i2) := by
      have h1 := Finset.mem_filter.mp he1_m
      have h2 := Finset.mem_filter.mp hv2_p
      have hne1 : i1 ≠ j1 := hΔm_ne (i1, j1) he1_m
      have hne2 : i2 ≠ j1 := hΔp_ne (i2, j1) hv2_p
      simp only [D1, A, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨hne2.symm, ⟨hne1.symm, h1.2.1⟩, fun h => h2.2.1 h.2⟩
    have hj2_D2 : j2 ∈ D2 (i1, i2) := by
      have h1 := Finset.mem_filter.mp he2_m
      have h2 := Finset.mem_filter.mp hv1_p
      have hne1 : i2 ≠ j2 := hΔm_ne (i2, j2) he2_m
      have hne2 : i1 ≠ j2 := hΔp_ne (i1, j2) hv1_p
      simp only [D2, A, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨hne2.symm, ⟨hne1.symm, h1.2.1⟩, fun h => h2.2.1 h.2⟩
    have hB_eq_sw : ∀ (a1 a2 b1 b2 : Fin n),
        Δm = {(a1, b1), (a2, b2)} → Δp = {(a1, b2), (a2, b1)} →
        a1 ≠ a2 → b1 ≠ b2 →
        b1 ∈ M false a1 → b2 ∉ M false a1 → b2 ∈ M false a2 → b1 ∉ M false a2 →
        swBank M (a1, a2) b1 b2 false = B false := by
      intro a1 a2 b1 b2 hdm hdp ha hb hb1m hb2nm hb2m hb1nm
      funext u
      ext v
      have hiff_m : (v ∈ M false u ∧ v ∉ B false u) ↔ ((u = a1 ∧ v = b1) ∨ (u = a2 ∧ v = b2)) := by
        have hmem : (u, v) ∈ Δm ↔ (u, v) ∈ ({(a1, b1), (a2, b2)} : Finset (Fin n × Fin n)) := by rw [hdm]
        simp only [Δm, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        exact hmem
      have hiff_p : (v ∉ M false u ∧ v ∈ B false u) ↔ ((u = a1 ∧ v = b2) ∨ (u = a2 ∧ v = b1)) := by
        have hmem : (u, v) ∈ Δp ↔ (u, v) ∈ ({(a1, b2), (a2, b1)} : Finset (Fin n × Fin n)) := by rw [hdp]
        simp only [Δp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        exact hmem
      dsimp only [swBank]
      by_cases hu1 : u = a1
      · subst hu1
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase]
        by_cases hv1 : v = b1
        · subst hv1
          have hnotB : v ∉ B false u := by
            by_contra hB1
            have : v ∈ M false u ∧ v ∉ B false u := hiff_m.mpr (Or.inl ⟨rfl, rfl⟩)
            exact this.2 hB1
          simp [hb, hnotB]
        · by_cases hv2 : v = b2
          · subst hv2
            have hinB : v ∈ B false u := (hiff_p.mpr (Or.inl ⟨rfl, rfl⟩)).2
            simp [hinB]
          · simp only [hv2, false_or, ne_eq, hv1, not_false_eq_true, true_and]
            constructor
            · intro hm
              by_contra hnotB
              rcases hiff_m.mp ⟨hm, hnotB⟩ with ⟨_, hvb1⟩ | ⟨hua, _⟩
              · exact hv1 hvb1
              · exact ha hua
            · intro hB
              by_contra hnotM
              rcases hiff_p.mp ⟨hnotM, hB⟩ with ⟨_, hvb2⟩ | ⟨hua, _⟩
              · exact hv2 hvb2
              · exact ha hua
      · by_cases hu2 : u = a2
        · subst hu2
          simp only [hu1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          by_cases hv2 : v = b2
          · subst hv2
            have hnotB : v ∉ B false u := (hiff_m.mpr (Or.inr ⟨rfl, rfl⟩)).2
            simp [hb.symm, hnotB]
          · by_cases hv1 : v = b1
            · subst hv1
              have hinB : v ∈ B false u := (hiff_p.mpr (Or.inr ⟨rfl, rfl⟩)).2
              simp [hinB]
            · simp only [hv1, false_or, ne_eq, hv2, not_false_eq_true, true_and]
              constructor
              · intro hm
                by_contra hnotB
                rcases hiff_m.mp ⟨hm, hnotB⟩ with ⟨hua, _⟩ | ⟨_, hvb2⟩
                · exact hu1 hua
                · exact hv2 hvb2
              · intro hB
                by_contra hnotM
                rcases hiff_p.mp ⟨hnotM, hB⟩ with ⟨hua, _⟩ | ⟨_, hvb1⟩
                · exact hu1 hua
                · exact hv1 hvb1
        · simp only [hu1, hu2, ↓reduceIte]
          constructor
          · intro hm
            by_contra hnotB
            rcases hiff_m.mp ⟨hm, hnotB⟩ with ⟨hua, _⟩ | ⟨hua, _⟩
            · exact hu1 hua
            · exact hu2 hua
          · intro hB
            by_contra hnotM
            rcases hiff_p.mp ⟨hnotM, hB⟩ with ⟨hua, _⟩ | ⟨hua, _⟩
            · exact hu1 hua
            · exact hu2 hua
    have hfinish : ∀ x ∈ T, sw x false = B false → sw x = B := by
      intro x hx hfeq
      have hswV : Valid n h d (sw x) := ((hnear (sw x)).mp (hsw_mem x hx)).1
      rcases valid_regular hn hswV with ⟨_, _, hsw_comp, _⟩
      have hsw_self : ∀ b u, u ∈ sw x b u := fun b u => (hswV.1 b u).1
      funext b
      cases b
      · exact hfeq
      · funext v
        ext u
        by_cases huv : u = v
        · subst huv; simp [hsw_self true u, hB_self true u]
        · have h1 := hsw_comp u v huv
          have h2 := hB_comp u v huv
          have hf_u : sw x false u = B false u := congrFun hfeq u
          rw [hf_u] at h1
          constructor
          · intro hswT
            by_contra hnotBT
            exact h1.mp (h2.mpr hnotBT) hswT
          · intro hBT
            by_contra hnotSwT
            exact h2.mp (h1.mpr hnotSwT) hBT
    have hm1 := (Finset.mem_filter.mp he1_m).2.1
    have hm2 := (Finset.mem_filter.mp he2_m).2.1
    have hnm1 := (Finset.mem_filter.mp hv1_p).2.1
    have hnm2 := (Finset.mem_filter.mp hv2_p).2.1
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · let x : (_ : Fin n × Fin n) × (Fin n × Fin n) := ⟨(i1, i2), (j1, j2)⟩
      have hxT : x ∈ T := by
        simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, x]
        exact ⟨hlt, hj1_D1, hj2_D2⟩
      exact ⟨x, hxT, hfinish x hxT (hB_eq_sw i1 i2 j1 j2 hΔm_eq hΔp_eq0 hi_ne hj_ne hm1 hnm1 hm2 hnm2)⟩
    · let x : (_ : Fin n × Fin n) × (Fin n × Fin n) := ⟨(i2, i1), (j2, j1)⟩
      have hxT : x ∈ T := by
        simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, x]
        exact ⟨hgt, hj2_D2, hj1_D1⟩
      have hdm' : Δm = {(i2, j2), (i1, j1)} := by
        rw [hΔm_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hdp' : Δp = {(i2, j1), (i1, j2)} := by
        rw [hΔp_eq0]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨x, hxT, hfinish x hxT (hB_eq_sw i2 i1 j2 j1 hdm' hdp' hi_ne.symm hj_ne.symm hm2 hnm2 hm1 hnm1)⟩
  have himg_eq : T.image sw = F := by
    ext B
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hsw_mem x hx
    · intro hB; exact hsw_surj B hB
  have hTcard : T.card = (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) := by
    dsimp only [T]
    rw [Finset.card_sigma _ _]
    refine Finset.sum_congr rfl (fun p _ => Finset.card_product _ _)
  rw [← himg_eq, Finset.card_image_of_injOn hsw_inj, hTcard]

private lemma two_mul_choose_two (k : Nat) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      cases k with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel] at ih ⊢
          have : 2 * (m + 1 + (m + 1).choose 2) = 2 * (m + 1) + 2 * (m + 1).choose 2 := by ring
          rw [this, ih]
          ring

private lemma two_mul_sum_range (k : Nat) : 2 * (Finset.range k).sum id = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      cases k with
      | zero => simp
      | succ m =>
          have h1 : 2 * ((Finset.range (m + 1)).sum id + id (m + 1)) =
              2 * (Finset.range (m + 1)).sum id + 2 * (m + 1) := by dsimp [id]; ring
          rw [h1, ih]
          simp only [Nat.add_sub_cancel]
          ring

private lemma six_mul_choose_three (k : Nat) : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ]
      have h2 := two_mul_choose_two k
      cases k with
      | zero => simp
      | succ m =>
          cases m with
          | zero => decide
          | succ r =>
              have h1 : 6 * ((r + 1 + 1).choose 2 + (r + 1 + 1).choose 3) =
                  3 * (2 * (r + 1 + 1).choose 2) + 6 * (r + 1 + 1).choose 3 := by ring
              rw [h1, h2, ih]
              have hr1 : r + 1 + 1 - 1 = r + 1 := by omega
              have hr2 : r + 1 + 1 - 2 = r := by omega
              have hr3 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
              have hr4 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
              rw [hr1, hr2, hr3, hr4]
              ring

private lemma six_mul_sum_sq (k : Nat) :
    6 * (Finset.range k).sum (fun j => j ^ 2) = k * (k - 1) * (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      cases k with
      | zero => simp
      | succ m =>
          have h1 : 6 * ((Finset.range (m + 1)).sum (fun j => j ^ 2) + (m + 1) ^ 2) =
              6 * (Finset.range (m + 1)).sum (fun j => j ^ 2) + 6 * (m + 1) ^ 2 := by ring
          rw [h1, ih]
          have ha : m + 1 - 1 = m := by omega
          have hb : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          have hc : m + 1 + 1 - 1 = m + 1 := by omega
          have hd : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
          rw [ha, hb, hc, hd]
          ring

private lemma three_mul_limit_eq (n d : Nat) (hd : 1 ≤ d) :
    3 * (n * d * (d + 1) * (d - 1) / 3) = n * d * (d + 1) * (d - 1) := by
  have h6 := six_mul_choose_three (d + 1)
  have h1 : d + 1 - 1 = d := by omega
  have h2 : d + 1 - 2 = d - 1 := by omega
  rw [h1, h2] at h6
  have hdiv : n * d * (d + 1) * (d - 1) = 3 * (n * (2 * (d + 1).choose 3)) := by
    have : n * ((d + 1) * d * (d - 1)) = n * (6 * (d + 1).choose 3) := by rw [← h6]
    linarith
  rw [hdiv, Nat.mul_div_right _ (by omega)]

private def inDeg {n : Nat} (A : Fin n → Finset (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Nat :=
  (S.filter (fun w => v ∈ A w)).card

private def outDeg {n : Nat} (A : Fin n → Finset (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Nat :=
  (S.filter (fun w => w ∈ A v)).card

private noncomputable def c3 {n : Nat} (A : Fin n → Finset (Fin n)) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (S.powersetCard 3).filter (fun Q => ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card = 1)

private lemma tour_in_add_out {n : Nat} (A : Fin n → Finset (Fin n))
    (hA_irref : ∀ u, u ∉ A u)
    (hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v))
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    inDeg A S v + outDeg A S v = S.card - 1 := by
  have hunion : S.filter (fun w => v ∈ A w) ∪ S.filter (fun w => w ∈ A v) = S.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hwS, hvw⟩ | ⟨hwS, hwv⟩)
      · exact ⟨fun h => hA_irref v (h ▸ hvw), hwS⟩
      · exact ⟨fun h => hA_irref v (h ▸ hwv), hwS⟩
    · rintro ⟨hwv, hwS⟩
      by_cases h : w ∈ A v
      · right; exact ⟨hwS, h⟩
      · left; exact ⟨hwS, (hA_tour w v hwv).mpr h⟩
  have hdisj : Disjoint (S.filter (fun w => v ∈ A w)) (S.filter (fun w => w ∈ A v)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hvw := (Finset.mem_filter.mp h1).2
    have hwv := (Finset.mem_filter.mp h2).2
    have hne : w ≠ v := fun h => hA_irref v (h ▸ hvw)
    exact (hA_tour w v hne).mp hvw hwv
  dsimp only [inDeg, outDeg]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]

private lemma tour_two_mul_sum_inDeg {n : Nat} (A : Fin n → Finset (Fin n))
    (hA_irref : ∀ u, u ∉ A u)
    (hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v))
    (S : Finset (Fin n)) :
    2 * S.sum (inDeg A S) = S.card * (S.card - 1) := by
  have heq_io : S.sum (inDeg A S) = S.sum (outDeg A S) := by
    have h1 : ∀ v : Fin n, inDeg A S v = S.sum (fun w => if v ∈ A w then 1 else 0) := by
      intro v; dsimp only [inDeg]; rw [Finset.card_filter]
    have h2 : ∀ w : Fin n, outDeg A S w = S.sum (fun v => if v ∈ A w then 1 else 0) := by
      intro w; dsimp only [outDeg]; rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hsum := Finset.sum_congr rfl (fun v hv => tour_in_add_out A hA_irref hA_tour S v hv)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  change S.sum (inDeg A S) + S.sum (outDeg A S) = S.card * (S.card - 1) at hsum
  omega

private lemma c3_identities {n d : Nat} (hd : 1 ≤ d)
    (A : Fin n → Finset (Fin n))
    (hA_irref : ∀ u, u ∉ A u)
    (hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v))
    (S : Finset (Fin n)) (hS : S.card = d) :
    (3 * (S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) + 2 * (c3 A S).card) =
      d * (d + 1) * (d - 1)) ∧
    (S.sum (fun v => (inDeg A S v) ^ 2) + 2 * (c3 A S).card =
      (Finset.range d).sum (fun j => j ^ 2)) ∧
    (S.sum (fun v => outDeg A S v * (outDeg A S v + 1)) =
      S.sum (fun v => inDeg A S v * (inDeg A S v + 1))) := by
  classical
  have hsum_in : 2 * S.sum (inDeg A S) = d * (d - 1) := by
    have := tour_two_mul_sum_inDeg A hA_irref hA_tour S
    rwa [hS] at this
  have hdouble : S.sum (fun v => (inDeg A S v).choose 2) + (c3 A S).card = d.choose 3 := by
    have hQ_part : ∀ Q ∈ S.powersetCard 3,
        (Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2)).card +
        (if ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card = 1 then 1 else 0) = 1 := by
      intro Q hQ
      have hQ3 : Q.card = 3 := (Finset.mem_powersetCard.mp hQ).2
      have hQ_sum : Q.sum (fun x => (Q.filter (fun y => x ∈ A y)).card) = 3 := by
        have h2 := tour_two_mul_sum_inDeg A hA_irref hA_tour Q
        rw [hQ3] at h2
        change 2 * Q.sum (fun x => (Q.filter (fun y => x ∈ A y)).card) = 3 * (3 - 1) at h2
        omega
      have hQ_le2 : ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card ≤ 2 := by
        intro x hx
        have hsub : Q.filter (fun y => x ∈ A y) ⊆ Q.erase x := by
          intro y hy
          have hyQ := (Finset.mem_filter.mp hy).1
          have hxy := (Finset.mem_filter.mp hy).2
          exact Finset.mem_erase.mpr ⟨fun h => hA_irref x (h ▸ hxy), hyQ⟩
        calc (Q.filter (fun y => x ∈ A y)).card ≤ (Q.erase x).card := Finset.card_le_card hsub
          _ = 2 := by rw [Finset.card_erase_of_mem hx, hQ3]
      by_cases hall1 : ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card = 1
      · rw [if_pos hall1]
        have hempty : Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx h2
          have := hall1 x hx
          omega
        rw [hempty, Finset.card_empty]
      · rw [if_neg hall1, add_zero]
        have hex2 : ∃ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card = 2 := by
          by_contra hno2
          push Not at hno2
          have hle1 : ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card ≤ 1 := by
            intro x hx
            have h1 := hQ_le2 x hx
            have h2 := hno2 x hx
            omega
          apply hall1
          intro x hx
          by_contra hne1
          have h0 : (Q.filter (fun y => x ∈ A y)).card < 1 := lt_of_le_of_ne (hle1 x hx) hne1
          have hlt : Q.sum (fun z => (Q.filter (fun y => z ∈ A y)).card) < Q.sum (fun _ => 1) :=
            Finset.sum_lt_sum hle1 ⟨x, hx, h0⟩
          rw [Finset.sum_const, hQ3, smul_eq_mul, mul_one] at hlt
          omega
        rcases hex2 with ⟨x0, hx0, hdeg0⟩
        have huniq : Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2) = {x0} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨Finset.mem_filter.mpr ⟨hx0, hdeg0⟩, fun x hx => ?_⟩
          have hxQ := (Finset.mem_filter.mp hx).1
          have hdegx := (Finset.mem_filter.mp hx).2
          by_contra hne
          have hsub : ({x0, x} : Finset (Fin n)) ⊆ Q := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hsum_pair : ({x0, x} : Finset (Fin n)).sum (fun z => (Q.filter (fun y => z ∈ A y)).card) ≤
              Q.sum (fun z => (Q.filter (fun y => z ∈ A y)).card) :=
            Finset.sum_le_sum_of_subset hsub
          rw [Finset.sum_pair (Ne.symm hne), hdeg0, hdegx, hQ_sum] at hsum_pair
          omega
        rw [huniq, Finset.card_singleton]
    have hsum_all := Finset.sum_congr rfl hQ_part
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, hS, smul_eq_mul, mul_one] at hsum_all
    have hc3_sum : (S.powersetCard 3).sum (fun Q =>
        if ∀ x ∈ Q, (Q.filter (fun y => x ∈ A y)).card = 1 then 1 else 0) = (c3 A S).card := by
      dsimp only [c3]
      rw [← Finset.card_filter]
    have hsink_eq : (S.powersetCard 3).sum (fun Q =>
        (Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2)).card) =
        S.sum (fun v => (inDeg A S v).choose 2) := by
      let LHS := (S.powersetCard 3).sigma (fun Q => Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2))
      let RHS := S.sigma (fun v => (S.filter (fun w => v ∈ A w)).powersetCard 2)
      have hLHS : LHS.card = (S.powersetCard 3).sum (fun Q =>
          (Q.filter (fun x => (Q.filter (fun y => x ∈ A y)).card = 2)).card) := Finset.card_sigma _ _
      have hRHS : RHS.card = S.sum (fun v => (inDeg A S v).choose 2) := by
        rw [Finset.card_sigma _ _]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_powersetCard]
        rfl
      rw [← hLHS, ← hRHS]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_
      · rintro ⟨Q, x⟩ hp
        simp only [LHS, RHS, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨⟨hQS, hQ3⟩, hxQ, hdegx⟩
        have hsub_er : Q.filter (fun y => x ∈ A y) ⊆ Q.erase x := by
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun h => hA_irref x (h ▸ (Finset.mem_filter.mp hy).2), (Finset.mem_filter.mp hy).1⟩
        have hcard_er : (Q.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxQ, hQ3]
        have heq_er : Q.filter (fun y => x ∈ A y) = Q.erase x :=
          Finset.eq_of_subset_of_card_le hsub_er (by omega)
        refine ⟨hQS hxQ, ?_, hcard_er⟩
        intro w hw
        rw [← heq_er] at hw
        exact Finset.mem_filter.mpr ⟨hQS (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
      · rintro ⟨Q1, x1⟩ h1 ⟨Q2, x2⟩ h2 heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, her⟩
        have hx1 : x1 ∈ Q1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1
        have hx2 : x1 ∈ Q2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1
        have hQeq : Q1 = Q2 := by
          rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, her]
        subst hQeq; rfl
      · rintro ⟨v, P⟩ hp
        simp only [LHS, RHS, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hp
        rcases hp with ⟨hvS, hPsub, hP2⟩
        have hv_notP : v ∉ P := fun hvP => hA_irref v (Finset.mem_filter.mp (hPsub hvP)).2
        let Q := insert v P
        have hQ_sub : Q ⊆ S := by
          intro w hw
          simp only [Q, Finset.mem_insert] at hw
          rcases hw with rfl | hwP
          · exact hvS
          · exact (Finset.mem_filter.mp (hPsub hwP)).1
        have hQ3 : Q.card = 3 := by rw [Finset.card_insert_of_notMem hv_notP, hP2]
        have hQfilt : Q.filter (fun y => v ∈ A y) = P := by
          ext y
          simp only [Q, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyP, hvy⟩
            · exact False.elim (hA_irref y hvy)
            · exact hyP
          · intro hyP
            exact ⟨Or.inr hyP, (Finset.mem_filter.mp (hPsub hyP)).2⟩
        refine ⟨⟨Q, v⟩, ?_, ?_⟩
        · simp only [LHS, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
          exact ⟨⟨hQ_sub, hQ3⟩, Finset.mem_insert_self v P, by rw [hQfilt, hP2]⟩
        · simp only [Q, Finset.erase_insert hv_notP]
    rw [hc3_sum, hsink_eq] at hsum_all
    exact hsum_all
  have hsum_ch2 : 2 * S.sum (fun v => (inDeg A S v).choose 2) + S.sum (inDeg A S) =
      S.sum (fun v => (inDeg A S v) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [two_mul_choose_two]
    cases h : inDeg A S v with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hsum_prod : S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) =
      S.sum (fun v => (inDeg A S v) ^ 2) + S.sum (inDeg A S) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  have h6ch3 := six_mul_choose_three d
  have h6sq := six_mul_sum_sq d
  have hid1 : 3 * (S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) + 2 * (c3 A S).card) =
      d * (d + 1) * (d - 1) := by
    have h6eq : 6 * (S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) + 2 * (c3 A S).card) =
        2 * (d * (d + 1) * (d - 1)) := by
      have hz1 : (6 : ℤ) * ((S.sum (fun v => (inDeg A S v).choose 2) : Nat) : ℤ) +
          6 * ((c3 A S).card : ℤ) = (d : ℤ) * ((d - 1 : Nat) : ℤ) * ((d - 2 : Nat) : ℤ) := by
        have h1 : 6 * S.sum (fun v => (inDeg A S v).choose 2) + 6 * (c3 A S).card =
            d * (d - 1) * (d - 2) := by rw [← Nat.mul_add, hdouble, h6ch3]
        exact_mod_cast h1
      have hz2 : (2 : ℤ) * ((S.sum (inDeg A S) : Nat) : ℤ) = (d : ℤ) * ((d - 1 : Nat) : ℤ) := by
        exact_mod_cast hsum_in
      have hz3 : (2 : ℤ) * ((S.sum (fun v => (inDeg A S v).choose 2) : Nat) : ℤ) +
          ((S.sum (inDeg A S) : Nat) : ℤ) = ((S.sum (fun v => (inDeg A S v) ^ 2) : Nat) : ℤ) := by
        exact_mod_cast hsum_ch2
      have hz4 : ((S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) : Nat) : ℤ) =
          ((S.sum (fun v => (inDeg A S v) ^ 2) : Nat) : ℤ) + ((S.sum (inDeg A S) : Nat) : ℤ) := by
        exact_mod_cast hsum_prod
      cases d with
      | zero => omega
      | succ m =>
          cases m with
          | zero =>
              have h0 : S.sum (inDeg A S) = 0 := by omega
              have h1 : S.sum (fun v => (inDeg A S v).choose 2) = 0 := by
                have : (1 : Nat).choose 3 = 0 := rfl
                omega
              have h2 : (c3 A S).card = 0 := by
                have : (1 : Nat).choose 3 = 0 := rfl
                omega
              omega
          | succ r =>
              have hr1 : ((r + 1 + 1 - 1 : Nat) : ℤ) = (r : ℤ) + 1 := by omega
              have hr2 : ((r + 1 + 1 - 2 : Nat) : ℤ) = (r : ℤ) := by omega
              have hr3 : ((r + 1 + 1 : Nat) : ℤ) = (r : ℤ) + 2 := by push_cast; ring
              rw [hr1, hr2, hr3] at hz1
              rw [hr1, hr3] at hz2
              have hgoalz : (6 : ℤ) * (((S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) : Nat) : ℤ) +
                  2 * ((c3 A S).card : ℤ)) =
                  2 * (((r + 1 + 1 : Nat) : ℤ) * ((r + 1 + 1 + 1 : Nat) : ℤ) * ((r + 1 + 1 - 1 : Nat) : ℤ)) := by
                have hr4 : ((r + 1 + 1 + 1 : Nat) : ℤ) = (r : ℤ) + 3 := by push_cast; ring
                rw [hr1, hr3, hr4]
                linarith
              have hcast : ((6 * (S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) + 2 * (c3 A S).card) : Nat) : ℤ) =
                  ((2 * ((r + 1 + 1) * (r + 1 + 1 + 1) * (r + 1 + 1 - 1)) : Nat) : ℤ) := by
                calc ((6 * (S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) + 2 * (c3 A S).card) : Nat) : ℤ)
                    = (6 : ℤ) * (((S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) : Nat) : ℤ) + 2 * ((c3 A S).card : ℤ)) := by
                        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul]; rfl
                  _ = 2 * (((r + 1 + 1 : Nat) : ℤ) * ((r + 1 + 1 + 1 : Nat) : ℤ) * ((r + 1 + 1 - 1 : Nat) : ℤ)) := hgoalz
                  _ = ((2 * ((r + 1 + 1) * (r + 1 + 1 + 1) * (r + 1 + 1 - 1)) : Nat) : ℤ) := by
                        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; rfl
              exact_mod_cast hcast
    omega
  have hid2 : S.sum (fun v => (inDeg A S v) ^ 2) + 2 * (c3 A S).card =
      (Finset.range d).sum (fun j => j ^ 2) := by
    have h6eq : 6 * (S.sum (fun v => (inDeg A S v) ^ 2) + 2 * (c3 A S).card) =
        6 * (Finset.range d).sum (fun j => j ^ 2) := by
      rw [h6sq]
      cases d with
      | zero => omega
      | succ m =>
          have h1 : (m + 1 - 1 : Nat) = m := by omega
          have h2 : (2 * (m + 1) - 1 : Nat) = 2 * m + 1 := by omega
          rw [h1, h2]
          have h3 : 3 * (S.sum (fun v => (inDeg A S v) ^ 2) + S.sum (inDeg A S) + 2 * (c3 A S).card) =
              (m + 1) * (m + 1 + 1) * m := by
            rw [← hsum_prod]; simpa [h1] using hid1
          have h4 : 2 * S.sum (inDeg A S) = (m + 1) * m := by simpa [h1] using hsum_in
          have h5 : (m + 1) * m * (2 * m + 1) + 3 * ((m + 1) * m) = 2 * ((m + 1) * (m + 1 + 1) * m) := by ring
          omega
    omega
  have hid3 : S.sum (fun v => outDeg A S v * (outDeg A S v + 1)) =
      S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) := by
    have hterm : ∀ v ∈ S, ((outDeg A S v * (outDeg A S v + 1) : Nat) : ℤ) =
        ((d : ℤ) * ((d - 1 : Nat) : ℤ) - (2 * (d : ℤ) - 1) * (inDeg A S v : ℤ) + ((inDeg A S v : ℤ)) ^ 2) := by
      intro v hv
      have hio := tour_in_add_out A hA_irref hA_tour S v hv
      rw [hS] at hio
      have hioz : (inDeg A S v : ℤ) + (outDeg A S v : ℤ) = ((d - 1 : Nat) : ℤ) := by exact_mod_cast hio
      have hd1z : ((d - 1 : Nat) : ℤ) + 1 = (d : ℤ) := by omega
      push_cast
      have hout : (outDeg A S v : ℤ) = ((d - 1 : Nat) : ℤ) - (inDeg A S v : ℤ) := by linarith
      rw [hout]
      linear_combination ((d - 1 : Nat) : ℤ) * hd1z - 2 * (inDeg A S v : ℤ) * hd1z
    have hlhs : ((S.sum (fun v => outDeg A S v * (outDeg A S v + 1)) : Nat) : ℤ) =
        S.sum (fun v => ((outDeg A S v * (outDeg A S v + 1) : Nat) : ℤ)) := by push_cast; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hS, nsmul_eq_mul, ← Finset.mul_sum] at hlhs
    have hsum_inz : (2 : ℤ) * S.sum (fun v => (inDeg A S v : ℤ)) = (d : ℤ) * ((d - 1 : Nat) : ℤ) := by
      have : ((2 * S.sum (inDeg A S) : Nat) : ℤ) = ((d * (d - 1) : Nat) : ℤ) := by exact_mod_cast hsum_in
      push_cast at this; exact this
    have hrhs : ((S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) : Nat) : ℤ) =
        S.sum (fun v => (inDeg A S v : ℤ) ^ 2) + S.sum (fun v => (inDeg A S v : ℤ)) := by
      push_cast; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have heqz : ((S.sum (fun v => outDeg A S v * (outDeg A S v + 1)) : Nat) : ℤ) =
        ((S.sum (fun v => inDeg A S v * (inDeg A S v + 1)) : Nat) : ℤ) := by
      rw [hlhs, hrhs]; linear_combination -(d : ℤ) * hsum_inz
    exact_mod_cast heqz
  exact ⟨hid1, hid2, hid3⟩

private lemma exists_good_center {n h d : Nat} (hd : 2 ≤ d) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) (hM_eq : M false = M true)
    {F : Finset (Bool → Fin n → Finset (Fin n))}
    (hnear : ∀ B, B ∈ F ↔ Valid n h d B ∧ Lost n M B = 4)
    (e : Nat) (he : F.card + e = n * d * (d + 1) * (d - 1) / 3) :
    let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
    let In : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u : Fin n => v ∈ A u)
    ∃ u0 : Fin n, n * ((c3 A (A u0)).card + (c3 A (In u0)).card) ≤ e := by
  classical
  rcases valid_regular hn hV with ⟨hreg_er, _, hcomp, hindeg⟩
  let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let In : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u : Fin n => v ∈ A u)
  have hA_irref : ∀ u, u ∉ A u := fun u h => (Finset.mem_erase.mp h).1 rfl
  have hA_card : ∀ u, (A u).card = d := hreg_er false
  have hIn_card : ∀ v, (In v).card = d := hindeg
  have hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v) := by
    intro u v huv
    simp only [A, Finset.mem_erase, ne_eq, huv, huv.symm, not_false_eq_true, true_and]
    have hc := hcomp u v huv
    rw [← hM_eq] at hc
    exact hc
  let D1 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.1 \ A p.2).erase p.2
  let D2 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.2 \ A p.1).erase p.1
  have hF_eq : F.card = (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) :=
    near_card_eq_switch_sum hn hdh hV hnear
  have harc_D1 : ∀ u v : Fin n, v ∈ A u →
      ((A u \ A v).erase v).card = inDeg A (A u) v ∧
      ((A v \ A u).erase u).card = inDeg A (A u) v + 1 ∧
      inDeg A (A u) v = outDeg A (In v) u := by
    intro u v hvA
    have huv : u ≠ v := fun h => hA_irref u (h ▸ hvA)
    have hu_notAv : u ∉ A v := (hA_tour u v huv).mp hvA
    have hD1_eq : (A u \ A v).erase v = (A u).filter (fun w => v ∈ A w) := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hwv, hwu, hnotAv⟩
        exact ⟨hwu, (hA_tour w v hwv).mpr hnotAv⟩
      · rintro ⟨hwu, hvw⟩
        have hwv : w ≠ v := fun h => hA_irref v (h ▸ hvw)
        exact ⟨hwv, hwu, (hA_tour w v hwv).mp hvw⟩
    have hD1_card : ((A u \ A v).erase v).card = inDeg A (A u) v := by
      rw [hD1_eq]; rfl
    have hv_in_sd : v ∈ A u \ A v := Finset.mem_sdiff.mpr ⟨hvA, hA_irref v⟩
    have hsd1 : (A u \ A v).card + (A u ∩ A v).card = d := by
      rw [Finset.card_sdiff_add_card_inter, hA_card u]
    have hsd2 : (A v \ A u).card + (A v ∩ A u).card = d := by
      rw [Finset.card_sdiff_add_card_inter, hA_card v]
    rw [Finset.inter_comm] at hsd2
    have hsd_eq : (A u \ A v).card = (A v \ A u).card := by omega
    have h1 : ((A u \ A v).erase v).card = (A u \ A v).card - 1 := Finset.card_erase_of_mem hv_in_sd
    have hpos : 1 ≤ (A u \ A v).card := Finset.card_pos.mpr ⟨v, hv_in_sd⟩
    have h2 : (A v \ A u).erase u = A v \ A u := Finset.erase_eq_of_notMem (fun h => hu_notAv (Finset.mem_sdiff.mp h).1)
    have hD2_card : ((A v \ A u).erase u).card = inDeg A (A u) v + 1 := by
      rw [h2, ← hsd_eq]; omega
    have hio_eq : (A u).filter (fun w => v ∈ A w) = (In v).filter (fun w => w ∈ A u) := by
      ext w; simp only [In, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    exact ⟨hD1_card, hD2_card, by dsimp only [inDeg, outDeg]; rw [hio_eq]⟩
  let Arcs : Finset (Fin n × Fin n) := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.2 ∈ A p.1)
  have hF_arcs : F.card = Arcs.sum (fun p => inDeg A (A p.1) p.2 * (inDeg A (A p.1) p.2 + 1)) := by
    rw [hF_eq]
    have hbij : (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) =
        Arcs.sum (fun p => inDeg A (A p.1) p.2 * (inDeg A (A p.1) p.2 + 1)) := by
      refine Finset.sum_bij (fun p _ => if p.2 ∈ A p.1 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (mem_pairs p).mp hp
        have hne : p.1 ≠ p.2 := ne_of_lt hlt
        simp only [Arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        split_ifs with h
        · exact h
        · exact (hA_tour p.2 p.1 hne.symm).mpr h
      · intro p1 h1 p2 h2 heq
        have hlt1 : p1.1 < p1.2 := (mem_pairs p1).mp h1
        have hlt2 : p2.1 < p2.2 := (mem_pairs p2).mp h2
        split_ifs at heq with ha1 ha2 ha2
        · exact heq
        · exfalso
          have h1v := (Prod.mk.inj heq).1
          have h2v := (Prod.mk.inj heq).2
          have : p1.1.val < p1.2.val := hlt1
          have : p2.1.val < p2.2.val := hlt2
          rw [h1v, h2v] at *; omega
        · exfalso
          have h1v := (Prod.mk.inj heq).1
          have h2v := (Prod.mk.inj heq).2
          have : p1.1.val < p1.2.val := hlt1
          have : p2.1.val < p2.2.val := hlt2
          rw [← h1v, ← h2v] at *; omega
        · exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · intro ⟨u, v⟩ hp
        have hvA : v ∈ A u := (Finset.mem_filter.mp hp).2
        have huv : u ≠ v := fun h => hA_irref u (h ▸ hvA)
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact ⟨(u, v), (mem_pairs (u, v)).mpr hlt, by simp [hvA]⟩
        · have hnot : u ∉ A v := (hA_tour u v huv).mp hvA
          exact ⟨(v, u), (mem_pairs (v, u)).mpr hgt, by simp [hnot]⟩
      · intro p hp
        have hne : p.1 ≠ p.2 := ne_of_lt ((mem_pairs p).mp hp)
        split_ifs with h
        · rcases harc_D1 p.1 p.2 h with ⟨h1, h2, _⟩
          dsimp only [D1, D2]; rw [h1, h2]
        · have h21 : p.1 ∈ A p.2 := (hA_tour p.2 p.1 hne.symm).mpr h
          rcases harc_D1 p.2 p.1 h21 with ⟨h1, h2, _⟩
          dsimp only [D1, D2]; rw [h1, h2, mul_comm]
    exact hbij
  have hF_out : F.card = Finset.univ.sum (fun u : Fin n => (A u).sum (fun v => inDeg A (A u) v * (inDeg A (A u) v + 1))) := by
    rw [hF_arcs]
    have hsig : Arcs = (Finset.univ.sigma A).image (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) := by
      ext ⟨u, v⟩
      simp only [Arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_sigma, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨⟨u, v⟩, h, rfl, rfl⟩
      · rintro ⟨⟨u', v'⟩, h, rfl, rfl⟩; exact h
    rw [hsig, Finset.sum_image (fun x1 _ x2 _ h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    rw [Finset.sum_sigma]
  have hF_in : F.card = Finset.univ.sum (fun v : Fin n => (In v).sum (fun u => outDeg A (In v) u * (outDeg A (In v) u + 1))) := by
    rw [hF_arcs]
    have hsig : Arcs = (Finset.univ.sigma In).image (fun x : (_ : Fin n) × Fin n => (x.2, x.1)) := by
      ext ⟨u, v⟩
      simp only [Arcs, In, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_sigma, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨⟨v, u⟩, h, rfl, rfl⟩
      · rintro ⟨⟨v', u'⟩, h, rfl, rfl⟩; exact h
    rw [hsig, Finset.sum_image (fun x1 _ x2 _ h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u hu => ?_))
    have hvA : v ∈ A u := (Finset.mem_filter.mp hu).2
    have hio := (harc_D1 u v hvA).2.2
    dsimp only
    rw [hio]
  have hsum_c3_out : 3 * (F.card + 2 * Finset.univ.sum (fun u : Fin n => (c3 A (A u)).card)) =
      n * d * (d + 1) * (d - 1) := by
    rw [hF_out, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have heach : ∀ u : Fin n,
        3 * ((A u).sum (fun v => inDeg A (A u) v * (inDeg A (A u) v + 1)) + 2 * (c3 A (A u)).card) =
        d * (d + 1) * (d - 1) := fun u => (c3_identities (by omega) A hA_irref hA_tour (A u) (hA_card u)).1
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum_c3_in : 3 * (F.card + 2 * Finset.univ.sum (fun v : Fin n => (c3 A (In v)).card)) =
      n * d * (d + 1) * (d - 1) := by
    rw [hF_in, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    have heach : ∀ v : Fin n,
        3 * ((In v).sum (fun u => outDeg A (In v) u * (outDeg A (In v) u + 1)) + 2 * (c3 A (In v)).card) =
        d * (d + 1) * (d - 1) := by
      intro v
      rcases c3_identities (by omega) A hA_irref hA_tour (In v) (hIn_card v) with ⟨h1, _, h3⟩
      rw [h3]; exact h1
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h3lim := three_mul_limit_eq n d (by omega)
  have he_out : 2 * Finset.univ.sum (fun u : Fin n => (c3 A (A u)).card) = e := by omega
  have he_in : 2 * Finset.univ.sum (fun v : Fin n => (c3 A (In v)).card) = e := by omega
  have htot : Finset.univ.sum (fun u : Fin n => (c3 A (A u)).card + (c3 A (In u)).card) = e := by
    rw [Finset.sum_add_distrib]; omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun u : Fin n => (c3 A (A u)).card + (c3 A (In u)).card) hne with
    ⟨u0, _, hmin⟩
  refine ⟨u0, ?_⟩
  calc n * ((c3 A (A u0)).card + (c3 A (In u0)).card)
      = Finset.univ.sum (fun _ : Fin n => (c3 A (A u0)).card + (c3 A (In u0)).card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ Finset.univ.sum (fun u : Fin n => (c3 A (A u)).card + (c3 A (In u)).card) :=
          Finset.sum_le_sum (fun u _ => hmin u (Finset.mem_univ u))
    _ = e := htot

private lemma sort_finset {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (k : Nat) (S : Finset α), S.card = k →
      ∃ e : Fin k ≃ {x // x ∈ S}, ∀ i j : Fin k, i ≤ j → f (e i).1 ≤ f (e j).1 := by
  intro k
  induction k with
  | zero =>
      intro S hS
      have hempty : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨{
        toFun := fun i => Fin.elim0 i
        invFun := fun x => False.elim (by rw [hempty] at x; exact Finset.notMem_empty x.1 x.2)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun x => False.elim (by rw [hempty] at x; exact Finset.notMem_empty x.1 x.2)
      }, fun i => Fin.elim0 i⟩
  | succ k ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases Finset.exists_min_image S f hne with ⟨m, hmS, hmin⟩
      have hcard' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS, hS]; omega
      rcases ih (S.erase m) hcard' with ⟨e', he'_mono⟩
      let toF : Fin (k + 1) → {x // x ∈ S} := fun i =>
        if h0 : i.val = 0 then ⟨m, hmS⟩
        else ⟨(e' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩
      have htoF_inj : Function.Injective toF := by
        intro i j hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exact Fin.ext (by omega)
        · exfalso
          simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          exact (Finset.mem_erase.mp (e' ⟨j.val - 1, by omega⟩).2).1 hij.symm
        · exfalso
          simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          exact (Finset.mem_erase.mp (e' ⟨i.val - 1, by omega⟩).2).1 hij
        · simp only [toF, hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hij
          have heq' : e' ⟨i.val - 1, by omega⟩ = e' ⟨j.val - 1, by omega⟩ := Subtype.ext hij
          have hfin := congrArg Fin.val (e'.injective heq')
          dsimp only at hfin
          exact Fin.ext (by omega)
      have hcard_eq : Fintype.card (Fin (k + 1)) = Fintype.card {x // x ∈ S} := by
        rw [Fintype.card_fin, Fintype.card_coe, hS]
      have hbij : Function.Bijective toF :=
        (Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩
      let e : Fin (k + 1) ≃ {x // x ∈ S} := Equiv.ofBijective toF hbij
      refine ⟨e, fun i j hij => ?_⟩
      change f (toF i).1 ≤ f (toF j).1
      by_cases hi : i.val = 0
      · simp only [toF, hi, ↓reduceDIte]
        exact hmin (toF j).1 (toF j).2
      · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
        simp only [toF, hi, hj, ↓reduceDIte]
        have hle' : (⟨i.val - 1, by omega⟩ : Fin k) ≤ ⟨j.val - 1, by omega⟩ := by
          change i.val - 1 ≤ j.val - 1
          have : i.val ≤ j.val := hij; omega
        exact he'_mono _ _ hle'

private lemma tour_weight_identities {n d : Nat} (hd : 1 ≤ d)
    (A : Fin n → Finset (Fin n))
    (hA_irref : ∀ u, u ∉ A u)
    (hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v))
    (S : Finset (Fin n)) (hS : S.card = d)
    (z : Fin d ≃ {v // v ∈ S})
    (hmono : ∀ i j : Fin d, i ≤ j → inDeg A S (z i).1 ≤ inDeg A S (z j).1) :
    let q : Fin d → Nat := fun i => inDeg A S (z i).1
    let W : Nat := (Pairs d).sum (fun p => if (z p.1).1 ∈ A (z p.2).1 then p.2.val - p.1.val else 0)
    ((W : ℤ) = Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * ((i.val : ℤ) - (q i : ℤ)))) ∧
    W ≤ 2 * (c3 A S).card := by
  classical
  intro q W
  let b : Fin d → Fin d → ℤ := fun i j => if (z i).1 ∈ A (z j).1 then 1 else 0
  have hq_eq : ∀ k : Fin d, (q k : ℤ) = (k.val : ℤ) -
      (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => b i k) +
      (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => b k j) := by
    intro k
    have hq_sum : (q k : ℤ) = Finset.univ.sum (fun i : Fin d => if (z k).1 ∈ A (z i).1 then (1 : ℤ) else 0) := by
      have hnat : q k = (Finset.univ.filter (fun i : Fin d => (z k).1 ∈ A (z i).1)).card := by
        dsimp only [q, inDeg]
        have himg : (Finset.univ.filter (fun i : Fin d => (z k).1 ∈ A (z i).1)).image (fun i => (z i).1) =
            S.filter (fun w => (z k).1 ∈ A w) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hmem, rfl⟩; exact ⟨(z i).2, hmem⟩
          · rintro ⟨hwS, hmem⟩
            refine ⟨z.symm ⟨w, hwS⟩, ?_, ?_⟩
            · have h1 : (z (z.symm ⟨w, hwS⟩)).1 = w := congrArg Subtype.val (z.apply_symm_apply ⟨w, hwS⟩)
              rwa [h1]
            · exact congrArg Subtype.val (z.apply_symm_apply ⟨w, hwS⟩)
        rw [← himg]
        exact Finset.card_image_of_injective _ (fun i1 i2 h => z.injective (Subtype.ext h))
      rw [hnat, Finset.card_filter]
      push_cast
      rfl
    have hsplit : (Finset.univ : Finset (Fin d)) =
        (Finset.univ.filter (fun i : Fin d => i < k)) ∪ ({k} ∪ Finset.univ.filter (fun j : Fin d => k < j)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy i k with h1 | h2 | h3
      · left; exact h1
      · right; left; exact h2
      · right; right; exact h3
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin d => i < k))
        ({k} ∪ Finset.univ.filter (fun j : Fin d => k < j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hlt := (Finset.mem_filter.mp h1).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt hgt
    have hdisj2 : Disjoint ({k} : Finset (Fin d)) (Finset.univ.filter (fun j : Fin d => k < j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_singleton] at h1; subst h1
      exact lt_irrefl _ (Finset.mem_filter.mp h2).2
    have hdiag : (if (z k).1 ∈ A (z k).1 then (1 : ℤ) else 0) = 0 := by simp [hA_irref]
    have hlt_part : (Finset.univ.filter (fun i : Fin d => i < k)).sum
        (fun i => if (z k).1 ∈ A (z i).1 then (1 : ℤ) else 0) =
        (k.val : ℤ) - (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => b i k) := by
      have hrew : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i < k),
          (if (z k).1 ∈ A (z i).1 then (1 : ℤ) else 0) = 1 - b i k := by
        intro i hi
        have hlt : i < k := (Finset.mem_filter.mp hi).2
        have hne : (z i).1 ≠ (z k).1 := fun h => ne_of_lt hlt (z.injective (Subtype.ext h))
        dsimp only [b]
        by_cases h : (z i).1 ∈ A (z k).1
        · have hnot : (z k).1 ∉ A (z i).1 := fun h2 => (hA_tour _ _ hne).mp h2 h
          simp [h, hnot]
        · have hmem : (z k).1 ∈ A (z i).1 := (hA_tour _ _ hne).mpr h
          simp [h, hmem]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_lt : (Finset.univ.filter (fun i : Fin d => i < k)).card = k.val := by
        have himg : (Finset.univ.filter (fun i : Fin d => i < k)).image Fin.val = Finset.range k.val := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨i, hik, rfl⟩; exact hik
          · intro hm; exact ⟨⟨m, by have := k.isLt; omega⟩, hm, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]
        simp
      rw [hcard_lt]
    have hgt_part : (Finset.univ.filter (fun j : Fin d => k < j)).sum
        (fun j => if (z k).1 ∈ A (z j).1 then (1 : ℤ) else 0) =
        (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => b k j) := rfl
    conv_lhs => rw [hq_sum, hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hdiag, zero_add, hlt_part, hgt_part]
  have hW_id : (W : ℤ) = Finset.univ.sum (fun k : Fin d => (k.val : ℤ) * ((k.val : ℤ) - (q k : ℤ))) := by
    have h1 : ∀ k : Fin d, (k.val : ℤ) * ((k.val : ℤ) - (q k : ℤ)) =
        (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => (k.val : ℤ) * b i k) -
        (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => (k.val : ℤ) * b k j) := by
      intro k
      have hqk := hq_eq k
      have hdiff : (k.val : ℤ) - (q k : ℤ) =
          (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => b i k) -
          (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => b k j) := by linarith
      rw [hdiff, mul_sub, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib]
    have hsum1 : Finset.univ.sum (fun k : Fin d => (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => (k.val : ℤ) * b i k)) =
        (Pairs d).sum (fun p => (p.2.val : ℤ) * b p.1 p.2) := by
      have hrew : ∀ k : Fin d, (Finset.univ.filter (fun i : Fin d => i < k)).sum (fun i => (k.val : ℤ) * b i k) =
          Finset.univ.sum (fun i : Fin d => if i < k then (k.val : ℤ) * b i k else 0) := by
        intro k; rw [Finset.sum_filter]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hpair : (Pairs d).sum (fun p => (p.2.val : ℤ) * b p.1 p.2) =
          ((Finset.univ : Finset (Fin d)) ×ˢ Finset.univ).sum (fun p => if p.1 < p.2 then (p.2.val : ℤ) * b p.1 p.2 else 0) := by
        dsimp only [Pairs]; rw [Finset.sum_filter]
      rw [hpair, Finset.sum_product]
    have hsum2 : Finset.univ.sum (fun k : Fin d => (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => (k.val : ℤ) * b k j)) =
        (Pairs d).sum (fun p => (p.1.val : ℤ) * b p.1 p.2) := by
      have hrew : ∀ k : Fin d, (Finset.univ.filter (fun j : Fin d => k < j)).sum (fun j => (k.val : ℤ) * b k j) =
          Finset.univ.sum (fun j : Fin d => if k < j then (k.val : ℤ) * b k j else 0) := by
        intro k; rw [Finset.sum_filter]
      simp_rw [hrew]
      have hpair : (Pairs d).sum (fun p => (p.1.val : ℤ) * b p.1 p.2) =
          ((Finset.univ : Finset (Fin d)) ×ˢ Finset.univ).sum (fun p => if p.1 < p.2 then (p.1.val : ℤ) * b p.1 p.2 else 0) := by
        dsimp only [Pairs]; rw [Finset.sum_filter]
      rw [hpair, Finset.sum_product]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    dsimp only [W]
    push_cast
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hlt : p.1.val < p.2.val := (mem_pairs p).mp hp
    dsimp only [b]
    split_ifs with h
    · rw [Nat.cast_sub (le_of_lt hlt)]; ring
    · ring
  have hprefix : ∀ k : Nat, k ≤ d →
      (0 : ℤ) ≤ (Finset.univ.filter (fun i : Fin d => i.val < k)).sum (fun i => (q i : ℤ) - (i.val : ℤ)) := by
    intro k hk
    let U : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < k)
    let US : Finset (Fin n) := U.image (fun i => (z i).1)
    have hU_card : U.card = k := by
      have himg : U.image Fin.val = Finset.range k := by
        ext m
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hik, rfl⟩; exact hik
        · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]; simp
    have hUS_card : US.card = k := by
      rw [Finset.card_image_of_injective _ (fun i1 i2 h => z.injective (Subtype.ext h)), hU_card]
    have hUS_sub : US ⊆ S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact (z i).2
    have hsum_i : 2 * U.sum (fun i => i.val) = k * (k - 1) := by
      have himg : U.sum (fun i => i.val) = (Finset.range k).sum id := by
        have h1 : U.image Fin.val = Finset.range k := by
          ext m
          simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨i, hik, rfl⟩; exact hik
          · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
        rw [← h1, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]; rfl
      rw [himg]
      exact two_mul_sum_range k
    have hsum_q_ge : U.sum (fun i => i.val) ≤ U.sum q := by
      have hUS_in : 2 * US.sum (inDeg A US) = k * (k - 1) := by
        have := tour_two_mul_sum_inDeg A hA_irref hA_tour US
        rwa [hUS_card] at this
      have hUS_le : US.sum (inDeg A US) ≤ U.sum q := by
        rw [Finset.sum_image (fun a _ b _ h => z.injective (Subtype.ext h))]
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact Finset.card_le_card (Finset.filter_subset_filter _ hUS_sub)
      omega
    rw [Finset.sum_sub_distrib]
    have hcast : ((U.sum (fun i => i.val) : Nat) : ℤ) ≤ ((U.sum q : Nat) : ℤ) := by exact_mod_cast hsum_q_ge
    push_cast at hcast
    linarith
  have hsum_q_eq_i : Finset.univ.sum (fun i : Fin d => (q i : ℤ) - (i.val : ℤ)) = 0 := by
    have h1 : 2 * Finset.univ.sum q = d * (d - 1) := by
      have himg : (Finset.univ : Finset (Fin d)).image (fun i => (z i).1) = S := by
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (z i).2
        · intro hw; exact ⟨z.symm ⟨w, hw⟩, congrArg Subtype.val (z.apply_symm_apply ⟨w, hw⟩)⟩
      have hsq : S.sum (inDeg A S) = Finset.univ.sum q := by
        let f := inDeg A S
        calc S.sum f = ((Finset.univ : Finset (Fin d)).image (fun i => (z i).1)).sum f :=
              congrArg (fun T => T.sum f) himg.symm
          _ = Finset.univ.sum q := Finset.sum_image (fun a _ b _ h => z.injective (Subtype.ext h))
      rw [← hsq]
      have := tour_two_mul_sum_inDeg A hA_irref hA_tour S
      rwa [hS] at this
    have h2 : 2 * Finset.univ.sum (fun i : Fin d => i.val) = d * (d - 1) := by
      have himg : (Finset.univ : Finset (Fin d)).image Fin.val = Finset.range d := by
        ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
      have hsi : Finset.univ.sum (fun i : Fin d => i.val) = (Finset.range d).sum id := by
        rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]; rfl
      rw [hsi]
      exact two_mul_sum_range d
    rw [Finset.sum_sub_distrib]
    have hcast : ((Finset.univ.sum q : Nat) : ℤ) = ((Finset.univ.sum (fun i : Fin d => i.val) : Nat) : ℤ) := by
      exact_mod_cast (by omega : Finset.univ.sum q = Finset.univ.sum (fun i : Fin d => i.val))
    push_cast at hcast
    linarith
  have hsbp : Finset.univ.sum (fun i : Fin d => (q i : ℤ) * ((q i : ℤ) - (i.val : ℤ))) ≤ 0 := by
    let P : Nat → ℤ := fun k => (Finset.univ.filter (fun i : Fin d => i.val < k)).sum (fun i => (q i : ℤ) - (i.val : ℤ))
    have hP0 : P 0 = 0 := by simp [P]
    have hPd : P d = 0 := by
      dsimp only [P]
      have hf : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ := by ext i; simp
      rw [hf]; exact hsum_q_eq_i
    have hPstep : ∀ k (hk : k < d), P (k + 1) - P k = (q ⟨k, hk⟩ : ℤ) - (k : ℤ) := by
      intro k hk
      dsimp only [P]
      have hfilt : Finset.univ.filter (fun i : Fin d => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin d => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d => i.val < k) := by simp
      rw [hfilt, Finset.sum_insert hnot]; ring
    have hind : ∀ m (hmd : m ≤ d),
        (Finset.univ.filter (fun i : Fin d => i.val < m)).sum (fun i => (q i : ℤ) * ((q i : ℤ) - (i.val : ℤ))) ≤
        if hm : m = 0 then 0 else (q ⟨m - 1, by omega⟩ : ℤ) * P m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hmd
          have hfilt : Finset.univ.filter (fun i : Fin d => i.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin d => i.val < m)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨m, by omega⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d => i.val < m) := by simp
          rw [hfilt, Finset.sum_insert hnot]
          have hstep := hPstep m (by omega)
          have hih := ih (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          cases m with
          | zero =>
              simp only [↓reduceDIte] at hih
              simp only [Nat.zero_add, hP0, sub_zero, Nat.cast_zero] at hstep
              rw [hstep]
              have h0 : (Finset.univ.filter (fun i : Fin d => i.val < 0)).sum
                  (fun i => (q i : ℤ) * ((q i : ℤ) - (i.val : ℤ))) = 0 := by simp
              rw [h0]; simp
          | succ r =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hih
              have hmono_r : (q ⟨r, by omega⟩ : ℤ) ≤ (q ⟨r + 1, by omega⟩ : ℤ) := by
                have := hmono ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by change r ≤ r + 1; omega)
                exact_mod_cast this
              have hPr : 0 ≤ P (r + 1) := hprefix (r + 1) (by omega)
              have hdiff_le : ((q ⟨r, by omega⟩ : ℤ) - (q ⟨r + 1, by omega⟩ : ℤ)) * P (r + 1) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) hPr
              have hterm : (q ⟨r + 1, by omega⟩ : ℤ) * ((q ⟨r + 1, by omega⟩ : ℤ) - ((r + 1 : Nat) : ℤ)) =
                  (q ⟨r + 1, by omega⟩ : ℤ) * (P (r + 2) - P (r + 1)) := by rw [hstep]
              change (q ⟨r + 1, by omega⟩ : ℤ) * ((q ⟨r + 1, by omega⟩ : ℤ) - ((r + 1 : Nat) : ℤ)) + _ ≤ _
              rw [hterm]
              linarith
    have hfinal := hind d (le_refl d)
    have hf : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ := by ext i; simp
    have hd0 : d ≠ 0 := by omega
    rw [hf, hPd] at hfinal
    simp only [hd0, ↓reduceDIte, mul_zero] at hfinal
    exact hfinal
  have hsq_eq : Finset.univ.sum (fun i : Fin d => (i.val : ℤ) ^ 2) -
      Finset.univ.sum (fun i : Fin d => (q i : ℤ) ^ 2) = 2 * ((c3 A S).card : ℤ) := by
    have hid2 := (c3_identities hd A hA_irref hA_tour S hS).2.1
    have hsq_q : S.sum (fun v => (inDeg A S v) ^ 2) = Finset.univ.sum (fun i : Fin d => (q i) ^ 2) := by
      have himg : (Finset.univ : Finset (Fin d)).image (fun i => (z i).1) = S := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (z i).2, fun hw => ⟨z.symm ⟨w, hw⟩, congrArg Subtype.val (z.apply_symm_apply ⟨w, hw⟩)⟩⟩
      let f : Fin n → Nat := fun v => (inDeg A S v) ^ 2
      calc S.sum f = ((Finset.univ : Finset (Fin d)).image (fun i => (z i).1)).sum f :=
            congrArg (fun T => T.sum f) himg.symm
        _ = Finset.univ.sum (fun i : Fin d => (q i) ^ 2) :=
            Finset.sum_image (fun a _ b _ h => z.injective (Subtype.ext h))
    have hsq_i : Finset.univ.sum (fun i : Fin d => i.val ^ 2) = (Finset.range d).sum (fun j => j ^ 2) := by
      have himg : (Finset.univ : Finset (Fin d)).image Fin.val = Finset.range d := by
        ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
      rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]
    have hnat : Finset.univ.sum (fun i : Fin d => (q i) ^ 2) + 2 * (c3 A S).card =
        Finset.univ.sum (fun i : Fin d => i.val ^ 2) := by rw [← hsq_q, hsq_i]; exact hid2
    have hcast : ((Finset.univ.sum (fun i : Fin d => (q i) ^ 2) + 2 * (c3 A S).card : Nat) : ℤ) =
        ((Finset.univ.sum (fun i : Fin d => i.val ^ 2) : Nat) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hW_le : W ≤ 2 * (c3 A S).card := by
    have hWz : (W : ℤ) ≤ 2 * ((c3 A S).card : ℤ) := by
      have h1 : Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * ((i.val : ℤ) - (q i : ℤ))) +
          Finset.univ.sum (fun i : Fin d => (q i : ℤ) * ((q i : ℤ) - (i.val : ℤ))) ≤
          Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * ((i.val : ℤ) - (q i : ℤ))) := by linarith
      have h2 : Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * ((i.val : ℤ) - (q i : ℤ))) =
          Finset.univ.sum (fun i : Fin d => (i.val : ℤ) ^ 2) -
          Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * (q i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
      have h3 : Finset.univ.sum (fun i : Fin d => (q i : ℤ) * ((q i : ℤ) - (i.val : ℤ))) =
          Finset.univ.sum (fun i : Fin d => (q i : ℤ) ^ 2) -
          Finset.univ.sum (fun i : Fin d => (i.val : ℤ) * (q i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    exact_mod_cast hWz
  exact ⟨hW_id, hW_le⟩

private lemma bucket_weight_bound {α : Type} [DecidableEq α] (B : Nat) (hB : 1 ≤ B) :
    ∀ (m : Nat) (S : Finset α) (w : α → Nat),
      S.sum w = m →
      (∀ x ∈ S, 1 ≤ w x) →
      (∀ k : Nat, 1 ≤ k → (S.filter (fun x => w x = k)).card ≤ B) →
      S.card * (S.card + 1) ≤ 2 * B * S.sum w := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro S w hm hpos hbuck
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        let S1 := S.filter (fun x => w x = 1)
        let S2 := S.filter (fun x => 2 ≤ w x)
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2; omega
        have hunion : S1 ∪ S2 = S := by
          ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hx
            have h1 := hpos x hx
            by_cases heq : w x = 1
            · left; exact ⟨hx, heq⟩
            · right; exact ⟨hx, by omega⟩
        have hcard : S.card = S1.card + S2.card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hS1_le : S1.card ≤ B := hbuck 1 (le_refl 1)
        let w' : α → Nat := fun x => w x - 1
        have hsum_split : S.sum w = S.card + S2.sum w' := by
          rw [← hunion, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]
          have h1 : S1.sum w = S1.card := by
            calc S1.sum w = S1.sum (fun _ => 1) := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
              _ = S1.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          have h2 : S2.sum w = S2.card + S2.sum w' := by
            have hrew : S2.sum w = S2.sum (fun x => 1 + w' x) :=
              Finset.sum_congr rfl (fun x hx => by dsimp only [w']; have := (Finset.mem_filter.mp hx).2; omega)
            rw [hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          rw [h1, h2]; ring
        have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
        have hlt : S2.sum w' < m := by omega
        have hS2_pos : ∀ x ∈ S2, 1 ≤ w' x := by
          intro x hx; dsimp only [w']; have := (Finset.mem_filter.mp hx).2; omega
        have hS2_buck : ∀ k : Nat, 1 ≤ k → (S2.filter (fun x => w' x = k)).card ≤ B := by
          intro k hk
          have hsub : S2.filter (fun x => w' x = k) ⊆ S.filter (fun x => w x = k + 1) := by
            intro x hx
            have hx2 := (Finset.mem_filter.mp hx).1
            have hwx := (Finset.mem_filter.mp hx).2
            have hxS := (Finset.mem_filter.mp hx2).1
            have hge2 := (Finset.mem_filter.mp hx2).2
            dsimp only [w'] at hwx
            exact Finset.mem_filter.mpr ⟨hxS, by omega⟩
          exact le_trans (Finset.card_le_card hsub) (hbuck (k + 1) (by omega))
        have hih := ih (S2.sum w') hlt S2 w' rfl hS2_pos hS2_buck
        have h1 : S1.card * (S1.card + 1) ≤ 2 * B * S1.card := by
          have : S1.card + 1 ≤ 2 * B := by omega
          calc S1.card * (S1.card + 1) ≤ S1.card * (2 * B) := Nat.mul_le_mul_left _ this
            _ = 2 * B * S1.card := by ring
        have h2 : 2 * S1.card * S2.card ≤ 2 * B * S2.card := by
          have : 2 * S1.card ≤ 2 * B := by omega
          exact Nat.mul_le_mul_right _ this
        have hexp : (S1.card + S2.card) * (S1.card + S2.card + 1) =
            S1.card * (S1.card + 1) + 2 * S1.card * S2.card + S2.card * (S2.card + 1) := by ring
        have hrhs : 2 * B * (S1.card + S2.card + S2.sum w') =
            2 * B * S1.card + 2 * B * S2.card + 2 * B * S2.sum w' := by ring
        rw [hsum_split, hcard, hexp, hrhs]
        omega

private lemma exists_good_rank {n h d : Nat} (hd : 2 ≤ d) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) (hM_eq : M false = M true)
    {F : Finset (Bool → Fin n → Finset (Fin n))}
    (hnear : ∀ B, B ∈ F ↔ Valid n h d B ∧ Lost n M B = 4)
    (e : Nat) (he : F.card + e = n * d * (d + 1) * (d - 1) / 3) :
    ∃ rank : Fin n ≃ Fin n,
      let a := Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
      n * a ≤ 6 * e ∧ n * a * (a + 1) ≤ 32 * d * e := by
  classical
  rcases valid_regular hn hV with ⟨hreg_er, _, hcomp, hindeg⟩
  have hself : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let In : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u : Fin n => v ∈ A u)
  have hA_irref : ∀ u, u ∉ A u := fun u h => (Finset.mem_erase.mp h).1 rfl
  have hA_card : ∀ u, (A u).card = d := hreg_er false
  have hIn_card : ∀ v, (In v).card = d := hindeg
  have hA_tour : ∀ u v, u ≠ v → (v ∈ A u ↔ u ∉ A v) := by
    intro u v huv
    simp only [A, Finset.mem_erase, ne_eq, huv, huv.symm, not_false_eq_true, true_and]
    have hc := hcomp u v huv
    rw [← hM_eq] at hc
    exact hc
  rcases exists_good_center hd hn hdh hV hM_eq hnear e he with ⟨u0, hu0_bound⟩
  let X : Finset (Fin n) := A u0
  let Y : Finset (Fin n) := In u0
  have hX_card : X.card = d := hA_card u0
  have hY_card : Y.card = d := hIn_card u0
  have hu0_notX : u0 ∉ X := hA_irref u0
  have hu0_notY : u0 ∉ Y := fun h => hA_irref u0 (Finset.mem_filter.mp h).2
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have hvY' : u0 ∈ A v := (Finset.mem_filter.mp hvY).2
    have hne : u0 ≠ v := fun h => by subst h; exact hA_irref u0 hvX
    exact (hA_tour u0 v hne).mp hvX hvY'
  have hpart : ∀ v : Fin n, v = u0 ∨ v ∈ X ∨ v ∈ Y := by
    intro v
    by_cases hv : v = u0
    · left; exact hv
    · by_cases hX : v ∈ X
      · right; left; exact hX
      · right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hA_tour v u0 hv).mpr hX⟩
  rcases sort_finset (inDeg A X) d X hX_card with ⟨x, hx_mono⟩
  rcases sort_finset (inDeg A Y) d Y hY_card with ⟨y, hy_mono⟩
  let r : Fin d → Nat := fun i => inDeg A X (x i).1
  let s : Fin d → Nat := fun j => inDeg A Y (y j).1
  rcases tour_weight_identities (by omega) A hA_irref hA_tour X hX_card x hx_mono with ⟨hWX_id, hWX_le⟩
  rcases tour_weight_identities (by omega) A hA_irref hA_tour Y hY_card y hy_mono with ⟨hWY_id, hWY_le⟩
  let WX : Nat := (Pairs d).sum (fun p => if (x p.1).1 ∈ A (x p.2).1 then p.2.val - p.1.val else 0)
  let WY : Nat := (Pairs d).sum (fun p => if (y p.1).1 ∈ A (y p.2).1 then p.2.val - p.1.val else 0)
  let invR : Fin n → Fin n := fun k =>
    if h0 : k.val = 0 then u0
    else if h1 : k.val ≤ d then (x ⟨k.val - 1, by omega⟩).1
    else (y ⟨k.val - d - 1, by omega⟩).1
  have hinvR_inj : Function.Injective invR := by
    intro k1 k2 heq
    by_cases h01 : k1.val = 0 <;> by_cases h02 : k2.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [invR, h01, h02, ↓reduceDIte] at heq
      split_ifs at heq with h12
      · exact hu0_notX (heq ▸ (x ⟨k2.val - 1, by omega⟩).2)
      · exact hu0_notY (heq ▸ (y ⟨k2.val - d - 1, by omega⟩).2)
    · exfalso
      simp only [invR, h01, h02, ↓reduceDIte] at heq
      split_ifs at heq with h11
      · exact hu0_notX (heq.symm ▸ (x ⟨k1.val - 1, by omega⟩).2)
      · exact hu0_notY (heq.symm ▸ (y ⟨k1.val - d - 1, by omega⟩).2)
    · simp only [invR, h01, h02, ↓reduceDIte] at heq
      by_cases h11 : k1.val ≤ d <;> by_cases h12 : k2.val ≤ d
      · simp only [h11, h12, ↓reduceDIte] at heq
        have hx := congrArg Fin.val (x.injective (Subtype.ext heq))
        dsimp only at hx; exact Fin.ext (by omega)
      · exfalso
        simp only [h11, h12, ↓reduceDIte] at heq
        exact Finset.disjoint_left.mp hXY_disj (x ⟨k1.val - 1, by omega⟩).2 (heq ▸ (y ⟨k2.val - d - 1, by omega⟩).2)
      · exfalso
        simp only [h11, h12, ↓reduceDIte] at heq
        exact Finset.disjoint_left.mp hXY_disj (x ⟨k2.val - 1, by omega⟩).2 (heq.symm ▸ (y ⟨k1.val - d - 1, by omega⟩).2)
      · simp only [h11, h12, ↓reduceDIte] at heq
        have hy := congrArg Fin.val (y.injective (Subtype.ext heq))
        dsimp only at hy; exact Fin.ext (by omega)
  let invRE : Fin n ≃ Fin n := Equiv.ofBijective invR (Finite.injective_iff_bijective.mp hinvR_inj)
  let rank : Fin n ≃ Fin n := invRE.symm
  have hrank_u0 : (rank u0).val = 0 := by
    have h1 : invRE ⟨0, by omega⟩ = u0 := by simp [invRE, invR]
    have h2 : rank u0 = ⟨0, by omega⟩ := by simpa [h1] using invRE.symm_apply_apply ⟨0, by omega⟩
    rw [h2]
  have hrank_x : ∀ i : Fin d, (rank (x i).1).val = i.val + 1 := by
    intro i
    have h1 : invRE ⟨i.val + 1, by omega⟩ = (x i).1 := by
      have hi1 : ¬ (i.val + 1 = 0) := by omega
      have hi2 : i.val + 1 ≤ d := by have := i.isLt; omega
      simp only [invRE, Equiv.ofBijective_apply, invR, hi1, hi2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    have h2 : rank (x i).1 = ⟨i.val + 1, by omega⟩ := by simpa [h1] using invRE.symm_apply_apply ⟨i.val + 1, by omega⟩
    rw [h2]
  have hrank_y : ∀ j : Fin d, (rank (y j).1).val = d + 1 + j.val := by
    intro j
    have h1 : invRE ⟨d + 1 + j.val, by omega⟩ = (y j).1 := by
      have hj1 : ¬ (d + 1 + j.val = 0) := by omega
      have hj2 : ¬ (d + 1 + j.val ≤ d) := by omega
      have hsub : (⟨d + 1 + j.val - d - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
      simp only [invRE, Equiv.ofBijective_apply, invR, hj1, hj2, ↓reduceDIte, hsub]
    have h2 : rank (y j).1 = ⟨d + 1 + j.val, by omega⟩ := by simpa [h1] using invRE.symm_apply_apply ⟨d + 1 + j.val, by omega⟩
    rw [h2]
  have hrow_xy : ∀ i : Fin d,
      Finset.univ.sum (fun j : Fin d => if (y j).1 ∈ A (x i).1 then (1 : ℤ) else 0) = (r i : ℤ) + 1 := by
    intro i
    have hcard_Y : ((A (x i).1) ∩ Y).card = Finset.univ.sum (fun j : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) := by
      rw [← Finset.card_filter]
      have himg : (Finset.univ.filter (fun j : Fin d => (y j).1 ∈ A (x i).1)).image (fun j => (y j).1) =
          (A (x i).1) ∩ Y := by
        ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨j, hjA, rfl⟩; exact ⟨hjA, (y j).2⟩
        · rintro ⟨hwA, hwY⟩
          refine ⟨y.symm ⟨w, hwY⟩, ?_, ?_⟩
          · have h1 : (y (y.symm ⟨w, hwY⟩)).1 = w := congrArg Subtype.val (y.apply_symm_apply ⟨w, hwY⟩)
            rwa [h1]
          · exact congrArg Subtype.val (y.apply_symm_apply ⟨w, hwY⟩)
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun a b h => y.injective (Subtype.ext h))
    have hu0_not : u0 ∉ A (x i).1 := by
      have hne : u0 ≠ (x i).1 := fun h => hu0_notX (h ▸ (x i).2)
      exact (hA_tour u0 (x i).1 hne).mp (x i).2
    have hpart_A : ((A (x i).1) ∩ X) ∪ ((A (x i).1) ∩ Y) = A (x i).1 := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        rcases hpart w with rfl | hX | hY
        · exact False.elim (hu0_not hw)
        · left; exact ⟨hw, hX⟩
        · right; exact ⟨hw, hY⟩
    have hdisj_A : Disjoint ((A (x i).1) ∩ X) ((A (x i).1) ∩ Y) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY_disj
    have hout_eq : ((A (x i).1) ∩ X).card = outDeg A X (x i).1 := by
      dsimp only [outDeg]; congr 1; ext w; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    have hio := tour_in_add_out A hA_irref hA_tour X (x i).1 (x i).2
    rw [hX_card] at hio
    have hsum_card : ((A (x i).1) ∩ X).card + ((A (x i).1) ∩ Y).card = d := by
      rw [← Finset.card_union_of_disjoint hdisj_A, hpart_A, hA_card]
    have hnat : Finset.univ.sum (fun j : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) = r i + 1 := by
      dsimp only [r]; omega
    have hcast : ((Finset.univ.sum (fun j : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) : Nat) : ℤ) =
        ((r i + 1 : Nat) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hcol_xy : ∀ j : Fin d,
      Finset.univ.sum (fun i : Fin d => if (y j).1 ∈ A (x i).1 then (1 : ℤ) else 0) = (d : ℤ) - (s j : ℤ) := by
    intro j
    have hcard_X : ((In (y j).1) ∩ X).card = Finset.univ.sum (fun i : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) := by
      rw [← Finset.card_filter]
      have himg : (Finset.univ.filter (fun i : Fin d => (y j).1 ∈ A (x i).1)).image (fun i => (x i).1) =
          (In (y j).1) ∩ X := by
        ext w; simp only [In, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨i, hiA, rfl⟩; exact ⟨hiA, (x i).2⟩
        · rintro ⟨hwIn, hwX⟩
          refine ⟨x.symm ⟨w, hwX⟩, ?_, ?_⟩
          · have h1 : (x (x.symm ⟨w, hwX⟩)).1 = w := congrArg Subtype.val (x.apply_symm_apply ⟨w, hwX⟩)
            rwa [h1]
          · exact congrArg Subtype.val (x.apply_symm_apply ⟨w, hwX⟩)
      rw [← himg]
      exact Finset.card_image_of_injective _ (fun a b h => x.injective (Subtype.ext h))
    have hu0_not : u0 ∉ In (y j).1 := by
      intro h
      have h1 : (y j).1 ∈ A u0 := (Finset.mem_filter.mp h).2
      exact Finset.disjoint_left.mp hXY_disj h1 (y j).2
    have hpart_In : ((In (y j).1) ∩ X) ∪ ((In (y j).1) ∩ Y) = In (y j).1 := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        rcases hpart w with rfl | hX | hY
        · exact False.elim (hu0_not hw)
        · left; exact ⟨hw, hX⟩
        · right; exact ⟨hw, hY⟩
    have hdisj_In : Disjoint ((In (y j).1) ∩ X) ((In (y j).1) ∩ Y) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY_disj
    have hin_Y : ((In (y j).1) ∩ Y).card = s j := by
      dsimp only [s, inDeg, In]; congr 1; ext w; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    have hsum_card : ((In (y j).1) ∩ X).card + ((In (y j).1) ∩ Y).card = d := by
      rw [← Finset.card_union_of_disjoint hdisj_In, hpart_In, hIn_card]
    have hcast : ((Finset.univ.sum (fun i : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) : Nat) : ℤ) + (s j : ℤ) =
        (d : ℤ) := by
      have : Finset.univ.sum (fun i : Fin d => if (y j).1 ∈ A (x i).1 then 1 else 0) + s j = d := by omega
      exact_mod_cast this
    push_cast at hcast
    linarith
  let wCross : Fin d → Fin d → Nat := fun i j =>
    if j.val ≤ i.val then (if (y j).1 ∉ A (x i).1 then 2 * (i.val - j.val) + 1 else 0)
    else (if (y j).1 ∈ A (x i).1 then 2 * (j.val - i.val) - 1 else 0)
  let WXY : Nat := Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => wCross i j))
  have hWXY_eq : WXY = 2 * WX + 2 * WY := by
    let Mij : Fin d → Fin d → ℤ := fun i j => if (y j).1 ∈ A (x i).1 then 1 else 0
    let Tij : Fin d → Fin d → ℤ := fun i j => if j.val ≤ i.val then 1 else 0
    have hterm : ∀ i j : Fin d, (wCross i j : ℤ) = (2 * (j.val : ℤ) - 2 * (i.val : ℤ) - 1) * (Mij i j - Tij i j) := by
      intro i j
      dsimp only [wCross, Mij, Tij]
      by_cases hji : j.val ≤ i.val
      · simp only [hji, ↓reduceIte]
        by_cases hmem : (y j).1 ∈ A (x i).1
        · simp [hmem]
        · simp only [hmem, not_false_eq_true, ↓reduceIte]
          push_cast; rw [Nat.cast_sub hji]; ring
      · simp only [hji, ↓reduceIte]
        have hij : i.val + 1 ≤ j.val := by omega
        by_cases hmem : (y j).1 ∈ A (x i).1
        · simp only [hmem, ↓reduceIte]
          have hsub1 : 1 ≤ 2 * (j.val - i.val) := by omega
          rw [Nat.cast_sub hsub1]; push_cast; rw [Nat.cast_sub (by omega : i.val ≤ j.val)]; ring
        · simp [hmem]
    have hTrow : ∀ i : Fin d, Finset.univ.sum (fun j : Fin d => Tij i j) = (i.val : ℤ) + 1 := by
      intro i
      dsimp only [Tij]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : (Finset.univ.filter (fun j : Fin d => j.val ≤ i.val)).card = i.val + 1 := by
        have himg : (Finset.univ.filter (fun j : Fin d => j.val ≤ i.val)).image Fin.val = Finset.range (i.val + 1) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨j, hj, hm⟩ => by omega, fun hm => ⟨⟨m, by have := i.isLt; omega⟩, by dsimp only; omega, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]; simp
      rw [hcard_le]; push_cast; ring
    have hTcol : ∀ j : Fin d, Finset.univ.sum (fun i : Fin d => Tij i j) = (d : ℤ) - (j.val : ℤ) := by
      intro j
      dsimp only [Tij]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_ge : (Finset.univ.filter (fun i : Fin d => j.val ≤ i.val)).card = d - j.val := by
        have hcomp_f : Finset.univ.filter (fun i : Fin d => j.val ≤ i.val) =
            Finset.univ \ Finset.univ.filter (fun i : Fin d => i.val < j.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
        have hlt_card : (Finset.univ.filter (fun i : Fin d => i.val < j.val)).card = j.val := by
          have himg : (Finset.univ.filter (fun i : Fin d => i.val < j.val)).image Fin.val = Finset.range j.val := by
            ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨i, hi, hm⟩ => by omega, fun hm => ⟨⟨m, by have := j.isLt; omega⟩, by dsimp only; omega, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg]; simp
        rw [hcomp_f, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hlt_card]
      rw [hcard_ge, Nat.cast_sub (le_of_lt j.isLt)]
    have hrow_diff : ∀ i : Fin d, Finset.univ.sum (fun j : Fin d => Mij i j - Tij i j) = (r i : ℤ) - (i.val : ℤ) := by
      intro i
      rw [Finset.sum_sub_distrib, hrow_xy i, hTrow i]; ring
    have hcol_diff : ∀ j : Fin d, Finset.univ.sum (fun i : Fin d => Mij i j - Tij i j) = (j.val : ℤ) - (s j : ℤ) := by
      intro j
      rw [Finset.sum_sub_distrib, hcol_xy j, hTcol j]; ring
    have hsum_ri_zero : Finset.univ.sum (fun i : Fin d => (r i : ℤ) - (i.val : ℤ)) = 0 := by
      have h1 : 2 * Finset.univ.sum r = d * (d - 1) := by
        have himg : (Finset.univ : Finset (Fin d)).image (fun i => (x i).1) = X := by
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (x i).2, fun hw => ⟨x.symm ⟨w, hw⟩, congrArg Subtype.val (x.apply_symm_apply ⟨w, hw⟩)⟩⟩
        have hsr : X.sum (inDeg A X) = Finset.univ.sum r := by
          let f := inDeg A X
          calc X.sum f = ((Finset.univ : Finset (Fin d)).image (fun i => (x i).1)).sum f :=
                congrArg (fun T => T.sum f) himg.symm
            _ = Finset.univ.sum r := Finset.sum_image (fun a _ b _ h => x.injective (Subtype.ext h))
        rw [← hsr]
        have := tour_two_mul_sum_inDeg A hA_irref hA_tour X
        rwa [hX_card] at this
      have h2 : 2 * Finset.univ.sum (fun i : Fin d => i.val) = d * (d - 1) := by
        have himg : (Finset.univ : Finset (Fin d)).image Fin.val = Finset.range d := by
          ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
        have hsi : Finset.univ.sum (fun i : Fin d => i.val) = (Finset.range d).sum id := by
          rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.val_injective h)]; rfl
        rw [hsi]
        exact two_mul_sum_range d
      rw [Finset.sum_sub_distrib]
      have hcast : ((Finset.univ.sum r : Nat) : ℤ) = ((Finset.univ.sum (fun i : Fin d => i.val) : Nat) : ℤ) := by
        exact_mod_cast (by omega : Finset.univ.sum r = Finset.univ.sum (fun i : Fin d => i.val))
      push_cast at hcast; linarith
    have hWXY_z : (WXY : ℤ) = 2 * (WX : ℤ) + 2 * (WY : ℤ) := by
      have hWXY_cast : (WXY : ℤ) = Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (wCross i j : ℤ))) := by
        dsimp only [WXY]; push_cast; rfl
      rw [hWXY_cast]
      have hsplit : ∀ i j : Fin d, (wCross i j : ℤ) =
          (2 * (j.val : ℤ)) * (Mij i j - Tij i j) - (2 * (i.val : ℤ)) * (Mij i j - Tij i j) - (Mij i j - Tij i j) := by
        intro i j; rw [hterm i j]; ring
      have hpart1 : Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (2 * (j.val : ℤ)) * (Mij i j - Tij i j))) =
          2 * (WY : ℤ) := by
        rw [Finset.sum_comm]
        have heach : ∀ j : Fin d, Finset.univ.sum (fun i : Fin d => (2 * (j.val : ℤ)) * (Mij i j - Tij i j)) =
            2 * ((j.val : ℤ) * ((j.val : ℤ) - (s j : ℤ))) := by
          intro j; rw [← Finset.mul_sum, hcol_diff j]; ring
        simp_rw [heach]
        rw [← Finset.mul_sum]
        dsimp only [WY]; rw [hWY_id]
      have hpart2 : Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (2 * (i.val : ℤ)) * (Mij i j - Tij i j))) =
          -(2 * (WX : ℤ)) := by
        have heach : ∀ i : Fin d, Finset.univ.sum (fun j : Fin d => (2 * (i.val : ℤ)) * (Mij i j - Tij i j)) =
            -(2 * ((i.val : ℤ) * ((i.val : ℤ) - (r i : ℤ)))) := by
          intro i; rw [← Finset.mul_sum, hrow_diff i]; ring
        simp_rw [heach]
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        dsimp only [WX]; rw [hWX_id]
      have hpart3 : Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => Mij i j - Tij i j)) = 0 := by
        simp_rw [hrow_diff]; exact hsum_ri_zero
      have houter : Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (wCross i j : ℤ))) =
          Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (2 * (j.val : ℤ)) * (Mij i j - Tij i j))) -
          Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => (2 * (i.val : ℤ)) * (Mij i j - Tij i j))) -
          Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d => Mij i j - Tij i j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => hsplit i j)
      rw [houter, hpart1, hpart2, hpart3]; ring
    exact_mod_cast hWXY_z
  let dist : Fin n → Fin n → Nat := fun u v => ((rank v).val + n - (rank u).val) % n
  let MissArcs : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d ∧ p.2 ∉ M false p.1)
  have hMiss_card : MissArcs.card = Finset.univ.sum (fun i : Fin n =>
      ((Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j ∧ dist i j ≤ d ∧ j ∉ M false i)).card) := by
    have hsig : MissArcs = (Finset.univ.sigma (fun i : Fin n =>
        Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ M false i))).image
        (fun p : (_ : Fin n) × Fin n => (p.1, p.2)) := by
      ext ⟨u, v⟩
      simp only [MissArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_sigma, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨⟨u, v⟩, h, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; exact h
    rw [hsig, Finset.card_image_of_injective _ (fun a b h => by
      cases a; cases b; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl),
      Finset.card_sigma _ _]
  have hdist_pos : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v ∧ dist u v < n := by
    intro u v huv
    have hne : (rank u).val ≠ (rank v).val := fun h => huv (rank.injective (Fin.ext h))
    have hu := (rank u).isLt
    have hv := (rank v).isLt
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    dsimp only [dist]
    by_cases hlt : (rank v).val < (rank u).val
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : (rank v).val + n - (rank u).val = ((rank v).val - (rank u).val) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hMiss_no_u0 : ∀ p ∈ MissArcs, p.1 ≠ u0 ∧ p.2 ≠ u0 := by
    rintro ⟨u, v⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨huv, hle, hnotM⟩
    dsimp only at huv hle hnotM
    constructor
    · intro hu0; subst hu0
      have hdv : dist u v = (rank v).val := by
        dsimp only [dist]; rw [hrank_u0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (rank v).isLt]
      rcases hpart v with rfl | hvX | hvY
      · exact huv rfl
      · exact hnotM (Finset.mem_of_mem_erase hvX)
      · have hvy : (y (y.symm ⟨v, hvY⟩)).1 = v := congrArg Subtype.val (y.apply_symm_apply ⟨v, hvY⟩)
        have hry := hrank_y (y.symm ⟨v, hvY⟩)
        rw [hvy] at hry; omega
    · intro hv0; subst hv0
      have hdu : dist u v = n - (rank u).val := by
        dsimp only [dist]; rw [hrank_u0, zero_add, Nat.mod_eq_of_lt (by
          have hne : (rank u).val ≠ 0 := fun h => huv (rank.injective (Fin.ext (by rw [hrank_u0, h])))
          omega)]
      rcases hpart u with rfl | huX | huY
      · exact huv rfl
      · have hux : (x (x.symm ⟨u, huX⟩)).1 = u := congrArg Subtype.val (x.apply_symm_apply ⟨u, huX⟩)
        have hrx := hrank_x (x.symm ⟨u, huX⟩)
        rw [hux] at hrx
        have := (x.symm ⟨u, huX⟩).isLt
        omega
      · exact hnotM (Finset.mem_of_mem_erase (Finset.mem_filter.mp huY).2)
  let wt : Fin n × Fin n → Nat := fun p =>
    if ((rank p.1).val ≤ d ↔ (rank p.2).val ≤ d) then 2 * dist p.1 p.2
    else 2 * (d - dist p.1 p.2) + 1
  have hwt_pos : ∀ p ∈ MissArcs, 1 ≤ wt p := by
    intro p hp
    have hne := (Finset.mem_filter.mp hp).2.1
    have h1 := (hdist_pos p.1 p.2 hne).1
    dsimp only [wt]
    split_ifs <;> omega
  have hwt_buck : ∀ k : Nat, 1 ≤ k → (MissArcs.filter (fun p => wt p = k)).card ≤ 2 * d := by
    intro k hk
    have hinj : Set.InjOn Prod.fst ((MissArcs.filter (fun p => wt p = k)) : Set (Fin n × Fin n)) := by
      rintro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hu_eq
      dsimp only at hu_eq; subst hu_eq
      have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      have hle1 : dist u1 v1 ≤ d := (Finset.mem_filter.mp hm1.1).2.2.1
      have hle2 : dist u1 v2 ≤ d := (Finset.mem_filter.mp hm2.1).2.2.1
      have hwt1 := hm1.2
      have hwt2 := hm2.2
      have hd_eq : dist u1 v1 = dist u1 v2 := by
        dsimp only [wt] at hwt1 hwt2
        split_ifs at hwt1 hwt2 <;> omega
      have hv_eq : (rank v1).val = (rank v2).val := by
        have hmod1 : ((rank u1).val + dist u1 v1) % n = (rank v1).val := by
          dsimp only [dist]; rw [Nat.add_mod_mod]
          have hu := (rank u1).isLt; have hv := (rank v1).isLt
          have : (rank u1).val + ((rank v1).val + n - (rank u1).val) = (rank v1).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        have hmod2 : ((rank u1).val + dist u1 v2) % n = (rank v2).val := by
          dsimp only [dist]; rw [Nat.add_mod_mod]
          have hu := (rank u1).isLt; have hv := (rank v2).isLt
          have : (rank u1).val + ((rank v2).val + n - (rank u1).val) = (rank v2).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        rw [← hmod1, ← hmod2, hd_eq]
      exact Prod.ext rfl (rank.injective (Fin.ext hv_eq))
    have hsub : (MissArcs.filter (fun p => wt p = k)).image Prod.fst ⊆ Finset.univ.erase u0 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      exact Finset.mem_erase.mpr ⟨(hMiss_no_u0 p (Finset.mem_filter.mp hp).1).1, Finset.mem_univ _⟩
    rw [← Finset.card_image_of_injOn hinj]
    calc ((MissArcs.filter (fun p => wt p = k)).image Prod.fst).card
        ≤ (Finset.univ.erase u0).card := Finset.card_le_card hsub
      _ = 2 * d := by rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, Fintype.card_fin]; omega
  let S_XX := MissArcs.filter (fun p => p.1 ∈ X ∧ p.2 ∈ X)
  let S_YY := MissArcs.filter (fun p => p.1 ∈ Y ∧ p.2 ∈ Y)
  let S_XY := MissArcs.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y)
  let S_YX := MissArcs.filter (fun p => p.1 ∈ Y ∧ p.2 ∈ X)
  have hpart4 : MissArcs = (S_XX ∪ S_YY) ∪ (S_XY ∪ S_YX) := by
    ext ⟨u, v⟩
    simp only [S_XX, S_YY, S_XY, S_YX, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hno := hMiss_no_u0 (u, v) h
      rcases hpart u with hu0 | huX | huY
      · exact False.elim (hno.1 hu0)
      · rcases hpart v with hv0 | hvX | hvY
        · exact False.elim (hno.2 hv0)
        · left; left; exact ⟨h, huX, hvX⟩
        · right; left; exact ⟨h, huX, hvY⟩
      · rcases hpart v with hv0 | hvX | hvY
        · exact False.elim (hno.2 hv0)
        · right; right; exact ⟨h, huY, hvX⟩
        · left; right; exact ⟨h, huY, hvY⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
  have hd_XX_YY : Disjoint S_XX S_YY := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hXY_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd_XY_YX : Disjoint S_XY S_YX := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact Finset.disjoint_left.mp hXY_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd_same_opp : Disjoint (S_XX ∪ S_YY) (S_XY ∪ S_YX) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_XX, S_YY, S_XY, S_YX, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h1a, h1b⟩ | ⟨_, h1a, h1b⟩ <;> rcases h2 with ⟨_, h2a, h2b⟩ | ⟨_, h2a, h2b⟩
    · exact Finset.disjoint_left.mp hXY_disj h1b h2b
    · exact Finset.disjoint_left.mp hXY_disj h1a h2a
    · exact Finset.disjoint_left.mp hXY_disj h2a h1a
    · exact Finset.disjoint_left.mp hXY_disj h2b h1b
  have hSXX_sum : S_XX.card ≤ WX ∧ S_XX.sum wt = 2 * WX := by
    let P_XX := (Pairs d).filter (fun p => (x p.1).1 ∈ A (x p.2).1)
    have hbij_XX : P_XX.image (fun p => ((x p.1).1, (x p.2).1)) = S_XX := by
      ext ⟨u, v⟩
      simp only [P_XX, S_XX, MissArcs, Finset.mem_image, Finset.mem_filter, mem_pairs,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hij, hback⟩, rfl, rfl⟩
        have hne : (x i).1 ≠ (x j).1 := fun h => ne_of_lt hij (x.injective (Subtype.ext h))
        have hd_val : dist (x i).1 (x j).1 = j.val - i.val := by
          dsimp only [dist]; rw [hrank_x i, hrank_x j]
          have : j.val + 1 + n - (i.val + 1) = (j.val - i.val) + n := by have := j.isLt; have : i.val < j.val := hij; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        have hnotM : (x j).1 ∉ M false (x i).1 := by
          intro hM
          exact (hA_tour (x j).1 (x i).1 hne.symm).mp hback (Finset.mem_erase.mpr ⟨hne.symm, hM⟩)
        exact ⟨⟨hne, by rw [hd_val]; have := j.isLt; omega, hnotM⟩, (x i).2, (x j).2⟩
      · rintro ⟨⟨huv, hle, hnotM⟩, huX, hvX⟩
        let i := x.symm ⟨u, huX⟩
        let j := x.symm ⟨v, hvX⟩
        have hxi : (x i).1 = u := congrArg Subtype.val (x.apply_symm_apply ⟨u, huX⟩)
        have hxj : (x j).1 = v := congrArg Subtype.val (x.apply_symm_apply ⟨v, hvX⟩)
        have hri : (rank u).val = i.val + 1 := by rw [← hxi]; exact hrank_x i
        have hrj : (rank v).val = j.val + 1 := by rw [← hxj]; exact hrank_x j
        have hij : i < j := by
          have hi := i.isLt; have hj := j.isLt
          have hne : i.val ≠ j.val := fun h => huv (by rw [← hxi, ← hxj, Fin.ext h])
          by_contra hnot
          have hgt : j.val < i.val := by omega
          have hd_val : dist u v = n - (i.val - j.val) := by
            dsimp only [dist]; rw [hri, hrj]
            have : j.val + 1 + n - (i.val + 1) = n - (i.val - j.val) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        have hback : u ∈ A v := by
          have hnotA : v ∉ A u := fun h => hnotM (Finset.mem_of_mem_erase h)
          exact (hA_tour v u huv.symm).mpr hnotA
        exact ⟨(i, j), ⟨hij, by rwa [hxi, hxj]⟩, hxi, hxj⟩
    have hinj_x : Function.Injective (fun p : Fin d × Fin d => ((x p.1).1, (x p.2).1)) := by
      intro p1 p2 h
      exact Prod.ext (x.injective (Subtype.ext (Prod.mk.inj h).1)) (x.injective (Subtype.ext (Prod.mk.inj h).2))
    have hWX_eq : WX = P_XX.sum (fun p => p.2.val - p.1.val) := by
      dsimp only [WX, P_XX]; rw [Finset.sum_filter]
    constructor
    · rw [← hbij_XX, Finset.card_image_of_injective _ hinj_x, hWX_eq]
      calc P_XX.card = P_XX.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ P_XX.sum (fun p => p.2.val - p.1.val) := Finset.sum_le_sum (fun p hp => by
            have hlt : p.1.val < p.2.val := (mem_pairs p).mp (Finset.mem_filter.mp hp).1; omega)
    · rw [← hbij_XX, Finset.sum_image (fun a _ b _ h => hinj_x h), hWX_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hlt : p.1.val < p.2.val := (mem_pairs p).mp (Finset.mem_filter.mp hp).1
      dsimp only [wt, dist]
      rw [hrank_x p.1, hrank_x p.2]
      have h1 : p.1.val + 1 ≤ d := by have := p.1.isLt; omega
      have h2 : p.2.val + 1 ≤ d := by have := p.2.isLt; omega
      simp only [h1, h2, iff_self, ↓reduceIte]
      have hmod : (p.2.val + 1 + n - (p.1.val + 1)) % n = p.2.val - p.1.val := by
        have : p.2.val + 1 + n - (p.1.val + 1) = (p.2.val - p.1.val) + n := by have := p.2.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := p.2.isLt; omega)]
      rw [hmod]
  have hSYY_sum : S_YY.card ≤ WY ∧ S_YY.sum wt = 2 * WY := by
    let P_YY := (Pairs d).filter (fun p => (y p.1).1 ∈ A (y p.2).1)
    have hbij_YY : P_YY.image (fun p => ((y p.1).1, (y p.2).1)) = S_YY := by
      ext ⟨u, v⟩
      simp only [P_YY, S_YY, MissArcs, Finset.mem_image, Finset.mem_filter, mem_pairs,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hij, hback⟩, rfl, rfl⟩
        have hne : (y i).1 ≠ (y j).1 := fun h => ne_of_lt hij (y.injective (Subtype.ext h))
        have hd_val : dist (y i).1 (y j).1 = j.val - i.val := by
          dsimp only [dist]; rw [hrank_y i, hrank_y j]
          have : d + 1 + j.val + n - (d + 1 + i.val) = (j.val - i.val) + n := by have := j.isLt; have : i.val < j.val := hij; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        have hnotM : (y j).1 ∉ M false (y i).1 := by
          intro hM
          exact (hA_tour (y j).1 (y i).1 hne.symm).mp hback (Finset.mem_erase.mpr ⟨hne.symm, hM⟩)
        exact ⟨⟨hne, by rw [hd_val]; have := j.isLt; omega, hnotM⟩, (y i).2, (y j).2⟩
      · rintro ⟨⟨huv, hle, hnotM⟩, huY, hvY⟩
        let i := y.symm ⟨u, huY⟩
        let j := y.symm ⟨v, hvY⟩
        have hyi : (y i).1 = u := congrArg Subtype.val (y.apply_symm_apply ⟨u, huY⟩)
        have hyj : (y j).1 = v := congrArg Subtype.val (y.apply_symm_apply ⟨v, hvY⟩)
        have hri : (rank u).val = d + 1 + i.val := by rw [← hyi]; exact hrank_y i
        have hrj : (rank v).val = d + 1 + j.val := by rw [← hyj]; exact hrank_y j
        have hij : i < j := by
          have hi := i.isLt; have hj := j.isLt
          have hne : i.val ≠ j.val := fun h => huv (by rw [← hyi, ← hyj, Fin.ext h])
          by_contra hnot
          have hgt : j.val < i.val := by omega
          have hd_val : dist u v = n - (i.val - j.val) := by
            dsimp only [dist]; rw [hri, hrj]
            have : d + 1 + j.val + n - (d + 1 + i.val) = n - (i.val - j.val) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        have hback : u ∈ A v := by
          have hnotA : v ∉ A u := fun h => hnotM (Finset.mem_of_mem_erase h)
          exact (hA_tour v u huv.symm).mpr hnotA
        exact ⟨(i, j), ⟨hij, by rwa [hyi, hyj]⟩, hyi, hyj⟩
    have hinj_y : Function.Injective (fun p : Fin d × Fin d => ((y p.1).1, (y p.2).1)) := by
      intro p1 p2 h
      exact Prod.ext (y.injective (Subtype.ext (Prod.mk.inj h).1)) (y.injective (Subtype.ext (Prod.mk.inj h).2))
    have hWY_eq : WY = P_YY.sum (fun p => p.2.val - p.1.val) := by
      dsimp only [WY, P_YY]; rw [Finset.sum_filter]
    constructor
    · rw [← hbij_YY, Finset.card_image_of_injective _ hinj_y, hWY_eq]
      calc P_YY.card = P_YY.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ P_YY.sum (fun p => p.2.val - p.1.val) := Finset.sum_le_sum (fun p hp => by
            have hlt : p.1.val < p.2.val := (mem_pairs p).mp (Finset.mem_filter.mp hp).1; omega)
    · rw [← hbij_YY, Finset.sum_image (fun a _ b _ h => hinj_y h), hWY_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hlt : p.1.val < p.2.val := (mem_pairs p).mp (Finset.mem_filter.mp hp).1
      dsimp only [wt, dist]
      rw [hrank_y p.1, hrank_y p.2]
      have h1 : ¬ (d + 1 + p.1.val ≤ d) := by omega
      have h2 : ¬ (d + 1 + p.2.val ≤ d) := by omega
      simp only [h1, h2, iff_self, ↓reduceIte]
      have hmod : (d + 1 + p.2.val + n - (d + 1 + p.1.val)) % n = p.2.val - p.1.val := by
        have : d + 1 + p.2.val + n - (d + 1 + p.1.val) = (p.2.val - p.1.val) + n := by have := p.2.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := p.2.isLt; omega)]
      rw [hmod]
  have hSXY_YX_sum : (S_XY ∪ S_YX).sum wt = WXY := by
    rw [Finset.sum_union hd_XY_YX]
    let Q_XY := ((Finset.univ : Finset (Fin d)) ×ˢ Finset.univ).filter (fun p => p.2.val ≤ p.1.val ∧ (y p.2).1 ∉ A (x p.1).1)
    let Q_YX := ((Finset.univ : Finset (Fin d)) ×ˢ Finset.univ).filter (fun p => ¬ (p.2.val ≤ p.1.val) ∧ (y p.2).1 ∈ A (x p.1).1)
    have hbij_XY : Q_XY.image (fun p => ((x p.1).1, (y p.2).1)) = S_XY := by
      ext ⟨u, v⟩
      simp only [Q_XY, S_XY, MissArcs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hji, hnotA⟩, rfl, rfl⟩
        dsimp only at hji hnotA
        have hne : (x i).1 ≠ (y j).1 := fun h => Finset.disjoint_left.mp hXY_disj (x i).2 (h ▸ (y j).2)
        have hd_val : dist (x i).1 (y j).1 = d + j.val - i.val := by
          dsimp only [dist]; rw [hrank_x i, hrank_y j]
          have : d + 1 + j.val + n - (i.val + 1) = (d + j.val - i.val) + n := by have := i.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        have hnotM : (y j).1 ∉ M false (x i).1 := fun h => hnotA (Finset.mem_erase.mpr ⟨hne.symm, h⟩)
        exact ⟨⟨hne, by rw [hd_val]; omega, hnotM⟩, (x i).2, (y j).2⟩
      · rintro ⟨⟨huv, hle, hnotM⟩, huX, hvY⟩
        let i := x.symm ⟨u, huX⟩
        let j := y.symm ⟨v, hvY⟩
        have hxi : (x i).1 = u := congrArg Subtype.val (x.apply_symm_apply ⟨u, huX⟩)
        have hyj : (y j).1 = v := congrArg Subtype.val (y.apply_symm_apply ⟨v, hvY⟩)
        have hri : (rank u).val = i.val + 1 := by rw [← hxi]; exact hrank_x i
        have hrj : (rank v).val = d + 1 + j.val := by rw [← hyj]; exact hrank_y j
        have hd_val : dist u v = d + j.val - i.val := by
          dsimp only [dist]; rw [hri, hrj]
          have hi := i.isLt; have hj := j.isLt
          have : d + 1 + j.val + n - (i.val + 1) = (d + j.val - i.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hji : j.val ≤ i.val := by omega
        have hnotA : (y j).1 ∉ A (x i).1 := fun h => hnotM (by rw [← hxi, ← hyj]; exact Finset.mem_of_mem_erase h)
        exact ⟨(i, j), ⟨hji, hnotA⟩, hxi, hyj⟩
    have hbij_YX : Q_YX.image (fun p => ((y p.2).1, (x p.1).1)) = S_YX := by
      ext ⟨u, v⟩
      simp only [Q_YX, S_YX, MissArcs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hji, hmemA⟩, rfl, rfl⟩
        dsimp only at hji hmemA
        have hne : (y j).1 ≠ (x i).1 := fun h => Finset.disjoint_left.mp hXY_disj (x i).2 (h ▸ (y j).2)
        have hd_val : dist (y j).1 (x i).1 = d + 1 + i.val - j.val := by
          dsimp only [dist]; rw [hrank_y j, hrank_x i]
          have hi := i.isLt; have hj := j.isLt
          have : i.val + 1 + n - (d + 1 + j.val) = d + 1 + i.val - j.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hnotM : (x i).1 ∉ M false (y j).1 := by
          intro hM
          exact (hA_tour (x i).1 (y j).1 hne.symm).mp hmemA (Finset.mem_erase.mpr ⟨hne.symm, hM⟩)
        exact ⟨⟨hne, by rw [hd_val]; omega, hnotM⟩, (y j).2, (x i).2⟩
      · rintro ⟨⟨huv, hle, hnotM⟩, huY, hvX⟩
        let i := x.symm ⟨v, hvX⟩
        let j := y.symm ⟨u, huY⟩
        have hxi : (x i).1 = v := congrArg Subtype.val (x.apply_symm_apply ⟨v, hvX⟩)
        have hyj : (y j).1 = u := congrArg Subtype.val (y.apply_symm_apply ⟨u, huY⟩)
        have hru : (rank u).val = d + 1 + j.val := by rw [← hyj]; exact hrank_y j
        have hrv : (rank v).val = i.val + 1 := by rw [← hxi]; exact hrank_x i
        have hd_val : dist u v = d + 1 + i.val - j.val := by
          dsimp only [dist]; rw [hru, hrv]
          have hi := i.isLt; have hj := j.isLt
          have : i.val + 1 + n - (d + 1 + j.val) = d + 1 + i.val - j.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hji : ¬ (j.val ≤ i.val) := by omega
        have hmemA : (y j).1 ∈ A (x i).1 := by
          have hnotA : v ∉ A u := fun h => hnotM (Finset.mem_of_mem_erase h)
          rw [hxi, hyj]
          exact (hA_tour v u huv.symm).mpr hnotA
        exact ⟨(i, j), ⟨hji, hmemA⟩, hyj, hxi⟩
    have hinj1 : Function.Injective (fun p : Fin d × Fin d => ((x p.1).1, (y p.2).1)) := by
      intro p1 p2 h; exact Prod.ext (x.injective (Subtype.ext (Prod.mk.inj h).1)) (y.injective (Subtype.ext (Prod.mk.inj h).2))
    have hinj2 : Function.Injective (fun p : Fin d × Fin d => ((y p.2).1, (x p.1).1)) := by
      intro p1 p2 h; exact Prod.ext (x.injective (Subtype.ext (Prod.mk.inj h).2)) (y.injective (Subtype.ext (Prod.mk.inj h).1))
    have hsum1 : S_XY.sum wt = Q_XY.sum (fun p => wCross p.1 p.2) := by
      rw [← hbij_XY, Finset.sum_image (fun a _ b _ h => hinj1 h)]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rcases (Finset.mem_filter.mp hp).2 with ⟨hji, hnotA⟩
      dsimp only [wt, dist, wCross]
      rw [hrank_x p.1, hrank_y p.2]
      have h1 : p.1.val + 1 ≤ d := by have := p.1.isLt; omega
      have h2 : ¬ (d + 1 + p.2.val ≤ d) := by omega
      simp only [h1, h2, true_iff, ↓reduceIte, hji, hnotA, not_false_eq_true]
      have hmod : (d + 1 + p.2.val + n - (p.1.val + 1)) % n = d + p.2.val - p.1.val := by
        have : d + 1 + p.2.val + n - (p.1.val + 1) = (d + p.2.val - p.1.val) + n := by have := p.1.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := p.1.isLt; omega)]
      rw [hmod]; omega
    have hsum2 : S_YX.sum wt = Q_YX.sum (fun p => wCross p.1 p.2) := by
      rw [← hbij_YX, Finset.sum_image (fun a _ b _ h => hinj2 h)]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rcases (Finset.mem_filter.mp hp).2 with ⟨hji, hmemA⟩
      dsimp only [wt, dist, wCross]
      rw [hrank_y p.2, hrank_x p.1]
      have h1 : ¬ (d + 1 + p.2.val ≤ d) := by omega
      have h2 : p.1.val + 1 ≤ d := by have := p.1.isLt; omega
      simp only [h1, h2, false_iff, not_true_eq_false, ↓reduceIte, hji, hmemA]
      have hmod : (p.1.val + 1 + n - (d + 1 + p.2.val)) % n = d + 1 + p.1.val - p.2.val := by
        have hi := p.1.isLt; have hj := p.2.isLt
        have : p.1.val + 1 + n - (d + 1 + p.2.val) = d + 1 + p.1.val - p.2.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    rw [hsum1, hsum2]
    have hdisjQ : Disjoint Q_XY Q_YX := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    rw [← Finset.sum_union hdisjQ]
    dsimp only [WXY]
    rw [← Finset.sum_product']
    refine Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)
    simp only [Q_XY, Q_YX, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    dsimp only [wCross]
    by_cases hji : p.2.val ≤ p.1.val
    · by_cases hmem : (y p.2).1 ∈ A (x p.1).1
      · simp [hji, hmem]
      · exact False.elim (hp (Or.inl ⟨hji, hmem⟩))
    · by_cases hmem : (y p.2).1 ∈ A (x p.1).1
      · exact False.elim (hp (Or.inr ⟨hji, hmem⟩))
      · simp [hji, hmem]
  have hwt_total : MissArcs.sum wt = 4 * WX + 4 * WY := by
    rw [hpart4, Finset.sum_union hd_same_opp, Finset.sum_union hd_XX_YY,
      hSXX_sum.2, hSYY_sum.2, hSXY_YX_sum, hWXY_eq]
    ring
  have hcard_le_3W : MissArcs.card ≤ 3 * (WX + WY) := by
    have hopp_le : (S_XY ∪ S_YX).card ≤ WXY := by
      rw [← hSXY_YX_sum]
      calc (S_XY ∪ S_YX).card = (S_XY ∪ S_YX).sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ (S_XY ∪ S_YX).sum wt := Finset.sum_le_sum (fun p hp => hwt_pos p (by
            rw [hpart4]; exact Finset.mem_union_right _ hp))
    have hsplit_c : MissArcs.card = S_XX.card + S_YY.card + (S_XY ∪ S_YX).card := by
      rw [hpart4, Finset.card_union_of_disjoint hd_same_opp, Finset.card_union_of_disjoint hd_XX_YY]
    have := hSXX_sum.1
    have := hSYY_sum.1
    omega
  have hquad := bucket_weight_bound (2 * d) (by omega) (MissArcs.sum wt) MissArcs wt rfl hwt_pos hwt_buck
  refine ⟨rank, ?_, ?_⟩
  · rw [← hMiss_card]
    have ha_le : MissArcs.card ≤ 6 * ((c3 A X).card + (c3 A Y).card) := by
      have : WX ≤ 2 * (c3 A X).card := hWX_le
      have : WY ≤ 2 * (c3 A Y).card := hWY_le
      omega
    calc n * MissArcs.card ≤ n * (6 * ((c3 A X).card + (c3 A Y).card)) := Nat.mul_le_mul_left n ha_le
      _ = 6 * (n * ((c3 A X).card + (c3 A Y).card)) := by ring
      _ ≤ 6 * e := Nat.mul_le_mul_left 6 hu0_bound
  · rw [← hMiss_card]
    have hsum_le : MissArcs.sum wt ≤ 8 * ((c3 A X).card + (c3 A Y).card) := by
      have : WX ≤ 2 * (c3 A X).card := hWX_le
      have : WY ≤ 2 * (c3 A Y).card := hWY_le
      omega
    have hq1 : MissArcs.card * (MissArcs.card + 1) ≤ 32 * d * ((c3 A X).card + (c3 A Y).card) := by
      calc MissArcs.card * (MissArcs.card + 1)
          ≤ 2 * (2 * d) * MissArcs.sum wt := hquad
        _ ≤ 2 * (2 * d) * (8 * ((c3 A X).card + (c3 A Y).card)) := Nat.mul_le_mul_left _ hsum_le
        _ = 32 * d * ((c3 A X).card + (c3 A Y).card) := by ring
    calc n * MissArcs.card * (MissArcs.card + 1)
        = n * (MissArcs.card * (MissArcs.card + 1)) := by ring
      _ ≤ n * (32 * d * ((c3 A X).card + (c3 A Y).card)) := Nat.mul_le_mul_left n hq1
      _ = 32 * d * (n * ((c3 A X).card + (c3 A Y).card)) := by ring
      _ ≤ 32 * d * e := Nat.mul_le_mul_left (32 * d) hu0_bound

private lemma defines_backward_pins {n h d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) (hM_eq : M false = M true)
    (rank : Fin n ≃ Fin n) :
    let a := Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
      i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
    ∃ P : Fin n → Finset (Fin n),
      ((∀ i, P i ⊆ M false i) ∧ ∀ B, Valid n h d B → B false = B true → (∀ i, P i ⊆ B false i) → B = M) ∧
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) ≤ (d + 1).choose 2 + a := by
  classical
  rcases valid_regular hn hV with ⟨_, hM_card, hM_comp, _⟩
  have hM_self : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  let P : Fin n → Finset (Fin n) := fun i =>
    insert i ((M false i).filter (fun j => (rank j).val < (rank i).val))
  have hP_sub : ∀ i, P i ⊆ M false i := by
    intro i j hj
    simp only [P, Finset.mem_insert, Finset.mem_filter] at hj
    rcases hj with rfl | ⟨hM, _⟩
    · exact hM_self false j
    · exact hM
  have hP_er : ∀ i, (P i).erase i = (M false i).filter (fun j => (rank j).val < (rank i).val) := by
    intro i
    ext j
    simp only [P, Finset.mem_erase, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hne, rfl | ⟨hM, hlt⟩⟩
      · exact False.elim (hne rfl)
      · exact ⟨hM, hlt⟩
    · rintro ⟨hM, hlt⟩
      exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, Or.inr ⟨hM, hlt⟩⟩
  have huniq : ∀ B, Valid n h d B → B false = B true → (∀ i, P i ⊆ B false i) → B = M := by
    intro B hVB hB_eq hP_B
    rcases valid_regular hn hVB with ⟨_, hB_card, hB_comp, _⟩
    have hB_self : ∀ b i, i ∈ B b i := fun b i => (hVB.1 b i).1
    by_contra hne_BM
    have hex_u : ∃ u : Fin n, B false u ≠ M false u := by
      by_contra hall
      push Not at hall
      apply hne_BM
      funext b u
      cases b
      · exact hall u
      · rw [← hB_eq, ← hM_eq]; exact hall u
    rcases hex_u with ⟨u1, hu1_ne⟩
    have hdiff_ne : (M false u1 \ B false u1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have heq : M false u1 = B false u1 :=
        Finset.eq_of_subset_of_card_le hempty (by rw [hM_card, hB_card])
      exact hu1_ne heq.symm
    let S : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.2 ∈ M false p.1 ∧ p.2 ∉ B false p.1)
    have hS_ne : S.Nonempty := by
      rcases hdiff_ne with ⟨v1, hv1⟩
      rcases Finset.mem_sdiff.mp hv1 with ⟨h1, h2⟩
      exact ⟨(u1, v1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1, h2⟩⟩
    have hS_lt : ∀ p ∈ S, (rank p.1).val < (rank p.2).val := by
      rintro ⟨u, v⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hvM, hvnotB⟩
      dsimp only at hvM hvnotB ⊢
      have huv : u ≠ v := fun h => hvnotB (h ▸ hB_self false u)
      have hne_r : (rank u).val ≠ (rank v).val := fun h => huv (rank.injective (Fin.ext h))
      by_contra hnot
      have hlt : (rank v).val < (rank u).val := by omega
      have hvP : v ∈ P u := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvM, hlt⟩)
      exact hvnotB (hP_B u hvP)
    let U : Finset (Fin n) := S.image Prod.fst
    have hU_ne : U.Nonempty := hS_ne.image Prod.fst
    rcases Finset.exists_min_image U (fun u => (rank u).val) hU_ne with ⟨u0, hu0U, hmin⟩
    rcases Finset.mem_image.mp hu0U with ⟨⟨u0', v0⟩, hp0, heq0⟩
    dsimp only at heq0; subst heq0
    have hm0_pos : 1 ≤ (M false u0' \ B false u0').card := by
      have h1 := (Finset.mem_filter.mp hp0).2
      exact Finset.card_pos.mpr ⟨v0, Finset.mem_sdiff.mpr h1⟩
    have hb0_pos : 1 ≤ (B false u0' \ M false u0').card := by
      have heq := card_sdiff_eq_of_card_eq ((hM_card false u0').trans (hB_card false u0').symm)
      omega
    rcases Finset.card_pos.mp hb0_pos with ⟨w, hw⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwnotM⟩
    have hwu : w ≠ u0' := fun h => hwnotM (h ▸ hM_self false u0')
    have hu_inMw : u0' ∈ M false w := by
      have hc := hM_comp u0' w hwu.symm
      rw [← hM_eq] at hc
      by_contra hnot; exact hwnotM (hc.mpr hnot)
    have hu_notBw : u0' ∉ B false w := by
      have hc := hB_comp u0' w hwu.symm
      rw [← hB_eq] at hc
      exact hc.mp hwB
    have hwu_S : (w, u0') ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hu_inMw, hu_notBw⟩
    have hw_U : w ∈ U := Finset.mem_image.mpr ⟨(w, u0'), hwu_S, rfl⟩
    have hle := hmin w hw_U
    have hlt : (rank w).val < (rank u0').val := hS_lt (w, u0') hwu_S
    omega
  have hcost : Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) ≤ (d + 1).choose 2 +
      Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card) := by
    let Long : Fin n → Finset (Fin n) := fun i =>
      ((P i).erase i).filter (fun j => d + 1 ≤ (rank i).val - (rank j).val)
    let Short : Fin n → Finset (Fin n) := fun i =>
      ((P i).erase i).filter (fun j => (rank i).val - (rank j).val ≤ d)
    have hsplit : ∀ i : Fin n, ((P i).erase i).card = (Long i).card + (Short i).card := by
      intro i
      have hunion : Long i ∪ Short i = (P i).erase i := by
        ext j; simp only [Long, Short, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hj
          by_cases h : d + 1 ≤ (rank i).val - (rank j).val
          · left; exact ⟨hj, h⟩
          · right; exact ⟨hj, by omega⟩
      have hdisj : Disjoint (Long i) (Short i) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2; omega
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hLong_le : Finset.univ.sum (fun i : Fin n => (Long i).card) ≤ (d + 1).choose 2 := by
      let LP := Finset.univ.sigma Long
      have hLP : LP.card = Finset.univ.sum (fun i : Fin n => (Long i).card) := Finset.card_sigma _ _
      rw [← hLP, ← card_pairs (d + 1)]
      let φ : (_ : Fin n) × Fin n → Fin (d + 1) × Fin (d + 1) := fun p =>
        if h : (rank p.2).val < d + 1 ∧ (rank p.1).val - d < d + 1 then
          (⟨(rank p.2).val, h.1⟩, ⟨(rank p.1).val - d, h.2⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)
      have hsub : LP.image φ ⊆ Pairs (d + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hp, rfl⟩
        have hjL : j ∈ Long i := (Finset.mem_sigma.mp hp).2
        have hjP : j ∈ (P i).erase i := (Finset.mem_filter.mp hjL).1
        have hgap : d + 1 ≤ (rank i).val - (rank j).val := (Finset.mem_filter.mp hjL).2
        rw [hP_er i] at hjP
        have hlt : (rank j).val < (rank i).val := (Finset.mem_filter.mp hjP).2
        have hi := (rank i).isLt
        have hcond : (rank j).val < d + 1 ∧ (rank i).val - d < d + 1 := by omega
        simp only [φ, hcond, and_self, ↓reduceDIte, mem_pairs]
        change (rank j).val < (rank i).val - d
        omega
      have hinj : Set.InjOn φ (LP : Set ((_ : Fin n) × Fin n)) := by
        rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
        have hj1L : j1 ∈ Long i1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp h1)).2
        have hj2L : j2 ∈ Long i2 := (Finset.mem_sigma.mp (Finset.mem_coe.mp h2)).2
        have hgap1 : d + 1 ≤ (rank i1).val - (rank j1).val := (Finset.mem_filter.mp hj1L).2
        have hgap2 : d + 1 ≤ (rank i2).val - (rank j2).val := (Finset.mem_filter.mp hj2L).2
        have hj1P : j1 ∈ (P i1).erase i1 := (Finset.mem_filter.mp hj1L).1
        have hj2P : j2 ∈ (P i2).erase i2 := (Finset.mem_filter.mp hj2L).1
        rw [hP_er i1] at hj1P; rw [hP_er i2] at hj2P
        have hlt1 : (rank j1).val < (rank i1).val := (Finset.mem_filter.mp hj1P).2
        have hlt2 : (rank j2).val < (rank i2).val := (Finset.mem_filter.mp hj2P).2
        have hi1 := (rank i1).isLt; have hi2 := (rank i2).isLt
        have hc1 : (rank j1).val < d + 1 ∧ (rank i1).val - d < d + 1 := by omega
        have hc2 : (rank j2).val < d + 1 ∧ (rank i2).val - d < d + 1 := by omega
        simp only [φ, hc1, hc2, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
        have hj_eq : j1 = j2 := rank.injective (Fin.ext heq.1)
        have hi_eq : i1 = i2 := rank.injective (Fin.ext (by omega))
        subst hi_eq; subst hj_eq; rfl
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hShort_le : Finset.univ.sum (fun i : Fin n => (Short i).card) ≤
        Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
          i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card) := by
      let SP := Finset.univ.sigma Short
      let MP := Finset.univ.sigma (fun j : Fin n => Finset.univ.filter (fun i : Fin n =>
        j ≠ i ∧ ((rank i).val + n - (rank j).val) % n ≤ d ∧ i ∉ M false j))
      have hSP : SP.card = Finset.univ.sum (fun i : Fin n => (Short i).card) := Finset.card_sigma _ _
      have hMP : MP.card = Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
          i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card) := Finset.card_sigma _ _
      rw [← hSP, ← hMP]
      let ψ : (_ : Fin n) × Fin n → (_ : Fin n) × Fin n := fun p => ⟨p.2, p.1⟩
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
        simp only [ψ, Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      have hsub : SP.image ψ ⊆ MP := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hp, rfl⟩
        have hjS : j ∈ Short i := (Finset.mem_sigma.mp hp).2
        have hjP : j ∈ (P i).erase i := (Finset.mem_filter.mp hjS).1
        have hgap : (rank i).val - (rank j).val ≤ d := (Finset.mem_filter.mp hjS).2
        rw [hP_er i] at hjP
        have hjM : j ∈ M false i := (Finset.mem_filter.mp hjP).1
        have hlt : (rank j).val < (rank i).val := (Finset.mem_filter.mp hjP).2
        have hji : j ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have hmod : ((rank i).val + n - (rank j).val) % n = (rank i).val - (rank j).val := by
          have hi := (rank i).isLt
          have : (rank i).val + n - (rank j).val = ((rank i).val - (rank j).val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hi_notM : i ∉ M false j := by
          have hc := hM_comp i j hji.symm
          rw [← hM_eq] at hc
          exact hc.mp hjM
        simp only [MP, ψ, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨hji, by rw [hmod]; exact hgap, hi_notM⟩
      rw [← Finset.card_image_of_injective SP hψ_inj]
      exact Finset.card_le_card hsub
    omega
  exact ⟨P, ⟨hP_sub, huniq⟩, hcost⟩

private def cycSupp {n : Nat} (hn : 0 < n) (rank : Fin n ≃ Fin n) (j s : Nat) :
    Finset (Fin (2 * n)) :=
  (Finset.range (2 ^ j)).image (fun t =>
    ⟨2 * (rank.symm ⟨(s + t) % n, Nat.mod_lt _ hn⟩).val, by omega⟩)

private lemma buildIntervals {n h : Nat} (hn : 0 < n) (hh : 1 ≤ h) (rank : Fin n ≃ Fin n) :
    ∀ jmax : Nat, jmax < h →
      ∃ (B : Built (2 * n) h) (I : ∀ j : Fin (jmax + 1), Fin n → Nat),
        B.gates.length = jmax * n ∧
        ∀ j : Fin (jmax + 1), ∀ s : Fin n,
          I j s < 2 * n + B.gates.length ∧
          B.lvl (I j s) ≤ j.val ∧
          B.supp (I j s) = cycSupp hn rank j.val s.val := by
  intro jmax
  induction jmax with
  | zero =>
      intro _
      let B0 := Built.init (2 * n) h
      let I0 : Fin 1 → Fin n → Nat := fun _ s => 2 * (rank.symm s).val
      refine ⟨B0, I0, by simp [B0, Built.init], fun j s => ?_⟩
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hlt : I0 j s < 2 * n := by dsimp [I0]; omega
      refine ⟨by simp [B0, Built.init]; omega, by rw [B0.hLvl0 _ hlt]; exact Nat.zero_le _, ?_⟩
      rw [B0.hSupp0 _ hlt]
      dsimp [cycSupp, I0]
      rw [hj0, Nat.pow_zero, Finset.range_one, Finset.image_singleton]
      congr 1
      apply Fin.ext
      dsimp only
      have : (s.val + 0) % n = s.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
      have hfeq : (⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = s := Fin.ext this
      rw [hfeq]
  | succ j1 ih =>
      intro hj1
      rcases ih (by omega) with ⟨B1, I1, hLen1, hSp1⟩
      let j1f : Fin (j1 + 1) := ⟨j1, by omega⟩
      let u : Fin n → Nat := fun s => I1 j1f s
      let v : Fin n → Nat := fun s => I1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
      rcases pushOrArray n B1 u v
        (fun s => by have h1 := hSp1 j1f s; exact ⟨h1.1, by have := h1.2.1; dsimp [u, j1f] at *; omega⟩)
        (fun s => by
          have h1 := hSp1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
          exact ⟨h1.1, by have := h1.2.1; dsimp [v, j1f] at *; omega⟩) with
        ⟨B2, Inew, hE2, hLen2, hSpNew⟩
      let I2 : Fin (j1 + 2) → Fin n → Nat := fun j s =>
        if hlt : j.val < j1 + 1 then I1 ⟨j.val, hlt⟩ s else Inew s
      refine ⟨B2, I2, by rw [hLen2, hLen1]; ring, fun j s => ?_⟩
      by_cases hlt : j.val < j1 + 1
      · simp only [I2, hlt, ↓reduceDIte]
        have h1 := hSp1 ⟨j.val, hlt⟩ s
        refine ⟨by have := hE2.1; omega, ?_, ?_⟩
        · rw [(hE2.2 _ h1.1).1]; exact h1.2.1
        · rw [(hE2.2 _ h1.1).2]; exact h1.2.2
      · have hjeq : j.val = j1 + 1 := by have := j.isLt; omega
        simp only [I2, hlt, ↓reduceDIte]
        have hsp := hSpNew s
        have hu := hSp1 j1f s
        have hv := hSp1 j1f ⟨(s.val + 2 ^ j1) % n, Nat.mod_lt _ hn⟩
        refine ⟨hsp.1, ?_, ?_⟩
        · rw [hsp.2.1]; have := hu.2.1; have := hv.2.1; dsimp only [u, v, j1f] at *; omega
        · rw [hsp.2.2]; dsimp only [u, v]; rw [hu.2.2, hv.2.2]
          dsimp only [cycSupp, j1f]
          rw [hjeq]
          ext l
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          have h2p : 2 ^ (j1 + 1) = 2 ^ j1 + 2 ^ j1 := by rw [Nat.pow_succ]; ring
          constructor
          · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
            · exact ⟨t, by omega, rfl⟩
            · refine ⟨2 ^ j1 + t, by omega, ?_⟩
              apply Fin.ext; dsimp only
              have hmod : ((s.val + 2 ^ j1) % n + t) % n = (s.val + (2 ^ j1 + t)) % n := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
              have hfeq : (⟨(s.val + (2 ^ j1 + t)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                  ⟨((s.val + 2 ^ j1) % n + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod.symm
              rw [hfeq]
          · rintro ⟨t, ht, rfl⟩
            by_cases ht1 : t < 2 ^ j1
            · left; exact ⟨t, ht1, rfl⟩
            · right
              refine ⟨t - 2 ^ j1, by omega, ?_⟩
              apply Fin.ext; dsimp only
              have hmod : ((s.val + 2 ^ j1) % n + (t - 2 ^ j1)) % n = (s.val + t) % n := by
                rw [Nat.mod_add_mod]
                have : s.val + 2 ^ j1 + (t - 2 ^ j1) = s.val + t := by omega
                rw [this]
              have hfeq : (⟨((s.val + 2 ^ j1) % n + (t - 2 ^ j1)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                  ⟨(s.val + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
              rw [hfeq]

private lemma buildRowTree {n d h : Nat} (hn : n = 2 * d + 1) (hd : 1 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    (rank : Fin n ≃ Fin n)
    (B : Built (2 * n) h)
    (I : ∀ j : Fin h, Fin n → Nat)
    (hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B.gates.length ∧
      B.lvl (I j s) ≤ j.val ∧
      B.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val)
    (i : Fin n)
    (X : Finset (Fin (d + 1)))
    (leaf : Fin (d + 1) → Fin (2 * n))
    (hleaf_def : ∀ x : Fin (d + 1), 1 ≤ x.val → x ∉ X →
      leaf x = ⟨2 * (rank.symm ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ (by omega)⟩).val, by omega⟩) :
    let Active : Nat → Finset Nat := fun j' =>
      (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
        c' = 0 ∨ d + 1 < (c' + 1) * 2 ^ j' ∨
        ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
    let descActive : Nat → Nat → Nat := fun j c =>
      (Finset.Icc 1 j).sum (fun j' =>
        ((Active j').filter (fun c' => c * 2 ^ (j - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j - j'))).card)
    let blockSupp : Nat → Nat → Finset (Fin (2 * n)) := fun j c =>
      (Finset.univ.filter (fun x : Fin (d + 1) => c * 2 ^ j ≤ x.val ∧ x.val < (c + 1) * 2 ^ j)).image leaf
    ∀ j : Nat, j ≤ h → ∀ (Bcur : Built (2 * n) h), Extends B Bcur →
      ∀ c : Nat, c * 2 ^ j ≤ d →
        ∃ (B' : Built (2 * n) h) (w : Nat),
          Extends Bcur B' ∧
          B'.gates.length ≤ Bcur.gates.length + descActive j c ∧
          w < 2 * n + B'.gates.length ∧
          B'.lvl w ≤ j ∧
          B'.supp w = blockSupp j c := by
  classical
  have hn_pos : 0 < n := by omega
  intro Active descActive blockSupp j
  induction j with
  | zero =>
      intro _ Bcur _ c hc
      have hcd : c ≤ d := by simpa using hc
      let x0 : Fin (d + 1) := ⟨c, by omega⟩
      refine ⟨Bcur, (leaf x0).val, Extends.refl Bcur, by simp [descActive],
        by have := (leaf x0).isLt; omega, ?_, ?_⟩
      · rw [Bcur.hLvl0 _ (leaf x0).isLt]
      · rw [Bcur.hSupp0 _ (leaf x0).isLt]
        dsimp only [blockSupp]
        have hfilt : Finset.univ.filter (fun x : Fin (d + 1) => c * 2 ^ 0 ≤ x.val ∧ x.val < (c + 1) * 2 ^ 0) = {x0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, x0, Nat.pow_zero, mul_one]
          omega
        rw [hfilt, Finset.image_singleton]
  | succ j ih =>
      intro hjh Bcur hEB c hc
      have h2p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; ring
      have h2pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      by_cases hact : c ∈ Active (j + 1)
      · have hdesc_eq : descActive (j + 1) c = descActive j (2 * c) + descActive j (2 * c + 1) + 1 := by
          dsimp only [descActive]
          have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext j'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
          rw [hIcc, Finset.sum_insert hnot]
          have htop : ((Active (j + 1)).filter (fun c' =>
              c * 2 ^ (j + 1 - (j + 1)) ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - (j + 1)))).card = 1 := by
            have heq : (Active (j + 1)).filter (fun c' =>
                c * 2 ^ (j + 1 - (j + 1)) ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - (j + 1))) = {c} := by
              ext c'
              simp only [Finset.mem_filter, Finset.mem_singleton, Nat.sub_self, Nat.pow_zero, mul_one]
              constructor
              · rintro ⟨_, h1, h2⟩; omega
              · rintro rfl; exact ⟨hact, le_refl _, Nat.lt_succ_self _⟩
            rw [heq, Finset.card_singleton]
          have hbot : (Finset.Icc 1 j).sum (fun j' =>
              ((Active j').filter (fun c' => c * 2 ^ (j + 1 - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - j'))).card) =
              (Finset.Icc 1 j).sum (fun j' =>
                ((Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j'))).card) +
              (Finset.Icc 1 j).sum (fun j' =>
                ((Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j'))).card) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j' hj' => ?_)
            have hj'le : j' ≤ j := (Finset.mem_Icc.mp hj').2
            have hpow : 2 ^ (j + 1 - j') = 2 * 2 ^ (j - j') := by
              have : j + 1 - j' = (j - j') + 1 := by omega
              rw [this, Nat.pow_succ]; ring
            have hlo : c * 2 ^ (j + 1 - j') = (2 * c) * 2 ^ (j - j') := by rw [hpow]; ring
            have hhi : (c + 1) * 2 ^ (j + 1 - j') = (2 * c + 1 + 1) * 2 ^ (j - j') := by rw [hpow]; ring
            have hmid_le1 : (2 * c) * 2 ^ (j - j') ≤ (2 * c + 1) * 2 ^ (j - j') :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hmid_le2 : (2 * c + 1) * 2 ^ (j - j') ≤ (2 * c + 1 + 1) * 2 ^ (j - j') :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hspl : (Active j').filter (fun c' => c * 2 ^ (j + 1 - j') ≤ c' ∧ c' < (c + 1) * 2 ^ (j + 1 - j')) =
                (Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j')) ∪
                (Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j')) := by
              ext c'
              simp only [Finset.mem_union, Finset.mem_filter, hlo, hhi]
              constructor
              · rintro ⟨ha, h1, h2⟩
                by_cases hm : c' < (2 * c + 1) * 2 ^ (j - j')
                · left; exact ⟨ha, h1, hm⟩
                · right; exact ⟨ha, Nat.le_of_not_lt hm, h2⟩
              · rintro (⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩)
                · exact ⟨ha, h1, lt_of_lt_of_le h2 hmid_le2⟩
                · exact ⟨ha, le_trans hmid_le1 h1, h2⟩
            have hdisj : Disjoint
                ((Active j').filter (fun c' => (2 * c) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1) * 2 ^ (j - j')))
                ((Active j').filter (fun c' => (2 * c + 1) * 2 ^ (j - j') ≤ c' ∧ c' < (2 * c + 1 + 1) * 2 ^ (j - j'))) := by
              rw [Finset.disjoint_left]
              intro c' h1 h2
              simp only [Finset.mem_filter] at h1 h2
              omega
            rw [hspl, Finset.card_union_of_disjoint hdisj]
          rw [htop, hbot]
          omega
        have hcL : (2 * c) * 2 ^ j ≤ d := by
          have : (2 * c) * 2 ^ j = c * 2 ^ (j + 1) := by rw [h2p]; ring
          omega
        by_cases hcR : (2 * c + 1) * 2 ^ j ≤ d
        · rcases ih (by omega) Bcur hEB (2 * c) hcL with ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
          rcases ih (by omega) B1 (hEB.trans hE1) (2 * c + 1) hcR with ⟨B2, w2, hE2, hSz2, hw2, hlvl2, hsupp2⟩
          have hw1' : w1 < 2 * n + B2.gates.length := by have := hE2.1; omega
          have hlu : B2.lvl w1 < h := by rw [(hE2.2 w1 hw1).1]; omega
          have hlv : B2.lvl w2 < h := by omega
          let B3 := B2.pushOr w1 w2 hw1' hw2 hlu hlv
          have hE3 : Extends B2 B3 := Extends.pushOr B2 _ _ _ _ _ _
          have hLen3 : B3.gates.length = B2.gates.length + 1 := pushOr_len B2 _ _ _ _ _ _
          refine ⟨B3, 2 * n + B2.gates.length, (hE1.trans hE2).trans hE3, by omega, by omega, ?_, ?_⟩
          · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
          · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
            dsimp only [blockSupp]
            rw [← Finset.image_union]
            congr 1
            have hlo : c * 2 ^ (j + 1) = (2 * c) * 2 ^ j := by rw [h2p]; ring
            have hhi : (c + 1) * 2 ^ (j + 1) = (2 * c + 1 + 1) * 2 ^ j := by rw [h2p]; ring
            have hmid1 : (2 * c) * 2 ^ j ≤ (2 * c + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
            have hmid2 : (2 * c + 1) * 2 ^ j ≤ (2 * c + 1 + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hlo, hhi]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, lt_of_lt_of_le h2 hmid2⟩
              · exact ⟨le_trans hmid1 h1, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hm : x.val < (2 * c + 1) * 2 ^ j
              · left; exact ⟨h1, hm⟩
              · right; exact ⟨Nat.le_of_not_lt hm, h2⟩
        · rcases ih (by omega) Bcur hEB (2 * c) hcL with ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
          refine ⟨B1, w1, hE1, by omega, hw1, by omega, ?_⟩
          rw [hsupp1]
          dsimp only [blockSupp]
          congr 1
          have hlo : c * 2 ^ (j + 1) = (2 * c) * 2 ^ j := by rw [h2p]; ring
          have hhi : (c + 1) * 2 ^ (j + 1) = (2 * c + 1 + 1) * 2 ^ j := by rw [h2p]; ring
          have hmid2 : (2 * c + 1) * 2 ^ j ≤ (2 * c + 1 + 1) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.le_succ _)
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlo, hhi]
          have hxd : x.val ≤ d := by have := x.isLt; omega
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le h2 hmid2⟩
          · rintro ⟨h1, _⟩; exact ⟨h1, by omega⟩
      · have hcrange : c ∈ Finset.range (d / 2 ^ (j + 1) + 1) := by
          rw [Finset.mem_range]
          have hle : c ≤ d / 2 ^ (j + 1) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos (j + 1))).mpr hc
          omega
        simp only [Active, Finset.mem_filter, hcrange, true_and, not_or] at hact
        rcases hact with ⟨hc_ne0, hc_full_not, hnoX⟩
        have hc_full : (c + 1) * 2 ^ (j + 1) ≤ d + 1 := Nat.le_of_not_lt hc_full_not
        have hj1_lt_h : j + 1 < h := by
          by_contra hge
          have heq : j + 1 = h := by omega
          rw [heq] at hc
          have h1 : 1 * 2 ^ h ≤ c * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
          omega
        let s : Fin n := ⟨((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n, Nat.mod_lt _ hn_pos⟩
        let jf : Fin h := ⟨j + 1, hj1_lt_h⟩
        have hIj := hI jf s
        refine ⟨Bcur, I jf s, Extends.refl Bcur, by omega, by have := hEB.1; omega, ?_, ?_⟩
        · rw [(hEB.2 _ hIj.1).1]; exact hIj.2.1
        · rw [(hEB.2 _ hIj.1).2, hIj.2.2]
          dsimp only [cycSupp, blockSupp, jf, s]
          ext l
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            let xv := (c + 1) * 2 ^ (j + 1) - 1 - t
            have hxv_lo : c * 2 ^ (j + 1) ≤ xv := by
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [xv]; omega
            have hxv_hi : xv < (c + 1) * 2 ^ (j + 1) := by
              have h1 : 1 ≤ (c + 1) * 2 ^ (j + 1) := by
                have := Nat.one_le_two_pow (n := j + 1); nlinarith
              dsimp [xv]; omega
            let x : Fin (d + 1) := ⟨xv, by omega⟩
            have hx1 : 1 ≤ x.val := by
              have := Nat.one_le_two_pow (n := j + 1)
              have h1 : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              dsimp [x]; omega
            have hxnot : x ∉ X := by
              intro hxX
              exact hnoX ⟨x, hxX, hxv_lo, hxv_hi⟩
            refine ⟨x, ⟨hxv_lo, hxv_hi⟩, ?_⟩
            rw [hleaf_def x hx1 hxnot]
            apply Fin.ext; dsimp only
            have hmod : (((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n =
                ((rank i).val + (d + 1 - x.val)) % n := by
              rw [Nat.mod_add_mod]
              congr 1
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [x, xv]
              omega
            have hfeq : (⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨(((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n, Nat.mod_lt _ hn_pos⟩ :=
              Fin.ext hmod.symm
            rw [hfeq]
          · rintro ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
            have hx1 : 1 ≤ x.val := by
              have := Nat.one_le_two_pow (n := j + 1)
              have h1 : 1 * 2 ^ (j + 1) ≤ c * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hxnot : x ∉ X := fun hxX => hnoX ⟨x, hxX, hxlo, hxhi⟩
            rw [hleaf_def x hx1 hxnot]
            let t := (c + 1) * 2 ^ (j + 1) - 1 - x.val
            have ht : t < 2 ^ (j + 1) := by
              have h1 : (c + 1) * 2 ^ (j + 1) = c * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              dsimp [t]; omega
            refine ⟨t, ht, ?_⟩
            apply Fin.ext; dsimp only
            have hmod : (((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n =
                ((rank i).val + (d + 1 - x.val)) % n := by
              rw [Nat.mod_add_mod]
              congr 1
              dsimp [t]
              omega
            have hfeq : (⟨(((rank i).val + (d + 1 - (c + 1) * 2 ^ (j + 1)) + 1) % n + t) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
                ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩ :=
              Fin.ext hmod
            rw [hfeq]

private lemma compile_row_linear {n d h : Nat} (hn : n = 2 * d + 1) (hd : 1 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    (A : Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ A i)
    (hout_eq : ∀ i, ((A i).erase i).card = d)
    (rank : Fin n ≃ Fin n)
    (B : Built (2 * n) h)
    (I : ∀ j : Fin h, Fin n → Nat)
    (hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B.gates.length ∧
      B.lvl (I j s) ≤ j.val ∧
      B.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val)
    (Bcur : Built (2 * n) h) (hEB : Extends B Bcur)
    (i : Fin n) :
    let dist := fun a b : Fin n => ((rank b).val + n - (rank a).val) % n
    let missSet := Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
    ∃ (B' : Built (2 * n) h) (w : Nat),
      Extends Bcur B' ∧
      B'.gates.length ≤ Bcur.gates.length + 2 * h + h * missSet.card ∧
      w < 2 * n + B'.gates.length ∧
      B'.supp w = targetSupp n i (A i) := by
  classical
  have hn_pos : 0 < n := by omega
  have hh1 : 1 ≤ h := by
    by_contra h0
    have heq : h = 0 := by omega
    rw [heq, Nat.pow_zero] at hdh
    omega
  let out : Fin n → Finset (Fin n) := fun a => (A a).erase a
  let dist : Fin n → Fin n → Nat := fun a b => ((rank b).val + n - (rank a).val) % n
  let missSet := Finset.univ.filter (fun j : Fin n => i ≠ j ∧ dist i j ≤ d ∧ j ∉ A i)
  let extraSet := (out i).filter (fun j => d < dist i j)
  let keepSet := (out i).filter (fun j => dist i j ≤ d)
  let vOf : Fin (d + 1) → Fin n := fun x =>
    rank.symm ⟨((rank i).val + (d + 1 - x.val)) % n, Nat.mod_lt _ hn_pos⟩
  have hvOf_dist : ∀ x : Fin (d + 1), 1 ≤ x.val → dist i (vOf x) = d + 1 - x.val := by
    intro x hx1
    dsimp [dist, vOf]
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hi := (rank i).isLt
    have hxlt := x.isLt
    by_cases hlt : (rank i).val + (d + 1 - x.val) < n
    · rw [Nat.mod_eq_of_lt hlt]
      have : (rank i).val + (d + 1 - x.val) + n - (rank i).val = (d + 1 - x.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have heq : ((rank i).val + (d + 1 - x.val)) % n = (rank i).val + (d + 1 - x.val) - n := by
        have : (rank i).val + (d + 1 - x.val) = ((rank i).val + (d + 1 - x.val) - n) + n := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [heq]
      have : (rank i).val + (d + 1 - x.val) - n + n - (rank i).val = d + 1 - x.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hvOf_ne : ∀ x : Fin (d + 1), 1 ≤ x.val → vOf x ≠ i := by
    intro x hx1 heq
    have hd1 := hvOf_dist x hx1
    rw [heq] at hd1
    have hd0 : dist i i = 0 := by dsimp [dist]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
    have := x.isLt
    omega
  have hvOf_inj : ∀ x1 x2 : Fin (d + 1), 1 ≤ x1.val → 1 ≤ x2.val → vOf x1 = vOf x2 → x1 = x2 := by
    intro x1 x2 h1 h2 heq
    have hd1 := hvOf_dist x1 h1
    have hd2 := hvOf_dist x2 h2
    rw [heq] at hd1
    have := x1.isLt
    have := x2.isLt
    exact Fin.ext (by omega)
  let X : Finset (Fin (d + 1)) := Finset.univ.filter (fun x => 1 ≤ x.val ∧ vOf x ∉ A i)
  have hX_img : X.image vOf = missSet := by
    ext j
    simp only [X, missSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx1, hxnot⟩, rfl⟩
      have hdx := hvOf_dist x hx1
      have hne := hvOf_ne x hx1
      have := x.isLt
      exact ⟨hne.symm, by omega, hxnot⟩
    · rintro ⟨hne, hle, hjnot⟩
      have hdpos : 1 ≤ dist i j := by
        have hi := (rank i).isLt
        have hj := (rank j).isLt
        have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h))
        dsimp [dist]
        by_cases hlt : (rank j).val < (rank i).val
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      let x : Fin (d + 1) := ⟨d + 1 - dist i j, by omega⟩
      have hx1 : 1 ≤ x.val := by dsimp [x]; omega
      have hvx : vOf x = j := by
        dsimp [vOf, x]
        have hsub : d + 1 - (d + 1 - dist i j) = dist i j := by omega
        rw [hsub]
        have hmod : ((rank i).val + dist i j) % n = (rank j).val := by
          dsimp [dist]
          rw [Nat.add_mod_mod]
          have hi := (rank i).isLt
          have hj := (rank j).isLt
          have : (rank i).val + ((rank j).val + n - (rank i).val) = (rank j).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hfeq : (⟨((rank i).val + dist i j) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = rank j :=
          Fin.ext hmod
        rw [hfeq, Equiv.symm_apply_apply]
      exact ⟨x, ⟨hx1, by rw [hvx]; exact hjnot⟩, hvx⟩
  have hX_card : X.card = missSet.card := by
    rw [← hX_img]
    exact (Finset.card_image_of_injOn (fun a ha b hb h =>
      hvOf_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h)).symm
  have hkeep_img : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)).image vOf = keepSet := by
    ext j
    simp only [keepSet, out, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hx1, hxA⟩, rfl⟩
      have hdx := hvOf_dist x hx1
      have hne := hvOf_ne x hx1
      have := x.isLt
      exact ⟨⟨hne, hxA⟩, by omega⟩
    · rintro ⟨⟨hne, hjA⟩, hle⟩
      have hdpos : 1 ≤ dist i j := by
        have hi := (rank i).isLt
        have hj := (rank j).isLt
        have hrne : (rank i).val ≠ (rank j).val := fun h => hne (rank.injective (Fin.ext h)).symm
        dsimp [dist]
        by_cases hlt : (rank j).val < (rank i).val
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : (rank j).val + n - (rank i).val = ((rank j).val - (rank i).val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      let x : Fin (d + 1) := ⟨d + 1 - dist i j, by omega⟩
      have hx1 : 1 ≤ x.val := by dsimp [x]; omega
      have hvx : vOf x = j := by
        dsimp [vOf, x]
        have hsub : d + 1 - (d + 1 - dist i j) = dist i j := by omega
        rw [hsub]
        have hmod : ((rank i).val + dist i j) % n = (rank j).val := by
          dsimp [dist]
          rw [Nat.add_mod_mod]
          have hi := (rank i).isLt
          have hj := (rank j).isLt
          have : (rank i).val + ((rank j).val + n - (rank i).val) = (rank j).val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        have hfeq : (⟨((rank i).val + dist i j) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = rank j :=
          Fin.ext hmod
        rw [hfeq, Equiv.symm_apply_apply]
      exact ⟨x, ⟨hx1, by rw [hvx]; exact hjA⟩, hvx⟩
  have hme_card : X.card = extraSet.card := by
    have hpos_card : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val)).card = d := by
      have heq : Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val) =
          Finset.univ.erase ⟨0, by omega⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
        change 1 ≤ x.val ↔ ¬ x.val = 0
        omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hspl1 : Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val) =
        Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i) ∪ X := by
      ext x; simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj1 : Disjoint (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)) X := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [X, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hkc : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val ∧ vOf x ∈ A i)).card = keepSet.card := by
      rw [← hkeep_img]
      exact (Finset.card_image_of_injOn (fun a ha b hb h =>
        hvOf_inj a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h)).symm
    have hspl2 : out i = keepSet ∪ extraSet := by
      ext j; simp only [keepSet, extraSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases hle : dist i j ≤ d
        · left; exact ⟨hj, hle⟩
        · right; exact ⟨hj, by omega⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdisj2 : Disjoint keepSet extraSet := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [keepSet, extraSet, Finset.mem_filter] at h1 h2; omega
    have h1 : d = keepSet.card + X.card := by
      have ha : (Finset.univ.filter (fun x : Fin (d + 1) => 1 ≤ x.val)).card = keepSet.card + X.card := by
        rw [hspl1, Finset.card_union_of_disjoint hdisj1, hkc]
      omega
    have h2 : d = keepSet.card + extraSet.card := by
      have ha : (out i).card = keepSet.card + extraSet.card := by
        rw [hspl2, Finset.card_union_of_disjoint hdisj2]
      have hb := hout_eq i
      dsimp only [out] at ha
      omega
    omega
  have hcard_eq : Fintype.card { x : Fin (d + 1) // x ∈ X } = Fintype.card { y : Fin n // y ∈ extraSet } := by
    simp only [Fintype.card_coe, hme_card]
  let φ : { x : Fin (d + 1) // x ∈ X } ≃ { y : Fin n // y ∈ extraSet } := Fintype.equivOfCardEq hcard_eq
  let leaf : Fin (d + 1) → Fin (2 * n) := fun x =>
    if hx0 : x.val = 0 then ⟨2 * i.val + 1, by omega⟩
    else if hx : x ∈ X then ⟨2 * (φ ⟨x, hx⟩).1.val, by omega⟩
    else ⟨2 * (vOf x).val, by omega⟩
  have hleaf_def : ∀ x : Fin (d + 1), 1 ≤ x.val → x ∉ X →
      leaf x = ⟨2 * (vOf x).val, by omega⟩ := by
    intro x hx1 hxnot
    have hx0 : x.val ≠ 0 := by omega
    simp only [leaf, hx0, hxnot, ↓reduceDIte]
  rcases buildRowTree hn hd hdh rank B I hI i X leaf hleaf_def h (le_refl h) Bcur hEB 0 (by omega) with
    ⟨B', w, hE', hSz', hw, _, hsupp⟩
  let Active : Nat → Finset Nat := fun j' =>
    (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
      c' = 0 ∨ d + 1 < (c' + 1) * 2 ^ j' ∨
      ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
  let T : Nat → Finset Nat := fun j' =>
    (Finset.range (d / 2 ^ j' + 1)).filter (fun c' =>
      1 ≤ c' ∧ ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j')
  have hdesc_eq : (Finset.Icc 1 h).sum (fun j' =>
      ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) ≤
      2 * h + (Finset.Ico 1 h).sum (fun j' => (T j').card) := by
    have hIcc : Finset.Icc 1 h = insert h (Finset.Ico 1 h) := by
      ext j'; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : h ∉ Finset.Ico 1 h := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have htop : ((Active h).filter (fun c' => 0 * 2 ^ (h - h) ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - h))).card ≤ 1 := by
      have hsub : (Active h).filter (fun c' => 0 * 2 ^ (h - h) ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - h)) ⊆ {0} := by
        intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_singleton, Nat.sub_self, Nat.pow_zero] at hc' ⊢
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hmid : (Finset.Ico 1 h).sum (fun j' =>
        ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) ≤
        (Finset.Ico 1 h).sum (fun j' => 2 + (T j').card) := by
      refine Finset.sum_le_sum (fun j' _ => ?_)
      refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
      have hsub : Active j' ⊆ insert 0 (insert (d / 2 ^ j') (T j')) := by
        intro c' hc'
        simp only [Active, T, Finset.mem_filter, Finset.mem_insert, Finset.mem_range] at hc' ⊢
        rcases hc' with ⟨hcr, rfl | hgt | hex⟩
        · left; rfl
        · right; left
          have h1 : c' * 2 ^ j' ≤ d := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j')).mp (by omega)
          have h2 : d / 2 ^ j' < c' + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          omega
        · by_cases hc0 : c' = 0
          · left; exact hc0
          · right; right; exact ⟨hcr, by omega, hex⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le 0 (insert (d / 2 ^ j') (T j'))
      have h3 := Finset.card_insert_le (d / 2 ^ j') (T j')
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hmid
    omega
  have hT_le : ∀ j', (T j').card ≤ missSet.card := by
    intro j'
    rw [← hX_card]
    have hchoose : ∀ c' ∈ T j', ∃ x ∈ X, c' * 2 ^ j' ≤ x.val ∧ x.val < (c' + 1) * 2 ^ j' := by
      intro c' hc'
      exact (Finset.mem_filter.mp hc').2.2
    choose xOf hxOf_mem hxOf_lo hxOf_hi using hchoose
    let xMap : Nat → Fin (d + 1) := fun c' => if hc' : c' ∈ T j' then xOf c' hc' else ⟨0, by omega⟩
    have hxMap_inj : Set.InjOn xMap (T j' : Set Nat) := by
      intro a ha b hb heq
      have ha' : a ∈ T j' := Finset.mem_coe.mp ha
      have hb' : b ∈ T j' := Finset.mem_coe.mp hb
      dsimp only [xMap] at heq
      simp only [ha', hb', ↓reduceDIte] at heq
      have hlo1 := hxOf_lo a ha'
      have hhi1 := hxOf_hi a ha'
      have hlo2 := hxOf_lo b hb'
      have hhi2 := hxOf_hi b hb'
      rw [heq] at hlo1 hhi1
      have hpos : 0 < 2 ^ j' := Nat.two_pow_pos j'
      have hlt1 : a * 2 ^ j' < (b + 1) * 2 ^ j' := lt_of_le_of_lt hlo1 hhi2
      have hlt2 : b * 2 ^ j' < (a + 1) * 2 ^ j' := lt_of_le_of_lt hlo2 hhi1
      have h1 : a < b + 1 := Nat.lt_of_mul_lt_mul_right hlt1
      have h2 : b < a + 1 := Nat.lt_of_mul_lt_mul_right hlt2
      omega
    have hsubX : (T j').image xMap ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c', hc', rfl⟩
      simp only [xMap, hc', ↓reduceDIte]
      exact hxOf_mem c' hc'
    rw [← Finset.card_image_of_injOn hxMap_inj]
    exact Finset.card_le_card hsubX
  have hsumT_le : (Finset.Ico 1 h).sum (fun j' => (T j').card) ≤ h * missSet.card := by
    calc (Finset.Ico 1 h).sum (fun j' => (T j').card)
        ≤ (Finset.Ico 1 h).sum (fun _ => missSet.card) := Finset.sum_le_sum (fun j' _ => hT_le j')
      _ = (h - 1) * missSet.card := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ h * missSet.card := Nat.mul_le_mul_right _ (by omega)
  have hsupp_eq : B'.supp w = targetSupp n i (A i) := by
    rw [hsupp]
    dsimp only
    have hall_filt : Finset.univ.filter (fun x : Fin (d + 1) => 0 * 2 ^ h ≤ x.val ∧ x.val < (0 + 1) * 2 ^ h) =
        Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_add, one_mul,
        Nat.zero_le, iff_true]
      have := x.isLt; omega
    rw [hall_filt]
    ext l
    simp only [Finset.mem_image, Finset.mem_univ, true_and, targetSupp]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx0 : x.val = 0
      · simp only [leaf, hx0, ↓reduceDIte]
        exact ⟨i, hself i, by simp⟩
      · by_cases hxX : x ∈ X
        · simp only [leaf, hx0, hxX, ↓reduceDIte]
          let y := (φ ⟨x, hxX⟩).1
          have hyE : y ∈ extraSet := (φ ⟨x, hxX⟩).2
          have hyOut : y ∈ out i := (Finset.mem_filter.mp hyE).1
          have hyne : y ≠ i := (Finset.mem_erase.mp hyOut).1
          have hyA : y ∈ A i := (Finset.mem_erase.mp hyOut).2
          exact ⟨y, hyA, by apply Fin.ext; simp [hyne, y]⟩
        · simp only [leaf, hx0, hxX, ↓reduceDIte]
          have hx1 : 1 ≤ x.val := by omega
          have hvA : vOf x ∈ A i := by
            by_contra hnot
            exact hxX (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hnot⟩)
          have hvne : vOf x ≠ i := hvOf_ne x hx1
          exact ⟨vOf x, hvA, by apply Fin.ext; simp [hvne]⟩
    · rintro ⟨j, hjA, rfl⟩
      by_cases hji : j = i
      · subst hji
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp [leaf]
      · have hjOut : j ∈ out i := Finset.mem_erase.mpr ⟨hji, hjA⟩
        by_cases hle : dist i j ≤ d
        · have hjKeep : j ∈ keepSet := Finset.mem_filter.mpr ⟨hjOut, hle⟩
          rw [← hkeep_img] at hjKeep
          rcases Finset.mem_image.mp hjKeep with ⟨x, hxF, hvx⟩
          have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hxF).2.1
          have hxA : vOf x ∈ A i := (Finset.mem_filter.mp hxF).2.2
          have hxnotX : x ∉ X := fun h => (Finset.mem_filter.mp h).2.2 hxA
          refine ⟨x, ?_⟩
          rw [hleaf_def x hx1 hxnotX]
          apply Fin.ext; dsimp only; rw [hvx]; simp [hji]
        · have hjExtra : j ∈ extraSet := Finset.mem_filter.mpr ⟨hjOut, by omega⟩
          let xsub := φ.symm ⟨j, hjExtra⟩
          have hxX : xsub.1 ∈ X := xsub.2
          have hx0 : xsub.1.val ≠ 0 := by
            have := (Finset.mem_filter.mp hxX).2.1; omega
          refine ⟨xsub.1, ?_⟩
          simp only [leaf, hx0, hxX, ↓reduceDIte]
          have hphi : (φ ⟨xsub.1, hxX⟩).1 = j := by
            have : φ ⟨xsub.1, hxX⟩ = ⟨j, hjExtra⟩ := φ.apply_symm_apply ⟨j, hjExtra⟩
            exact congrArg Subtype.val this
          apply Fin.ext; dsimp only; rw [hphi]; simp [hji]
  have hSz_fin : B'.gates.length ≤ Bcur.gates.length + 2 * h + h * missSet.card := by
    change B'.gates.length ≤ Bcur.gates.length + (Finset.Icc 1 h).sum (fun j' =>
      ((Active j').filter (fun c' => 0 * 2 ^ (h - j') ≤ c' ∧ c' < (0 + 1) * 2 ^ (h - j'))).card) at hSz'
    omega
  exact ⟨B', w, hE', hSz_fin, hw, hsupp_eq⟩

private lemma exists_repair_circuit {n d h : Nat} (hn : n = 2 * d + 1) (hd : 2 ≤ d) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) (hM_eq : M false = M true)
    (rank : Fin n ≃ Fin n) :
    let a := Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
      i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
    ∃ C : Circuit, Makes n M C ∧ Shallow n C h ∧ C.size ≤ 3 * n * h + h * a := by
  have hh1 : 1 ≤ h := by
    by_contra h0
    have heq : h = 0 := by omega
    rw [heq, Nat.pow_zero] at hdh
    omega
  rcases valid_regular hn hV with ⟨hreg_er, _, _, _⟩
  have hself : ∀ i, i ∈ M false i := fun i => (hV.1 false i).1
  rcases buildIntervals (by omega : 0 < n) hh1 rank (h - 1) (by omega) with ⟨B0, I0, hLen0, hSp0⟩
  let I : ∀ j : Fin h, Fin n → Nat := fun j s => I0 ⟨j.val, by omega⟩ s
  have hI : ∀ j : Fin h, ∀ s : Fin n,
      I j s < 2 * n + B0.gates.length ∧
      B0.lvl (I j s) ≤ j.val ∧
      B0.supp (I j s) = cycSupp (by omega : 0 < n) rank j.val s.val :=
    fun j s => hSp0 ⟨j.val, by omega⟩ s
  let mRow : Fin n → Nat := fun i =>
    ((Finset.univ : Finset (Fin n)).filter (fun j =>
      i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card
  have hall : ∀ t : Nat, t ≤ n →
      ∃ (B' : Built (2 * n) h) (Wout : ∀ i : Fin n, i.val < t → Nat),
        Extends B0 B' ∧
        B'.gates.length ≤ B0.gates.length + t * (2 * h) + (Finset.univ.filter (fun i : Fin n => i.val < t)).sum (fun i => h * mRow i) ∧
        ∀ i (hi : i.val < t),
          Wout i hi < 2 * n + B'.gates.length ∧
          B'.supp (Wout i hi) = targetSupp n i (M false i) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨B0, fun _ hi => False.elim (Nat.not_lt_zero _ hi), Extends.refl B0, by simp,
          fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ t ih =>
        intro ht
        rcases ih (by omega) with ⟨B1, W1, hEB1, hSz1, hSp1⟩
        let i0 : Fin n := ⟨t, by omega⟩
        rcases compile_row_linear hn (by omega) hdh (M false) hself (hreg_er false) rank B0 I hI B1 hEB1 i0 with
          ⟨B2, w0, hE12, hSz2, hw0, hsupp0⟩
        let W2 : ∀ i : Fin n, i.val < t + 1 → Nat := fun i hi =>
          if hlt : i.val < t then W1 i hlt else w0
        have hfilt_eq : Finset.univ.filter (fun i : Fin n => i.val < t + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin n => i.val < t)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
        have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin n => i.val < t) := by simp [i0]
        refine ⟨B2, W2, hEB1.trans hE12, ?_, ?_⟩
        · rw [hfilt_eq, Finset.sum_insert hi0_not]
          have hmul : (t + 1) * (2 * h) = t * (2 * h) + 2 * h := by ring
          have hSz2' : B2.gates.length ≤ B1.gates.length + 2 * h + h * mRow i0 := hSz2
          omega
        · intro i hi
          by_cases hlt : i.val < t
          · simp only [W2, hlt, ↓reduceDIte]
            have h1 := hSp1 i hlt
            refine ⟨by have := hE12.1; omega, ?_⟩
            rw [(hE12.2 _ h1.1).2]; exact h1.2
          · simp only [W2, hlt, ↓reduceDIte]
            have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
            subst heq
            exact ⟨hw0, hsupp0⟩
  rcases hall n (le_refl n) with ⟨Bf, Wout, _, hSzf, hSpf⟩
  have hfilt_univ : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by ext i; simp
  rw [hfilt_univ, ← Finset.mul_sum] at hSzf
  let C : Circuit := { gates := Bf.gates, output := 0 }
  refine ⟨C, ?_, ?_, ?_⟩
  · refine ⟨Bf.hRB, Bf.hOr2, fun b i => ?_⟩
    have hi := hSpf i i.isLt
    refine ⟨Wout i i.isLt, hi.1, fun l => ?_⟩
    rw [Bf.hEval (Wout i i.isLt) hi.1 l, hi.2]
    have hMb : M b i = M false i := by
      cases b with
      | false => rfl
      | true => exact congrFun hM_eq.symm i
    rw [hMb]
    simp only [targetSupp, Finset.mem_image]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
  · exact ⟨Bf.lvl, Bf.hLvl0, fun j hj => ⟨Bf.hLvlLe j hj, Bf.hLvlG j hj⟩⟩
  · change Bf.gates.length ≤ 3 * n * h + h * ∑ i, mRow i
    have hB0_le : B0.gates.length ≤ n * h := by
      rw [hLen0]
      calc (h - 1) * n ≤ h * n := Nat.mul_le_mul_right n (by omega)
        _ = n * h := Nat.mul_comm h n
    have h3nh : n * h + n * (2 * h) = 3 * n * h := by ring
    omega

private lemma main_theorem {n d h : Nat} (hd : 2 ≤ d) (hn : n = 2 * d + 1) (hdh : d + 1 ≤ 2 ^ h)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) (hM_eq : M false = M true)
    {F : Finset (Bool → Fin n → Finset (Fin n))}
    (hnear : ∀ B, B ∈ F ↔ Valid n h d B ∧ Lost n M B = 4)
    (e : Nat) (he : F.card + e = n * d * (d + 1) * (d - 1) / 3) :
    ∃ rank : Fin n ≃ Fin n,
      let a := Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
      n * a ≤ 6 * e ∧ n * a * (a + 1) ≤ 32 * d * e ∧
      (∃ P : Fin n → Finset (Fin n),
        ((∀ i, P i ⊆ M false i) ∧ ∀ B, Valid n h d B → B false = B true → (∀ i, P i ⊆ B false i) → B = M) ∧
        Finset.univ.sum (fun i : Fin n => ((P i).erase i).card) ≤ (d + 1).choose 2 + a) ∧
      ∃ C : Circuit, Makes n M C ∧ Shallow n C h ∧ C.size ≤ 3 * n * h + h * a := by
  rcases exists_good_rank hd hn hdh hV hM_eq hnear e he with ⟨rank, h1, h2⟩
  exact ⟨rank, h1, h2, defines_backward_pins hn hV hM_eq rank, exists_repair_circuit hn hd hdh hV hM_eq rank⟩

end PEqualNP.Outside.L_lib_1960_aux

theorem PEqualNP.Outside.L_lib_1960 :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ d h : Nat, 2 ≤ d → n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let cost := fun (P : Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card)
    let defines := fun (P : Fin n → Finset (Fin n)) (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ i, P i ⊆ M false i) ∧ ∀ B, valid B → B false = B true → (∀ i, P i ⊆ B false i) → B = M
    let limit := n*d*(d+1)*(d-1)/3
    let misses := fun (rank : Fin n ≃ Fin n) (M : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
    ∀ M, valid M → M false = M true → ∀ F, near M F →
      ∀ e : Nat, F.card + e = limit → ∃ rank,
        let a := misses rank M
        n*a ≤ 6*e ∧ n*a*(a+1) ≤ 32*d*e ∧ (∃ P, defines P M ∧ cost P ≤ (d+1).choose 2+a) ∧
        ∃ C, makes M C ∧ shallow C h ∧ C.size ≤ 3*n*h+h*a := by
  intro n _ fits makes shallow d h hd hn hdh valid lost near cost defines limit misses M hV hM_eq F hnear e he
  exact PEqualNP.Outside.L_lib_1960_aux.main_theorem hd hn hdh hV hM_eq hnear e he
