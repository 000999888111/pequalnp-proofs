import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61359

abbrev Point := Fin 5 × Fin 5
abbrev Wire := Set Point
abbrev Gate := Wire × Wire × Bool

def Row (s : Wire) : Prop := ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}

def Col (s : Wire) : Prop := ∃ a : Set (Fin 5), s = {p | p.2 ∈ a}

def inputs : Set Wire := {s | Row s ∨ Col s}

def value (g : Gate) : Wire := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Wire) (g : Gate) : Set Wire :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = value g}

def Pres (S : Finset Wire) (p q : Point) : Prop :=
  ∀ t ∈ S, p ∈ t → q ∈ t

-- A backward frontier increases by at most one when a new wire is replaced by its two inputs.
lemma pullStep (A : Set Wire) (g : Gate) (S : Finset Wire)
    (hS : ∀ t ∈ S, t ∈ step A g) :
    ∃ T : Finset Wire, (∀ t ∈ T, t ∈ A) ∧ T.card ≤ S.card + 1 ∧
      ∀ p q, Pres T p q → Pres S p q := by
  classical
  by_cases h : ∀ t ∈ S, t ∈ A
  · exact ⟨S, h, Nat.le_succ _, fun _ _ hp => hp⟩
  push Not at h
  obtain ⟨w, hw, hwa⟩ := h
  have hg := hS w hw
  change w ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ w = value g) at hg
  obtain ⟨h₁, h₂, hwv⟩ := hg.resolve_left hwa
  let T := insert g.1 (insert g.2.1 (S.erase w))
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | rfl | ⟨htw, htS⟩
    · exact h₁
    · exact h₂
    · have hx := hS t htS
      change t ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ t = value g) at hx
      exact hx.elim id (fun h => (htw (h.2.2.trans hwv.symm)).elim)
  · calc
      T.card ≤ (insert g.2.1 (S.erase w)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((S.erase w).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = S.card + 1 := by rw [Finset.card_erase_add_one hw]
  · intro p q hp t ht hpt
    by_cases htw : t = w
    · have hleft : p ∈ g.1 → q ∈ g.1 := hp _ (by simp [T])
      have hright : p ∈ g.2.1 → q ∈ g.2.1 := hp _ (by simp [T])
      rw [htw, hwv, value] at hpt ⊢
      split_ifs at hpt ⊢
      · exact ⟨hleft hpt.1, hright hpt.2⟩
      · exact hpt.imp hleft hright
    · exact hp t (by simp [T, htw, ht]) hpt

lemma pull (gs : List Gate) (A : Set Wire) (S : Finset Wire)
    (hS : ∀ t ∈ S, t ∈ gs.foldl step A) :
    ∃ T : Finset Wire, (∀ t ∈ T, t ∈ A) ∧ T.card ≤ S.card + gs.length ∧
      ∀ p q, Pres T p q → Pres S p q := by
  induction gs generalizing A S with
  | nil => exact ⟨S, hS, by simp, fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hu, huc, hup⟩ := ih (step A g) S hS
    obtain ⟨T, ht, htc, htp⟩ := pullStep A g U hu
    refine ⟨T, ht, ?_, fun p q h => hup p q (htp p q h)⟩
    simp only [List.length_cons]
    omega

def target : Wire := {p | Nat.testBit 30227681 (5 * p.1.val + p.2.val) = true}

-- (i, j, k): cell (i, k) is in the target and cell (j, k) is not (row i is not inside row j)
def rowW : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 3, 0), (0, 4, 0), (1, 0, 1), (1, 3, 0), (1, 4, 0), (2, 0, 1), (2, 1, 3), (2, 3, 0), (2, 4, 0), (3, 0, 1), (3, 1, 3), (3, 2, 4), (3, 4, 1), (4, 0, 2), (4, 1, 3), (4, 2, 4), (4, 3, 2)]

-- (k, l, i): cell (i, k) is in the target and cell (i, l) is not (column k is not inside column l)
def colW : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (1, 0, 3), (1, 2, 3), (1, 3, 1), (1, 4, 1), (2, 0, 4), (2, 1, 4), (2, 3, 1), (2, 4, 1), (3, 0, 3), (3, 1, 4), (3, 2, 3), (3, 4, 2), (4, 0, 3), (4, 1, 4), (4, 2, 3)]

lemma rowYes (w : Fin 5 × Fin 5 × Fin 5) (hw : w ∈ rowW) :
    ((w.1, w.2.2) : Point) ∈ target ∧ ((w.2.1, w.2.2) : Point) ∉ target := by
  fin_cases hw <;> simp only [target, Set.mem_setOf_eq] <;> decide

lemma colYes (w : Fin 5 × Fin 5 × Fin 5) (hw : w ∈ colW) :
    ((w.2.2, w.1) : Point) ∈ target ∧ ((w.2.2, w.2.1) : Point) ∉ target := by
  fin_cases hw <;> simp only [target, Set.mem_setOf_eq] <;> decide

def bits (a b c : Bool) : Fin 8 :=
  ⟨(if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0), by
    cases a <;> cases b <;> cases c <;> decide⟩

def below (a b : Fin 8) : Bool := a.val &&& b.val == a.val

lemma bitsForces : ∀ a b c x y z : Bool, below (bits a b c) (bits x y z) = true →
    (a = true → x = true) ∧ (b = true → y = true) ∧ (c = true → z = true) := by
  decide +kernel

def sel (a b c d e : Fin 8) (i : Fin 5) : Fin 8 :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else if i.val = 3 then d else e

def clashB (W : List (Fin 5 × Fin 5 × Fin 5)) (u : Fin 5 → Fin 8) : Bool :=
  W.any (fun w => below (u w.1) (u w.2.1))

-- Every way of giving the five lines a three-bit signature puts some listed pair in order.
lemma rowClash5 : ∀ a b c d e : Fin 8, clashB rowW (sel a b c d e) = true := by
  decide +kernel

lemma colClash5 : ∀ a b c d e : Fin 8, clashB colW (sel a b c d e) = true := by
  decide +kernel

lemma clashOf (W : List (Fin 5 × Fin 5 × Fin 5))
    (h5 : ∀ a b c d e : Fin 8, clashB W (sel a b c d e) = true) (u : Fin 5 → Fin 8) :
    ∃ w ∈ W, below (u w.1) (u w.2.1) = true := by
  have hu : u = sel (u 0) (u 1) (u 2) (u 3) (u 4) := by
    funext i
    fin_cases i <;> rfl
  have h := h5 (u 0) (u 1) (u 2) (u 3) (u 4)
  rw [← hu] at h
  exact List.any_eq_true.mp h

lemma coverThree {α : Type} (xs : List α) (zero : α) (h : xs.length ≤ 3)
    (x : α) (hx : x ∈ xs) :
    x = xs.getD 0 zero ∨ x = xs.getD 1 zero ∨ x = xs.getD 2 zero := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · simp at hx
  · exact Or.inl (by simpa using hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.imp id Or.inl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx
  · simp only [List.length_cons] at h
    omega

lemma smallClash (W : List (Fin 5 × Fin 5 × Fin 5))
    (hW : ∀ u : Fin 5 → Fin 8, ∃ w ∈ W, below (u w.1) (u w.2.1) = true)
    (F : Finset Wire) (hF : F.card ≤ 3) (eval : Wire → Fin 5 → Prop) :
    ∃ w ∈ W, ∀ t ∈ F, eval t w.1 → eval t w.2.1 := by
  classical
  let xs := F.toList
  let a := xs.getD 0 ∅
  let b := xs.getD 1 ∅
  let c := xs.getD 2 ∅
  let u (i : Fin 5) := bits (decide (eval a i)) (decide (eval b i)) (decide (eval c i))
  obtain ⟨w, hw, hu⟩ := hW u
  have hh := bitsForces (decide (eval a w.1)) (decide (eval b w.1)) (decide (eval c w.1))
    (decide (eval a w.2.1)) (decide (eval b w.2.1)) (decide (eval c w.2.1)) hu
  refine ⟨w, hw, fun t ht h => ?_⟩
  have ht' : t ∈ xs := Finset.mem_toList.mpr ht
  have hl : xs.length ≤ 3 := by simpa [xs] using hF
  have hc : t = a ∨ t = b ∨ t = c := coverThree xs ∅ hl t ht'
  rcases hc with rfl | rfl | rfl
  · exact of_decide_eq_true (hh.1 (decide_eq_true h))
  · exact of_decide_eq_true (hh.2.1 (decide_eq_true h))
  · exact of_decide_eq_true (hh.2.2 (decide_eq_true h))

lemma inputObstruction (F : Finset Wire) (hF : F.card ≤ 7) (hi : ∀ t ∈ F, t ∈ inputs)
    (hp : ∀ p q, Pres F p q → p ∈ target → q ∈ target) : False := by
  classical
  let R := F.filter Row
  let C := F.filter fun t => ¬ Row t
  have hdis : Disjoint R C := by
    apply Finset.disjoint_left.mpr
    intro t hr hc
    exact (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hr).2
  have hun : R ∪ C = F := by
    ext t
    by_cases ht : Row t <;> simp [R, C, ht]
  have hsum : R.card + C.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdis, hun]
  by_cases hR : R.card ≤ 3
  · obtain ⟨w, hw, hs⟩ := smallClash rowW (clashOf rowW rowClash5) R hR (fun t i => ((i, 0) : Point) ∈ t)
    obtain ⟨hyes, hno⟩ := rowYes w hw
    apply hno (hp _ _ ?_ hyes)
    intro t ht hp'
    by_cases hr : Row t
    · have h := hs t (Finset.mem_filter.mpr ⟨ht, hr⟩)
      obtain ⟨a, rfl⟩ := hr
      exact h hp'
    · have hc : Col t := (hi t ht).resolve_left hr
      obtain ⟨a, rfl⟩ := hc
      exact hp'
  · have hC : C.card ≤ 3 := by omega
    obtain ⟨w, hw, hs⟩ := smallClash colW (clashOf colW colClash5) C hC (fun t k => ((0, k) : Point) ∈ t)
    obtain ⟨hyes, hno⟩ := colYes w hw
    apply hno (hp _ _ ?_ hyes)
    intro t ht hp'
    by_cases hr : Row t
    · obtain ⟨a, rfl⟩ := hr
      exact hp'
    · have h := hs t (Finset.mem_filter.mpr ⟨ht, hr⟩)
      have hc : Col t := (hi t ht).resolve_left hr
      obtain ⟨a, rfl⟩ := hc
      exact h hp'

lemma main (gs : List Gate) (hlen : gs.length ≤ 6) (h : target ∈ gs.foldl step inputs) : False := by
  classical
  have hS : ∀ t ∈ ({target} : Finset Wire), t ∈ gs.foldl step inputs := by
    simpa using h
  obtain ⟨F, hi, hc, hp⟩ := pull gs inputs {target} hS
  have hF : F.card ≤ 7 := by
    rw [Finset.card_singleton] at hc
    omega
  exact inputObstruction F hF hi (fun p q hr => hp p q hr target (by simp))

end PEqualNP.Outside.L_meta_61359

theorem PEqualNP.Outside.L_meta_61359 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30227681 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, h⟩
  exact PEqualNP.Outside.L_meta_61359.main gs (by omega) h
