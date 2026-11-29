import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66091
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x

def Good (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = stp (W gs x) g := by simp [W]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc, stp]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_len (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem mono (gs : List Gate) : (∀ g ∈ gs, Good g) → ∀ x y : List Bool, x.length = y.length →
    (∀ i, x.getD i false = true → y.getD i false = true) →
    ∀ i, (W gs x).getD i false = true → (W gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro _ x y _ h i hi; exact h i hi
  | append_singleton gs g ih =>
    intro hg x y hxy h i hi
    have IH := ih (fun g' h => hg g' (by simp [h])) x y hxy h
    have hgg : Good g := hg g (by simp)
    have hL : (W gs x).length = (W gs y).length := by rw [W_len, W_len, hxy]
    rw [W_snoc, stp] at hi ⊢
    rcases lt_trichotomy i (W gs x).length with h1 | h1 | h1
    · rw [getD_lt _ _ _ h1] at hi
      rw [getD_lt _ _ _ (hL ▸ h1)]
      exact IH i hi
    · rw [h1, getD_len] at hi
      rw [h1, hL, getD_len]
      rcases hgg.1 with ho | ho
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at hi ⊢
        exact fun j hj => IH j (hi j hj)
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at hi ⊢
        obtain ⟨j, hj, hj'⟩ := hi
        exact ⟨j, hj, IH j hj'⟩
    · rw [getD_big _ _ (by simp; omega)] at hi
      exact absurd hi (by simp)

def ro (v : Fin 5) : List Bool := List.replicate 5 false ++ List.ofFn (fun j : Fin 5 => decide (j = v))
def lo (u : Fin 5) : List Bool := List.ofFn (fun j : Fin 5 => decide (j = u)) ++ List.replicate 5 false

theorem agree1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ (u : ℕ) →
    (oneEach u v).getD i false = (ro v).getD i false := by decide +kernel
theorem agree2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ 5 + (v : ℕ) →
    (oneEach u v).getD i false = (lo u).getD i false := by decide +kernel
theorem below1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (ro v).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem below2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (lo u).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem oe_len : ∀ (u : Fin 5) (v : Fin 5), (oneEach u v).length = 10 := by decide +kernel
theorem ro_len : ∀ v : Fin 5, (ro v).length = 10 := by decide +kernel
theorem lo_len : ∀ v : Fin 5, (lo v).length = 10 := by decide +kernel

theorem below_of (x y : List Bool) (hx : x.length = 10)
    (h : ∀ i < 10, x.getD i false = true → y.getD i false = true) :
    ∀ i, x.getD i false = true → y.getD i false = true := by
  intro i hi
  by_cases h8 : i < 10
  · exact h i h8 hi
  · rw [getD_big _ _ (by omega)] at hi; exact absurd hi (by simp)

theorem row_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (u : Fin 5)
    (hu : (u : ℕ) ∉ D) : ∀ u' v, A u v = true → A u' v = true := by
  intro u' v h
  rw [← hrep u v, hD (oneEach u v) (ro v) (oe_len u v) (ro_len v) (fun i hi =>
    agree1 u v i (by simpa using hD8 hi) (fun h => hu (h ▸ hi)))] at h
  rw [← hrep u' v]
  exact mono C.gates hC (ro v) (oneEach u' v) (by rw [ro_len, oe_len])
    (below_of _ _ (ro_len v) (below1 u' v)) C.output h

theorem col_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (v : Fin 5)
    (hv : 5 + (v : ℕ) ∉ D) : ∀ v' u, A u v = true → A u v' = true := by
  intro v' u h
  rw [← hrep u v, hD (oneEach u v) (lo u) (oe_len u v) (lo_len u) (fun i hi =>
    agree2 u v i (by simpa using hD8 hi) (fun h => hv (h ▸ hi)))] at h
  rw [← hrep u v']
  exact mono C.gates hC (lo u) (oneEach u v') (by rw [lo_len, oe_len])
    (below_of _ _ (lo_len u) (below2 u v')) C.output h

lemma getD_other (l : List Bool) (b : Bool) (i : ℕ) (h : i ≠ l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  by_cases early : i < l.length
  · exact getD_lt l b i early
  · rw [getD_big _ _ (by simp; omega), getD_big _ _ (by omega)]

theorem support (gs : List Gate) (fit : ∀ g ∈ gs, Good g) (Q : Finset ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.range 10 ∧ D.card ≤ Q.card + gs.length ∧
      ∀ (x y : List Bool), x.length = 10 → y.length = 10 →
        (∀ i ∈ D, x.getD i false = y.getD i false) →
        ∀ w ∈ Q, (W gs x).getD w false = (W gs y).getD w false := by
  induction gs using List.reverseRecOn generalizing Q with
  | nil =>
      let D := Q.filter (· < 10)
      refine ⟨D, ?_, ?_, ?_⟩
      · intro i hi
        simpa only [Finset.mem_range] using (Finset.mem_filter.mp hi).2
      · simpa using Finset.card_le_card (Finset.filter_subset (s := Q) (· < 10))
      · intro x y lx ly agree i hi
        by_cases h : i < 10
        · exact agree i (Finset.mem_filter.mpr ⟨hi,h⟩)
        · change x.getD i false = y.getD i false
          rw [getD_big _ _ (by omega), getD_big _ _ (by omega)]
  | append_singleton gs g ih =>
      let k := 10 + gs.length
      let E := Q.erase k ∪ (if k ∈ Q then g.inputs.toFinset else ∅)
      have count : E.card ≤ Q.card + 1 := by
        dsimp only [E]
        split
        · rename_i present
          have ha := Finset.card_union_le (Q.erase k) g.inputs.toFinset
          have hb := Finset.card_erase_of_mem present
          have hc := List.toFinset_card_le g.inputs
          have hd := (fit g (by simp)).2
          have he := Finset.card_pos.mpr ⟨k, present⟩
          omega
        · simp only [Finset.union_empty]
          have := Finset.card_le_card (Finset.erase_subset k Q)
          omega
      obtain ⟨D, initial, size, det⟩ := ih (fun h hm => fit h (by simp [hm])) E
      refine ⟨D, initial, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro x y lx ly agree w hw
        have lenx : (W gs x).length = k := by simp [W_len, lx, k]
        have leny : (W gs y).length = k := by simp [W_len, ly, k]
        rw [W_snoc, W_snoc, stp, stp]
        by_cases h : w = k
        · rw [h, ← lenx, getD_len, lenx, ← leny, getD_len]
          congr 1
          apply List.map_congr_left
          intro i hi
          apply det x y lx ly agree i
          have present : k ∈ Q := h ▸ hw
          exact Finset.mem_union_right _ (by simp [present, hi])
        · rw [getD_other _ _ _ (by rwa [lenx]), getD_other _ _ _ (by rwa [leny])]
          exact det x y lx ly agree w (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨h, hw⟩))

def target (u v : Fin 5) : Bool := Nat.testBit 20429923 (5 * u.val + v.val)

def required : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9}

lemma rowNeeded : ∀ u : Fin 5, u.val ∈ required →
    ∃ u' v : Fin 5, target u v = true ∧ target u' v = false := by decide +kernel

lemma colNeeded : ∀ v : Fin 5, 5 + v.val ∈ required →
    ∃ v' u : Fin 5, target u v = true ∧ target u v' = false := by decide +kernel

lemma contradiction (C : Circuit) (legal : Monotone2 C) (short : C.size ≤ 6)
    (correct : Represents target C) : False := by
  have good : ∀ g ∈ C.gates, Good g := by
    intro g hg
    simpa [Good, Set.mem_insert_iff] using legal g hg
  obtain ⟨D, hD, size, det⟩ := support C.gates good {C.output}
  have detC : ∀ (x y : List Bool), x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y :=
    fun x y hx hy agree => det x y hx hy agree C.output (Finset.mem_singleton_self _)
  have under10 : ∀ i ∈ required, i < 10 := by decide +kernel
  have sub : required ⊆ D := by
    intro i hi
    by_contra absent
    have h10 := under10 i hi
    by_cases h5 : i < 5
    · obtain ⟨u', v, ht, hf⟩ := rowNeeded ⟨i,h5⟩ hi
      have conflict := row_in C good target correct D hD detC ⟨i,h5⟩ absent u' v ht
      rw [hf] at conflict
      cases conflict
    · have eq : 5 + (i - 5) = i := by omega
      obtain ⟨v', u, ht, hf⟩ := colNeeded ⟨i-5, by omega⟩ (by simpa only [eq] using hi)
      have conflict := col_in C good target correct D hD detC ⟨i-5, by omega⟩
        (by simpa only [eq] using absent) v' u ht
      rw [hf] at conflict
      cases conflict
  have enough := Finset.card_le_card sub
  have fixedCount : required.card = 8 := by decide
  rw [fixedCount] at enough
  simp only [Finset.card_singleton] at size
  change C.gates.length ≤ 6 at short
  omega

end PEqualNP.Outside.L_meta_66091

theorem PEqualNP.Outside.L_meta_66091 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20429923 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, allowed, _, short, correct⟩
  exact PEqualNP.Outside.L_meta_66091.contradiction C allowed short correct
