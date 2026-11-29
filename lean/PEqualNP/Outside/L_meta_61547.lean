import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_61547

def targetM : ℕ := 26957187
def fullMask : ℕ := 33554431
def targetInv : ℕ := 6597244

lemma testBit_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

lemma testBit_of_lt_pow_ge {x n k : ℕ} (hx : x < 2 ^ n) (hk : n ≤ k) : x.testBit k = false :=
  testBit_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

lemma foldl_or_bit_lt (l : List ℕ) (f : ℕ → Bool) (n : ℕ) (hl : ∀ i ∈ l, i < n) :
    ∀ acc < 2 ^ n, l.foldl (fun a i => if f i then a ||| (1 <<< i) else a) acc < 2 ^ n := by
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun i hi => hl i (List.mem_cons_of_mem x hi))
    split_ifs
    · apply Nat.or_lt_two_pow hacc
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) (hl x (List.mem_cons_self ..))
    · exact hacc

lemma foldl_or_bit (l : List ℕ) (f : ℕ → Bool) (acc : ℕ) (k : ℕ) :
    (l.foldl (fun a i => if f i then a ||| (1 <<< i) else a) acc).testBit k =
      (acc.testBit k || (l.any (fun i => decide (i = k) && f i))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hfx : f x = true
    · simp only [hfx, ↓reduceIte, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hxk : x = k
      · subst hxk; simp
      · have hne : decide (x = k) = false := by simp [hxk]
        rw [hne, Bool.false_or]
        cases hgx : decide (k ≥ x) with
        | false => simp
        | true =>
          have hgx' : k ≥ x := of_decide_eq_true hgx
          have htb : (1 : ℕ).testBit (k - x) = false := by
            apply testBit_of_lt_pow
            have h1 : 1 ≤ k - x := by omega
            have h2 : 2 ^ 1 ≤ 2 ^ (k - x) := Nat.pow_le_pow_right (by omega) h1
            omega
          simp [htb]
    · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
      simp [hfx']

def rowMask (r : ℕ) : ℕ :=
  (List.range 5).foldl (fun acc i => if r.testBit i then acc ||| (31 <<< (5 * i)) else acc) 0

def colMask (c : ℕ) : ℕ :=
  (List.range 5).foldl (fun acc j => if c.testBit j then acc ||| (1082401 <<< j) else acc) 0

def maskOf (f : Fin 5 × Fin 5 → Bool) : ℕ :=
  (List.range 25).foldl (fun acc k =>
    if (if h : k < 25 then f (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩) else false)
    then acc ||| (1 <<< k) else acc) 0

lemma testBit_maskOf (f : Fin 5 × Fin 5 → Bool) (p : Fin 5 × Fin 5) :
    (maskOf f).testBit (5 * p.1.val + p.2.val) = f p := by
  have hk : 5 * p.1.val + p.2.val < 25 := by omega
  unfold maskOf
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hfp : f p with
  | true =>
    rw [List.any_eq_true]
    refine ⟨5 * p.1.val + p.2.val, List.mem_range.mpr hk, ?_⟩
    simp only [decide_true, Bool.true_and, hk, ↓reduceDIte]
    have h1 : (5 * p.1.val + p.2.val) / 5 = p.1.val := by omega
    have h2 : (5 * p.1.val + p.2.val) % 5 = p.2.val := by omega
    convert hfp using 2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨i, _, hi⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨rfl, hfi⟩ := hi
    simp only [hk, ↓reduceDIte] at hfi
    have h1 : (5 * p.1.val + p.2.val) / 5 = p.1.val := by omega
    have h2 : (5 * p.1.val + p.2.val) % 5 = p.2.val := by omega
    have heq : (⟨(5 * p.1.val + p.2.val) / 5, by omega⟩, ⟨(5 * p.1.val + p.2.val) % 5, by omega⟩) = p :=
      Prod.ext (Fin.ext h1) (Fin.ext h2)
    rw [heq, hfp] at hfi
    exact Bool.noConfusion hfi

lemma maskOf_lt (f : Fin 5 × Fin 5 → Bool) : maskOf f < 2 ^ 25 :=
  foldl_or_bit_lt (List.range 25) _ 25 (fun _ hi => List.mem_range.mp hi) 0 (by decide)

lemma testBit_maskOf_ge (f : Fin 5 × Fin 5 → Bool) {k : ℕ} (hk : 25 ≤ k) :
    (maskOf f).testBit k = false :=
  testBit_of_lt_pow_ge (maskOf_lt f) hk

lemma maskOf_eq_of_testBit (x y : ℕ)
    (h1 : ∀ k < 25, x.testBit k = y.testBit k)
    (h2 : ∀ k, 25 ≤ k → x.testBit k = false)
    (h3 : ∀ k, 25 ≤ k → y.testBit k = false) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 25
  · exact h1 k hk
  · rw [h2 k (by omega), h3 k (by omega)]

lemma maskOf_and (f g : Fin 5 × Fin 5 → Bool) :
    maskOf (fun p => f p && g p) = maskOf f &&& maskOf g := by
  apply maskOf_eq_of_testBit
  · intro k hk
    have hp : 5 * (k / 5) + k % 5 = k := by omega
    rw [Nat.testBit_and]
    have h1 := testBit_maskOf (fun p => f p && g p) (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    have h2 := testBit_maskOf f (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    have h3 := testBit_maskOf g (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    simp only [hp] at h1 h2 h3
    rw [h1, h2, h3]
  · intro k hk; exact testBit_maskOf_ge _ hk
  · intro k hk; rw [Nat.testBit_and, testBit_maskOf_ge _ hk, Bool.false_and]

lemma maskOf_or (f g : Fin 5 × Fin 5 → Bool) :
    maskOf (fun p => f p || g p) = maskOf f ||| maskOf g := by
  apply maskOf_eq_of_testBit
  · intro k hk
    have hp : 5 * (k / 5) + k % 5 = k := by omega
    rw [Nat.testBit_or]
    have h1 := testBit_maskOf (fun p => f p || g p) (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    have h2 := testBit_maskOf f (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    have h3 := testBit_maskOf g (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    simp only [hp] at h1 h2 h3
    rw [h1, h2, h3]
  · intro k hk; exact testBit_maskOf_ge _ hk
  · intro k hk; rw [Nat.testBit_or, testBit_maskOf_ge _ hk, testBit_maskOf_ge _ hk, Bool.false_or]

noncomputable def bitOf (S : Set (Fin 5 × Fin 5)) (p : Fin 5 × Fin 5) : Bool :=
  @decide (p ∈ S) (Classical.propDecidable _)

noncomputable def toMask (S : Set (Fin 5 × Fin 5)) : ℕ := maskOf (bitOf S)

lemma toMask_inter (S T : Set (Fin 5 × Fin 5)) : toMask (S ∩ T) = toMask S &&& toMask T := by
  unfold toMask
  rw [← maskOf_and]
  congr 1
  funext p
  simp only [bitOf, Set.mem_inter_iff]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht]

lemma toMask_union (S T : Set (Fin 5 × Fin 5)) : toMask (S ∪ T) = toMask S ||| toMask T := by
  unfold toMask
  rw [← maskOf_or]
  congr 1
  funext p
  simp only [bitOf, Set.mem_union]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs, ht]

lemma toMask_target :
    toMask {p : Fin 5 × Fin 5 | Nat.testBit 26957187 (5 * p.1.val + p.2.val) = true} = targetM := by
  apply maskOf_eq_of_testBit
  · intro k hk
    have hp : 5 * (k / 5) + k % 5 = k := by omega
    have h1 := testBit_maskOf (bitOf {p : Fin 5 × Fin 5 | Nat.testBit 26957187 (5 * p.1.val + p.2.val) = true})
      (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    simp only [hp] at h1
    rw [toMask, h1]
    simp only [bitOf, Set.mem_setOf_eq, hp, targetM]
    cases htb : Nat.testBit 26957187 k <;> simp
  · intro k hk; exact testBit_maskOf_ge _ hk
  · intro k hk; exact testBit_of_lt_pow_ge (by decide : targetM < 2 ^ 25) hk

lemma rowMask_testBit : ∀ r : Fin 32, ∀ i j : Fin 5,
    (rowMask r.val).testBit (5 * i.val + j.val) = r.val.testBit i.val := by
  decide

lemma rowMask_lt : ∀ r : Fin 32, rowMask r.val < 2 ^ 25 := by
  decide

lemma colMask_testBit : ∀ c : Fin 32, ∀ i j : Fin 5,
    (colMask c.val).testBit (5 * i.val + j.val) = c.val.testBit j.val := by
  decide

lemma colMask_lt : ∀ c : Fin 32, colMask c.val < 2 ^ 25 := by
  decide

def enc5 (f : Fin 5 → Bool) : ℕ :=
  (List.range 5).foldl (fun acc i =>
    if (if h : i < 5 then f ⟨i, h⟩ else false) then acc ||| (1 <<< i) else acc) 0

lemma testBit_enc5 (f : Fin 5 → Bool) (i : Fin 5) : (enc5 f).testBit i.val = f i := by
  unfold enc5
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hfi : f i with
  | true =>
    rw [List.any_eq_true]
    exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [i.isLt, hfi]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨k, _, hk⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨rfl, hfk⟩ := hk
    simp only [i.isLt, ↓reduceDIte, Fin.eta, hfi] at hfk
    exact Bool.noConfusion hfk

lemma enc5_lt (f : Fin 5 → Bool) : enc5 f < 32 :=
  foldl_or_bit_lt (List.range 5) _ 5 (fun _ hi => List.mem_range.mp hi) 0 (by decide)

lemma toMask_row (a : Set (Fin 5)) : ∃ r < 32, toMask {p : Fin 5 × Fin 5 | p.1 ∈ a} = rowMask r := by
  let f : Fin 5 → Bool := fun i => @decide (i ∈ a) (Classical.propDecidable _)
  refine ⟨enc5 f, enc5_lt f, ?_⟩
  apply maskOf_eq_of_testBit
  · intro k hk
    have hp : 5 * (k / 5) + k % 5 = k := by omega
    have h1 := testBit_maskOf (bitOf {p : Fin 5 × Fin 5 | p.1 ∈ a}) (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    simp only [hp] at h1
    rw [toMask, h1]
    have h2 := rowMask_testBit ⟨enc5 f, enc5_lt f⟩ ⟨k / 5, by omega⟩ ⟨k % 5, by omega⟩
    simp only [hp] at h2
    rw [h2]
    exact (testBit_enc5 f ⟨k / 5, by omega⟩).symm
  · intro k hk; exact testBit_maskOf_ge _ hk
  · intro k hk; exact testBit_of_lt_pow_ge (rowMask_lt ⟨enc5 f, enc5_lt f⟩) hk

lemma toMask_col (b : Set (Fin 5)) : ∃ c < 32, toMask {p : Fin 5 × Fin 5 | p.2 ∈ b} = colMask c := by
  let f : Fin 5 → Bool := fun j => @decide (j ∈ b) (Classical.propDecidable _)
  refine ⟨enc5 f, enc5_lt f, ?_⟩
  apply maskOf_eq_of_testBit
  · intro k hk
    have hp : 5 * (k / 5) + k % 5 = k := by omega
    have h1 := testBit_maskOf (bitOf {p : Fin 5 × Fin 5 | p.2 ∈ b}) (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    simp only [hp] at h1
    rw [toMask, h1]
    have h2 := colMask_testBit ⟨enc5 f, enc5_lt f⟩ ⟨k / 5, by omega⟩ ⟨k % 5, by omega⟩
    simp only [hp] at h2
    rw [h2]
    exact (testBit_enc5 f ⟨k % 5, by omega⟩).symm
  · intro k hk; exact testBit_maskOf_ge _ hk
  · intro k hk; exact testBit_of_lt_pow_ge (colMask_lt ⟨enc5 f, enc5_lt f⟩) hk

def bop (a b : ℕ) : Finset ℕ := {a &&& b, a ||| b}

def build (goal : ℕ) : ℕ → Finset ℕ → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build goal k av ∨
      (∃ a ∈ av, ∃ b ∈ av, ∃ z ∈ bop a b, build goal k (insert z av))

def live (goal : ℕ) : ℕ → Finset ℕ → Prop
  | 0, s => s = {goal}
  | k + 1, s => live goal k s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset ℕ, s = insert a (insert b rest) ∧ live goal k (insert z rest))

theorem compress {goal : ℕ} {k : ℕ} {av : Finset ℕ} (h : build goal k av) :
    ∃ s ⊆ av, live goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {goal : ℕ} {k : ℕ} {s : Finset ℕ} (h : live goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      omega

theorem live_separates {goal : ℕ} (D : ℕ → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset ℕ} (h : live goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem build_mono {goal : ℕ} {k : ℕ} {av : Finset ℕ} (h : build goal k av) :
    ∀ j, k ≤ j → build goal j av := by
  intro j hj
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma foldl_to_build (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool)) :
    ∀ (A : Set (Set (Fin 5 × Fin 5))) (av : Finset ℕ) (z : Set (Fin 5 × Fin 5)),
    (∀ x ∈ A, toMask x ∈ av) →
    z ∈ gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {w | g.1 ∈ A ∧ g.2.1 ∈ A ∧ w = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      A →
    build (toMask z) gs.length av := by
  induction gs with
  | nil =>
    intro A av z hA hz
    exact hA z hz
  | cons g gs ih =>
    intro A av z hA hz
    simp only [List.foldl_cons, List.length_cons] at hz ⊢
    by_cases hg : g.1 ∈ A ∧ g.2.1 ∈ A
    · let zv := if g.2.2 then toMask g.1 &&& toMask g.2.1 else toMask g.1 ||| toMask g.2.1
      have hzv : zv ∈ bop (toMask g.1) (toMask g.2.1) := by
        cases hgb : g.2.2 <;> simp [zv, bop, hgb]
      refine Or.inr ⟨toMask g.1, hA g.1 hg.1, toMask g.2.1, hA g.2.1 hg.2, zv, hzv, ?_⟩
      apply ih _ (insert zv av) z _ hz
      intro x hx
      rcases hx with hx | ⟨_, _, rfl⟩
      · exact Finset.mem_insert_of_mem (hA x hx)
      · apply Finset.mem_insert.mpr
        left
        cases hgb : g.2.2
        · simp [zv, hgb, toMask_union]
        · simp [zv, hgb, toMask_inter]
    · refine Or.inl ?_
      apply ih _ av z _ hz
      intro x hx
      rcases hx with hx | ⟨h1, h2, _⟩
      · exact hA x hx
      · exact False.elim (hg ⟨h1, h2⟩)

inductive Tree where
  | leaf (v : ℕ)
  | node (isAnd : Bool) (l r : Tree)

def Tree.eval : Tree → ℕ
  | .leaf v => v
  | .node true l r => l.eval &&& r.eval
  | .node false l r => l.eval ||| r.eval

def Tree.leaves : Tree → Finset ℕ
  | .leaf v => {v}
  | .node _ l r => l.leaves ∪ r.leaves

def Tree.readOnce : Tree → Prop
  | .leaf _ => True
  | .node _ l r => l.readOnce ∧ r.readOnce ∧ Disjoint l.leaves r.leaves

def Tree.subst (t : Tree) (z : ℕ) (sub : Tree) : Tree :=
  match t with
  | .leaf v => if v = z then sub else .leaf v
  | .node op l r => .node op (l.subst z sub) (r.subst z sub)

lemma Tree.subst_eval (t sub : Tree) (z : ℕ) (h : sub.eval = z) :
    (t.subst z sub).eval = t.eval := by
  induction t with
  | leaf v =>
    unfold Tree.subst
    split_ifs with hv
    · subst hv; exact h
    · rfl
  | node op l r ihl ihr =>
    cases op <;> simp [Tree.subst, Tree.eval, ihl, ihr]

lemma Tree.subst_not_mem (t sub : Tree) (z : ℕ) (hz : z ∉ t.leaves) :
    t.subst z sub = t := by
  induction t with
  | leaf v =>
    simp only [Tree.leaves, Finset.mem_singleton] at hz
    simp [Tree.subst, Ne.symm hz]
  | node op l r ihl ihr =>
    simp only [Tree.leaves, Finset.mem_union, not_or] at hz
    simp [Tree.subst, ihl hz.1, ihr hz.2]

lemma Tree.subst_leaves (t sub : Tree) (z : ℕ) (hro : t.readOnce) (hz : z ∈ t.leaves) :
    (t.subst z sub).leaves = t.leaves.erase z ∪ sub.leaves := by
  induction t with
  | leaf v =>
    simp only [Tree.leaves, Finset.mem_singleton] at hz
    subst hz
    simp [Tree.subst, Tree.leaves]
  | node op l r ihl ihr =>
    obtain ⟨hrol, hror, hdisj⟩ := hro
    simp only [Tree.leaves, Finset.mem_union] at hz
    rcases hz with hzl | hzr
    · have hznotr : z ∉ r.leaves := Finset.disjoint_left.mp hdisj hzl
      rw [Tree.subst, Tree.leaves, ihl hrol hzl, Tree.subst_not_mem r sub z hznotr]
      ext x
      simp only [Tree.leaves, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ((⟨hne, hxl⟩ | hxs) | hxr)
        · exact Or.inl ⟨hne, Or.inl hxl⟩
        · exact Or.inr hxs
        · exact Or.inl ⟨fun h => hznotr (h ▸ hxr), Or.inr hxr⟩
      · rintro (⟨hne, hxl | hxr⟩ | hxs)
        · exact Or.inl (Or.inl ⟨hne, hxl⟩)
        · exact Or.inr hxr
        · exact Or.inl (Or.inr hxs)
    · have hznotl : z ∉ l.leaves := Finset.disjoint_right.mp hdisj hzr
      rw [Tree.subst, Tree.leaves, ihr hror hzr, Tree.subst_not_mem l sub z hznotl]
      ext x
      simp only [Tree.leaves, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (hxl | (⟨hne, hxr⟩ | hxs))
        · exact Or.inl ⟨fun h => hznotl (h ▸ hxl), Or.inl hxl⟩
        · exact Or.inl ⟨hne, Or.inr hxr⟩
        · exact Or.inr hxs
      · rintro (⟨hne, hxl | hxr⟩ | hxs)
        · exact Or.inl hxl
        · exact Or.inr (Or.inl ⟨hne, hxr⟩)
        · exact Or.inr (Or.inr hxs)

lemma Tree.subst_readOnce (t sub : Tree) (z : ℕ) (hro : t.readOnce) (hsub : sub.readOnce)
    (hdisj : Disjoint (t.leaves.erase z) sub.leaves) :
    (t.subst z sub).readOnce := by
  induction t with
  | leaf v =>
    unfold Tree.subst
    split_ifs
    · exact hsub
    · trivial
  | node op l r ihl ihr =>
    obtain ⟨hrol, hror, hlr⟩ := hro
    have hdl : Disjoint (l.leaves.erase z) sub.leaves :=
      hdisj.mono_left (Finset.erase_subset_erase z Finset.subset_union_left)
    have hdr : Disjoint (r.leaves.erase z) sub.leaves :=
      hdisj.mono_left (Finset.erase_subset_erase z Finset.subset_union_right)
    refine ⟨ihl hrol hdl, ihr hror hdr, ?_⟩
    by_cases hzl : z ∈ l.leaves
    · have hznotr : z ∉ r.leaves := Finset.disjoint_left.mp hlr hzl
      rw [Tree.subst_leaves l sub z hrol hzl, Tree.subst_not_mem r sub z hznotr]
      rw [Finset.disjoint_union_left]
      refine ⟨hlr.mono_left (Finset.erase_subset z _), ?_⟩
      have hreq : r.leaves = r.leaves.erase z := (Finset.erase_eq_of_notMem hznotr).symm
      rw [hreq]
      exact hdr.symm
    · rw [Tree.subst_not_mem l sub z hzl]
      by_cases hzr : z ∈ r.leaves
      · rw [Tree.subst_leaves r sub z hror hzr, Finset.disjoint_union_right]
        refine ⟨hlr.mono_right (Finset.erase_subset z _), ?_⟩
        have hleq : l.leaves = l.leaves.erase z := (Finset.erase_eq_of_notMem hzl).symm
        rw [hleq]
        exact hdl
      · rw [Tree.subst_not_mem r sub z hzr]
        exact hlr

theorem live_tight_tree {goal : ℕ} {k : ℕ} {s : Finset ℕ}
    (h : live goal k s) (hc : s.card = k + 1) :
    ∃ t : Tree, t.readOnce ∧ t.leaves = s ∧ t.eval = goal := by
  induction k generalizing s with
  | zero =>
    change s = {goal} at h
    exact ⟨.leaf goal, trivial, by simp [Tree.leaves, h], rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard_rest : rest.card = k := by omega
      have hcard_z : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzrest]; omega
      have ha_not : a ∉ insert b rest := by
        by_contra hm
        rw [Finset.insert_eq_of_mem hm] at hc
        omega
      have hab : a ≠ b := fun h => ha_not (by simp [h])
      have ha_rest : a ∉ rest := fun h => ha_not (by simp [h])
      have hb_rest : b ∉ rest := by
        by_contra hm
        rw [Finset.card_insert_of_notMem ha_not, Finset.insert_eq_of_mem hm] at hc
        omega
      obtain ⟨t', hro', hlv', hev'⟩ := ih tail hcard_z
      have hop : z = (a &&& b) ∨ z = (a ||| b) := by
        simpa [bop] using hz
      let isAnd : Bool := decide (z = (a &&& b))
      let sub : Tree := .node isAnd (.leaf a) (.leaf b)
      have hsub_eval : sub.eval = z := by
        rcases hop with rfl | rfl
        · simp [sub, isAnd, Tree.eval]
        · by_cases heq : (a ||| b) = (a &&& b) <;> simp [sub, isAnd, Tree.eval, heq]
      have hsub_ro : sub.readOnce := by
        simp [sub, Tree.readOnce, Tree.leaves, hab]
      have hsub_lv : sub.leaves = {a, b} := by
        ext x; simp [sub, Tree.leaves]
      have hz_in : z ∈ t'.leaves := by rw [hlv']; simp
      have herase : t'.leaves.erase z = rest := by
        rw [hlv', Finset.erase_insert hzrest]
      have hdisj : Disjoint (t'.leaves.erase z) sub.leaves := by
        rw [herase, hsub_lv, Finset.disjoint_right]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      refine ⟨t'.subst z sub, Tree.subst_readOnce t' sub z hro' hsub_ro hdisj, ?_, ?_⟩
      · rw [Tree.subst_leaves t' sub z hro' hz_in, herase, hsub_lv]
        ext x; simp
      · rw [Tree.subst_eval t' sub z hsub_eval, hev']

def baseSet : Finset ℕ := ((List.range 32).map rowMask ++ (List.range 32).map colMask).toFinset
def rowBase : Finset ℕ := ((List.range 30).map (fun r => rowMask (r + 1))).toFinset
def colBase : Finset ℕ := ((List.range 30).map (fun c => colMask (c + 1))).toFinset

lemma disjoint_rowBase_colBase : Disjoint rowBase colBase := by decide +kernel

lemma base_row_const : ∀ w ∈ baseSet, w ∉ rowBase →
    ∀ i1 i2 j : Fin 5, w.testBit (5 * i1.val + j.val) = w.testBit (5 * i2.val + j.val) := by
  decide +kernel

lemma base_col_const : ∀ w ∈ baseSet, w ∉ colBase →
    ∀ i j1 j2 : Fin 5, w.testBit (5 * i.val + j1.val) = w.testBit (5 * i.val + j2.val) := by
  decide +kernel

lemma rowBase_const_col : ∀ w ∈ rowBase,
    ∀ i j : Fin 5, w.testBit (5 * i.val + j.val) = w.testBit (5 * i.val) := by
  decide +kernel

lemma colBase_const_row : ∀ w ∈ colBase,
    ∀ i j : Fin 5, w.testBit (5 * i.val + j.val) = w.testBit j.val := by
  decide +kernel

lemma base_lt : ∀ w ∈ baseSet, w < 2 ^ 25 := by decide +kernel

lemma tree_eval_lt (t : Tree) (ht : t.leaves ⊆ baseSet) : t.eval < 2 ^ 25 := by
  induction t with
  | leaf v =>
    exact base_lt v (ht (by simp [Tree.leaves]))
  | node op l r ihl ihr =>
    simp only [Tree.leaves, Finset.union_subset_iff] at ht
    have hl := ihl ht.1
    have hr := ihr ht.2
    cases op
    · simp only [Tree.eval]
      exact Nat.or_lt_two_pow hl hr
    · simp only [Tree.eval]
      exact lt_of_le_of_lt Nat.and_le_left hl

lemma tree_mono_row (t : Tree) (ht : t.leaves ⊆ baseSet) (i1 i2 : Fin 5)
    (hR : ∀ w ∈ t.leaves ∩ rowBase, w.testBit (5 * i1.val) = true → w.testBit (5 * i2.val) = true) :
    ∀ j : Fin 5, t.eval.testBit (5 * i1.val + j.val) = true →
      t.eval.testBit (5 * i2.val + j.val) = true := by
  induction t with
  | leaf v =>
    intro j hv
    simp only [Tree.eval] at hv ⊢
    have hvb : v ∈ baseSet := ht (by simp [Tree.leaves])
    by_cases hvr : v ∈ rowBase
    · have h1 := rowBase_const_col v hvr i1 j
      have h2 := rowBase_const_col v hvr i2 j
      rw [h1] at hv
      rw [h2]
      exact hR v (Finset.mem_inter.mpr ⟨by simp [Tree.leaves], hvr⟩) hv
    · have hc := base_row_const v hvb hvr i1 i2 j
      rw [← hc]
      exact hv
  | node op l r ihl ihr =>
    simp only [Tree.leaves, Finset.union_subset_iff] at ht
    have hRl : ∀ w ∈ l.leaves ∩ rowBase, w.testBit (5 * i1.val) = true → w.testBit (5 * i2.val) = true :=
      fun w hw => hR w (Finset.mem_inter.mpr ⟨by simp [Tree.leaves, (Finset.mem_inter.mp hw).1], (Finset.mem_inter.mp hw).2⟩)
    have hRr : ∀ w ∈ r.leaves ∩ rowBase, w.testBit (5 * i1.val) = true → w.testBit (5 * i2.val) = true :=
      fun w hw => hR w (Finset.mem_inter.mpr ⟨by simp [Tree.leaves, (Finset.mem_inter.mp hw).1], (Finset.mem_inter.mp hw).2⟩)
    intro j hv
    cases op
    · simp only [Tree.eval, Nat.testBit_or, Bool.or_eq_true] at hv ⊢
      rcases hv with h | h
      · exact Or.inl (ihl ht.1 hRl j h)
      · exact Or.inr (ihr ht.2 hRr j h)
    · simp only [Tree.eval, Nat.testBit_and, Bool.and_eq_true] at hv ⊢
      exact ⟨ihl ht.1 hRl j hv.1, ihr ht.2 hRr j hv.2⟩

lemma tree_mono_col (t : Tree) (ht : t.leaves ⊆ baseSet) (j1 j2 : Fin 5)
    (hC : ∀ w ∈ t.leaves ∩ colBase, w.testBit j1.val = true → w.testBit j2.val = true) :
    ∀ i : Fin 5, t.eval.testBit (5 * i.val + j1.val) = true →
      t.eval.testBit (5 * i.val + j2.val) = true := by
  induction t with
  | leaf v =>
    intro i hv
    simp only [Tree.eval] at hv ⊢
    have hvb : v ∈ baseSet := ht (by simp [Tree.leaves])
    by_cases hvc : v ∈ colBase
    · have h1 := colBase_const_row v hvc i j1
      have h2 := colBase_const_row v hvc i j2
      rw [h1] at hv
      rw [h2]
      exact hC v (Finset.mem_inter.mpr ⟨by simp [Tree.leaves], hvc⟩) hv
    · have hc := base_col_const v hvb hvc i j1 j2
      rw [← hc]
      exact hv
  | node op l r ihl ihr =>
    simp only [Tree.leaves, Finset.union_subset_iff] at ht
    have hCl : ∀ w ∈ l.leaves ∩ colBase, w.testBit j1.val = true → w.testBit j2.val = true :=
      fun w hw => hC w (Finset.mem_inter.mpr ⟨by simp [Tree.leaves, (Finset.mem_inter.mp hw).1], (Finset.mem_inter.mp hw).2⟩)
    have hCr : ∀ w ∈ r.leaves ∩ colBase, w.testBit j1.val = true → w.testBit j2.val = true :=
      fun w hw => hC w (Finset.mem_inter.mpr ⟨by simp [Tree.leaves, (Finset.mem_inter.mp hw).1], (Finset.mem_inter.mp hw).2⟩)
    intro i hv
    cases op
    · simp only [Tree.eval, Nat.testBit_or, Bool.or_eq_true] at hv ⊢
      rcases hv with h | h
      · exact Or.inl (ihl ht.1 hCl i h)
      · exact Or.inr (ihr ht.2 hCr i h)
    · simp only [Tree.eval, Nat.testBit_and, Bool.and_eq_true] at hv ⊢
      exact ⟨ihl ht.1 hCl i hv.1, ihr ht.2 hCr i hv.2⟩

def rowVec (X : ℕ) (i : Fin 5) : ℕ := (X >>> (5 * i.val)) &&& 31
def colVec (X : ℕ) (j : Fin 5) : ℕ :=
  (List.range 5).foldl (fun acc i => if X.testBit (5 * i + j.val) then acc ||| (1 <<< i) else acc) 0

lemma rowVec_le_iff (X : ℕ) (i1 i2 : Fin 5) :
    (rowVec X i1 &&& rowVec X i2) = rowVec X i1 ↔
      ∀ j : Fin 5, X.testBit (5 * i1.val + j.val) = true → X.testBit (5 * i2.val + j.val) = true := by
  constructor
  · intro h j hj
    have htb := congrArg (fun n => n.testBit j.val) h
    simp only [rowVec, Nat.testBit_and, Nat.testBit_shiftRight] at htb
    have h31 : (31 : ℕ).testBit j.val = true := by fin_cases j <;> decide
    simp only [h31, Bool.and_true] at htb
    rw [hj] at htb
    simpa using htb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [rowVec, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 5
    · have h31 : (31 : ℕ).testBit k = true := by
        have : ∀ m : Fin 5, (31 : ℕ).testBit m.val = true := by decide
        exact this ⟨k, hk⟩
      simp only [h31, Bool.and_true]
      cases h1 : X.testBit (5 * i1.val + k) with
      | false => simp
      | true =>
        have h2 := h ⟨k, hk⟩ h1
        simp [h2]
    · have h31 : (31 : ℕ).testBit k = false :=
        testBit_of_lt_pow_ge (by decide : (31 : ℕ) < 2 ^ 5) (by omega)
      simp [h31]

lemma colVec_testBit (X : ℕ) (j : Fin 5) (i : Fin 5) :
    (colVec X j).testBit i.val = X.testBit (5 * i.val + j.val) := by
  unfold colVec
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases htb : X.testBit (5 * i.val + j.val) with
  | true =>
    rw [List.any_eq_true]
    exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [htb]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨k, _, hk⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨rfl, h2⟩ := hk
    rw [htb] at h2
    exact Bool.noConfusion h2

lemma colVec_testBit_ge (X : ℕ) (j : Fin 5) {k : ℕ} (hk : 5 ≤ k) :
    (colVec X j).testBit k = false :=
  testBit_of_lt_pow_ge (foldl_or_bit_lt (List.range 5) _ 5 (fun _ hi => List.mem_range.mp hi) 0 (by decide)) hk

lemma colVec_le_iff (X : ℕ) (j1 j2 : Fin 5) :
    (colVec X j1 &&& colVec X j2) = colVec X j1 ↔
      ∀ i : Fin 5, X.testBit (5 * i.val + j1.val) = true → X.testBit (5 * i.val + j2.val) = true := by
  constructor
  · intro h i hi
    have htb := congrArg (fun n => n.testBit i.val) h
    rw [Nat.testBit_and, colVec_testBit, colVec_testBit, hi] at htb
    simpa using htb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 5
    · rw [colVec_testBit X j1 ⟨k, hk⟩, colVec_testBit X j2 ⟨k, hk⟩]
      cases h1 : X.testBit (5 * k + j1.val) with
      | false => simp
      | true =>
        have h2 := h ⟨k, hk⟩ h1
        simp [h2]
    · rw [colVec_testBit_ge X j1 (by omega), colVec_testBit_ge X j2 (by omega), Bool.false_and]

def codeOf (L : List ℕ) (p : ℕ → Fin 5 → Bool) (i : Fin 5) : ℕ :=
  (List.range L.length).foldl (fun acc k =>
    if p (L.getD k 0) i then acc ||| (1 <<< k) else acc) 0

lemma codeOf_testBit (L : List ℕ) (p : ℕ → Fin 5 → Bool) (i : Fin 5) (k : ℕ) :
    (codeOf L p i).testBit k = (decide (k < L.length) && p (L.getD k 0) i) := by
  unfold codeOf
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hk : k < L.length
  · simp only [hk, decide_true, Bool.true_and]
    cases hp : p (L.getD k 0) i with
    | true =>
      rw [List.any_eq_true]
      exact ⟨k, List.mem_range.mpr hk, by simp only [decide_true, Bool.true_and]; exact hp⟩
    | false =>
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨m, _, hm⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨rfl, h2⟩ := hm
      rw [hp] at h2
      exact Bool.noConfusion h2
  · simp only [hk, decide_false, Bool.false_and]
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨m, hm, h2⟩ := h
    rw [List.mem_range] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    omega

lemma codeOf_lt (L : List ℕ) (p : ℕ → Fin 5 → Bool) (i : Fin 5) :
    codeOf L p i < 2 ^ L.length :=
  foldl_or_bit_lt (List.range L.length) _ L.length (fun _ hi => List.mem_range.mp hi) 0 (Nat.two_pow_pos L.length)

lemma getD_eq_getElem_nat (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    L.getD k 0 = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

lemma codeOf_le_imp (L : List ℕ) (p : ℕ → Fin 5 → Bool) (i1 i2 : Fin 5)
    (h : (codeOf L p i1 &&& codeOf L p i2) = codeOf L p i1) :
    ∀ w ∈ L, p w i1 = true → p w i2 = true := by
  intro w hw h1
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have htb := congrArg (fun n => n.testBit k) h
  rw [Nat.testBit_and, codeOf_testBit, codeOf_testBit] at htb
  simp only [hk, decide_true, Bool.true_and, getD_eq_getElem_nat L k hk] at htb
  rw [h1] at htb
  simpa using htb

def chain3 (x : Fin 8) : Fin 3 :=
  if x.val == 2 || x.val == 6 then 1
  else if x.val == 4 || x.val == 5 then 2
  else 0

lemma chain3_comparable : ∀ x y : Fin 8, chain3 x = chain3 y →
    (x.val &&& y.val) = x.val ∨ (y.val &&& x.val) = y.val := by
  decide

lemma no_antichain4_cube3 (f : Fin 4 → Fin 8) :
    ∃ a b : Fin 4, a ≠ b ∧ ((f a).val &&& (f b).val) = (f a).val := by
  have hnotinj : ¬ Function.Injective (fun a : Fin 4 => chain3 (f a)) := by
    intro hinj
    have hc := Fintype.card_le_of_injective _ hinj
    simp at hc
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, heq, hne⟩ := hnotinj
  rcases chain3_comparable (f a) (f b) heq with h | h
  · exact ⟨a, b, hne, h⟩
  · exact ⟨b, a, Ne.symm hne, h⟩

lemma no_antichain5_cube3 (f : Fin 5 → Fin 8) :
    ∃ a b : Fin 5, a ≠ b ∧ ((f a).val &&& (f b).val) = (f a).val := by
  obtain ⟨a, b, hne, h⟩ := no_antichain4_cube3 (fun i : Fin 4 => f ⟨i.val, by omega⟩)
  exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)), h⟩

lemma targetM_row_antichain : ∀ i1 i2 : Fin 5, i1 ≠ i2 →
    ∃ j : Fin 5, targetM.testBit (5 * i1.val + j.val) = true ∧
      targetM.testBit (5 * i2.val + j.val) = false := by
  decide

lemma targetM_col_antichain : ∀ j1 j2 : Fin 5, j1 ≠ j2 →
    ∃ i : Fin 5, targetM.testBit (5 * i.val + j1.val) = true ∧
      targetM.testBit (5 * i.val + j2.val) = false := by
  decide

lemma targetInv_row_antichain : ∀ i1 i2 : Fin 5, i1 ≠ i2 →
    ∃ j : Fin 5, targetInv.testBit (5 * i1.val + j.val) = true ∧
      targetInv.testBit (5 * i2.val + j.val) = false := by
  decide

lemma targetInv_col_antichain : ∀ j1 j2 : Fin 5, j1 ≠ j2 →
    ∃ i : Fin 5, targetInv.testBit (5 * i.val + j1.val) = true ∧
      targetInv.testBit (5 * i.val + j2.val) = false := by
  decide

lemma dim_ge_4_of_antichain (R : Finset ℕ) (p : ℕ → Fin 5 → Bool)
    (hsep : ∀ i1 i2 : Fin 5, i1 ≠ i2 → ∃ w ∈ R, p w i1 = true ∧ p w i2 = false) :
    4 ≤ R.card := by
  by_contra hlt
  have hle : R.card ≤ 3 := by omega
  let L := R.toList
  have hlen : L.length ≤ 3 := by simpa [L] using hle
  let f : Fin 5 → Fin 8 := fun i =>
    ⟨codeOf L p i, lt_of_lt_of_le (codeOf_lt L p i) (Nat.pow_le_pow_right (by omega) hlen)⟩
  obtain ⟨a, b, hne, hle_ab⟩ := no_antichain5_cube3 f
  obtain ⟨w, hwR, hwa, hwb⟩ := hsep a b hne
  have hwL : w ∈ L := Finset.mem_toList.mpr hwR
  have hwb' := codeOf_le_imp L p a b hle_ab w hwL hwa
  rw [hwb] at hwb'
  exact Bool.noConfusion hwb'

def leMask (a b : ℕ) : Bool := (a &&& b) == a

def compMask (a b : ℕ) : Bool := leMask a b || leMask b a

def okTriple (a b c : ℕ) : Bool :=
  compMask a b || compMask a c || compMask b c

def okFour2 (a b c d : ℕ) : Bool :=
  (a == b || a == c || a == d || b == c || b == d || c == d) ||
  (((leMask a b && leMask a c && leMask a d) ||
    (leMask b a && leMask b c && leMask b d) ||
    (leMask c a && leMask c b && leMask c d) ||
    (leMask d a && leMask d b && leMask d c)) &&
   ((leMask b a && leMask c a && leMask d a) ||
    (leMask a b && leMask c b && leMask d b) ||
    (leMask a c && leMask b c && leMask d c) ||
    (leMask a d && leMask b d && leMask c d)))

def fastDimLe2_5 (a b c d e : ℕ) : Bool :=
  (a == b || a == c || a == d || a == e || b == c || b == d || b == e || c == d || c == e || d == e) &&
  okTriple a b c && okTriple a b d && okTriple a b e &&
  okTriple a c d && okTriple a c e && okTriple a d e &&
  okTriple b c d && okTriple b c e && okTriple b d e &&
  okTriple c d e &&
  okFour2 b c d e && okFour2 a c d e && okFour2 a b d e && okFour2 a b c e && okFour2 a b c d

def fastDimLe2 (v : Fin 5 → ℕ) : Bool :=
  fastDimLe2_5 (v 0) (v 1) (v 2) (v 3) (v 4)

def okFour3 (a b c d : ℕ) : Bool :=
  compMask a b || compMask a c || compMask a d ||
  compMask b c || compMask b d || compMask c d

def fastDimLe3_5 (a b c d e : ℕ) : Bool :=
  let noAc4 := okFour3 b c d e && okFour3 a c d e && okFour3 a b d e && okFour3 a b c e && okFour3 a b c d
  let allDist := a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e
  let hasIso :=
    (!compMask a b && !compMask a c && !compMask a d && !compMask a e) ||
    (!compMask b a && !compMask b c && !compMask b d && !compMask b e) ||
    (!compMask c a && !compMask c b && !compMask c d && !compMask c e) ||
    (!compMask d a && !compMask d b && !compMask d c && !compMask d e) ||
    (!compMask e a && !compMask e b && !compMask e c && !compMask e d)
  noAc4 && !(allDist && hasIso)

def fastDimLe3 (v : Fin 5 → ℕ) : Bool :=
  fastDimLe3_5 (v 0) (v 1) (v 2) (v 3) (v 4)

lemma cube2_no_ac3 : ∀ a b c : Fin 4,
    (a.val &&& b.val) = a.val ∨ (b.val &&& a.val) = b.val ∨
    (a.val &&& c.val) = a.val ∨ (c.val &&& a.val) = c.val ∨
    (b.val &&& c.val) = b.val ∨ (c.val &&& b.val) = c.val := by
  decide

lemma cube2_four_minmax : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) ∧ (a = 3 ∨ b = 3 ∨ c = 3 ∨ d = 3) := by
  decide

lemma cube3_incomp_card : ∀ x : Fin 8,
    (Finset.univ.filter (fun y : Fin 8 => (x.val &&& y.val) ≠ x.val ∧ (y.val &&& x.val) ≠ y.val)).card ≤ 3 := by
  decide

lemma mask_antisym (a b : ℕ) (h1 : (a &&& b) = a) (h2 : (b &&& a) = b) : a = b := by
  rw [Nat.and_comm] at h2
  rw [← h1, h2]

lemma okTriple_of_cube2 (v : Fin 5 → ℕ) (f : Fin 5 → Fin 4)
    (hmono : ∀ i j : Fin 5, ((f i).val &&& (f j).val) = (f i).val → (v i &&& v j) = v i)
    (i j k : Fin 5) : okTriple (v i) (v j) (v k) = true := by
  unfold okTriple compMask leMask
  simp only [Bool.or_eq_true, beq_iff_eq]
  rcases cube2_no_ac3 (f i) (f j) (f k) with h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (hmono i j h)))
  · exact Or.inl (Or.inl (Or.inr (hmono j i h)))
  · exact Or.inl (Or.inr (Or.inl (hmono i k h)))
  · exact Or.inl (Or.inr (Or.inr (hmono k i h)))
  · exact Or.inr (Or.inl (hmono j k h))
  · exact Or.inr (Or.inr (hmono k j h))

lemma okFour2_of_cube2 (v : Fin 5 → ℕ) (f : Fin 5 → Fin 4)
    (hmono : ∀ i j : Fin 5, ((f i).val &&& (f j).val) = (f i).val → (v i &&& v j) = v i)
    (i0 i1 i2 i3 : Fin 5) : okFour2 (v i0) (v i1) (v i2) (v i3) = true := by
  unfold okFour2
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases hdist : v i0 ≠ v i1 ∧ v i0 ≠ v i2 ∧ v i0 ≠ v i3 ∧ v i1 ≠ v i2 ∧ v i1 ≠ v i3 ∧ v i2 ≠ v i3
  · right
    have hfne : ∀ a b : Fin 5, v a ≠ v b → f a ≠ f b := by
      intro a b hv hf
      apply hv
      exact mask_antisym _ _ (hmono a b (by rw [hf, Nat.and_self])) (hmono b a (by rw [hf, Nat.and_self]))
    obtain ⟨h0, h3⟩ := cube2_four_minmax (f i0) (f i1) (f i2) (f i3)
      (hfne _ _ hdist.1) (hfne _ _ hdist.2.1) (hfne _ _ hdist.2.2.1)
      (hfne _ _ hdist.2.2.2.1) (hfne _ _ hdist.2.2.2.2.1) (hfne _ _ hdist.2.2.2.2.2)
    have hmin : ∀ a : Fin 5, f a = 0 → ∀ b : Fin 5, leMask (v a) (v b) = true := by
      intro a ha b
      simp only [leMask, beq_iff_eq]
      exact hmono a b (by rw [ha]; simp)
    have hmax : ∀ a : Fin 5, f a = 3 → ∀ b : Fin 5, leMask (v b) (v a) = true := by
      intro a ha b
      simp only [leMask, beq_iff_eq]
      have hba : ((f b).val &&& (3 : ℕ)) = (f b).val := by
        have : ∀ x : Fin 4, (x.val &&& 3) = x.val := by decide
        exact this (f b)
      exact hmono b a (by rw [ha]; exact hba)
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · rcases h0 with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hmin _ h _, hmin _ h _⟩, hmin _ h _⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hmin _ h _, hmin _ h _⟩, hmin _ h _⟩))
      · exact Or.inl (Or.inr ⟨⟨hmin _ h _, hmin _ h _⟩, hmin _ h _⟩)
      · exact Or.inr ⟨⟨hmin _ h _, hmin _ h _⟩, hmin _ h _⟩
    · rcases h3 with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hmax _ h _, hmax _ h _⟩, hmax _ h _⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hmax _ h _, hmax _ h _⟩, hmax _ h _⟩))
      · exact Or.inl (Or.inr ⟨⟨hmax _ h _, hmax _ h _⟩, hmax _ h _⟩)
      · exact Or.inr ⟨⟨hmax _ h _, hmax _ h _⟩, hmax _ h _⟩
  · left
    tauto

lemma fastDimLe2_sound (v : Fin 5 → ℕ) (f : Fin 5 → Fin 4)
    (hmono : ∀ i j : Fin 5, ((f i).val &&& (f j).val) = (f i).val → (v i &&& v j) = v i) :
    fastDimLe2 v = true := by
  unfold fastDimLe2 fastDimLe2_5
  have hdup : (v 0 == v 1 || v 0 == v 2 || v 0 == v 3 || v 0 == v 4 ||
      v 1 == v 2 || v 1 == v 3 || v 1 == v 4 || v 2 == v 3 || v 2 == v 4 || v 3 == v 4) = true := by
    have hnotinj : ¬ Function.Injective f := by
      intro hinj; have hc := Fintype.card_le_of_injective f hinj; simp at hc
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    have hvij : v i = v j := mask_antisym (v i) (v j)
      (hmono i j (by rw [heq, Nat.and_self]))
      (hmono j i (by rw [heq, Nat.and_self]))
    simp only [Bool.or_eq_true, beq_iff_eq]
    fin_cases i <;> fin_cases j <;> simp_all
  simp only [hdup, okTriple_of_cube2 v f hmono, okFour2_of_cube2 v f hmono, Bool.and_true]

lemma okFour3_of_cube3 (v : Fin 5 → ℕ) (f : Fin 5 → Fin 8)
    (hmono : ∀ i j : Fin 5, ((f i).val &&& (f j).val) = (f i).val → (v i &&& v j) = v i)
    (i0 i1 i2 i3 : Fin 5) : okFour3 (v i0) (v i1) (v i2) (v i3) = true := by
  let g : Fin 4 → Fin 8 := fun t => match t with
    | ⟨0, _⟩ => f i0
    | ⟨1, _⟩ => f i1
    | ⟨2, _⟩ => f i2
    | ⟨3, _⟩ => f i3
  obtain ⟨a, b, hab, hle⟩ := no_antichain4_cube3 g
  unfold okFour3 compMask leMask
  simp only [Bool.or_eq_true, beq_iff_eq]
  fin_cases a <;> fin_cases b <;> simp_all [g]

lemma fastDimLe3_sound (v : Fin 5 → ℕ) (f : Fin 5 → Fin 8)
    (hmono : ∀ i j : Fin 5, ((f i).val &&& (f j).val) = (f i).val → (v i &&& v j) = v i) :
    fastDimLe3 v = true := by
  unfold fastDimLe3 fastDimLe3_5
  simp only [okFour3_of_cube3 v f hmono, Bool.and_true, Bool.true_and, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hdist, hiso⟩ := h
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hvab : v a = v b := mask_antisym _ _ (hmono a b (by rw [hab, Nat.and_self])) (hmono b a (by rw [hab, Nat.and_self]))
    fin_cases a <;> fin_cases b <;> simp_all
  have hno_iso : ∀ i : Fin 5, ¬ (∀ j : Fin 5, j ≠ i → compMask (v i) (v j) = false) := by
    intro i hi
    let S : Finset (Fin 8) := (Finset.univ.erase i).image f
    have hScard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    have hSsub : S ⊆ Finset.univ.filter (fun y : Fin 8 =>
        ((f i).val &&& y.val) ≠ (f i).val ∧ (y.val &&& (f i).val) ≠ y.val) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hcf := hi j hji
      unfold compMask leMask at hcf
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hc => hcf.1 (hmono i j hc), fun hc => hcf.2 (hmono j i hc)⟩
    have hle := Finset.card_le_card hSsub
    have h3 := cube3_incomp_card (f i)
    omega
  rcases hiso with (((h0 | h1) | h2) | h3) | h4
  · exact hno_iso 0 (fun j hj => by fin_cases j <;> simp_all)
  · exact hno_iso 1 (fun j hj => by fin_cases j <;> simp_all)
  · exact hno_iso 2 (fun j hj => by fin_cases j <;> simp_all)
  · exact hno_iso 3 (fun j hj => by fin_cases j <;> simp_all)
  · exact hno_iso 4 (fun j hj => by fin_cases j <;> simp_all)

lemma mono_dim2_fast (R : Finset ℕ) (p : ℕ → Fin 5 → Bool) (v : Fin 5 → ℕ)
    (hR : R.card ≤ 2)
    (hmono : ∀ i1 i2 : Fin 5, (∀ w ∈ R, p w i1 = true → p w i2 = true) → (v i1 &&& v i2) = v i1) :
    fastDimLe2 v = true := by
  let L := R.toList
  have hlen : L.length ≤ 2 := by simpa [L] using hR
  let f : Fin 5 → Fin 4 := fun i =>
    ⟨codeOf L p i, lt_of_lt_of_le (codeOf_lt L p i) (Nat.pow_le_pow_right (by omega) hlen)⟩
  apply fastDimLe2_sound v f
  intro i1 i2 hle
  exact hmono i1 i2 (fun w hw => codeOf_le_imp L p i1 i2 hle w (Finset.mem_toList.mpr hw))

lemma mono_dim3_fast (R : Finset ℕ) (p : ℕ → Fin 5 → Bool) (v : Fin 5 → ℕ)
    (hR : R.card ≤ 3)
    (hmono : ∀ i1 i2 : Fin 5, (∀ w ∈ R, p w i1 = true → p w i2 = true) → (v i1 &&& v i2) = v i1) :
    fastDimLe3 v = true := by
  let L := R.toList
  have hlen : L.length ≤ 3 := by simpa [L] using hR
  let f : Fin 5 → Fin 8 := fun i =>
    ⟨codeOf L p i, lt_of_lt_of_le (codeOf_lt L p i) (Nat.pow_le_pow_right (by omega) hlen)⟩
  apply fastDimLe3_sound v f
  intro i1 i2 hle
  exact hmono i1 i2 (fun w hw => codeOf_le_imp L p i1 i2 hle w (Finset.mem_toList.mpr hw))

def rectOfRow (T rm : ℕ) : ℕ :=
  let cm := (List.range 5).foldl (fun acc j =>
    if (List.range 5).all (fun i => !rm.testBit i || T.testBit (5 * i + j))
    then acc ||| (1 <<< j) else acc) 0
  rowMask rm &&& colMask cm

def rectOfCol (T cm : ℕ) : ℕ :=
  let rm := (List.range 5).foldl (fun acc i =>
    if (List.range 5).all (fun j => !cm.testBit j || T.testBit (5 * i + j))
    then acc ||| (1 <<< i) else acc) 0
  rowMask rm &&& colMask cm

def bitsOf (X : ℕ) : List ℕ :=
  (List.range 25).filter (fun k => X.testBit k)

def submask (bits : List ℕ) (mask : ℕ) : ℕ :=
  (List.range bits.length).foldl (fun acc idx =>
    if mask.testBit idx then acc ||| (1 <<< (bits.getD idx 0)) else acc) 0

lemma submask_complete (X A : ℕ) (hX : X < 2 ^ 25) (hA : (A &&& X) = A) :
    ∃ mask < 2 ^ (bitsOf X).length, submask (bitsOf X) mask = A := by
  let bits := bitsOf X
  let mask := (List.range bits.length).foldl (fun acc idx =>
    if A.testBit (bits.getD idx 0) then acc ||| (1 <<< idx) else acc) 0
  have hmask_tb : ∀ idx, mask.testBit idx = (decide (idx < bits.length) && A.testBit (bits.getD idx 0)) := by
    intro idx
    unfold mask
    rw [foldl_or_bit]
    simp only [Nat.zero_testBit, Bool.false_or]
    by_cases hidx : idx < bits.length
    · simp only [hidx, decide_true, Bool.true_and]
      cases htb : A.testBit (bits.getD idx 0) with
      | true =>
        rw [List.any_eq_true]
        exact ⟨idx, List.mem_range.mpr hidx, by simp only [decide_true, Bool.true_and]; exact htb⟩
      | false =>
        rw [Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        obtain ⟨m, _, hm⟩ := h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨rfl, h2⟩ := hm
        rw [htb] at h2
        exact Bool.noConfusion h2
    · simp only [hidx, decide_false, Bool.false_and]
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨m, hm, h2⟩ := h
      rw [List.mem_range] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      omega
  have hmask_lt : mask < 2 ^ bits.length :=
    foldl_or_bit_lt (List.range bits.length) _ bits.length (fun _ hi => List.mem_range.mp hi) 0 (Nat.two_pow_pos bits.length)
  refine ⟨mask, hmask_lt, ?_⟩
  have hsub_tb : ∀ k, (submask bits mask).testBit k = A.testBit k := by
    intro k
    unfold submask
    have hfold : (List.range bits.length).foldl
        (fun acc idx => if mask.testBit idx then acc ||| (1 <<< bits.getD idx 0) else acc) 0 =
        bits.foldl (fun acc b => if A.testBit b then acc ||| (1 <<< b) else acc) 0 := by
      have hgen : ∀ (n : ℕ) (acc : ℕ), n ≤ bits.length →
          (List.range n).foldl (fun a idx => if mask.testBit idx then a ||| (1 <<< bits.getD idx 0) else a) acc =
          (bits.take n).foldl (fun a b => if A.testBit b then a ||| (1 <<< b) else a) acc := by
        intro n
        induction n with
        | zero => intro acc _; simp
        | succ n ih =>
          intro acc hn
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ih acc (by omega)]
          have htake : bits.take (n + 1) = bits.take n ++ [bits[n]] := List.take_succ_eq_append_getElem hn
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hmask_tb n]
          have hn' : n < bits.length := by omega
          have hget : bits.getD n 0 = bits[n] := getD_eq_getElem_nat bits n hn'
          simp only [hn', decide_true, Bool.true_and, hget]
      simpa using hgen bits.length 0 (le_refl _)
    rw [hfold, foldl_or_bit]
    simp only [Nat.zero_testBit, Bool.false_or]
    cases hAk : A.testBit k with
    | true =>
      have hXk : X.testBit k = true := by
        have htb := congrArg (fun n => n.testBit k) hA
        rw [Nat.testBit_and, hAk] at htb
        simpa using htb
      have hk25 : k < 25 := by
        by_contra hge
        have hfl := testBit_of_lt_pow_ge hX (by omega : 25 ≤ k)
        rw [hXk] at hfl
        exact Bool.noConfusion hfl
      rw [List.any_eq_true]
      refine ⟨k, ?_, by simp [hAk]⟩
      simp [bits, bitsOf, hk25, hXk]
    | false =>
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨b, _, hb⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨rfl, h2⟩ := hb
      rw [hAk] at h2
      exact Bool.noConfusion h2
  exact Nat.eq_of_testBit_eq hsub_tb

def max22M : List ℕ :=
  [387, 21507, 21888, 65922, 87042, 135299, 200834, 675843, 676224, 676992,
   720899, 721280, 741378, 741504, 742400, 1049985, 1115139, 1184897, 1725441, 1770497,
   8388867, 8410368, 8454402, 8524160, 9064704, 9109760, 9438465, 17317891, 17318272, 17383426,
   17453184, 17518592, 17843203, 17843584, 17847297, 17908738, 17978496, 18367489, 18502656, 18564096,
   25706752, 26214403, 26214784, 26231809, 26232064, 26235904, 26279938, 26349696, 26756096, 26890240,
   26935296]

def max22Inv : List ℕ :=
  [636, 10268, 10768, 10848, 32828, 33328, 43040, 270364, 270872, 270952,
   294940, 295440, 295520, 303144, 305152, 2099292, 2099792, 2099808, 2132064, 2369608,
   2394176, 4194836, 4194916, 4204548, 4227108, 4464652, 4489220, 6291484, 6291984, 6292064,
   6293572, 6301696, 6324256, 6561800, 6586368]

def checkCase1 (T : ℕ) : Bool :=
  (List.range 32).all (fun rm =>
    let Q := rectOfRow T rm
    let qbits := bitsOf Q
    let base := T &&& (fullMask ^^^ Q)
    (List.range (2 ^ qbits.length)).all (fun m =>
      let B := base ||| submask qbits m
      !(fastDimLe3 (rowVec B) && fastDimLe3 (colVec B)))) &&
  (List.range 32).all (fun cm =>
    let Q := rectOfCol T cm
    let qbits := bitsOf Q
    let base := T &&& (fullMask ^^^ Q)
    (List.range (2 ^ qbits.length)).all (fun m =>
      let B := base ||| submask qbits m
      !(fastDimLe3 (rowVec B) && fastDimLe3 (colVec B))))

def checkCase2Cover (T : ℕ) (maxList : List ℕ) : Bool :=
  let bits := bitsOf T
  (List.range (2 ^ bits.length)).all (fun m =>
    let A := submask bits m
    !(fastDimLe2 (rowVec A) && fastDimLe2 (colVec A)) ||
    maxList.any (fun u => (A &&& u) == A))

def checkCase2Pairs (T : ℕ) (maxList : List ℕ) : Bool :=
  maxList.all (fun u => maxList.all (fun v => (u ||| v) != T))

set_option maxRecDepth 200000 in
theorem case1_M : checkCase1 targetM = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem case1_Inv : checkCase1 targetInv = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem case2_M_cover : checkCase2Cover targetM max22M = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem case2_M_pairs : checkCase2Pairs targetM max22M = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem case2_Inv_cover : checkCase2Cover targetInv max22Inv = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem case2_Inv_pairs : checkCase2Pairs targetInv max22Inv = true := by decide +kernel

lemma no_all_one_row_M : ∀ i : Fin 5, ∃ j : Fin 5, targetM.testBit (5 * i.val + j.val) = false := by decide
lemma no_all_one_col_M : ∀ j : Fin 5, ∃ i : Fin 5, targetM.testBit (5 * i.val + j.val) = false := by decide
lemma no_all_one_row_Inv : ∀ i : Fin 5, ∃ j : Fin 5, targetInv.testBit (5 * i.val + j.val) = false := by decide
lemma no_all_one_col_Inv : ∀ j : Fin 5, ∃ i : Fin 5, targetInv.testBit (5 * i.val + j.val) = false := by decide

lemma rectOfRow_testBit (T : ℕ) (rm : Fin 32) (i j : Fin 5) :
    (rectOfRow T rm.val).testBit (5 * i.val + j.val) =
      (rm.val.testBit i.val && (List.range 5).all (fun i' => !rm.val.testBit i' || T.testBit (5 * i' + j.val))) := by
  unfold rectOfRow
  rw [Nat.testBit_and, rowMask_testBit rm i j]
  let cm := (List.range 5).foldl (fun acc j' =>
    if (List.range 5).all (fun i' => !rm.val.testBit i' || T.testBit (5 * i' + j'))
    then acc ||| (1 <<< j') else acc) 0
  have hcm_lt : cm < 32 :=
    foldl_or_bit_lt (List.range 5) _ 5 (fun _ hi => List.mem_range.mp hi) 0 (by decide)
  rw [colMask_testBit ⟨cm, hcm_lt⟩ i j]
  congr 1
  unfold cm
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hall : (List.range 5).all (fun i' => !rm.val.testBit i' || T.testBit (5 * i' + j.val)) with
  | true =>
    rw [List.any_eq_true]
    exact ⟨j.val, List.mem_range.mpr j.isLt, by simp [hall]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨k, _, hk⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨rfl, h2⟩ := hk
    rw [hall] at h2
    exact Bool.noConfusion h2

lemma rectOfCol_testBit (T : ℕ) (cm : Fin 32) (i j : Fin 5) :
    (rectOfCol T cm.val).testBit (5 * i.val + j.val) =
      ((List.range 5).all (fun j' => !cm.val.testBit j' || T.testBit (5 * i.val + j')) && cm.val.testBit j.val) := by
  unfold rectOfCol
  rw [Nat.testBit_and, colMask_testBit cm i j]
  let rm := (List.range 5).foldl (fun acc i' =>
    if (List.range 5).all (fun j' => !cm.val.testBit j' || T.testBit (5 * i' + j'))
    then acc ||| (1 <<< i') else acc) 0
  have hrm_lt : rm < 32 :=
    foldl_or_bit_lt (List.range 5) _ 5 (fun _ hi => List.mem_range.mp hi) 0 (by decide)
  rw [rowMask_testBit ⟨rm, hrm_lt⟩ i j]
  congr 1
  unfold rm
  rw [foldl_or_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hall : (List.range 5).all (fun j' => !cm.val.testBit j' || T.testBit (5 * i.val + j')) with
  | true =>
    rw [List.any_eq_true]
    exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [hall]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨k, _, hk⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨rfl, h2⟩ := hk
    rw [hall] at h2
    exact Bool.noConfusion h2

lemma rectOfRow_lt (T : ℕ) (rm : Fin 32) : rectOfRow T rm.val < 2 ^ 25 := by
  unfold rectOfRow
  exact lt_of_le_of_lt Nat.and_le_left (rowMask_lt rm)

lemma rectOfCol_lt (T : ℕ) (cm : Fin 32) : rectOfCol T cm.val < 2 ^ 25 := by
  unfold rectOfCol
  exact lt_of_le_of_lt Nat.and_le_right (colMask_lt cm)

lemma fullMask_testBit (k : ℕ) (hk : k < 25) : fullMask.testBit k = true := by
  have : ∀ m : Fin 25, fullMask.testBit m.val = true := by decide
  exact this ⟨k, hk⟩

lemma y_eq_base_or_and (T X Y Q : ℕ) (hTlt : T < 2 ^ 25) (hYlt : Y < 2 ^ 25)
    (hXY : (X ||| Y) = T) (hXsubQ : ∀ k, X.testBit k = true → Q.testBit k = true) :
    Y = (T &&& (fullMask ^^^ Q)) ||| (Y &&& Q) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 25
  · have hT := congrArg (fun n => n.testBit k) hXY
    rw [Nat.testBit_or] at hT
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, fullMask_testBit k hk, Nat.testBit_and]
    cases hYk : Y.testBit k <;> cases hQk : Q.testBit k <;> cases hXk : X.testBit k
    · rw [hXk, hYk] at hT; simp at hT; simp [← hT]
    · have := hXsubQ k hXk; rw [hQk] at this; exact Bool.noConfusion this
    · simp
    · simp
    · rw [hXk, hYk] at hT; simp at hT; simp [← hT]
    · rw [hXk, hYk] at hT; simp at hT; simp [← hT]
    · simp
    · simp
  · have hYf := testBit_of_lt_pow_ge hYlt (by omega : 25 ≤ k)
    have hTf := testBit_of_lt_pow_ge hTlt (by omega : 25 ≤ k)
    simp [Nat.testBit_or, Nat.testBit_and, hYf, hTf]

lemma case1_row_elim (T X Y : ℕ) (RX RY CY : Finset ℕ) (pR pC : ℕ → Fin 5 → Bool)
    (hTlt : T < 2 ^ 25) (hXlt : X < 2 ^ 25) (hYlt : Y < 2 ^ 25) (hXY : (X ||| Y) = T)
    (hnoCol : ∀ j : Fin 5, ∃ i : Fin 5, T.testBit (5 * i.val + j.val) = false)
    (hc1 : checkCase1 T = true)
    (hRX1 : RX.card = 1) (hRY3 : RY.card ≤ 3) (hCY3 : CY.card ≤ 3)
    (hXR : ∀ i1 i2 : Fin 5, (∀ w ∈ RX, pR w i1 = true → pR w i2 = true) → (rowVec X i1 &&& rowVec X i2) = rowVec X i1)
    (hYR : ∀ i1 i2 : Fin 5, (∀ w ∈ RY, pR w i1 = true → pR w i2 = true) → (rowVec Y i1 &&& rowVec Y i2) = rowVec Y i1)
    (hYC : ∀ j1 j2 : Fin 5, (∀ w ∈ CY, pC w j1 = true → pC w j2 = true) → (colVec Y j1 &&& colVec Y j2) = colVec Y j1) :
    False := by
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hRX1
  let rm := enc5 (pR w0)
  have hrm_lt : rm < 32 := enc5_lt (pR w0)
  let Q := rectOfRow T rm
  have hXsubQ : ∀ k, X.testBit k = true → Q.testBit k = true := by
    intro k hXk
    have hk : k < 25 := by
      by_contra hge
      have hfl := testBit_of_lt_pow_ge hXlt (by omega : 25 ≤ k)
      rw [hXk] at hfl; exact Bool.noConfusion hfl
    let i : Fin 5 := ⟨k / 5, by omega⟩
    let j : Fin 5 := ⟨k % 5, by omega⟩
    have hkeq : 5 * i.val + j.val = k := by simp only [i, j]; omega
    rw [← hkeq] at hXk ⊢
    rw [rectOfRow_testBit T ⟨rm, hrm_lt⟩ i j, Bool.and_eq_true]
    have hpi : pR w0 i = true := by
      by_contra hpi_f
      have hpi' : pR w0 i = false := Bool.eq_false_iff.mpr hpi_f
      obtain ⟨i', hi'⟩ := hnoCol j
      have hle := (rowVec_le_iff X i i').mp (hXR i i' (fun w hw hw1 => by
        rw [hw0, Finset.mem_singleton] at hw; subst hw; rw [hpi'] at hw1; exact Bool.noConfusion hw1)) j hXk
      have hT : T.testBit (5 * i'.val + j.val) = true := by rw [← hXY, Nat.testBit_or, hle]; simp
      rw [hi'] at hT; exact Bool.noConfusion hT
    refine ⟨by rw [testBit_enc5]; exact hpi, ?_⟩
    rw [List.all_eq_true]
    intro i' hi'
    rw [List.mem_range] at hi'
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hpi' : rm.testBit i' = true
    · right
      have hpi'' : pR w0 ⟨i', hi'⟩ = true := by rw [← testBit_enc5 (pR w0) ⟨i', hi'⟩]; exact hpi'
      have hle := (rowVec_le_iff X i ⟨i', hi'⟩).mp (hXR i ⟨i', hi'⟩ (fun w hw _ => by
        rw [hw0, Finset.mem_singleton] at hw; subst hw; exact hpi'')) j hXk
      rw [← hXY, Nat.testBit_or, hle]; simp
    · left; exact Bool.eq_false_iff.mpr hpi'
  have hYeq := y_eq_base_or_and T X Y Q hTlt hYlt hXY hXsubQ
  have hYQsub : ((Y &&& Q) &&& Q) = (Y &&& Q) := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and]
  obtain ⟨m, hm_lt, hm_eq⟩ := submask_complete Q (Y &&& Q) (rectOfRow_lt T ⟨rm, hrm_lt⟩) hYQsub
  have hfdR := mono_dim3_fast RY pR (rowVec Y) hRY3 hYR
  have hfdC := mono_dim3_fast CY pC (colVec Y) hCY3 hYC
  unfold checkCase1 at hc1
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc1
  have hbad := hc1.1 rm hrm_lt m hm_lt
  change (fastDimLe3 (rowVec ((T &&& (fullMask ^^^ Q)) ||| submask (bitsOf Q) m)) &&
    fastDimLe3 (colVec ((T &&& (fullMask ^^^ Q)) ||| submask (bitsOf Q) m))) = false at hbad
  rw [hm_eq, ← hYeq, hfdR, hfdC] at hbad
  exact Bool.noConfusion hbad

lemma case1_col_elim (T X Y : ℕ) (CX RY CY : Finset ℕ) (pR pC : ℕ → Fin 5 → Bool)
    (hTlt : T < 2 ^ 25) (hXlt : X < 2 ^ 25) (hYlt : Y < 2 ^ 25) (hXY : (X ||| Y) = T)
    (hnoRow : ∀ i : Fin 5, ∃ j : Fin 5, T.testBit (5 * i.val + j.val) = false)
    (hc1 : checkCase1 T = true)
    (hCX1 : CX.card = 1) (hRY3 : RY.card ≤ 3) (hCY3 : CY.card ≤ 3)
    (hXC : ∀ j1 j2 : Fin 5, (∀ w ∈ CX, pC w j1 = true → pC w j2 = true) → (colVec X j1 &&& colVec X j2) = colVec X j1)
    (hYR : ∀ i1 i2 : Fin 5, (∀ w ∈ RY, pR w i1 = true → pR w i2 = true) → (rowVec Y i1 &&& rowVec Y i2) = rowVec Y i1)
    (hYC : ∀ j1 j2 : Fin 5, (∀ w ∈ CY, pC w j1 = true → pC w j2 = true) → (colVec Y j1 &&& colVec Y j2) = colVec Y j1) :
    False := by
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hCX1
  let cm := enc5 (pC w0)
  have hcm_lt : cm < 32 := enc5_lt (pC w0)
  let Q := rectOfCol T cm
  have hXsubQ : ∀ k, X.testBit k = true → Q.testBit k = true := by
    intro k hXk
    have hk : k < 25 := by
      by_contra hge
      have hfl := testBit_of_lt_pow_ge hXlt (by omega : 25 ≤ k)
      rw [hXk] at hfl; exact Bool.noConfusion hfl
    let i : Fin 5 := ⟨k / 5, by omega⟩
    let j : Fin 5 := ⟨k % 5, by omega⟩
    have hkeq : 5 * i.val + j.val = k := by simp only [i, j]; omega
    rw [← hkeq] at hXk ⊢
    rw [rectOfCol_testBit T ⟨cm, hcm_lt⟩ i j, Bool.and_eq_true]
    have hpj : pC w0 j = true := by
      by_contra hpj_f
      have hpj' : pC w0 j = false := Bool.eq_false_iff.mpr hpj_f
      obtain ⟨j', hj'⟩ := hnoRow i
      have hle := (colVec_le_iff X j j').mp (hXC j j' (fun w hw hw1 => by
        rw [hw0, Finset.mem_singleton] at hw; subst hw; rw [hpj'] at hw1; exact Bool.noConfusion hw1)) i hXk
      have hT : T.testBit (5 * i.val + j'.val) = true := by rw [← hXY, Nat.testBit_or, hle]; simp
      rw [hj'] at hT; exact Bool.noConfusion hT
    refine ⟨?_, by rw [testBit_enc5]; exact hpj⟩
    rw [List.all_eq_true]
    intro j' hj'
    rw [List.mem_range] at hj'
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hpj' : cm.testBit j' = true
    · right
      have hpj'' : pC w0 ⟨j', hj'⟩ = true := by rw [← testBit_enc5 (pC w0) ⟨j', hj'⟩]; exact hpj'
      have hle := (colVec_le_iff X j ⟨j', hj'⟩).mp (hXC j ⟨j', hj'⟩ (fun w hw _ => by
        rw [hw0, Finset.mem_singleton] at hw; subst hw; exact hpj'')) i hXk
      rw [← hXY, Nat.testBit_or, hle]; simp
    · left; exact Bool.eq_false_iff.mpr hpj'
  have hYeq := y_eq_base_or_and T X Y Q hTlt hYlt hXY hXsubQ
  have hYQsub : ((Y &&& Q) &&& Q) = (Y &&& Q) := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and]
  obtain ⟨m, hm_lt, hm_eq⟩ := submask_complete Q (Y &&& Q) (rectOfCol_lt T ⟨cm, hcm_lt⟩) hYQsub
  have hfdR := mono_dim3_fast RY pR (rowVec Y) hRY3 hYR
  have hfdC := mono_dim3_fast CY pC (colVec Y) hCY3 hYC
  unfold checkCase1 at hc1
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc1
  have hbad := hc1.2 cm hcm_lt m hm_lt
  change (fastDimLe3 (rowVec ((T &&& (fullMask ^^^ Q)) ||| submask (bitsOf Q) m)) &&
    fastDimLe3 (colVec ((T &&& (fullMask ^^^ Q)) ||| submask (bitsOf Q) m))) = false at hbad
  rw [hm_eq, ← hYeq, hfdR, hfdC] at hbad
  exact Bool.noConfusion hbad

lemma bool_or_cover : ∀ u v a b t : Bool,
    (u && t) = u → (v && t) = v → (a && u) = a → (b && v) = b → (a || b) = t → (u || v) = t := by
  decide

lemma split_impossible (T : ℕ) (maxList : List ℕ)
    (hTlt : T < 2 ^ 25)
    (hmaxSub : maxList.all (fun x => (x &&& T) == x) = true)
    (hnoRow : ∀ i : Fin 5, ∃ j : Fin 5, T.testBit (5 * i.val + j.val) = false)
    (hnoCol : ∀ j : Fin 5, ∃ i : Fin 5, T.testBit (5 * i.val + j.val) = false)
    (hRowAC : ∀ i1 i2 : Fin 5, i1 ≠ i2 → ∃ j : Fin 5, T.testBit (5 * i1.val + j.val) = true ∧ T.testBit (5 * i2.val + j.val) = false)
    (hColAC : ∀ j1 j2 : Fin 5, j1 ≠ j2 → ∃ i : Fin 5, T.testBit (5 * i.val + j1.val) = true ∧ T.testBit (5 * i.val + j2.val) = false)
    (hc1 : checkCase1 T = true)
    (hc2c : checkCase2Cover T maxList = true)
    (hc2p : checkCase2Pairs T maxList = true)
    (A B : ℕ) (hAlt : A < 2 ^ 25) (hBlt : B < 2 ^ 25) (hAB : (A ||| B) = T)
    (R1 C1 R2 C2 : Finset ℕ) (pR pC : ℕ → Fin 5 → Bool)
    (hRsum : R1.card + R2.card = 4) (hCsum : C1.card + C2.card = 4)
    (hL1 : 1 ≤ R1.card + C1.card) (hL2 : 1 ≤ R2.card + C2.card)
    (hAR : ∀ i1 i2 : Fin 5, (∀ w ∈ R1, pR w i1 = true → pR w i2 = true) → (rowVec A i1 &&& rowVec A i2) = rowVec A i1)
    (hAC : ∀ j1 j2 : Fin 5, (∀ w ∈ C1, pC w j1 = true → pC w j2 = true) → (colVec A j1 &&& colVec A j2) = colVec A j1)
    (hBR : ∀ i1 i2 : Fin 5, (∀ w ∈ R2, pR w i1 = true → pR w i2 = true) → (rowVec B i1 &&& rowVec B i2) = rowVec B i1)
    (hBC : ∀ j1 j2 : Fin 5, (∀ w ∈ C2, pC w j1 = true → pC w j2 = true) → (colVec B j1 &&& colVec B j2) = colVec B j1) :
    False := by
  have hAle : (A &&& T) = A := by rw [← hAB]; apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Nat.testBit_or]; cases A.testBit k <;> simp
  have hBle : (B &&& T) = B := by rw [← hAB]; apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Nat.testBit_or]; cases B.testBit k <;> simp
  have hzero_elim : ∀ (X Y : ℕ) (RX CX RY CY : Finset ℕ),
      X < 2 ^ 25 → (X ||| Y) = T →
      RX.card + RY.card = 4 → CX.card + CY.card = 4 → 1 ≤ RX.card + CX.card →
      (∀ i1 i2 : Fin 5, (∀ w ∈ RX, pR w i1 = true → pR w i2 = true) → (rowVec X i1 &&& rowVec X i2) = rowVec X i1) →
      (∀ j1 j2 : Fin 5, (∀ w ∈ CX, pC w j1 = true → pC w j2 = true) → (colVec X j1 &&& colVec X j2) = colVec X j1) →
      (∀ i1 i2 : Fin 5, (∀ w ∈ RY, pR w i1 = true → pR w i2 = true) → (rowVec Y i1 &&& rowVec Y i2) = rowVec Y i1) →
      (∀ j1 j2 : Fin 5, (∀ w ∈ CY, pC w j1 = true → pC w j2 = true) → (colVec Y j1 &&& colVec Y j2) = colVec Y j1) →
      RX.card = 0 ∨ CX.card = 0 → False := by
    intro X Y RX CX RY CY hXlt hXY hRs hCs hLX hXR hXC hYR hYC h0
    have hX0 : X = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      by_cases hk : k < 25
      · rw [Bool.eq_false_iff]
        intro hXk
        let i : Fin 5 := ⟨k / 5, by omega⟩
        let j : Fin 5 := ⟨k % 5, by omega⟩
        have hkeq : 5 * i.val + j.val = k := by simp only [i, j]; omega
        rw [← hkeq] at hXk
        rcases h0 with hR0 | hC0
        · obtain ⟨i', hi'⟩ := hnoCol j
          have hle := (rowVec_le_iff X i i').mp (hXR i i' (fun w hw => by rw [Finset.card_eq_zero.mp hR0] at hw; simp at hw)) j hXk
          have hT : T.testBit (5 * i'.val + j.val) = true := by rw [← hXY, Nat.testBit_or, hle]; simp
          rw [hi'] at hT; exact Bool.noConfusion hT
        · obtain ⟨j', hj'⟩ := hnoRow i
          have hle := (colVec_le_iff X j j').mp (hXC j j' (fun w hw => by rw [Finset.card_eq_zero.mp hC0] at hw; simp at hw)) i hXk
          have hT : T.testBit (5 * i.val + j'.val) = true := by rw [← hXY, Nat.testBit_or, hle]; simp
          rw [hj'] at hT; exact Bool.noConfusion hT
      · exact testBit_of_lt_pow_ge hXlt (by omega : 25 ≤ k)
    subst hX0
    simp only [Nat.zero_or] at hXY
    subst hXY
    have hRY4 : 4 ≤ RY.card := by
      apply dim_ge_4_of_antichain RY pR
      intro i1 i2 hne
      obtain ⟨j, h1, h2⟩ := hRowAC i1 i2 hne
      by_contra hno
      push Not at hno
      have hall : ∀ w ∈ RY, pR w i1 = true → pR w i2 = true := by
        intro w hw hw1
        have := hno w hw hw1
        cases h : pR w i2 <;> simp_all
      have hle := (rowVec_le_iff Y i1 i2).mp (hYR i1 i2 hall) j h1
      rw [h2] at hle; exact Bool.noConfusion hle
    have hCY4 : 4 ≤ CY.card := by
      apply dim_ge_4_of_antichain CY pC
      intro j1 j2 hne
      obtain ⟨i, h1, h2⟩ := hColAC j1 j2 hne
      by_contra hno
      push Not at hno
      have hall : ∀ w ∈ CY, pC w j1 = true → pC w j2 = true := by
        intro w hw hw1
        have := hno w hw hw1
        cases h : pC w j2 <;> simp_all
      have hle := (colVec_le_iff Y j1 j2).mp (hYC j1 j2 hall) i h1
      rw [h2] at hle; exact Bool.noConfusion hle
    omega
  have hR1pos : 1 ≤ R1.card := by by_contra h; exact hzero_elim A B R1 C1 R2 C2 hAlt hAB hRsum hCsum hL1 hAR hAC hBR hBC (Or.inl (by omega))
  have hC1pos : 1 ≤ C1.card := by by_contra h; exact hzero_elim A B R1 C1 R2 C2 hAlt hAB hRsum hCsum hL1 hAR hAC hBR hBC (Or.inr (by omega))
  have hR2pos : 1 ≤ R2.card := by by_contra h; exact hzero_elim B A R2 C2 R1 C1 hBlt (by rw [Nat.or_comm]; exact hAB) (by omega) (by omega) hL2 hBR hBC hAR hAC (Or.inl (by omega))
  have hC2pos : 1 ≤ C2.card := by by_contra h; exact hzero_elim B A R2 C2 R1 C1 hBlt (by rw [Nat.or_comm]; exact hAB) (by omega) (by omega) hL2 hBR hBC hAR hAC (Or.inr (by omega))
  by_cases h1 : R1.card = 1
  · exact case1_row_elim T A B R1 R2 C2 pR pC hTlt hAlt hBlt hAB hnoCol hc1 h1 (by omega) (by omega) hAR hBR hBC
  · by_cases h2 : R2.card = 1
    · exact case1_row_elim T B A R2 R1 C1 pR pC hTlt hBlt hAlt (by rw [Nat.or_comm]; exact hAB) hnoCol hc1 h2 (by omega) (by omega) hBR hAR hAC
    · by_cases h3 : C1.card = 1
      · exact case1_col_elim T A B C1 R2 C2 pR pC hTlt hAlt hBlt hAB hnoRow hc1 h3 (by omega) (by omega) hAC hBR hBC
      · by_cases h4 : C2.card = 1
        · exact case1_col_elim T B A C2 R1 C1 pR pC hTlt hBlt hAlt (by rw [Nat.or_comm]; exact hAB) hnoRow hc1 h4 (by omega) (by omega) hBC hAR hAC
        · have hfdAR := mono_dim2_fast R1 pR (rowVec A) (by omega) hAR
          have hfdAC := mono_dim2_fast C1 pC (colVec A) (by omega) hAC
          have hfdBR := mono_dim2_fast R2 pR (rowVec B) (by omega) hBR
          have hfdBC := mono_dim2_fast C2 pC (colVec B) (by omega) hBC
          obtain ⟨mA, hmA_lt, hmA_eq⟩ := submask_complete T A hTlt hAle
          obtain ⟨mB, hmB_lt, hmB_eq⟩ := submask_complete T B hTlt hBle
          unfold checkCase2Cover at hc2c
          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, List.any_eq_true, beq_iff_eq] at hc2c
          have hcA := hc2c mA hmA_lt
          rw [hmA_eq, hfdAR, hfdAC] at hcA
          simp only [Bool.true_eq_false, or_self, false_or] at hcA
          obtain ⟨u, hu, hAu⟩ := hcA
          have hcB := hc2c mB hmB_lt
          rw [hmB_eq, hfdBR, hfdBC] at hcB
          simp only [Bool.true_eq_false, or_self, false_or] at hcB
          obtain ⟨v, hv, hBv⟩ := hcB
          have huv_sub : ∀ x ∈ maxList, (x &&& T) = x := fun x hx =>
            beq_iff_eq.mp (List.all_eq_true.mp hmaxSub x hx)
          unfold checkCase2Pairs at hc2p
          simp only [List.all_eq_true, bne_iff_ne] at hc2p
          apply hc2p u hu v hv
          apply Nat.eq_of_testBit_eq
          intro k
          have hku := congrArg (fun n => n.testBit k) (huv_sub u hu)
          have hkv := congrArg (fun n => n.testBit k) (huv_sub v hv)
          have hkA := congrArg (fun n => n.testBit k) hAu
          have hkB := congrArg (fun n => n.testBit k) hBv
          have hkT := congrArg (fun n => n.testBit k) hAB
          simp only [Nat.testBit_and, Nat.testBit_or] at hku hkv hkA hkB hkT ⊢
          exact bool_or_cover (u.testBit k) (v.testBit k) (A.testBit k) (B.testBit k) (T.testBit k) hku hkv hkA hkB hkT

lemma max22M_sub : max22M.all (fun x => (x &&& targetM) == x) = true := by decide +kernel
lemma max22Inv_sub : max22Inv.all (fun x => (x &&& targetInv) == x) = true := by decide +kernel

lemma xor_full_lt (x : ℕ) (hx : x < 2 ^ 25) : (fullMask ^^^ x) < 2 ^ 25 := by
  have hf : fullMask < 2 ^ 25 := by decide
  exact Nat.xor_lt_two_pow hf hx

lemma main : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
    gs.length ≤ 7 ∧
    {p : Fin 5 × Fin 5 | Nat.testBit 26957187 (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl
        (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
        {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  have hbase : ∀ x ∈ {t : Set (Fin 5 × Fin 5) | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})},
      toMask x ∈ baseSet := by
    intro x hx
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨r, hr, heq⟩ := toMask_row a
      rw [heq]
      simp only [baseSet, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨r, hr, rfl⟩
    · obtain ⟨c, hc, heq⟩ := toMask_col b
      rw [heq]
      simp only [baseSet, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨c, hc, rfl⟩
  have hbuild := foldl_to_build gs _ baseSet _ hbase hmem
  rw [toMask_target] at hbuild
  have hbuild7 := build_mono hbuild 7 hlen
  obtain ⟨S, hSsub, hlive⟩ := compress hbuild7
  have hScard_le : S.card ≤ 8 := live_card hlive
  let SR := S ∩ rowBase
  let SC := S ∩ colBase
  have hdisjRC : Disjoint SR SC :=
    disjoint_rowBase_colBase.mono Finset.inter_subset_right Finset.inter_subset_right
  have hSR4 : 4 ≤ SR.card := by
    apply dim_ge_4_of_antichain SR (fun w i => w.testBit (5 * i.val))
    intro i1 i2 hne
    obtain ⟨j, h1, h2⟩ := targetM_row_antichain i1 i2 hne
    let D : ℕ → Prop := fun w => w.testBit (5 * i1.val + j.val) = true ∧ w.testBit (5 * i2.val + j.val) = false
    have hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b := by
      intro a b z hz hDz
      simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [D, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hDz ⊢
        rcases hDz.2 with h | h
        · exact Or.inl ⟨hDz.1.1, h⟩
        · exact Or.inr ⟨hDz.1.2, h⟩
      · simp only [D, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hDz ⊢
        rcases hDz.1 with h | h
        · exact Or.inl ⟨h, hDz.2.1⟩
        · exact Or.inr ⟨h, hDz.2.2⟩
    obtain ⟨w, hwS, hw1, hw2⟩ := live_separates D ⟨h1, h2⟩ hops hlive
    have hwr : w ∈ rowBase := by
      by_contra hnot
      have heq := base_row_const w (hSsub hwS) hnot i1 i2 j
      rw [hw1, hw2] at heq; exact Bool.noConfusion heq
    refine ⟨w, Finset.mem_inter.mpr ⟨hwS, hwr⟩, ?_, ?_⟩
    · rw [← rowBase_const_col w hwr i1 j]; exact hw1
    · rw [← rowBase_const_col w hwr i2 j]; exact hw2
  have hSC4 : 4 ≤ SC.card := by
    apply dim_ge_4_of_antichain SC (fun w j => w.testBit j.val)
    intro j1 j2 hne
    obtain ⟨i, h1, h2⟩ := targetM_col_antichain j1 j2 hne
    let D : ℕ → Prop := fun w => w.testBit (5 * i.val + j1.val) = true ∧ w.testBit (5 * i.val + j2.val) = false
    have hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b := by
      intro a b z hz hDz
      simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [D, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hDz ⊢
        rcases hDz.2 with h | h
        · exact Or.inl ⟨hDz.1.1, h⟩
        · exact Or.inr ⟨hDz.1.2, h⟩
      · simp only [D, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hDz ⊢
        rcases hDz.1 with h | h
        · exact Or.inl ⟨h, hDz.2.1⟩
        · exact Or.inr ⟨h, hDz.2.2⟩
    obtain ⟨w, hwS, hw1, hw2⟩ := live_separates D ⟨h1, h2⟩ hops hlive
    have hwc : w ∈ colBase := by
      by_contra hnot
      have heq := base_col_const w (hSsub hwS) hnot i j1 j2
      rw [hw1, hw2] at heq; exact Bool.noConfusion heq
    refine ⟨w, Finset.mem_inter.mpr ⟨hwS, hwc⟩, ?_, ?_⟩
    · rw [← colBase_const_row w hwc i j1]; exact hw1
    · rw [← colBase_const_row w hwc i j2]; exact hw2
  have hunion_sub : SR ∪ SC ⊆ S := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hunion_card : (SR ∪ SC).card = SR.card + SC.card := Finset.card_union_of_disjoint hdisjRC
  have hle_S : SR.card + SC.card ≤ S.card := by rw [← hunion_card]; exact Finset.card_le_card hunion_sub
  have hScard8 : S.card = 8 := by omega
  have hSR_eq4 : SR.card = 4 := by omega
  have hSC_eq4 : SC.card = 4 := by omega
  have hS_eq_union : SR ∪ SC = S := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  obtain ⟨t, hro, hlv, hev⟩ := live_tight_tree hlive hScard8
  cases t with
  | leaf v =>
    simp only [Tree.leaves] at hlv
    rw [← hlv] at hScard8
    simp at hScard8
  | node isAnd t1 t2 =>
    obtain ⟨_, _, hdisj12⟩ := hro
    simp only [Tree.leaves] at hlv
    have ht1sub : t1.leaves ⊆ baseSet := Finset.Subset.trans (hlv ▸ Finset.subset_union_left) hSsub
    have ht2sub : t2.leaves ⊆ baseSet := Finset.Subset.trans (hlv ▸ Finset.subset_union_right) hSsub
    let R1 := t1.leaves ∩ rowBase
    let C1 := t1.leaves ∩ colBase
    let R2 := t2.leaves ∩ rowBase
    let C2 := t2.leaves ∩ colBase
    have hR12 : R1 ∪ R2 = SR := by
      ext x; simp [R1, R2, SR, ← hlv]; tauto
    have hC12 : C1 ∪ C2 = SC := by
      ext x; simp [C1, C2, SC, ← hlv]; tauto
    have hRdisj : Disjoint R1 R2 := hdisj12.mono Finset.inter_subset_left Finset.inter_subset_left
    have hCdisj : Disjoint C1 C2 := hdisj12.mono Finset.inter_subset_left Finset.inter_subset_left
    have hRsum : R1.card + R2.card = 4 := by rw [← Finset.card_union_of_disjoint hRdisj, hR12, hSR_eq4]
    have hCsum : C1.card + C2.card = 4 := by rw [← Finset.card_union_of_disjoint hCdisj, hC12, hSC_eq4]
    have ht1_eq : R1 ∪ C1 = t1.leaves := by
      ext x
      simp only [R1, C1, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hxS : x ∈ S := by rw [← hlv]; exact Finset.mem_union_left _ hx
        rw [← hS_eq_union, Finset.mem_union] at hxS
        rcases hxS with h | h
        · exact Or.inl ⟨hx, (Finset.mem_inter.mp h).2⟩
        · exact Or.inr ⟨hx, (Finset.mem_inter.mp h).2⟩
    have ht2_eq : R2 ∪ C2 = t2.leaves := by
      ext x
      simp only [R2, C2, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hxS : x ∈ S := by rw [← hlv]; exact Finset.mem_union_right _ hx
        rw [← hS_eq_union, Finset.mem_union] at hxS
        rcases hxS with h | h
        · exact Or.inl ⟨hx, (Finset.mem_inter.mp h).2⟩
        · exact Or.inr ⟨hx, (Finset.mem_inter.mp h).2⟩
    have htree_nonempty : ∀ u : Tree, 1 ≤ u.leaves.card := by
      intro u
      have hne : u.leaves.Nonempty := by
        induction u with
        | leaf v => exact ⟨v, by simp [Tree.leaves]⟩
        | node _ l _ ihl _ => exact ihl.mono Finset.subset_union_left
      exact Finset.Nonempty.card_pos hne
    have hL1 : 1 ≤ R1.card + C1.card := by
      have hd : Disjoint R1 C1 := disjoint_rowBase_colBase.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd, ht1_eq]
      exact htree_nonempty t1
    have hL2 : 1 ≤ R2.card + C2.card := by
      have hd : Disjoint R2 C2 := disjoint_rowBase_colBase.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd, ht2_eq]
      exact htree_nonempty t2
    have hA_lt := tree_eval_lt t1 ht1sub
    have hB_lt := tree_eval_lt t2 ht2sub
    cases isAnd with
    | false =>
      simp only [Tree.eval] at hev
      exact split_impossible targetM max22M (by decide) max22M_sub
        no_all_one_row_M no_all_one_col_M targetM_row_antichain targetM_col_antichain
        case1_M case2_M_cover case2_M_pairs
        t1.eval t2.eval hA_lt hB_lt hev R1 C1 R2 C2
        (fun w i => w.testBit (5 * i.val)) (fun w j => w.testBit j.val)
        hRsum hCsum hL1 hL2
        (fun i1 i2 h => (rowVec_le_iff _ _ _).mpr (tree_mono_row t1 ht1sub i1 i2 h))
        (fun j1 j2 h => (colVec_le_iff _ _ _).mpr (tree_mono_col t1 ht1sub j1 j2 h))
        (fun i1 i2 h => (rowVec_le_iff _ _ _).mpr (tree_mono_row t2 ht2sub i1 i2 h))
        (fun j1 j2 h => (colVec_le_iff _ _ _).mpr (tree_mono_col t2 ht2sub j1 j2 h))
    | true =>
      simp only [Tree.eval] at hev
      have hABinv : ((fullMask ^^^ t1.eval) ||| (fullMask ^^^ t2.eval)) = targetInv := by
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < 25
        · have hevk := congrArg (fun n => n.testBit k) hev
          have hinv : targetInv.testBit k = !targetM.testBit k := by
            have : ∀ m : Fin 25, targetInv.testBit m.val = !targetM.testBit m.val := by decide
            exact this ⟨k, hk⟩
          rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_xor, fullMask_testBit k hk, hinv]
          rw [Nat.testBit_and] at hevk
          rw [← hevk]
          cases t1.eval.testBit k <;> cases t2.eval.testBit k <;> simp
        · have h1 := testBit_of_lt_pow_ge (xor_full_lt t1.eval hA_lt) (by omega : 25 ≤ k)
          have h2 := testBit_of_lt_pow_ge (xor_full_lt t2.eval hB_lt) (by omega : 25 ≤ k)
          have h3 := testBit_of_lt_pow_ge (by decide : targetInv < 2 ^ 25) (by omega : 25 ≤ k)
          simp [Nat.testBit_or, h1, h2, h3]
      have hcomp_row : ∀ (u : Tree) (hu : u.leaves ⊆ baseSet) (i1 i2 : Fin 5),
          (∀ w ∈ u.leaves ∩ rowBase, !w.testBit (5 * i1.val) = true → !w.testBit (5 * i2.val) = true) →
          (rowVec (fullMask ^^^ u.eval) i1 &&& rowVec (fullMask ^^^ u.eval) i2) = rowVec (fullMask ^^^ u.eval) i1 := by
        intro u hu i1 i2 h
        rw [rowVec_le_iff]
        intro j hj
        have h1 : 5 * i1.val + j.val < 25 := by omega
        have h2 : 5 * i2.val + j.val < 25 := by omega
        rw [Nat.testBit_xor, fullMask_testBit _ h1] at hj
        rw [Nat.testBit_xor, fullMask_testBit _ h2]
        have hu1 : u.eval.testBit (5 * i1.val + j.val) = false := by
          cases htb : u.eval.testBit (5 * i1.val + j.val) <;> simp_all
        have hR : ∀ w ∈ u.leaves ∩ rowBase, w.testBit (5 * i2.val) = true → w.testBit (5 * i1.val) = true := by
          intro w hw hw2
          by_contra hw1
          have hw1' : !w.testBit (5 * i1.val) = true := by
            cases htb : w.testBit (5 * i1.val) <;> simp_all
          have hw2' := h w hw hw1'
          rw [hw2] at hw2'; simp at hw2'
        cases htb2 : u.eval.testBit (5 * i2.val + j.val) with
        | false => simp
        | true =>
          have := tree_mono_row u hu i2 i1 hR j htb2
          rw [hu1] at this; exact Bool.noConfusion this
      have hcomp_col : ∀ (u : Tree) (hu : u.leaves ⊆ baseSet) (j1 j2 : Fin 5),
          (∀ w ∈ u.leaves ∩ colBase, !w.testBit j1.val = true → !w.testBit j2.val = true) →
          (colVec (fullMask ^^^ u.eval) j1 &&& colVec (fullMask ^^^ u.eval) j2) = colVec (fullMask ^^^ u.eval) j1 := by
        intro u hu j1 j2 h
        rw [colVec_le_iff]
        intro i hi
        have h1 : 5 * i.val + j1.val < 25 := by omega
        have h2 : 5 * i.val + j2.val < 25 := by omega
        rw [Nat.testBit_xor, fullMask_testBit _ h1] at hi
        rw [Nat.testBit_xor, fullMask_testBit _ h2]
        have hu1 : u.eval.testBit (5 * i.val + j1.val) = false := by
          cases htb : u.eval.testBit (5 * i.val + j1.val) <;> simp_all
        have hC : ∀ w ∈ u.leaves ∩ colBase, w.testBit j2.val = true → w.testBit j1.val = true := by
          intro w hw hw2
          by_contra hw1
          have hw1' : !w.testBit j1.val = true := by
            cases htb : w.testBit j1.val <;> simp_all
          have hw2' := h w hw hw1'
          rw [hw2] at hw2'; simp at hw2'
        cases htb2 : u.eval.testBit (5 * i.val + j2.val) with
        | false => simp
        | true =>
          have := tree_mono_col u hu j2 j1 hC i htb2
          rw [hu1] at this; exact Bool.noConfusion this
      exact split_impossible targetInv max22Inv (by decide) max22Inv_sub
        no_all_one_row_Inv no_all_one_col_Inv targetInv_row_antichain targetInv_col_antichain
        case1_Inv case2_Inv_cover case2_Inv_pairs
        (fullMask ^^^ t1.eval) (fullMask ^^^ t2.eval) (xor_full_lt _ hA_lt) (xor_full_lt _ hB_lt) hABinv
        R1 C1 R2 C2
        (fun w i => !w.testBit (5 * i.val)) (fun w j => !w.testBit j.val)
        hRsum hCsum hL1 hL2
        (hcomp_row t1 ht1sub) (hcomp_col t1 ht1sub) (hcomp_row t2 ht2sub) (hcomp_col t2 ht2sub)

end PEqualNP.Outside.L_meta_61547

theorem PEqualNP.Outside.L_meta_61547 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 26957187 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L_meta_61547.main
