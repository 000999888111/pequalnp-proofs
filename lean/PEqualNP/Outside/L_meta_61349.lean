import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61349

abbrev Cell := Fin 5 × Fin 5
abbrev G := Set Cell × Set Cell × Bool
def step (A : Set (Set Cell)) (g : G) : Set (Set Cell) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def Closed (P : Set Cell → Prop) : Prop := ∀ a b, P a → P b → P (a ∩ b) ∧ P (a ∪ b)
def RowSet (t : Set Cell) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def ColSet (t : Set Cell) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}
def Free : Set (Set Cell) := {t | RowSet t ∨ ColSet t}

open Classical in
lemma frontier : ∀ (gs : List G) (A : Set (Set Cell)) (W : Finset (Set Cell)),
    (∀ w ∈ W, w ∈ gs.foldl step A) →
    ∃ V : Finset (Set Cell), (∀ v ∈ V, v ∈ A) ∧ V.card ≤ W.card + gs.length ∧
      ∀ P, Closed P → (∀ v ∈ V, P v) → ∀ w ∈ W, P w := by
  intro gs
  induction gs with
  | nil =>
    intro A W h
    exact ⟨W, h, by simp, fun _ _ hv => hv⟩
  | cons g gs ih =>
    intro A W h
    obtain ⟨V, hVA, hcard, hP⟩ := ih (step A g) W h
    set out : Set Cell := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1 with hout
    have old : ∀ v ∈ V, v ≠ out → v ∈ A := by
      intro v hv hne
      rcases hVA v hv with h1 | ⟨_, _, h3⟩
      · exact h1
      · exact absurd h3 hne
    by_cases hc : out ∈ V ∧ out ∉ A
    · have inputs : g.1 ∈ A ∧ g.2.1 ∈ A := by
        rcases hVA out hc.1 with h1 | ⟨h1, h2, _⟩
        · exact absurd h1 hc.2
        · exact ⟨h1, h2⟩
      refine ⟨insert g.1 (insert g.2.1 (V.erase out)), ?_, ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨hne, hv⟩
        · exact inputs.1
        · exact inputs.2
        · exact old v hv hne
      · have h1 := Finset.card_insert_le g.1 (insert g.2.1 (V.erase out))
        have h2 := Finset.card_insert_le g.2.1 (V.erase out)
        have h3 := Finset.card_erase_add_one hc.1
        simp only [List.length_cons]
        omega
      · intro P hclosed hv
        refine hP P hclosed ?_
        intro v hvV
        by_cases he : v = out
        · have h1 := hv g.1 (by simp)
          have h2 := hv g.2.1 (by simp)
          rw [he, hout]
          split
          · exact (hclosed _ _ h1 h2).1
          · exact (hclosed _ _ h1 h2).2
        · exact hv v (by simp [he, hvV])
    · refine ⟨V, ?_, ?_, hP⟩
      · intro v hv
        by_cases he : v = out
        · by_contra hn
          exact hc ⟨he ▸ hv, he ▸ hn⟩
        · exact old v hv he
      · simp only [List.length_cons]
        omega

def Picks (n : ℕ) (bad : Fin n → Fin n → Bool) : Prop :=
  ∀ v : Fin n → Bool × Bool × Bool, ∃ k l : Fin n, bad k l = true ∧
    ((v k).1 = true → (v l).1 = true) ∧ ((v k).2.1 = true → (v l).2.1 = true) ∧
    ((v k).2.2 = true → (v l).2.2 = true)

def le3 (x y : ℕ) : Bool := Nat.land x y == x
def all8 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7
def clash (bad : ℕ → ℕ → Bool) (sig : List ℕ) (v : ℕ) : Bool :=
  (List.range sig.length).any fun j =>
    (bad j sig.length && le3 (sig.getD j 0) v) || (bad sig.length j && le3 v (sig.getD j 0))
def search (bad : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel + 1, sig => all8 fun v => clash bad sig v || search bad fuel (sig ++ [v])

lemma all8_spec {f : ℕ → Bool} (h : all8 f = true) : ∀ x, x < 8 → f x = true := by
  intro x hx
  simp only [all8, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma search_sound (bad : ℕ → ℕ → Bool) (v : ℕ → ℕ) (hv : ∀ k, v k < 8) :
    ∀ fuel n, search bad fuel ((List.range n).map v) = true →
      ∃ k l, k < n + fuel ∧ l < n + fuel ∧ bad k l = true ∧ le3 (v k) (v l) = true := by
  intro fuel
  induction fuel with
  | zero => intro n h; simp [search] at h
  | succ fuel ih =>
    intro n h
    have h1 := all8_spec h (v n) (hv n)
    rcases (Bool.or_eq_true _ _).mp h1 with hc | hs
    · simp only [clash, List.any_eq_true, List.length_map, List.length_range, List.mem_range] at hc
      obtain ⟨j, hj, hp⟩ := hc
      have hg : ((List.range n).map v).getD j 0 = v j := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hg] at hp
      rcases (Bool.or_eq_true _ _).mp hp with hp | hp
      · rw [Bool.and_eq_true] at hp
        exact ⟨j, n, by omega, by omega, hp.1, hp.2⟩
      · rw [Bool.and_eq_true] at hp
        exact ⟨n, j, by omega, by omega, hp.1, hp.2⟩
    · have e : (List.range n).map v ++ [v n] = (List.range (n + 1)).map v := by
        simp [List.range_succ]
      rw [e] at hs
      obtain ⟨k, l, hk, hl, hb, hle⟩ := ih (n + 1) hs
      exact ⟨k, l, by omega, by omega, hb, hle⟩

def code (a : Bool × Bool × Bool) : ℕ := a.1.toNat + 2 * a.2.1.toNat + 4 * a.2.2.toNat
lemma code_lt : ∀ a, code a < 8 := by decide
lemma code_le : ∀ a b, le3 (code a) (code b) = true →
    (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true) := by
  decide

lemma picks_of_search (n : ℕ) (bad : ℕ → ℕ → Bool) (h : search bad n [] = true) :
    Picks n (fun k l => bad k.val l.val) := by
  intro w
  set v : ℕ → ℕ := fun k => if hk : k < n then code (w ⟨k, hk⟩) else 0 with hvdef
  have hv : ∀ k, v k < 8 := by
    intro k
    simp only [hvdef]
    split
    · exact code_lt _
    · omega
  obtain ⟨k, l, hk, hl, hb, hle⟩ := search_sound bad v hv n 0 (by simpa using h)
  have hk' : k < n := by omega
  have hl' : l < n := by omega
  simp only [hvdef, dif_pos hk', dif_pos hl'] at hle
  exact ⟨⟨k, hk'⟩, ⟨l, hl'⟩, hb, code_le _ _ hle⟩

open Classical in
lemma axis (m : Fin 5 → Fin 5 → Cell) (S V : Finset (Set Cell)) (T : Set Cell) (hS : S.card ≤ 3)
    (mine : ∀ s ∈ S, ∀ i j j', m i j ∈ s ↔ m i j' ∈ s)
    (other : ∀ s ∈ V, s ∉ S → ∀ i i' j, m i j ∈ s ↔ m i' j ∈ s)
    (use : ∀ P, Closed P → (∀ v ∈ V, P v) → P T)
    (n : ℕ) (bad : Fin n → Fin n → Bool) (picks : Picks n bad)
    (r : Fin n → Fin 5) (inc : ∀ k l, bad k l = true → ∃ j, m (r k) j ∈ T ∧ m (r l) j ∉ T) : False := by
  set t : ℕ → Set Cell := fun n => S.toList.getD n ∅ with ht
  have tind : ∀ n i j j', m i j ∈ t n ↔ m i j' ∈ t n := by
    intro n i j j'
    by_cases hn : n < S.toList.length
    · have : t n ∈ S := by
        simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
        exact Finset.mem_toList.mp (List.getElem_mem hn)
      exact mine _ this i j j'
    · simp [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  obtain ⟨k, l, hkl, h0, h1, h2⟩ := picks (fun k =>
    (decide (m (r k) 0 ∈ t 0), decide (m (r k) 0 ∈ t 1), decide (m (r k) 0 ∈ t 2)))
  simp only [decide_eq_true_eq] at h0 h1 h2
  have low : ∀ s ∈ S, ∀ j, m (r k) j ∈ s → m (r l) j ∈ s := by
    intro s hs j hj
    obtain ⟨n, hn, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs)
    have hs' : t n = s := by
      simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some, hget]
    have hn3 : n < 3 := lt_of_lt_of_le hn (by simpa using hS)
    have a : m (r k) 0 ∈ t n := (tind n (r k) j 0).mp (hs' ▸ hj)
    have b : m (r l) 0 ∈ t n := by
      have cases3 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases cases3 with rfl | rfl | rfl
      · exact h0 a
      · exact h1 a
      · exact h2 a
    exact hs' ▸ (tind n (r l) 0 j).mp b
  have good : ∀ j, m (r k) j ∈ T → m (r l) j ∈ T := by
    refine use (fun z => ∀ j, m (r k) j ∈ z → m (r l) j ∈ z) ?_ ?_
    · intro a b ha hb
      exact ⟨fun j h => ⟨ha j h.1, hb j h.2⟩, fun j h => h.imp (ha j) (hb j)⟩
    · intro v hv j hj
      by_cases hs : v ∈ S
      · exact low v hs j hj
      · exact (other v hv hs (r k) (r l) j).mp hj
  obtain ⟨j, hin, hout⟩ := inc k l hkl
  exact hout (good j hin)

open Classical in
lemma impossible (gs : List G) (hlen : gs.length ≤ 6) (T : Set Cell) (hT : T ∈ gs.foldl step Free)
    (nr nc : ℕ) (br : Fin nr → Fin nr → Bool) (bc : Fin nc → Fin nc → Bool)
    (pr : Picks nr br) (pc : Picks nc bc) (r : Fin nr → Fin 5) (c : Fin nc → Fin 5)
    (incR : ∀ k l, br k l = true → ∃ j, ((r k, j) : Cell) ∈ T ∧ ((r l, j) : Cell) ∉ T)
    (incC : ∀ k l, bc k l = true → ∃ i, ((i, c k) : Cell) ∈ T ∧ ((i, c l) : Cell) ∉ T) : False := by
  obtain ⟨V, hVF, hcard, hP⟩ := frontier gs Free {T} (by simpa using hT)
  have use : ∀ P, Closed P → (∀ v ∈ V, P v) → P T := fun P h1 h2 => hP P h1 h2 T (by simp)
  have hV : V.card ≤ 7 := by
    simp only [Finset.card_singleton] at hcard
    omega
  have split := Finset.card_filter_add_card_filter_not (s := V) RowSet
  have colOf : ∀ s ∈ V, ¬ RowSet s → ColSet s := fun s hs hn => (hVF s hs).resolve_left hn
  have rowInd : ∀ s, RowSet s → ∀ (i : Fin 5) (j j' : Fin 5), ((i, j) : Cell) ∈ s ↔ ((i, j') : Cell) ∈ s := by
    rintro s ⟨a, rfl⟩ i j j'
    exact Iff.rfl
  have colInd : ∀ s, ColSet s → ∀ (j : Fin 5) (i i' : Fin 5), ((i, j) : Cell) ∈ s ↔ ((i', j) : Cell) ∈ s := by
    rintro s ⟨a, rfl⟩ j i i'
    exact Iff.rfl
  by_cases h : (V.filter RowSet).card ≤ 3
  · refine axis (fun i j => (i, j)) (V.filter RowSet) V T h ?_ ?_ use nr br pr r incR
    · intro s hs i j j'
      exact rowInd s (Finset.mem_filter.mp hs).2 i j j'
    · intro s hs hns i i' j
      have : ¬ RowSet s := fun hr => hns (Finset.mem_filter.mpr ⟨hs, hr⟩)
      exact colInd s (colOf s hs this) j i i'
  · have h' : (V.filter (fun s => ¬ RowSet s)).card ≤ 3 := by omega
    refine axis (fun j i => (i, j)) (V.filter (fun s => ¬ RowSet s)) V T h' ?_ ?_ use nc bc pc c incC
    · intro s hs j i i'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs
      exact colInd s (colOf s h1 h2) j i i'
    · intro s hs hns j j' i
      have : RowSet s := by
        by_contra hn
        exact hns (Finset.mem_filter.mpr ⟨hs, hn⟩)
      exact rowInd s this i j j'

def rr : Fin 4 → Fin 5 := ![1, 2, 3, 4]
def cc : Fin 4 → Fin 5 := ![0, 1, 2, 3]
def brn (k l : ℕ) : Bool := Nat.testBit 31708 (4 * k + l)
def bcn (k l : ℕ) : Bool := Nat.testBit 27614 (4 * k + l)
def br (k l : Fin 4) : Bool := brn k.val l.val
def bc (k l : Fin 4) : Bool := bcn k.val l.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma rowPicks : Picks 4 br := picks_of_search 4 brn (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma colPicks : Picks 4 bc := picks_of_search 4 bcn (by decide +kernel)

lemma rowBits : ∀ k l : Fin 4, br k l = true → ∃ j : Fin 5,
    Nat.testBit 31308993 (5 * (rr k).val + j.val) = true ∧ ¬ Nat.testBit 31308993 (5 * (rr l).val + j.val) = true := by
  decide +kernel

lemma colBits : ∀ k l : Fin 4, bc k l = true → ∃ i : Fin 5,
    Nat.testBit 31308993 (5 * i.val + (cc k).val) = true ∧ ¬ Nat.testBit 31308993 (5 * i.val + (cc l).val) = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_61349

open PEqualNP.Outside.L_meta_61349 in
theorem PEqualNP.Outside.L_meta_61349 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31308993 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  exact impossible gs hlen _ hmem 4 4 br bc rowPicks colPicks rr cc rowBits colBits
