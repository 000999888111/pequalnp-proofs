import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61345

abbrev Mask := Finset (Fin 5 × Fin 5)

noncomputable def toMask (s : Set (Fin 5 × Fin 5)) : Mask :=
  Finset.univ.filter (fun p : Fin 5 × Fin 5 => @decide (p ∈ s) (Classical.propDecidable _))

def goal : Mask :=
  Finset.univ.filter (fun p : Fin 5 × Fin 5 => Nat.testBit 31304897 (5 * p.1.val + p.2.val))

def ops (a b : Mask) : Finset Mask := {a ∩ b, a ∪ b}

def build (goal : Mask) : ℕ → Finset Mask → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build goal k (insert z available)

def live (goal : Mask) : ℕ → Finset Mask → Prop
  | 0, s => s = {goal}
  | k + 1, s => live goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset Mask, s = insert a (insert b rest) ∧ live goal k (insert z rest)

private theorem compress {goal : Mask} {k : ℕ} {available : Finset Mask}
    (h : build goal k available) : ∃ s ⊆ available, live goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

private theorem live_card {goal : Mask} {k : ℕ} {s : Finset Mask}
    (h : live goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

private theorem live_separates {goal : Mask} (D : Mask → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset Mask} (h : live goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

def stepSet (A : Set (Set (Fin 5 × Fin 5)))
    (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) :
    Set (Set (Fin 5 × Fin 5)) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

private lemma toMask_inter (s t : Set (Fin 5 × Fin 5)) :
    toMask (s ∩ t) = toMask s ∩ toMask t := by
  ext p
  simp [toMask]

private lemma toMask_union (s t : Set (Fin 5 × Fin 5)) :
    toMask (s ∪ t) = toMask s ∪ toMask t := by
  ext p
  simp [toMask]

private lemma foldl_imp_build
    (gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool))
    (A : Set (Set (Fin 5 × Fin 5))) (avail : Finset Mask)
    (T : Set (Fin 5 × Fin 5))
    (hsub : ∀ t ∈ A, toMask t ∈ avail)
    (ht : T ∈ gs.foldl stepSet A) :
    build (toMask T) gs.length avail := by
  induction gs generalizing A avail with
  | nil =>
    exact hsub T ht
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons] at ht ⊢
    by_cases hg : g.1 ∈ A ∧ g.2.1 ∈ A
    · let z : Set (Fin 5 × Fin 5) := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
      have hz_ops : toMask z ∈ ops (toMask g.1) (toMask g.2.1) := by
        cases h : g.2.2 <;> simp [z, h, ops, toMask_inter, toMask_union]
      have hsub' : ∀ t ∈ stepSet A g, toMask t ∈ insert (toMask z) avail := by
        intro t ht'
        rcases ht' with hA | ⟨_, _, rfl⟩
        · exact Finset.mem_insert_of_mem (hsub t hA)
        · exact Finset.mem_insert_self _ _
      by_cases heq : toMask g.1 = toMask g.2.1
      · have hzeq : toMask z = toMask g.1 := by
          cases h : g.2.2 <;> simp [z, h, toMask_inter, toMask_union, heq]
        have hins : insert (toMask z) avail = avail := by
          rw [hzeq]
          exact Finset.insert_eq_of_mem (hsub _ hg.1)
        rw [hins] at hsub'
        exact Or.inl (ih (stepSet A g) avail hsub' ht)
      · exact Or.inr ⟨toMask g.1, hsub _ hg.1, toMask g.2.1, hsub _ hg.2, heq,
          toMask z, hz_ops, ih (stepSet A g) (insert (toMask z) avail) hsub' ht⟩
    · have hsame : stepSet A g = A := by
        ext t
        simp only [stepSet, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (hA | ⟨h1, h2, _⟩)
          · exact hA
          · exact False.elim (hg ⟨h1, h2⟩)
        · exact Or.inl
      rw [hsame] at ht
      exact Or.inl (ih A avail hsub ht)

def isRow (w : Mask) : Prop :=
  ∃ a : Finset (Fin 5), ∀ p : Fin 5 × Fin 5, p ∈ w ↔ p.1 ∈ a

def isCol (w : Mask) : Prop :=
  ∃ a : Finset (Fin 5), ∀ p : Fin 5 × Fin 5, p ∈ w ↔ p.2 ∈ a

noncomputable def baseFin : Finset Mask :=
  by
    classical
    exact (Finset.univ.filter isRow) ∪ (Finset.univ.filter isCol)

private lemma not_isRow_and_isCol {w : Mask} (hw0 : w ≠ ∅) (hw1 : w ≠ Finset.univ)
    (hr : isRow w) (hc : isCol w) : False := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hc
  by_cases ha0 : a = ∅
  · apply hw0
    ext p
    simp [ha, ha0]
  · obtain ⟨r, hr_mem⟩ := Finset.nonempty_iff_ne_empty.mpr ha0
    have hb_univ : ∀ c : Fin 5, c ∈ b := by
      intro c
      exact (hb (r, c)).mp ((ha (r, c)).mpr hr_mem)
    apply hw1
    ext p
    simp [hb, hb_univ p.2]

private lemma row_sep (a b : Fin 5) (w : Mask)
    (hw_base : w ∈ baseFin)
    (hD : ∃ c : Fin 5, (a, c) ∈ w ∧ (b, c) ∉ w) :
    w ≠ ∅ ∧ w ≠ Finset.univ ∧ isRow w ∧
      (∃ c : Fin 5, (a, c) ∈ w) ∧ (∀ c : Fin 5, (b, c) ∉ w) := by
  obtain ⟨c, hac, hbc⟩ := hD
  have hw0 : w ≠ ∅ := by intro h; simp [h] at hac
  have hw1 : w ≠ Finset.univ := by intro h; simp [h] at hbc
  have hrc : isRow w ∨ isCol w := by
    classical
    simpa [baseFin] using hw_base
  rcases hrc with hr | hc
  · obtain ⟨s, hs⟩ := hr
    have ha : a ∈ s := (hs (a, c)).mp hac
    have hb : b ∉ s := fun h => hbc ((hs (b, c)).mpr h)
    refine ⟨hw0, hw1, ⟨s, hs⟩, ⟨c, hac⟩, fun c' h => hb ((hs (b, c')).mp h)⟩
  · obtain ⟨s, hs⟩ := hc
    have hcs : c ∈ s := (hs (a, c)).mp hac
    exact False.elim (hbc ((hs (b, c)).mpr hcs))

private lemma col_sep (a b : Fin 5) (w : Mask)
    (hw_base : w ∈ baseFin)
    (hD : ∃ r : Fin 5, (r, a) ∈ w ∧ (r, b) ∉ w) :
    w ≠ ∅ ∧ w ≠ Finset.univ ∧ isCol w ∧
      (∃ r : Fin 5, (r, a) ∈ w) ∧ (∀ r : Fin 5, (r, b) ∉ w) := by
  obtain ⟨r, hra, hrb⟩ := hD
  have hw0 : w ≠ ∅ := by intro h; simp [h] at hra
  have hw1 : w ≠ Finset.univ := by intro h; simp [h] at hrb
  have hrc : isRow w ∨ isCol w := by
    classical
    simpa [baseFin] using hw_base
  rcases hrc with hr | hc
  · obtain ⟨s, hs⟩ := hr
    have hrs : r ∈ s := (hs (r, a)).mp hra
    exact False.elim (hrb ((hs (r, b)).mpr hrs))
  · obtain ⟨s, hs⟩ := hc
    have ha : a ∈ s := (hs (r, a)).mp hra
    have hb : b ∉ s := fun h => hrb ((hs (r, b)).mpr h)
    refine ⟨hw0, hw1, ⟨s, hs⟩, ⟨r, hra⟩, fun r' h => hb ((hs (r', b)).mp h)⟩

private lemma hops_row (a b : Fin 5) (x y z : Mask) (hz : z ∈ ops x y)
    (h : ∃ c : Fin 5, (a, c) ∈ z ∧ (b, c) ∉ z) :
    (∃ c : Fin 5, (a, c) ∈ x ∧ (b, c) ∉ x) ∨ (∃ c : Fin 5, (a, c) ∈ y ∧ (b, c) ∉ y) := by
  obtain ⟨c, hac, hbc⟩ := h
  simp only [ops, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · simp only [Finset.mem_inter, not_and] at hac hbc
    by_cases hbx : (b, c) ∈ x
    · exact Or.inr ⟨c, hac.2, hbc hbx⟩
    · exact Or.inl ⟨c, hac.1, hbx⟩
  · simp only [Finset.mem_union, not_or] at hac hbc
    rcases hac with hax | hay
    · exact Or.inl ⟨c, hax, hbc.1⟩
    · exact Or.inr ⟨c, hay, hbc.2⟩

private lemma hops_col (a b : Fin 5) (x y z : Mask) (hz : z ∈ ops x y)
    (h : ∃ r : Fin 5, (r, a) ∈ z ∧ (r, b) ∉ z) :
    (∃ r : Fin 5, (r, a) ∈ x ∧ (r, b) ∉ x) ∨ (∃ r : Fin 5, (r, a) ∈ y ∧ (r, b) ∉ y) := by
  obtain ⟨r, hra, hrb⟩ := h
  simp only [ops, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · simp only [Finset.mem_inter, not_and] at hra hrb
    by_cases hbx : (r, b) ∈ x
    · exact Or.inr ⟨r, hra.2, hrb hbx⟩
    · exact Or.inl ⟨r, hra.1, hbx⟩
  · simp only [Finset.mem_union, not_or] at hra hrb
    rcases hra with hax | hay
    · exact Or.inl ⟨r, hax, hrb.1⟩
    · exact Or.inr ⟨r, hay, hrb.2⟩

private lemma mem_goal_iff (r c : Fin 5) :
    (r, c) ∈ goal ↔ Nat.testBit 31304897 (5 * r.val + c.val) = true := by
  simp [goal]

private lemma row_diff (r1 r2 c : Fin 5)
    (h1 : Nat.testBit 31304897 (5 * r1.val + c.val) = true)
    (h2 : Nat.testBit 31304897 (5 * r2.val + c.val) = false) :
    ∃ c' : Fin 5, (r1, c') ∈ goal ∧ (r2, c') ∉ goal :=
  ⟨c, (mem_goal_iff r1 c).mpr h1, fun h => Bool.noConfusion (h2.symm.trans ((mem_goal_iff r2 c).mp h))⟩

private lemma col_diff (c1 c2 r : Fin 5)
    (h1 : Nat.testBit 31304897 (5 * r.val + c1.val) = true)
    (h2 : Nat.testBit 31304897 (5 * r.val + c2.val) = false) :
    ∃ r' : Fin 5, (r', c1) ∈ goal ∧ (r', c2) ∉ goal :=
  ⟨r, (mem_goal_iff r c1).mpr h1, fun h => Bool.noConfusion (h2.symm.trans ((mem_goal_iff r c2).mp h))⟩

private abbrev Vec3 := Bool × Bool × Bool

private def subB (a b : Vec3) : Bool :=
  (!a.1 || b.1) && (!a.2.1 || b.2.1) && (!a.2.2 || b.2.2)

private def listCode {α : Type} (L : List α) (has : α → Bool) : Vec3 :=
  (match L[0]? with | some w => has w | none => false,
   match L[1]? with | some w => has w | none => false,
   match L[2]? with | some w => has w | none => false)

private lemma not_subB_of_sep {α : Type} (L : List α) (hL : L.length ≤ 3)
    (hasA hasB : α → Bool) (hsep : ∃ w ∈ L, hasA w = true ∧ hasB w = false) :
    subB (listCode L hasA) (listCode L hasB) = false := by
  obtain ⟨w, hw, ha, hb⟩ := hsep
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi3 : i < 3 := lt_of_lt_of_le hi hL
  have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h012 with rfl | rfl | rfl
  · simp [listCode, subB, List.getElem?_eq_getElem hi, ha, hb]
  · simp [listCode, subB, List.getElem?_eq_getElem hi, ha, hb]
  · simp [listCode, subB, List.getElem?_eq_getElem hi, ha, hb]

private lemma no_row_codes (s1 s2 s3 s4 : Vec3) :
    ¬ (!subB s1 s2 && !subB s1 s3 && !subB s1 s4 &&
       !subB s2 s1 && !subB s2 s4 &&
       !subB s3 s1 && !subB s3 s2 && !subB s3 s4 &&
       !subB s4 s1 && !subB s4 s2 && !subB s4 s3) := by
  rcases s1 with ⟨a1, b1, c1⟩; rcases s2 with ⟨a2, b2, c2⟩
  rcases s3 with ⟨a3, b3, c3⟩; rcases s4 with ⟨a4, b4, c4⟩
  cases a1 <;> cases b1 <;> cases c1 <;>
    cases a3 <;> cases b3 <;> cases c3 <;>
    simp [subB] <;>
    cases a4 <;> cases b4 <;> cases c4 <;>
    simp <;>
    cases a2 <;> cases b2 <;> cases c2 <;>
    simp

private lemma no_col_codes (c0 c1 c2 c3 : Vec3) :
    ¬ (!subB c1 c0 && !subB c1 c2 && !subB c1 c3 &&
       !subB c2 c0 && !subB c2 c1 && !subB c2 c3 &&
       !subB c0 c1 && !subB c0 c2 && !subB c0 c3 &&
       !subB c3 c1 && !subB c3 c2) := by
  rcases c0 with ⟨a0, b0, d0⟩; rcases c1 with ⟨a1, b1, d1⟩
  rcases c2 with ⟨a2, b2, d2⟩; rcases c3 with ⟨a3, b3, d3⟩
  cases a1 <;> cases b1 <;> cases d1 <;>
    cases a2 <;> cases b2 <;> cases d2 <;>
    simp [subB] <;>
    cases a0 <;> cases b0 <;> cases d0 <;>
    simp <;>
    cases a3 <;> cases b3 <;> cases d3 <;>
    simp

theorem main : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31304897 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl stepSet
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, hmem⟩
  let A0 : Set (Set (Fin 5 × Fin 5)) :=
    {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
  have hsub0 : ∀ t ∈ A0, toMask t ∈ baseFin := by
    intro t ht
    classical
    simp only [A0, Set.mem_ofPred_eq] at ht
    simp only [baseFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine Or.inl ⟨Finset.univ.filter (fun i : Fin 5 => i ∈ a), ?_⟩
      intro p; simp [toMask]
    · refine Or.inr ⟨Finset.univ.filter (fun i : Fin 5 => i ∈ a), ?_⟩
      intro p; simp [toMask]
  let T : Set (Fin 5 × Fin 5) :=
    {p : Fin 5 × Fin 5 | Nat.testBit 31304897 (5 * p.1.val + p.2.val) = true}
  have hT_eq : toMask T = goal := by
    ext p
    simp [T, goal, toMask]
  have hb : build goal gs.length baseFin := by
    rw [← hT_eq]
    exact foldl_imp_build gs A0 baseFin T hsub0 hmem
  obtain ⟨s, hs_sub, hlive⟩ := compress hb
  have hcard : s.card ≤ 7 := (live_card hlive).trans (by omega)
  classical
  let sR := s.filter (fun w => w ≠ ∅ ∧ w ≠ Finset.univ ∧ isRow w)
  let sC := s.filter (fun w => w ≠ ∅ ∧ w ≠ Finset.univ ∧ isCol w)
  have hdisj : Disjoint sR sC := by
    rw [Finset.disjoint_left]
    intro w hwR hwC
    simp only [sR, Finset.mem_filter] at hwR
    simp only [sC, Finset.mem_filter] at hwC
    exact not_isRow_and_isCol hwR.2.1 hwR.2.2.1 hwR.2.2.2 hwC.2.2.2
  have hunion_sub : sR ∪ sC ⊆ s := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum : sR.card + sC.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans hcard
  by_cases hR3 : sR.card ≤ 3
  · let L := sR.toList
    have hLlen : L.length ≤ 3 := by simpa [L, Finset.length_toList] using hR3
    have getR : ∀ a b : Fin 5, (∃ c : Fin 5, (a, c) ∈ goal ∧ (b, c) ∉ goal) →
        subB (listCode L (fun w => decide (∃ c : Fin 5, (a, c) ∈ w)))
             (listCode L (fun w => decide (∃ c : Fin 5, (b, c) ∈ w))) = false := by
      intro a b hD
      obtain ⟨w, hws, hwD⟩ := live_separates _ hD (hops_row a b) hlive
      obtain ⟨hw0, hw1, hwr, hwa, hwb⟩ := row_sep a b w (hs_sub hws) hwD
      refine not_subB_of_sep L hLlen _ _ ⟨w, ?_, ?_, ?_⟩
      · simpa [L, sR, Finset.mem_toList, Finset.mem_filter] using ⟨hws, hw0, hw1, hwr⟩
      · simp [hwa]
      · simpa [decide_eq_false_iff_not, not_exists] using hwb
    have h12 := getR 1 2 (row_diff 1 2 2 (by decide) (by decide))
    have h13 := getR 1 3 (row_diff 1 3 2 (by decide) (by decide))
    have h14 := getR 1 4 (row_diff 1 4 1 (by decide) (by decide))
    have h21 := getR 2 1 (row_diff 2 1 0 (by decide) (by decide))
    have h24 := getR 2 4 (row_diff 2 4 1 (by decide) (by decide))
    have h31 := getR 3 1 (row_diff 3 1 0 (by decide) (by decide))
    have h32 := getR 3 2 (row_diff 3 2 4 (by decide) (by decide))
    have h34 := getR 3 4 (row_diff 3 4 1 (by decide) (by decide))
    have h41 := getR 4 1 (row_diff 4 1 0 (by decide) (by decide))
    have h42 := getR 4 2 (row_diff 4 2 2 (by decide) (by decide))
    have h43 := getR 4 3 (row_diff 4 3 2 (by decide) (by decide))
    have := no_row_codes
      (listCode L (fun w => decide (∃ c : Fin 5, (1, c) ∈ w)))
      (listCode L (fun w => decide (∃ c : Fin 5, (2, c) ∈ w)))
      (listCode L (fun w => decide (∃ c : Fin 5, (3, c) ∈ w)))
      (listCode L (fun w => decide (∃ c : Fin 5, (4, c) ∈ w)))
    simp [h12, h13, h14, h21, h24, h31, h32, h34, h41, h42, h43] at this
  · have hC3 : sC.card ≤ 3 := by omega
    let L := sC.toList
    have hLlen : L.length ≤ 3 := by simpa [L, Finset.length_toList] using hC3
    have getC : ∀ a b : Fin 5, (∃ r : Fin 5, (r, a) ∈ goal ∧ (r, b) ∉ goal) →
        subB (listCode L (fun w => decide (∃ r : Fin 5, (r, a) ∈ w)))
             (listCode L (fun w => decide (∃ r : Fin 5, (r, b) ∈ w))) = false := by
      intro a b hD
      obtain ⟨w, hws, hwD⟩ := live_separates _ hD (hops_col a b) hlive
      obtain ⟨hw0, hw1, hwc, hwa, hwb⟩ := col_sep a b w (hs_sub hws) hwD
      refine not_subB_of_sep L hLlen _ _ ⟨w, ?_, ?_, ?_⟩
      · simpa [L, sC, Finset.mem_toList, Finset.mem_filter] using ⟨hws, hw0, hw1, hwc⟩
      · simp [hwa]
      · simpa [decide_eq_false_iff_not, not_exists] using hwb
    have h10 := getC 1 0 (col_diff 1 0 1 (by decide) (by decide))
    have h12 := getC 1 2 (col_diff 1 2 2 (by decide) (by decide))
    have h13 := getC 1 3 (col_diff 1 3 1 (by decide) (by decide))
    have h20 := getC 2 0 (col_diff 2 0 1 (by decide) (by decide))
    have h21 := getC 2 1 (col_diff 2 1 4 (by decide) (by decide))
    have h23 := getC 2 3 (col_diff 2 3 1 (by decide) (by decide))
    have h01 := getC 0 1 (col_diff 0 1 0 (by decide) (by decide))
    have h02 := getC 0 2 (col_diff 0 2 0 (by decide) (by decide))
    have h03 := getC 0 3 (col_diff 0 3 0 (by decide) (by decide))
    have h31 := getC 3 1 (col_diff 3 1 4 (by decide) (by decide))
    have h32 := getC 3 2 (col_diff 3 2 2 (by decide) (by decide))
    have := no_col_codes
      (listCode L (fun w => decide (∃ r : Fin 5, (r, 0) ∈ w)))
      (listCode L (fun w => decide (∃ r : Fin 5, (r, 1) ∈ w)))
      (listCode L (fun w => decide (∃ r : Fin 5, (r, 2) ∈ w)))
      (listCode L (fun w => decide (∃ r : Fin 5, (r, 3) ∈ w)))
    simp [h10, h12, h13, h20, h21, h23, h01, h02, h03, h31, h32] at this

end PEqualNP.Outside.L_meta_61345

theorem PEqualNP.Outside.L_meta_61345 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 31304897 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) :=
  PEqualNP.Outside.L_meta_61345.main
