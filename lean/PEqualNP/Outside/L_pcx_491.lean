import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_pcx_491

open Classical

abbrev Half (d : Nat) := Finset (Fin (d / 2)) ⊕ Finset (Fin (d - d / 2))
abbrev Ordinary (k d : Nat) := ((Option (Half d) × Fin k) × Bool) ⊕ Half d
abbrev Slots (k d : Nat) := (Option (Half d) × Fin k) ⊕ Half d
abbrev Vertex (k d : Nat) := (Fin d × Fin 5) ⊕ Ordinary k d

noncomputable def split (d : Nat) : Fin d ≃ Fin (d / 2) ⊕ Fin (d - d / 2) :=
  (finCongr (Nat.add_sub_of_le (Nat.div_le_self d 2)).symm).trans finSumFinEquiv.symm

noncomputable def bit {d : Nat} (h : Half d) (j : Fin d) : Option Bool :=
  match h, split d j with
  | .inl A, .inl x => some (decide (x ∈ A))
  | .inr A, .inr x => some (decide (x ∈ A))
  | _, _ => none

def active {d : Nat} (Z : Finset (Fin d)) (h : Half d) : Prop :=
  ∀ j b, bit h j = some b → (j ∈ Z ↔ b = true)

noncomputable def low {d : Nat} (Z : Finset (Fin d)) : Finset (Fin (d/2)) :=
  Finset.univ.filter (fun x => (split d).symm (.inl x) ∈ Z)

noncomputable def high {d : Nat} (Z : Finset (Fin d)) : Finset (Fin (d-d/2)) :=
  Finset.univ.filter (fun x => (split d).symm (.inr x) ∈ Z)

lemma active_low {d : Nat} (Z : Finset (Fin d)) (l : Finset (Fin (d/2))) :
    active Z (.inl l) ↔ l = low Z := by
  constructor
  · intro h
    ext x
    have hx := h ((split d).symm (.inl x)) (decide (x ∈ l)) (by simp [bit])
    simpa [low] using hx.symm
  · rintro rfl j b hj
    unfold bit at hj
    cases h : split d j with
    | inl x =>
      simp only [h, Option.some.injEq] at hj
      subst b
      have he : (split d).symm (.inl x) = j := by rw [← h, Equiv.symm_apply_apply]
      simp [low, he]
    | inr x => simp [h] at hj

lemma active_high {d : Nat} (Z : Finset (Fin d)) (r : Finset (Fin (d-d/2))) :
    active Z (.inr r) ↔ r = high Z := by
  constructor
  · intro h
    ext x
    have hx := h ((split d).symm (.inr x)) (decide (x ∈ r)) (by simp [bit])
    simpa [high] using hx.symm
  · rintro rfl j b hj
    unfold bit at hj
    cases h : split d j with
    | inl x => simp [h] at hj
    | inr x =>
      simp only [h, Option.some.injEq] at hj
      subst b
      have he : (split d).symm (.inr x) = j := by rw [← h, Equiv.symm_apply_apply]
      simp [high, he]

lemma active_joint {d : Nat} {Z T : Finset (Fin d)} {l : Finset (Fin (d/2))}
    {r : Finset (Fin (d-d/2))} (hzl : active Z (.inl l)) (hzr : active Z (.inr r))
    (htl : active T (.inl l)) (htr : active T (.inr r)) : Z = T := by
  ext j
  cases h : split d j with
  | inl x =>
      have hb : bit (Sum.inl l) j = some (decide (x ∈ l)) := by simp [bit, h]
      exact (hzl j _ hb).trans (htl j _ hb).symm
  | inr x =>
      have hb : bit (Sum.inr r) j = some (decide (x ∈ r)) := by simp [bit, h]
      exact (hzr j _ hb).trans (htr j _ hb).symm

def tag {k d : Nat} : Ordinary k d → Option (Half d)
  | .inl ((t, _), _) => t
  | .inr t => some t

def slot {k d : Nat} : Ordinary k d → Slots k d
  | .inl (s, _) => .inl s
  | .inr t => .inr t

def live {d : Nat} (Z : Finset (Fin d)) (t : Option (Half d)) : Prop :=
  ∀ h, t = some h → active Z h

lemma live_none {d : Nat} (Z : Finset (Fin d)) : live Z none := by simp [live]

lemma live_some {d : Nat} (Z : Finset (Fin d)) (h : Half d) :
    live Z (some h) ↔ active Z h := by simp [live]

def slotTag {k d : Nat} : Slots k d → Option (Half d)
  | .inl (t, _) => t
  | .inr t => some t

lemma tag_slot {k d : Nat} (u : Ordinary k d) : slotTag (slot u) = tag u := by
  rcases u with ⟨⟨t,i⟩,b⟩ | t <;> rfl

def sel {k d : Nat} (j : Fin d) (n : Fin 5) : Vertex k d := .inl (j, n)
def rail {k d : Nat} (t : Option (Half d)) (i : Fin k) (b : Bool) : Vertex k d :=
  .inr (.inl ((t,i),b))
def anchor {k d : Nat} (t : Half d) : Vertex k d := .inr (.inr t)

def shore {k d : Nat} : Ordinary k d → Bool
  | .inl (_,b) => b
  | .inr t => t.isLeft

def blocker (b s : Bool) : Fin 5 :=
  if b then (if s then 4 else 3) else (if s then 2 else 1)

def edge {k d : Nat} (A : Finset (Fin d) → Finset (Finset (Fin k)))
    (u v : Vertex k d) : Prop :=
  (∃ j, (u = sel j 0 ∧ v = sel j 1) ∨ (u = sel j 0 ∧ v = sel j 2) ∨
      (u = sel j 1 ∧ v = sel j 4) ∨ (u = sel j 2 ∧ v = sel j 3)) ∨
  (∃ t i, u = rail t i true ∧ v = rail t i false) ∨
  (∃ t i b, u = rail none i b ∧ v = rail (some t) i (!b)) ∨
  (∃ j t b x, tag x = some t ∧ bit t j = some b ∧
      u = sel j (blocker b (shore x)) ∧ v = .inr x) ∨
  (∃ l r Z, active Z (.inl l) ∧ active Z (.inr r) ∧
    ((¬ (A Z).Nonempty ∧ u = anchor (.inl l) ∧ v = anchor (.inr r)) ∨
     (∃ i, (∀ T ∈ A Z, i ∈ T) ∧ u = anchor (.inl l) ∧ v = rail (some (.inr r)) i false) ∨
     (∃ i, (∀ T ∈ A Z, i ∉ T) ∧ u = rail (some (.inl l)) i true ∧ v = anchor (.inr r)) ∨
     (∃ i j, (∀ T ∈ A Z, i ∈ T → j ∈ T) ∧
         u = rail (some (.inl l)) i true ∧ v = rail (some (.inr r)) j false)))

def color {k d : Nat} : Vertex k d → Prop
  | .inl (_, n) => n = 1 ∨ n = 3
  | .inr x => shore x = true

lemma edge_color {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {u v : Vertex k d} (h : edge A u v) (hu : ∀ j, u ≠ sel j 0)
    (hv : ∀ j, v ≠ sel j 0) : color u ↔ ¬ color v := by
  rcases h with ⟨j, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
    ⟨t,i,rfl,rfl⟩ | ⟨t,i,b,rfl,rfl⟩ | ⟨j,t,b,x,_,_,rfl,rfl⟩ |
    ⟨l,r,Z,_,_, ⟨_,rfl,rfl⟩ | ⟨i,_,rfl,rfl⟩ | ⟨i,_,rfl,rfl⟩ | ⟨i,j,_,rfl,rfl⟩⟩
  · exact (hu j rfl).elim
  · exact (hu j rfl).elim
  · simp [color, sel]
  · simp [color, sel]
  · simp [color, rail, shore]
  · cases b <;> simp [color, rail, shore]
  · change (blocker b (shore x) = 1 ∨ blocker b (shore x) = 3) ↔ ¬ shore x = true
    cases b <;> cases shore x <;> decide
  all_goals simp [color, anchor, rail, shore]

lemma edge_loop {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    (v : Vertex k d) : ¬ edge A v v := by
  intro h
  by_cases hv : ∃ j, v = sel j 0
  · obtain ⟨j,rfl⟩ := hv
    rcases h with ⟨a, h | h | h | h⟩ | h | h | h | h
    · have hh := h.2
      simp [sel] at hh
    · simpa [sel] using h.2
    · simpa [sel] using h.2
    · simpa [sel] using h.2
    · obtain ⟨t,i,h,_⟩ := h; simp [sel,rail] at h
    · obtain ⟨t,i,b,h,_⟩ := h; simp [sel,rail] at h
    · obtain ⟨a,t,b,x,_,_,_,h⟩ := h; simp [sel] at h
    · rcases h with ⟨l,r,Z,_,_, ⟨_,h,_⟩ | ⟨i,_,h,_⟩ | ⟨i,_,h,_⟩ | ⟨i,j,_,h,_⟩⟩ <;>
        simp [sel,rail,anchor] at h
  · have hcontra := edge_color h (not_exists.mp hv) (not_exists.mp hv)
    tauto


open Classical

def selectPattern {d : Nat} (Z : Finset (Fin d)) (j : Fin d) (n : Fin 5) : Prop :=
  if j ∈ Z then n = 1 ∨ n = 2 else n = 0 ∨ n = 3 ∨ n = 4

def ordPattern {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) : Ordinary k d → Prop
  | .inl ((t,i),b) => live Z t ∧ (q i ↔ b = true)
  | .inr t => active Z t

noncomputable def pattern {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) :
    Finset (Vertex k d) :=
  Finset.univ.filter (Sum.elim (fun jn => selectPattern Z jn.1 jn.2) (ordPattern Z q))

lemma pattern_sel {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) (j : Fin d)
    (n : Fin 5) : sel j n ∈ pattern Z q ↔ selectPattern Z j n := by simp [pattern, sel]

lemma pattern_ord {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) (u : Ordinary k d) :
    Sum.inr u ∈ pattern Z q ↔ ordPattern Z q u := by simp [pattern]

lemma pattern_rail {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) (t : Option (Half d))
    (i : Fin k) (b : Bool) : rail t i b ∈ pattern Z q ↔ live Z t ∧ (q i ↔ b = true) := by
  simp [rail, pattern_ord, ordPattern]

lemma pattern_anchor {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) (h : Half d) :
    anchor h ∈ pattern Z q ↔ active Z h := by simp [anchor, pattern_ord, ordPattern]

def Indep {k d : Nat} (A : Finset (Fin d) → Finset (Finset (Fin k)))
    (I : Finset (Vertex k d)) : Prop := ∀ u v, edge A u v → ¬ (u ∈ I ∧ v ∈ I)

noncomputable def labelOf {k d : Nat} (I : Finset (Vertex k d)) : Finset (Fin d) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun j => sel j 0 ∉ I)

lemma mem_labelOf {k d : Nat} {I : Finset (Vertex k d)} {j : Fin d} :
    j ∈ labelOf I ↔ sel j 0 ∉ I := by simp [labelOf]


def flip {k : Nat} (P X : Finset (Fin k)) : Finset (Fin k) :=
  (X \ P) ∪ (P \ X)

theorem flip_mem {k : Nat} {P X : Finset (Fin k)} {i : Fin k} :
    i ∈ flip P X ↔ (i ∈ X ↔ i ∉ P) := by
  classical
  simp only [flip, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem flip_flip {k : Nat} (P X : Finset (Fin k)) : flip P (flip P X) = X := by
  classical
  apply Finset.ext
  intro i
  simp only [flip_mem]
  tauto

def Valid {k : Nat} (A : Finset (Finset (Fin k))) (q : Fin k → Prop) : Prop :=
  A.Nonempty ∧
  (∀ i, (∀ T ∈ A, i ∈ T) → q i) ∧
  (∀ i, (∀ T ∈ A, i ∉ T) → ¬ q i) ∧
  (∀ i j, (∀ T ∈ A, i ∈ T → j ∈ T) → q i → q j)

theorem valid_iff {k : Nat} {A : Finset (Finset (Fin k))} {X : Finset (Fin k)}
    (hclosed : ∀ U ∈ A, ∀ V ∈ A, U ∩ V ∈ A ∧ U ∪ V ∈ A) :
    Valid A (fun i => i ∈ X) ↔ X ∈ A := by
  classical
  constructor
  · rintro ⟨hne, hpos, hneg, himp⟩
    -- Intersect rows that exclude individual coordinates outside X.
    have shrink (R : Finset (Fin k) → Prop)
        (hR : ∀ U V, R U → R V → R (U ∩ V))
        (J : Finset (Fin k)) (hstart : ∃ T ∈ A, R T) :
        (∀ j ∈ J, ∃ T ∈ A, R T ∧ j ∉ T) →
        ∃ T ∈ A, R T ∧ ∀ j ∈ J, j ∉ T := by
      induction J using Finset.induction_on with
      | empty =>
          intro _
          obtain ⟨T, hT, hRT⟩ := hstart
          exact ⟨T, hT, hRT, by simp⟩
      | @insert j J hj ih =>
          intro hs
          obtain ⟨U, hU, hRU, hJU⟩ := ih (fun l hl => hs l (Finset.mem_insert_of_mem hl))
          obtain ⟨V, hV, hRV, hjV⟩ := hs j (Finset.mem_insert_self j J)
          refine ⟨U ∩ V, (hclosed U hU V hV).1, hR U V hRU hRV, ?_⟩
          intro l hl hlUV
          rw [Finset.mem_insert] at hl
          rcases hl with rfl | hl
          · exact hjV (Finset.mem_inter.mp hlUV).2
          · exact hJU l hl (Finset.mem_inter.mp hlUV).1
    have subsetRow (R : Finset (Fin k) → Prop)
        (hR : ∀ U V, R U → R V → R (U ∩ V)) (hstart : ∃ T ∈ A, R T)
        (hs : ∀ j ∉ X, ∃ T ∈ A, R T ∧ j ∉ T) :
        ∃ T ∈ A, R T ∧ T ⊆ X := by
      obtain ⟨T, hT, hRT, hJT⟩ := shrink R hR (Finset.univ \ X) hstart
        (fun j hj => hs j (Finset.mem_sdiff.mp hj).2)
      refine ⟨T, hT, hRT, ?_⟩
      intro j hj
      by_contra hjX
      exact hJT j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjX⟩) hj
    obtain ⟨T₀, hT₀, _, hT₀X⟩ := subsetRow (fun _ => True) (fun _ _ _ _ => trivial)
      (by obtain ⟨T, hT⟩ := hne; exact ⟨T, hT, trivial⟩) (by
        intro j hjX
        by_contra h
        apply hjX
        apply hpos j
        intro T hT
        by_contra hjT
        exact h ⟨T, hT, trivial, hjT⟩)
    have pointRow (i : Fin k) (hi : i ∈ X) : ∃ T ∈ A, i ∈ T ∧ T ⊆ X := by
      refine subsetRow (fun T => i ∈ T) (fun _ _ hU hV => Finset.mem_inter.mpr ⟨hU, hV⟩) ?_ ?_
      · by_contra h
        exact hneg i (fun T hT hiT => h ⟨T, hT, hiT⟩) hi
      · intro j hjX
        by_contra h
        apply hjX
        refine himp i j ?_ hi
        intro T hT hiT
        by_contra hjT
        exact h ⟨T, hT, hiT, hjT⟩
    -- Union the subset rows, covering every requested coordinate.
    have grow (J : Finset (Fin k)) : J ⊆ X → ∃ T ∈ A, T ⊆ X ∧ J ⊆ T := by
      induction J using Finset.induction_on with
      | empty => exact fun _ => ⟨T₀, hT₀, hT₀X, by simp⟩
      | @insert j J hj ih =>
          intro hJX
          obtain ⟨U, hU, hUX, hJU⟩ := ih (by
            intro l hl
            exact hJX (Finset.mem_insert_of_mem hl))
          obtain ⟨V, hV, hjV, hVX⟩ := pointRow j (hJX (Finset.mem_insert_self j J))
          refine ⟨U ∪ V, (hclosed U hU V hV).2, ?_, ?_⟩
          · intro l hl
            exact (Finset.mem_union.mp hl).elim (fun h => hUX h) (fun h => hVX h)
          · intro l hl
            rw [Finset.mem_insert] at hl
            rcases hl with rfl | hl
            · exact Finset.mem_union.mpr (Or.inr hjV)
            · exact Finset.mem_union.mpr (Or.inl (hJU hl))
    obtain ⟨T, hT, hTX, hXT⟩ := grow X (by intro i hi; exact hi)
    have hEq : T = X := by
      apply Finset.ext
      intro i
      exact ⟨fun h => hTX h, fun h => hXT h⟩
    exact hEq ▸ hT
  · intro hX
    exact ⟨⟨X, hX⟩, fun i h => h X hX, fun i h => h X hX,
      fun i j h hi => h X hX hi⟩

theorem flip_image_mem {k : Nat} {P X : Finset (Fin k)}
    {F : Finset (Finset (Fin k))} : flip P X ∈ F.image (flip P) ↔ X ∈ F := by
  constructor
  · intro h
    obtain ⟨Y, hY, heq⟩ := Finset.mem_image.mp h
    have hYX := congrArg (flip P) heq
    simp only [flip_flip] at hYX
    exact hYX ▸ hY
  · intro h
    exact Finset.mem_image.mpr ⟨X, h, rfl⟩

theorem flip_image_closed {k : Nat} {P : Finset (Fin k)}
    {F : Finset (Finset (Fin k))}
    (hclosed : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) :
    ∀ U ∈ F.image (flip P), ∀ V ∈ F.image (flip P),
      U ∩ V ∈ F.image (flip P) ∧ U ∪ V ∈ F.image (flip P) := by
  classical
  intro U hU V hV
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨hinter, hunion⟩ := hclosed X hX Y hY
  constructor
  · refine Finset.mem_image.mpr ⟨_, hinter, ?_⟩
    apply Finset.ext
    intro i
    simp only [flip_mem, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  · refine Finset.mem_image.mpr ⟨_, hunion, ?_⟩
    apply Finset.ext
    intro i
    simp only [flip_mem, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto


lemma transport {k d : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (w : V → Nat) (p : Fin k ↪ V) (a : Fin d ↪ V)
    (S : V → Prop) (F : Finset (Fin d) → Finset (Finset (Fin k)))
    (hN : Fintype.card V ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)))
    (hw : ∀ v, 0 < w v ∧ w v ≤ 2*(Fintype.card V+1))
    (hpa : ∀ i j, p i ≠ a j) (hloop : ∀ v, ¬ E v v)
    (hbi : ∀ u v, E u v → (∀ j, u ≠ a j) → (∀ j, v ≠ a j) → (S u ↔ ¬ S v))
    (hcount : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      ∀ Z X, (Finset.univ.filter (fun I : Finset V =>
        (∀ u v, E u v → ¬ (u ∈ I ∧ v ∈ I)) ∧
        (∀ J : Finset V, (∀ u v, E u v → ¬ (u ∈ J ∧ v ∈ J)) → J.sum w ≤ I.sum w) ∧
        Finset.univ.filter (fun j => a j ∉ I) = Z ∧
        Finset.univ.filter (fun i => p i ∉ I) = X)).card = if X ∈ F Z then 1 else 0) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin k ↪ Fin N) (a : Fin d ↪ Fin N) (S : Finset (Fin N)),
      let D := Finset.univ.image a
      let opt := fun (C : Finset (Fin N)) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
      N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
      (∀ v, 0 < w v ∧ w v ≤ 2*(N+1)) ∧
      (∀ i, p i ∉ D) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      ∀ Z X, (Finset.univ.filter (fun C : Finset (Fin N) =>
        opt C ∧ Finset.univ.filter (fun j => a j ∈ C) = Z ∧
        Finset.univ.filter (fun i => p i ∈ C) = X)).card =
        if X ∈ F Z then 1 else 0 := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let N := Fintype.card V
  let r : V ≃ Fin N := Fintype.equivFin V
  let W : Fin N → Nat := fun u => w (r.symm u)
  let P := p.trans r.toEmbedding
  let A := a.trans r.toEmbedding
  let D : Finset (Fin N) := Finset.univ.image A
  let S' : Finset (Fin N) := Finset.univ.filter (fun u => S (r.symm u))
  let G : Finset (Fin N × Fin N) := Finset.univ.filter (fun e => e.1 < e.2 ∧
    (E (r.symm e.1) (r.symm e.2) ∨ E (r.symm e.2) (r.symm e.1)))
  let ind (I : Finset V) := ∀ u v, E u v → ¬ (u ∈ I ∧ v ∈ I)
  let cov (C : Finset (Fin N)) := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let COf (I : Finset V) : Finset (Fin N) := Finset.univ \ I.map r.toEmbedding
  let IOf (C : Finset (Fin N)) : Finset V := (Finset.univ \ C).map r.symm.toEmbedding
  have hC (I : Finset V) (u : Fin N) : u ∈ COf I ↔ r.symm u ∉ I := by
    simp only [COf, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  have hI (C : Finset (Fin N)) (u : V) : u ∈ IOf C ↔ r u ∉ C := by
    simp only [IOf, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
  have invI (I : Finset V) : IOf (COf I) = I := by
    ext u
    rw [hI, hC, r.symm_apply_apply, not_not]
  have invC (C : Finset (Fin N)) : COf (IOf C) = C := by
    ext u
    rw [hC, hI, r.apply_symm_apply, not_not]
  have hG (e : Fin N × Fin N) : e ∈ G ↔ e.1 < e.2 ∧
      (E (r.symm e.1) (r.symm e.2) ∨ E (r.symm e.2) (r.symm e.1)) := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd (u : Fin N) (hu : u ∉ D) (j : Fin d) : r.symm u ≠ a j := by
    intro he
    apply hu
    change u ∈ Finset.univ.image A
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    change r (a j) = u
    rw [← he, r.apply_symm_apply]
  have hs (u : Fin N) : u ∈ S' ↔ S (r.symm u) := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
  have hcov (I : Finset V) : ind I ↔ cov (COf I) := by
    constructor
    · intro hi e he
      rw [hC, hC]
      rcases ((hG e).mp he).2 with h | h
      · exact not_and_or.mp (hi _ _ h)
      · exact (not_and_or.mp (hi _ _ h)).symm
    · intro hc u v he huv
      rcases lt_trichotomy (r u) (r v) with h | h | h
      · have hg : (r u, r v) ∈ G := (hG _).mpr ⟨h, Or.inl (by simpa only [r.symm_apply_apply] using he)⟩
        have hh := hc _ hg
        change r u ∈ COf I ∨ r v ∈ COf I at hh
        rw [hC, hC, r.symm_apply_apply, r.symm_apply_apply] at hh
        exact hh.elim (fun hn => hn huv.1) (fun hn => hn huv.2)
      · have huv' := r.injective h
        subst v
        exact hloop u he
      · have hg : (r v, r u) ∈ G := (hG _).mpr ⟨h, Or.inr (by simpa only [r.symm_apply_apply] using he)⟩
        have hh := hc _ hg
        change r v ∈ COf I ∨ r u ∈ COf I at hh
        rw [hC, hC, r.symm_apply_apply, r.symm_apply_apply] at hh
        exact hh.elim (fun hn => hn huv.2) (fun hn => hn huv.1)
  have hsum (I : Finset V) : (COf I).sum W + I.sum w = Finset.univ.sum W := by
    have hmap : (I.map r.toEmbedding).sum W = I.sum w := by
      rw [Finset.sum_map]
      simp only [W, Equiv.toEmbedding_apply, r.symm_apply_apply]
    rw [← hmap]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hopt (I : Finset V) :
      ind I ∧ (∀ J, ind J → J.sum w ≤ I.sum w) ↔
      cov (COf I) ∧ (∀ B, cov B → (COf I).sum W ≤ B.sum W) := by
    constructor
    · rintro ⟨hi, hm⟩
      refine ⟨(hcov I).mp hi, fun B hb => ?_⟩
      have hb' : ind (IOf B) := (hcov (IOf B)).mpr (by rwa [invC])
      have hle := hm (IOf B) hb'
      have htot := hsum (IOf B)
      rw [invC] at htot
      have htot' := hsum I
      have hadd : (COf I).sum W + (IOf B).sum w ≤ B.sum W + (IOf B).sum w := calc
        (COf I).sum W + (IOf B).sum w ≤ (COf I).sum W + I.sum w :=
          Nat.add_le_add_left hle _
        _ = B.sum W + (IOf B).sum w := htot'.trans htot.symm
      exact Nat.le_of_add_le_add_right hadd
    · rintro ⟨hc, hm⟩
      refine ⟨(hcov I).mpr hc, fun J hj => ?_⟩
      have hle := hm (COf J) ((hcov J).mp hj)
      have htot := hsum J
      have htot' := hsum I
      have hadd : (COf I).sum W + J.sum w ≤ (COf I).sum W + I.sum w := calc
        (COf I).sum W + J.sum w ≤ (COf J).sum W + J.sum w :=
          Nat.add_le_add_right hle _
        _ = (COf I).sum W + I.sum w := htot.trans htot'.symm
      exact Nat.le_of_add_le_add_left hadd
  have hfilter {n : Nat} (b : Fin n ↪ V) (I : Finset V) :
      Finset.univ.filter (fun j => (b.trans r.toEmbedding) j ∈ COf I) =
        Finset.univ.filter (fun j => b j ∉ I) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change r (b j) ∈ COf I ↔ b j ∉ I
    rw [hC, r.symm_apply_apply]
  refine ⟨N, G, W, P, A, S', hN, fun u => hw (r.symm u), ?_, ?_, ?_, ?_⟩
  · intro i hi
    change P i ∈ D at hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    change r (a j) = r (p i) at hj
    exact hpa i j (r.injective hj).symm
  · intro e he
    exact ((hG e).mp he).1
  · intro e he hu hv
    rw [hs, hs]
    rcases ((hG e).mp he).2 with h | h
    · exact hbi _ _ h (hd _ hu) (hd _ hv)
    · have hh := hbi _ _ h (hd _ hv) (hd _ hu)
      tauto
  · intro Z X
    rw [← hcount Z X]
    symm
    refine Finset.card_bijective COf ⟨?_, ?_⟩ ?_
    · exact Function.LeftInverse.injective invI
    · exact Function.RightInverse.surjective invC
    · intro I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (ind I ∧ (∀ J, ind J → J.sum w ≤ I.sum w) ∧
        Finset.univ.filter (fun j => a j ∉ I) = Z ∧
        Finset.univ.filter (fun i => p i ∉ I) = X) ↔
        ((cov (COf I) ∧ (∀ B, cov B → (COf I).sum W ≤ B.sum W)) ∧
        Finset.univ.filter (fun j => A j ∈ COf I) = Z ∧
        Finset.univ.filter (fun i => P i ∈ COf I) = X)
      dsimp only [A, P]
      rw [hfilter, hfilter, ← hopt]
      exact and_assoc.symm


section SelectorWeights

open scoped BigOperators Classical

variable {H U : Type}

def selectorWeight (W : Nat) (r : Fin 5) : Nat :=
  if r = 1 ∨ r = 2 then 2 * W else if r = 0 then 2 * W else W

def coreWeight (W : Nat) : ((H × Fin 5) ⊕ U) → Nat :=
  Sum.elim (fun hf => selectorWeight W hf.2) (fun _ => 1)

theorem coreWeight_bounds {W : Nat} (hW : 0 < W) (v : (H × Fin 5) ⊕ U) :
    0 < coreWeight W v ∧ coreWeight W v ≤ 2 * W := by
  cases v with
  | inl jr =>
      by_cases h12 : jr.2 = 1 ∨ jr.2 = 2 <;> by_cases h0 : jr.2 = 0 <;>
        simp [coreWeight, selectorWeight, h12, h0] <;> omega
  | inr u =>
      change 0 < 1 ∧ 1 ≤ 2 * W
      omega

def coreScore [Fintype H] [Fintype U] (I : Finset ((H × Fin 5) ⊕ U)) (W : Nat) : Nat :=
  I.sum (coreWeight W)

noncomputable def selectorScore (I : Finset ((H × Fin 5) ⊕ U)) (W : Nat) (j : H) : Nat :=
  ∑ r : Fin 5, if Sum.inl (j, r) ∈ I then selectorWeight W r else 0

def perfect (I : Finset ((H × Fin 5) ⊕ U)) (j : H) : Prop :=
  (Sum.inl (j, 1) ∈ I ↔ Sum.inl (j, 0) ∉ I) ∧
  (Sum.inl (j, 2) ∈ I ↔ Sum.inl (j, 0) ∉ I) ∧
  (Sum.inl (j, 3) ∈ I ↔ Sum.inl (j, 0) ∈ I) ∧
  (Sum.inl (j, 4) ∈ I ↔ Sum.inl (j, 0) ∈ I)

def selectorOK (I : Finset ((H × Fin 5) ⊕ U)) (j : H) : Prop :=
  ¬ (Sum.inl (j, 0) ∈ I ∧ Sum.inl (j, 1) ∈ I) ∧
  ¬ (Sum.inl (j, 0) ∈ I ∧ Sum.inl (j, 2) ∈ I) ∧
  ¬ (Sum.inl (j, 1) ∈ I ∧ Sum.inl (j, 4) ∈ I) ∧
  ¬ (Sum.inl (j, 2) ∈ I ∧ Sum.inl (j, 3) ∈ I)

private theorem selectorScore_expand (I : Finset ((H × Fin 5) ⊕ U)) (W : Nat) (j : H) :
    selectorScore I W j =
      (if Sum.inl (j, 0) ∈ I then 2 * W else 0) +
      ((if Sum.inl (j, 1) ∈ I then 2 * W else 0) +
      ((if Sum.inl (j, 2) ∈ I then 2 * W else 0) +
      ((if Sum.inl (j, 3) ∈ I then W else 0) +
       (if Sum.inl (j, 4) ∈ I then W else 0)))) := by
  simp only [selectorScore, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] <;> rfl

theorem selectorScore_eq_of_perfect {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat} {j : H}
    (hp : perfect I j) : selectorScore I W j = 4 * W := by
  rw [selectorScore_expand]
  by_cases h0 : Sum.inl (j, 0) ∈ I
  · have h1 : Sum.inl (j, 1) ∉ I := fun h => hp.1.mp h h0
    have h2 : Sum.inl (j, 2) ∉ I := fun h => hp.2.1.mp h h0
    have h3 := hp.2.2.1.mpr h0
    have h4 := hp.2.2.2.mpr h0
    simp [h0, h1, h2, h3, h4] <;> omega
  · have h1 := hp.1.mpr h0
    have h2 := hp.2.1.mpr h0
    have h3 : Sum.inl (j, 3) ∉ I := fun h => h0 (hp.2.2.1.mp h)
    have h4 : Sum.inl (j, 4) ∉ I := fun h => h0 (hp.2.2.2.mp h)
    simp [h0, h1, h2, h3, h4] <;> omega

theorem selectorScore_le_of_not_perfect {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat} {j : H}
    (hOK : selectorOK I j) (hbad : ¬ perfect I j) : selectorScore I W j ≤ 3 * W := by
  rw [selectorScore_expand]
  by_cases h0 : Sum.inl (j, 0) ∈ I <;>
    by_cases h1 : Sum.inl (j, 1) ∈ I <;>
    by_cases h2 : Sum.inl (j, 2) ∈ I <;>
    by_cases h3 : Sum.inl (j, 3) ∈ I <;>
    by_cases h4 : Sum.inl (j, 4) ∈ I <;>
    simp [selectorOK, perfect, h0, h1, h2, h3, h4] at hOK hbad ⊢ <;> omega

theorem selectorScore_le {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat} {j : H}
    (hOK : selectorOK I j) : selectorScore I W j ≤ 4 * W := by
  by_cases hp : perfect I j
  · exact (selectorScore_eq_of_perfect hp).le
  · have hb : selectorScore I W j ≤ 3 * W := selectorScore_le_of_not_perfect hOK hp
    omega

theorem selectorScore_eq_iff_perfect {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat} {j : H}
    (hW : 0 < W) (hOK : selectorOK I j) : selectorScore I W j = 4 * W ↔ perfect I j := by
  refine ⟨?_, selectorScore_eq_of_perfect⟩
  intro heq
  by_contra hp
  have hb : selectorScore I W j ≤ 3 * W := selectorScore_le_of_not_perfect hOK hp
  omega

theorem perfect_mem_iff_of_zero_iff {I J : Finset ((H × Fin 5) ⊕ U)} {j : H}
    (hI : perfect I j) (hJ : perfect J j) (h0 : Sum.inl (j, 0) ∈ I ↔ Sum.inl (j, 0) ∈ J)
    (r : Fin 5) : Sum.inl (j, r) ∈ I ↔ Sum.inl (j, r) ∈ J := by
  fin_cases r
  · exact h0
  · exact hI.1.trans ((not_congr h0).trans hJ.1.symm)
  · exact hI.2.1.trans ((not_congr h0).trans hJ.2.1.symm)
  · exact hI.2.2.1.trans (h0.trans hJ.2.2.1.symm)
  · exact hI.2.2.2.trans (h0.trans hJ.2.2.2.symm)

theorem perfect_mem_iff {I : Finset ((H × Fin 5) ⊕ U)} {j : H}
    (hp : perfect I j) (r : Fin 5) : Sum.inl (j, r) ∈ I ↔
      if r = 1 ∨ r = 2 then Sum.inl (j, 0) ∉ I else Sum.inl (j, 0) ∈ I := by
  fin_cases r
  · exact Iff.rfl
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

variable [Fintype H] [Fintype U]

theorem coreScore_decompose (I : Finset ((H × Fin 5) ⊕ U)) (W : Nat) :
    coreScore I W = (∑ j : H, selectorScore I W j) +
      (Finset.univ.filter (fun u : U => Sum.inr u ∈ I)).card := by
  calc
    coreScore I W = ∑ v : (H × Fin 5) ⊕ U, if v ∈ I then coreWeight W v else 0 :=
      (Finset.sum_ite_mem_eq I _).symm
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hbonus : (∑ u : U, if Sum.inr u ∈ I then (1 : Nat) else 0) =
          (Finset.univ.filter (fun u : U => Sum.inr u ∈ I)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact congrArg ((∑ j : H, selectorScore I W j) + ·) hbonus

theorem coreScore_eq_of_all_perfect {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat}
    (hp : ∀ j, perfect I j) : coreScore I W = Fintype.card H * (4 * W) +
      (Finset.univ.filter (fun u : U => Sum.inr u ∈ I)).card := by
  rw [coreScore_decompose]
  have hs : (∑ j : H, selectorScore I W j) = Fintype.card H * (4 * W) := by
    simpa only [Finset.card_univ] using
      (Finset.sum_const_nat (s := Finset.univ) (fun j _ => selectorScore_eq_of_perfect (W := W) (hp j)))
  rw [hs]

theorem coreScore_lt_baseline_of_defect {I : Finset ((H × Fin 5) ⊕ U)} {W : Nat}
    (hW : Fintype.card ((H × Fin 5) ⊕ U) < W) (hOK : ∀ i, selectorOK I i)
    (hbad : ∃ j, ¬ perfect I j) : coreScore I W < Fintype.card H * (4 * W) := by
  obtain ⟨j, hj⟩ := hbad
  have hIerase := Finset.sum_erase_add (Finset.univ : Finset H) (selectorScore I W) (Finset.mem_univ j)
  have hCe := Finset.sum_erase_add (Finset.univ : Finset H)
    (fun _ => 4 * W) (Finset.mem_univ j)
  have hC : (∑ _ : H, 4 * W) = Fintype.card H * (4 * W) := by
    simpa only [Finset.card_univ] using
      (Finset.sum_const_nat (s := (Finset.univ : Finset H)) (f := fun _ => 4 * W) (fun _ _ => rfl))
  have hrest : (∑ i ∈ Finset.univ.erase j, selectorScore I W i) ≤
      (∑ _i ∈ Finset.univ.erase j, 4 * W) := by
    exact Finset.sum_le_sum (fun i _ => selectorScore_le (hOK i))
  have hjI : selectorScore I W j ≤ 3 * W := selectorScore_le_of_not_perfect (hOK j) hj
  have hcard : (Finset.univ.filter (fun u : U => Sum.inr u ∈ I)).card ≤ Fintype.card U :=
    Finset.card_le_univ _
  rw [Fintype.card_sum] at hW
  rw [coreScore_decompose]
  omega

theorem coreScore_lt_of_not_perfect {I J : Finset ((H × Fin 5) ⊕ U)} {W : Nat}
    (hW : Fintype.card ((H × Fin 5) ⊕ U) < W) (hOK : ∀ i, selectorOK I i)
    (hJ : ∀ i, perfect J i) {j : H} (hj : ¬ perfect I j) : coreScore I W < coreScore J W := by
  have hlt := coreScore_lt_baseline_of_defect hW hOK ⟨j, hj⟩
  rw [coreScore_eq_of_all_perfect hJ]
  omega

theorem perfect_of_coreScore_max {I : Finset ((H × Fin 5) ⊕ U)}
    {allowed : Finset ((H × Fin 5) ⊕ U) → Prop} {W : Nat}
    (hW : W = Fintype.card ((H × Fin 5) ⊕ U) + 1) (hOK : ∀ j, selectorOK I j)
    (hopt : ∀ J, allowed J → coreScore J W ≤ coreScore I W)
    (hex : ∃ J, allowed J ∧ ∀ j, perfect J j) : ∀ j, perfect I j := by
  obtain ⟨J, hAllowed, hPerfect⟩ := hex
  intro j
  by_contra hj
  have hlt : Fintype.card ((H × Fin 5) ⊕ U) < W := by omega
  exact (not_lt_of_ge (hopt J hAllowed)) (coreScore_lt_of_not_perfect hlt hOK hPerfect hj)

end SelectorWeights


open Classical

private lemma pattern_ord_live {k d : Nat} {Z : Finset (Fin d)} {q : Fin k → Prop}
    {x : Ordinary k d} (hx : Sum.inr x ∈ pattern Z q) : live Z (tag x) := by
  have h := (pattern_ord Z q x).mp hx
  rcases x with ⟨⟨t,i⟩,b⟩ | t
  · exact h.1
  · exact (live_some Z t).mpr h

lemma pattern_indep_iff {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {Z : Finset (Fin d)} {q : Fin k → Prop} : Indep A (pattern Z q) ↔ Valid (A Z) q := by
  classical
  constructor
  · intro h
    have hl : active Z (.inl (low Z)) := (active_low Z _).mpr rfl
    have hr : active Z (.inr (high Z)) := (active_high Z _).mpr rfl
    have hL := (pattern_anchor Z q _).mpr hl
    have hR := (pattern_anchor Z q _).mpr hr
    have ht i (hi : q i) : rail (some (.inl (low Z))) i true ∈ pattern Z q :=
      (pattern_rail Z q _ i true).mpr ⟨(live_some Z _).mpr hl, by simp [hi]⟩
    have hf i (hi : ¬ q i) : rail (some (.inr (high Z))) i false ∈ pattern Z q :=
      (pattern_rail Z q _ i false).mpr ⟨(live_some Z _).mpr hr, by simp [hi]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hn
      exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, Z, hl, hr, Or.inl ⟨hn, rfl, rfl⟩⟩)))) ⟨hL, hR⟩
    · intro i hi
      by_contra hn
      exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, Z, hl, hr, Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)⟩)))) ⟨hL, hf i hn⟩
    · intro i hi hq
      exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, Z, hl, hr, Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩))⟩)))) ⟨ht i hq, hR⟩
    · intro i j hij hqi
      by_contra hn
      exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, Z, hl, hr, Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩))⟩))))
        ⟨ht i hqi, hf j hn⟩
  · rintro ⟨hne, hpos, hneg, himp⟩ u v he ⟨hu, hv⟩
    have rail_true {t : Option (Half d)} {i : Fin k}
        (h : rail t i true ∈ pattern Z q) : q i :=
      ((pattern_rail Z q t i true).mp h).2.mpr rfl
    have rail_false {t : Option (Half d)} {i : Fin k}
        (h : rail t i false ∈ pattern Z q) : ¬ q i := by
      simpa using ((pattern_rail Z q t i false).mp h).2
    rcases he with ⟨j, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨t,i,rfl,rfl⟩ | ⟨t,i,b,rfl,rfl⟩ | ⟨j,t,b,x,htag,hbit,rfl,rfl⟩ |
      ⟨l,r,T,hl,hr,hbad⟩
    · by_cases hj : j ∈ Z <;> simp [pattern_sel, selectPattern, hj] at hu hv
    · by_cases hj : j ∈ Z <;> simp [pattern_sel, selectPattern, hj] at hu hv
    · by_cases hj : j ∈ Z <;> simp [pattern_sel, selectPattern, hj] at hu hv
    · by_cases hj : j ∈ Z <;> simp [pattern_sel, selectPattern, hj] at hu hv
    · exact rail_false hv (rail_true hu)
    · cases b
      · exact rail_false hu (rail_true hv)
      · exact rail_false hv (rail_true hu)
    · have hb := pattern_ord_live hv t htag j b hbit
      revert hu
      cases b <;> cases shore x <;> by_cases hj : j ∈ Z <;>
        simp [pattern_sel, selectPattern, blocker, hj] at hb ⊢
    · have hleft : active Z (.inl l) := by
        rcases hbad with ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨i,_,rfl,_⟩ | ⟨i,_,_,rfl,_⟩
        · exact (pattern_anchor Z q _).mp hu
        · exact (pattern_anchor Z q _).mp hu
        · exact (live_some Z _).mp ((pattern_rail Z q _ i true).mp hu).1
        · exact (live_some Z _).mp ((pattern_rail Z q _ i true).mp hu).1
      have hright : active Z (.inr r) := by
        rcases hbad with ⟨_,_,rfl⟩ | ⟨i,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ | ⟨_,j,_,_,rfl⟩
        · exact (pattern_anchor Z q _).mp hv
        · exact (live_some Z _).mp ((pattern_rail Z q _ i false).mp hv).1
        · exact (pattern_anchor Z q _).mp hv
        · exact (live_some Z _).mp ((pattern_rail Z q _ j false).mp hv).1
      have heq := active_joint hleft hright hl hr
      subst T
      rcases hbad with ⟨hn,_,_⟩ | ⟨i,hi,_,rfl⟩ | ⟨i,hi,rfl,_⟩ | ⟨i,j,hij,rfl,rfl⟩
      · exact hn hne
      · exact rail_false hv (hpos i hi)
      · exact hneg i hi (rail_true hu)
      · exact rail_false hv (himp i j hij (rail_true hu))

lemma pattern_perfect {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) :
    ∀ j, perfect (pattern Z q) j := by
  intro j
  change (sel j 1 ∈ pattern Z q ↔ sel j 0 ∉ pattern Z q) ∧
    (sel j 2 ∈ pattern Z q ↔ sel j 0 ∉ pattern Z q) ∧
    (sel j 3 ∈ pattern Z q ↔ sel j 0 ∈ pattern Z q) ∧
    (sel j 4 ∈ pattern Z q ↔ sel j 0 ∈ pattern Z q)
  by_cases hj : j ∈ Z <;> simp [pattern_sel, selectPattern, hj]

lemma blocker_selected {k d : Nat} {I : Finset (Vertex k d)} (hp : ∀ j, perfect I j)
    (j : Fin d) (b s : Bool) :
    sel j (blocker b s) ∈ I ↔ ¬ (j ∈ labelOf I ↔ b = true) := by
  have h1 : sel j 1 ∈ I ↔ sel j 0 ∉ I := (hp j).1
  have h2 : sel j 2 ∈ I ↔ sel j 0 ∉ I := (hp j).2.1
  have h3 : sel j 3 ∈ I ↔ sel j 0 ∈ I := (hp j).2.2.1
  have h4 : sel j 4 ∈ I ↔ sel j 0 ∈ I := (hp j).2.2.2
  rw [mem_labelOf]
  cases b <;> cases s <;> simp [blocker, h1, h2, h3, h4]

lemma pending_active {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} (hi : Indep A I) (hp : ∀ j, perfect I j)
    {x : Ordinary k d} (hx : Sum.inr x ∈ I) : live (labelOf I) (tag x) := by
  classical
  intro t htag j b hbit
  by_contra hb
  have hs := (blocker_selected hp j b (shore x)).mpr hb
  exact hi _ _ (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨j, t, b, x, htag, hbit, rfl, rfl⟩)))) ⟨hs, hx⟩

lemma indep_selectorOK {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} (hi : Indep A I) (j : Fin d) : selectorOK I j := by
  exact ⟨hi (sel j 0) (sel j 1) (Or.inl ⟨j, Or.inl ⟨rfl, rfl⟩⟩),
    hi (sel j 0) (sel j 2) (Or.inl ⟨j, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩),
    hi (sel j 1) (sel j 4) (Or.inl ⟨j, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩),
    hi (sel j 2) (sel j 3) (Or.inl ⟨j, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)⟩



open Classical

noncomputable def occupied {k d : Nat} (I : Finset (Vertex k d)) : Finset (Ordinary k d) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun u => Sum.inr u ∈ I)

noncomputable def enabled {k d : Nat} (Z : Finset (Fin d)) : Finset (Slots k d) :=
  Finset.univ.filter (fun s => live Z (slotTag s))

lemma mem_occupied {k d : Nat} {I : Finset (Vertex k d)} {u : Ordinary k d} :
    u ∈ occupied I ↔ Sum.inr u ∈ I := by simp [occupied]

lemma mem_enabled {k d : Nat} {Z : Finset (Fin d)} {s : Slots k d} :
    s ∈ enabled Z ↔ live Z (slotTag s) := by simp [enabled]

private noncomputable def enabledHalf {d : Nat} (Z : Finset (Fin d)) : Bool → Half d
  | false => .inl (low Z)
  | true => .inr (high Z)

private lemma enabledHalf_injective {d : Nat} (Z : Finset (Fin d)) :
    Function.Injective (enabledHalf Z) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enabledHalf]

private lemma active_iff_enabledHalf {d : Nat} (Z : Finset (Fin d)) (t : Half d) :
    active Z t ↔ ∃ b, enabledHalf Z b = t := by
  constructor
  · cases t with
    | inl l =>
      intro hl
      exact ⟨false, congrArg Sum.inl ((active_low Z l).mp hl).symm⟩
    | inr r =>
      intro hr
      exact ⟨true, congrArg Sum.inr ((active_high Z r).mp hr).symm⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact (active_low Z (low Z)).mpr rfl
    · exact (active_high Z (high Z)).mpr rfl

private noncomputable def enabledSlot {k d : Nat} (Z : Finset (Fin d)) :
    ((Option Bool × Fin k) ⊕ Bool) → Slots k d
  | .inl (t, i) => .inl (t.map (enabledHalf Z), i)
  | .inr b => .inr (enabledHalf Z b)

private lemma enabledSlot_injective {k d : Nat} (Z : Finset (Fin d)) :
    Function.Injective (enabledSlot (k := k) Z) := by
  rintro (⟨a, i⟩ | a) (⟨b, j⟩ | b) h
  · have hab := Sum.inl.inj h
    have ht : a.map (enabledHalf Z) = b.map (enabledHalf Z) := congrArg Prod.fst hab
    have hi : i = j := congrArg Prod.snd hab
    have hopt : a = b := by
      cases a <;> cases b <;> simpa [(enabledHalf_injective Z).eq_iff] using ht
    subst b
    subst j
    rfl
  · simp [enabledSlot] at h
  · simp [enabledSlot] at h
  · exact congrArg Sum.inr (enabledHalf_injective Z (Sum.inr.inj h))

lemma enabled_card {k d : Nat} (Z : Finset (Fin d)) :
    (enabled (k := k) Z).card = k + 2 * (k + 1) := by
  classical
  have himage : Finset.univ.image (enabledSlot (k := k) Z) = enabled Z := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_enabled]
    constructor
    · rintro ⟨(⟨t,i⟩ | b), rfl⟩
      · cases t with
        | none => exact live_none Z
        | some b => exact (live_some Z _).mpr ((active_iff_enabledHalf Z _).mpr ⟨b, rfl⟩)
      · exact (live_some Z _).mpr ((active_iff_enabledHalf Z _).mpr ⟨b, rfl⟩)
    · rintro hs
      rcases s with ⟨t,i⟩ | t
      · cases t with
        | none => exact ⟨.inl (none, i), rfl⟩
        | some t =>
          obtain ⟨b, rfl⟩ := (active_iff_enabledHalf Z t).mp ((live_some Z t).mp hs)
          exact ⟨.inl (some b, i), rfl⟩
      · obtain ⟨b, rfl⟩ := (active_iff_enabledHalf Z t).mp ((live_some Z t).mp hs)
        exact ⟨.inr b, rfl⟩
  rw [← himage, Finset.card_image_of_injective _ (enabledSlot_injective Z)]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin]
  omega

private lemma slot_injOn_of_no_pair {k d : Nat} {I : Finset (Vertex k d)}
    (hpair : ∀ t i, ¬ (rail t i true ∈ I ∧ rail t i false ∈ I)) :
    Set.InjOn slot (↑(occupied I) : Set (Ordinary k d)) := by
  rintro (⟨⟨t,i⟩,b⟩ | t) hu (⟨⟨t',i'⟩,b'⟩ | t') hv hslot
  · have hprod : (t,i) = (t',i') := Sum.inl.inj hslot
    simp only [Prod.mk.injEq] at hprod
    obtain ⟨ht, hi⟩ := hprod
    subst t'
    subst i'
    have hu' : rail t i b ∈ I := mem_occupied.mp hu
    have hv' : rail t i b' ∈ I := mem_occupied.mp hv
    cases b <;> cases b'
    · rfl
    · exact (hpair t i ⟨hv', hu'⟩).elim
    · exact (hpair t i ⟨hu', hv'⟩).elim
    · rfl
  · simp [slot] at hslot
  · simp [slot] at hslot
  · exact congrArg Sum.inr (Sum.inr.inj hslot)

private lemma indep_no_rail_pair {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} (hI : Indep A I) (t : Option (Half d)) (i : Fin k) :
    ¬ (rail t i true ∈ I ∧ rail t i false ∈ I) :=
  hI _ _ (Or.inr (Or.inl ⟨t, i, rfl, rfl⟩))

private lemma slot_image_subset {k d : Nat} {I : Finset (Vertex k d)} {Z : Finset (Fin d)}
    (hlive : ∀ u, Sum.inr u ∈ I → live Z (tag u)) : (occupied I).image slot ⊆ enabled Z := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
  exact mem_enabled.mpr ((tag_slot u).symm ▸ hlive u (mem_occupied.mp hu))

lemma occupied_pattern_card {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) :
    (occupied (pattern Z q)).card = (enabled (k := k) Z).card := by
  classical
  have hslot := slot_injOn_of_no_pair (I := pattern Z q) (by
    intro t i h
    have ht := ((pattern_rail Z q t i true).mp h.1).2.mpr rfl
    have hf := ((pattern_rail Z q t i false).mp h.2).2.mp ht
    cases hf)
  rw [← Finset.card_image_of_injOn hslot]
  refine congrArg Finset.card ?_
  apply Finset.Subset.antisymm
  · apply slot_image_subset
    intro u hu
    rcases u with ⟨⟨t,i⟩,b⟩ | t
    · exact ((pattern_rail Z q t i b).mp hu).1
    · exact (live_some Z t).mpr ((pattern_anchor Z q t).mp hu)
  · intro s hs
    have hs' := mem_enabled.mp hs
    rcases s with ⟨t,i⟩ | t
    · by_cases hi : q i
      · refine Finset.mem_image.mpr ⟨.inl ((t,i),true), mem_occupied.mpr ?_, rfl⟩
        exact (pattern_rail Z q t i true).mpr ⟨hs', by simp [hi]⟩
      · refine Finset.mem_image.mpr ⟨.inl ((t,i),false), mem_occupied.mpr ?_, rfl⟩
        exact (pattern_rail Z q t i false).mpr ⟨hs', by simp [hi]⟩
    · refine Finset.mem_image.mpr ⟨.inr t, mem_occupied.mpr ?_, rfl⟩
      exact (pattern_anchor Z q t).mpr ((live_some Z t).mp hs')

lemma occupied_le {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} {Z : Finset (Fin d)} (hI : Indep A I)
    (hlive : ∀ u, Sum.inr u ∈ I → live Z (tag u)) :
    (occupied I).card ≤ (enabled (k := k) Z).card := by
  classical
  rw [← Finset.card_image_of_injOn (slot_injOn_of_no_pair (indep_no_rail_pair hI))]
  exact Finset.card_le_card (slot_image_subset hlive)

private lemma indep_rail_agree {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} (hI : Indep A I) (t : Option (Half d)) (i : Fin k)
    {b c : Bool} (hb : rail t i b ∈ I) (hc : rail none i c ∈ I) : b = c := by
  cases b <;> cases c
  · rfl
  · exfalso
    cases t with
    | none => exact indep_no_rail_pair hI none i ⟨hc, hb⟩
    | some t => exact hI _ _ (Or.inr (Or.inr (Or.inl ⟨t,i,true,rfl,rfl⟩))) ⟨hc,hb⟩
  · exfalso
    cases t with
    | none => exact indep_no_rail_pair hI none i ⟨hb, hc⟩
    | some t => exact hI _ _ (Or.inr (Or.inr (Or.inl ⟨t,i,false,rfl,rfl⟩))) ⟨hc,hb⟩
  · rfl

lemma occupied_saturation {k d : Nat} {A : Finset (Fin d) → Finset (Finset (Fin k))}
    {I : Finset (Vertex k d)} (hI : Indep A I)
    (hsel : ∀ j n, sel j n ∈ I ↔ selectPattern (labelOf I) j n)
    (hlive : ∀ u, Sum.inr u ∈ I → live (labelOf I) (tag u))
    (hcard : (enabled (k := k) (labelOf I)).card ≤ (occupied I).card) :
    I = pattern (labelOf I) (fun i => rail none i true ∈ I) := by
  classical
  have himage : (occupied I).image slot = enabled (labelOf I) := by
    refine Finset.eq_of_subset_of_card_le (slot_image_subset hlive) ?_
    rwa [Finset.card_image_of_injOn (slot_injOn_of_no_pair (indep_no_rail_pair hI))]
  have hfill (s : Slots k d) (hs : live (labelOf I) (slotTag s)) :
      ∃ u : Ordinary k d, Sum.inr u ∈ I ∧ slot u = s := by
    have hs' : s ∈ (occupied I).image slot := by
      rw [himage]
      exact mem_enabled.mpr hs
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hs'
    exact ⟨u, mem_occupied.mp hu, he⟩
  have hrail (t : Option (Half d)) (i : Fin k) (ht : live (labelOf I) t) :
      ∃ b, rail t i b ∈ I := by
    obtain ⟨u, hu, he⟩ := hfill (.inl (t,i)) ht
    rcases u with ⟨⟨t',i'⟩,b⟩ | t'
    · have hprod : (t',i') = (t,i) := Sum.inl.inj he
      simp only [Prod.mk.injEq] at hprod
      obtain ⟨ht', hi'⟩ := hprod
      subst t'
      subst i'
      exact ⟨b, hu⟩
    · simp [slot] at he
  have hbit (t : Option (Half d)) (i : Fin k) (b : Bool) (hb : rail t i b ∈ I) :
      rail none i true ∈ I ↔ b = true := by
    obtain ⟨c, hc⟩ := hrail none i (live_none _)
    have hbc := indep_rail_agree hI t i hb hc
    subst b
    cases c with
    | false =>
      refine iff_of_false (fun ht => indep_no_rail_pair hI none i ⟨ht,hc⟩) (by decide)
    | true => exact iff_of_true hc rfl
  ext v
  rcases v with ⟨j,n⟩ | (⟨⟨t,i⟩,b⟩ | t)
  · exact (hsel j n).trans (pattern_sel _ _ j n).symm
  · change rail t i b ∈ I ↔ rail t i b ∈ pattern (labelOf I) (fun i => rail none i true ∈ I)
    rw [pattern_rail]
    constructor
    · intro hb
      exact ⟨hlive (.inl ((t,i),b)) hb, hbit t i b hb⟩
    · rintro ⟨ht, hb⟩
      obtain ⟨c, hc⟩ := hrail t i ht
      have hbc : (c = true ↔ b = true) := (hbit t i c hc).symm.trans hb
      have he : c = b := by cases c <;> cases b <;> simpa using hbc
      subst c
      exact hc
  · change anchor t ∈ I ↔ anchor t ∈ pattern (labelOf I) (fun i => rail none i true ∈ I)
    rw [pattern_anchor]
    constructor
    · intro ht
      exact (live_some _ t).mp (hlive (.inr t) ht)
    · intro ht
      obtain ⟨u, hu, he⟩ := hfill (.inr t) ((live_some _ t).mpr ht)
      rcases u with ⟨⟨t',i⟩,b⟩ | t'
      · simp [slot] at he
      · have ht' : t' = t := Sum.inr.inj he
        subst t'
        exact hu


open Classical

noncomputable def inputs {k d : Nat} : Fin d ↪ Vertex k d :=
  ⟨fun j => sel j 0, by intro j t h; simpa [sel] using h⟩

noncomputable def outputs {k d : Nat} (P : Finset (Fin k)) : Fin k ↪ Vertex k d :=
  ⟨fun i => rail none i (decide (i ∈ P)), by
    intro i j h
    simp only [rail, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    exact h.1⟩

lemma outputs_apply {k d : Nat} (P : Finset (Fin k)) (i : Fin k) :
    outputs (d:=d) P i = rail none i (decide (i ∈ P)) := rfl

lemma pattern_label {k d : Nat} (Z : Finset (Fin d)) (q : Fin k → Prop) :
    labelOf (pattern Z q) = Z := by
  ext j
  rw [mem_labelOf, pattern_sel]
  by_cases h : j ∈ Z <;> simp [selectPattern, h]

lemma pattern_output {k d : Nat} (P : Finset (Fin k)) (Z : Finset (Fin d))
    (q : Fin k → Prop) (X : Finset (Fin k)) : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (Finset.univ.filter (fun i => outputs (d:=d) P i ∉ pattern Z q) = X) ↔
      (q = fun i => i ∈ flip P X) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have h (i : Fin k) :
      (outputs (d:=d) P i ∉ pattern Z q ↔ i ∈ X) ↔ (q i ↔ i ∈ flip P X) := by
    rw [outputs_apply, pattern_rail, flip_mem]
    by_cases hi : i ∈ P <;> simp [hi, live_none] <;> tauto
  constructor
  · intro he
    funext i
    apply propext
    apply (h i).mp
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp he i
  · intro he
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (h i).mpr
    rw [he]

lemma vertex_count (k d : Nat) :
    Fintype.card (Vertex k d) ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) := by
  apply le_of_eq
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
    Fintype.card_option, Fintype.card_bool]
  ring


open Classical

def flippedFamily {k d : Nat} (P : Finset (Fin k))
    (F : Finset (Fin d) → Finset (Finset (Fin k))) (Z : Finset (Fin d)) :=
  (F Z).image (flip P)

set_option maxHeartbeats 900000 in
lemma upper : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (k d : Nat) (P : Finset (Fin k))
  (F : Finset (Fin d) → Finset (Finset (Fin k))),
  (∃ Z, (F Z).Nonempty) →
  (∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z,
    (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F Z ∧
    (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F Z) →
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin k ↪ Fin N) (a : Fin d ↪ Fin N) (S : Finset (Fin N)),
    let D := Finset.univ.image a
    let opt := fun (C : Finset (Fin N)) =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
    N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
    (∀ v, 0 < w v ∧ w v ≤ 2*(N+1)) ∧
    (∀ i, p i ∉ D) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ Z X, (Finset.univ.filter (fun C : Finset (Fin N) =>
      opt C ∧ Finset.univ.filter (fun j => a j ∈ C) = Z ∧
      Finset.univ.filter (fun i => p i ∈ C) = X)).card =
      if X ∈ F Z then 1 else 0 := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro k d P F hne hclosed
  let A := flippedFamily P F
  let W := Fintype.card (Vertex k d) + 1
  let w : Vertex k d → Nat := coreWeight W
  let M := d * (4 * W) + (k + 2 * (k+1))
  have hw : ∀ v, 0 < w v ∧ w v ≤ 2 * (Fintype.card (Vertex k d) + 1) := by
    have hW : 0 < W := Nat.succ_pos _
    exact coreWeight_bounds hW
  have hv (Z : Finset (Fin d)) (X : Finset (Fin k)) :
      Indep A (pattern Z (fun i => i ∈ flip P X)) ↔ X ∈ F Z := by
    rw [pattern_indep_iff]
    exact (valid_iff (A:=flippedFamily P F Z) (X:=flip P X)
      (flip_image_closed (P:=P) (F:=F Z) (hclosed Z))).trans
      (flip_image_mem (P:=P) (X:=X) (F:=F Z))
  have heq (I : Finset (Vertex k d)) (hp : ∀ j, perfect I j) :
      I.sum w = d*(4*W) + (occupied I).card := by
    change coreScore I W = _
    rw [coreScore_eq_of_all_perfect hp, Fintype.card_fin]
    all_goals
      apply congrArg (fun n => d * (4 * W) + n)
      apply congrArg Finset.card
      ext u
      simp [occupied]
  have hpattern (Z : Finset (Fin d)) (q : Fin k → Prop) : (pattern Z q).sum w = M := by
    rw [heq _ (pattern_perfect Z q), occupied_pattern_card, enabled_card]
  have hdefect (I : Finset (Vertex k d)) (hi : Indep A I) (hn : ∃ j, ¬ perfect I j) :
      I.sum w < d*(4*W) := by
    change coreScore I W < _
    simpa only [Fintype.card_fin] using coreScore_lt_baseline_of_defect
      (W:=W) (show Fintype.card (Vertex k d) < W from Nat.lt_succ_self _) (indep_selectorOK hi) hn
  have hceiling (I : Finset (Vertex k d)) (hi : Indep A I) : I.sum w ≤ M := by
    by_cases hp : ∀ j, perfect I j
    · rw [heq I hp]
      have hb := occupied_le hi (fun _ hu => pending_active hi hp hu)
      rw [enabled_card] at hb
      exact Nat.add_le_add_left hb _
    · exact (hdefect I hi (not_forall.mp hp)).le.trans (Nat.le_add_right _ _)
  obtain ⟨Z₀, X₀, hX₀⟩ := hne
  have hbase : ∃ I : Finset (Vertex k d), Indep A I ∧ I.sum w = M :=
    ⟨pattern Z₀ (fun i => i ∈ flip P X₀), (hv Z₀ X₀).mpr hX₀, hpattern _ _⟩
  have hform (I : Finset (Vertex k d)) (hi : Indep A I)
      (ho : ∀ J, Indep A J → J.sum w ≤ I.sum w) :
      I = pattern (labelOf I) (fun i => rail none i true ∈ I) := by
    obtain ⟨J, hj, hJ⟩ := hbase
    have hm := ho J hj
    rw [hJ] at hm
    have hp : ∀ j, perfect I j := by
      by_contra hn
      have hl := hdefect I hi (not_forall.mp hn)
      exact (not_lt_of_ge ((Nat.le_add_right _ _).trans hm)) hl
    have hsum := heq I hp
    have hsel (j : Fin d) (n : Fin 5) :
        sel j n ∈ I ↔ selectPattern (labelOf I) j n := by
      let J := pattern (labelOf I) (fun i : Fin k => rail none i true ∈ I)
      have hh : (sel j 0 ∈ I) ↔ sel j 0 ∈ J := by
        have hj := Finset.ext_iff.mp (pattern_label (labelOf I)
          (fun i : Fin k => rail none i true ∈ I)) j
        rw [mem_labelOf, mem_labelOf] at hj
        change sel j 0 ∉ J ↔ sel j 0 ∉ I at hj
        tauto
      exact (perfect_mem_iff_of_zero_iff (hp j)
        (pattern_perfect (labelOf I) (fun i : Fin k => rail none i true ∈ I) j) hh n).trans
        (pattern_sel _ _ _ _)
    apply occupied_saturation hi hsel (fun _ hu => pending_active hi hp hu)
    rw [enabled_card]
    exact Nat.le_of_add_le_add_left (hm.trans_eq hsum)
  refine transport (edge A) w (outputs P) inputs color F (vertex_count k d) hw ?_ edge_loop
    (fun _ _ => edge_color) ?_
  · intro i j h
    cases h
  · intro Z X
    let q : Fin k → Prop := fun i => i ∈ flip P X
    let pred (I : Finset (Vertex k d)) : Prop :=
      Indep A I ∧ (∀ J, Indep A J → J.sum w ≤ I.sum w) ∧ labelOf I = Z ∧
        Finset.univ.filter (fun i => outputs (d:=d) P i ∉ I) = X
    change (Finset.univ.filter pred).card = if X ∈ F Z then 1 else 0
    have hchar (I : Finset (Vertex k d)) : pred I ↔ X ∈ F Z ∧ I = pattern Z q := by
      constructor
      · rintro ⟨hi, ho, hz, hx⟩
        have hf := hform I hi ho
        rw [hz] at hf
        let r : Fin k → Prop := fun i => rail (d:=d) none i true ∈ I
        change I = pattern Z r at hf
        have hq : r = q := (pattern_output P Z r X).mp (by rwa [← hf])
        rw [hq] at hf
        exact ⟨(hv Z X).mp (hf ▸ hi), hf⟩
      · rintro ⟨hx,rfl⟩
        refine ⟨(hv Z X).mpr hx, fun J hj => ?_, pattern_label Z q,
          (pattern_output P Z q X).mpr rfl⟩
        rw [hpattern]
        exact hceiling J hj
    by_cases hx : X ∈ F Z
    · rw [if_pos hx, Finset.card_eq_one]
      refine ⟨pattern Z q, ?_⟩
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hchar, hx]
    · rw [if_neg hx, Finset.card_eq_zero]
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, hchar, hx,
        false_and]


open Classical
open scoped BigOperators
noncomputable section LowerBound

private def lowerCover {n : Nat} (G : Finset (Fin n × Fin n))
    (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def lowerOptimal {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (C : Finset (Fin n)) : Prop :=
  lowerCover G C ∧ ∀ B, lowerCover G B → C.sum w ≤ B.sum w

private def lowerTrace {d n : Nat} (a : Fin d ↪ Fin n) (C : Finset (Fin n)) :
    Finset (Fin d) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun j => a j ∈ C)

private def lowerRep {d n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (a : Fin d ↪ Fin n) (R : Finset (Finset (Fin d))) : Prop :=
  ∀ Z, Z ∈ R ↔ ∃ C, lowerOptimal G w C ∧ lowerTrace a C = Z

-- Isolated zero-weight vertices preserve both optimum costs and traces.
private theorem lowerPad {d n m : Nat} (hnm : n ≤ m)
    {G : Finset (Fin n × Fin n)} {w : Fin n → Nat} {a : Fin d ↪ Fin n}
    {R : Finset (Finset (Fin d))} (hR : lowerRep G w a R) :
    ∃ (G' : Finset (Fin m × Fin m)) (w' : Fin m → Nat) (a' : Fin d ↪ Fin m),
      lowerRep G' w' a' R := by
  classical
  let i : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let e : (Fin n × Fin n) ↪ (Fin m × Fin m) := i.prodMap i
  let G' := G.map e
  let w' : Fin m → Nat := fun v => if h : v.val < n then w ⟨v.val, h⟩ else 0
  let a' := a.trans i
  let pull : Finset (Fin m) → Finset (Fin n) :=
    fun C => Finset.univ.filter (fun v => i v ∈ C)
  have hmem (C : Finset (Fin m)) (v : Fin n) : v ∈ pull C ↔ i v ∈ C := by
    simp [pull]
  have hpull (B : Finset (Fin n)) : pull (B.map i) = B := by
    apply Finset.ext
    intro v
    rw [hmem, Finset.mem_map' i]
  have hcov (C : Finset (Fin m)) : lowerCover G' C ↔ lowerCover G (pull C) := by
    constructor
    · intro H u hu
      have h := H (e u) (Finset.mem_map_of_mem e hu)
      exact h.imp (hmem C u.1).2 (hmem C u.2).2
    · intro H u hu
      change u ∈ G.map e at hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
      exact (H v hv).imp (hmem C v.1).1 (hmem C v.2).1
  have hwi (v : Fin n) : w' (i v) = w v := by
    change (if h : v.val < n then w ⟨v.val, h⟩ else 0) = w v
    rw [dif_pos v.isLt]
  have hsum (C : Finset (Fin m)) : C.sum w' = (pull C).sum w := by
    calc
      C.sum w' = ((pull C).map i).sum w' := by
        symm
        apply Finset.sum_subset
        · intro v hv
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
          exact (hmem C j).1 hj
        · intro v hv hnot
          have hnv : ¬ v.val < n := by
            intro h
            let j : Fin n := ⟨v.val, h⟩
            have hj : i j = v := Fin.ext rfl
            exact hnot (Finset.mem_map.mpr ⟨j, (hmem C j).2 (hj.symm ▸ hv), hj⟩)
          exact dif_neg hnv
      _ = (pull C).sum w := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun v _ => hwi v)
  have htr (C : Finset (Fin m)) : lowerTrace a' C = lowerTrace a (pull C) := by
    apply Finset.ext
    intro j
    simpa only [lowerTrace, Finset.mem_filter, Finset.mem_univ, true_and, a',
      Function.Embedding.trans_apply] using (hmem C (a j)).symm
  have hopt (C : Finset (Fin m)) : lowerOptimal G' w' C ↔ lowerOptimal G w (pull C) := by
    constructor
    · rintro ⟨hc, hm⟩
      refine ⟨(hcov C).1 hc, fun B hb => ?_⟩
      have hB : lowerCover G' (B.map i) := (hcov _).2 (by simpa only [hpull] using hb)
      simpa only [hsum, hpull] using hm _ hB
    · rintro ⟨hc, hm⟩
      refine ⟨(hcov C).2 hc, fun B hb => ?_⟩
      simpa only [hsum] using hm (pull B) ((hcov B).1 hb)
  refine ⟨G', w', a', fun Z => (hR Z).trans ?_⟩
  constructor
  · rintro ⟨C, hc, hz⟩
    refine ⟨C.map i, (hopt _).2 ?_, ?_⟩
    · simpa only [hpull] using hc
    · simpa only [htr, hpull] using hz
  · rintro ⟨C, hc, hz⟩
    exact ⟨pull C, (hopt C).1 hc, (htr C).symm.trans hz⟩

-- The extra coordinate homogenizes the equation on the optimum cost.
private def lowerLift {n : Nat} (C : Finset (Fin n)) : Option (Fin n) → ℚ
  | none => 1
  | some v => if v ∈ C then 1 else 0

private def lowerEval {n : Nat} (w : Fin n → Nat) (b : Nat) :
    (Option (Fin n) → ℚ) →ₗ[ℚ] ℚ :=
  (∑ v : Fin n, (w v : ℚ) •
    LinearMap.proj (R := ℚ) (φ := fun _ : Option (Fin n) => ℚ) (some v)) -
    (b : ℚ) • LinearMap.proj none

private theorem lowerEvalLift {n : Nat} (w : Fin n → Nat) (b : Nat) (C : Finset (Fin n)) :
    lowerEval w b (lowerLift C) = ((C.sum w : Nat) : ℚ) - (b : ℚ) := by
  have hC : (Finset.univ.filter (fun v => v ∈ C)) = C := by
    ext v
    simp
  simp only [lowerEval, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, lowerLift, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, hC, Nat.cast_sum]

private abbrev LowerCode (d n : Nat) :=
  Finset (Fin n × Fin n) × Finset (Fin d × Fin n) × (Fin (n + 1) → Finset (Fin n))

private def lowerCodeTrace {d n : Nat} (A : Finset (Fin d × Fin n)) (C : Finset (Fin n)) :
    Finset (Fin d) :=
  Finset.univ.filter (fun j => ∃ v ∈ C, (j, v) ∈ A)

private def lowerDecode {d n : Nat} (c : LowerCode d n) : Finset (Finset (Fin d)) :=
  Finset.univ.filter (fun Z => ∃ C,
    (lowerCover c.1 C ∧ lowerLift C ∈ Submodule.span ℚ (Set.range (fun j => lowerLift (c.2.2 j)))) ∧
    lowerCodeTrace c.2.1 C = Z)

private theorem lowerEncode {d n : Nat} {G : Finset (Fin n × Fin n)} {w : Fin n → Nat}
    {a : Fin d ↪ Fin n} {R : Finset (Finset (Fin d))} (hne : R.Nonempty)
    (hR : lowerRep G w a R) : ∃ c : LowerCode d n, lowerDecode c = R := by
  classical
  obtain ⟨Z₀, hZ₀⟩ := hne
  obtain ⟨C₀, hC₀, -⟩ := (hR Z₀).1 hZ₀
  let v : {C : Finset (Fin n) // lowerOptimal G w C} → (Option (Fin n) → ℚ) :=
    fun C => lowerLift C.val
  obtain ⟨κ, f, hf, hspan, hlin⟩ := exists_linearIndependent' ℚ v
  letI : Finite κ := Finite.of_injective f hf
  letI : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ ≤ Fintype.card (Fin (n + 1)) := by
    simpa only [Module.finrank_pi, Fintype.card_option, Fintype.card_fin] using
      hlin.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hκ
  let row : Fin (n + 1) → Finset (Fin n) := fun j =>
    if h : ∃ x : κ, e x = j then (f (Classical.choose h)).val else C₀
  have hrow (j : κ) : row (e j) = (f j).val := by
    have hj : ∃ x : κ, e x = e j := ⟨j, rfl⟩
    have he : Classical.choose hj = j := e.injective (Classical.choose_spec hj)
    simp only [row, dif_pos hj, he]
  have hoptrow (j : Fin (n + 1)) : lowerOptimal G w (row j) := by
    dsimp only [row]
    split_ifs with hj
    · exact (f (Classical.choose hj)).property
    · exact hC₀
  let S := Submodule.span ℚ (Set.range (fun j => lowerLift (row j)))
  have hspan_le : Submodule.span ℚ (Set.range (v ∘ f)) ≤ S := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨e j, congrArg lowerLift (hrow j)⟩
  let L := lowerEval w (C₀.sum w)
  have hker (C : Finset (Fin n)) : lowerLift C ∈ L.ker ↔ C.sum w = C₀.sum w := by
    rw [LinearMap.mem_ker, show L (lowerLift C) = ((C.sum w : Nat) : ℚ) -
      ((C₀.sum w : Nat) : ℚ) from lowerEvalLift w _ C, sub_eq_zero, Nat.cast_inj]
  have hS : S ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (hker _).2 (le_antisymm ((hoptrow j).2 _ hC₀.1) (hC₀.2 _ (hoptrow j).1))
  have hcharacterize (C : Finset (Fin n)) :
      lowerOptimal G w C ↔ lowerCover G C ∧ lowerLift C ∈ S := by
    constructor
    · intro hc
      refine ⟨hc.1, hspan_le ?_⟩
      rw [hspan]
      exact Submodule.subset_span ⟨⟨C, hc⟩, rfl⟩
    · rintro ⟨hc, hs⟩
      have hsum := (hker C).1 (hS hs)
      exact ⟨hc, fun B hb => hsum.symm ▸ hC₀.2 B hb⟩
  let A : Finset (Fin d × Fin n) := Finset.univ.image (fun j => (j, a j))
  have hA (j : Fin d) (x : Fin n) : (j, x) ∈ A ↔ a j = x := by
    change (j, x) ∈ Finset.univ.image (fun i : Fin d => (i, a i)) ↔ _
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact hi
    · intro h
      exact ⟨j, rfl, h⟩
  have htrace (C : Finset (Fin n)) : lowerCodeTrace A C = lowerTrace a C := by
    apply Finset.ext
    intro j
    simp only [lowerCodeTrace, lowerTrace, Finset.mem_filter, Finset.mem_univ, true_and, hA]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hj
      exact ⟨a j, hj, rfl⟩
  refine ⟨(G, A, row), Finset.ext (fun Z => ?_)⟩
  rw [hR Z]
  simp only [lowerDecode, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∃ C, (lowerCover G C ∧ lowerLift C ∈ S) ∧ lowerCodeTrace A C = Z) ↔ _
  simp only [← hcharacterize, htrace]

private theorem lowerMissing (d n : Nat) (hd : d ≤ n) (hn : 16 * n ^ 2 ≤ 2 ^ d)
    (hlarge : 16 < 2 ^ d) :
    ∃ R : Finset (Finset (Fin d)), R.Nonempty ∧
      ¬ ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (a : Fin d ↪ Fin n),
        lowerRep G w a R := by
  classical
  let E := n * n + (d * n + n * (n + 1))
  have hmul : d * n ≤ n * n := Nat.mul_le_mul_right n hd
  have hself : n ≤ n * n := Nat.le_mul_self n
  have hE : E + 1 < 2 ^ d := by
    dsimp only [E]
    rw [Nat.mul_add, Nat.mul_one]
    rw [pow_two] at hn
    omega
  have hcount : Fintype.card (Option (LowerCode d n)) = (2 : Nat) ^ E + 1 := by
    simp only [LowerCode, E, Fintype.card_option, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fun, ← pow_mul, ← pow_add]
  have hcard : Fintype.card (Option (LowerCode d n)) < Fintype.card (Finset (Finset (Fin d))) := by
    rw [hcount, Fintype.card_finset, Fintype.card_finset, Fintype.card_fin]
    have h1 : 1 ≤ (2 : Nat) ^ E := Nat.one_le_pow E 2 (by decide)
    calc
      (2 : Nat) ^ E + 1 ≤ 2 ^ (E + 1) := by rw [pow_succ]; omega
      _ < 2 ^ (2 ^ d) := Nat.pow_lt_pow_right (by decide) hE
  let decode : Option (LowerCode d n) → Finset (Finset (Fin d))
    | none => ∅
    | some c => lowerDecode c
  have hsurj : ¬ Function.Surjective decode := fun H =>
    (not_le_of_gt hcard) (Fintype.card_le_of_surjective decode H)
  obtain ⟨R, hR⟩ := not_forall.mp hsurj
  have hne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hR ⟨none, h.symm⟩)
  refine ⟨R, hne, ?_⟩
  rintro ⟨G, w, a, hr⟩
  obtain ⟨c, hc⟩ := lowerEncode hne hr
  exact hR ⟨some c, hc⟩

theorem lower : ∀ d : Nat,
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ R : Finset (Finset (Fin d)), R.Nonempty ∧
      ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (a : Fin d ↪ Fin N),
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        (∀ Z, Z ∈ R ↔ ∃ C, cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧
          Finset.univ.filter (fun j => a j ∈ C) = Z) →
        2 ^ d ≤ 16 * (N + 1) ^ 2 := by
  intro d
  classical
  by_cases hsmall : 2 ^ d ≤ 16
  · refine ⟨{∅}, by simp, ?_⟩
    intro N G w a cov _
    have hN : 0 < (N + 1) ^ 2 := by positivity
    omega
  let m := Nat.sqrt (2 ^ d / 16)
  have hm : 16 * m ^ 2 ≤ 2 ^ d := by
    have hh : m ^ 2 ≤ 2 ^ d / 16 := Nat.sqrt_le' _
    omega
  have hpad (N : Nat) (hN : 16 * (N + 1) ^ 2 < 2 ^ d) : N ≤ m := by
    have h : N + 1 ≤ m := Nat.le_sqrt'.mpr (by omega)
    omega
  by_cases hd : d ≤ m
  · obtain ⟨R, hne, hR⟩ := lowerMissing d m hd hm (Nat.lt_of_not_ge hsmall)
    refine ⟨R, hne, ?_⟩
    intro N G w a cov hrep
    have hr : lowerRep G w a R := by
      simpa only [lowerRep, lowerOptimal, lowerCover, lowerTrace, and_assoc] using hrep
    by_contra! hN
    exact hR (lowerPad (hpad N hN) hr)
  · refine ⟨{∅}, by simp, ?_⟩
    intro N G w a cov _
    by_contra! hN
    have hda : d ≤ N := by simpa using Fintype.card_le_of_embedding a
    exact hd (hda.trans (hpad N hN))

end LowerBound


end PEqualNP.Outside.L_pcx_491

theorem PEqualNP.Outside.L_pcx_491 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
(∀ (k d : Nat) (P : Finset (Fin k))
  (F : Finset (Fin d) → Finset (Finset (Fin k))),
  (∃ Z, (F Z).Nonempty) →
  (∀ Z, ∀ X ∈ F Z, ∀ Y ∈ F Z,
    (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F Z ∧
    (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F Z) →
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin k ↪ Fin N) (a : Fin d ↪ Fin N) (S : Finset (Fin N)),
    let D := Finset.univ.image a
    let opt := fun (C : Finset (Fin N)) =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
    N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
    (∀ v, 0 < w v ∧ w v ≤ 2*(N+1)) ∧
    (∀ i, p i ∉ D) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ Z X, (Finset.univ.filter (fun C : Finset (Fin N) =>
      opt C ∧ Finset.univ.filter (fun j => a j ∈ C) = Z ∧
      Finset.univ.filter (fun i => p i ∈ C) = X)).card =
      if X ∈ F Z then 1 else 0) ∧
(∀ d : Nat, ∃ R : Finset (Finset (Fin d)), R.Nonempty ∧
  ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (a : Fin d ↪ Fin N),
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∀ Z, Z ∈ R ↔ ∃ C, cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧
      Finset.univ.filter (fun j => a j ∈ C) = Z) →
    2^d ≤ 16*(N+1)^2) := by
  exact ⟨PEqualNP.Outside.L_pcx_491.upper, PEqualNP.Outside.L_pcx_491.lower⟩
