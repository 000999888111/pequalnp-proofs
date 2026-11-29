import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69733

namespace P69733

abbrev Axis := Set (Fin 5)
abbrev Pt := Fin 5 × Fin 5
abbrev Sig := Set Pt
abbrev Gate := Sig × Sig × Bool

def gateOut (g : Gate) : Sig := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Sig) (g : Gate) : Set Sig :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = gateOut g}

def RowSig (t : Sig) : Prop := ∃ a : Axis, t = {p | p.1 ∈ a}
def ColSig (t : Sig) : Prop := ∃ a : Axis, t = {p | p.2 ∈ a}
def FreeSet : Set Sig := {t | RowSig t ∨ ColSig t}

def maskOfRows (rs : List Nat) : Nat := rs.foldl (fun acc r => acc * 32 + r) 0

def targetSet (tnum : Nat) : Sig := {p : Pt | Nat.testBit tnum (5 * p.1.val + p.2.val) = true}

inductive Formula
  | row (a : Axis)
  | col (a : Axis)
  | join (meet : Bool) (left right : Formula)

def Formula.eval : Formula → Sig
  | .row a => {p | p.1 ∈ a}
  | .col a => {p | p.2 ∈ a}
  | .join op l r => if op then l.eval ∩ r.eval else l.eval ∪ r.eval

def Formula.leafCount : Formula → Nat
  | .row _ | .col _ => 1
  | .join _ l r => l.leafCount + r.leafCount

def Formula.rowCount : Formula → Nat
  | .row _ => 1
  | .col _ => 0
  | .join _ l r => l.rowCount + r.rowCount

def Formula.colCount : Formula → Nat
  | .row _ => 0
  | .col _ => 1
  | .join _ l r => l.colCount + r.colCount

def Formula.comp : Formula → Formula
  | .row a => .row aᶜ
  | .col a => .col aᶜ
  | .join op l r => .join (!op) l.comp r.comp

lemma Formula.leaf_eq_sum (f : Formula) : f.leafCount = f.rowCount + f.colCount := by
  induction f with
  | row | col => rfl
  | join _ l r hl hr => simp only [leafCount, rowCount, colCount, hl, hr]; omega

lemma Formula.leaf_pos (f : Formula) : 0 < f.leafCount := by
  induction f with
  | row | col => simp [leafCount]
  | join _ l r hl hr => simp only [leafCount]; omega

lemma Formula.comp_eval (f : Formula) : f.comp.eval = (f.eval)ᶜ := by
  induction f with
  | row a => ext p; simp [Formula.comp, Formula.eval]
  | col a => ext p; simp [Formula.comp, Formula.eval]
  | join op l r hl hr =>
    cases op <;> ext p <;> simp [Formula.comp, Formula.eval, hl, hr]

lemma Formula.comp_leaf (f : Formula) : f.comp.leafCount = f.leafCount := by
  induction f with
  | row | col => rfl
  | join _ l r hl hr => simp [Formula.comp, Formula.leafCount, hl, hr]

lemma Formula.comp_row (f : Formula) : f.comp.rowCount = f.rowCount := by
  induction f with
  | row | col => rfl
  | join _ l r hl hr => simp [Formula.comp, Formula.rowCount, hl, hr]

lemma Formula.comp_col (f : Formula) : f.comp.colCount = f.colCount := by
  induction f with
  | row | col => rfl
  | join _ l r hl hr => simp [Formula.comp, Formula.colCount, hl, hr]

def OnlyLine (A L : Sig) : Prop :=
  (∀ a : Axis, {p : Pt | p.1 ∈ a} ⊆ A → {p : Pt | p.1 ∈ a} ⊆ L) ∧
  (∀ a : Axis, {p : Pt | p.2 ∈ a} ⊆ A → {p : Pt | p.2 ∈ a} ⊆ L)

def RectCover1 (A L S : Sig) : Prop :=
  ∃ a b : Axis, a ×ˢ b ⊆ A ∧ S \ L ⊆ a ×ˢ b

def RectCover2 (A L S : Sig) : Prop :=
  ∃ a1 b1 a2 b2 : Axis, a1 ×ˢ b1 ⊆ A ∧ a2 ×ˢ b2 ⊆ A ∧ S \ L ⊆ (a1 ×ˢ b1) ∪ (a2 ×ˢ b2)

lemma rc1_to_2 {A L S : Sig} (h : RectCover1 A L S) : RectCover2 A L S := by
  obtain ⟨a, b, hs, hsub⟩ := h
  exact ⟨a, b, ∅, ∅, hs, by simp, by simpa using hsub⟩

lemma rc1_union {A L S1 S2 : Sig} (h1 : RectCover1 A L S1) (h2 : RectCover1 A L S2) :
    RectCover2 A L (S1 ∪ S2) := by
  obtain ⟨a1, b1, hs1, sub1⟩ := h1
  obtain ⟨a2, b2, hs2, sub2⟩ := h2
  refine ⟨a1, b1, a2, b2, hs1, hs2, fun p hp => ?_⟩
  rcases hp.1 with h | h
  · exact Or.inl (sub1 ⟨h, hp.2⟩)
  · exact Or.inr (sub2 ⟨h, hp.2⟩)

def ThreeForm (A L S : Sig) : Prop :=
  ∃ r1 c1 r2 c2 r3 c3 : Axis,
    r1 ×ˢ c1 ⊆ A ∧ r2 ×ˢ c2 ⊆ A ∧ r3 ×ˢ c3 ⊆ A ∧
    S \ L ⊆ (r1 ×ˢ c1) ∪ (r2 ×ˢ c2) ∪ (r3 ×ˢ c3) ∧
    ((r1 ⊆ r3 ∧ {p : Pt | p.1 ∈ r1 ∩ r2} ⊆ L ∧ r3 ×ˢ (c1 ∩ c2) ⊆ A ∧ c3 ⊆ c1 ∩ c2) ∨
     (c1 ⊆ c3 ∧ {p : Pt | p.2 ∈ c1 ∩ c2} ⊆ L ∧ (r1 ∩ r2) ×ˢ c3 ⊆ A ∧ r3 ⊆ r1 ∩ r2))

inductive Shape2 (S : Sig) : Prop
  | rc (a b : Axis) (h : S = {p | p.1 ∈ a} ∪ {p | p.2 ∈ b})
  | rect (a b : Axis) (h : S = a ×ˢ b)

inductive Shape3 (S : Sig) : Prop
  | rc (a b : Axis) (h : S = {p | p.1 ∈ a} ∪ {p | p.2 ∈ b})
  | rRect (a b c : Axis) (h : S = {p | p.1 ∈ a} ∪ (b ×ˢ c))
  | cRect (a b c : Axis) (h : S = {p | p.2 ∈ a} ∪ (b ×ˢ c))

inductive Shape4 (S : Sig) : Prop
  | rcRect (a b c d : Axis) (h : S = {p | p.1 ∈ a} ∪ {p | p.2 ∈ b} ∪ (c ×ˢ d))
  | twoRect (b1 c1 b2 c2 : Axis) (h : S = (b1 ×ˢ c1) ∪ (b2 ×ˢ c2))
  | rc2 (a1 b1 a2 b2 : Axis) (h : S = ({p | p.1 ∈ a1} ∪ {p | p.2 ∈ b1}) ∩ ({p | p.1 ∈ a2} ∪ {p | p.2 ∈ b2}))

lemma shape2_to_3 {S : Sig} (h : Shape2 S) : Shape3 S := by
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact .rc a b rfl
  · exact .rRect ∅ a b (by simp)

lemma shape3_to_4 {S : Sig} (h : Shape3 S) : Shape4 S := by
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · exact .rcRect a b ∅ ∅ (by simp)
  · exact .rcRect a ∅ b c (by simp)
  · exact .rcRect ∅ a b c (by simp)

lemma leaf1_cases (f : Formula) (hf : f.leafCount = 1) :
    (∃ a, f = .row a) ∨ (∃ b, f = .col b) := by
  cases f with
  | row a => exact Or.inl ⟨a, rfl⟩
  | col b => exact Or.inr ⟨b, rfl⟩
  | join _ l r =>
    have := l.leaf_pos; have := r.leaf_pos
    simp [Formula.leafCount] at hf; omega

lemma shape2_of_two (f : Formula) (hf : f.leafCount ≤ 2) : Shape2 f.eval := by
  cases f with
  | row a => exact .rc a ∅ (by simp [Formula.eval])
  | col b => exact .rc ∅ b (by simp [Formula.eval])
  | join op l r =>
    have lp := l.leaf_pos; have rp := r.leaf_pos
    simp only [Formula.leafCount] at hf
    rcases leaf1_cases l (by omega) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases leaf1_cases r (by omega) with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> cases op
    · exact .rc (a ∪ b) ∅ (by ext p; simp [Formula.eval])
    · exact .rc (a ∩ b) ∅ (by ext p; simp [Formula.eval])
    · exact .rc a b (by ext p; simp [Formula.eval])
    · exact .rect a b (by ext p; simp [Formula.eval])
    · exact .rc b a (by ext p; simp [Formula.eval, or_comm])
    · exact .rect b a (by ext p; simp [Formula.eval, and_comm])
    · exact .rc ∅ (a ∪ b) (by ext p; simp [Formula.eval])
    · exact .rc ∅ (a ∩ b) (by ext p; simp [Formula.eval])

lemma shape3_row_join {a0 : Axis} {S : Sig} (op : Bool) (h : Shape2 S) :
    Shape3 (if op then {p : Pt | p.1 ∈ a0} ∩ S else {p : Pt | p.1 ∈ a0} ∪ S) := by
  cases op
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact .rc (a0 ∪ a) b (by ext p; simp; tauto)
    · exact .rRect a0 a b (by ext p; simp)
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact .rRect (a0 ∩ a) a0 b (by ext p; simp; tauto)
    · exact .rRect ∅ (a0 ∩ a) b (by ext p; simp; tauto)

lemma shape3_col_join {b0 : Axis} {S : Sig} (op : Bool) (h : Shape2 S) :
    Shape3 (if op then {p : Pt | p.2 ∈ b0} ∩ S else {p : Pt | p.2 ∈ b0} ∪ S) := by
  cases op
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact .rc a (b0 ∪ b) (by ext p; simp; tauto)
    · exact .cRect b0 a b (by ext p; simp)
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact .cRect (b0 ∩ b) a b0 (by ext p; simp; tauto)
    · exact .cRect ∅ a (b0 ∩ b) (by ext p; simp; tauto)

lemma shape3_of_three (f : Formula) (hf : f.leafCount ≤ 3) : Shape3 f.eval := by
  cases f with
  | row a => exact .rc a ∅ (by simp [Formula.eval])
  | col b => exact .rc ∅ b (by simp [Formula.eval])
  | join op l r =>
    have lp := l.leaf_pos; have rp := r.leaf_pos
    simp only [Formula.leafCount] at hf
    have hcases : l.leafCount = 1 ∨ r.leafCount = 1 := by omega
    rcases hcases with hl1 | hr1
    · have hs := shape2_of_two r (by omega)
      rcases leaf1_cases l hl1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
      · simpa [Formula.eval] using shape3_row_join op hs
      · simpa [Formula.eval] using shape3_col_join op hs
    · have hs := shape2_of_two l (by omega)
      rcases leaf1_cases r hr1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
      · cases op
        · simpa [Formula.eval, Set.union_comm] using shape3_row_join false hs
        · simpa [Formula.eval, Set.inter_comm] using shape3_row_join true hs
      · cases op
        · simpa [Formula.eval, Set.union_comm] using shape3_col_join false hs
        · simpa [Formula.eval, Set.inter_comm] using shape3_col_join true hs

lemma rc1_of_shape3 {A L S : Sig} (hl : OnlyLine A L) (hsub : S ⊆ A) (hs : Shape3 S) :
    RectCover1 A L S := by
  rcases hs with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · have ha : {p : Pt | p.1 ∈ a} ⊆ L := hl.1 a (Set.subset_union_left.trans hsub)
    have hb : {p : Pt | p.2 ∈ b} ⊆ L := hl.2 b (Set.subset_union_right.trans hsub)
    exact ⟨∅, ∅, by simp, fun p hp => by rcases hp.1 with h | h; exact (hp.2 (ha h)).elim; exact (hp.2 (hb h)).elim⟩
  · have ha : {p : Pt | p.1 ∈ a} ⊆ L := hl.1 a (Set.subset_union_left.trans hsub)
    exact ⟨b, c, Set.subset_union_right.trans hsub, fun p hp => hp.1.resolve_left (fun h => hp.2 (ha h))⟩
  · have ha : {p : Pt | p.2 ∈ a} ⊆ L := hl.2 a (Set.subset_union_left.trans hsub)
    exact ⟨b, c, Set.subset_union_right.trans hsub, fun p hp => hp.1.resolve_left (fun h => hp.2 (ha h))⟩

lemma rc1_of_three {A L : Sig} (hl : OnlyLine A L) (f : Formula) (hf : f.leafCount ≤ 3)
    (hsub : f.eval ⊆ A) : RectCover1 A L f.eval :=
  rc1_of_shape3 hl hsub (shape3_of_three f hf)

lemma shape4_row_join {a0 : Axis} {S : Sig} (op : Bool) (h : Shape3 S) :
    Shape4 (if op then {p : Pt | p.1 ∈ a0} ∩ S else {p : Pt | p.1 ∈ a0} ∪ S) := by
  cases op
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact .rcRect (a0 ∪ a) b ∅ ∅ (by ext p; simp; tauto)
    · exact .rcRect (a0 ∪ a) ∅ b c (by ext p; simp; tauto)
    · exact .rcRect a0 a b c (by ext p; simp; tauto)
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact .rcRect (a0 ∩ a) ∅ a0 b (by ext p; simp; tauto)
    · exact .rcRect (a0 ∩ a) ∅ (a0 ∩ b) c (by ext p; simp; tauto)
    · exact .twoRect a0 a (a0 ∩ b) c (by ext p; simp; tauto)

lemma shape4_col_join {b0 : Axis} {S : Sig} (op : Bool) (h : Shape3 S) :
    Shape4 (if op then {p : Pt | p.2 ∈ b0} ∩ S else {p : Pt | p.2 ∈ b0} ∪ S) := by
  cases op
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact .rcRect a (b0 ∪ b) ∅ ∅ (by ext p; simp; tauto)
    · exact .rcRect a b0 b c (by ext p; simp; tauto)
    · exact .rcRect ∅ (b0 ∪ a) b c (by ext p; simp; tauto)
  · rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact .rcRect ∅ (b0 ∩ b) a b0 (by ext p; simp; tauto)
    · exact .twoRect a b0 b (b0 ∩ c) (by ext p; simp; tauto)
    · exact .rcRect ∅ (b0 ∩ a) b (b0 ∩ c) (by ext p; simp; tauto)

lemma shape4_two_join {S1 S2 : Sig} (op : Bool) (h1 : Shape2 S1) (h2 : Shape2 S2) :
    Shape4 (if op then S1 ∩ S2 else S1 ∪ S2) := by
  cases op
  · rcases h1 with ⟨a1, b1, rfl⟩ | ⟨a1, b1, rfl⟩ <;> rcases h2 with ⟨a2, b2, rfl⟩ | ⟨a2, b2, rfl⟩
    · exact .rcRect (a1 ∪ a2) (b1 ∪ b2) ∅ ∅ (by ext p; simp; tauto)
    · exact .rcRect a1 b1 a2 b2 (by ext p; simp)
    · exact .rcRect a2 b2 a1 b1 (by ext p; simp; tauto)
    · exact .twoRect a1 b1 a2 b2 (by ext p; simp)
  · rcases h1 with ⟨a1, b1, rfl⟩ | ⟨a1, b1, rfl⟩ <;> rcases h2 with ⟨a2, b2, rfl⟩ | ⟨a2, b2, rfl⟩
    · exact .rc2 a1 b1 a2 b2 rfl
    · exact .twoRect (a1 ∩ a2) b2 a2 (b1 ∩ b2) (by ext p; simp; tauto)
    · exact .twoRect (a1 ∩ a2) b1 a1 (b1 ∩ b2) (by ext p; simp; tauto)
    · exact .twoRect (a1 ∩ a2) (b1 ∩ b2) ∅ ∅ (by ext p; simp; tauto)

lemma shape4_of_four (f : Formula) (hf : f.leafCount ≤ 4) : Shape4 f.eval := by
  cases f with
  | row a => exact shape3_to_4 (shape3_of_three (.row a) (by simp [Formula.leafCount]))
  | col b => exact shape3_to_4 (shape3_of_three (.col b) (by simp [Formula.leafCount]))
  | join op l r =>
    have lp := l.leaf_pos; have rp := r.leaf_pos
    simp only [Formula.leafCount] at hf
    have hcases : l.leafCount = 1 ∨ r.leafCount = 1 ∨ (l.leafCount = 2 ∧ r.leafCount = 2) := by omega
    rcases hcases with hl1 | hr1 | ⟨hl2, hr2⟩
    · have hs := shape3_of_three r (by omega)
      rcases leaf1_cases l hl1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
      · simpa [Formula.eval] using shape4_row_join op hs
      · simpa [Formula.eval] using shape4_col_join op hs
    · have hs := shape3_of_three l (by omega)
      rcases leaf1_cases r hr1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
      · cases op
        · simpa [Formula.eval, Set.union_comm] using shape4_row_join false hs
        · simpa [Formula.eval, Set.inter_comm] using shape4_row_join true hs
      · cases op
        · simpa [Formula.eval, Set.union_comm] using shape4_col_join false hs
        · simpa [Formula.eval, Set.inter_comm] using shape4_col_join true hs
    · exact shape4_two_join op (shape2_of_two l (by omega)) (shape2_of_two r (by omega))

lemma rc2_of_shape4 {A L S : Sig} (hl : OnlyLine A L) (hsub : S ⊆ A) (hs : Shape4 S) :
    RectCover2 A L S := by
  rcases hs with ⟨a, b, c, d, rfl⟩ | ⟨b1, c1, b2, c2, rfl⟩ | ⟨a1, b1, a2, b2, rfl⟩
  · have ha : {p : Pt | p.1 ∈ a} ⊆ L := hl.1 a (fun p h => hsub (Or.inl (Or.inl h)))
    have hb : {p : Pt | p.2 ∈ b} ⊆ L := hl.2 b (fun p h => hsub (Or.inl (Or.inr h)))
    exact rc1_to_2 ⟨c, d, Set.subset_union_right.trans hsub, fun p hp => by
      rcases hp.1 with (h | h) | h; exact (hp.2 (ha h)).elim; exact (hp.2 (hb h)).elim; exact h⟩
  · exact ⟨b1, c1, b2, c2, Set.subset_union_left.trans hsub, Set.subset_union_right.trans hsub,
      fun p hp => hp.1⟩
  · have ha : {p : Pt | p.1 ∈ a1 ∩ a2} ⊆ L := hl.1 (a1 ∩ a2) (fun p h => hsub ⟨Or.inl h.1, Or.inl h.2⟩)
    have hb : {p : Pt | p.2 ∈ b1 ∩ b2} ⊆ L := hl.2 (b1 ∩ b2) (fun p h => hsub ⟨Or.inr h.1, Or.inr h.2⟩)
    refine ⟨a1, b2, a2, b1, fun p h => hsub ⟨Or.inl h.1, Or.inr h.2⟩, fun p h => hsub ⟨Or.inr h.2, Or.inl h.1⟩, fun p hp => ?_⟩
    rcases hp.1 with ⟨h1 | h1, h2 | h2⟩
    · exact (hp.2 (ha ⟨h1, h2⟩)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact (hp.2 (hb ⟨h1, h2⟩)).elim

lemma rc2_of_four {A L : Sig} (hl : OnlyLine A L) (f : Formula) (hf : f.leafCount ≤ 4)
    (hsub : f.eval ⊆ A) : RectCover2 A L f.eval :=
  rc2_of_shape4 hl hsub (shape4_of_four f hf)

lemma five_1_4_row {A L : Sig} (hl : OnlyLine A L) (a0 : Axis) {S : Sig}
    (hs : Shape4 S) (hsub : {p : Pt | p.1 ∈ a0} ∩ S ⊆ A) :
    RectCover2 A L ({p : Pt | p.1 ∈ a0} ∩ S) ∨ ThreeForm A L ({p : Pt | p.1 ∈ a0} ∩ S) := by
  rcases hs with ⟨a, b, c, d, rfl⟩ | ⟨b1, c1, b2, c2, rfl⟩ | ⟨a1, b1, a2, b2, rfl⟩
  · left
    have ha : {p : Pt | p.1 ∈ a0 ∩ a} ⊆ L := hl.1 (a0 ∩ a) (fun p h => hsub ⟨h.1, Or.inl (Or.inl h.2)⟩)
    refine ⟨a0, b, a0 ∩ c, d, fun p h => hsub ⟨h.1, Or.inl (Or.inr h.2)⟩,
      fun p h => hsub ⟨h.1.1, Or.inr ⟨h.1.2, h.2⟩⟩, fun p hp => ?_⟩
    rcases hp.1.2 with (h | h) | h
    · exact (hp.2 (ha ⟨hp.1.1, h⟩)).elim
    · exact Or.inl ⟨hp.1.1, h⟩
    · exact Or.inr ⟨⟨hp.1.1, h.1⟩, h.2⟩
  · left
    refine ⟨a0 ∩ b1, c1, a0 ∩ b2, c2,
      fun p h => hsub ⟨h.1.1, Or.inl ⟨h.1.2, h.2⟩⟩,
      fun p h => hsub ⟨h.1.1, Or.inr ⟨h.1.2, h.2⟩⟩,
      fun p hp => by rcases hp.1.2 with h | h; exact Or.inl ⟨⟨hp.1.1, h.1⟩, h.2⟩; exact Or.inr ⟨⟨hp.1.1, h.1⟩, h.2⟩⟩
  · right
    have ha : {p : Pt | p.1 ∈ (a0 ∩ a1) ∩ (a0 ∩ a2)} ⊆ L :=
      hl.1 ((a0 ∩ a1) ∩ (a0 ∩ a2)) (fun p h => hsub ⟨h.1.1, Or.inl h.1.2, Or.inl h.2.2⟩)
    refine ⟨a0 ∩ a1, b2, a0 ∩ a2, b1, a0, b1 ∩ b2,
      fun p h => hsub ⟨h.1.1, Or.inl h.1.2, Or.inr h.2⟩,
      fun p h => hsub ⟨h.1.1, Or.inr h.2, Or.inl h.1.2⟩,
      fun p h => hsub ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩,
      fun p hp => ?_,
      Or.inl ⟨Set.inter_subset_left, ha, fun p h => hsub ⟨h.1, Or.inr h.2.2, Or.inr h.2.1⟩, fun _ h => ⟨h.2, h.1⟩⟩⟩
    rcases hp.1.2 with ⟨h1 | h1, h2 | h2⟩
    · exact (hp.2 (ha ⟨⟨hp.1.1, h1⟩, ⟨hp.1.1, h2⟩⟩)).elim
    · exact Or.inl (Or.inl ⟨⟨hp.1.1, h1⟩, h2⟩)
    · exact Or.inl (Or.inr ⟨⟨hp.1.1, h2⟩, h1⟩)
    · exact Or.inr ⟨hp.1.1, ⟨h1, h2⟩⟩

lemma five_1_4_col {A L : Sig} (hl : OnlyLine A L) (b0 : Axis) {S : Sig}
    (hs : Shape4 S) (hsub : {p : Pt | p.2 ∈ b0} ∩ S ⊆ A) :
    RectCover2 A L ({p : Pt | p.2 ∈ b0} ∩ S) ∨ ThreeForm A L ({p : Pt | p.2 ∈ b0} ∩ S) := by
  rcases hs with ⟨a, b, c, d, rfl⟩ | ⟨b1, c1, b2, c2, rfl⟩ | ⟨a1, b1, a2, b2, rfl⟩
  · left
    have hb : {p : Pt | p.2 ∈ b0 ∩ b} ⊆ L := hl.2 (b0 ∩ b) (fun p h => hsub ⟨h.1, Or.inl (Or.inr h.2)⟩)
    refine ⟨a, b0, c, b0 ∩ d, fun p h => hsub ⟨h.2, Or.inl (Or.inl h.1)⟩,
      fun p h => hsub ⟨h.2.1, Or.inr ⟨h.1, h.2.2⟩⟩, fun p hp => ?_⟩
    rcases hp.1.2 with (h | h) | h
    · exact Or.inl ⟨h, hp.1.1⟩
    · exact (hp.2 (hb ⟨hp.1.1, h⟩)).elim
    · exact Or.inr ⟨h.1, ⟨hp.1.1, h.2⟩⟩
  · left
    refine ⟨b1, b0 ∩ c1, b2, b0 ∩ c2,
      fun p h => hsub ⟨h.2.1, Or.inl ⟨h.1, h.2.2⟩⟩,
      fun p h => hsub ⟨h.2.1, Or.inr ⟨h.1, h.2.2⟩⟩,
      fun p hp => by rcases hp.1.2 with h | h; exact Or.inl ⟨h.1, ⟨hp.1.1, h.2⟩⟩; exact Or.inr ⟨h.1, ⟨hp.1.1, h.2⟩⟩⟩
  · right
    have hb : {p : Pt | p.2 ∈ (b0 ∩ b1) ∩ (b0 ∩ b2)} ⊆ L :=
      hl.2 ((b0 ∩ b1) ∩ (b0 ∩ b2)) (fun p h => hsub ⟨h.1.1, Or.inr h.1.2, Or.inr h.2.2⟩)
    refine ⟨a2, b0 ∩ b1, a1, b0 ∩ b2, a1 ∩ a2, b0,
      fun p h => hsub ⟨h.2.1, Or.inr h.2.2, Or.inl h.1⟩,
      fun p h => hsub ⟨h.2.1, Or.inl h.1, Or.inr h.2.2⟩,
      fun p h => hsub ⟨h.2, Or.inl h.1.1, Or.inl h.1.2⟩,
      fun p hp => ?_,
      Or.inr ⟨Set.inter_subset_left, hb, fun p h => hsub ⟨h.2, Or.inl h.1.2, Or.inl h.1.1⟩, fun p h => ⟨h.2, h.1⟩⟩⟩
    rcases hp.1.2 with ⟨h1 | h1, h2 | h2⟩
    · exact Or.inr ⟨⟨h1, h2⟩, hp.1.1⟩
    · exact Or.inl (Or.inr ⟨h1, ⟨hp.1.1, h2⟩⟩)
    · exact Or.inl (Or.inl ⟨h2, ⟨hp.1.1, h1⟩⟩)
    · exact (hp.2 (hb ⟨⟨hp.1.1, h1⟩, ⟨hp.1.1, h2⟩⟩)).elim

lemma five_2_3 {A L : Sig} (hl : OnlyLine A L) {S1 S2 : Sig}
    (h1 : Shape2 S1) (h2 : Shape3 S2) (hsub : S1 ∩ S2 ⊆ A) :
    RectCover2 A L (S1 ∩ S2) ∨ ThreeForm A L (S1 ∩ S2) := by
  rcases h1 with ⟨a1, b1, rfl⟩ | ⟨a1, b1, rfl⟩
  · rcases h2 with ⟨a2, b2, rfl⟩ | ⟨a2, b2, c2, rfl⟩ | ⟨a2, b2, c2, rfl⟩
    · exact Or.inl (rc2_of_shape4 hl hsub (.rc2 a1 b1 a2 b2 rfl))
    · right
      have ha : {p : Pt | p.1 ∈ (a1 ∩ b2) ∩ a2} ⊆ L :=
        hl.1 ((a1 ∩ b2) ∩ a2) (fun p h => hsub ⟨Or.inl h.1.1, Or.inl h.2⟩)
      refine ⟨a1 ∩ b2, c2, a2, b1, b2, b1 ∩ c2,
        fun p h => hsub ⟨Or.inl h.1.1, Or.inr ⟨h.1.2, h.2⟩⟩,
        fun p h => hsub ⟨Or.inr h.2, Or.inl h.1⟩,
        fun p h => hsub ⟨Or.inr h.2.1, Or.inr ⟨h.1, h.2.2⟩⟩,
        fun p hp => ?_,
        Or.inl ⟨Set.inter_subset_right, ha, fun p h => hsub ⟨Or.inr h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩, fun p h => ⟨h.2, h.1⟩⟩⟩
      rcases hp.1 with ⟨h1 | h1, h2 | h2⟩
      · exact (hp.2 (hl.1 (a1 ∩ a2) (fun q hq => hsub ⟨Or.inl hq.1, Or.inl hq.2⟩) ⟨h1, h2⟩)).elim
      · exact Or.inl (Or.inl ⟨⟨h1, h2.1⟩, h2.2⟩)
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · exact Or.inr ⟨h2.1, ⟨h1, h2.2⟩⟩
    · right
      have hb : {p : Pt | p.2 ∈ (b1 ∩ c2) ∩ a2} ⊆ L :=
        hl.2 ((b1 ∩ c2) ∩ a2) (fun p h => hsub ⟨Or.inr h.1.1, Or.inl h.2⟩)
      refine ⟨b2, b1 ∩ c2, a1, a2, a1 ∩ b2, c2,
        fun p h => hsub ⟨Or.inr h.2.1, Or.inr ⟨h.1, h.2.2⟩⟩,
        fun p h => hsub ⟨Or.inl h.1, Or.inl h.2⟩,
        fun p h => hsub ⟨Or.inl h.1.1, Or.inr ⟨h.1.2, h.2⟩⟩,
        fun p hp => ?_,
        Or.inr ⟨Set.inter_subset_right, hb, fun p h => hsub ⟨Or.inl h.1.2, Or.inr ⟨h.1.1, h.2⟩⟩, fun p h => ⟨h.2, h.1⟩⟩⟩
      rcases hp.1 with ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨⟨h1, h2.1⟩, h2.2⟩
      · exact (hp.2 (hl.2 (b1 ∩ a2) (fun q hq => hsub ⟨Or.inr hq.1, Or.inl hq.2⟩) ⟨h1, h2⟩)).elim
      · exact Or.inl (Or.inl ⟨h2.1, ⟨h1, h2.2⟩⟩)
  · left
    rcases h2 with ⟨a2, b2, rfl⟩ | ⟨a2, b2, c2, rfl⟩ | ⟨a2, b2, c2, rfl⟩
    · exact rc2_of_shape4 hl hsub (shape4_two_join true (.rect a1 b1 rfl) (.rc a2 b2 rfl))
    · refine ⟨a1 ∩ a2, b1, a1 ∩ b2, b1 ∩ c2,
        fun p h => hsub ⟨⟨h.1.1, h.2⟩, Or.inl h.1.2⟩,
        fun p h => hsub ⟨⟨h.1.1, h.2.1⟩, Or.inr ⟨h.1.2, h.2.2⟩⟩,
        fun p hp => by rcases hp.1.2 with h | h; exact Or.inl ⟨⟨hp.1.1.1, h⟩, hp.1.1.2⟩; exact Or.inr ⟨⟨hp.1.1.1, h.1⟩, ⟨hp.1.1.2, h.2⟩⟩⟩
    · refine ⟨a1, b1 ∩ a2, a1 ∩ b2, b1 ∩ c2,
        fun p h => hsub ⟨⟨h.1, h.2.1⟩, Or.inl h.2.2⟩,
        fun p h => hsub ⟨⟨h.1.1, h.2.1⟩, Or.inr ⟨h.1.2, h.2.2⟩⟩,
        fun p hp => by rcases hp.1.2 with h | h; exact Or.inl ⟨hp.1.1.1, ⟨hp.1.1.2, h⟩⟩; exact Or.inr ⟨⟨hp.1.1.1, h.1⟩, ⟨hp.1.1.2, h.2⟩⟩⟩

lemma five_cover_outside {A L : Sig} (hl : OnlyLine A L) (f : Formula) (hf : f.leafCount ≤ 5)
    (hsub : f.eval ⊆ A) : RectCover2 A L f.eval ∨ ThreeForm A L f.eval := by
  by_cases h4 : f.leafCount ≤ 4
  · exact Or.inl (rc2_of_four hl f h4 hsub)
  · cases f with
    | row _ | col _ => simp [Formula.leafCount] at h4
    | join op l r =>
      have lp := l.leaf_pos; have rp := r.leaf_pos
      simp only [Formula.leafCount] at hf h4
      cases op
      · have hcases : l.leafCount = 1 ∨ r.leafCount = 1 ∨ (l.leafCount ≤ 3 ∧ r.leafCount ≤ 3) := by omega
        rcases hcases with hl1 | hr1 | ⟨hl3, hr3⟩
        · have hr4 : r.leafCount ≤ 4 := by omega
          rcases leaf1_cases l hl1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
          · have ha : {p : Pt | p.1 ∈ a0} ⊆ L := hl.1 a0 (Set.subset_union_left.trans hsub)
            obtain ⟨a1, b1, a2, b2, s1, s2, cov⟩ := rc2_of_four hl r hr4 (Set.subset_union_right.trans hsub)
            exact Or.inl ⟨a1, b1, a2, b2, s1, s2, fun p hp => cov ⟨hp.1.resolve_left (fun h => hp.2 (ha h)), hp.2⟩⟩
          · have hb : {p : Pt | p.2 ∈ b0} ⊆ L := hl.2 b0 (Set.subset_union_left.trans hsub)
            obtain ⟨a1, b1, a2, b2, s1, s2, cov⟩ := rc2_of_four hl r hr4 (Set.subset_union_right.trans hsub)
            exact Or.inl ⟨a1, b1, a2, b2, s1, s2, fun p hp => cov ⟨hp.1.resolve_left (fun h => hp.2 (hb h)), hp.2⟩⟩
        · have hl4 : l.leafCount ≤ 4 := by omega
          rcases leaf1_cases r hr1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
          · have ha : {p : Pt | p.1 ∈ a0} ⊆ L := hl.1 a0 (Set.subset_union_right.trans hsub)
            obtain ⟨a1, b1, a2, b2, s1, s2, cov⟩ := rc2_of_four hl l hl4 (Set.subset_union_left.trans hsub)
            exact Or.inl ⟨a1, b1, a2, b2, s1, s2, fun p hp => cov ⟨hp.1.resolve_right (fun h => hp.2 (ha h)), hp.2⟩⟩
          · have hb : {p : Pt | p.2 ∈ b0} ⊆ L := hl.2 b0 (Set.subset_union_right.trans hsub)
            obtain ⟨a1, b1, a2, b2, s1, s2, cov⟩ := rc2_of_four hl l hl4 (Set.subset_union_left.trans hsub)
            exact Or.inl ⟨a1, b1, a2, b2, s1, s2, fun p hp => cov ⟨hp.1.resolve_right (fun h => hp.2 (hb h)), hp.2⟩⟩
        · exact Or.inl (rc1_union (rc1_of_three hl l hl3 (Set.subset_union_left.trans hsub))
            (rc1_of_three hl r hr3 (Set.subset_union_right.trans hsub)))
      · have hcases : l.leafCount = 1 ∨ r.leafCount = 1 ∨ (l.leafCount = 2 ∧ r.leafCount = 3) ∨ (l.leafCount = 3 ∧ r.leafCount = 2) := by omega
        rcases hcases with hl1 | hr1 | ⟨hl2, hr3⟩ | ⟨hl3, hr2⟩
        · have hs := shape4_of_four r (by omega)
          rcases leaf1_cases l hl1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
          · exact five_1_4_row hl a0 hs hsub
          · exact five_1_4_col hl b0 hs hsub
        · have hs := shape4_of_four l (by omega)
          rcases leaf1_cases r hr1 with ⟨a0, rfl⟩ | ⟨b0, rfl⟩
          · simpa [Formula.eval, Set.inter_comm] using five_1_4_row hl a0 hs (by simpa [Formula.eval, Set.inter_comm] using hsub)
          · simpa [Formula.eval, Set.inter_comm] using five_1_4_col hl b0 hs (by simpa [Formula.eval, Set.inter_comm] using hsub)
        · exact five_2_3 hl (shape2_of_two l (by omega)) (shape3_of_three r (by omega)) hsub
        · simpa [Formula.eval, Set.inter_comm] using
            five_2_3 hl (shape2_of_two r (by omega)) (shape3_of_three l (by omega)) (by simpa [Formula.eval, Set.inter_comm] using hsub)

def Fooling (n : Nat) (A S : Sig) : Prop :=
  ∃ v : Fin n → Pt, (∀ i, v i ∈ S) ∧ ∀ i j, i ≠ j → ((v i).1, (v j).2) ∉ A ∨ ((v j).1, (v i).2) ∉ A

lemma fooling_not_covered {k : Nat} {A S : Sig} (hf : Fooling (k + 1) A S)
    (rs : Fin k → Axis × Axis) (hsub : ∀ m, (rs m).1 ×ˢ (rs m).2 ⊆ A)
    (hcov : S ⊆ ⋃ m, (rs m).1 ×ˢ (rs m).2) : False := by
  obtain ⟨v, hv, hbad⟩ := hf
  have ex : ∀ i : Fin (k + 1), ∃ m : Fin k, v i ∈ (rs m).1 ×ˢ (rs m).2 := fun i => by
    have := hcov (hv i)
    simpa [Set.mem_iUnion] using this
  choose idx hidx using ex
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have hi := hidx i
  have hj := heq ▸ hidx j
  have h1 : ((v i).1, (v j).2) ∈ A := hsub (idx i) ⟨hi.1, hj.2⟩
  have h2 : ((v j).1, (v i).2) ∈ A := hsub (idx i) ⟨hj.1, hi.2⟩
  rcases hbad i j hij with h | h
  · exact h h1
  · exact h h2

lemma fooling_no_3 {A S : Sig} (hf : Fooling 4 A S) (a1 b1 a2 b2 a3 b3 : Axis)
    (s1 : a1 ×ˢ b1 ⊆ A) (s2 : a2 ×ˢ b2 ⊆ A) (s3 : a3 ×ˢ b3 ⊆ A)
    (hcov : S ⊆ (a1 ×ˢ b1) ∪ (a2 ×ˢ b2) ∪ (a3 ×ˢ b3)) : False := by
  let rs : Fin 3 → Axis × Axis := ![⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩]
  refine fooling_not_covered hf rs (fun m => by fin_cases m <;> assumption) (fun p hp => ?_)
  rcases hcov hp with (h | h) | h
  · exact Set.mem_iUnion.mpr ⟨0, h⟩
  · exact Set.mem_iUnion.mpr ⟨1, h⟩
  · exact Set.mem_iUnion.mpr ⟨2, h⟩

lemma fooling_no_4 {A S : Sig} (hf : Fooling 5 A S) (a1 b1 a2 b2 a3 b3 a4 b4 : Axis)
    (s1 : a1 ×ˢ b1 ⊆ A) (s2 : a2 ×ˢ b2 ⊆ A) (s3 : a3 ×ˢ b3 ⊆ A) (s4 : a4 ×ˢ b4 ⊆ A)
    (hcov : S ⊆ (a1 ×ˢ b1) ∪ (a2 ×ˢ b2) ∪ (a3 ×ˢ b3) ∪ (a4 ×ˢ b4)) : False := by
  let rs : Fin 4 → Axis × Axis := ![⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩]
  refine fooling_not_covered hf rs (fun m => by fin_cases m <;> assumption) (fun p hp => ?_)
  rcases hcov hp with ((h | h) | h) | h
  · exact Set.mem_iUnion.mpr ⟨0, h⟩
  · exact Set.mem_iUnion.mpr ⟨1, h⟩
  · exact Set.mem_iUnion.mpr ⟨2, h⟩
  · exact Set.mem_iUnion.mpr ⟨3, h⟩

def CubeShape5 (R : Fin 5 → Fin 5 → Prop) : Prop :=
  (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨
  (∃ c, ∀ x, R c x) ∨
  (∃ c, ∀ x, R x c) ∨
  (∃ a b c d e : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    ((R a b ∧ R c b ∧ R c d ∧ R e d) ∨ (R b a ∧ R b c ∧ R d c ∧ R d e)))

lemma fin5_cube_helper :
    ∀ m ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ),
      ∃ s1 s2 s3 s4 s5 : Finset (Fin 3),
        s1 ≠ s2 ∧ s1 ≠ s3 ∧ s1 ≠ s4 ∧ s1 ≠ s5 ∧ s2 ≠ s3 ∧ s2 ≠ s4 ∧ s2 ≠ s5 ∧ s3 ≠ s4 ∧ s3 ≠ s5 ∧ s4 ≠ s5 ∧
        s1 ≠ ∅ ∧ s1 ≠ Finset.univ ∧ s2 ≠ ∅ ∧ s2 ≠ Finset.univ ∧ s3 ≠ ∅ ∧ s3 ≠ Finset.univ ∧
        s4 ≠ ∅ ∧ s4 ≠ Finset.univ ∧ s5 ≠ ∅ ∧ s5 ≠ Finset.univ ∧
        s1 ≠ m ∧ s2 ≠ m ∧ s3 ≠ m ∧ s4 ≠ m ∧ s5 ≠ m ∧
        ((s1 ⊆ s2 ∧ s3 ⊆ s2 ∧ s3 ⊆ s4 ∧ s5 ⊆ s4) ∨ (s2 ⊆ s1 ∧ s2 ⊆ s3 ∧ s4 ⊆ s3 ∧ s4 ⊆ s5)) := by
  intro m hm
  rcases eq_or_ne m ({0} : Finset (Fin 3)) with rfl | h0
  · exact ⟨{0,1}, {1}, {1,2}, {2}, {0,2}, by decide⟩
  rcases eq_or_ne m ({1} : Finset (Fin 3)) with rfl | h1
  · exact ⟨{0,1}, {0}, {0,2}, {2}, {1,2}, by decide⟩
  rcases eq_or_ne m ({2} : Finset (Fin 3)) with rfl | h2
  · exact ⟨{0,2}, {0}, {0,1}, {1}, {1,2}, by decide⟩
  rcases eq_or_ne m ({0,1} : Finset (Fin 3)) with rfl | h01
  · exact ⟨{0}, {0,2}, {2}, {1,2}, {1}, by decide⟩
  rcases eq_or_ne m ({0,2} : Finset (Fin 3)) with rfl | h02
  · exact ⟨{0}, {0,1}, {1}, {1,2}, {2}, by decide⟩
  rcases eq_or_ne m ({1,2} : Finset (Fin 3)) with rfl | h12
  · exact ⟨{1}, {0,1}, {0}, {0,2}, {2}, by decide⟩
  exfalso
  have hmem : ∀ s : Finset (Fin 3), s ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ) →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0,1} ∨ s = {0,2} ∨ s = {1,2} := by decide
  rcases hmem m hm with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

lemma fin5_cube_triples (f : Fin 5 → Finset (Fin 3)) (hinj : Function.Injective f)
    (h0 : ∀ i, f i ≠ ∅) (h3 : ∀ i, f i ≠ Finset.univ) :
    ∃ a b c d e : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      ((f a ⊆ f b ∧ f c ⊆ f b ∧ f c ⊆ f d ∧ f e ⊆ f d) ∨
       (f b ⊆ f a ∧ f b ⊆ f c ∧ f d ⊆ f c ∧ f d ⊆ f e)) := by
  classical
  let good := (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s ≠ ∅ ∧ s ≠ Finset.univ)
  have hgood_card : good.card = 6 := by decide
  let img := Finset.univ.image f
  have himg_sub : img ⊆ good := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 i, h3 i⟩
  have himg_card : img.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hex_diff : (good \ img).card = 1 := by
    have := Finset.card_sdiff_of_subset himg_sub
    omega
  obtain ⟨miss, hmiss⟩ := Finset.card_eq_one.mp hex_diff
  have hmiss_mem : miss ∈ good \ img := hmiss ▸ Finset.mem_singleton_self miss
  have hgood_miss := (Finset.mem_sdiff.mp hmiss_mem).1
  have hsub_all : ∀ s ∈ good, s ≠ miss → ∃ i, f i = s := by
    intro s hs hne
    have : s ∈ img := by
      by_contra hn
      have : s ∈ good \ img := Finset.mem_sdiff.mpr ⟨hs, hn⟩
      rw [hmiss, Finset.mem_singleton] at this
      exact hne this
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  obtain ⟨s1, s2, s3, s4, s5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
      s10, s13, s20, s23, s30, s33, s40, s43, s50, s53, m1, m2, m3, m4, m5, hsub⟩ :=
    fin5_cube_helper miss hgood_miss
  have g1 : s1 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s10, s13⟩
  have g2 : s2 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s20, s23⟩
  have g3 : s3 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s30, s33⟩
  have g4 : s4 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s40, s43⟩
  have g5 : s5 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s50, s53⟩
  obtain ⟨a, ha⟩ := hsub_all s1 g1 m1
  obtain ⟨b, hb⟩ := hsub_all s2 g2 m2
  obtain ⟨c, hc⟩ := hsub_all s3 g3 m3
  obtain ⟨d, hd⟩ := hsub_all s4 g4 m4
  obtain ⟨e, he⟩ := hsub_all s5 g5 m5
  refine ⟨a, b, c, d, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact n12 (ha.symm.trans hb)
  · intro h; subst h; exact n13 (ha.symm.trans hc)
  · intro h; subst h; exact n14 (ha.symm.trans hd)
  · intro h; subst h; exact n15 (ha.symm.trans he)
  · intro h; subst h; exact n23 (hb.symm.trans hc)
  · intro h; subst h; exact n24 (hb.symm.trans hd)
  · intro h; subst h; exact n25 (hb.symm.trans he)
  · intro h; subst h; exact n34 (hc.symm.trans hd)
  · intro h; subst h; exact n35 (hc.symm.trans he)
  · intro h; subst h; exact n45 (hd.symm.trans he)
  · simpa only [ha, hb, hc, hd, he] using hsub

def NoAxisCode (R : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ S : Finset Axis, S.card ≤ 3 → ∃ i j, ¬ R i j ∧ ∀ a ∈ S, i ∈ a → j ∈ a

lemma noAxis_of_cube5 {R : Fin 5 → Fin 5 → Prop} (h : ¬ CubeShape5 R) : NoAxisCode R := by
  classical
  intro S low
  have hcard : Fintype.card ↥S ≤ Fintype.card (Fin 3) := by simpa using low
  obtain ⟨embed⟩ : Nonempty (↥S ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let code (i : Fin 5) : Finset (Fin 3) := (Finset.univ.filter (fun s : ↥S => i ∈ (s : Axis))).map embed
  by_contra! hno
  have hrel : ∀ i j, code i ⊆ code j → R i j := by
    intro i j hsub
    by_contra hnr
    obtain ⟨a, ha, hi, hj⟩ := hno i j hnr
    apply hj
    have hi' : (⟨a, ha⟩ : ↥S) ∈ Finset.univ.filter (fun s : ↥S => i ∈ (s : Axis)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hj' := hsub (Finset.mem_map_of_mem embed hi')
    obtain ⟨t, ht, eq⟩ := Finset.mem_map.mp hj'
    have he := embed.injective eq
    have hout : j ∈ (t : Axis) := (Finset.mem_filter.mp ht).2
    simpa only [he] using hout
  apply h
  by_cases hinj : Function.Injective code
  · by_cases h0 : ∃ c, code c = ∅
    · obtain ⟨c, hc⟩ := h0
      exact Or.inr (Or.inl ⟨c, fun x => hrel c x (by simp [hc])⟩)
    · by_cases h3 : ∃ c, code c = Finset.univ
      · obtain ⟨c, hc⟩ := h3
        exact Or.inr (Or.inr (Or.inl ⟨c, fun x => hrel x c (by simp [hc])⟩))
      · have h0' : ∀ i, code i ≠ ∅ := fun i hi => h0 ⟨i, hi⟩
        have h3' : ∀ i, code i ≠ Finset.univ := fun i hi => h3 ⟨i, hi⟩
        obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hor⟩ :=
          fin5_cube_triples code hinj h0' h3'
        refine Or.inr (Or.inr (Or.inr ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, ?_⟩))
        rcases hor with ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩
        · exact Or.inl ⟨hrel _ _ h1, hrel _ _ h2, hrel _ _ h3', hrel _ _ h4⟩
        · exact Or.inr ⟨hrel _ _ h1, hrel _ _ h2, hrel _ _ h3', hrel _ _ h4⟩
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, heq, hne⟩ := hinj
    exact Or.inl ⟨i, j, hne, hrel i j (by rw [heq]), hrel j i (by rw [heq])⟩

end P69733

namespace BoolCheck

def full25 : Nat := (1 <<< 25) - 1

def rowCylM (m : Nat) : Nat :=
  (List.range 5).foldl (fun acc r => if Nat.testBit m r then acc ||| (31 <<< (5 * r)) else acc) 0

def colCylM (m : Nat) : Nat :=
  (List.range 5).foldl (fun acc r => acc ||| ((m &&& 31) <<< (5 * r))) 0

def rectM (r c : Nat) : Nat := rowCylM r &&& colCylM c

def rowsOfM (mask : Nat) : Nat :=
  (List.range 5).foldl (fun acc r => if (mask &&& (31 <<< (5 * r))) != 0 then acc ||| (1 <<< r) else acc) 0

def colsOfM (mask : Nat) : Nat :=
  (List.range 5).foldl (fun acc c => if (mask &&& colCylM (1 <<< c)) != 0 then acc ||| (1 <<< c) else acc) 0

def isSubM (a b : Nat) : Bool := (a &&& (full25 ^^^ b)) == 0

def onlyLineB (A L : Nat) : Bool :=
  (List.range 32).all (fun m => (!isSubM (rowCylM m) A || isSubM (rowCylM m) L) && (!isSubM (colCylM m) A || isSubM (colCylM m) L))

def foolingB (A S : Nat) (pts : List (Nat × Nat)) : Bool :=
  let n := pts.length
  (pts.all (fun (r, c) => Nat.testBit S (5 * r + c))) &&
  ((List.range n).all (fun i =>
    (List.range n).all (fun j =>
      if i == j then true else
        let (r1, c1) := pts[i]!
        let (r2, c2) := pts[j]!
        !Nat.testBit A (5 * r1 + c2) || !Nat.testBit A (5 * r2 + c1))))

def pleM (T M : Nat) (isRow : Bool) (i j : Nat) : Bool :=
  (List.range 5).all (fun z =>
    let p1 := if isRow then 5 * i + z else 5 * z + i
    let p2 := if isRow then 5 * j + z else 5 * z + j
    if Nat.testBit T p1 && !Nat.testBit M p1 then Nat.testBit T p2 else true)

def noCube5B (T M : Nat) (isRow : Bool) : Bool :=
  let r5 := List.range 5
  !(r5.any (fun i => r5.any (fun j => i != j && pleM T M isRow i j && pleM T M isRow j i))) &&
  !(r5.any (fun c => r5.all (fun x => pleM T M isRow c x))) &&
  !(r5.any (fun c => r5.all (fun x => pleM T M isRow x c))) &&
  !(r5.any (fun a => r5.any (fun b => a != b && r5.any (fun c => a != c && b != c &&
      r5.any (fun d => a != d && b != d && c != d && r5.any (fun e => a != e && b != e && c != e && d != e &&
        ((pleM T M isRow a b && pleM T M isRow c b && pleM T M isRow c d && pleM T M isRow e d) ||
         (pleM T M isRow b a && pleM T M isRow b c && pleM T M isRow d c && pleM T M isRow d e))))))))

def computeMaxRects (AnotL : Nat) : List (Nat × Nat × Nat) :=
  let raw := (List.range 32).flatMap (fun rm =>
    if rm == 0 then [] else
    (List.range 32).filterMap (fun cm =>
      if cm == 0 then none else
      let x := rectM rm cm
      if x != 0 && isSubM x AnotL then some (rm, cm, x) else none))
  raw.filter (fun (rm, cm, x) =>
    !(raw.any (fun (rm2, cm2, x2) =>
      if x == x2 then (rm < rm2 || (rm == rm2 && cm < cm2))
      else isSubM x x2)))

def test3FormTuple (req A L : Nat) (m1 m2 m3 : Nat × Nat × Nat) (restMask : Nat) : Bool :=
  let rem := req &&& (full25 ^^^ restMask)
  let rowHit := (List.range 32).any (fun r1 =>
    r1 != 0 && (r1 &&& (31 ^^^ (m1.1 &&& m3.1))) == 0 &&
    (List.range 32).any (fun r2 =>
      r2 != 0 && (r2 &&& (31 ^^^ m2.1)) == 0 && (r1 &&& r2) == 0 &&
      (List.range 32).any (fun c1 =>
        c1 != 0 && (c1 &&& (31 ^^^ m1.2.1)) == 0 &&
        (List.range 32).any (fun c2 =>
          c2 != 0 && (c2 &&& (31 ^^^ m2.2.1)) == 0 &&
          let x1 := rectM r1 c1
          let x2 := rectM r2 c2
          let x3max := rectM m3.1 (c1 &&& c2 &&& m3.2.1)
          if !isSubM rem (x1 ||| x2 ||| x3max ||| L) then false
          else
            let r3min := r1 ||| rowsOfM (rem &&& (full25 ^^^ (x1 ||| x2 ||| L)))
            isSubM (rectM r3min (c1 &&& c2)) A))))
  let colHit := (List.range 32).any (fun c1 =>
    c1 != 0 && (c1 &&& (31 ^^^ (m1.2.1 &&& m3.2.1))) == 0 &&
    (List.range 32).any (fun c2 =>
      c2 != 0 && (c2 &&& (31 ^^^ m2.2.1)) == 0 && (c1 &&& c2) == 0 &&
      (List.range 32).any (fun r1 =>
        r1 != 0 && (r1 &&& (31 ^^^ m1.1)) == 0 &&
        (List.range 32).any (fun r2 =>
          r2 != 0 && (r2 &&& (31 ^^^ m2.1)) == 0 &&
          let x1 := rectM r1 c1
          let x2 := rectM r2 c2
          let x3max := rectM (r1 &&& r2 &&& m3.1) m3.2.1
          if !isSubM rem (x1 ||| x2 ||| x3max ||| L) then false
          else
            let c3min := c1 ||| colsOfM (rem &&& (full25 ^^^ (x1 ||| x2 ||| L)))
            isSubM (rectM (r1 &&& r2) c3min) A))))
  rowHit || colHit

def perms3 (xs : List (Nat × Nat × Nat)) : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat) × Nat) :=
  let n := xs.length
  (List.range n).flatMap (fun i =>
    (List.range n).flatMap (fun j =>
      if i == j then [] else
      (List.range n).filterMap (fun k =>
        if k == i || k == j then none else
        let rest := (List.range n).foldl (fun acc t =>
          if t == i || t == j || t == k then acc else acc ||| xs[t]!.2.2) 0
        some (xs[i]!, xs[j]!, xs[k]!, rest))))

def covers4 (mx : List (Nat × Nat × Nat)) (req : Nat) : List (List (Nat × Nat × Nat)) :=
  let n := mx.length
  (List.range n).flatMap (fun i =>
    let a := mx[i]!
    (List.range n).flatMap (fun j =>
      if j ≤ i then [] else
      let b := mx[j]!
      (List.range n).flatMap (fun k =>
        if k ≤ j then [] else
        let c := mx[k]!
        (List.range n).filterMap (fun l =>
          if l ≤ k then none else
          let d := mx[l]!
          if isSubM req (a.2.2 ||| b.2.2 ||| c.2.2 ||| d.2.2) then some [a, b, c, d] else none))))

def covers5 (mx : List (Nat × Nat × Nat)) (req : Nat) : List (List (Nat × Nat × Nat)) :=
  let n := mx.length
  (List.range n).flatMap (fun i =>
    let a := mx[i]!
    (List.range n).flatMap (fun j =>
      if j ≤ i then [] else
      let b := mx[j]!
      (List.range n).flatMap (fun k =>
        if k ≤ j then [] else
        let c := mx[k]!
        (List.range n).flatMap (fun l =>
          if l ≤ k then [] else
          let d := mx[l]!
          (List.range n).filterMap (fun m =>
            if m ≤ l then none else
            let e := mx[m]!
            if isSubM req (a.2.2 ||| b.2.2 ||| c.2.2 ||| d.2.2 ||| e.2.2) then some [a, b, c, d, e] else none)))))

def noThreeForm4B (req A L : Nat) : Bool :=
  let mx := computeMaxRects (A &&& (full25 ^^^ L))
  !(covers4 mx req).any (fun cov =>
    (perms3 cov).any (fun (m1, m2, m3, rest) => test3FormTuple req A L m1 m2 m3 rest))

def noThreeForm5B (req A L : Nat) : Bool :=
  let mx := computeMaxRects (A &&& (full25 ^^^ L))
  !(covers5 mx req).any (fun cov =>
    (perms3 cov).any (fun (m1, m2, m3, rest) => test3FormTuple req A L m1 m2 m3 rest))


def allRectsInMaxB (A L : Nat) : Bool :=
  let mx := computeMaxRects (A &&& (full25 ^^^ L))
  (List.range 32).all (fun r =>
    if r == 0 then true else
    (List.range 32).all (fun c =>
      if c == 0 then true else
      let x := rectM r c
      if isSubM x (A &&& (full25 ^^^ L)) && x != 0 then
        mx.any (fun m => ((r &&& (31 ^^^ m.1)) == 0) && ((c &&& (31 ^^^ m.2.1)) == 0))
      else true))
end BoolCheck
namespace P69733

section Bridge

lemma full25_bit : ∀ k : Fin 25, Nat.testBit BoolCheck.full25 k.val = true := by decide

lemma testBit_lt25 {a k : Nat} (ha : a ≤ BoolCheck.full25) (hk : 25 ≤ k) :
    Nat.testBit a k = false := by
  have hlt : a < 2 ^ 25 := by
    have : BoolCheck.full25 < 2 ^ 25 := by decide
    omega
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))

def setBits (m : Nat) : Axis := {i : Fin 5 | Nat.testBit m i.val = true}
def sigOfMask (m : Nat) : Sig := {p : Pt | Nat.testBit m (5 * p.1.val + p.2.val) = true}

lemma bitsOfAxis (a : Axis) : ∃ m : Fin 32, a = setBits m.val := by
  classical
  have enum : ∀ f : Fin 5 → Bool, ∃ m : Fin 32, ∀ i : Fin 5, f i = Nat.testBit m.val i.val := by
    decide
  obtain ⟨m, hm⟩ := enum (fun i => decide (i ∈ a))
  refine ⟨m, Set.ext fun i => ?_⟩
  simp [setBits, ← hm i]

lemma rowCylM_bit : ∀ m : Fin 32, ∀ r c : Fin 5,
    Nat.testBit m.val r.val = Nat.testBit (BoolCheck.rowCylM m.val) (5 * r.val + c.val) := by decide +kernel

lemma colCylM_bit : ∀ m : Fin 32, ∀ r c : Fin 5,
    Nat.testBit m.val c.val = Nat.testBit (BoolCheck.colCylM m.val) (5 * r.val + c.val) := by decide +kernel

lemma rectM_bit : ∀ r c : Fin 32, ∀ i j : Fin 5,
    (Nat.testBit r.val i.val && Nat.testBit c.val j.val) =
      Nat.testBit (BoolCheck.rectM r.val c.val) (5 * i.val + j.val) := by decide +kernel

lemma rowCylM_eq (m : Fin 32) : {p : Pt | p.1 ∈ setBits m.val} = sigOfMask (BoolCheck.rowCylM m.val) := by
  ext ⟨r, c⟩
  simp [setBits, sigOfMask, rowCylM_bit m r c]

lemma colCylM_eq (m : Fin 32) : {p : Pt | p.2 ∈ setBits m.val} = sigOfMask (BoolCheck.colCylM m.val) := by
  ext ⟨r, c⟩
  simp [setBits, sigOfMask, colCylM_bit m r c]

lemma rectM_eq (r c : Fin 32) : setBits r.val ×ˢ setBits c.val = sigOfMask (BoolCheck.rectM r.val c.val) := by
  ext ⟨i, j⟩
  simp [setBits, sigOfMask, ← rectM_bit r c i j]

lemma sigOfMask_sub {a b : Nat} (h : BoolCheck.isSubM a b = true) : sigOfMask a ⊆ sigOfMask b := by
  intro p hp
  have hk : 5 * p.1.val + p.2.val < 25 := by omega
  have hfull : Nat.testBit BoolCheck.full25 (5 * p.1.val + p.2.val) = true :=
    full25_bit ⟨5 * p.1.val + p.2.val, hk⟩
  have h0 : a &&& (BoolCheck.full25 ^^^ b) = 0 := by
    simpa [BoolCheck.isSubM] using h
  have hbit : Nat.testBit (a &&& (BoolCheck.full25 ^^^ b)) (5 * p.1.val + p.2.val) = false := by
    simp [h0]
  rw [Nat.testBit_and, hp, Bool.true_and, Nat.testBit_xor, hfull, Bool.true_xor] at hbit
  simpa [sigOfMask] using hbit

lemma sigOfMask_sub_iff {a b : Nat} (ha : a ≤ BoolCheck.full25) :
    sigOfMask a ⊆ sigOfMask b ↔ BoolCheck.isSubM a b = true := by
  constructor
  · intro hsub
    simp only [BoolCheck.isSubM, beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 25
    · have hk5 : k % 5 < 5 := Nat.mod_lt k (by omega)
      have hk1 : k / 5 < 5 := by omega
      let p : Pt := (⟨k / 5, hk1⟩, ⟨k % 5, hk5⟩)
      have hpeq : 5 * p.1.val + p.2.val = k := by simp [p]; omega
      by_cases hka : Nat.testBit a k = true
      · have hkb : Nat.testBit b k = true := by
          have hp : p ∈ sigOfMask a := by simpa [sigOfMask, hpeq] using hka
          simpa [sigOfMask, hpeq] using hsub hp
        have hfull : Nat.testBit BoolCheck.full25 k = true := full25_bit ⟨k, hk⟩
        simp [Nat.testBit_xor, hfull, hkb]
      · have hka' : Nat.testBit a k = false := Bool.eq_false_iff.mpr hka
        simp [hka']
    · have hk25 : 25 ≤ k := by omega
      simp [testBit_lt25 ha hk25]
  · exact sigOfMask_sub

lemma rowCylM_le : ∀ m : Fin 32, BoolCheck.rowCylM m.val ≤ BoolCheck.full25 := by decide
lemma colCylM_le : ∀ m : Fin 32, BoolCheck.colCylM m.val ≤ BoolCheck.full25 := by decide
lemma rectM_le : ∀ r c : Fin 32, BoolCheck.rectM r.val c.val ≤ BoolCheck.full25 := by decide

lemma onlyLine_of_B {A L : Nat} (h : BoolCheck.onlyLineB A L = true) :
    OnlyLine (sigOfMask A) (sigOfMask L) := by
  simp only [BoolCheck.onlyLineB, List.all_eq_true, List.mem_range] at h
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨m, rfl⟩ := bitsOfAxis a
    rw [rowCylM_eq m] at ha ⊢
    have hsubA : BoolCheck.isSubM (BoolCheck.rowCylM m.val) A = true :=
      (sigOfMask_sub_iff (rowCylM_le m)).mp ha
    have hm := h m.val m.isLt
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
    have hsubL : BoolCheck.isSubM (BoolCheck.rowCylM m.val) L = true := by
      rcases hm.1 with h1 | h1
      · simp [h1] at hsubA
      · exact h1
    exact sigOfMask_sub hsubL
  · obtain ⟨m, rfl⟩ := bitsOfAxis a
    rw [colCylM_eq m] at ha ⊢
    have hsubA : BoolCheck.isSubM (BoolCheck.colCylM m.val) A = true :=
      (sigOfMask_sub_iff (colCylM_le m)).mp ha
    have hm := h m.val m.isLt
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
    have hsubL : BoolCheck.isSubM (BoolCheck.colCylM m.val) L = true := by
      rcases hm.2 with h1 | h1
      · simp [h1] at hsubA
      · exact h1
    exact sigOfMask_sub hsubL

lemma sigOfMask_diff {A B : Nat} : sigOfMask A \ sigOfMask B = sigOfMask (A &&& (BoolCheck.full25 ^^^ B)) := by
  ext p
  have hk : 5 * p.1.val + p.2.val < 25 := by omega
  have hfull : Nat.testBit BoolCheck.full25 (5 * p.1.val + p.2.val) = true := full25_bit ⟨_, hk⟩
  simp [sigOfMask, Nat.testBit_and, Nat.testBit_xor, hfull]

lemma sigOfMask_union {A B : Nat} : sigOfMask A ∪ sigOfMask B = sigOfMask (A ||| B) := by
  ext p; simp [sigOfMask, Nat.testBit_or]

lemma sigOfMask_inter {A B : Nat} : sigOfMask A ∩ sigOfMask B = sigOfMask (A &&& B) := by
  ext p; simp [sigOfMask, Nat.testBit_and]

lemma sigOfMask_zero : sigOfMask 0 = ∅ := by
  ext p; simp [sigOfMask]

lemma fooling_of_B {A S : Nat} {n : Nat} {pts : List (Nat × Nat)}
    (hlen : pts.length = n)
    (hbound : pts.all (fun p => decide (p.1 < 5) && decide (p.2 < 5)) = true)
    (h : BoolCheck.foolingB A S pts = true) : Fooling n (sigOfMask A) (sigOfMask S) := by
  simp only [BoolCheck.foolingB, hlen, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbound
  have hpt : ∀ i : Fin n, pts[i.val]'(hlen ▸ i.isLt) ∈ pts := fun i => List.getElem_mem (hlen ▸ i.isLt)
  let v : Fin n → Pt := fun i =>
    (⟨(pts[i.val]'(hlen ▸ i.isLt)).1, (hbound _ (hpt i)).1⟩,
     ⟨(pts[i.val]'(hlen ▸ i.isLt)).2, (hbound _ (hpt i)).2⟩)
  refine ⟨v, fun i => ?_, fun i j hij => ?_⟩
  · exact h.1 _ (hpt i)
  · have hij' := h.2 i.val i.isLt j.val j.isLt
    have hne : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hij'
    have hgi : pts[i.val]! = pts[i.val]'(hlen ▸ i.isLt) := getElem!_pos pts i.val (hlen ▸ i.isLt)
    have hgj : pts[j.val]! = pts[j.val]'(hlen ▸ j.isLt) := getElem!_pos pts j.val (hlen ▸ j.isLt)
    rw [hgi, hgj] at hij'
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hij'
    rcases hij' with h1 | h1
    · exact Or.inl (by simp [sigOfMask, v, h1])
    · exact Or.inr (by simp [sigOfMask, v, h1])

def axisCell (row : Bool) (i z : Fin 5) : Pt := if row then (i, z) else (z, i)

noncomputable def Formula.signals (row : Bool) : Formula → Finset Axis
  | .row a => if row then {a} else ∅
  | .col a => if row then ∅ else {a}
  | .join _ l r => by classical exact l.signals row ∪ r.signals row

def Formula.axisCount (row : Bool) (f : Formula) : Nat := if row then f.rowCount else f.colCount

lemma Formula.signals_card (row : Bool) (f : Formula) : (f.signals row).card ≤ f.axisCount row := by
  classical
  induction f with
  | row a => cases row <;> simp [signals, axisCount, rowCount, colCount]
  | col a => cases row <;> simp [signals, axisCount, rowCount, colCount]
  | join op l r il ir =>
    have h := Finset.card_union_le (l.signals row) (r.signals row)
    have sum : (join op l r).axisCount row = l.axisCount row + r.axisCount row := by
      cases row <;> rfl
    change (l.signals row ∪ r.signals row).card ≤ _
    omega

lemma Formula.axis_mono (row : Bool) (f : Formula) {i j z : Fin 5}
    (h : ∀ a ∈ f.signals row, i ∈ a → j ∈ a) :
    axisCell row i z ∈ f.eval → axisCell row j z ∈ f.eval := by
  classical
  induction f with
  | row a => cases row <;> simp_all [axisCell, signals, eval]
  | col a => cases row <;> simp_all [axisCell, signals, eval]
  | join op l r il ir =>
    have hl := il (fun a ha => h a (Finset.mem_union_left _ ha))
    have hr := ir (fun a ha => h a (Finset.mem_union_right _ ha))
    cases op
    · exact Or.imp hl hr
    · exact fun hh => ⟨hl hh.1, hr hh.2⟩

def PartialLE (row : Bool) (T M : Sig) (i j : Fin 5) : Prop :=
  ∀ z, axisCell row i z ∈ T → axisCell row i z ∉ M → axisCell row j z ∈ T

lemma needs_four (row : Bool) {T M : Sig} (f : Formula) (sub : f.eval ⊆ T)
    (forced : ∀ p ∈ T, p ∉ M → p ∈ f.eval) (bad : NoAxisCode (PartialLE row T M)) :
    4 ≤ f.axisCount row := by
  by_contra! low
  obtain ⟨i, j, hij, cmp⟩ := bad (f.signals row) (by have := f.signals_card row; omega)
  apply hij
  intro z hz hM
  exact sub (f.axis_mono row cmp (forced _ hz hM))

lemma ple_iff_pleM (isRow : Bool) (T M : Nat) (i j : Fin 5) :
    PartialLE isRow (sigOfMask T) (sigOfMask M) i j ↔ BoolCheck.pleM T M isRow i.val j.val = true := by
  simp only [PartialLE, BoolCheck.pleM, List.all_eq_true, List.mem_range, sigOfMask, axisCell]
  constructor
  · intro h z hz
    have h1 := h ⟨z, hz⟩
    cases isRow <;> simp_all
  · intro h z hz hM
    have h1 := h z.val z.isLt
    cases isRow <;> simp_all

lemma noCube5_of_B {T M : Nat} {isRow : Bool} (h : BoolCheck.noCube5B T M isRow = true) :
    ¬ CubeShape5 (PartialLE isRow (sigOfMask T) (sigOfMask M)) := by
  have heq : ∀ i j : Fin 5, PartialLE isRow (sigOfMask T) (sigOfMask M) i j ↔
      BoolCheck.pleM T M isRow i.val j.val = true := ple_iff_pleM isRow T M
  simp only [BoolCheck.noCube5B, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  intro hc
  rcases hc with ⟨i, j, hij, h1, h2⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hor⟩
  · apply h.1.1.1 i.val i.isLt
    exact ⟨j.val, j.isLt, ⟨by simp [Fin.val_ne_of_ne hij], (heq i j).mp h1⟩, (heq j i).mp h2⟩
  · apply h.1.1.2 c.val c.isLt
    intro x hx
    exact (heq c ⟨x, hx⟩).mp (hc ⟨x, hx⟩)
  · apply h.1.2 c.val c.isLt
    intro x hx
    exact (heq ⟨x, hx⟩ c).mp (hc ⟨x, hx⟩)
  · have fne : ∀ x y : Fin 5, x ≠ y → (x.val != y.val) = true := fun x y hxy => by
      simp [Fin.val_ne_of_ne hxy]
    apply h.2 a.val a.isLt
    refine ⟨b.val, b.isLt, fne _ _ hab, c.val, c.isLt, ⟨fne _ _ hac, fne _ _ hbc⟩,
      d.val, d.isLt, ⟨⟨fne _ _ had, fne _ _ hbd⟩, fne _ _ hcd⟩,
      e.val, e.isLt, ⟨⟨⟨fne _ _ hae, fne _ _ hbe⟩, fne _ _ hce⟩, fne _ _ hde⟩, ?_⟩
    rcases hor with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; exact ⟨⟨⟨(heq _ _).mp h1, (heq _ _).mp h2⟩, (heq _ _).mp h3⟩, (heq _ _).mp h4⟩
    · right; exact ⟨⟨⟨(heq _ _).mp h1, (heq _ _).mp h2⟩, (heq _ _).mp h3⟩, (heq _ _).mp h4⟩

lemma noAxis_of_B {T M : Nat} {isRow : Bool} (h : BoolCheck.noCube5B T M isRow = true) :
    NoAxisCode (PartialLE isRow (sigOfMask T) (sigOfMask M)) :=
  noAxis_of_cube5 (noCube5_of_B h)

end Bridge

section EndFormula9

lemma setBits_sub_of_mask {a b : Nat} (h : (a &&& (31 ^^^ b)) = 0) :
    setBits a ⊆ setBits b := by
  intro i hi
  have h31 : ∀ k : Fin 5, Nat.testBit 31 k.val = true := by decide
  have hbit : Nat.testBit (a &&& (31 ^^^ b)) i.val = false := by simp [h]
  rw [Nat.testBit_and, hi, Bool.true_and, Nat.testBit_xor, h31 i, Bool.true_xor] at hbit
  simpa [setBits] using hbit

lemma setBits_inter {a b : Nat} : setBits a ∩ setBits b = setBits (a &&& b) := by
  ext i; simp [setBits, Nat.testBit_and]

lemma setBits_union {a b : Nat} : setBits a ∪ setBits b = setBits (a ||| b) := by
  ext i; simp [setBits, Nat.testBit_or]

lemma row_not_sub_col {a b : Axis} (ha : a ≠ Set.univ) (h : {p : Pt | p.2 ∈ b} ⊆ {p : Pt | p.1 ∈ a}) :
    b = ∅ := by
  have hnot : ∃ i : Fin 5, i ∉ a := by
    by_contra hc; push Not at hc
    exact ha (Set.eq_univ_iff_forall.mpr hc)
  obtain ⟨i, hi⟩ := hnot
  ext j; exact ⟨fun hj => (hi (h (show (i, j) ∈ {p : Pt | p.2 ∈ b} from hj))).elim, False.elim⟩

lemma col_not_sub_row {a b : Axis} (hb : b ≠ Set.univ) (h : {p : Pt | p.1 ∈ a} ⊆ {p : Pt | p.2 ∈ b}) :
    a = ∅ := by
  have hnot : ∃ j : Fin 5, j ∉ b := by
    by_contra hc; push Not at hc
    exact hb (Set.eq_univ_iff_forall.mpr hc)
  obtain ⟨j, hj⟩ := hnot
  ext i; exact ⟨fun hi => (hj (h (show (i, j) ∈ {p : Pt | p.1 ∈ a} from hi))).elim, False.elim⟩

lemma setBits_ne_univ {m : Nat} (hm : m < 31) : setBits m ≠ Set.univ := by
  intro heq
  have hall : ∀ i : Fin 5, Nat.testBit m i.val = true := fun i => by
    have : i ∈ setBits m := heq ▸ Set.mem_univ i
    exact this
  have h31 : ∀ k : Fin 31, ¬ (∀ i : Fin 5, Nat.testBit k.val i.val = true) := by decide
  exact h31 ⟨m, hm⟩ hall

lemma testBit_lt32 {a : Fin 32} {k : Nat} (hk : 5 ≤ k) : Nat.testBit a.val k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show a.val < 2 ^ 5 from a.isLt) (Nat.pow_le_pow_right (by omega) hk))

lemma check_sub32 (a b : Fin 32) (hab : setBits a.val ⊆ setBits b.val) : a.val &&& (31 ^^^ b.val) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 5
  · have h31 : Nat.testBit 31 k = true := by
      have : ∀ t : Fin 5, Nat.testBit 31 t.val = true := by decide
      exact this ⟨k, hk⟩
    by_cases hka : Nat.testBit a.val k = true
    · have hkb : Nat.testBit b.val k = true := hab (show ⟨k, hk⟩ ∈ setBits a.val from hka)
      simp [Nat.testBit_xor, h31, hkb]
    · simp [Bool.eq_false_iff.mpr hka]
  · simp [testBit_lt32 (by omega : 5 ≤ k)]

lemma check_disj32 (a b : Fin 32) (hab : setBits a.val ∩ setBits b.val = ∅) : a.val &&& b.val = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 5
  · by_cases hka : Nat.testBit a.val k = true
    · have : ⟨k, hk⟩ ∉ setBits b.val := fun hb => by
        have hmem : (⟨k, hk⟩ : Fin 5) ∈ setBits a.val ∩ setBits b.val := ⟨hka, hb⟩
        rw [hab] at hmem; exact hmem
      have hkb : Nat.testBit b.val k = false := Bool.eq_false_iff.mpr this
      simp [hka, hkb]
    · simp [Bool.eq_false_iff.mpr hka]
  · simp [testBit_lt32 (by omega : 5 ≤ k)]

lemma and_lt32 (x y : Fin 32) : x.val &&& y.val < 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_left x.isLt

lemma threeForm_mk {A L : Nat} {S : Sig} (r1' c1' r2' c2' r3' c3' : Axis)
    (q1 : r1' ×ˢ c1' ⊆ sigOfMask A \ sigOfMask L)
    (q2 : r2' ×ˢ c2' ⊆ sigOfMask A \ sigOfMask L)
    (q3 : r3' ×ˢ c3' ⊆ sigOfMask A \ sigOfMask L)
    (qcov : S \ sigOfMask L ⊆ (r1' ×ˢ c1') ∪ (r2' ×ˢ c2') ∪ (r3' ×ˢ c3'))
    (qor : (r1' ⊆ r3' ∧ r1' ∩ r2' = ∅ ∧ r3' ×ˢ (c1' ∩ c2') ⊆ sigOfMask A ∧ c3' ⊆ c1' ∩ c2') ∨
           (c1' ⊆ c3' ∧ c1' ∩ c2' = ∅ ∧ (r1' ∩ r2') ×ˢ c3' ⊆ sigOfMask A ∧ r3' ⊆ r1' ∩ r2')) :
    ∃ r1 c1 r2 c2 r3 c3 : Fin 32,
      BoolCheck.isSubM (BoolCheck.rectM r1.val c1.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      BoolCheck.isSubM (BoolCheck.rectM r2.val c2.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      BoolCheck.isSubM (BoolCheck.rectM r3.val c3.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      S \ sigOfMask L ⊆ sigOfMask (BoolCheck.rectM r1.val c1.val) ∪
        sigOfMask (BoolCheck.rectM r2.val c2.val) ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∧
      (((r1.val &&& r2.val = 0) ∧ (r1.val &&& (31 ^^^ r3.val) = 0) ∧
        (c3.val &&& (31 ^^^ (c1.val &&& c2.val)) = 0) ∧
        BoolCheck.isSubM (BoolCheck.rectM r3.val (c1.val &&& c2.val)) A = true) ∨
       ((c1.val &&& c2.val = 0) ∧ (c1.val &&& (31 ^^^ c3.val) = 0) ∧
        (r3.val &&& (31 ^^^ (r1.val &&& r2.val)) = 0) ∧
        BoolCheck.isSubM (BoolCheck.rectM (r1.val &&& r2.val) c3.val) A = true)) := by
  obtain ⟨mr1, hmr1⟩ := bitsOfAxis r1'; obtain ⟨mc1, hmc1⟩ := bitsOfAxis c1'
  obtain ⟨mr2, hmr2⟩ := bitsOfAxis r2'; obtain ⟨mc2, hmc2⟩ := bitsOfAxis c2'
  obtain ⟨mr3, hmr3⟩ := bitsOfAxis r3'; obtain ⟨mc3, hmc3⟩ := bitsOfAxis c3'
  have to_sub : ∀ {a b : Axis} {ma mb : Fin 32}, a = setBits ma.val → b = setBits mb.val →
      a ×ˢ b ⊆ sigOfMask A \ sigOfMask L →
      BoolCheck.isSubM (BoolCheck.rectM ma.val mb.val) (A &&& (BoolCheck.full25 ^^^ L)) = true := by
    intro a b ma mb ha hb hq
    rw [← sigOfMask_sub_iff (rectM_le ma mb), ← rectM_eq ma mb, ← ha, ← hb, ← sigOfMask_diff]
    exact hq
  refine ⟨mr1, mc1, mr2, mc2, mr3, mc3, to_sub hmr1 hmc1 q1, to_sub hmr2 hmc2 q2, to_sub hmr3 hmc3 q3, ?_, ?_⟩
  · intro p hp
    rcases qcov hp with (h | h) | h
    · left; left; rw [← rectM_eq, ← hmr1, ← hmc1]; exact h
    · left; right; rw [← rectM_eq, ← hmr2, ← hmc2]; exact h
    · right; rw [← rectM_eq, ← hmr3, ← hmc3]; exact h
  · rcases qor with ⟨hr13, hr12, hr3c, hc3⟩ | ⟨hc13, hc12, hr12c, hr3⟩
    · left
      refine ⟨check_disj32 mr1 mr2 (by rwa [← hmr1, ← hmr2]), check_sub32 mr1 mr3 (by rwa [← hmr1, ← hmr3]), ?_, ?_⟩
      · have : setBits mc3.val ⊆ setBits (mc1.val &&& mc2.val) := by
          rw [← setBits_inter, ← hmc1, ← hmc2, ← hmc3]; exact hc3
        exact check_sub32 mc3 ⟨mc1.val &&& mc2.val, and_lt32 mc1 mc2⟩ this
      · rw [← sigOfMask_sub_iff (rectM_le mr3 ⟨mc1.val &&& mc2.val, and_lt32 mc1 mc2⟩)]
        rw [← rectM_eq mr3 ⟨mc1.val &&& mc2.val, and_lt32 mc1 mc2⟩]
        change setBits mr3.val ×ˢ setBits (mc1.val &&& mc2.val) ⊆ sigOfMask A
        rw [← setBits_inter, ← hmr3, ← hmc1, ← hmc2]; exact hr3c
    · right
      refine ⟨check_disj32 mc1 mc2 (by rwa [← hmc1, ← hmc2]), check_sub32 mc1 mc3 (by rwa [← hmc1, ← hmc3]), ?_, ?_⟩
      · have : setBits mr3.val ⊆ setBits (mr1.val &&& mr2.val) := by
          rw [← setBits_inter, ← hmr1, ← hmr2, ← hmr3]; exact hr3
        exact check_sub32 mr3 ⟨mr1.val &&& mr2.val, and_lt32 mr1 mr2⟩ this
      · rw [← sigOfMask_sub_iff (rectM_le ⟨mr1.val &&& mr2.val, and_lt32 mr1 mr2⟩ mc3)]
        rw [← rectM_eq ⟨mr1.val &&& mr2.val, and_lt32 mr1 mr2⟩ mc3]
        change setBits (mr1.val &&& mr2.val) ×ˢ setBits mc3.val ⊆ sigOfMask A
        rw [← setBits_inter, ← hmr1, ← hmr2, ← hmc3]; exact hr12c

lemma threeForm_split {A L : Nat} {S : Sig}
    (hL : L = 0 ∨ (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL))
    (htf : ThreeForm (sigOfMask A) (sigOfMask L) S) :
    ∃ r1 c1 r2 c2 r3 c3 : Fin 32,
      BoolCheck.isSubM (BoolCheck.rectM r1.val c1.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      BoolCheck.isSubM (BoolCheck.rectM r2.val c2.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      BoolCheck.isSubM (BoolCheck.rectM r3.val c3.val) (A &&& (BoolCheck.full25 ^^^ L)) = true ∧
      S \ sigOfMask L ⊆ sigOfMask (BoolCheck.rectM r1.val c1.val) ∪
        sigOfMask (BoolCheck.rectM r2.val c2.val) ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∧
      (((r1.val &&& r2.val = 0) ∧ (r1.val &&& (31 ^^^ r3.val) = 0) ∧
        (c3.val &&& (31 ^^^ (c1.val &&& c2.val)) = 0) ∧
        BoolCheck.isSubM (BoolCheck.rectM r3.val (c1.val &&& c2.val)) A = true) ∨
       ((c1.val &&& c2.val = 0) ∧ (c1.val &&& (31 ^^^ c3.val) = 0) ∧
        (r3.val &&& (31 ^^^ (r1.val &&& r2.val)) = 0) ∧
        BoolCheck.isSubM (BoolCheck.rectM (r1.val &&& r2.val) c3.val) A = true)) := by
  obtain ⟨r1, c1, r2, c2, r3, c3, s1, s2, s3, hcov, hor⟩ := htf
  rcases hL with rfl | ⟨rL, hrL, rfl⟩ | ⟨cL, hcL, rfl⟩
  · refine threeForm_mk r1 c1 r2 c2 r3 c3 ?_ ?_ ?_ hcov ?_
    · rw [sigOfMask_zero, Set.sdiff_empty]; exact s1
    · rw [sigOfMask_zero, Set.sdiff_empty]; exact s2
    · rw [sigOfMask_zero, Set.sdiff_empty]; exact s3
    · rcases hor with ⟨hr13, hr12L, hr3c, hc3⟩ | ⟨hc13, hc12L, hr12c, hr3⟩
      · left; refine ⟨hr13, ?_, hr3c, hc3⟩
        ext i; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hm := hr12L (show (i, 0) ∈ {p : Pt | p.1 ∈ r1 ∩ r2} from ⟨h1, h2⟩)
        rw [sigOfMask_zero] at hm; exact hm
      · right; refine ⟨hc13, ?_, hr12c, hr3⟩
        ext j; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hm := hc12L (show (0, j) ∈ {p : Pt | p.2 ∈ c1 ∩ c2} from ⟨h1, h2⟩)
        rw [sigOfMask_zero] at hm; exact hm
  · have hlt : rL < 32 := by omega
    have hlEq : sigOfMask (BoolCheck.rowCylM rL) = {p : Pt | p.1 ∈ setBits rL} := (rowCylM_eq ⟨rL, hlt⟩).symm
    let l := setBits rL
    refine threeForm_mk (r1 \ l) c1 (r2 \ l) c2 (r3 \ l) c3 ?_ ?_ ?_ ?_ ?_
    · rw [hlEq]; exact fun p hp => ⟨s1 ⟨hp.1.1, hp.2⟩, hp.1.2⟩
    · rw [hlEq]; exact fun p hp => ⟨s2 ⟨hp.1.1, hp.2⟩, hp.1.2⟩
    · rw [hlEq]; exact fun p hp => ⟨s3 ⟨hp.1.1, hp.2⟩, hp.1.2⟩
    · rw [hlEq] at hcov ⊢; intro p hp
      rcases hcov hp with (h | h) | h
      · exact Or.inl (Or.inl ⟨⟨h.1, hp.2⟩, h.2⟩)
      · exact Or.inl (Or.inr ⟨⟨h.1, hp.2⟩, h.2⟩)
      · exact Or.inr ⟨⟨h.1, hp.2⟩, h.2⟩
    · rcases hor with ⟨hr13, hr12L, hr3c, hc3⟩ | ⟨hc13, hc12L, hr12c, hr3⟩
      · left; refine ⟨Set.sdiff_subset_sdiff_left hr13, ?_, fun p hp => hr3c ⟨hp.1.1, hp.2⟩, hc3⟩
        ext i; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; exact h1.2 (by have hm := hr12L (show (i, 0) ∈ {p : Pt | p.1 ∈ r1 ∩ r2} from ⟨h1.1, h2.1⟩); rw [hlEq] at hm; exact hm)
      · right
        have hcol0 : c1 ∩ c2 = ∅ := by
          rw [hlEq] at hc12L
          exact row_not_sub_col (setBits_ne_univ hrL) hc12L
        exact ⟨hc13, hcol0, fun p hp => hr12c ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩, fun i hi => ⟨⟨(hr3 hi.1).1, hi.2⟩, ⟨(hr3 hi.1).2, hi.2⟩⟩⟩
  · have hlt : cL < 32 := by omega
    have hlEq : sigOfMask (BoolCheck.colCylM cL) = {p : Pt | p.2 ∈ setBits cL} := (colCylM_eq ⟨cL, hlt⟩).symm
    let l := setBits cL
    refine threeForm_mk r1 (c1 \ l) r2 (c2 \ l) r3 (c3 \ l) ?_ ?_ ?_ ?_ ?_
    · rw [hlEq]; exact fun p hp => ⟨s1 ⟨hp.1, hp.2.1⟩, hp.2.2⟩
    · rw [hlEq]; exact fun p hp => ⟨s2 ⟨hp.1, hp.2.1⟩, hp.2.2⟩
    · rw [hlEq]; exact fun p hp => ⟨s3 ⟨hp.1, hp.2.1⟩, hp.2.2⟩
    · rw [hlEq] at hcov ⊢; intro p hp
      rcases hcov hp with (h | h) | h
      · exact Or.inl (Or.inl ⟨h.1, ⟨h.2, hp.2⟩⟩)
      · exact Or.inl (Or.inr ⟨h.1, ⟨h.2, hp.2⟩⟩)
      · exact Or.inr ⟨h.1, ⟨h.2, hp.2⟩⟩
    · rcases hor with ⟨hr13, hr12L, hr3c, hc3⟩ | ⟨hc13, hc12L, hr12c, hr3⟩
      · left
        have hrow0 : r1 ∩ r2 = ∅ := by
          rw [hlEq] at hr12L
          exact col_not_sub_row (setBits_ne_univ hcL) hr12L
        exact ⟨hr13, hrow0, fun p hp => hr3c ⟨hp.1, ⟨hp.2.1.1, hp.2.2.1⟩⟩, fun j hj => ⟨⟨(hc3 hj.1).1, hj.2⟩, ⟨(hc3 hj.1).2, hj.2⟩⟩⟩
      · right; refine ⟨Set.sdiff_subset_sdiff_left hc13, ?_, fun p hp => hr12c ⟨hp.1, hp.2.1⟩, hr3⟩
        ext j; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; exact h1.2 (by have hm := hc12L (show (0, j) ∈ {p : Pt | p.2 ∈ c1 ∩ c2} from ⟨h1.1, h2.1⟩); rw [hlEq] at hm; exact hm)

lemma rowsOfM_bit (mask : Nat) (i j : Fin 5) (h : Nat.testBit mask (5 * i.val + j.val) = true) :
    Nat.testBit (BoolCheck.rowsOfM mask) i.val = true := by
  have hnz : (mask &&& (31 <<< (5 * i.val))) != 0 := by
    have hbit : Nat.testBit (mask &&& (31 <<< (5 * i.val))) (5 * i.val + j.val) = true := by
      rw [Nat.testBit_and, h, Bool.true_and, Nat.testBit_shiftLeft]
      have h31 : Nat.testBit 31 j.val = true := by
        have : ∀ t : Fin 5, Nat.testBit 31 t.val = true := by decide
        exact this j
      have hle : 5 * i.val ≤ 5 * i.val + j.val := by omega
      have hsub : 5 * i.val + j.val - 5 * i.val = j.val := by omega
      simp [hle, hsub, h31]
    simp only [bne_iff_ne]
    intro heq
    simp [heq] at hbit
  simp only [BoolCheck.rowsOfM]
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [hr5]
  fin_cases i <;> simp at hnz ⊢ <;>
    repeat (split_ifs <;> simp_all [Nat.testBit_or]) <;> decide

lemma colsOfM_bit (mask : Nat) (i j : Fin 5) (h : Nat.testBit mask (5 * i.val + j.val) = true) :
    Nat.testBit (BoolCheck.colsOfM mask) j.val = true := by
  have hnz : (mask &&& BoolCheck.colCylM (1 <<< j.val)) != 0 := by
    have hc : Nat.testBit (BoolCheck.colCylM (1 <<< j.val)) (5 * i.val + j.val) = true := by
      have hlt2 : 1 <<< j.val < 32 := by
        have : ∀ t : Fin 5, 1 <<< t.val < 32 := by decide
        exact this j
      rw [← colCylM_bit ⟨1 <<< j.val, hlt2⟩ i j]
      have : ∀ t : Fin 5, Nat.testBit (1 <<< t.val) t.val = true := by decide
      exact this j
    have hbit : Nat.testBit (mask &&& BoolCheck.colCylM (1 <<< j.val)) (5 * i.val + j.val) = true := by
      rw [Nat.testBit_and, h, hc]; rfl
    simp only [bne_iff_ne]
    intro heq
    simp [heq] at hbit
  simp only [BoolCheck.colsOfM]
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  rw [hr5]
  fin_cases j <;> simp at hnz ⊢ <;>
    repeat (split_ifs <;> simp_all [Nat.testBit_or]) <;> decide

end EndFormula9

section End2

lemma allRectsInMax_spec {A L : Nat}
    (h : BoolCheck.allRectsInMaxB A L = true) (r c : Fin 32)
    (hsub : BoolCheck.isSubM (BoolCheck.rectM r.val c.val) (A &&& (BoolCheck.full25 ^^^ L)) = true)
    (hne : BoolCheck.rectM r.val c.val ≠ 0) :
    ∃ m ∈ BoolCheck.computeMaxRects (A &&& (BoolCheck.full25 ^^^ L)),
      setBits r.val ⊆ setBits m.1 ∧ setBits c.val ⊆ setBits m.2.1 := by
  simp only [BoolCheck.allRectsInMaxB, List.all_eq_true, List.mem_range] at h
  have hr0 : r.val ≠ 0 := by
    intro h0
    have hz : ∀ x : Fin 32, BoolCheck.rectM 0 x.val = 0 := by decide
    rw [h0] at hne; exact hne (hz c)
  have hc0 : c.val ≠ 0 := by
    intro h0
    have hz : ∀ x : Fin 32, BoolCheck.rectM x.val 0 = 0 := by decide
    rw [h0] at hne; exact hne (hz r)
  have h1 := h r.val r.isLt
  simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c.val c.isLt
  simp only [beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte, hsub, Bool.true_and,
    bne_iff_ne, hne, ne_eq, not_false_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h2
  obtain ⟨m, hm, hrsub, hcsub⟩ := h2
  exact ⟨m, hm, setBits_sub_of_mask hrsub, setBits_sub_of_mask hcsub⟩

lemma maxRects_mem {AnotL : Nat} {m : Nat × Nat × Nat}
    (hm : m ∈ BoolCheck.computeMaxRects AnotL) :
    m.1 < 32 ∧ m.2.1 < 32 ∧ m.2.2 = BoolCheck.rectM m.1 m.2.1 ∧
      BoolCheck.isSubM m.2.2 AnotL = true := by
  simp only [BoolCheck.computeMaxRects, List.mem_filter, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨⟨rm, hrm, h2⟩, _⟩ := hm
  split_ifs at h2 with hr0
  · simp at h2
  · rw [List.mem_filterMap] at h2
    obtain ⟨cm, hcm, h3⟩ := h2
    rw [List.mem_range] at hcm
    split_ifs at h3 with hc0 hsub
    · cases h3
      simp only [Bool.and_eq_true, bne_iff_ne] at hsub
      exact ⟨hrm, hcm, rfl, hsub.2⟩

lemma rowsOfM_lt32 (x : Nat) : BoolCheck.rowsOfM x < 32 := by
  have helper : ∀ n ≤ 5, (List.range n).foldl (fun acc r =>
      if (x &&& (31 <<< (5 * r))) != 0 then acc ||| (1 <<< r) else acc) 0 < 2 ^ 5 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      split_ifs
      · have hk5 : k < 5 := by omega
        have hklt : 1 <<< k < 2 ^ 5 := by
          have : ∀ t : Fin 5, 1 <<< t.val < 32 := by decide
          exact this ⟨k, hk5⟩
        exact Nat.or_lt_two_pow hih hklt
      · exact hih
  exact helper 5 (le_refl 5)

lemma colsOfM_lt32 (x : Nat) : BoolCheck.colsOfM x < 32 := by
  have helper : ∀ n ≤ 5, (List.range n).foldl (fun acc c =>
      if (x &&& BoolCheck.colCylM (1 <<< c)) != 0 then acc ||| (1 <<< c) else acc) 0 < 2 ^ 5 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      split_ifs
      · have hk5 : k < 5 := by omega
        have hklt : 1 <<< k < 2 ^ 5 := by
          have : ∀ t : Fin 5, 1 <<< t.val < 32 := by decide
          exact this ⟨k, hk5⟩
        exact Nat.or_lt_two_pow hih hklt
      · exact hih
  exact helper 5 (le_refl 5)

lemma rowsOfM_sub_of_cov {rem x1 x2 L : Nat} {r3 c3 : Fin 32}
    (hcov : sigOfMask rem ⊆ sigOfMask x1 ∪ sigOfMask x2 ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask L) :
    setBits (BoolCheck.rowsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L)))) ⊆ setBits r3.val := by
  intro i hi
  let mask := rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L))
  have hex : ∃ j : Fin 5, Nat.testBit mask (5 * i.val + j.val) = true := by
    by_contra hno; push Not at hno
    have hsub_all : ∀ n ≤ 5, Nat.testBit ((List.range n).foldl (fun a r =>
        if (mask &&& (31 <<< (5 * r))) != 0 then a ||| (1 <<< r) else a) 0) i.val = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hki : i.val = k
        · subst k
          have hzero : mask &&& (31 <<< (5 * i.val)) = 0 := by
            apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and, Nat.zero_testBit]
            by_cases ht : 5 * i.val ≤ t ∧ t < 5 * i.val + 5
            · have hjt : t - 5 * i.val < 5 := by omega
              have hfb := Bool.eq_false_iff.mpr (hno ⟨t - 5 * i.val, hjt⟩)
              have hteq : 5 * i.val + (t - 5 * i.val) = t := by omega
              rw [hteq] at hfb; simp [hfb]
            · have h31 : Nat.testBit (31 <<< (5 * i.val)) t = false := by
                rw [Nat.testBit_shiftLeft]
                by_cases hle : 5 * i.val ≤ t
                · have h5 : 5 ≤ t - 5 * i.val := by omega
                  simp [hle, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) h5))]
                · simp [hle]
              simp [h31]
          have hih := ih (by omega)
          simpa [hzero] using hih
        · split_ifs
          · rw [Nat.testBit_or, ih (by omega), Bool.false_or, Nat.testBit_shiftLeft]
            by_cases hle : k ≤ i.val
            · have h1 : 1 ≤ i.val - k := by omega
              simp [hle, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1))]
            · simp [hle]
          · exact ih (by omega)
    have hbad := hsub_all 5 (le_refl 5)
    change Nat.testBit (BoolCheck.rowsOfM mask) i.val = false at hbad
    rw [show i ∈ setBits (BoolCheck.rowsOfM mask) from hi] at hbad
    contradiction
  obtain ⟨j, hj⟩ := hex
  let p : Pt := (i, j)
  have hp_diff : p ∈ sigOfMask rem \ sigOfMask (x1 ||| x2 ||| L) := by
    rw [sigOfMask_diff]; exact hj
  have hrem_p := hcov hp_diff.1
  rw [← sigOfMask_union, ← sigOfMask_union] at hp_diff
  rcases hrem_p with ((h | h) | h) | h
  · exact (hp_diff.2 (Or.inl (Or.inl h))).elim
  · exact (hp_diff.2 (Or.inl (Or.inr h))).elim
  · rw [← rectM_eq r3 c3] at h; exact h.1
  · exact (hp_diff.2 (Or.inr h)).elim

lemma colsOfM_sub_of_cov {rem x1 x2 L : Nat} {r3 c3 : Fin 32}
    (hcov : sigOfMask rem ⊆ sigOfMask x1 ∪ sigOfMask x2 ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask L) :
    setBits (BoolCheck.colsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L)))) ⊆ setBits c3.val := by
  intro j hj
  let mask := rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L))
  have hex : ∃ i : Fin 5, Nat.testBit mask (5 * i.val + j.val) = true := by
    by_contra hno; push Not at hno
    have hsub_all : ∀ n ≤ 5, Nat.testBit ((List.range n).foldl (fun a c =>
        if (mask &&& BoolCheck.colCylM (1 <<< c)) != 0 then a ||| (1 <<< c) else a) 0) j.val = false := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hkj : j.val = k
        · subst k
          have hzero : mask &&& BoolCheck.colCylM (1 <<< j.val) = 0 := by
            apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and, Nat.zero_testBit]
            by_cases ht25 : t < 25
            · have hlt2 : 1 <<< j.val < 32 := by
                have : ∀ t : Fin 5, 1 <<< t.val < 32 := by decide
                exact this j
              let it : Fin 5 := ⟨t / 5, by omega⟩
              let jt : Fin 5 := ⟨t % 5, Nat.mod_lt t (by omega)⟩
              have hteq : 5 * it.val + jt.val = t := by simp [it, jt]; omega
              rw [← hteq, ← colCylM_bit ⟨1 <<< j.val, hlt2⟩ it jt]
              by_cases hjeq : jt.val = j.val
              · have hfb := Bool.eq_false_iff.mpr (hno it)
                have hfb' : Nat.testBit mask (5 * it.val + jt.val) = false := by rw [hjeq]; exact hfb
                simp [hfb']
              · have hfb : Nat.testBit (1 <<< j.val) jt.val = false := by
                  have hne' : jt ≠ j := fun h => hjeq (congrArg Fin.val h)
                  have : ∀ (a b : Fin 5), a ≠ b → Nat.testBit (1 <<< b.val) a.val = false := by decide
                  exact this jt j hne'
                simp [hfb]
            · have hc25 : 25 ≤ t := by omega
              have hlt2 : 1 <<< j.val < 32 := by
                have : ∀ t : Fin 5, 1 <<< t.val < 32 := by decide
                exact this j
              simp [testBit_lt25 (colCylM_le ⟨1 <<< j.val, hlt2⟩) hc25]
          have hih := ih (by omega)
          simpa [hzero] using hih
        · split_ifs
          · rw [Nat.testBit_or, ih (by omega), Bool.false_or, Nat.testBit_shiftLeft]
            by_cases hle : k ≤ j.val
            · have h1 : 1 ≤ j.val - k := by omega
              simp [hle, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1))]
            · simp [hle]
          · exact ih (by omega)
    have hbad := hsub_all 5 (le_refl 5)
    change Nat.testBit (BoolCheck.colsOfM mask) j.val = false at hbad
    rw [show j ∈ setBits (BoolCheck.colsOfM mask) from hj] at hbad
    contradiction
  obtain ⟨i, hi⟩ := hex
  let p : Pt := (i, j)
  have hp_diff : p ∈ sigOfMask rem \ sigOfMask (x1 ||| x2 ||| L) := by
    rw [sigOfMask_diff]; exact hi
  have hrem_p := hcov hp_diff.1
  rw [← sigOfMask_union, ← sigOfMask_union] at hp_diff
  rcases hrem_p with ((h | h) | h) | h
  · exact (hp_diff.2 (Or.inl (Or.inl h))).elim
  · exact (hp_diff.2 (Or.inl (Or.inr h))).elim
  · rw [← rectM_eq r3 c3] at h; exact h.2
  · exact (hp_diff.2 (Or.inr h)).elim

lemma test3FormTuple_of_row {req A L : Nat} (hreq : req ≤ BoolCheck.full25)
    {m1 m2 m3 : Nat × Nat × Nat} {restMask : Nat}
    (hm1 : m1.1 < 32 ∧ m1.2.1 < 32 ∧ m1.2.2 = BoolCheck.rectM m1.1 m1.2.1)
    (hm2 : m2.1 < 32 ∧ m2.2.1 < 32 ∧ m2.2.2 = BoolCheck.rectM m2.1 m2.2.1)
    (hm3 : m3.1 < 32 ∧ m3.2.1 < 32 ∧ m3.2.2 = BoolCheck.rectM m3.1 m3.2.1)
    (r1 c1 r2 c2 r3 c3 : Fin 32)
    (hr1ne : r1.val ≠ 0) (hc1ne : c1.val ≠ 0) (hr2ne : r2.val ≠ 0) (hc2ne : c2.val ≠ 0)
    (s1r : setBits r1.val ⊆ setBits m1.1) (s1c : setBits c1.val ⊆ setBits m1.2.1)
    (s2r : setBits r2.val ⊆ setBits m2.1) (s2c : setBits c2.val ⊆ setBits m2.2.1)
    (s3r : setBits r3.val ⊆ setBits m3.1) (s3c : setBits c3.val ⊆ setBits m3.2.1)
    (hr12 : r1.val &&& r2.val = 0)
    (hr13 : r1.val &&& (31 ^^^ r3.val) = 0)
    (hc3 : c3.val &&& (31 ^^^ (c1.val &&& c2.val)) = 0)
    (hsubA : BoolCheck.isSubM (BoolCheck.rectM r3.val (c1.val &&& c2.val)) A = true)
    (hcov : sigOfMask (req &&& (BoolCheck.full25 ^^^ restMask)) ⊆
      sigOfMask (BoolCheck.rectM r1.val c1.val) ∪ sigOfMask (BoolCheck.rectM r2.val c2.val) ∪
      sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask L) :
    BoolCheck.test3FormTuple req A L m1 m2 m3 restMask = true := by
  simp only [BoolCheck.test3FormTuple, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq]
  left
  have sr1m : r1.val &&& (31 ^^^ (m1.1 &&& m3.1)) = 0 := by
    have : setBits r1.val ⊆ setBits (m1.1 &&& m3.1) := by
      rw [← setBits_inter]
      exact Set.subset_inter s1r (fun i hi => s3r (setBits_sub_of_mask hr13 hi))
    exact check_sub32 r1 ⟨m1.1 &&& m3.1, Nat.lt_of_le_of_lt Nat.and_le_left hm1.1⟩ this
  have sr2m : r2.val &&& (31 ^^^ m2.1) = 0 := check_sub32 r2 ⟨m2.1, hm2.1⟩ s2r
  have sc1m : c1.val &&& (31 ^^^ m1.2.1) = 0 := check_sub32 c1 ⟨m1.2.1, hm1.2.1⟩ s1c
  have sc2m : c2.val &&& (31 ^^^ m2.2.1) = 0 := check_sub32 c2 ⟨m2.2.1, hm2.2.1⟩ s2c
  refine ⟨r1.val, r1.isLt, ⟨hr1ne, sr1m⟩, r2.val, r2.isLt, ⟨⟨hr2ne, sr2m⟩, hr12⟩,
    c1.val, c1.isLt, ⟨hc1ne, sc1m⟩, c2.val, c2.isLt, ⟨hc2ne, sc2m⟩, ?_⟩
  let rem := req &&& (BoolCheck.full25 ^^^ restMask)
  let x1 := BoolCheck.rectM r1.val c1.val
  let x2 := BoolCheck.rectM r2.val c2.val
  let x3max := BoolCheck.rectM m3.1 (c1.val &&& c2.val &&& m3.2.1)
  have hrem_le : rem ≤ BoolCheck.full25 := le_trans Nat.and_le_left hreq
  have hx3 : sigOfMask (BoolCheck.rectM r3.val c3.val) ⊆ sigOfMask x3max := by
    rw [← rectM_eq r3 c3]
    have hc3' : setBits c3.val ⊆ setBits (c1.val &&& c2.val &&& m3.2.1) := by
      rw [← setBits_inter]
      exact Set.subset_inter (setBits_sub_of_mask hc3) s3c
    have hm3c : c1.val &&& c2.val &&& m3.2.1 < 32 := Nat.lt_of_le_of_lt Nat.and_le_right hm3.2.1
    rw [← rectM_eq ⟨m3.1, hm3.1⟩ ⟨c1.val &&& c2.val &&& m3.2.1, hm3c⟩]
    exact Set.prod_mono s3r hc3'
  have hrem_sub : BoolCheck.isSubM rem (x1 ||| x2 ||| x3max ||| L) = true := by
    rw [← sigOfMask_sub_iff hrem_le]
    repeat rw [← sigOfMask_union]
    intro p hp
    rcases hcov hp with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (hx3 h))
    · exact Or.inr h
  have hr3min_sub : setBits (r1.val ||| BoolCheck.rowsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L)))) ⊆ setBits r3.val := by
    rw [← setBits_union]
    exact Set.union_subset (setBits_sub_of_mask hr13) (rowsOfM_sub_of_cov hcov)
  have hr3min_lt : r1.val ||| BoolCheck.rowsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L))) < 32 :=
    Nat.or_lt_two_pow (show r1.val < 2 ^ 5 from r1.isLt) (show BoolCheck.rowsOfM _ < 2 ^ 5 from rowsOfM_lt32 _)
  split_ifs with hbad
  · dsimp only [rem, x1, x2, x3max] at hrem_sub; rw [hrem_sub] at hbad; contradiction
  · rw [← sigOfMask_sub_iff (rectM_le ⟨_, hr3min_lt⟩ ⟨c1.val &&& c2.val, and_lt32 c1 c2⟩)]
    rw [← rectM_eq ⟨_, hr3min_lt⟩ ⟨c1.val &&& c2.val, and_lt32 c1 c2⟩]
    have hsubA' := (sigOfMask_sub_iff (rectM_le r3 ⟨c1.val &&& c2.val, and_lt32 c1 c2⟩)).mpr hsubA
    rw [← rectM_eq r3 ⟨c1.val &&& c2.val, and_lt32 c1 c2⟩] at hsubA'
    exact (Set.prod_mono hr3min_sub Set.Subset.rfl).trans hsubA'

lemma test3FormTuple_of_col {req A L : Nat} (hreq : req ≤ BoolCheck.full25)
    {m1 m2 m3 : Nat × Nat × Nat} {restMask : Nat}
    (hm1 : m1.1 < 32 ∧ m1.2.1 < 32 ∧ m1.2.2 = BoolCheck.rectM m1.1 m1.2.1)
    (hm2 : m2.1 < 32 ∧ m2.2.1 < 32 ∧ m2.2.2 = BoolCheck.rectM m2.1 m2.2.1)
    (hm3 : m3.1 < 32 ∧ m3.2.1 < 32 ∧ m3.2.2 = BoolCheck.rectM m3.1 m3.2.1)
    (r1 c1 r2 c2 r3 c3 : Fin 32)
    (hr1ne : r1.val ≠ 0) (hc1ne : c1.val ≠ 0) (hr2ne : r2.val ≠ 0) (hc2ne : c2.val ≠ 0)
    (s1r : setBits r1.val ⊆ setBits m1.1) (s1c : setBits c1.val ⊆ setBits m1.2.1)
    (s2r : setBits r2.val ⊆ setBits m2.1) (s2c : setBits c2.val ⊆ setBits m2.2.1)
    (s3r : setBits r3.val ⊆ setBits m3.1) (s3c : setBits c3.val ⊆ setBits m3.2.1)
    (hc12 : c1.val &&& c2.val = 0)
    (hc13 : c1.val &&& (31 ^^^ c3.val) = 0)
    (hr3 : r3.val &&& (31 ^^^ (r1.val &&& r2.val)) = 0)
    (hsubA : BoolCheck.isSubM (BoolCheck.rectM (r1.val &&& r2.val) c3.val) A = true)
    (hcov : sigOfMask (req &&& (BoolCheck.full25 ^^^ restMask)) ⊆
      sigOfMask (BoolCheck.rectM r1.val c1.val) ∪ sigOfMask (BoolCheck.rectM r2.val c2.val) ∪
      sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask L) :
    BoolCheck.test3FormTuple req A L m1 m2 m3 restMask = true := by
  simp only [BoolCheck.test3FormTuple, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq]
  right
  have sc1m : c1.val &&& (31 ^^^ (m1.2.1 &&& m3.2.1)) = 0 := by
    have : setBits c1.val ⊆ setBits (m1.2.1 &&& m3.2.1) := by
      rw [← setBits_inter]
      exact Set.subset_inter s1c (fun i hi => s3c (setBits_sub_of_mask hc13 hi))
    exact check_sub32 c1 ⟨m1.2.1 &&& m3.2.1, Nat.lt_of_le_of_lt Nat.and_le_left hm1.2.1⟩ this
  have sc2m : c2.val &&& (31 ^^^ m2.2.1) = 0 := check_sub32 c2 ⟨m2.2.1, hm2.2.1⟩ s2c
  have sr1m : r1.val &&& (31 ^^^ m1.1) = 0 := check_sub32 r1 ⟨m1.1, hm1.1⟩ s1r
  have sr2m : r2.val &&& (31 ^^^ m2.1) = 0 := check_sub32 r2 ⟨m2.1, hm2.1⟩ s2r
  refine ⟨c1.val, c1.isLt, ⟨hc1ne, sc1m⟩, c2.val, c2.isLt, ⟨⟨hc2ne, sc2m⟩, hc12⟩,
    r1.val, r1.isLt, ⟨hr1ne, sr1m⟩, r2.val, r2.isLt, ⟨hr2ne, sr2m⟩, ?_⟩
  let rem := req &&& (BoolCheck.full25 ^^^ restMask)
  let x1 := BoolCheck.rectM r1.val c1.val
  let x2 := BoolCheck.rectM r2.val c2.val
  let x3max := BoolCheck.rectM (r1.val &&& r2.val &&& m3.1) m3.2.1
  have hrem_le : rem ≤ BoolCheck.full25 := le_trans Nat.and_le_left hreq
  have hx3 : sigOfMask (BoolCheck.rectM r3.val c3.val) ⊆ sigOfMask x3max := by
    rw [← rectM_eq r3 c3]
    have hr3' : setBits r3.val ⊆ setBits (r1.val &&& r2.val &&& m3.1) := by
      rw [← setBits_inter]
      exact Set.subset_inter (setBits_sub_of_mask hr3) s3r
    have hm3r : r1.val &&& r2.val &&& m3.1 < 32 := Nat.lt_of_le_of_lt Nat.and_le_right hm3.1
    rw [← rectM_eq ⟨r1.val &&& r2.val &&& m3.1, hm3r⟩ ⟨m3.2.1, hm3.2.1⟩]
    exact Set.prod_mono hr3' s3c
  have hrem_sub : BoolCheck.isSubM rem (x1 ||| x2 ||| x3max ||| L) = true := by
    rw [← sigOfMask_sub_iff hrem_le]
    repeat rw [← sigOfMask_union]
    intro p hp
    rcases hcov hp with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (hx3 h))
    · exact Or.inr h
  have hc3min_sub : setBits (c1.val ||| BoolCheck.colsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L)))) ⊆ setBits c3.val := by
    rw [← setBits_union]
    exact Set.union_subset (setBits_sub_of_mask hc13) (colsOfM_sub_of_cov hcov)
  have hc3min_lt : c1.val ||| BoolCheck.colsOfM (rem &&& (BoolCheck.full25 ^^^ (x1 ||| x2 ||| L))) < 32 :=
    Nat.or_lt_two_pow (show c1.val < 2 ^ 5 from c1.isLt) (show BoolCheck.colsOfM _ < 2 ^ 5 from colsOfM_lt32 _)
  split_ifs with hbad
  · dsimp only [rem, x1, x2, x3max] at hrem_sub; rw [hrem_sub] at hbad; contradiction
  · rw [← sigOfMask_sub_iff (rectM_le ⟨r1.val &&& r2.val, and_lt32 r1 r2⟩ ⟨_, hc3min_lt⟩)]
    rw [← rectM_eq ⟨r1.val &&& r2.val, and_lt32 r1 r2⟩ ⟨_, hc3min_lt⟩]
    have hsubA' := (sigOfMask_sub_iff (rectM_le ⟨r1.val &&& r2.val, and_lt32 r1 r2⟩ c3)).mpr hsubA
    rw [← rectM_eq ⟨r1.val &&& r2.val, and_lt32 r1 r2⟩ c3] at hsubA'
    exact (Set.prod_mono Set.Subset.rfl hc3min_sub).trans hsubA'

end End2


section End3

lemma rect_diff_line (a b : Axis) (L : Nat)
    (hL : L = 0 ∨ (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL)) :
    ∃ a' b' : Axis, a' ⊆ a ∧ b' ⊆ b ∧ a' ×ˢ b' = (a ×ˢ b) \ sigOfMask L := by
  rcases hL with rfl | ⟨rL, hrL, rfl⟩ | ⟨cL, hcL, rfl⟩
  · refine ⟨a, b, Set.Subset.rfl, Set.Subset.rfl, ?_⟩
    simp [sigOfMask_zero]
  · have hlt : rL < 32 := by omega
    refine ⟨a \ setBits rL, b, Set.sdiff_subset, Set.Subset.rfl, ?_⟩
    rw [← rowCylM_eq ⟨rL, hlt⟩]
    ext p; simp; tauto
  · have hlt : cL < 32 := by omega
    refine ⟨a, b \ setBits cL, Set.Subset.rfl, Set.sdiff_subset, ?_⟩
    rw [← colCylM_eq ⟨cL, hlt⟩]
    ext p; simp; tauto

lemma foldl_or_sub {n : Nat} {P : Nat → Bool} {f : Nat → Nat} (acc : Nat) :
    (sigOfMask acc ⊆ sigOfMask ((List.range n).foldl (fun a t => if P t then a else a ||| f t) acc)) ∧
    (∀ t < n, P t = false → sigOfMask (f t) ⊆ sigOfMask ((List.range n).foldl (fun a t => if P t then a else a ||| f t) acc)) := by
  induction n generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hPk : P k = true
    · simp only [hPk, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨h1, fun t ht hPt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact h2 t ht hPt
      · simp [hPk] at hPt
    · have hPkf : P k = false := Bool.eq_false_iff.mpr hPk
      simp only [hPkf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨fun p hp => ?_, fun t ht hPt => ?_⟩
      · have := h1 hp
        dsimp only [sigOfMask, Set.mem_ofPred_eq]
        rw [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl this
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · have := h2 t ht hPt
          intro p hp
          dsimp only [sigOfMask, Set.mem_ofPred_eq]
          rw [Nat.testBit_or, Bool.or_eq_true]
          exact Or.inl (this hp)
        · intro p hp
          dsimp only [sigOfMask, Set.mem_ofPred_eq]
          rw [Nat.testBit_or, Bool.or_eq_true]
          exact Or.inr hp

lemma sort_distinct4 {N : Nat} (f : Fin 4 → Nat) (hf : Function.Injective f) (hb : ∀ i, f i < N) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < N ∧ ∀ i : Fin 4, f i = a ∨ f i = b ∨ f i = c ∨ f i = d := by
  classical
  let S := (Finset.univ : Finset (Fin 4)).image f
  have hcard : S.card = 4 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hcard]
  have hsort : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnodup : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  match hxs : S.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hxs] at hsort hnodup
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hsort hnodup
    have hab : a < b := Nat.lt_of_le_of_ne hsort.1.1 hnodup.1.1
    have hbc : b < c := Nat.lt_of_le_of_ne hsort.2.1.1 hnodup.2.1.1
    have hcd : c < d := Nat.lt_of_le_of_ne hsort.2.2.1 hnodup.2.2.1
    have hdN : d < N := by
      have hdS : d ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by rw [hxs]; simp)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hdS
      exact hb i
    refine ⟨a, b, c, d, hab, hbc, hcd, hdN, fun i => ?_⟩
    have hiS : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [← Finset.mem_sort (· ≤ ·), hxs] at hiS
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hiS
  | [] | [_] | [_, _] | [_, _, _] | _::_::_::_::_::_ => simp [hxs] at hlen

lemma sort_distinct5 {N : Nat} (f : Fin 5 → Nat) (hf : Function.Injective f) (hb : ∀ i, f i < N) :
    ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < N ∧
      ∀ i : Fin 5, f i = a ∨ f i = b ∨ f i = c ∨ f i = d ∨ f i = e := by
  classical
  let S := (Finset.univ : Finset (Fin 5)).image f
  have hcard : S.card = 5 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hlen : (S.sort (· ≤ ·)).length = 5 := by rw [Finset.length_sort, hcard]
  have hsort : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnodup : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  match hxs : S.sort (· ≤ ·) with
  | [a, b, c, d, e] =>
    rw [hxs] at hsort hnodup
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hsort hnodup
    have hab : a < b := Nat.lt_of_le_of_ne hsort.1.1 hnodup.1.1
    have hbc : b < c := Nat.lt_of_le_of_ne hsort.2.1.1 hnodup.2.1.1
    have hcd : c < d := Nat.lt_of_le_of_ne hsort.2.2.1.1 hnodup.2.2.1.1
    have hde : d < e := Nat.lt_of_le_of_ne hsort.2.2.2.1 hnodup.2.2.2.1
    have heN : e < N := by
      have heS : e ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by rw [hxs]; simp)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heS
      exact hb i
    refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, heN, fun i => ?_⟩
    have hiS : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [← Finset.mem_sort (· ≤ ·), hxs] at hiS
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hiS
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _::_::_::_::_::_::_ => simp [hxs] at hlen

lemma list_mem_findIdx {α : Type*} [DecidableEq α] (l : List α) {x : α} (hx : x ∈ l) :
    let idx := l.findIdx (fun y => decide (y = x))
    ∃ hlt : idx < l.length, l[idx]'hlt = x := by
  have hlt : l.findIdx (fun y => decide (y = x)) < l.length := List.findIdx_lt_length.mpr ⟨x, hx, by simp⟩
  refine ⟨hlt, ?_⟩
  have hsat := List.findIdx_getElem (w := hlt)
  simpa using hsat

lemma mem_covers4 {mx : List (Nat × Nat × Nat)} {req a b c d : Nat}
    (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < mx.length)
    (hsub : BoolCheck.isSubM req (mx[a]!.2.2 ||| mx[b]!.2.2 ||| mx[c]!.2.2 ||| mx[d]!.2.2) = true) :
    [mx[a]!, mx[b]!, mx[c]!, mx[d]!] ∈ BoolCheck.covers4 mx req := by
  simp only [BoolCheck.covers4, List.mem_flatMap, List.mem_range]
  have haN : a < mx.length := by omega
  have hbN : b < mx.length := by omega
  have hcN : c < mx.length := by omega
  refine ⟨a, haN, b, hbN, ?_⟩
  have hba : ¬ b ≤ a := by omega
  simp only [decide_eq_true_eq, hba, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨c, hcN, ?_⟩
  have hcb : ¬ c ≤ b := by omega
  simp only [decide_eq_true_eq, hcb, ↓reduceIte, List.mem_filterMap, List.mem_range]
  refine ⟨d, hd, ?_⟩
  have hdc : ¬ d ≤ c := by omega
  simpa [hdc, List.getElem!_eq_getElem?_getD] using hsub

lemma mem_covers5 {mx : List (Nat × Nat × Nat)} {req a b c d e : Nat}
    (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < e) (he : e < mx.length)
    (hsub : BoolCheck.isSubM req (mx[a]!.2.2 ||| mx[b]!.2.2 ||| mx[c]!.2.2 ||| mx[d]!.2.2 ||| mx[e]!.2.2) = true) :
    [mx[a]!, mx[b]!, mx[c]!, mx[d]!, mx[e]!] ∈ BoolCheck.covers5 mx req := by
  simp only [BoolCheck.covers5, List.mem_flatMap, List.mem_range]
  have haN : a < mx.length := by omega
  have hbN : b < mx.length := by omega
  have hcN : c < mx.length := by omega
  have hdN : d < mx.length := by omega
  refine ⟨a, haN, b, hbN, ?_⟩
  have hba : ¬ b ≤ a := by omega
  simp only [decide_eq_true_eq, hba, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨c, hcN, ?_⟩
  have hcb : ¬ c ≤ b := by omega
  simp only [decide_eq_true_eq, hcb, ↓reduceIte, List.mem_flatMap, List.mem_range]
  refine ⟨d, hdN, ?_⟩
  have hdc : ¬ d ≤ c := by omega
  simp only [decide_eq_true_eq, hdc, ↓reduceIte, List.mem_filterMap, List.mem_range]
  refine ⟨e, he, ?_⟩
  have hed : ¬ e ≤ d := by omega
  simpa [hed, List.getElem!_eq_getElem?_getD] using hsub

lemma mem_perms3 {xs : List (Nat × Nat × Nat)} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (xs[i]!, xs[j]!, xs[k]!, (List.range xs.length).foldl (fun acc t =>
      if t == i || t == j || t == k then acc else acc ||| xs[t]!.2.2) 0) ∈ BoolCheck.perms3 xs := by
  simp only [BoolCheck.perms3, List.mem_flatMap, List.mem_range]
  refine ⟨i, hi, j, hj, ?_⟩
  simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range]
  refine ⟨k, hk, ?_⟩
  simp [hki, hkj, List.getElem!_eq_getElem?_getD]

lemma noThreeForm4_of_B {req A L : Nat} (hreq : req ≤ BoolCheck.full25)
    (hL : L = 0 ∨ (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL))
    (hdisj : sigOfMask req ∩ sigOfMask L = ∅)
    (hmax : BoolCheck.allRectsInMaxB A L = true)
    (hfool : Fooling 4 (sigOfMask A) (sigOfMask req))
    (hno : BoolCheck.noThreeForm4B req A L = true)
    {S : Sig} (htf : ThreeForm (sigOfMask A) (sigOfMask L) S)
    (e1 e2 : Axis) (he : e1 ×ˢ e2 ⊆ sigOfMask A)
    (hcov : sigOfMask req ⊆ S ∪ (e1 ×ˢ e2)) : False := by
  obtain ⟨r1, c1, r2, c2, r3, c3, s1, s2, s3, hscov, hor⟩ := threeForm_split hL htf
  obtain ⟨e1', e2', _, _, heq_e⟩ := rect_diff_line e1 e2 L hL
  obtain ⟨re1, hre1⟩ := bitsOfAxis e1'
  obtain ⟨ce1, hce1⟩ := bitsOfAxis e2'
  have se1 : BoolCheck.isSubM (BoolCheck.rectM re1.val ce1.val) (A &&& (BoolCheck.full25 ^^^ L)) = true := by
    rw [← sigOfMask_sub_iff (rectM_le re1 ce1), ← rectM_eq re1 ce1, ← hre1, ← hce1, heq_e, ← sigOfMask_diff]
    exact Set.sdiff_subset_sdiff_left he
  have hnotL : ∀ p ∈ sigOfMask req, p ∉ sigOfMask L := fun p hp hpL => by
    have : p ∈ sigOfMask req ∩ sigOfMask L := ⟨hp, hpL⟩
    rw [hdisj] at this; exact this
  have hcov4 : sigOfMask req ⊆ sigOfMask (BoolCheck.rectM r1.val c1.val) ∪
      sigOfMask (BoolCheck.rectM r2.val c2.val) ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∪
      sigOfMask (BoolCheck.rectM re1.val ce1.val) := by
    intro p hp
    have hpL := hnotL p hp
    rcases hcov hp with hpS | hpE
    · rcases hscov ⟨hpS, hpL⟩ with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · have hpE' : p ∈ sigOfMask (BoolCheck.rectM re1.val ce1.val) := by
        rw [← rectM_eq, ← hre1, ← hce1, heq_e]; exact ⟨hpE, hpL⟩
      exact Or.inr hpE'
  have subA_of_subDiff : ∀ x, BoolCheck.isSubM x (A &&& (BoolCheck.full25 ^^^ L)) = true →
      sigOfMask x ⊆ sigOfMask A := by
    intro x hx
    have := sigOfMask_sub hx
    rw [← sigOfMask_diff] at this
    exact this.trans Set.diff_subset
  have hne_rect : ∀ (i : Fin 4),
      let rc : Fin 32 × Fin 32 := ![⟨r1, c1⟩, ⟨r2, c2⟩, ⟨r3, c3⟩, ⟨re1, ce1⟩] i
      BoolCheck.rectM rc.1.val rc.2.val ≠ 0 := by
    intro i rc h0
    have hz : sigOfMask (BoolCheck.rectM rc.1.val rc.2.val) = ∅ := by simp [h0, sigOfMask_zero]
    fin_cases i
    · dsimp [rc] at hz
      refine fooling_no_3 hfool (setBits r2.val) (setBits c2.val) (setBits r3.val) (setBits c3.val)
        (setBits re1.val) (setBits ce1.val) ?_ ?_ ?_ (fun p hp => ?_)
      · rw [rectM_eq]; exact subA_of_subDiff _ s2
      · rw [rectM_eq]; exact subA_of_subDiff _ s3
      · rw [rectM_eq]; exact subA_of_subDiff _ se1
      · rcases hcov4 hp with ((h | h) | h) | h
        · rw [hz] at h; exact h.elim
        · rw [← rectM_eq r2 c2] at h; exact Or.inl (Or.inl h)
        · rw [← rectM_eq r3 c3] at h; exact Or.inl (Or.inr h)
        · rw [← rectM_eq re1 ce1] at h; exact Or.inr h
    · dsimp [rc] at hz
      refine fooling_no_3 hfool (setBits r1.val) (setBits c1.val) (setBits r3.val) (setBits c3.val)
        (setBits re1.val) (setBits ce1.val) ?_ ?_ ?_ (fun p hp => ?_)
      · rw [rectM_eq]; exact subA_of_subDiff _ s1
      · rw [rectM_eq]; exact subA_of_subDiff _ s3
      · rw [rectM_eq]; exact subA_of_subDiff _ se1
      · rcases hcov4 hp with ((h | h) | h) | h
        · rw [← rectM_eq r1 c1] at h; exact Or.inl (Or.inl h)
        · rw [hz] at h; exact h.elim
        · rw [← rectM_eq r3 c3] at h; exact Or.inl (Or.inr h)
        · rw [← rectM_eq re1 ce1] at h; exact Or.inr h
    · dsimp [rc] at hz
      refine fooling_no_3 hfool (setBits r1.val) (setBits c1.val) (setBits r2.val) (setBits c2.val)
        (setBits re1.val) (setBits ce1.val) ?_ ?_ ?_ (fun p hp => ?_)
      · rw [rectM_eq]; exact subA_of_subDiff _ s1
      · rw [rectM_eq]; exact subA_of_subDiff _ s2
      · rw [rectM_eq]; exact subA_of_subDiff _ se1
      · rcases hcov4 hp with ((h | h) | h) | h
        · rw [← rectM_eq r1 c1] at h; exact Or.inl (Or.inl h)
        · rw [← rectM_eq r2 c2] at h; exact Or.inl (Or.inr h)
        · rw [hz] at h; exact h.elim
        · rw [← rectM_eq re1 ce1] at h; exact Or.inr h
    · dsimp [rc] at hz
      refine fooling_no_3 hfool (setBits r1.val) (setBits c1.val) (setBits r2.val) (setBits c2.val)
        (setBits r3.val) (setBits c3.val) ?_ ?_ ?_ (fun p hp => ?_)
      · rw [rectM_eq]; exact subA_of_subDiff _ s1
      · rw [rectM_eq]; exact subA_of_subDiff _ s2
      · rw [rectM_eq]; exact subA_of_subDiff _ s3
      · rcases hcov4 hp with ((h | h) | h) | h
        · rw [← rectM_eq r1 c1] at h; exact Or.inl (Or.inl h)
        · rw [← rectM_eq r2 c2] at h; exact Or.inl (Or.inr h)
        · rw [← rectM_eq r3 c3] at h; exact Or.inr h
        · rw [hz] at h; exact h.elim
  let mx := BoolCheck.computeMaxRects (A &&& (BoolCheck.full25 ^^^ L))
  obtain ⟨m1, hm1, s1r, s1c⟩ := allRectsInMax_spec hmax r1 c1 s1 (hne_rect 0)
  obtain ⟨m2, hm2, s2r, s2c⟩ := allRectsInMax_spec hmax r2 c2 s2 (hne_rect 1)
  obtain ⟨m3, hm3, s3r, s3c⟩ := allRectsInMax_spec hmax r3 c3 s3 (hne_rect 2)
  obtain ⟨m4, hm4, s4r, s4c⟩ := allRectsInMax_spec hmax re1 ce1 se1 (hne_rect 3)
  let ms : Fin 4 → Nat × Nat × Nat := ![m1, m2, m3, m4]
  have hms_mem : ∀ i, ms i ∈ mx := fun i => by fin_cases i <;> assumption
  have hms_prop : ∀ i, (ms i).1 < 32 ∧ (ms i).2.1 < 32 ∧ (ms i).2.2 = BoolCheck.rectM (ms i).1 (ms i).2.1 ∧
      BoolCheck.isSubM (ms i).2.2 (A &&& (BoolCheck.full25 ^^^ L)) = true := fun i => maxRects_mem (hms_mem i)
  have sub_m : ∀ (r c : Fin 32) {m : Nat × Nat × Nat},
      m.1 < 32 → m.2.1 < 32 → m.2.2 = BoolCheck.rectM m.1 m.2.1 →
      setBits r.val ⊆ setBits m.1 → setBits c.val ⊆ setBits m.2.1 →
      sigOfMask (BoolCheck.rectM r.val c.val) ⊆ sigOfMask m.2.2 := by
    intro r c m h1 h2 h3 hr hc
    rw [h3, ← rectM_eq r c, ← rectM_eq ⟨m.1, h1⟩ ⟨m.2.1, h2⟩]
    exact Set.prod_mono hr hc
  have hm_sub1 := sub_m r1 c1 (hms_prop 0).1 (hms_prop 0).2.1 (hms_prop 0).2.2.1 s1r s1c
  have hm_sub2 := sub_m r2 c2 (hms_prop 1).1 (hms_prop 1).2.1 (hms_prop 1).2.2.1 s2r s2c
  have hm_sub3 := sub_m r3 c3 (hms_prop 2).1 (hms_prop 2).2.1 (hms_prop 2).2.2.1 s3r s3c
  have hm_sub4 := sub_m re1 ce1 (hms_prop 3).1 (hms_prop 3).2.1 (hms_prop 3).2.2.1 s4r s4c
  have hm_inj : Function.Injective ms := by
    intro i j hij
    by_contra hne
    have hcov_m : sigOfMask req ⊆ sigOfMask m1.2.2 ∪ sigOfMask m2.2.2 ∪ sigOfMask m3.2.2 ∪ sigOfMask m4.2.2 := by
      intro p hp
      rcases hcov4 hp with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (hm_sub1 h)))
      · exact Or.inl (Or.inl (Or.inr (hm_sub2 h)))
      · exact Or.inl (Or.inr (hm_sub3 h))
      · exact Or.inr (hm_sub4 h)
    have hsub_m : ∀ k : Fin 4, setBits (ms k).1 ×ˢ setBits (ms k).2.1 ⊆ sigOfMask A := fun k => by
      rw [rectM_eq ⟨_, (hms_prop k).1⟩ ⟨_, (hms_prop k).2.1⟩, ← (hms_prop k).2.2.1]
      exact subA_of_subDiff _ (hms_prop k).2.2.2
    have hto_prod : ∀ k : Fin 4, sigOfMask (ms k).2.2 = setBits (ms k).1 ×ˢ setBits (ms k).2.1 := fun k => by
      rw [(hms_prop k).2.2.1, ← rectM_eq ⟨_, (hms_prop k).1⟩ ⟨_, (hms_prop k).2.1⟩]
    have kill3 : ∀ (a b c : Fin 4), a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ (∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = i) → False := by
      intro a b c ⟨_, _, _, hall⟩
      refine fooling_no_3 hfool (setBits (ms a).1) (setBits (ms a).2.1)
        (setBits (ms b).1) (setBits (ms b).2.1) (setBits (ms c).1) (setBits (ms c).2.1)
        (hsub_m a) (hsub_m b) (hsub_m c) (fun p hp => ?_)
      have hm_eq : sigOfMask (ms i).2.2 = sigOfMask (ms j).2.2 := by rw [hij]
      have h0 : p ∈ sigOfMask (ms 0).2.2 ∨ p ∈ sigOfMask (ms 1).2.2 ∨ p ∈ sigOfMask (ms 2).2.2 ∨ p ∈ sigOfMask (ms 3).2.2 := by
        rcases hcov_m hp with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hin : ∃ x : Fin 4, p ∈ sigOfMask (ms x).2.2 := by
        rcases h0 with h | h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩
      obtain ⟨x, hx⟩ := hin
      have hx' : ∃ y : Fin 4, y ≠ i ∧ p ∈ sigOfMask (ms y).2.2 := by
        by_cases hxi : x = i
        · subst hxi; exact ⟨j, Ne.symm hne, hm_eq ▸ hx⟩
        · exact ⟨x, hxi, hx⟩
      obtain ⟨y, hyi, hy⟩ := hx'
      rw [hto_prod y] at hy
      rcases hall y with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hy
      · exact (hyi rfl).elim
    fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
    · exact kill3 1 2 3 (by decide)
    · exact kill3 1 2 3 (by decide)
    · exact kill3 1 2 3 (by decide)
    · exact kill3 0 2 3 (by decide)
    · exact kill3 0 2 3 (by decide)
    · exact kill3 0 2 3 (by decide)
    · exact kill3 0 1 3 (by decide)
    · exact kill3 0 1 3 (by decide)
    · exact kill3 0 1 3 (by decide)
    · exact kill3 0 1 2 (by decide)
    · exact kill3 0 1 2 (by decide)
    · exact kill3 0 1 2 (by decide)
  let idx (i : Fin 4) : Nat := mx.findIdx (fun y => decide (y = ms i))
  have hidx_lt : ∀ i, idx i < mx.length := fun i => (list_mem_findIdx mx (hms_mem i)).1
  have hidx_eq : ∀ i, mx[idx i]'(hidx_lt i) = ms i := fun i => (list_mem_findIdx mx (hms_mem i)).2
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    apply hm_inj
    rw [← hidx_eq i, ← hidx_eq j]
    congr 1
  obtain ⟨ia, ib, ic, id, hab, hbc, hcd, hdN, hmem_idx⟩ := sort_distinct4 idx hidx_inj hidx_lt
  let cov := [mx[ia]!, mx[ib]!, mx[ic]!, mx[id]!]
  have hcov_sub : BoolCheck.isSubM req (mx[ia]!.2.2 ||| mx[ib]!.2.2 ||| mx[ic]!.2.2 ||| mx[id]!.2.2) = true := by
    rw [← sigOfMask_sub_iff hreq]
    repeat rw [← sigOfMask_union]
    intro p hp
    have hcov_m : p ∈ sigOfMask (ms 0).2.2 ∨ p ∈ sigOfMask (ms 1).2.2 ∨ p ∈ sigOfMask (ms 2).2.2 ∨ p ∈ sigOfMask (ms 3).2.2 := by
      rcases hcov4 hp with ((h | h) | h) | h
      · exact Or.inl (hm_sub1 h)
      · exact Or.inr (Or.inl (hm_sub2 h))
      · exact Or.inr (Or.inr (Or.inl (hm_sub3 h)))
      · exact Or.inr (Or.inr (Or.inr (hm_sub4 h)))
    have ha' : mx[ia]! = mx[ia]'(by omega) := getElem!_pos mx ia (by omega)
    have hb' : mx[ib]! = mx[ib]'(by omega) := getElem!_pos mx ib (by omega)
    have hc' : mx[ic]! = mx[ic]'(by omega) := getElem!_pos mx ic (by omega)
    have hd' : mx[id]! = mx[id]'hdN := getElem!_pos mx id hdN
    have hin : ∀ k : Fin 4, ms k = mx[ia]! ∨ ms k = mx[ib]! ∨ ms k = mx[ic]! ∨ ms k = mx[id]! := fun k => by
      rw [← hidx_eq k]
      rcases hmem_idx k with h | h | h | h
      · left; rw [ha']; congr 1
      · right; left; rw [hb']; congr 1
      · right; right; left; rw [hc']; congr 1
      · right; right; right; rw [hd']; congr 1
    rcases hcov_m with h | h | h | h
    · rcases hin 0 with e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 1 with e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 2 with e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 3 with e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hcov_mem : cov ∈ BoolCheck.covers4 mx req := mem_covers4 hab hbc hcd hdN hcov_sub
  let posOf (k : Fin 4) : Fin 4 :=
    if idx k = ia then 0 else if idx k = ib then 1 else if idx k = ic then 2 else 3
  have hpos_eq : ∀ k : Fin 4, cov[(posOf k).val]'(by have := (posOf k).isLt; simpa [cov]) = ms k := by
    intro k
    have ha' : mx[ia]! = mx[ia]'(by omega) := getElem!_pos mx ia (by omega)
    have hb' : mx[ib]! = mx[ib]'(by omega) := getElem!_pos mx ib (by omega)
    have hc' : mx[ic]! = mx[ic]'(by omega) := getElem!_pos mx ic (by omega)
    have hd' : mx[id]! = mx[id]'hdN := getElem!_pos mx id hdN
    rcases hmem_idx k with h | h | h | h
    · simp only [posOf, h, ↓reduceIte]; change mx[ia]! = ms k; rw [ha', show mx[ia]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show ib ≠ ia by omega, ↓reduceIte]; change mx[ib]! = ms k; rw [hb', show mx[ib]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show ic ≠ ia by omega, show ic ≠ ib by omega, ↓reduceIte]; change mx[ic]! = ms k; rw [hc', show mx[ic]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show id ≠ ia by omega, show id ≠ ib by omega, show id ≠ ic by omega, ↓reduceIte]; change mx[id]! = ms k; rw [hd', show mx[id]'hdN = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
  have hpos_inj : Function.Injective posOf := by
    intro u v huv
    apply hm_inj
    rw [← hpos_eq u, ← hpos_eq v]
    congr 1; exact Fin.val_eq_of_eq huv
  let p0 := posOf 0; let p1 := posOf 1; let p2 := posOf 2; let p3 := posOf 3
  have hp01 : p0.val ≠ p1.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  have hp20 : p2.val ≠ p0.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  have hp21 : p2.val ≠ p1.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  have hp30 : p3.val ≠ p0.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  have hp31 : p3.val ≠ p1.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  have hp32 : p3.val ≠ p2.val := Fin.val_ne_of_ne (fun h => by have := hpos_inj h; contradiction)
  let restMask := (List.range cov.length).foldl (fun acc t =>
    if t == p0.val || t == p1.val || t == p2.val then acc else acc ||| cov[t]!.2.2) 0
  have hperm_mem : (m1, m2, m3, restMask) ∈ BoolCheck.perms3 cov := by
    have hmem := mem_perms3 (xs := cov) (i := p0.val) (j := p1.val) (k := p2.val)
      (by simp [cov]) (by simp [cov]) (by simp [cov])
      hp01 hp20 hp21
    have hc0 : cov[p0.val]! = m1 := by rw [getElem!_pos cov p0.val (by simp [cov])]; exact hpos_eq 0
    have hc1 : cov[p1.val]! = m2 := by rw [getElem!_pos cov p1.val (by simp [cov])]; exact hpos_eq 1
    have hc2 : cov[p2.val]! = m3 := by rw [getElem!_pos cov p2.val (by simp [cov])]; exact hpos_eq 2
    simpa [hc0, hc1, hc2, restMask] using hmem
  have hm4_sub_rest : sigOfMask m4.2.2 ⊆ sigOfMask restMask := by
    have hfold := (foldl_or_sub (n := cov.length)
      (P := fun t => t == p0.val || t == p1.val || t == p2.val) (f := fun t => cov[t]!.2.2) 0).2 p3.val
      (by simp [cov]) (by simp [hp30, hp31, hp32])
    have hc3 : cov[p3.val]! = m4 := by rw [getElem!_pos cov p3.val (by simp [cov])]; exact hpos_eq 3
    simpa [hc3, restMask] using hfold
  have hcov_rem : sigOfMask (req &&& (BoolCheck.full25 ^^^ restMask)) ⊆
      sigOfMask (BoolCheck.rectM r1.val c1.val) ∪ sigOfMask (BoolCheck.rectM r2.val c2.val) ∪
      sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask L := by
    intro p hp
    rw [← sigOfMask_diff] at hp
    rcases hcov4 hp.1 with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact (hp.2 (hm4_sub_rest (hm_sub4 h))).elim
  have hrect_z1 : ∀ x : Fin 32, BoolCheck.rectM 0 x.val = 0 := by decide
  have hrect_z2 : ∀ x : Fin 32, BoolCheck.rectM x.val 0 = 0 := by decide
  have hr1ne : r1.val ≠ 0 := fun h => hne_rect 0 (by dsimp; rw [h]; exact hrect_z1 c1)
  have hc1ne : c1.val ≠ 0 := fun h => hne_rect 0 (by dsimp; rw [h]; exact hrect_z2 r1)
  have hr2ne : r2.val ≠ 0 := fun h => hne_rect 1 (by dsimp; rw [h]; exact hrect_z1 c2)
  have hc2ne : c2.val ≠ 0 := fun h => hne_rect 1 (by dsimp; rw [h]; exact hrect_z2 r2)
  have htuple : BoolCheck.test3FormTuple req A L m1 m2 m3 restMask = true := by
    rcases hor with ⟨hr12, hr13, hc3, hsubA⟩ | ⟨hc12, hc13, hr3, hsubA⟩
    · exact test3FormTuple_of_row hreq ⟨(hms_prop 0).1, (hms_prop 0).2.1, (hms_prop 0).2.2.1⟩
        ⟨(hms_prop 1).1, (hms_prop 1).2.1, (hms_prop 1).2.2.1⟩
        ⟨(hms_prop 2).1, (hms_prop 2).2.1, (hms_prop 2).2.2.1⟩
        r1 c1 r2 c2 r3 c3 hr1ne hc1ne hr2ne hc2ne s1r s1c s2r s2c s3r s3c hr12 hr13 hc3 hsubA hcov_rem
    · exact test3FormTuple_of_col hreq ⟨(hms_prop 0).1, (hms_prop 0).2.1, (hms_prop 0).2.2.1⟩
        ⟨(hms_prop 1).1, (hms_prop 1).2.1, (hms_prop 1).2.2.1⟩
        ⟨(hms_prop 2).1, (hms_prop 2).2.1, (hms_prop 2).2.2.1⟩
        r1 c1 r2 c2 r3 c3 hr1ne hc1ne hr2ne hc2ne s1r s1c s2r s2c s3r s3c hc12 hc13 hr3 hsubA hcov_rem
  simp only [BoolCheck.noThreeForm4B, Bool.not_eq_true', List.any_eq_false] at hno
  exact (hno cov hcov_mem) (by simp only [List.any_eq_true]; exact ⟨(m1, m2, m3, restMask), hperm_mem, htuple⟩)

end End3
end P69733

namespace BoolCheck

def okPair (T M : Nat) (isRow : Bool) (i j ci cj : Nat) : Bool :=
  ((ci &&& (7 ^^^ cj)) != 0 || pleM T M isRow i j) &&
  ((cj &&& (7 ^^^ ci)) != 0 || pleM T M isRow j i)

def noEmbed3B (T M : Nat) (isRow : Bool) : Bool :=
  !(List.range 8).any (fun c0 =>
    (List.range 8).any (fun c1 => okPair T M isRow 0 1 c0 c1 &&
      (List.range 8).any (fun c2 => okPair T M isRow 0 2 c0 c2 && okPair T M isRow 1 2 c1 c2 &&
        (List.range 8).any (fun c3 => okPair T M isRow 0 3 c0 c3 && okPair T M isRow 1 3 c1 c3 && okPair T M isRow 2 3 c2 c3 &&
          (List.range 8).any (fun c4 => okPair T M isRow 0 4 c0 c4 && okPair T M isRow 1 4 c1 c4 && okPair T M isRow 2 4 c2 c4 && okPair T M isRow 3 4 c3 c4)))))

def posM : Nat := P69733.maskOfRows [21, 13, 10, 6, 1]
def negM : Nat := full25 ^^^ posM

end BoolCheck

namespace P69733

section End4

def mask3 (f : Finset (Fin 3)) : Nat :=
  (if (0 : Fin 3) ∈ f then 1 else 0) +
  (if (1 : Fin 3) ∈ f then 2 else 0) +
  (if (2 : Fin 3) ∈ f then 4 else 0)

lemma mask3_lt8 (f : Finset (Fin 3)) : mask3 f < 8 := by
  dsimp [mask3]; split_ifs <;> omega

lemma mask3_sub_iff (f g : Finset (Fin 3)) :
    (mask3 f &&& (7 ^^^ mask3 g)) = 0 ↔ f ⊆ g := by
  have h1 : ∀ a b : Fin 8, (a.val &&& (7 ^^^ b.val) = 0 ↔ ∀ t : Fin 3, Nat.testBit a.val t.val = true → Nat.testBit b.val t.val = true) := by decide
  have hf : ∀ t : Fin 3, Nat.testBit (mask3 f) t.val = true ↔ t ∈ f := fun t => by
    fin_cases t <;> simp only [mask3] <;>
      (by_cases h0 : (0 : Fin 3) ∈ f <;> by_cases h1 : (1 : Fin 3) ∈ f <;> by_cases h2 : (2 : Fin 3) ∈ f <;> simp [h0, h1, h2] <;> decide)
  have hg : ∀ t : Fin 3, Nat.testBit (mask3 g) t.val = true ↔ t ∈ g := fun t => by
    fin_cases t <;> simp only [mask3] <;>
      (by_cases h0 : (0 : Fin 3) ∈ g <;> by_cases h1 : (1 : Fin 3) ∈ g <;> by_cases h2 : (2 : Fin 3) ∈ g <;> simp [h0, h1, h2] <;> decide)
  rw [h1 ⟨mask3 f, mask3_lt8 f⟩ ⟨mask3 g, mask3_lt8 g⟩]
  constructor
  · intro h t ht; exact (hg t).mp (h t ((hf t).mpr ht))
  · intro h t ht; exact (hg t).mpr (h ((hf t).mp ht))

lemma noAxis_of_noEmbed3B {T M : Nat} {isRow : Bool}
    (h : BoolCheck.noEmbed3B T M isRow = true) :
    NoAxisCode (PartialLE isRow (sigOfMask T) (sigOfMask M)) := by
  classical
  intro S low
  have hcard : Fintype.card ↥S ≤ Fintype.card (Fin 3) := by simpa using low
  obtain ⟨embed⟩ : Nonempty (↥S ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let code (i : Fin 5) : Finset (Fin 3) := (Finset.univ.filter (fun s : ↥S => i ∈ (s : Axis))).map embed
  let c (i : Fin 5) : Nat := mask3 (code i)
  have hsub_imp : ∀ i j : Fin 5, (c i &&& (7 ^^^ c j)) = 0 → ∀ a ∈ S, i ∈ a → j ∈ a := by
    intro i j hij a ha hi
    have hsub : code i ⊆ code j := (mask3_sub_iff (code i) (code j)).mp hij
    have hi' : (⟨a, ha⟩ : ↥S) ∈ Finset.univ.filter (fun s : ↥S => i ∈ (s : Axis)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨t, ht, eq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map_of_mem embed hi'))
    simpa only [embed.injective eq] using (Finset.mem_filter.mp ht).2
  by_cases hgood : ∃ i j, ¬ PartialLE isRow (sigOfMask T) (sigOfMask M) i j ∧ ∀ a ∈ S, i ∈ a → j ∈ a
  · exact hgood
  · exfalso
    have hno : ∀ i j, (∀ a ∈ S, i ∈ a → j ∈ a) → PartialLE isRow (sigOfMask T) (sigOfMask M) i j := by
      intro i j ha; by_contra hn; exact hgood ⟨i, j, hn, ha⟩
    have hok : ∀ i j : Fin 5, BoolCheck.okPair T M isRow i.val j.val (c i) (c j) = true := by
      intro i j
      simp only [BoolCheck.okPair, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
      constructor
      · by_cases hij : (c i &&& (7 ^^^ c j)) = 0
        · right; exact (ple_iff_pleM isRow T M i j).mp (hno i j (hsub_imp i j hij))
        · left; exact hij
      · by_cases hji : (c j &&& (7 ^^^ c i)) = 0
        · right; exact (ple_iff_pleM isRow T M j i).mp (hno j i (hsub_imp j i hji))
        · left; exact hji
    have hfail : (List.range 8).any (fun c0 =>
      (List.range 8).any (fun c1 => BoolCheck.okPair T M isRow 0 1 c0 c1 &&
        (List.range 8).any (fun c2 => BoolCheck.okPair T M isRow 0 2 c0 c2 && BoolCheck.okPair T M isRow 1 2 c1 c2 &&
          (List.range 8).any (fun c3 => BoolCheck.okPair T M isRow 0 3 c0 c3 && BoolCheck.okPair T M isRow 1 3 c1 c3 && BoolCheck.okPair T M isRow 2 3 c2 c3 &&
            (List.range 8).any (fun c4 => BoolCheck.okPair T M isRow 0 4 c0 c4 && BoolCheck.okPair T M isRow 1 4 c1 c4 && BoolCheck.okPair T M isRow 2 4 c2 c4 && BoolCheck.okPair T M isRow 3 4 c3 c4))))) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact ⟨c 0, mask3_lt8 _, c 1, mask3_lt8 _, ⟨hok 0 1, c 2, mask3_lt8 _, ⟨⟨hok 0 2, hok 1 2⟩,
        c 3, mask3_lt8 _, ⟨⟨⟨hok 0 3, hok 1 3⟩, hok 2 3⟩,
          c 4, mask3_lt8 _, ⟨⟨⟨hok 0 4, hok 1 4⟩, hok 2 4⟩, hok 3 4⟩⟩⟩⟩⟩
    simp [BoolCheck.noEmbed3B, hfail] at h

lemma noThreeForm5_of_B {A : Nat} (hA : A ≤ BoolCheck.full25)
    (hmax : BoolCheck.allRectsInMaxB A 0 = true)
    (hfool : Fooling 5 (sigOfMask A) (sigOfMask A))
    (hno : BoolCheck.noThreeForm5B A A 0 = true)
    {S : Sig} (htf : ThreeForm (sigOfMask A) (sigOfMask 0) S)
    (e1 e2 f1 f2 : Axis) (he : e1 ×ˢ e2 ⊆ sigOfMask A) (hf : f1 ×ˢ f2 ⊆ sigOfMask A)
    (hcov : sigOfMask A ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2)) : False := by
  have hL : (0 : Nat) = 0 ∨ (∃ rL < 31, (0 : Nat) = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, (0 : Nat) = BoolCheck.colCylM cL) := Or.inl rfl
  obtain ⟨r1, c1, r2, c2, r3, c3, s1, s2, s3, hscov, hor⟩ := threeForm_split hL htf
  obtain ⟨re1, hre1⟩ := bitsOfAxis e1
  obtain ⟨ce1, hce1⟩ := bitsOfAxis e2
  obtain ⟨rf1, hrf1⟩ := bitsOfAxis f1
  obtain ⟨cf1, hcf1⟩ := bitsOfAxis f2
  have se1 : BoolCheck.isSubM (BoolCheck.rectM re1.val ce1.val) (A &&& (BoolCheck.full25 ^^^ 0)) = true := by
    rw [← sigOfMask_sub_iff (rectM_le re1 ce1), ← rectM_eq re1 ce1, ← hre1, ← hce1, ← sigOfMask_diff, sigOfMask_zero, Set.sdiff_empty]
    exact he
  have sf1 : BoolCheck.isSubM (BoolCheck.rectM rf1.val cf1.val) (A &&& (BoolCheck.full25 ^^^ 0)) = true := by
    rw [← sigOfMask_sub_iff (rectM_le rf1 cf1), ← rectM_eq rf1 cf1, ← hrf1, ← hcf1, ← sigOfMask_diff, sigOfMask_zero, Set.sdiff_empty]
    exact hf
  have hcov5 : sigOfMask A ⊆ sigOfMask (BoolCheck.rectM r1.val c1.val) ∪
      sigOfMask (BoolCheck.rectM r2.val c2.val) ∪ sigOfMask (BoolCheck.rectM r3.val c3.val) ∪
      sigOfMask (BoolCheck.rectM re1.val ce1.val) ∪ sigOfMask (BoolCheck.rectM rf1.val cf1.val) := by
    intro p hp
    have hpL : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
    rcases hcov hp with (hpS | hpE) | hpF
    · rcases hscov ⟨hpS, hpL⟩ with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
    · have hpE' : p ∈ sigOfMask (BoolCheck.rectM re1.val ce1.val) := by
        rw [← rectM_eq, ← hre1, ← hce1]; exact hpE
      exact Or.inl (Or.inr hpE')
    · have hpF' : p ∈ sigOfMask (BoolCheck.rectM rf1.val cf1.val) := by
        rw [← rectM_eq, ← hrf1, ← hcf1]; exact hpF
      exact Or.inr hpF'
  have subA_of_subDiff : ∀ x, BoolCheck.isSubM x (A &&& (BoolCheck.full25 ^^^ 0)) = true →
      sigOfMask x ⊆ sigOfMask A := by
    intro x hx
    have := sigOfMask_sub hx
    rw [← sigOfMask_diff, sigOfMask_zero, Set.sdiff_empty] at this
    exact this
  have hne_rect : ∀ (i : Fin 5),
      let rc : Fin 32 × Fin 32 := ![(r1, c1), (r2, c2), (r3, c3), (re1, ce1), (rf1, cf1)] i
      BoolCheck.rectM rc.1.val rc.2.val ≠ 0 := by
    intro i rc h0
    have hz : sigOfMask (BoolCheck.rectM rc.1.val rc.2.val) = ∅ := by simp [h0, sigOfMask_zero]
    let rcArr : Fin 5 → Fin 32 × Fin 32 := ![(r1, c1), (r2, c2), (r3, c3), (re1, ce1), (rf1, cf1)]
    have kill4_idx : ∀ (x0 x1 x2 x3 : Fin 5),
        sigOfMask (BoolCheck.rectM (rcArr x0).1.val (rcArr x0).2.val) ⊆ sigOfMask A →
        sigOfMask (BoolCheck.rectM (rcArr x1).1.val (rcArr x1).2.val) ⊆ sigOfMask A →
        sigOfMask (BoolCheck.rectM (rcArr x2).1.val (rcArr x2).2.val) ⊆ sigOfMask A →
        sigOfMask (BoolCheck.rectM (rcArr x3).1.val (rcArr x3).2.val) ⊆ sigOfMask A →
        (∀ p ∈ sigOfMask A,
          p ∈ sigOfMask (BoolCheck.rectM (rcArr x0).1.val (rcArr x0).2.val) ∨
          p ∈ sigOfMask (BoolCheck.rectM (rcArr x1).1.val (rcArr x1).2.val) ∨
          p ∈ sigOfMask (BoolCheck.rectM (rcArr x2).1.val (rcArr x2).2.val) ∨
          p ∈ sigOfMask (BoolCheck.rectM (rcArr x3).1.val (rcArr x3).2.val)) → False := by
      intro x0 x1 x2 x3 q0 q1 q2 q3 qcov
      refine fooling_no_4 hfool
        (setBits (rcArr x0).1.val) (setBits (rcArr x0).2.1)
        (setBits (rcArr x1).1.val) (setBits (rcArr x1).2.1)
        (setBits (rcArr x2).1.val) (setBits (rcArr x2).2.1)
        (setBits (rcArr x3).1.val) (setBits (rcArr x3).2.1)
        (by rw [rectM_eq]; exact q0) (by rw [rectM_eq]; exact q1)
        (by rw [rectM_eq]; exact q2) (by rw [rectM_eq]; exact q3) (fun p hp => ?_)
      rcases qcov p hp with h | h | h | h
      · rw [← rectM_eq] at h; exact Or.inl (Or.inl (Or.inl h))
      · rw [← rectM_eq] at h; exact Or.inl (Or.inl (Or.inr h))
      · rw [← rectM_eq] at h; exact Or.inl (Or.inr h)
      · rw [← rectM_eq] at h; exact Or.inr h
    have qs : ∀ k : Fin 5,
        sigOfMask (BoolCheck.rectM (rcArr k).1.val (rcArr k).2.val) ⊆ sigOfMask A := fun k => by
      fin_cases k
      · exact subA_of_subDiff _ s1
      · exact subA_of_subDiff _ s2
      · exact subA_of_subDiff _ s3
      · exact subA_of_subDiff _ se1
      · exact subA_of_subDiff _ sf1
    fin_cases i <;> dsimp [rc] at hz
    · refine kill4_idx 1 2 3 4 (qs 1) (qs 2) (qs 3) (qs 4) (fun p hp => ?_)
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · rw [hz] at h; exact h.elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · refine kill4_idx 0 2 3 4 (qs 0) (qs 2) (qs 3) (qs 4) (fun p hp => ?_)
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl h
      · rw [hz] at h; exact h.elim
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · refine kill4_idx 0 1 3 4 (qs 0) (qs 1) (qs 3) (qs 4) (fun p hp => ?_)
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [hz] at h; exact h.elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · refine kill4_idx 0 1 2 4 (qs 0) (qs 1) (qs 2) (qs 4) (fun p hp => ?_)
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [hz] at h; exact h.elim
      · exact Or.inr (Or.inr (Or.inr h))
    · refine kill4_idx 0 1 2 3 (qs 0) (qs 1) (qs 2) (qs 3) (fun p hp => ?_)
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · rw [hz] at h; exact h.elim
  let mx := BoolCheck.computeMaxRects (A &&& (BoolCheck.full25 ^^^ 0))
  obtain ⟨m1, hm1, s1r, s1c⟩ := allRectsInMax_spec hmax r1 c1 s1 (hne_rect 0)
  obtain ⟨m2, hm2, s2r, s2c⟩ := allRectsInMax_spec hmax r2 c2 s2 (hne_rect 1)
  obtain ⟨m3, hm3, s3r, s3c⟩ := allRectsInMax_spec hmax r3 c3 s3 (hne_rect 2)
  obtain ⟨m4, hm4, s4r, s4c⟩ := allRectsInMax_spec hmax re1 ce1 se1 (hne_rect 3)
  obtain ⟨m5, hm5, s5r, s5c⟩ := allRectsInMax_spec hmax rf1 cf1 sf1 (hne_rect 4)
  let ms : Fin 5 → Nat × Nat × Nat := ![m1, m2, m3, m4, m5]
  have hms_mem : ∀ i, ms i ∈ mx := fun i => by fin_cases i <;> assumption
  have hms_prop : ∀ i, (ms i).1 < 32 ∧ (ms i).2.1 < 32 ∧ (ms i).2.2 = BoolCheck.rectM (ms i).1 (ms i).2.1 ∧
      BoolCheck.isSubM (ms i).2.2 (A &&& (BoolCheck.full25 ^^^ 0)) = true := fun i => maxRects_mem (hms_mem i)
  have sub_m : ∀ (r c : Fin 32) {m : Nat × Nat × Nat},
      m.1 < 32 → m.2.1 < 32 → m.2.2 = BoolCheck.rectM m.1 m.2.1 →
      setBits r.val ⊆ setBits m.1 → setBits c.val ⊆ setBits m.2.1 →
      sigOfMask (BoolCheck.rectM r.val c.val) ⊆ sigOfMask m.2.2 := by
    intro r c m h1 h2 h3 hr hc
    rw [h3, ← rectM_eq r c, ← rectM_eq ⟨m.1, h1⟩ ⟨m.2.1, h2⟩]
    exact Set.prod_mono hr hc
  have hm_sub1 := sub_m r1 c1 (hms_prop 0).1 (hms_prop 0).2.1 (hms_prop 0).2.2.1 s1r s1c
  have hm_sub2 := sub_m r2 c2 (hms_prop 1).1 (hms_prop 1).2.1 (hms_prop 1).2.2.1 s2r s2c
  have hm_sub3 := sub_m r3 c3 (hms_prop 2).1 (hms_prop 2).2.1 (hms_prop 2).2.2.1 s3r s3c
  have hm_sub4 := sub_m re1 ce1 (hms_prop 3).1 (hms_prop 3).2.1 (hms_prop 3).2.2.1 s4r s4c
  have hm_sub5 := sub_m rf1 cf1 (hms_prop 4).1 (hms_prop 4).2.1 (hms_prop 4).2.2.1 s5r s5c
  have hm_inj : Function.Injective ms := by
    intro i j hij
    by_contra hne
    have hcov_m : sigOfMask A ⊆ sigOfMask m1.2.2 ∪ sigOfMask m2.2.2 ∪ sigOfMask m3.2.2 ∪ sigOfMask m4.2.2 ∪ sigOfMask m5.2.2 := by
      intro p hp
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hm_sub1 h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hm_sub2 h))))
      · exact Or.inl (Or.inl (Or.inr (hm_sub3 h)))
      · exact Or.inl (Or.inr (hm_sub4 h))
      · exact Or.inr (hm_sub5 h)
    have hsub_m : ∀ k : Fin 5, setBits (ms k).1 ×ˢ setBits (ms k).2.1 ⊆ sigOfMask A := fun k => by
      rw [rectM_eq ⟨_, (hms_prop k).1⟩ ⟨_, (hms_prop k).2.1⟩, ← (hms_prop k).2.2.1]
      exact subA_of_subDiff _ (hms_prop k).2.2.2
    have hto_prod : ∀ k : Fin 5, sigOfMask (ms k).2.2 = setBits (ms k).1 ×ˢ setBits (ms k).2.1 := fun k => by
      rw [(hms_prop k).2.2.1, ← rectM_eq ⟨_, (hms_prop k).1⟩ ⟨_, (hms_prop k).2.1⟩]
    have kill4 : ∀ (a b c d : Fin 5), a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i ∧
        (∀ x : Fin 5, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = i) → False := by
      intro a b c d ⟨_, _, _, _, hall⟩
      refine fooling_no_4 hfool (setBits (ms a).1) (setBits (ms a).2.1)
        (setBits (ms b).1) (setBits (ms b).2.1) (setBits (ms c).1) (setBits (ms c).2.1)
        (setBits (ms d).1) (setBits (ms d).2.1)
        (hsub_m a) (hsub_m b) (hsub_m c) (hsub_m d) (fun p hp => ?_)
      have hm_eq : sigOfMask (ms i).2.2 = sigOfMask (ms j).2.2 := by rw [hij]
      have h0 : p ∈ sigOfMask (ms 0).2.2 ∨ p ∈ sigOfMask (ms 1).2.2 ∨ p ∈ sigOfMask (ms 2).2.2 ∨
          p ∈ sigOfMask (ms 3).2.2 ∨ p ∈ sigOfMask (ms 4).2.2 := by
        rcases hcov_m hp with (((h | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hin : ∃ x : Fin 5, p ∈ sigOfMask (ms x).2.2 := by
        rcases h0 with h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
      obtain ⟨x, hx⟩ := hin
      have hx' : ∃ y : Fin 5, y ≠ i ∧ p ∈ sigOfMask (ms y).2.2 := by
        by_cases hxi : x = i
        · subst hxi; exact ⟨j, Ne.symm hne, hm_eq ▸ hx⟩
        · exact ⟨x, hxi, hx⟩
      obtain ⟨y, hyi, hy⟩ := hx'
      rw [hto_prod y] at hy
      rcases hall y with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hy))
      · exact Or.inl (Or.inl (Or.inr hy))
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hy
      · exact (hyi rfl).elim
    fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
    · exact kill4 1 2 3 4 (by decide)
    · exact kill4 1 2 3 4 (by decide)
    · exact kill4 1 2 3 4 (by decide)
    · exact kill4 1 2 3 4 (by decide)
    · exact kill4 0 2 3 4 (by decide)
    · exact kill4 0 2 3 4 (by decide)
    · exact kill4 0 2 3 4 (by decide)
    · exact kill4 0 2 3 4 (by decide)
    · exact kill4 0 1 3 4 (by decide)
    · exact kill4 0 1 3 4 (by decide)
    · exact kill4 0 1 3 4 (by decide)
    · exact kill4 0 1 3 4 (by decide)
    · exact kill4 0 1 2 4 (by decide)
    · exact kill4 0 1 2 4 (by decide)
    · exact kill4 0 1 2 4 (by decide)
    · exact kill4 0 1 2 4 (by decide)
    · exact kill4 0 1 2 3 (by decide)
    · exact kill4 0 1 2 3 (by decide)
    · exact kill4 0 1 2 3 (by decide)
    · exact kill4 0 1 2 3 (by decide)
  let idx (i : Fin 5) : Nat := mx.findIdx (fun y => decide (y = ms i))
  have hidx_lt : ∀ i, idx i < mx.length := fun i => (list_mem_findIdx mx (hms_mem i)).1
  have hidx_eq : ∀ i, mx[idx i]'(hidx_lt i) = ms i := fun i => (list_mem_findIdx mx (hms_mem i)).2
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    apply hm_inj
    rw [← hidx_eq i, ← hidx_eq j]
    congr 1
  obtain ⟨ia, ib, ic, id, ie, hab, hbc, hcd, hde, heN, hmem_idx⟩ := sort_distinct5 idx hidx_inj hidx_lt
  let cov := [mx[ia]!, mx[ib]!, mx[ic]!, mx[id]!, mx[ie]!]
  have ha' : mx[ia]! = mx[ia]'(by omega) := getElem!_pos mx ia (by omega)
  have hb' : mx[ib]! = mx[ib]'(by omega) := getElem!_pos mx ib (by omega)
  have hc' : mx[ic]! = mx[ic]'(by omega) := getElem!_pos mx ic (by omega)
  have hd' : mx[id]! = mx[id]'(by omega) := getElem!_pos mx id (by omega)
  have he' : mx[ie]! = mx[ie]'heN := getElem!_pos mx ie heN
  have hcov_sub : BoolCheck.isSubM A (mx[ia]!.2.2 ||| mx[ib]!.2.2 ||| mx[ic]!.2.2 ||| mx[id]!.2.2 ||| mx[ie]!.2.2) = true := by
    rw [← sigOfMask_sub_iff hA]
    repeat rw [← sigOfMask_union]
    intro p hp
    have hcov_m : p ∈ sigOfMask (ms 0).2.2 ∨ p ∈ sigOfMask (ms 1).2.2 ∨ p ∈ sigOfMask (ms 2).2.2 ∨
        p ∈ sigOfMask (ms 3).2.2 ∨ p ∈ sigOfMask (ms 4).2.2 := by
      rcases hcov5 hp with (((h | h) | h) | h) | h
      · exact Or.inl (hm_sub1 h)
      · exact Or.inr (Or.inl (hm_sub2 h))
      · exact Or.inr (Or.inr (Or.inl (hm_sub3 h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hm_sub4 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hm_sub5 h))))
    have hin : ∀ k : Fin 5, ms k = mx[ia]! ∨ ms k = mx[ib]! ∨ ms k = mx[ic]! ∨ ms k = mx[id]! ∨ ms k = mx[ie]! := fun k => by
      rw [← hidx_eq k]
      rcases hmem_idx k with h | h | h | h | h
      · left; rw [ha']; congr 1
      · right; left; rw [hb']; congr 1
      · right; right; left; rw [hc']; congr 1
      · right; right; right; left; rw [hd']; congr 1
      · right; right; right; right; rw [he']; congr 1
    rcases hcov_m with h | h | h | h | h
    · rcases hin 0 with e | e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 1 with e | e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 2 with e | e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 3 with e | e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hin 4 with e | e | e | e | e <;> rw [e] at h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hcov_mem : cov ∈ BoolCheck.covers5 mx A := mem_covers5 hab hbc hcd hde heN hcov_sub
  let posOf (k : Fin 5) : Fin 5 :=
    if idx k = ia then 0 else if idx k = ib then 1 else if idx k = ic then 2 else if idx k = id then 3 else 4
  have hpos_eq : ∀ k : Fin 5, cov[(posOf k).val]'(by have := (posOf k).isLt; simpa [cov]) = ms k := by
    intro k
    rcases hmem_idx k with h | h | h | h | h
    · simp only [posOf, h, ↓reduceIte]; change mx[ia]! = ms k; rw [ha', show mx[ia]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show ib ≠ ia by omega, ↓reduceIte]; change mx[ib]! = ms k; rw [hb', show mx[ib]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show ic ≠ ia by omega, show ic ≠ ib by omega, ↓reduceIte]; change mx[ic]! = ms k; rw [hc', show mx[ic]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show id ≠ ia by omega, show id ≠ ib by omega, show id ≠ ic by omega, ↓reduceIte]; change mx[id]! = ms k; rw [hd', show mx[id]'(by omega) = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
    · simp only [posOf, h, show ie ≠ ia by omega, show ie ≠ ib by omega, show ie ≠ ic by omega, show ie ≠ id by omega, ↓reduceIte]; change mx[ie]! = ms k; rw [he', show mx[ie]'heN = mx[idx k]'(hidx_lt k) from by congr 1; exact h.symm, hidx_eq k]
  have hpos_inj : Function.Injective posOf := by
    intro u v huv
    apply hm_inj
    rw [← hpos_eq u, ← hpos_eq v]
    congr 1; exact Fin.val_eq_of_eq huv
  let p0 := posOf 0; let p1 := posOf 1; let p2 := posOf 2; let p3 := posOf 3; let p4 := posOf 4
  have hpos_ne : ∀ {u v : Fin 5}, u ≠ v → (posOf u).val ≠ (posOf v).val := fun huv h => huv (hpos_inj (Fin.ext h))
  have hp01 : p0.val ≠ p1.val := hpos_ne (by decide)
  have hp20 : p2.val ≠ p0.val := hpos_ne (by decide)
  have hp21 : p2.val ≠ p1.val := hpos_ne (by decide)
  have hp30 : p3.val ≠ p0.val := hpos_ne (by decide)
  have hp31 : p3.val ≠ p1.val := hpos_ne (by decide)
  have hp32 : p3.val ≠ p2.val := hpos_ne (by decide)
  have hp40 : p4.val ≠ p0.val := hpos_ne (by decide)
  have hp41 : p4.val ≠ p1.val := hpos_ne (by decide)
  have hp42 : p4.val ≠ p2.val := hpos_ne (by decide)
  let restMask := (List.range cov.length).foldl (fun acc t =>
    if t == p0.val || t == p1.val || t == p2.val then acc else acc ||| cov[t]!.2.2) 0
  have hperm_mem : (m1, m2, m3, restMask) ∈ BoolCheck.perms3 cov := by
    have hmem := mem_perms3 (xs := cov) (i := p0.val) (j := p1.val) (k := p2.val)
      (by simp [cov]) (by simp [cov]) (by simp [cov]) hp01 hp20 hp21
    have hc0 : cov[p0.val]! = m1 := by rw [getElem!_pos cov p0.val (by simp [cov])]; exact hpos_eq 0
    have hc1 : cov[p1.val]! = m2 := by rw [getElem!_pos cov p1.val (by simp [cov])]; exact hpos_eq 1
    have hc2 : cov[p2.val]! = m3 := by rw [getElem!_pos cov p2.val (by simp [cov])]; exact hpos_eq 2
    simpa [hc0, hc1, hc2, restMask] using hmem
  have hm4_sub_rest : sigOfMask m4.2.2 ⊆ sigOfMask restMask := by
    have hfold := (foldl_or_sub (n := cov.length)
      (P := fun t => t == p0.val || t == p1.val || t == p2.val) (f := fun t => cov[t]!.2.2) 0).2 p3.val
      (by simp [cov]) (by simp [hp30, hp31, hp32])
    have hc3 : cov[p3.val]! = m4 := by rw [getElem!_pos cov p3.val (by simp [cov])]; exact hpos_eq 3
    simpa [hc3, restMask] using hfold
  have hm5_sub_rest : sigOfMask m5.2.2 ⊆ sigOfMask restMask := by
    have hfold := (foldl_or_sub (n := cov.length)
      (P := fun t => t == p0.val || t == p1.val || t == p2.val) (f := fun t => cov[t]!.2.2) 0).2 p4.val
      (by simp [cov]) (by simp [hp40, hp41, hp42])
    have hc4 : cov[p4.val]! = m5 := by rw [getElem!_pos cov p4.val (by simp [cov])]; exact hpos_eq 4
    simpa [hc4, restMask] using hfold
  have hcov_rem : sigOfMask (A &&& (BoolCheck.full25 ^^^ restMask)) ⊆
      sigOfMask (BoolCheck.rectM r1.val c1.val) ∪ sigOfMask (BoolCheck.rectM r2.val c2.val) ∪
      sigOfMask (BoolCheck.rectM r3.val c3.val) ∪ sigOfMask 0 := by
    intro p hp
    rw [← sigOfMask_diff] at hp
    rcases hcov5 hp.1 with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact (hp.2 (hm4_sub_rest (hm_sub4 h))).elim
    · exact (hp.2 (hm5_sub_rest (hm_sub5 h))).elim
  have hrect_z1 : ∀ x : Fin 32, BoolCheck.rectM 0 x.val = 0 := by decide
  have hrect_z2 : ∀ x : Fin 32, BoolCheck.rectM x.val 0 = 0 := by decide
  have hr1ne : r1.val ≠ 0 := fun h => hne_rect 0 (by dsimp; rw [h]; exact hrect_z1 c1)
  have hc1ne : c1.val ≠ 0 := fun h => hne_rect 0 (by dsimp; rw [h]; exact hrect_z2 r1)
  have hr2ne : r2.val ≠ 0 := fun h => hne_rect 1 (by dsimp; rw [h]; exact hrect_z1 c2)
  have hc2ne : c2.val ≠ 0 := fun h => hne_rect 1 (by dsimp; rw [h]; exact hrect_z2 r2)
  have htuple : BoolCheck.test3FormTuple A A 0 m1 m2 m3 restMask = true := by
    rcases hor with ⟨hr12, hr13, hc3, hsubA⟩ | ⟨hc12, hc13, hr3, hsubA⟩
    · exact test3FormTuple_of_row hA ⟨(hms_prop 0).1, (hms_prop 0).2.1, (hms_prop 0).2.2.1⟩
        ⟨(hms_prop 1).1, (hms_prop 1).2.1, (hms_prop 1).2.2.1⟩
        ⟨(hms_prop 2).1, (hms_prop 2).2.1, (hms_prop 2).2.2.1⟩
        r1 c1 r2 c2 r3 c3 hr1ne hc1ne hr2ne hc2ne s1r s1c s2r s2c s3r s3c hr12 hr13 hc3 hsubA hcov_rem
    · exact test3FormTuple_of_col hA ⟨(hms_prop 0).1, (hms_prop 0).2.1, (hms_prop 0).2.2.1⟩
        ⟨(hms_prop 1).1, (hms_prop 1).2.1, (hms_prop 1).2.2.1⟩
        ⟨(hms_prop 2).1, (hms_prop 2).2.1, (hms_prop 2).2.2.1⟩
        r1 c1 r2 c2 r3 c3 hr1ne hc1ne hr2ne hc2ne s1r s1c s2r s2c s3r s3c hc12 hc13 hr3 hsubA hcov_rem
  simp only [BoolCheck.noThreeForm5B, Bool.not_eq_true', List.any_eq_false] at hno
  exact (hno cov hcov_mem) (by simp only [List.any_eq_true]; exact ⟨(m1, m2, m3, restMask), hperm_mem, htuple⟩)

lemma fooling_le3_kill {A S L : Sig} (hf : Fooling 4 A S) (hdisj : S ∩ L = ∅)
    (a1 b1 a2 b2 a3 b3 : Axis) (s1 : a1 ×ˢ b1 ⊆ A) (s2 : a2 ×ˢ b2 ⊆ A) (s3 : a3 ×ˢ b3 ⊆ A)
    (hcov : S ⊆ (a1 ×ˢ b1) ∪ (a2 ×ˢ b2) ∪ (a3 ×ˢ b3) ∪ L) : False := by
  refine fooling_no_3 hf a1 b1 a2 b2 a3 b3 s1 s2 s3 (fun p hp => ?_)
  have hpL : p ∉ L := fun h => by
    have : p ∈ S ∩ L := ⟨hp, h⟩
    rw [hdisj] at this; exact this
  rcases hcov hp with ((h | h) | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · exact (hpL h).elim

lemma five_le3_kill {A L Sreq : Sig} (hl : OnlyLine A L) (hf : Fooling 4 A Sreq)
    (hdisj : Sreq ∩ L = ∅) (f : Formula) (hle : f.leafCount ≤ 5) (hsub : f.eval ⊆ A)
    (hcov : Sreq ⊆ f.eval) : False := by
  rcases five_cover_outside hl f hle hsub with ⟨a1, b1, a2, b2, s1, s2, cov⟩ | tf
  · refine fooling_le3_kill hf hdisj a1 b1 a2 b2 ∅ ∅ s1 s2 (by simp) (fun p hp => ?_)
    have hpL : p ∉ L := fun h => by
      have : p ∈ Sreq ∩ L := ⟨hp, h⟩
      rw [hdisj] at this; exact this
    rcases cov ⟨hcov hp, hpL⟩ with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
  · rcases tf with ⟨a1, b1, a2, b2, a3, b3, s1, s2, s3, cov, _⟩
    refine fooling_le3_kill hf hdisj a1 b1 a2 b2 a3 b3 s1 s2 s3 (fun p hp => ?_)
    by_cases hpL : p ∈ L
    · exact Or.inr hpL
    · rcases cov ⟨hcov hp, hpL⟩ with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)

lemma onlyLine_leaf1_sub {A L : Sig} (hl : OnlyLine A L) {f : Formula} (hf : f.leafCount = 1)
    (hsub : f.eval ⊆ A) : f.eval ⊆ L := by
  rcases leaf1_cases f hf with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact hl.1 a hsub
  · exact hl.2 b hsub

lemma rc_join_split (f : Formula) (hge : 2 ≤ f.leafCount) :
    ∃ op l r, f = .join op l r ∧ l.leafCount + r.leafCount = f.leafCount := by
  cases f with
  | row _ | col _ => simp [Formula.leafCount] at hge
  | join op l r => exact ⟨op, l, r, rfl, by simp [Formula.leafCount]⟩

lemma no_six_in_ext {A1 S1 A2 S2 L : Sig}
    (hl1 : OnlyLine A1 L) (hf1 : Fooling 4 A1 S1) (hd1 : S1 ∩ L = ∅)
    (hl2 : OnlyLine A2 L) (hf2 : Fooling 4 A2 S2) (hd2 : S2 ∩ L = ∅)
    (hcompA : S2 ⊆ A1ᶜ) (hcompS : A2ᶜ ⊆ S1)
    (s : Formula) (hle : s.leafCount ≤ 6) (hsub : s.eval ⊆ A1) (hcov : S1 ⊆ s.eval) : False := by
  by_cases h5 : s.leafCount ≤ 5
  · exact five_le3_kill hl1 hf1 hd1 s h5 hsub hcov
  · obtain ⟨op, l, r, rfl, hsum⟩ := rc_join_split s (by omega)
    have lp := l.leaf_pos; have rp := r.leaf_pos
    have kill_union : ∀ {A S : Sig}, OnlyLine A L → Fooling 4 A S → S ∩ L = ∅ →
        ∀ u v : Formula, u.leafCount + v.leafCount ≤ 6 → u.leafCount ≤ v.leafCount →
        u.eval ∪ v.eval ⊆ A → S ⊆ u.eval ∪ v.eval → False := by
      intro A S hl hf hd u v huv ulev hsub_uv hcov_uv
      have up := u.leaf_pos; have vp := v.leaf_pos
      by_cases hu1 : u.leafCount = 1
      · have huL := onlyLine_leaf1_sub hl hu1 (Set.subset_union_left.trans hsub_uv)
        refine five_le3_kill hl hf hd v (by omega) (Set.subset_union_right.trans hsub_uv) (fun p hp => ?_)
        have hpL : p ∉ L := fun h => by
          have : p ∈ S ∩ L := ⟨hp, h⟩; rw [hd] at this; exact this
        exact (hcov_uv hp).resolve_left (fun h => hpL (huL h))
      · have hu3 : u.leafCount ≤ 3 := by omega
        have hv4 : v.leafCount ≤ 4 := by omega
        obtain ⟨a1, b1, s1, c1⟩ := rc1_of_three hl u hu3 (Set.subset_union_left.trans hsub_uv)
        obtain ⟨a2, b2, a3, b3, s2, s3, c2⟩ := rc2_of_four hl v hv4 (Set.subset_union_right.trans hsub_uv)
        refine fooling_le3_kill hf hd a1 b1 a2 b2 a3 b3 s1 s2 s3 (fun p hp => ?_)
        by_cases hpL : p ∈ L
        · exact Or.inr hpL
        · rcases hcov_uv hp with hpU | hpV
          · exact Or.inl (Or.inl (Or.inl (c1 ⟨hpU, hpL⟩)))
          · rcases c2 ⟨hpV, hpL⟩ with h | h
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
    cases op
    · by_cases hlr : l.leafCount ≤ r.leafCount
      · exact kill_union hl1 hf1 hd1 l r (by omega) hlr hsub hcov
      · exact kill_union hl1 hf1 hd1 r l (by omega) (by omega)
          (by simpa [Formula.eval, Set.union_comm] using hsub) (by simpa [Formula.eval, Set.union_comm] using hcov)
    · have hc_sub : l.comp.eval ∪ r.comp.eval ⊆ A2 := by
        intro p hp
        by_contra hpA2
        have hpS1 : p ∈ S1 := hcompS hpA2
        have hps : p ∈ l.eval ∩ r.eval := hcov hpS1
        rw [Formula.comp_eval, Formula.comp_eval] at hp
        rcases hp with h | h
        · exact h hps.1
        · exact h hps.2
      have hc_cov : S2 ⊆ l.comp.eval ∪ r.comp.eval := by
        intro p hp
        have hpA1 : p ∉ A1 := hcompA hp
        have hps : p ∉ l.eval ∩ r.eval := fun h => hpA1 (hsub h)
        rw [Formula.comp_eval, Formula.comp_eval]
        by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        exact hps hnot
      have lceq : l.comp.leafCount = l.leafCount := Formula.comp_leaf l
      have rceq : r.comp.leafCount = r.leafCount := Formula.comp_leaf r
      by_cases hlr : l.comp.leafCount ≤ r.comp.leafCount
      · exact kill_union hl2 hf2 hd2 l.comp r.comp (by omega) hlr hc_sub hc_cov
      · exact kill_union hl2 hf2 hd2 r.comp l.comp (by omega) (by omega)
          (by simpa [Set.union_comm] using hc_sub) (by simpa [Set.union_comm] using hc_cov)

lemma xor_full25_le {X : Nat} (hX : X ≤ BoolCheck.full25) : BoolCheck.full25 ^^^ X ≤ BoolCheck.full25 := by
  have hlt : BoolCheck.full25 < 2 ^ 25 := by decide
  have hx : X < 2 ^ 25 := lt_of_le_of_lt hX hlt
  have hx2 : BoolCheck.full25 ^^^ X < 2 ^ 25 := Nat.xor_lt_two_pow hlt hx
  have hfull : BoolCheck.full25 = 2 ^ 25 - 1 := by decide
  omega

lemma sigOfMask_compl {X : Nat} : (sigOfMask X)ᶜ = sigOfMask (BoolCheck.full25 ^^^ X) := by
  ext p
  have hfull : ∀ k : Fin 25, Nat.testBit BoolCheck.full25 k.val = true := by decide
  have hk : 5 * p.1.val + p.2.val < 25 := by omega
  simp [sigOfMask, Nat.testBit_xor, hfull ⟨5 * p.1.val + p.2.val, hk⟩]

lemma sigOfMask_disj_diff {A B : Nat} : sigOfMask (A &&& (BoolCheck.full25 ^^^ B)) ∩ sigOfMask B = ∅ := by
  rw [← sigOfMask_diff]
  ext p; simp

lemma no_seven_residual_ex {T Tc M L : Nat}
    (hT : T ≤ BoolCheck.full25) (hTc : Tc = BoolCheck.full25 ^^^ T)
    (hM : M ≤ BoolCheck.full25)
    (hM_sub : BoolCheck.isSubM M T = true)
    (hL_sub : BoolCheck.isSubM M L = true)
    (hL : (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL))
    (hlT : OnlyLine (sigOfMask T) (sigOfMask 0))
    (hfTM : Fooling 4 (sigOfMask T) (sigOfMask (T &&& (BoolCheck.full25 ^^^ M))))
    (hmaxT : BoolCheck.allRectsInMaxB T 0 = true)
    (hn3T : BoolCheck.noThreeForm4B (T &&& (BoolCheck.full25 ^^^ M)) T 0 = true)
    (hlExt : OnlyLine (sigOfMask (Tc ||| M)) (sigOfMask L))
    (hfExt : Fooling 4 (sigOfMask (Tc ||| M)) (sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L))))
    (hlTL : OnlyLine (sigOfMask (T ||| L)) (sigOfMask L))
    (hfTL : Fooling 4 (sigOfMask (T ||| L)) (sigOfMask (T &&& (BoolCheck.full25 ^^^ L))))
    (hmaxExt : BoolCheck.allRectsInMaxB (Tc ||| M) L = true)
    (hn3Ext : BoolCheck.noThreeForm4B (Tc &&& (BoolCheck.full25 ^^^ L)) (Tc ||| M) L = true)
    (r : Formula) (hle : r.leafCount ≤ 7) (hsub : r.eval ⊆ sigOfMask T)
    (hcov : sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ⊆ r.eval) : False := by
  have hTc_le : Tc ≤ BoolCheck.full25 := hTc ▸ xor_full25_le hT
  have hreqT_le : T &&& (BoolCheck.full25 ^^^ M) ≤ BoolCheck.full25 := le_trans Nat.and_le_left hT
  have hreqExt_le : Tc &&& (BoolCheck.full25 ^^^ L) ≤ BoolCheck.full25 := le_trans Nat.and_le_left hTc_le
  have hdTM0 : sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ∩ sigOfMask 0 = ∅ := by simp [sigOfMask_zero]
  have hdExtL : sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) ∩ sigOfMask L = ∅ := sigOfMask_disj_diff
  have hdTL : sigOfMask (T &&& (BoolCheck.full25 ^^^ L)) ∩ sigOfMask L = ∅ := sigOfMask_disj_diff
  have hL' : L = 0 ∨ (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL) := Or.inr hL
  have hML : sigOfMask M ⊆ sigOfMask L := sigOfMask_sub hL_sub
  have hMT : sigOfMask M ⊆ sigOfMask T := sigOfMask_sub hM_sub
  have hTc_eq : sigOfMask Tc = (sigOfMask T)ᶜ := by rw [hTc, sigOfMask_compl]
  have hcompA1 : sigOfMask (T &&& (BoolCheck.full25 ^^^ L)) ⊆ (sigOfMask (Tc ||| M))ᶜ := by
    rw [← sigOfMask_diff, ← sigOfMask_union, hTc_eq]
    intro p ⟨hpT, hpL⟩ hExt
    rcases hExt with hpTc | hpM
    · exact hpTc hpT
    · exact hpL (hML hpM)
  have hcompS1 : (sigOfMask (T ||| L))ᶜ ⊆ sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) := by
    rw [← sigOfMask_diff, ← sigOfMask_union, hTc_eq]
    intro p hpTL
    exact ⟨fun hpT => hpTL (Or.inl hpT), fun hpL => hpTL (Or.inr hpL)⟩
  suffices hgen : ∀ n, ∀ f : Formula, f.leafCount ≤ n → n ≤ 7 → f.eval ⊆ sigOfMask T →
      sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ⊆ f.eval → False from hgen 7 r hle (le_refl 7) hsub hcov
  intro n
  induction n with
  | zero =>
    intro f hf _ _ _
    have := f.leaf_pos; omega
  | succ k ih =>
    intro f hfk hk7 hf_sub hf_cov
    by_cases hf5 : f.leafCount ≤ 5
    · exact five_le3_kill hlT hfTM hdTM0 f hf5 hf_sub hf_cov
    · obtain ⟨op, l, r, rfl, hsum⟩ := rc_join_split f (by omega)
      have lp := l.leaf_pos; have rp := r.leaf_pos
      have kill_u : ∀ u v : Formula, u.leafCount + v.leafCount ≤ k + 1 → u.leafCount ≤ v.leafCount →
          u.eval ∪ v.eval ⊆ sigOfMask T → sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ⊆ u.eval ∪ v.eval → False := by
        intro u v huv ulev hu_sub hu_cov
        have up := u.leaf_pos; have vp := v.leaf_pos
        by_cases hu1 : u.leafCount = 1
        · have huL := onlyLine_leaf1_sub hlT hu1 (Set.subset_union_left.trans hu_sub)
          rw [sigOfMask_zero] at huL
          refine ih v (by omega) (by omega) (Set.subset_union_right.trans hu_sub) (fun p hp => ?_)
          exact (hu_cov hp).resolve_left (fun h => huL h)
        · have hu3 : u.leafCount ≤ 3 := by omega
          have hv5 : v.leafCount ≤ 5 := by omega
          obtain ⟨e1, e2, he_sub, he_cov⟩ := rc1_of_three hlT u hu3 (Set.subset_union_left.trans hu_sub)
          rcases five_cover_outside hlT v hv5 (Set.subset_union_right.trans hu_sub) with
              ⟨a1, b1, a2, b2, s1, s2, cov2⟩ | tf
          · refine fooling_le3_kill hfTM hdTM0 e1 e2 a1 b1 a2 b2 he_sub s1 s2 (fun p hp => ?_)
            have hp0 : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
            rcases hu_cov hp with hpU | hpV
            · exact Or.inl (Or.inl (Or.inl (he_cov ⟨hpU, hp0⟩)))
            · rcases cov2 ⟨hpV, hp0⟩ with h | h
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
          · refine noThreeForm4_of_B hreqT_le (Or.inl rfl) hdTM0 hmaxT hfTM hn3T tf e1 e2 he_sub (fun p hp => ?_)
            have hp0 : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
            rcases hu_cov hp with hpU | hpV
            · exact Or.inr (he_cov ⟨hpU, hp0⟩)
            · exact Or.inl hpV
      have kill_i : ∀ u v : Formula, u.leafCount + v.leafCount ≤ k + 1 → u.leafCount ≤ v.leafCount →
          u.eval ∩ v.eval ⊆ sigOfMask T → sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ⊆ u.eval ∩ v.eval → False := by
        intro u v huv ulev hi_sub hi_cov
        have up := u.leaf_pos; have vp := v.leaf_pos
        have hc_sub : u.comp.eval ∪ v.comp.eval ⊆ sigOfMask (Tc ||| M) := by
          rw [← sigOfMask_union, hTc_eq]
          intro p hp
          by_contra hnot
          have hpT : p ∈ sigOfMask T := by by_contra h; exact hnot (Or.inl h)
          have hpM : p ∉ sigOfMask M := fun h => hnot (Or.inr h)
          have hpi : p ∈ u.eval ∩ v.eval := hi_cov (by rw [← sigOfMask_diff]; exact ⟨hpT, hpM⟩)
          rw [Formula.comp_eval, Formula.comp_eval] at hp
          rcases hp with h | h
          · exact h hpi.1
          · exact h hpi.2
        have hc_cov : sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) ⊆ u.comp.eval ∪ v.comp.eval := by
          rw [← sigOfMask_diff, hTc_eq]
          intro p ⟨hpTc, hpL⟩
          have hpnot : p ∉ u.eval ∩ v.eval := fun h => hpTc (hi_sub h)
          rw [Formula.comp_eval, Formula.comp_eval]
          by_contra hnot
          simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
          exact hpnot hnot
        have uceq : u.comp.leafCount = u.leafCount := Formula.comp_leaf u
        have vceq : v.comp.leafCount = v.leafCount := Formula.comp_leaf v
        by_cases hu1 : u.leafCount = 1
        · have huL := onlyLine_leaf1_sub hlExt (by omega) (Set.subset_union_left.trans hc_sub)
          refine no_six_in_ext hlExt hfExt hdExtL hlTL hfTL hdTL hcompA1 hcompS1 v.comp (by omega)
            (Set.subset_union_right.trans hc_sub) (fun p hp => ?_)
          have hpL : p ∉ sigOfMask L := fun h => by
            have : p ∈ sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) ∩ sigOfMask L := ⟨hp, h⟩
            rw [hdExtL] at this; exact this
          exact (hc_cov hp).resolve_left (fun h => hpL (huL h))
        · have hu3 : u.comp.leafCount ≤ 3 := by omega
          have hv5 : v.comp.leafCount ≤ 5 := by omega
          obtain ⟨e1, e2, he_sub, he_cov⟩ := rc1_of_three hlExt u.comp hu3 (Set.subset_union_left.trans hc_sub)
          rcases five_cover_outside hlExt v.comp hv5 (Set.subset_union_right.trans hc_sub) with
              ⟨a1, b1, a2, b2, s1, s2, cov2⟩ | tf
          · refine fooling_le3_kill hfExt hdExtL e1 e2 a1 b1 a2 b2 he_sub s1 s2 (fun p hp => ?_)
            have hpL : p ∉ sigOfMask L := fun h => by
              have : p ∈ sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) ∩ sigOfMask L := ⟨hp, h⟩
              rw [hdExtL] at this; exact this
            rcases hc_cov hp with hpU | hpV
            · exact Or.inl (Or.inl (Or.inl (he_cov ⟨hpU, hpL⟩)))
            · rcases cov2 ⟨hpV, hpL⟩ with h | h
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
          · refine noThreeForm4_of_B hreqExt_le hL' hdExtL hmaxExt hfExt hn3Ext tf e1 e2 he_sub (fun p hp => ?_)
            have hpL : p ∉ sigOfMask L := fun h => by
              have : p ∈ sigOfMask (Tc &&& (BoolCheck.full25 ^^^ L)) ∩ sigOfMask L := ⟨hp, h⟩
              rw [hdExtL] at this; exact this
            rcases hc_cov hp with hpU | hpV
            · exact Or.inr (he_cov ⟨hpU, hpL⟩)
            · exact Or.inl hpV
      cases op
      · by_cases hlr : l.leafCount ≤ r.leafCount
        · exact kill_u l r (by omega) hlr hf_sub hf_cov
        · exact kill_u r l (by omega) (by omega)
            (by simpa [Formula.eval, Set.union_comm] using hf_sub)
            (by simpa [Formula.eval, Set.union_comm] using hf_cov)
      · by_cases hlr : l.leafCount ≤ r.leafCount
        · exact kill_i l r (by omega) hlr hf_sub hf_cov
        · exact kill_i r l (by omega) (by omega)
            (by simpa [Formula.eval, Set.inter_comm] using hf_sub)
            (by simpa [Formula.eval, Set.inter_comm] using hf_cov)

lemma no_seven_nonex {T M : Nat} (hneR : BoolCheck.noEmbed3B T M true = true)
    (hneC : BoolCheck.noEmbed3B T M false = true)
    (r : Formula) (hle : r.leafCount ≤ 7) (hsub : r.eval ⊆ sigOfMask T)
    (hcov : sigOfMask T \ sigOfMask M ⊆ r.eval) : False := by
  have hrc : 4 ≤ r.rowCount := needs_four true r hsub (fun p hp hM => hcov ⟨hp, hM⟩) (noAxis_of_noEmbed3B hneR)
  have hcc : 4 ≤ r.colCount := needs_four false r hsub (fun p hp hM => hcov ⟨hp, hM⟩) (noAxis_of_noEmbed3B hneC)
  have hsum := r.leaf_eq_sum
  omega

lemma no_seven_residual_any {T : Nat} (hT : T ≤ BoolCheck.full25)
    (hmaxT : BoolCheck.allRectsInMaxB T 0 = true)
    (hne0R : BoolCheck.noEmbed3B T 0 true = true)
    (hne0C : BoolCheck.noEmbed3B T 0 false = true)
    (hkill_ex : ∀ m ∈ BoolCheck.computeMaxRects (T &&& (BoolCheck.full25 ^^^ 0)),
      ∀ r : Formula, r.leafCount ≤ 7 → r.eval ⊆ sigOfMask T →
        sigOfMask (T &&& (BoolCheck.full25 ^^^ m.2.2)) ⊆ r.eval → False)
    (a b : Axis) (hab : a ×ˢ b ⊆ sigOfMask T)
    (r : Formula) (hle : r.leafCount ≤ 7) (hsub : r.eval ⊆ sigOfMask T)
    (hcov : sigOfMask T \ (a ×ˢ b) ⊆ r.eval) : False := by
  obtain ⟨ra, hra⟩ := bitsOfAxis a
  obtain ⟨cb, hcb⟩ := bitsOfAxis b
  have hrect_eq : a ×ˢ b = sigOfMask (BoolCheck.rectM ra.val cb.val) := by
    rw [hra, hcb, rectM_eq]
  by_cases h0 : BoolCheck.rectM ra.val cb.val = 0
  · have he : a ×ˢ b = ∅ := by rw [hrect_eq, h0, sigOfMask_zero]
    rw [he, Set.sdiff_empty] at hcov
    exact no_seven_nonex hne0R hne0C r hle hsub (fun p hp => hcov hp.1)
  · have hsub_m : BoolCheck.isSubM (BoolCheck.rectM ra.val cb.val) (T &&& (BoolCheck.full25 ^^^ 0)) = true := by
      rw [← sigOfMask_sub_iff (rectM_le ra cb), ← hrect_eq, ← sigOfMask_diff, sigOfMask_zero, Set.sdiff_empty]
      exact hab
    obtain ⟨m, hm, hrsub, hcsub⟩ := allRectsInMax_spec hmaxT ra cb hsub_m h0
    have hm_prop := maxRects_mem hm
    have hab_sub_m : a ×ˢ b ⊆ sigOfMask m.2.2 := by
      rw [hrect_eq, hm_prop.2.2.1, ← rectM_eq ra cb, ← rectM_eq ⟨m.1, hm_prop.1⟩ ⟨m.2.1, hm_prop.2.1⟩]
      exact Set.prod_mono hrsub hcsub
    refine hkill_ex m hm r hle hsub (fun p hp => hcov ?_)
    rw [← sigOfMask_diff] at hp
    exact ⟨hp.1, fun h => hp.2 (hab_sub_m h)⟩

lemma no_nine_pair {T Tc : Nat}
    (hlT : OnlyLine (sigOfMask T) (sigOfMask 0))
    (hlTc : OnlyLine (sigOfMask Tc) (sigOfMask 0))
    (hf5T : Fooling 5 (sigOfMask T) (sigOfMask T))
    (hf5Tc : Fooling 5 (sigOfMask Tc) (sigOfMask Tc))
    (hresT : ∀ a b : Axis, a ×ˢ b ⊆ sigOfMask T → ∀ r : Formula, r.leafCount ≤ 7 →
      r.eval ⊆ sigOfMask T → sigOfMask T \ (a ×ˢ b) ⊆ r.eval → False)
    (hresTc : ∀ a b : Axis, a ×ˢ b ⊆ sigOfMask Tc → ∀ r : Formula, r.leafCount ≤ 7 →
      r.eval ⊆ sigOfMask Tc → sigOfMask Tc \ (a ×ˢ b) ⊆ r.eval → False)
    (hn5T : ∀ {S : Sig}, ThreeForm (sigOfMask T) (sigOfMask 0) S →
      ∀ e1 e2 f1 f2 : Axis, e1 ×ˢ e2 ⊆ sigOfMask T → f1 ×ˢ f2 ⊆ sigOfMask T →
      sigOfMask T ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2) → False)
    (hn5Tc : ∀ {S : Sig}, ThreeForm (sigOfMask Tc) (sigOfMask 0) S →
      ∀ e1 e2 f1 f2 : Axis, e1 ×ˢ e2 ⊆ sigOfMask Tc → f1 ×ˢ f2 ⊆ sigOfMask Tc →
      sigOfMask Tc ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2) → False)
    (hcomp : sigOfMask Tc = (sigOfMask T)ᶜ)
    (n : Nat) (hn : n ≤ 9) :
    ∀ f : Formula, f.leafCount ≤ n → f.eval ≠ sigOfMask T ∧ f.eval ≠ sigOfMask Tc := by
  induction n with
  | zero =>
    intro f hf
    have := f.leaf_pos; omega
  | succ k ih =>
    intro f hfk
    have kill_one : ∀ {A : Nat}, OnlyLine (sigOfMask A) (sigOfMask 0) →
        Fooling 5 (sigOfMask A) (sigOfMask A) →
        (∀ a b : Axis, a ×ˢ b ⊆ sigOfMask A → ∀ r : Formula, r.leafCount ≤ 7 →
          r.eval ⊆ sigOfMask A → sigOfMask A \ (a ×ˢ b) ⊆ r.eval → False) →
        (∀ {S : Sig}, ThreeForm (sigOfMask A) (sigOfMask 0) S →
          ∀ e1 e2 f1 f2 : Axis, e1 ×ˢ e2 ⊆ sigOfMask A → f1 ×ˢ f2 ⊆ sigOfMask A →
          sigOfMask A ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2) → False) →
        ∀ u v : Formula, u.leafCount + v.leafCount ≤ k + 1 → u.leafCount ≤ v.leafCount →
        (∀ g : Formula, g.leafCount ≤ k → g.eval ≠ sigOfMask A) →
        u.eval ∪ v.eval = sigOfMask A → False := by
      intro A hlA hf5A hresA hn5A u v huv ulev ihA heq
      have up := u.leaf_pos; have vp := v.leaf_pos
      have hu_sub : u.eval ⊆ sigOfMask A := by rw [← heq]; exact Set.subset_union_left
      have hv_sub : v.eval ⊆ sigOfMask A := by rw [← heq]; exact Set.subset_union_right
      by_cases hu1 : u.leafCount = 1
      · have hu0 := onlyLine_leaf1_sub hlA hu1 hu_sub
        rw [sigOfMask_zero] at hu0
        have hveq : v.eval = sigOfMask A := by
          apply Set.Subset.antisymm hv_sub
          intro p hp
          have hpu := heq ▸ hp
          exact hpu.resolve_left (fun h => hu0 h)
        exact ihA v (by omega) hveq
      · by_cases hu3 : u.leafCount ≤ 3
        · obtain ⟨a, b, hab, hcov_u⟩ := rc1_of_three hlA u hu3 hu_sub
          refine hresA a b hab v (by omega) hv_sub (fun p ⟨hpA, hpab⟩ => ?_)
          have hp0 : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
          have hpu : p ∈ u.eval ∪ v.eval := heq ▸ hpA
          exact hpu.resolve_left (fun h => hpab (hcov_u ⟨h, hp0⟩))
        · have hu4 : u.leafCount ≤ 4 := by omega
          have hv5 : v.leafCount ≤ 5 := by omega
          obtain ⟨e1, e2, f1, f2, se, sf, hcov_u⟩ := rc2_of_four hlA u hu4 hu_sub
          rcases five_cover_outside hlA v hv5 hv_sub with
              ⟨a1, b1, a2, b2, s1, s2, hcov_v⟩ | tf
          · refine fooling_no_4 hf5A e1 e2 f1 f2 a1 b1 a2 b2 se sf s1 s2 (fun p hp => ?_)
            have hp0 : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
            rcases heq ▸ hp with hpU | hpV
            · rcases hcov_u ⟨hpU, hp0⟩ with h | h
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr h))
            · rcases hcov_v ⟨hpV, hp0⟩ with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · refine hn5A tf e1 e2 f1 f2 se sf (fun p hp => ?_)
            have hp0 : p ∉ sigOfMask 0 := by rw [sigOfMask_zero]; exact id
            rcases heq ▸ hp with hpU | hpV
            · rcases hcov_u ⟨hpU, hp0⟩ with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            · exact Or.inl (Or.inl hpV)
    have kill_A : ∀ {A B : Nat}, OnlyLine (sigOfMask A) (sigOfMask 0) → OnlyLine (sigOfMask B) (sigOfMask 0) →
        Fooling 5 (sigOfMask A) (sigOfMask A) → Fooling 5 (sigOfMask B) (sigOfMask B) →
        (∀ a b : Axis, a ×ˢ b ⊆ sigOfMask A → ∀ r : Formula, r.leafCount ≤ 7 →
          r.eval ⊆ sigOfMask A → sigOfMask A \ (a ×ˢ b) ⊆ r.eval → False) →
        (∀ a b : Axis, a ×ˢ b ⊆ sigOfMask B → ∀ r : Formula, r.leafCount ≤ 7 →
          r.eval ⊆ sigOfMask B → sigOfMask B \ (a ×ˢ b) ⊆ r.eval → False) →
        (∀ {S : Sig}, ThreeForm (sigOfMask A) (sigOfMask 0) S →
          ∀ e1 e2 f1 f2 : Axis, e1 ×ˢ e2 ⊆ sigOfMask A → f1 ×ˢ f2 ⊆ sigOfMask A →
          sigOfMask A ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2) → False) →
        (∀ {S : Sig}, ThreeForm (sigOfMask B) (sigOfMask 0) S →
          ∀ e1 e2 f1 f2 : Axis, e1 ×ˢ e2 ⊆ sigOfMask B → f1 ×ˢ f2 ⊆ sigOfMask B →
          sigOfMask B ⊆ S ∪ (e1 ×ˢ e2) ∪ (f1 ×ˢ f2) → False) →
        sigOfMask B = (sigOfMask A)ᶜ →
        (∀ g : Formula, g.leafCount ≤ k → g.eval ≠ sigOfMask A ∧ g.eval ≠ sigOfMask B) →
        ∀ g : Formula, g.leafCount ≤ k + 1 → g.eval = sigOfMask A → False := by
      intro A B hlA hlB hf5A hf5B hresA hresB hn5A hn5B hBA ihAB g hg heq
      by_cases hg5 : g.leafCount ≤ 5
      · have hf4A : Fooling 4 (sigOfMask A) (sigOfMask A) := by
          obtain ⟨v, hv, hbad⟩ := hf5A
          exact ⟨fun i => v i.castSucc, fun i => hv i.castSucc, fun i j hij => hbad _ _ (Fin.castSucc_injective 4 |>.ne hij)⟩
        exact five_le3_kill hlA hf4A (by simp [sigOfMask_zero]) g hg5 (by rw [heq]) (by rw [heq])
      · obtain ⟨op, l, r, rfl, hsum⟩ := rc_join_split g (by omega)
        cases op
        · by_cases hlr : l.leafCount ≤ r.leafCount
          · exact kill_one hlA hf5A hresA hn5A l r (by omega) hlr (fun x hx => (ihAB x hx).1) heq
          · exact kill_one hlA hf5A hresA hn5A r l (by omega) (by omega) (fun x hx => (ihAB x hx).1)
              (by simpa [Formula.eval, Set.union_comm] using heq)
        · have hceq : l.comp.eval ∪ r.comp.eval = sigOfMask B := by
            rw [hBA, ← heq, Formula.comp_eval, Formula.comp_eval]
            ext p; simp [Formula.eval]
          have lceq : l.comp.leafCount = l.leafCount := Formula.comp_leaf l
          have rceq : r.comp.leafCount = r.leafCount := Formula.comp_leaf r
          by_cases hlr : l.comp.leafCount ≤ r.comp.leafCount
          · exact kill_one hlB hf5B hresB hn5B l.comp r.comp (by omega) hlr (fun x hx => (ihAB x hx).2) hceq
          · exact kill_one hlB hf5B hresB hn5B r.comp l.comp (by omega) (by omega) (fun x hx => (ihAB x hx).2)
              (by simpa [Set.union_comm] using hceq)
    have ihk := ih (by omega)
    constructor
    · intro h
      exact kill_A hlT hlTc hf5T hf5Tc hresT hresTc hn5T hn5Tc hcomp ihk f hfk h
    · intro h
      have hcomp' : sigOfMask T = (sigOfMask Tc)ᶜ := by rw [hcomp, compl_compl]
      exact kill_A hlTc hlT hf5Tc hf5T hresTc hresT hn5Tc hn5T hcomp' (fun g hg => (ihk g hg).symm) f hfk h

lemma posM_le : BoolCheck.posM ≤ BoolCheck.full25 := by decide
lemma negM_le : BoolCheck.negM ≤ BoolCheck.full25 := xor_full25_le posM_le
lemma negM_eq_compl : BoolCheck.negM = BoolCheck.full25 ^^^ BoolCheck.posM := rfl
lemma posM_eq_compl : BoolCheck.posM = BoolCheck.full25 ^^^ BoolCheck.negM := by decide

lemma res_ex_helper {T Tc : Nat} (hT : T ≤ BoolCheck.full25) (hTc : Tc = BoolCheck.full25 ^^^ T)
    (hlT : OnlyLine (sigOfMask T) (sigOfMask 0)) (hmaxT : BoolCheck.allRectsInMaxB T 0 = true)
    (M L : Nat) (pts1 pts2 pts3 : List (Nat × Nat))
    (hL : (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL))
    (hML : BoolCheck.isSubM M T = true ∧ BoolCheck.isSubM M L = true ∧ M ≤ BoolCheck.full25)
    (holExt : BoolCheck.onlyLineB (Tc ||| M) L = true)
    (holTL : BoolCheck.onlyLineB (T ||| L) L = true)
    (hmaxExt : BoolCheck.allRectsInMaxB (Tc ||| M) L = true)
    (hf1 : pts1.length = 4 ∧ pts1.all (fun p => decide (p.1 < 5) && decide (p.2 < 5)) = true ∧
      BoolCheck.foolingB T (T &&& (BoolCheck.full25 ^^^ M)) pts1 = true)
    (hf2 : pts2.length = 4 ∧ pts2.all (fun p => decide (p.1 < 5) && decide (p.2 < 5)) = true ∧
      BoolCheck.foolingB (Tc ||| M) (Tc &&& (BoolCheck.full25 ^^^ L)) pts2 = true)
    (hf3 : pts3.length = 4 ∧ pts3.all (fun p => decide (p.1 < 5) && decide (p.2 < 5)) = true ∧
      BoolCheck.foolingB (T ||| L) (T &&& (BoolCheck.full25 ^^^ L)) pts3 = true)
    (h3T : BoolCheck.noThreeForm4B (T &&& (BoolCheck.full25 ^^^ M)) T 0 = true)
    (h3Ext : BoolCheck.noThreeForm4B (Tc &&& (BoolCheck.full25 ^^^ L)) (Tc ||| M) L = true)
    (hTc_le : Tc ≤ BoolCheck.full25) (hL_le : L ≤ BoolCheck.full25)
    (r : Formula) (hle : r.leafCount ≤ 7) (hsub : r.eval ⊆ sigOfMask T)
    (hcov : sigOfMask (T &&& (BoolCheck.full25 ^^^ M)) ⊆ r.eval) : False := by
  have hlt25 : BoolCheck.full25 < 2 ^ 25 := by decide
  have hfull : BoolCheck.full25 = 2 ^ 25 - 1 := by decide
  have hExt_le : Tc ||| M ≤ BoolCheck.full25 := by
    have h := Nat.or_lt_two_pow (lt_of_le_of_lt hTc_le hlt25) (lt_of_le_of_lt hML.2.2 hlt25)
    omega
  have hTL_le : T ||| L ≤ BoolCheck.full25 := by
    have h := Nat.or_lt_two_pow (lt_of_le_of_lt hT hlt25) (lt_of_le_of_lt hL_le hlt25)
    omega
  have hL' : L = 0 ∨ (∃ rL < 31, L = BoolCheck.rowCylM rL) ∨ (∃ cL < 31, L = BoolCheck.colCylM cL) := Or.inr hL
  exact no_seven_residual_ex hT hTc hML.2.2 hML.1 hML.2.1 hL hlT
    (fooling_of_B hf1.1 hf1.2.1 hf1.2.2) hmaxT h3T
    (onlyLine_of_B holExt)
    (fooling_of_B hf2.1 hf2.2.1 hf2.2.2)
    (onlyLine_of_B holTL)
    (fooling_of_B hf3.1 hf3.2.1 hf3.2.2) hmaxExt h3Ext r hle hsub hcov

lemma posM_res_ex : ∀ m ∈ BoolCheck.computeMaxRects (BoolCheck.posM &&& (BoolCheck.full25 ^^^ 0)),
    ∀ r : Formula, r.leafCount ≤ 7 → r.eval ⊆ sigOfMask BoolCheck.posM →
      sigOfMask (BoolCheck.posM &&& (BoolCheck.full25 ^^^ m.2.2)) ⊆ r.eval → False := by
  have hmx : BoolCheck.computeMaxRects (BoolCheck.posM &&& (BoolCheck.full25 ^^^ 0)) =
      [(2, 6, BoolCheck.rectM 2 6), (4, 10, BoolCheck.rectM 4 10), (6, 2, BoolCheck.rectM 6 2),
       (8, 13, BoolCheck.rectM 8 13), (12, 8, BoolCheck.rectM 12 8), (16, 21, BoolCheck.rectM 16 21),
       (24, 5, BoolCheck.rectM 24 5), (25, 1, BoolCheck.rectM 25 1), (26, 4, BoolCheck.rectM 26 4)] := by decide +kernel
  have h_olT : OnlyLine (sigOfMask BoolCheck.posM) (sigOfMask 0) :=
    onlyLine_of_B (by decide +kernel)
  have h_maxT : BoolCheck.allRectsInMaxB BoolCheck.posM 0 = true := by decide +kernel
  have h_ne :
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 8 13) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 8 13) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 16 21) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 16 21) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 24 5) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 24 5) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 25 1) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 25 1) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 26 4) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.posM (BoolCheck.rectM 26 4) false = true := by decide +kernel
  have h_ex1 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 2 6)) BoolCheck.posM 0 = true := by decide +kernel
  have h_ex2 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 4 10)) BoolCheck.posM 0 = true := by decide +kernel
  have h_ex3 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 6 2)) BoolCheck.posM 0 = true := by decide +kernel
  have h_ex4 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 12 8)) BoolCheck.posM 0 = true := by decide +kernel
  have h_ex5 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rowCylM 2)) (BoolCheck.negM ||| BoolCheck.rectM 2 6) (BoolCheck.rowCylM 2) = true := by decide +kernel
  have h_ex6 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rowCylM 4)) (BoolCheck.negM ||| BoolCheck.rectM 4 10) (BoolCheck.rowCylM 4) = true := by decide +kernel
  have h_ex7 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.colCylM 2)) (BoolCheck.negM ||| BoolCheck.rectM 6 2) (BoolCheck.colCylM 2) = true := by decide +kernel
  have h_ex8 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.colCylM 8)) (BoolCheck.negM ||| BoolCheck.rectM 12 8) (BoolCheck.colCylM 8) = true := by decide +kernel
  rw [hmx]
  intro m hm r hle hsub hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact res_ex_helper posM_le negM_eq_compl h_olT h_maxT (BoolCheck.rectM 2 6) (BoolCheck.rowCylM 2)
      [(0, 0), (2, 1), (3, 2), (4, 4)] [(0, 2), (2, 0), (3, 1), (4, 3)] [(0, 0), (2, 1), (3, 2), (4, 4)]
      (Or.inl ⟨2, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex1 h_ex5 negM_le (by decide) r hle hsub hcov
  · exact res_ex_helper posM_le negM_eq_compl h_olT h_maxT (BoolCheck.rectM 4 10) (BoolCheck.rowCylM 4)
      [(0, 0), (1, 1), (3, 2), (4, 4)] [(0, 2), (1, 0), (3, 1), (4, 3)] [(0, 0), (1, 1), (3, 2), (4, 4)]
      (Or.inl ⟨4, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex2 h_ex6 negM_le (by decide) r hle hsub hcov
  · exact res_ex_helper posM_le negM_eq_compl h_olT h_maxT (BoolCheck.rectM 6 2) (BoolCheck.colCylM 2)
      [(0, 0), (1, 2), (2, 3), (4, 4)] [(0, 2), (1, 0), (3, 4), (4, 3)] [(0, 0), (1, 2), (2, 3), (4, 4)]
      (Or.inr ⟨2, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex3 h_ex7 negM_le (by decide) r hle hsub hcov
  · exact no_seven_nonex h_ne.1 h_ne.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact res_ex_helper posM_le negM_eq_compl h_olT h_maxT (BoolCheck.rectM 12 8) (BoolCheck.colCylM 8)
      [(0, 0), (1, 1), (3, 2), (4, 4)] [(0, 2), (1, 0), (3, 4), (4, 1)] [(0, 0), (1, 1), (3, 2), (4, 4)]
      (Or.inr ⟨8, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex4 h_ex8 negM_le (by decide) r hle hsub hcov
  · exact no_seven_nonex h_ne.2.2.1 h_ne.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.1 h_ne.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.2.2 r hle hsub (by rw [sigOfMask_diff]; exact hcov)

lemma negM_res_ex : ∀ m ∈ BoolCheck.computeMaxRects (BoolCheck.negM &&& (BoolCheck.full25 ^^^ 0)),
    ∀ r : Formula, r.leafCount ≤ 7 → r.eval ⊆ sigOfMask BoolCheck.negM →
      sigOfMask (BoolCheck.negM &&& (BoolCheck.full25 ^^^ m.2.2)) ⊆ r.eval → False := by
  have hmx : BoolCheck.computeMaxRects (BoolCheck.negM &&& (BoolCheck.full25 ^^^ 0)) =
      [(1, 30, BoolCheck.rectM 1 30), (2, 25, BoolCheck.rectM 2 25), (3, 24, BoolCheck.rectM 3 24),
       (4, 21, BoolCheck.rectM 4 21), (5, 20, BoolCheck.rectM 5 20), (6, 17, BoolCheck.rectM 6 17),
       (9, 18, BoolCheck.rectM 9 18), (15, 16, BoolCheck.rectM 15 16), (17, 10, BoolCheck.rectM 17 10),
       (19, 8, BoolCheck.rectM 19 8), (25, 2, BoolCheck.rectM 25 2)] := by decide +kernel
  have h_olT : OnlyLine (sigOfMask BoolCheck.negM) (sigOfMask 0) :=
    onlyLine_of_B (by decide +kernel)
  have h_maxT : BoolCheck.allRectsInMaxB BoolCheck.negM 0 = true := by decide +kernel
  have h_ne :
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 1 30) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 1 30) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 3 24) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 3 24) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 5 20) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 5 20) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 6 17) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 6 17) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 9 18) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 9 18) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 15 16) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 15 16) false = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 17 10) true = true ∧
      BoolCheck.noEmbed3B BoolCheck.negM (BoolCheck.rectM 17 10) false = true := by decide +kernel
  have h_ex1 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 2 25)) BoolCheck.negM 0 = true := by decide +kernel
  have h_ex2 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 4 21)) BoolCheck.negM 0 = true := by decide +kernel
  have h_ex3 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 19 8)) BoolCheck.negM 0 = true := by decide +kernel
  have h_ex4 : BoolCheck.noThreeForm4B (BoolCheck.negM &&& (BoolCheck.full25 ^^^ BoolCheck.rectM 25 2)) BoolCheck.negM 0 = true := by decide +kernel
  have h_ex5 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rowCylM 2)) (BoolCheck.posM ||| BoolCheck.rectM 2 25) (BoolCheck.rowCylM 2) = true := by decide +kernel
  have h_ex6 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.rowCylM 4)) (BoolCheck.posM ||| BoolCheck.rectM 4 21) (BoolCheck.rowCylM 4) = true := by decide +kernel
  have h_ex7 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.colCylM 8)) (BoolCheck.posM ||| BoolCheck.rectM 19 8) (BoolCheck.colCylM 8) = true := by decide +kernel
  have h_ex8 : BoolCheck.noThreeForm4B (BoolCheck.posM &&& (BoolCheck.full25 ^^^ BoolCheck.colCylM 2)) (BoolCheck.posM ||| BoolCheck.rectM 25 2) (BoolCheck.colCylM 2) = true := by decide +kernel
  rw [hmx]
  intro m hm r hle hsub hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_seven_nonex h_ne.1 h_ne.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact res_ex_helper negM_le posM_eq_compl h_olT h_maxT (BoolCheck.rectM 2 25) (BoolCheck.rowCylM 2)
      [(0, 2), (2, 0), (3, 1), (4, 3)] [(0, 0), (2, 1), (3, 2), (4, 4)] [(0, 2), (2, 0), (3, 1), (4, 3)]
      (Or.inl ⟨2, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex1 h_ex5 posM_le (by decide) r hle hsub hcov
  · exact no_seven_nonex h_ne.2.2.1 h_ne.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact res_ex_helper negM_le posM_eq_compl h_olT h_maxT (BoolCheck.rectM 4 21) (BoolCheck.rowCylM 4)
      [(0, 2), (1, 0), (3, 1), (4, 3)] [(0, 0), (1, 1), (3, 2), (4, 4)] [(0, 2), (1, 0), (3, 1), (4, 3)]
      (Or.inl ⟨4, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex2 h_ex6 posM_le (by decide) r hle hsub hcov
  · exact no_seven_nonex h_ne.2.2.2.2.1 h_ne.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.2.2.2.2.1 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact no_seven_nonex h_ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h_ne.2.2.2.2.2.2.2.2.2.2.2.2.2 r hle hsub (by rw [sigOfMask_diff]; exact hcov)
  · exact res_ex_helper negM_le posM_eq_compl h_olT h_maxT (BoolCheck.rectM 19 8) (BoolCheck.colCylM 8)
      [(0, 2), (1, 0), (3, 4), (4, 1)] [(0, 0), (1, 1), (3, 2), (4, 4)] [(0, 2), (1, 0), (3, 4), (4, 1)]
      (Or.inr ⟨8, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex3 h_ex7 posM_le (by decide) r hle hsub hcov
  · exact res_ex_helper negM_le posM_eq_compl h_olT h_maxT (BoolCheck.rectM 25 2) (BoolCheck.colCylM 2)
      [(0, 2), (1, 0), (3, 4), (4, 3)] [(0, 0), (1, 2), (2, 3), (4, 4)] [(0, 2), (1, 0), (3, 4), (4, 3)]
      (Or.inr ⟨2, by omega, rfl⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) h_ex4 h_ex8 posM_le (by decide) r hle hsub hcov

lemma no_nine_formula (f : Formula) (hf : f.leafCount ≤ 9) :
    f.eval ≠ sigOfMask BoolCheck.posM ∧ f.eval ≠ sigOfMask BoolCheck.negM := by
  have hmaxP : BoolCheck.allRectsInMaxB BoolCheck.posM 0 = true := by decide +kernel
  have hmaxN : BoolCheck.allRectsInMaxB BoolCheck.negM 0 = true := by decide +kernel
  have hneP0R : BoolCheck.noEmbed3B BoolCheck.posM 0 true = true := by decide +kernel
  have hneP0C : BoolCheck.noEmbed3B BoolCheck.posM 0 false = true := by decide +kernel
  have hneN0R : BoolCheck.noEmbed3B BoolCheck.negM 0 true = true := by decide +kernel
  have hneN0C : BoolCheck.noEmbed3B BoolCheck.negM 0 false = true := by decide +kernel
  have hf5P : Fooling 5 (sigOfMask BoolCheck.posM) (sigOfMask BoolCheck.posM) :=
    fooling_of_B (pts := [(0, 0), (1, 1), (2, 3), (3, 2), (4, 4)]) rfl (by decide) (by decide)
  have hf5N : Fooling 5 (sigOfMask BoolCheck.negM) (sigOfMask BoolCheck.negM) :=
    fooling_of_B (pts := [(0, 2), (1, 3), (2, 0), (3, 4), (4, 1)]) rfl (by decide) (by decide)
  have hn5P : BoolCheck.noThreeForm5B BoolCheck.posM BoolCheck.posM 0 = true := by decide +kernel
  have hn5N : BoolCheck.noThreeForm5B BoolCheck.negM BoolCheck.negM 0 = true := by decide +kernel
  exact no_nine_pair
    (onlyLine_of_B (by decide +kernel))
    (onlyLine_of_B (by decide +kernel))
    hf5P hf5N
    (no_seven_residual_any posM_le hmaxP hneP0R hneP0C posM_res_ex)
    (no_seven_residual_any negM_le hmaxN hneN0R hneN0C negM_res_ex)
    (fun htf e1 e2 f1 f2 he hf' => noThreeForm5_of_B posM_le hmaxP hf5P hn5P htf e1 e2 f1 f2 he hf')
    (fun htf e1 e2 f1 f2 he hf' => noThreeForm5_of_B negM_le hmaxN hf5N hn5N htf e1 e2 f1 f2 he hf')
    (by rw [negM_eq_compl, sigOfMask_compl])
    9 (le_refl 9) f hf

end End4

end P69733


namespace BoolCheck

def posIdx : List Nat := [0, 6, 17, 7, 11, 13, 15, 22, 18, 24, 20]
def POS : List Nat := posIdx.map (fun k => (1 <<< k) <<< 6)
def NEG : Nat := (full25 ^^^ posM) <<< 6
def FMASK : Nat := full25 <<< 6
def TMASK : Nat := posM <<< 6

def foldRem (m : Nat) : List Nat → Nat → Bool
  | [], rem => Nat.beq rem 0
  | w::ws, rem =>
    if Nat.beq (w &&& m) 0 then foldRem m ws rem
    else
      let rem' := rem &&& w
      if Nat.beq rem' 0 then true else foldRem m ws rem'

def compatibleM (ws : List Nat) (chg : Nat) : List Nat → Bool
  | [] => true
  | m::ms =>
    if Nat.beq (m &&& chg) 0 then compatibleM ws chg ms
    else foldRem m ws NEG && compatibleM ws chg ms

def loopI (step : Nat → Nat → Nat → List Nat → Bool)
    (top : Bool) (lastId lastKey a : Nat) (p1 p2 : List Nat) : List Nat → Bool
  | [] => false
  | b::xs =>
    let ida := a &&& 63
    let idb := b &&& 63
    (if Nat.beq ida idb then false
     else if top && ((ida < 4 && idb < 4) || (ida >= 4 && idb >= 4)) then false
     else
       let mn := if ida ≤ idb then ida else idb
       let mx := if ida ≤ idb then idb else ida
       let key := mn * 32 + mx
       if ida != lastId && idb != lastId && key <= lastKey then false
       else step key a b (p1.reverseAux (p2.reverseAux xs))) ||
    loopI step top lastId lastKey a p1 (b::p2) xs

def loopO (step : Nat → Nat → Nat → List Nat → Bool)
    (top : Bool) (lastId lastKey : Nat) : List Nat → List Nat → Bool
  | _, [] => false
  | p1, a::xs => loopI step top lastId lastKey a p1 [] xs || loopO step top lastId lastKey (a::p1) xs

def explore44 : Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _, ws => ws.any (fun w => Nat.beq (w &&& FMASK) TMASK)
  | k+1, n, dup, lastId, lastKey, nextId, ws =>
    if n > k + 2 then false
    else if dup == 1 && n == k + 2 then false
    else
      let canDup := dup > 0 && n <= k + 1 && n >= 3
      loopO (fun key a b rest =>
        let va := a &&& FMASK
        let vb := b &&& FMASK
        let z1 := va &&& vb
        let z2 := va ||| vb
        (if z1 != va && z1 != vb && z1 != 0 && z1 != FMASK then
           let nw := z1 ||| nextId
           let nxt := nw :: rest
           if compatibleM nxt (va ^^^ vb) POS then
             explore44 k (n - 1) dup nextId key (nextId + 1) nxt ||
             (if canDup then explore44 k n (dup - 1) nextId key (nextId + 1) (nw :: nxt) else false)
           else false
         else false) ||
        (if z2 != va && z2 != vb && z2 != 0 && z2 != FMASK then
           let nw := z2 ||| nextId
           let nxt := nw :: rest
           if compatibleM nxt z2 POS then
             explore44 k (n - 1) dup nextId key (nextId + 1) nxt ||
             (if canDup then explore44 k n (dup - 1) nextId key (nextId + 1) (nw :: nxt) else false)
           else false
         else false)) (Nat.beq k 7) lastId lastKey [] ws

def run44 (ws : List Nat) : Bool :=
  compatibleM ws FMASK POS && explore44 8 8 1 99 0 8 ws

def families4 (isRow : Bool) : List (List Nat) :=
  let rng := (List.range 31).drop 1
  rng.flatMap (fun a => rng.flatMap (fun b => if b ≤ a then [] else
    rng.flatMap (fun c => if c ≤ b then [] else
      rng.filterMap (fun d => if d ≤ c then none else
        let ok := (List.range 5).all (fun i => (List.range 5).all (fun j =>
          pleM posM 0 isRow i j ||
          [a, b, c, d].any (fun m => Nat.testBit m i && !Nat.testBit m j)))
        if ok then some [a, b, c, d] else none))))

def initWires (rs cs : List Nat) : List Nat :=
  (List.range 4).map (fun i => (rowCylM rs[i]! <<< 6) ||| i) ++
  (List.range 4).map (fun i => (colCylM cs[i]! <<< 6) ||| (i + 4))

end BoolCheck

namespace P69733

section Dag44

open Classical in
noncomputable def pruneRedundant : Set Sig → List Gate → List Gate
  | _, [] => []
  | A, g :: rest =>
    if _h : g.1 ∈ A ∧ g.2.1 ∈ A ∧ gateOut g ∉ A then
      g :: pruneRedundant (step A g) rest
    else
      pruneRedundant A rest

def AllActive (A : Set Sig) : List Gate → Prop
  | [] => True
  | g :: rest => g.1 ∈ A ∧ g.2.1 ∈ A ∧ gateOut g ∉ A ∧ AllActive (step A g) rest

lemma step_eq_self {A : Set Sig} {g : Gate} (h : ¬ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ gateOut g ∉ A)) :
    step A g = A := by
  ext s
  simp only [step, Set.mem_union, Set.mem_setOf_eq, or_iff_left_iff_imp]
  intro ⟨h1, h2, h3⟩
  by_contra hs
  exact h ⟨h1, h2, h3 ▸ hs⟩

lemma step_eq_insert {A : Set Sig} {g : Gate} (h1 : g.1 ∈ A) (h2 : g.2.1 ∈ A) :
    step A g = insert (gateOut g) A := by
  ext s
  simp only [step, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro (hs | ⟨_, _, rfl⟩); exact Or.inr hs; exact Or.inl rfl
  · rintro (rfl | hs); exact Or.inr ⟨h1, h2, rfl⟩; exact Or.inl hs

lemma foldl_pruneRedundant (A : Set Sig) (gs : List Gate) :
    (pruneRedundant A gs).foldl step A = gs.foldl step A := by
  induction gs generalizing A with
  | nil => simp [pruneRedundant]
  | cons g rest ih =>
    dsimp [pruneRedundant]
    split_ifs with h
    · simp only [List.foldl_cons]; exact ih (step A g)
    · simp only [List.foldl_cons, step_eq_self h]; exact ih A

lemma length_pruneRedundant (A : Set Sig) (gs : List Gate) :
    (pruneRedundant A gs).length ≤ gs.length := by
  induction gs generalizing A with
  | nil => simp [pruneRedundant]
  | cons g rest ih =>
    dsimp [pruneRedundant]
    split_ifs with h
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih (step A g))
    · exact Nat.le_trans (ih A) (Nat.le_succ _)

lemma pruneRedundant_active (A : Set Sig) (gs : List Gate) :
    AllActive A (pruneRedundant A gs) := by
  induction gs generalizing A with
  | nil => simp [pruneRedundant, AllActive]
  | cons g rest ih =>
    dsimp [pruneRedundant]
    split_ifs with h
    · exact ⟨h.1, h.2.1, h.2.2, ih (step A g)⟩
    · exact ih A

lemma step_mono_pair {A : Set Sig} {i j : Fin 5}
    (hA : ∀ s ∈ A, ∀ z : Fin 5, (i, z) ∈ s → (j, z) ∈ s)
    (g : Gate) : ∀ s ∈ step A g, ∀ z : Fin 5, (i, z) ∈ s → (j, z) ∈ s := by
  intro s hs z hz
  rcases hs with hsA | ⟨h1, h2, rfl⟩
  · exact hA s hsA z hz
  · dsimp [gateOut] at hz ⊢
    split_ifs at hz ⊢
    · exact ⟨hA g.1 h1 z hz.1, hA g.2.1 h2 z hz.2⟩
    · exact Or.imp (hA g.1 h1 z) (hA g.2.1 h2 z) hz

lemma foldl_mono_pair {A : Set Sig} {gs : List Gate} {i j : Fin 5}
    (hA : ∀ s ∈ A, ∀ z : Fin 5, (i, z) ∈ s → (j, z) ∈ s) :
    ∀ s ∈ gs.foldl step A, ∀ z : Fin 5, (i, z) ∈ s → (j, z) ∈ s := by
  induction gs generalizing A with
  | nil => exact hA
  | cons g rest ih => exact ih (step_mono_pair hA g)

lemma step_mono_col {A : Set Sig} {i j : Fin 5}
    (hA : ∀ s ∈ A, ∀ z : Fin 5, (z, i) ∈ s → (z, j) ∈ s)
    (g : Gate) : ∀ s ∈ step A g, ∀ z : Fin 5, (z, i) ∈ s → (z, j) ∈ s := by
  intro s hs z hz
  rcases hs with hsA | ⟨h1, h2, rfl⟩
  · exact hA s hsA z hz
  · dsimp [gateOut] at hz ⊢
    split_ifs at hz ⊢
    · exact ⟨hA g.1 h1 z hz.1, hA g.2.1 h2 z hz.2⟩
    · exact Or.imp (hA g.1 h1 z) (hA g.2.1 h2 z) hz

lemma foldl_mono_col {A : Set Sig} {gs : List Gate} {i j : Fin 5}
    (hA : ∀ s ∈ A, ∀ z : Fin 5, (z, i) ∈ s → (z, j) ∈ s) :
    ∀ s ∈ gs.foldl step A, ∀ z : Fin 5, (z, i) ∈ s → (z, j) ∈ s := by
  induction gs generalizing A with
  | nil => exact hA
  | cons g rest ih => exact ih (step_mono_col hA g)

def rowAxis (s : Sig) : Axis := {i : Fin 5 | ∃ j : Fin 5, (i, j) ∈ s}
def colAxis (s : Sig) : Axis := {j : Fin 5 | ∃ i : Fin 5, (i, j) ∈ s}

lemma rowAxis_of_rowSig {a : Axis} : rowAxis {p : Pt | p.1 ∈ a} = a := by
  ext i; simp [rowAxis]

lemma colAxis_of_colSig {b : Axis} : colAxis {p : Pt | p.2 ∈ b} = b := by
  ext j; simp [colAxis]

lemma row_col_disj {s : Sig} (hr : RowSig s) (hc : ColSig s) (hne : s ≠ ∅) (hnu : s ≠ Set.univ) : False := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, hb⟩ := hc
  have hmem : ∃ p : Pt, p ∈ ({p : Pt | p.1 ∈ a} : Sig) := by
    by_contra h0; push Not at h0; apply hne; ext p; simp [h0 p]
  obtain ⟨⟨i0, j0⟩, hi0⟩ := hmem
  have hb_eq : ∀ p : Pt, p.1 ∈ a ↔ p.2 ∈ b := fun p => by
    have : p ∈ ({p : Pt | p.1 ∈ a} : Sig) ↔ p ∈ ({p : Pt | p.2 ∈ b} : Sig) := by rw [← hb]
    exact this
  have ha_univ : a = Set.univ := by
    ext i; simp only [Set.mem_univ, iff_true]
    exact (hb_eq (i, j0)).mpr ((hb_eq (i0, j0)).mp hi0)
  apply hnu; rw [ha_univ]; ext p; simp

open Classical in
lemma need_eight (hneR : BoolCheck.noEmbed3B BoolCheck.posM 0 true = true)
    (hneC : BoolCheck.noEmbed3B BoolCheck.posM 0 false = true)
    {B : Finset Sig} (hB : ∀ s ∈ B, s ∈ FreeSet)
    {gs : List Gate} (htgt : sigOfMask BoolCheck.posM ∈ gs.foldl step (↑B : Set Sig)) :
    4 ≤ (B.filter (fun s => RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)).card ∧
    4 ≤ (B.filter (fun s => ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)).card ∧
    8 ≤ B.card := by
  classical
  let Rf := B.filter (fun s => RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
  let Cf := B.filter (fun s => ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
  have hR : 4 ≤ Rf.card := by
    by_contra! low
    let S : Finset Axis := Rf.image rowAxis
    have hSc : S.card ≤ 3 := le_trans Finset.card_image_le (by omega)
    obtain ⟨i, j, hij, cmp⟩ := noAxis_of_noEmbed3B hneR S hSc
    apply hij
    intro z hz _
    refine foldl_mono_pair (A := (↑B : Set Sig)) (gs := gs) (i := i) (j := j) (fun s hs w hw => ?_)
      (sigOfMask BoolCheck.posM) htgt z hz
    have hsB : s ∈ B := hs
    rcases hB s hsB with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases he : ({p : Pt | p.1 ∈ a} : Sig) = ∅
      · rw [he] at hw; exact hw.elim
      · by_cases hu : ({p : Pt | p.1 ∈ a} : Sig) = Set.univ
        · rw [hu]; trivial
        · have hsR : ({p : Pt | p.1 ∈ a} : Sig) ∈ Rf := Finset.mem_filter.mpr ⟨hsB, ⟨a, rfl⟩, he, hu⟩
          have haS : a ∈ S := by
            rw [← rowAxis_of_rowSig (a := a)]
            exact Finset.mem_image_of_mem rowAxis hsR
          exact cmp a haS hw
    · exact hw
  have hC : 4 ≤ Cf.card := by
    by_contra! low
    let S : Finset Axis := Cf.image colAxis
    have hSc : S.card ≤ 3 := le_trans Finset.card_image_le (by omega)
    obtain ⟨i, j, hij, cmp⟩ := noAxis_of_noEmbed3B hneC S hSc
    apply hij
    intro z hz _
    refine foldl_mono_col (A := (↑B : Set Sig)) (gs := gs) (i := i) (j := j) (fun s hs w hw => ?_)
      (sigOfMask BoolCheck.posM) htgt z hz
    have hsB : s ∈ B := hs
    rcases hB s hsB with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hw
    · by_cases he : ({p : Pt | p.2 ∈ b} : Sig) = ∅
      · rw [he] at hw; exact hw.elim
      · by_cases hu : ({p : Pt | p.2 ∈ b} : Sig) = Set.univ
        · rw [hu]; trivial
        · have hsC : ({p : Pt | p.2 ∈ b} : Sig) ∈ Cf := Finset.mem_filter.mpr ⟨hsB, ⟨b, rfl⟩, he, hu⟩
          have hbS : b ∈ S := by
            rw [← colAxis_of_colSig (b := b)]
            exact Finset.mem_image_of_mem colAxis hsC
          exact cmp b hbS hw
  have hdisj : Disjoint Rf Cf := Finset.disjoint_left.mpr (fun s h1 h2 => by
    have p1 := (Finset.mem_filter.mp h1).2
    have p2 := (Finset.mem_filter.mp h2).2
    exact row_col_disj p1.1 p2.1 p1.2.1 p1.2.2)
  have hsub : Rf ∪ Cf ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h8 : 8 ≤ B.card := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    omega
  exact ⟨hR, hC, h8⟩

open Classical in
noncomputable def usedSlice (W : Finset Sig) : List Gate → Finset Sig × List Gate
  | [] => (W, [])
  | g :: rest =>
    let res := usedSlice W rest
    if _h : gateOut g ∈ res.1 then
      (insert g.1 (insert g.2.1 (res.1.erase (gateOut g))), g :: res.2)
    else
      res

inductive ExactTrace (W : Finset Sig) : List Gate → Finset Sig → Prop
  | nil : ExactTrace W [] W
  | cons {g : Gate} {rest : List Gate} {W_mid W_out : Finset Sig} :
      ExactTrace W rest W_mid →
      gateOut g ∈ W_mid →
      W_out = insert g.1 (insert g.2.1 (W_mid.erase (gateOut g))) →
      ExactTrace W (g :: rest) W_out

lemma usedSlice_spec {W : Finset Sig} {gs : List Gate} :
    ∀ {A : Set Sig}, AllActive A gs → (↑W : Set Sig) ⊆ gs.foldl step A →
      let (W0, hs) := usedSlice W gs
      (↑W0 : Set Sig) ⊆ A ∧ hs.length ≤ gs.length ∧ ExactTrace W hs W0 ∧
      (∀ B : Set Sig, (↑W0 : Set Sig) ⊆ B → B ⊆ A → AllActive B hs ∧ (↑W : Set Sig) ⊆ hs.foldl step B) := by
  induction gs with
  | nil =>
    intro A _ hW
    refine ⟨hW, le_refl 0, ExactTrace.nil, fun B hWB _ => ⟨trivial, fun x hx => hWB hx⟩⟩
  | cons g rest ih =>
    intro A ⟨h1, h2, h3, hact⟩ hW
    simp only [List.foldl_cons] at hW
    obtain ⟨hsub_r, hlen_r, htr_r, hB_r⟩ := ih hact hW
    dsimp [usedSlice]
    split_ifs with hmem
    · refine ⟨?_, Nat.succ_le_succ hlen_r, ExactTrace.cons htr_r hmem rfl, fun B hWB hBA => ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_diff, Finset.mem_coe] at hx
        rcases hx with rfl | rfl | ⟨hx1, hx2⟩
        · exact h1
        · exact h2
        · have hxA := hsub_r hx1
          rw [step_eq_insert h1 h2] at hxA
          exact hxA.resolve_left hx2
      · have hg1 : g.1 ∈ B := hWB (by simp)
        have hg2 : g.2.1 ∈ B := hWB (by simp)
        have hg3 : gateOut g ∉ B := fun hb => h3 (hBA hb)
        have hW_sub_step : (↑(usedSlice W rest).1 : Set Sig) ⊆ step B g := by
          rw [step_eq_insert hg1 hg2]
          intro x hx
          by_cases hgx : x = gateOut g
          · exact Or.inl hgx
          · exact Or.inr (hWB (by simp [hx, hgx]))
        have hstep_sub : step B g ⊆ step A g := by
          rw [step_eq_insert hg1 hg2, step_eq_insert h1 h2]
          exact Set.insert_subset_insert hBA
        obtain ⟨hact_r, hW_fold⟩ := hB_r (step B g) hW_sub_step hstep_sub
        exact ⟨⟨hg1, hg2, hg3, hact_r⟩, hW_fold⟩
    · have hsub_A : (↑(usedSlice W rest).1 : Set Sig) ⊆ A := by
        intro x hx
        have hxA := hsub_r hx
        rw [step_eq_insert h1 h2] at hxA
        rcases hxA with rfl | hxA
        · exact (hmem hx).elim
        · exact hxA
      refine ⟨hsub_A, Nat.le_trans hlen_r (Nat.le_succ _), htr_r, fun B hWB hBA => ?_⟩
      exact hB_r B hWB (hBA.trans (by rw [step_eq_insert h1 h2]; exact Set.subset_insert _ _))

lemma active_inputs_ne {A : Set Sig} {g : Gate} (h1 : g.1 ∈ A) (h2 : g.2.1 ∈ A) (h3 : gateOut g ∉ A) :
    g.1 ≠ g.2.1 := by
  intro heq
  apply h3
  dsimp [gateOut]
  split_ifs <;> simp [heq, h2]

lemma exactTrace_card_le {W : Finset Sig} {hs : List Gate} {W0 : Finset Sig}
    (htr : ExactTrace W hs W0) : W0.card ≤ W.card + hs.length := by
  induction htr with
  | nil => simp
  | @cons g rest W_mid W_out _ hmem hW_eq ih =>
    subst hW_eq
    have h1 := Finset.card_insert_le g.1 (insert g.2.1 (W_mid.erase (gateOut g)))
    have h2 := Finset.card_insert_le g.2.1 (W_mid.erase (gateOut g))
    have h3 : (W_mid.erase (gateOut g)).card = W_mid.card - 1 := Finset.card_erase_of_mem hmem
    have h4 : 0 < W_mid.card := Finset.card_pos.mpr ⟨_, hmem⟩
    simp only [List.length_cons]
    omega

open Classical in
noncomputable def formulaOfFree (s : Sig) : Formula :=
  if h : RowSig s then .row h.choose
  else if hc : ColSig s then .col hc.choose
  else .row ∅

lemma formulaOfFree_eval {s : Sig} (hs : s ∈ FreeSet) : (formulaOfFree s).eval = s := by
  dsimp [formulaOfFree]
  rcases hs with hr | hc
  · rw [dif_pos hr]; exact hr.choose_spec.symm
  · by_cases hr : RowSig s
    · rw [dif_pos hr]; exact hr.choose_spec.symm
    · rw [dif_neg hr, dif_pos hc]; exact hc.choose_spec.symm

lemma formulaOfFree_leaf {s : Sig} : (formulaOfFree s).leafCount = 1 := by
  dsimp [formulaOfFree]
  split_ifs <;> rfl

open Classical in
noncomputable def popFormula (x : Sig) : List (Sig × Formula) → Option (Formula × List (Sig × Formula))
  | [] => none
  | (s, f) :: rest =>
    if s = x then some (f, rest)
    else match popFormula x rest with
      | none => none
      | some (f', rest') => some (f', (s, f) :: rest')

lemma popFormula_spec {x : Sig} {env : List (Sig × Formula)} {f : Formula} {env' : List (Sig × Formula)}
    (h : popFormula x env = some (f, env'))
    (heval : ∀ p ∈ env, p.2.eval = p.1) :
    f.eval = x ∧
    (∀ p ∈ env', p.2.eval = p.1) ∧
    (env.map Prod.fst).Perm (x :: env'.map Prod.fst) ∧
    (env.map (fun p => p.2.leafCount)).sum = f.leafCount + (env'.map (fun p => p.2.leafCount)).sum := by
  induction env generalizing f env' with
  | nil => simp [popFormula] at h
  | cons hd tl ih =>
    rcases hd with ⟨s, fs⟩
    dsimp [popFormula] at h
    split_ifs at h with hsx
    · cases h
      subst hsx
      refine ⟨heval (s, f) (by simp), fun p hp => heval p (by simp [hp]), List.Perm.refl _, ?_⟩
      simp
    · match hrec : popFormula x tl with
      | none => rw [hrec] at h; cases h
      | some (f', rest') =>
        rw [hrec] at h
        cases h
        obtain ⟨hf', hev', hperm, hsum⟩ := ih hrec (fun p hp => heval p (by simp [hp]))
        refine ⟨hf', fun p hp => ?_, ?_, ?_⟩
        · rw [List.mem_cons] at hp
          rcases hp with hp0 | hp
          · rw [hp0]; exact heval (s, fs) (by simp)
          · exact hev' p hp
        · simp only [List.map_cons]
          exact (hperm.cons s).trans (List.Perm.swap x s _)
        · simp only [List.map_cons, List.sum_cons]
          omega

lemma popFormula_of_mem {x : Sig} {env : List (Sig × Formula)} (hx : x ∈ env.map Prod.fst) :
    ∃ f env', popFormula x env = some (f, env') := by
  induction env with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨s, fs⟩
    dsimp [popFormula]
    by_cases hsx : s = x
    · rw [if_pos hsx]; exact ⟨fs, tl, rfl⟩
    · rw [if_neg hsx]
      have hx' : x ∈ tl.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hsx)
      obtain ⟨f', rest', hrec⟩ := ih hx'
      rw [hrec]
      exact ⟨f', (s, fs) :: rest', rfl⟩

lemma formula_of_env_step {x y z : Sig} {op : Bool} (hz : z = gateOut (x, y, op))
    {env env1 env2 : List (Sig × Formula)} {fx fy : Formula}
    (h1 : popFormula x env = some (fx, env1))
    (h2 : popFormula y env1 = some (fy, env2))
    (heval : ∀ p ∈ env, p.2.eval = p.1) :
    let env' := (z, Formula.join op fx fy) :: env2
    (∀ p ∈ env', p.2.eval = p.1) ∧
    (env'.map Prod.fst).Perm (z :: env2.map Prod.fst) ∧
    (env.map Prod.fst).Perm (x :: y :: env2.map Prod.fst) ∧
    (env'.map (fun p => p.2.leafCount)).sum = (env.map (fun p => p.2.leafCount)).sum := by
  obtain ⟨hfx, hev1, hp1, hs1⟩ := popFormula_spec h1 heval
  obtain ⟨hfy, hev2, hp2, hs2⟩ := popFormula_spec h2 hev1
  refine ⟨?_, List.Perm.refl _, ?_, ?_⟩
  · intro p hp
    rw [List.mem_cons] at hp
    rcases hp with hp0 | hs
    · rw [hp0]; simp [hz, gateOut, Formula.eval, hfx, hfy]
    · exact hev2 _ hs
  · exact hp1.trans (hp2.cons x)
  · simp only [List.map_cons, List.sum_cons, Formula.leafCount]
    omega

lemma list_eq_singleton_of_count {α : Type*} [DecidableEq α] {l : List α} {t : α}
    (hc : ∀ s : α, l.count s = if s = t then 1 else 0) : l = [t] := by
  cases l with
  | nil => have := hc t; simp at this
  | cons x xs =>
    have hx : x = t := by
      have h1 := hc x
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h1
      by_cases hxt : x = t
      · exact hxt
      · simp [hxt] at h1
    subst hx
    have hxs : ∀ s, xs.count s = 0 := fun s => by
      have hs := hc s
      simp only [List.count_cons, beq_iff_eq] at hs
      by_cases hst : s = x <;> simp_all
    cases xs with
    | nil => rfl
    | cons y ys => have := hxs y; simp at this

open Classical in
lemma env_singleton_of_count {env : List (Sig × Formula)} {t : Sig}
    (hc : ∀ s : Sig, (env.map Prod.fst).count s = if s = t then 1 else 0) :
    ∃ f, env = [(t, f)] := by
  have hm := list_eq_singleton_of_count hc
  cases env with
  | nil => simp at hm
  | cons hd tl =>
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hd.2, rfl⟩

lemma perm_count_update {x y z : Sig} {l1 l2 : List Sig} [DecidableEq Sig]
    (hp : l1.Perm (x :: y :: l2)) (_hxy : x ≠ y) (_hzx : z ≠ x) (_hzy : z ≠ y) :
    ∀ s, ((z :: l2).count s) = l1.count s + (if s = z then 1 else 0) - (if s = x then 1 else 0) - (if s = y then 1 else 0) := by
  intro s
  have hce := hp.count_eq (a := s)
  simp only [List.count_cons, beq_iff_eq] at hce ⊢
  rw [hce]
  by_cases hsx : x = s <;> by_cases hsy : y = s <;> by_cases hsz : z = s <;>
    simp_all [eq_comm] <;> omega

structure GateSeq (n : Nat) (W0 Wt : Finset Sig) where
  g : Fin n → Gate
  W : Fin (n + 1) → Finset Sig
  A : Fin (n + 1) → Set Sig
  W_start : W 0 = W0
  W_end : W ⟨n, Nat.lt_succ_self n⟩ = Wt
  A_start : A 0 = FreeSet
  A_step : ∀ j : Fin n, A j.succ = step (A j.castSucc) (g j)
  active : ∀ j : Fin n, (g j).1 ∈ A j.castSucc ∧ (g j).2.1 ∈ A j.castSucc ∧ gateOut (g j) ∉ A j.castSucc
  used : ∀ j : Fin n, gateOut (g j) ∈ W j.succ ∧
    W j.castSucc = insert (g j).1 (insert (g j).2.1 ((W j.succ).erase (gateOut (g j))))

lemma exactTrace_to_gateSeq {W : Finset Sig} {hs : List Gate} {W0 : Finset Sig}
    (htr : ExactTrace W hs W0) :
    ∀ {A0 : Set Sig}, AllActive A0 hs →
    ∃ (g : Fin hs.length → Gate) (Ws : Fin (hs.length + 1) → Finset Sig) (As : Fin (hs.length + 1) → Set Sig),
      Ws 0 = W0 ∧ Ws ⟨hs.length, Nat.lt_succ_self _⟩ = W ∧ As 0 = A0 ∧
      (∀ j : Fin hs.length, As j.succ = step (As j.castSucc) (g j)) ∧
      (∀ j : Fin hs.length, (g j).1 ∈ As j.castSucc ∧ (g j).2.1 ∈ As j.castSucc ∧ gateOut (g j) ∉ As j.castSucc) ∧
      (∀ j : Fin hs.length, gateOut (g j) ∈ Ws j.succ ∧
        Ws j.castSucc = insert (g j).1 (insert (g j).2.1 ((Ws j.succ).erase (gateOut (g j))))) := by
  induction htr with
  | nil =>
    intro A0 _
    refine ⟨Fin.elim0, fun _ => W, fun _ => A0, rfl, rfl, rfl, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | @cons g0 rest W_mid W_out htr_r hmem hW_eq ih =>
    intro A0 ⟨h1, h2, h3, hact⟩
    obtain ⟨gr, Wr, Ar, hWs, hWe, hAs, hAst, hAac, hWu⟩ := ih hact
    let n := rest.length
    let g' : Fin (n + 1) → Gate := Fin.cases g0 gr
    let Ws' : Fin (n + 2) → Finset Sig := Fin.cases W_out Wr
    let As' : Fin (n + 2) → Set Sig := Fin.cases A0 Ar
    refine ⟨g', Ws', As', rfl, hWe, rfl, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ ?_ j
      · simpa [As', g', hAs]
      · intro k; exact hAst k
    · refine Fin.cases ?_ ?_ j
      · exact ⟨h1, h2, h3⟩
      · intro k; exact hAac k
    · refine Fin.cases ?_ ?_ j
      · simp only [Ws', g', Fin.cases_succ, hWs]; exact ⟨hmem, hW_eq⟩
      · intro k; exact hWu k

open Classical in
lemma gateSeq_step_card {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt) (j : Fin n) :
    (gs.W j.castSucc).card ≤ (gs.W j.succ).card + 1 ∧
    ((gs.W j.castSucc).card = (gs.W j.succ).card + 1 ↔
      (gs.g j).1 ∉ (gs.W j.succ).erase (gateOut (gs.g j)) ∧
      (gs.g j).2.1 ∉ (gs.W j.succ).erase (gateOut (gs.g j))) := by
  obtain ⟨hmem, hW_eq⟩ := gs.used j
  obtain ⟨h1, h2, h3⟩ := gs.active j
  have hne := active_inputs_ne h1 h2 h3
  let U := (gs.W j.succ).erase (gateOut (gs.g j))
  have he : U.card = (gs.W j.succ).card - 1 := Finset.card_erase_of_mem hmem
  have hp : 0 < (gs.W j.succ).card := Finset.card_pos.mpr ⟨_, hmem⟩
  have hUc : U.card + 1 = (gs.W j.succ).card := by omega
  rw [hW_eq]
  change (insert (gs.g j).1 (insert (gs.g j).2.1 U)).card ≤ (gs.W j.succ).card + 1 ∧ _
  by_cases ha : (gs.g j).1 ∈ U <;> by_cases hb : (gs.g j).2.1 ∈ U
  · rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
    exact ⟨by omega, ⟨fun h => by omega, fun h => (h.1 ha).elim⟩⟩
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha), Finset.card_insert_of_notMem hb]
    exact ⟨by omega, ⟨fun h => by omega, fun h => (h.1 ha).elim⟩⟩
  · rw [Finset.insert_eq_of_mem hb, Finset.card_insert_of_notMem ha]
    exact ⟨by omega, ⟨fun h => by omega, fun h => (h.2 hb).elim⟩⟩
  · have ha' : (gs.g j).1 ∉ insert (gs.g j).2.1 U := by simp [ha, hne]
    rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb]
    exact ⟨by omega, ⟨fun _ => ⟨ha, hb⟩, fun _ => by omega⟩⟩

open Classical in
lemma gateSeq_W_sub_A {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt)
    (hW0 : ↑W0 ⊆ FreeSet) : ∀ k : Fin (n + 1), (↑(gs.W k) : Set Sig) ⊆ gs.A k := by
  intro k
  induction k using Fin.induction with
  | zero => simpa [gs.W_start, gs.A_start] using hW0
  | succ j ih =>
    rw [gs.A_step j, step_eq_insert (gs.active j).1 (gs.active j).2.1]
    intro x hx
    by_cases hxg : x = gateOut (gs.g j)
    · exact Or.inl hxg
    · right
      apply ih
      rw [(gs.used j).2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxg, hx⟩))

open Classical in
lemma gateSeq_out_not_mem_W {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt)
    (hW0 : ↑W0 ⊆ FreeSet) (j : Fin n) : gateOut (gs.g j) ∉ gs.W j.castSucc := by
  intro hm
  exact (gs.active j).2.2 (gateSeq_W_sub_A gs hW0 j.castSucc hm)

lemma gsW_card_eq {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt)
    {k1 k2 : Fin (n + 1)} (h : k1.val = k2.val) :
    (gs.W k1).card = (gs.W k2).card := by
  have he : k1 = k2 := Fin.ext h
  rw [he]

lemma gsA_mono {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt) :
    ∀ {a b : Fin (n + 1)}, a.val ≤ b.val → gs.A a ⊆ gs.A b := by
  suffices h : ∀ (d : Nat) (a b : Fin (n + 1)), b.val - a.val = d → a.val ≤ b.val → gs.A a ⊆ gs.A b by
    intro a b hab; exact h (b.val - a.val) a b rfl hab
  intro d
  induction d with
  | zero =>
    intro a b hd hab
    have : a = b := Fin.ext (by omega)
    rw [this]
  | succ d' ih =>
    intro a b hd hab
    let ja : Fin n := ⟨a.val, by omega⟩
    have h1 : gs.A a ⊆ gs.A ja.succ := by
      have hae : a = ja.castSucc := rfl
      rw [hae, gs.A_step ja, step_eq_insert (gs.active ja).1 (gs.active ja).2.1]
      exact Set.subset_insert _ _
    exact h1.trans (ih ja.succ b (by simp [ja]; omega) (by simp [ja]; omega))

open Classical in
lemma gateSeq_card_sub_bound {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt) :
    ∀ (a b : Nat) (hab : a ≤ b) (hbn : b ≤ n),
      (gs.W ⟨a, by omega⟩).card ≤ (gs.W ⟨b, by omega⟩).card + (b - a) := by
  suffices h : ∀ d a b : Nat, b - a = d → ∀ (hab : a ≤ b) (hbn : b ≤ n),
      (gs.W ⟨a, by omega⟩).card ≤ (gs.W ⟨b, by omega⟩).card + d by
    intro a b hab hbn; exact h (b - a) a b rfl hab hbn
  intro d
  induction d with
  | zero =>
    intro a b hd hab hbn
    have hae : a = b := by omega
    rw [gsW_card_eq gs (k1 := ⟨a, by omega⟩) (k2 := ⟨b, by omega⟩) hae]
    omega
  | succ d' ih =>
    intro a b hd hab hbn
    let j : Fin n := ⟨a, by omega⟩
    have hsc := (gateSeq_step_card gs j).1
    have hih := ih (a + 1) b (by omega) (by omega) hbn
    have h1 := gsW_card_eq gs (k1 := ⟨a, by omega⟩) (k2 := j.castSucc) rfl
    have h2 := gsW_card_eq gs (k1 := ⟨a + 1, by omega⟩) (k2 := j.succ) rfl
    rw [h1]; rw [h2] at hih
    omega

open Classical in
lemma gateSeq_card_bound {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt) :
    ∀ k : Fin (n + 1), (gs.W k).card ≤ Wt.card + (n - k.val) := by
  intro k
  have h := gateSeq_card_sub_bound gs k.val n (by omega) (le_refl n)
  have hk1 := gsW_card_eq gs (k1 := ⟨k.val, by omega⟩) (k2 := k) rfl
  have hk2 := gsW_card_eq gs (k1 := ⟨n, by omega⟩) (k2 := ⟨n, Nat.lt_succ_self n⟩) rfl
  rw [hk1, hk2, gs.W_end] at h
  exact h

open Classical in
lemma gateSeq_formula_of_allPlusOne {n : Nat} {W0 Wt : Finset Sig} (gs : GateSeq n W0 Wt)
    (hW0 : ↑W0 ⊆ FreeSet) (htgt : Wt = {sigOfMask BoolCheck.posM})
    (hcard : W0.card = Wt.card + n) :
    ∃ f : Formula, f.eval = sigOfMask BoolCheck.posM ∧ f.leafCount = W0.card := by
  have hall : ∀ j : Fin n, (gs.W j.castSucc).card = (gs.W j.succ).card + 1 := by
    intro j
    by_contra hne
    have h1 := (gateSeq_step_card gs j).1
    have hlt : (gs.W j.castSucc).card ≤ (gs.W j.succ).card := by omega
    have hb_up := gateSeq_card_sub_bound gs 0 j.val (Nat.zero_le _) (by omega)
    have h0' := gsW_card_eq gs (k1 := ⟨0, by omega⟩) (k2 := 0) rfl
    have hj' := gsW_card_eq gs (k1 := ⟨j.val, by omega⟩) (k2 := j.castSucc) rfl
    rw [h0', hj', gs.W_start] at hb_up
    have hj_end := gateSeq_card_bound gs j.succ
    simp only [Fin.val_succ] at hj_end
    omega
  have hrun : ∀ k : Fin (n + 1),
      ∃ env : List (Sig × Formula),
        (∀ p ∈ env, p.2.eval = p.1) ∧
        (∀ s : Sig, (env.map Prod.fst).count s = if s ∈ gs.W k then 1 else 0) ∧
        (env.map (fun p => p.2.leafCount)).sum = W0.card := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨W0.toList.map (fun s => (s, formulaOfFree s)), ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        exact formulaOfFree_eval (hW0 (Finset.mem_toList.mp hs))
      · intro s
        rw [gs.W_start, List.map_map]
        have hnd : W0.toList.Nodup := Finset.nodup_toList W0
        have hmap : List.map (Prod.fst ∘ fun s => (s, formulaOfFree s)) W0.toList = W0.toList := by
          clear hnd; induction W0.toList <;> simp [*]
        rw [hmap]
        by_cases hs : s ∈ W0
        · simp [hs, List.Nodup.count hnd, Finset.mem_toList.mpr hs]
        · have hnot : s ∉ W0.toList := by rw [Finset.mem_toList]; exact hs
          simp [hs, List.count_eq_zero.mpr hnot]
      · rw [List.map_map]
        have hlen : (W0.toList.map (fun x => (formulaOfFree x).leafCount)) = List.replicate W0.toList.length 1 := by
          apply List.ext_getElem <;> simp [formulaOfFree_leaf]
        change (W0.toList.map (fun x => (formulaOfFree x).leafCount)).sum = W0.card
        rw [hlen, List.sum_replicate, smul_eq_mul, mul_one, Finset.length_toList]
    | succ j ih =>
      obtain ⟨env, heval, hcnt, hsum⟩ := ih
      have hplus := (gateSeq_step_card gs j).2.mp (hall j)
      have hne := active_inputs_ne (gs.active j).1 (gs.active j).2.1 (gs.active j).2.2
      have hmem1 : (gs.g j).1 ∈ gs.W j.castSucc := by rw [(gs.used j).2]; simp
      have hmem2 : (gs.g j).2.1 ∈ gs.W j.castSucc := by rw [(gs.used j).2]; simp
      have hnotin : gateOut (gs.g j) ∉ gs.W j.castSucc := gateSeq_out_not_mem_W gs hW0 j
      have hmx1 : (gs.g j).1 ∈ env.map Prod.fst := List.count_pos_iff.mp (by rw [hcnt]; simp [hmem1])
      obtain ⟨f1, env1, hp1⟩ := popFormula_of_mem hmx1
      obtain ⟨_, _, hperm1, _⟩ := popFormula_spec hp1 heval
      have hmx2 : (gs.g j).2.1 ∈ env1.map Prod.fst := List.count_pos_iff.mp (by
        have hc := hperm1.count_eq (a := (gs.g j).2.1)
        have hcj := hcnt (gs.g j).2.1
        rw [hcj] at hc
        simp only [List.count_cons, beq_iff_eq, hmem2, ↓reduceIte, hne] at hc
        omega)
      obtain ⟨f2, env2, hp2⟩ := popFormula_of_mem hmx2
      have hg_eta : ((gs.g j).1, (gs.g j).2.1, (gs.g j).2.2) = gs.g j := rfl
      obtain ⟨hev', _, hperm_both, hsum'⟩ := formula_of_env_step (op := (gs.g j).2.2) (by rw [hg_eta]) hp1 hp2 heval
      refine ⟨(gateOut (gs.g j), Formula.join (gs.g j).2.2 f1 f2) :: env2, hev', ?_, by omega⟩
      intro s
      have hcu := perm_count_update (z := gateOut (gs.g j)) hperm_both hne
        (fun h => hnotin (by rw [h]; exact hmem1)) (fun h => hnotin (by rw [h]; exact hmem2)) s
      have hcs := hcnt s
      have hg_mem := (gs.used j).1
      have hW_eq := (gs.used j).2
      have hnotW1 : (gs.g j).1 ∉ gs.W j.succ := fun hm =>
        hplus.1 (Finset.mem_erase.mpr ⟨fun h => hnotin (by rw [← h]; exact hmem1), hm⟩)
      have hnotW2 : (gs.g j).2.1 ∉ gs.W j.succ := fun hm =>
        hplus.2 (Finset.mem_erase.mpr ⟨fun h => hnotin (by rw [← h]; exact hmem2), hm⟩)
      have hne13 : gateOut (gs.g j) ≠ (gs.g j).1 := fun h => hnotin (by rw [h]; exact hmem1)
      have hne23 : gateOut (gs.g j) ≠ (gs.g j).2.1 := fun h => hnotin (by rw [h]; exact hmem2)
      change List.count s (gateOut (gs.g j) :: List.map Prod.fst env2) = _
      rw [hcu, hcs]
      by_cases hs1 : s = (gs.g j).1
      · simp [hs1, hmem1, hnotW1, hne, hne13.symm]
      · by_cases hs2 : s = (gs.g j).2.1
        · simp [hs2, hmem2, hnotW2, hne.symm, hne23.symm]
        · by_cases hs3 : s = gateOut (gs.g j)
          · simp [hs3, hnotin, hg_mem, hne13, hne23]
          · have heqv : s ∈ gs.W j.castSucc ↔ s ∈ gs.W j.succ := by
              rw [hW_eq]; simp [hs1, hs2, Finset.mem_erase, hs3]
            simp [hs1, hs2, hs3, heqv]
  obtain ⟨env, heval, hcnt, hsum⟩ := hrun ⟨n, Nat.lt_succ_self n⟩
  rw [gs.W_end, htgt] at hcnt
  have hcnt' : ∀ s, (env.map Prod.fst).count s = if s = sigOfMask BoolCheck.posM then 1 else 0 := fun s => by
    simpa [Finset.mem_singleton] using hcnt s
  obtain ⟨f, rfl⟩ := env_singleton_of_count hcnt'
  exact ⟨f, heval (sigOfMask BoolCheck.posM, f) (by simp), by simpa using hsum⟩

open Classical in
lemma gateSeq_dup_or_trace {W0 Wt : Finset Sig} (gs : GateSeq 8 W0 Wt)
    (hW0 : ↑W0 ⊆ FreeSet) (hW0c : W0.card = 8) (htgt : Wt = {sigOfMask BoolCheck.posM}) :
    (∃ f : Formula, f.eval = sigOfMask BoolCheck.posM ∧ f.leafCount = 9) ∨
    (∃ (i j_dup : Fin 8) (u : Sig),
      i.val < j_dup.val ∧ j_dup.val ≤ 6 ∧
      (∀ j : Fin 8, j ≠ j_dup → (gs.W j.castSucc).card = (gs.W j.succ).card + 1) ∧
      (gs.W j_dup.castSucc).card = (gs.W j_dup.succ).card ∧
      u ∈ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) ∧
      (u = (gs.g j_dup).1 ∨ u = (gs.g j_dup).2.1) ∧
      gateOut (gs.g i) = u ∧
      (∀ k : Fin 8, i.val < k.val → k.val ≤ j_dup.val → u ∈ gs.W k.castSucc)) := by
  have hex : ∃ j_dup : Fin 8, (gs.W j_dup.castSucc).card ≠ (gs.W j_dup.succ).card + 1 := by
    by_contra hno
    push Not at hno
    have hsum : ∀ (k : Nat) (hk : k ≤ 8), (gs.W ⟨k, by omega⟩).card = 8 - k := by
      intro k hk
      induction k with
      | zero => simpa [gs.W_start] using hW0c
      | succ k' ih =>
        have hk' : k' < 8 := by omega
        have hk0 := hno ⟨k', hk'⟩
        have hih := ih (by omega)
        have e1 := gsW_card_eq gs (k1 := ⟨k', by omega⟩) (k2 := (⟨k', hk'⟩ : Fin 8).castSucc) rfl
        have e2 := gsW_card_eq gs (k1 := ⟨k' + 1, by omega⟩) (k2 := (⟨k', hk'⟩ : Fin 8).succ) rfl
        rw [e2]; rw [e1] at hih; omega
    have h8 := hsum 8 (le_refl 8)
    have h8c : (gs.W ⟨8, by omega⟩).card = 1 := by
      have e := gsW_card_eq gs (k1 := ⟨8, by omega⟩) (k2 := ⟨8, Nat.lt_succ_self 8⟩) rfl
      rw [e, gs.W_end, htgt, Finset.card_singleton]
    omega
  obtain ⟨j_dup, hjd_ne⟩ := hex
  have hjd_le : (gs.W j_dup.castSucc).card ≤ (gs.W j_dup.succ).card := by
    have := (gateSeq_step_card gs j_dup).1; omega
  have hjd_eq : (gs.W j_dup.castSucc).card = (gs.W j_dup.succ).card ∧
      ∀ j : Fin 8, j ≠ j_dup → (gs.W j.castSucc).card = (gs.W j.succ).card + 1 := by
    have hgap : ∀ a b : Fin 8, a.val < b.val →
        (gs.W a.castSucc).card ≤ (gs.W a.succ).card →
        (gs.W b.castSucc).card ≤ (gs.W b.succ).card → False := by
      intro a b hab ha hb
      have h1 := gateSeq_card_sub_bound gs 0 a.val (Nat.zero_le _) (by omega)
      have h2 := gateSeq_card_sub_bound gs (a.val + 1) b.val (by omega) (by omega)
      have h3 := gateSeq_card_sub_bound gs (b.val + 1) 8 (by omega) (le_refl 8)
      have e0 := gsW_card_eq gs (k1 := ⟨0, by omega⟩) (k2 := 0) rfl
      have ea1 := gsW_card_eq gs (k1 := ⟨a.val, by omega⟩) (k2 := a.castSucc) rfl
      have ea2 := gsW_card_eq gs (k1 := ⟨a.val + 1, by omega⟩) (k2 := a.succ) rfl
      have eb1 := gsW_card_eq gs (k1 := ⟨b.val, by omega⟩) (k2 := b.castSucc) rfl
      have eb2 := gsW_card_eq gs (k1 := ⟨b.val + 1, by omega⟩) (k2 := b.succ) rfl
      have e8 : (gs.W ⟨8, by omega⟩).card = 1 := by
        rw [gsW_card_eq gs (k1 := ⟨8, by omega⟩) (k2 := ⟨8, Nat.lt_succ_self 8⟩) rfl, gs.W_end, htgt, Finset.card_singleton]
      rw [e0, ea1, gs.W_start, hW0c] at h1
      rw [ea2, eb1] at h2
      rw [eb2, e8] at h3
      omega
    have hother : ∀ j : Fin 8, j ≠ j_dup → (gs.W j.castSucc).card = (gs.W j.succ).card + 1 := by
      intro j hj
      by_contra hne2
      have hlt2 : (gs.W j.castSucc).card ≤ (gs.W j.succ).card := by
        have := (gateSeq_step_card gs j).1; omega
      have hne_val := Fin.val_ne_of_ne hj
      rcases Nat.lt_or_gt_of_ne hne_val with h | h
      · exact hgap j j_dup h hlt2 hjd_le
      · exact hgap j_dup j h hjd_le hlt2
    have heq : (gs.W j_dup.castSucc).card = (gs.W j_dup.succ).card := by
      by_contra hne2
      have hlt2 : (gs.W j_dup.castSucc).card + 1 ≤ (gs.W j_dup.succ).card := by omega
      have h1 := gateSeq_card_sub_bound gs 0 j_dup.val (Nat.zero_le _) (by omega)
      have h2 := gateSeq_card_sub_bound gs (j_dup.val + 1) 8 (by omega) (le_refl 8)
      have e0 := gsW_card_eq gs (k1 := ⟨0, by omega⟩) (k2 := 0) rfl
      have ej1 := gsW_card_eq gs (k1 := ⟨j_dup.val, by omega⟩) (k2 := j_dup.castSucc) rfl
      have ej2 := gsW_card_eq gs (k1 := ⟨j_dup.val + 1, by omega⟩) (k2 := j_dup.succ) rfl
      have e8 : (gs.W ⟨8, by omega⟩).card = 1 := by
        rw [gsW_card_eq gs (k1 := ⟨8, by omega⟩) (k2 := ⟨8, Nat.lt_succ_self 8⟩) rfl, gs.W_end, htgt, Finset.card_singleton]
      rw [e0, ej1, gs.W_start, hW0c] at h1
      rw [ej2, e8] at h2
      omega
    exact ⟨heq, hother⟩
  have hj_le6 : j_dup.val ≤ 6 := by
    by_contra h7
    have hj7 : j_dup = 7 := Fin.ext (by omega)
    subst hj7
    have hu := (gs.used 7).2
    have hW8 : gs.W (7 : Fin 8).succ = {sigOfMask BoolCheck.posM} := by
      rw [show (7 : Fin 8).succ = ⟨8, by omega⟩ from rfl, gs.W_end, htgt]
    have hg7_mem : gateOut (gs.g 7) ∈ gs.W (7 : Fin 8).succ := (gs.used 7).1
    rw [hW8, Finset.mem_singleton] at hg7_mem
    have h8e : (gs.W (7 : Fin 8).succ).erase (gateOut (gs.g 7)) = ∅ := by
      rw [hW8, hg7_mem, Finset.erase_singleton]
    have hne7 := active_inputs_ne (gs.active 7).1 (gs.active 7).2.1 (gs.active 7).2.2
    have hcard_cast : (gs.W (7 : Fin 8).castSucc).card = 2 := by
      rw [hu, h8e, Finset.card_insert_of_notMem (by simp [hne7]), Finset.card_insert_of_notMem (by simp), Finset.card_empty]
    have hcard_succ : (gs.W (7 : Fin 8).succ).card = 1 := by
      rw [hW8, Finset.card_singleton]
    omega
  have hu_ex : ∃ u ∈ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)), u = (gs.g j_dup).1 ∨ u = (gs.g j_dup).2.1 := by
    by_contra hno
    push Not at hno
    have h1 : (gs.g j_dup).1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) := fun hm => (hno _ hm).1 rfl
    have h2 : (gs.g j_dup).2.1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) := fun hm => (hno _ hm).2 rfl
    have := (gateSeq_step_card gs j_dup).2.mpr ⟨h1, h2⟩
    omega
  obtain ⟨u, huU, hu_eq⟩ := hu_ex
  have hj_lt8 := j_dup.isLt
  by_cases hprod : ∃ i : Fin 8, i.val < j_dup.val ∧ gateOut (gs.g i) = u
  · obtain ⟨i, hij, hgi⟩ := hprod
    right
    refine ⟨i, j_dup, u, hij, hj_le6, hjd_eq.2, hjd_eq.1, huU, hu_eq, hgi, fun k hik hkj => ?_⟩
    have hdec : ∀ (d a : Nat) (ha0 : a ≤ j_dup.val), a + d = j_dup.val → i.val < a → u ∈ gs.W ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro a ha0 ha _
        have hae : a = j_dup.val := by omega
        have hje : (⟨a, by omega⟩ : Fin 9) = j_dup.castSucc := Fin.ext hae
        rw [hje, (gs.used j_dup).2]
        rcases hu_eq with rfl | rfl <;> simp
      | succ d' ihd =>
        intro a ha0 ha hia
        have ha_lt : a < 8 := by omega
        let ja : Fin 8 := ⟨a, ha_lt⟩
        have hu_next : u ∈ gs.W ja.succ := by
          have h1' : ja.succ = ⟨a + 1, by omega⟩ := rfl
          rw [h1']; exact ihd (a + 1) (by omega) (by omega) (by omega)
        have hne_out : u ≠ gateOut (gs.g ja) := by
          intro hq
          have hua : u ∈ gs.A i.succ := by
            rw [← hgi, gs.A_step i, step_eq_insert (gs.active i).1 (gs.active i).2.1]; exact Set.mem_insert _ _
          have hiA : gs.A i.succ ⊆ gs.A ja.castSucc := gsA_mono gs (by simp [ja]; omega)
          exact (gs.active ja).2.2 (hq ▸ hiA hua)
        change u ∈ gs.W ja.castSucc
        rw [(gs.used ja).2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_out, hu_next⟩))
    have := hdec (j_dup.val - k.val) k.val hkj (by omega) hik
    have hke : (⟨k.val, by omega⟩ : Fin 9) = k.castSucc := rfl
    rw [← hke]; exact this
  · left
    push Not at hprod
    have hu_path : ∀ (d a : Nat) (ha0 : a ≤ j_dup.val), a + d = j_dup.val → u ∈ gs.W ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro a ha0 ha
        have hae : a = j_dup.val := by omega
        have hje : (⟨a, by omega⟩ : Fin 9) = j_dup.castSucc := Fin.ext hae
        rw [hje, (gs.used j_dup).2]
        rcases hu_eq with rfl | rfl <;> simp
      | succ d' ihd =>
        intro a ha0 ha
        have ha_lt : a < 8 := by omega
        have ha1 : a + 1 ≤ j_dup.val := by omega
        have hu1 : u ∈ gs.W ⟨a + 1, by omega⟩ := ihd (a + 1) ha1 (by omega)
        have hu_next : u ∈ gs.W (⟨a, ha_lt⟩ : Fin 8).succ :=
          Eq.mpr (congrArg (fun x => u ∈ gs.W x) (Fin.ext (by simp))) hu1
        have hne_out : u ≠ gateOut (gs.g ⟨a, ha_lt⟩) := fun h => hprod ⟨a, ha_lt⟩ (by dsimp; omega) h.symm
        change u ∈ gs.W (⟨a, ha_lt⟩ : Fin 8).castSucc
        rw [(gs.used ⟨a, ha_lt⟩).2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_out, hu_next⟩))
    have huW0 : u ∈ W0 := by
      rw [← gs.W_start]
      exact hu_path j_dup.val 0 (Nat.zero_le _) (by omega)
    have hrun : ∀ k : Fin 9,
        ∃ env : List (Sig × Formula),
          (∀ p ∈ env, p.2.eval = p.1) ∧
          (∀ s : Sig, (env.map Prod.fst).count s =
            (if s ∈ gs.W k then 1 else 0) + (if k.val ≤ j_dup.val ∧ s = u then 1 else 0)) ∧
          (env.map (fun p => p.2.leafCount)).sum = 9 := by
      intro k
      induction k using Fin.induction with
      | zero =>
        refine ⟨(u, formulaOfFree u) :: W0.toList.map (fun s => (s, formulaOfFree s)), ?_, ?_, ?_⟩
        · intro p hp
          rw [List.mem_cons] at hp
          rcases hp with hp0 | hp
          · rw [hp0]; exact formulaOfFree_eval (hW0 huW0)
          · simp only [List.mem_map] at hp
            obtain ⟨s, hs, rfl⟩ := hp
            exact formulaOfFree_eval (hW0 (Finset.mem_toList.mp hs))
        · intro s
          simp only [gs.W_start, List.map_cons, List.count_cons, beq_iff_eq]
          have hnd : W0.toList.Nodup := Finset.nodup_toList W0
          have hmap : List.map Prod.fst (W0.toList.map (fun s => (s, formulaOfFree s))) = W0.toList := by
            clear hnd; induction W0.toList <;> simp [*]
          rw [hmap]
          by_cases hsu : u = s <;> by_cases hs : s ∈ W0
          · subst s
            simp [hs, List.Nodup.count hnd, Finset.mem_toList.mpr hs]
          · exfalso; exact hs (hsu ▸ huW0)
          · have hsu' : s ≠ u := fun h => hsu h.symm
            simp [hsu, hsu', hs, List.Nodup.count hnd, Finset.mem_toList.mpr hs]
          · have hsu' : s ≠ u := fun h => hsu h.symm
            have hnot : s ∉ W0.toList := by rw [Finset.mem_toList]; exact hs
            simp [hsu, hsu', hs, List.count_eq_zero.mpr hnot]
        · simp only [List.map_cons, List.sum_cons, formulaOfFree_leaf, List.map_map]
          have hlen : (W0.toList.map (fun x => (formulaOfFree x).leafCount)) = List.replicate W0.toList.length 1 := by
            apply List.ext_getElem <;> simp [formulaOfFree_leaf]
          have hsum_map : (List.map ((fun p : Sig × Formula => p.2.leafCount) ∘ fun s => (s, formulaOfFree s)) W0.toList).sum = W0.card := by
            change (W0.toList.map (fun x => (formulaOfFree x).leafCount)).sum = W0.card
            rw [hlen, List.sum_replicate, smul_eq_mul, mul_one, Finset.length_toList]
          rw [hsum_map, hW0c]
      | succ j ih =>
        obtain ⟨env, heval, hcnt, hsum⟩ := ih
        have hne := active_inputs_ne (gs.active j).1 (gs.active j).2.1 (gs.active j).2.2
        have hmem1 : (gs.g j).1 ∈ gs.W j.castSucc := by rw [(gs.used j).2]; simp
        have hmem2 : (gs.g j).2.1 ∈ gs.W j.castSucc := by rw [(gs.used j).2]; simp
        have hnotin : gateOut (gs.g j) ∉ gs.W j.castSucc := gateSeq_out_not_mem_W gs hW0 j
        have hmx1 : (gs.g j).1 ∈ env.map Prod.fst := List.count_pos_iff.mp (by rw [hcnt]; simp [hmem1])
        obtain ⟨f1, env1, hp1⟩ := popFormula_of_mem hmx1
        obtain ⟨_, _, hperm1, _⟩ := popFormula_spec hp1 heval
        have hmx2 : (gs.g j).2.1 ∈ env1.map Prod.fst := List.count_pos_iff.mp (by
          have hc := hperm1.count_eq (a := (gs.g j).2.1)
          have hcj := hcnt (gs.g j).2.1
          rw [hcj] at hc
          simp only [List.count_cons, beq_iff_eq, hmem2, ↓reduceIte, hne] at hc
          omega)
        obtain ⟨f2, env2, hp2⟩ := popFormula_of_mem hmx2
        have hg_eta : ((gs.g j).1, (gs.g j).2.1, (gs.g j).2.2) = gs.g j := rfl
        obtain ⟨hev', _, hperm_both, hsum'⟩ := formula_of_env_step (op := (gs.g j).2.2) (by rw [hg_eta]) hp1 hp2 heval
        refine ⟨(gateOut (gs.g j), Formula.join (gs.g j).2.2 f1 f2) :: env2, hev', ?_, by omega⟩
        intro s
        have hcu := perm_count_update (z := gateOut (gs.g j)) hperm_both hne
          (fun h => hnotin (h ▸ hmem1)) (fun h => hnotin (h ▸ hmem2)) s
        have hcs := hcnt s
        have hg_mem := (gs.used j).1
        have hW_eq := (gs.used j).2
        have hne13 : gateOut (gs.g j) ≠ (gs.g j).1 := fun h => hnotin (h ▸ hmem1)
        have hne23 : gateOut (gs.g j) ≠ (gs.g j).2.1 := fun h => hnotin (h ▸ hmem2)
        have hgu : gateOut (gs.g j) ≠ u := by
          intro h
          have hsubA : FreeSet ⊆ gs.A j.castSucc := by
            rw [← gs.A_start]
            exact gsA_mono gs (Nat.zero_le _)
          exact (gs.active j).2.2 (h ▸ hsubA (hW0 huW0))
        change List.count s (gateOut (gs.g j) :: List.map Prod.fst env2) = _
        rw [hcu, hcs]
        by_cases hj_eq : j = j_dup
        · subst j
          have hUc : ((gs.W j_dup.succ).erase (gateOut (gs.g j_dup))).card + 1 = (gs.W j_dup.succ).card := by
            have h1e := Finset.card_erase_of_mem hg_mem
            have h2e := Finset.card_pos.mpr ⟨_, hg_mem⟩
            omega
          have hnot_other : ∀ v : Sig, v ∈ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) →
              v = (gs.g j_dup).1 ∨ v = (gs.g j_dup).2.1 →
              ((gs.g j_dup).1 = v ∧ (gs.g j_dup).2.1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup))) ∨
              ((gs.g j_dup).2.1 = v ∧ (gs.g j_dup).1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup))) := by
            intro v hvU hvo
            rcases hvo with rfl | rfl
            · left; refine ⟨rfl, fun hm => ?_⟩
              have hwe : gs.W j_dup.castSucc = (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) := by
                rw [hW_eq, Finset.insert_eq_of_mem hm, Finset.insert_eq_of_mem hvU]
              have := congrArg Finset.card hwe; omega
            · right; refine ⟨rfl, fun hm => ?_⟩
              have hwe : gs.W j_dup.castSucc = (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)) := by
                rw [hW_eq, Finset.insert_eq_of_mem hvU, Finset.insert_eq_of_mem hm]
              have := congrArg Finset.card hwe; omega
          have hnot_u : (u = (gs.g j_dup).1 ∧ (gs.g j_dup).2.1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup))) ∨
              (u = (gs.g j_dup).2.1 ∧ (gs.g j_dup).1 ∉ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup))) := by
            rcases hnot_other u huU hu_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨h1'.symm, h2'⟩
            · exact Or.inr ⟨h1'.symm, h2'⟩
          have hj_le : j_dup.val ≤ j_dup.val := le_refl _
          have hj_nle : ¬ (j_dup.val + 1 ≤ j_dup.val) := by omega
          rcases hnot_u with ⟨h1eq, hnot2⟩ | ⟨h2eq, hnot1⟩
          · have huW' : u ∈ gs.W j_dup.succ := Finset.mem_of_mem_erase huU
            have h1W' : (gs.g j_dup).1 ∈ gs.W j_dup.succ := h1eq ▸ huW'
            have hnotW2' : (gs.g j_dup).2.1 ∉ gs.W j_dup.succ := fun hm =>
              hnot2 (Finset.mem_erase.mpr ⟨hne23.symm, hm⟩)
            by_cases hs1 : s = (gs.g j_dup).1
            · subst s
              have hum : u ∈ gs.W j_dup.castSucc := h1eq ▸ hmem1
              have hune2 : u ≠ (gs.g j_dup).2.1 := h1eq ▸ hne
              simp [h1eq.symm, hum, huW', hune2, hgu.symm, hj_le, hj_nle]
            · by_cases hs2 : s = (gs.g j_dup).2.1
              · have hsu : s ≠ u := fun h => hne (h1eq.symm.trans (h.symm.trans hs2))
                have h2nu : (gs.g j_dup).2.1 ≠ u := hs2 ▸ hsu
                subst s
                simp [h2nu, hmem2, hnotW2', hne.symm, hne23.symm, hj_le, hj_nle, hs1]
              · by_cases hs3 : s = gateOut (gs.g j_dup)
                · simp [hs3, hnotin, hg_mem, hne13, hne23, hj_le, hj_nle, hs1, hs2, hgu]
                · have hsu : s ≠ u := fun h => hs1 (h.trans h1eq)
                  have heqv : s ∈ gs.W j_dup.castSucc ↔ s ∈ gs.W j_dup.succ := by
                    rw [hW_eq]; simp [hs1, hs2, Finset.mem_erase, hs3]
                  simp [hs1, hs2, hs3, heqv, hj_le, hj_nle, hsu]
          · have huW' : u ∈ gs.W j_dup.succ := Finset.mem_of_mem_erase huU
            have h2W' : (gs.g j_dup).2.1 ∈ gs.W j_dup.succ := h2eq ▸ huW'
            have hnotW1' : (gs.g j_dup).1 ∉ gs.W j_dup.succ := fun hm =>
              hnot1 (Finset.mem_erase.mpr ⟨hne13.symm, hm⟩)
            by_cases hs1 : s = (gs.g j_dup).1
            · have hsu : s ≠ u := fun h => hne (hs1.symm.trans (h.trans h2eq))
              have h1nu : (gs.g j_dup).1 ≠ u := hs1 ▸ hsu
              subst s
              simp [h1nu, hmem1, hnotW1', hne, hne13.symm, hj_le, hj_nle]
            · by_cases hs2 : s = (gs.g j_dup).2.1
              · subst s
                have hum : u ∈ gs.W j_dup.castSucc := h2eq ▸ hmem2
                have hune1 : u ≠ (gs.g j_dup).1 := h2eq ▸ hne.symm
                simp [h2eq.symm, hum, huW', hune1, hgu.symm, hj_le, hj_nle, hs1]
              · by_cases hs3 : s = gateOut (gs.g j_dup)
                · simp [hs3, hnotin, hg_mem, hne13, hne23, hj_le, hj_nle, hs1, hs2, hgu]
                · have hsu : s ≠ u := fun h => hs2 (h.trans h2eq)
                  have heqv : s ∈ gs.W j_dup.castSucc ↔ s ∈ gs.W j_dup.succ := by
                    rw [hW_eq]; simp [hs1, hs2, Finset.mem_erase, hs3]
                  simp [hs1, hs2, hs3, heqv, hj_le, hj_nle, hsu]
        · have hplus := (gateSeq_step_card gs j).2.mp (hjd_eq.2 j hj_eq)
          have hnotW1 : (gs.g j).1 ∉ gs.W j.succ := fun hm =>
            hplus.1 (Finset.mem_erase.mpr ⟨hne13.symm, hm⟩)
          have hnotW2 : (gs.g j).2.1 ∉ gs.W j.succ := fun hm =>
            hplus.2 (Finset.mem_erase.mpr ⟨hne23.symm, hm⟩)
          by_cases hjlt : j.val < j_dup.val
          · have h1nu : (gs.g j).1 ≠ u := by
              intro h; rw [h] at hnotW1
              have hj1 : j.val + 1 ≤ j_dup.val := by omega
              have hje : j.succ = ⟨j.val + 1, by omega⟩ := rfl
              rw [hje] at hnotW1
              exact hnotW1 (hu_path (j_dup.val - (j.val + 1)) (j.val + 1) hj1 (by omega))
            have h2nu : (gs.g j).2.1 ≠ u := by
              intro h; rw [h] at hnotW2
              have hj1 : j.val + 1 ≤ j_dup.val := by omega
              have hje : j.succ = ⟨j.val + 1, by omega⟩ := rfl
              rw [hje] at hnotW2
              exact hnotW2 (hu_path (j_dup.val - (j.val + 1)) (j.val + 1) hj1 (by omega))
            by_cases hs1 : s = (gs.g j).1
            · simp [hs1, hmem1, hnotW1, hne, hne13.symm, h1nu]
            · by_cases hs2 : s = (gs.g j).2.1
              · simp [hs2, hmem2, hnotW2, hne.symm, hne23.symm, h2nu]
              · by_cases hs3 : s = gateOut (gs.g j)
                · simp [hs3, hnotin, hg_mem, hne13, hne23, hgu]
                · have heqv : s ∈ gs.W j.castSucc ↔ s ∈ gs.W j.succ := by
                    rw [hW_eq]; simp [hs1, hs2, Finset.mem_erase, hs3]
                  have hj_s : (j.val + 1 ≤ j_dup.val) ↔ (j.val ≤ j_dup.val) := by omega
                  simp [hs1, hs2, hs3, heqv, hj_s]
          · have hjgt : j_dup.val < j.val := by
              have := Fin.val_ne_of_ne hj_eq; omega
            have hj1 : ¬ j.val ≤ j_dup.val := by omega
            have hj2 : ¬ j.val + 1 ≤ j_dup.val := by omega
            by_cases hs1 : s = (gs.g j).1
            · simp [hs1, hmem1, hnotW1, hne, hne13.symm, hj1, hj2]
            · by_cases hs2 : s = (gs.g j).2.1
              · simp [hs2, hmem2, hnotW2, hne.symm, hne23.symm, hj1, hj2]
              · by_cases hs3 : s = gateOut (gs.g j)
                · simp [hs3, hnotin, hg_mem, hne13, hne23, hj1, hj2]
                · have heqv : s ∈ gs.W j.castSucc ↔ s ∈ gs.W j.succ := by
                    rw [hW_eq]; simp [hs1, hs2, Finset.mem_erase, hs3]
                  simp [hs1, hs2, hs3, heqv, hj1, hj2]
    obtain ⟨env, heval, hcnt, hsum⟩ := hrun ⟨8, by omega⟩
    have hW8' : gs.W ⟨8, by omega⟩ = {sigOfMask BoolCheck.posM} := by
      have : (⟨8, by omega⟩ : Fin 9) = ⟨8, Nat.lt_succ_self 8⟩ := rfl
      rw [this, gs.W_end, htgt]
    rw [hW8'] at hcnt
    have hcnt' : ∀ s, (env.map Prod.fst).count s = if s = sigOfMask BoolCheck.posM then 1 else 0 := fun s => by
      have hno9 : ¬ (8 ≤ j_dup.val) := by omega
      simpa [Finset.mem_singleton, hno9] using hcnt s
    obtain ⟨f, rfl⟩ := env_singleton_of_count hcnt'
    exact ⟨f, heval (sigOfMask BoolCheck.posM, f) (by simp), by simpa using hsum⟩

lemma posIdx_mem : ∀ k ∈ BoolCheck.posIdx, Nat.testBit BoolCheck.posM k = true := by decide

lemma posIdx_lt : ∀ k ∈ BoolCheck.posIdx, k < 25 := by decide

lemma sigOfMask_inj {a b : Nat} (ha : a ≤ BoolCheck.full25) (hb : b ≤ BoolCheck.full25)
    (h : sigOfMask a = sigOfMask b) : a = b := by
  have h1 : BoolCheck.isSubM a b = true := (sigOfMask_sub_iff ha).mp (le_of_eq h)
  have h2 : BoolCheck.isSubM b a = true := (sigOfMask_sub_iff hb).mp (le_of_eq h.symm)
  simp only [BoolCheck.isSubM, beq_iff_eq] at h1 h2
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 25
  · have hf : Nat.testBit BoolCheck.full25 k = true := full25_bit ⟨k, hk⟩
    have b1 := congrArg (fun x => Nat.testBit x k) h1
    have b2 := congrArg (fun x => Nat.testBit x k) h2
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hf, Bool.true_xor] at b1 b2
    cases ha_b : Nat.testBit a k <;> cases hb_b : Nat.testBit b k <;> simp_all
  · have hk25 : 25 ≤ k := by omega
    rw [testBit_lt25 ha hk25, testBit_lt25 hb hk25]

lemma sigOfMask_full25 : sigOfMask BoolCheck.full25 = Set.univ := by
  ext p
  have hk : 5 * p.1.val + p.2.val < 25 := by omega
  simp [sigOfMask, full25_bit ⟨_, hk⟩]

lemma and_le_full25 {a b : Nat} (ha : a ≤ BoolCheck.full25) : a &&& b ≤ BoolCheck.full25 :=
  le_trans Nat.and_le_left ha

lemma or_le_full25 {a b : Nat} (ha : a ≤ BoolCheck.full25) (hb : b ≤ BoolCheck.full25) :
    a ||| b ≤ BoolCheck.full25 := by
  have hlt : BoolCheck.full25 < 2 ^ 25 := by decide
  have h1 : a < 2 ^ 25 := lt_of_le_of_lt ha hlt
  have h2 : b < 2 ^ 25 := lt_of_le_of_lt hb hlt
  have hor := Nat.or_lt_two_pow h1 h2
  have heq : BoolCheck.full25 = 2 ^ 25 - 1 := by decide
  omega

lemma rowCylM_lt_full25 (m : Nat) (hm : m < 32) : BoolCheck.rowCylM m ≤ BoolCheck.full25 :=
  rowCylM_le ⟨m, hm⟩

lemma colCylM_lt_full25 (m : Nat) (hm : m < 32) : BoolCheck.colCylM m ≤ BoolCheck.full25 :=
  colCylM_le ⟨m, hm⟩

lemma testBit_63 (k : Nat) : Nat.testBit 63 k = decide (k < 6) := by
  by_cases hk : k < 6
  · revert k; decide
  · have h64 : 63 < 2 ^ 6 := by decide
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ k)))
    simp [this, hk]

lemma testBit_FMASK (k : Nat) :
    Nat.testBit BoolCheck.FMASK k = (decide (6 ≤ k) && Nat.testBit BoolCheck.full25 (k - 6)) := by
  simp [BoolCheck.FMASK, Nat.testBit_shiftLeft, decide_eq_true_eq]

lemma wire_mask (m wid : Nat) (hm : m ≤ BoolCheck.full25) (hw : wid < 64) :
    ((m <<< 6) ||| wid) &&& BoolCheck.FMASK = m <<< 6 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_or, testBit_FMASK, Nat.testBit_shiftLeft]
  by_cases hk : k < 6
  · have hf : Nat.testBit BoolCheck.FMASK k = false := by
      rw [testBit_FMASK]; simp [show ¬ (6 ≤ k) by omega]
    simp [show ¬ (6 ≤ k) by omega]
  · have hk6 : 6 ≤ k := by omega
    have hw64 : wid < 2 ^ 6 := by omega
    have hwid : Nat.testBit wid k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw64 (Nat.pow_le_pow_right (by omega) hk6))
    rw [hwid, Bool.or_false]
    by_cases hk31 : k < 31
    · have hk25 : k - 6 < 25 := by omega
      simp [hk6, full25_bit ⟨k - 6, hk25⟩]
    · have hk25 : 25 ≤ k - 6 := by omega
      simp [hk6, testBit_lt25 hm hk25]

lemma wire_id (m wid : Nat) (hw : wid < 64) : ((m <<< 6) ||| wid) &&& 63 = wid := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_63]
  by_cases hk : k < 6
  · simp [hk, show ¬ (6 ≤ k) by omega]
  · have hk6 : 6 ≤ k := by omega
    have hw64 : wid < 2 ^ 6 := by omega
    have hwid : Nat.testBit wid k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw64 (Nat.pow_le_pow_right (by omega) hk6))
    simp [hk, hwid]

lemma shift6_shiftRight (m : Nat) : (m <<< 6) >>> 6 = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have h1 : 6 ≤ k + 6 := by omega
  have h2 : k + 6 - 6 = k := by omega
  simp [h1, h2]

lemma shift6_inj {a b : Nat} (h : a <<< 6 = b <<< 6) : a = b := by
  rw [← shift6_shiftRight a, h, shift6_shiftRight b]

lemma shift6_and (a b : Nat) : (a <<< 6) &&& (b <<< 6) = (a &&& b) <<< 6 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : 6 ≤ k <;> simp [Nat.testBit_and, Nat.testBit_shiftLeft, hk]

lemma shift6_or (a b : Nat) : (a <<< 6) ||| (b <<< 6) = (a ||| b) <<< 6 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : 6 ≤ k <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, hk]

lemma and_FMASK_shiftRight_le (w : Nat) : (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 := by
  have hle : w &&& BoolCheck.FMASK ≤ BoolCheck.FMASK := Nat.and_le_right
  have hf : BoolCheck.FMASK / 64 = BoolCheck.full25 := by decide
  have hdiv : (w &&& BoolCheck.FMASK) / 64 ≤ BoolCheck.FMASK / 64 := Nat.div_le_div_right hle
  simp only [Nat.shiftRight_eq_div_pow]
  omega

lemma and_FMASK_eq_shift (w : Nat) : w &&& BoolCheck.FMASK = ((w &&& BoolCheck.FMASK) >>> 6) <<< 6 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hk : 6 ≤ k
  · have hk6 : k - 6 + 6 = k := by omega
    simp [hk, hk6]
  · rw [Nat.testBit_and, testBit_FMASK]
    simp [hk]

def wireSig (w : Nat) : Sig := sigOfMask ((w &&& BoolCheck.FMASK) >>> 6)

lemma wireSig_mk (m wid : Nat) (hm : m ≤ BoolCheck.full25) (hw : wid < 64) :
    wireSig ((m <<< 6) ||| wid) = sigOfMask m := by
  simp [wireSig, wire_mask m wid hm hw, shift6_shiftRight]

lemma wireSig_inj {w1 w2 : Nat} (h : wireSig w1 = wireSig w2) :
    w1 &&& BoolCheck.FMASK = w2 &&& BoolCheck.FMASK := by
  have heq := sigOfMask_inj (and_FMASK_shiftRight_le w1) (and_FMASK_shiftRight_le w2) h
  rw [and_FMASK_eq_shift w1, and_FMASK_eq_shift w2, heq]

lemma setBits_inj32 {a b : Fin 32} (h : setBits a.val = setBits b.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 5
  · have ha := congrArg (fun S : Axis => (⟨k, hk⟩ : Fin 5) ∈ S) h
    simpa [setBits] using ha
  · have ha : a.val < 2 ^ 5 := a.isLt
    have hb : b.val < 2 ^ 5 := b.isLt
    have hk5 : 5 ≤ k := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hk5))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk5))]

lemma setBits_zero : setBits 0 = ∅ := by ext i; simp [setBits]

lemma setBits_31_bit : ∀ i : Fin 5, Nat.testBit 31 i.val = true := by decide

lemma setBits_31_eq : setBits 31 = Set.univ := by
  ext i; simp [setBits, setBits_31_bit i]

lemma rowSig_nz_nu {a : Axis} (hne : ({p : Pt | p.1 ∈ a} : Sig) ≠ ∅) (hnu : ({p : Pt | p.1 ∈ a} : Sig) ≠ Set.univ) :
    ∃ m : Nat, 1 ≤ m ∧ m < 31 ∧ a = setBits m := by
  obtain ⟨m, rfl⟩ := bitsOfAxis a
  have hm0 : m.val ≠ 0 := by
    intro h0; apply hne; ext ⟨r, c⟩; simp [setBits, h0]
  have hm31 : m.val ≠ 31 := by
    intro h31; apply hnu; ext ⟨r, c⟩; simp [setBits, h31, setBits_31_bit r]
  exact ⟨m.val, by omega, by omega, rfl⟩

lemma colSig_nz_nu {a : Axis} (hne : ({p : Pt | p.2 ∈ a} : Sig) ≠ ∅) (hnu : ({p : Pt | p.2 ∈ a} : Sig) ≠ Set.univ) :
    ∃ m : Nat, 1 ≤ m ∧ m < 31 ∧ a = setBits m := by
  obtain ⟨m, rfl⟩ := bitsOfAxis a
  have hm0 : m.val ≠ 0 := by
    intro h0; apply hne; ext ⟨r, c⟩; simp [setBits, h0]
  have hm31 : m.val ≠ 31 := by
    intro h31; apply hnu; ext ⟨r, c⟩; simp [setBits, h31, setBits_31_bit c]
  exact ⟨m.val, by omega, by omega, rfl⟩

lemma rowSig_inj_axis {a b : Axis} (h : ({p : Pt | p.1 ∈ a} : Sig) = {p : Pt | p.1 ∈ b}) : a = b := by
  ext i
  have hp := congrArg (fun S : Sig => ((i, (0 : Fin 5)) : Pt) ∈ S) h
  simpa using hp

lemma colSig_inj_axis {a b : Axis} (h : ({p : Pt | p.2 ∈ a} : Sig) = {p : Pt | p.2 ∈ b}) : a = b := by
  ext i
  have hp := congrArg (fun S : Sig => (((0 : Fin 5), i) : Pt) ∈ S) h
  simpa using hp

lemma finset_sort4 {S : Finset Nat} (hc : S.card = 4) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ ∀ x, x ∈ S ↔ x ∈ [a, b, c, d] := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have haS : a ∈ S := Finset.min'_mem S hne0
  let S1 := S.erase a
  have hc1_eq : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
  have hc1 : S1.card = 3 := by change (S.erase a).card = 3; omega
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let b := S1.min' hne1
  have hb1 : b ∈ S1 := Finset.min'_mem S1 hne1
  have hab : a < b := by
    have hbS := Finset.mem_of_mem_erase hb1
    have hneab : b ≠ a := (Finset.mem_erase.mp hb1).1
    have hle := Finset.min'_le S b hbS
    dsimp [a]; omega
  let S2 := S1.erase b
  have hc2_eq : (S1.erase b).card = S1.card - 1 := Finset.card_erase_of_mem hb1
  have hc2 : S2.card = 2 := by change (S1.erase b).card = 2; omega
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  let c := S2.min' hne2
  have hc2m : c ∈ S2 := Finset.min'_mem S2 hne2
  have hbc : b < c := by
    have hc1m := Finset.mem_of_mem_erase hc2m
    have hnebc : c ≠ b := (Finset.mem_erase.mp hc2m).1
    have hle := Finset.min'_le S1 c hc1m
    dsimp [b]; omega
  let S3 := S2.erase c
  have hc3_eq : (S2.erase c).card = S2.card - 1 := Finset.card_erase_of_mem hc2m
  have hc3 : S3.card = 1 := by change (S2.erase c).card = 1; omega
  obtain ⟨d, hS3⟩ := Finset.card_eq_one.mp hc3
  have hdS2 : d ∈ S2 := Finset.mem_of_mem_erase (hS3 ▸ Finset.mem_singleton_self d)
  have hcd : c < d := by
    have hnecd : d ≠ c := (Finset.mem_erase.mp (hS3 ▸ Finset.mem_singleton_self d)).1
    have hle := Finset.min'_le S2 d hdS2
    dsimp [c]; omega
  refine ⟨a, b, c, d, hab, hbc, hcd, fun x => ?_⟩
  have ha' : S = insert a S1 := (Finset.insert_erase haS).symm
  have hb' : S1 = insert b S2 := (Finset.insert_erase hb1).symm
  have hc' : S2 = insert c S3 := (Finset.insert_erase hc2m).symm
  rw [ha', hb', hc', hS3]
  simp

lemma mem_families4 (isRow : Bool) {a b c d : Nat}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 31)
    (hok : (List.range 5).all (fun i => (List.range 5).all (fun j =>
      BoolCheck.pleM BoolCheck.posM 0 isRow i j ||
      [a, b, c, d].any (fun m => Nat.testBit m i && !Nat.testBit m j))) = true) :
    [a, b, c, d] ∈ BoolCheck.families4 isRow := by
  dsimp [BoolCheck.families4]
  have hrng : ∀ x : Nat, 1 ≤ x → x < 31 → x ∈ (List.range 31).drop 1 := by
    intro x hx1 hx2
    have hmem : x ∈ List.range 31 := List.mem_range.mpr hx2
    have hlen : (List.range 31).take 1 = [0] := rfl
    have hsp := List.take_append_drop 1 (List.range 31)
    rw [hlen] at hsp
    rw [← hsp] at hmem
    rcases List.mem_cons.mp hmem with rfl | hx
    · omega
    · exact hx
  rw [List.mem_flatMap]
  refine ⟨a, hrng a ha (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨b, hrng b (by omega) (by omega), ?_⟩
  simp only [show ¬ (b ≤ a) by omega, ↓reduceIte]
  rw [List.mem_flatMap]
  refine ⟨c, hrng c (by omega) (by omega), ?_⟩
  simp only [show ¬ (c ≤ b) by omega, ↓reduceIte]
  rw [List.mem_filterMap]
  refine ⟨d, hrng d (by omega) hd, ?_⟩
  have hok' : ((List.range 5).all fun i => (List.range 5).all fun j =>
      BoolCheck.pleM BoolCheck.posM 0 isRow i j ||
      (a.testBit i && !a.testBit j || (b.testBit i && !b.testBit j ||
        (c.testBit i && !c.testBit j || (d.testBit i && !d.testBit j || false))))) = true := by
    simpa only [List.any_cons, List.any_nil, Bool.or_false] using hok
  simp only [show ¬ (d ≤ c) by omega, ↓reduceIte]
  exact if_pos hok'

open Classical in
lemma extract_rs_cs {W0 Rf Cf : Finset Sig} {hs : List Gate}
    (hW0eq : W0 = Rf ∪ Cf) (hdisj : Disjoint Rf Cf)
    (hRf : ∀ s ∈ Rf, RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hCf : ∀ s ∈ Cf, ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hRc : Rf.card = 4) (hCc : Cf.card = 4)
    (hfold : sigOfMask BoolCheck.posM ∈ hs.foldl step (↑W0 : Set Sig)) :
    ∃ rs cs : List Nat,
      rs ∈ BoolCheck.families4 true ∧ cs ∈ BoolCheck.families4 false ∧
      rs.length = 4 ∧ cs.length = 4 ∧
      (∀ r ∈ rs, 1 ≤ r ∧ r < 31) ∧ (∀ c ∈ cs, 1 ≤ c ∧ c < 31) ∧
      (∀ w ∈ BoolCheck.initWires rs cs,
        (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧
        (w &&& 63) < 8 ∧
        w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63))) ∧
      (BoolCheck.initWires rs cs).Nodup ∧
      (∀ w1 ∈ BoolCheck.initWires rs cs, ∀ w2 ∈ BoolCheck.initWires rs cs,
        w1 &&& 63 = w2 &&& 63 → w1 = w2) ∧
      (∀ s : Sig, s ∈ W0 ↔ (BoolCheck.initWires rs cs).countP (fun w => decide (wireSig w = s)) = 1) ∧
      (∀ s : Sig, s ∉ W0 → (BoolCheck.initWires rs cs).countP (fun w => decide (wireSig w = s)) = 0) := by
  let toRowM : Sig → Nat := fun s =>
    if h : ∃ m : Fin 32, s = {p : Pt | p.1 ∈ setBits m.val} then (Classical.choose h).val else 0
  let toColM : Sig → Nat := fun s =>
    if h : ∃ m : Fin 32, s = {p : Pt | p.2 ∈ setBits m.val} then (Classical.choose h).val else 0
  have hrow_spec : ∀ s ∈ Rf, 1 ≤ toRowM s ∧ toRowM s < 31 ∧ s = {p : Pt | p.1 ∈ setBits (toRowM s)} := by
    intro s hsR
    obtain ⟨⟨a, rfl⟩, hne, hnu⟩ := hRf s hsR
    obtain ⟨m, hm1, hm2, rfl⟩ := rowSig_nz_nu hne hnu
    have hex : ∃ m0 : Fin 32, ({p : Pt | p.1 ∈ setBits m} : Sig) = {p : Pt | p.1 ∈ setBits m0.val} :=
      ⟨⟨m, by omega⟩, rfl⟩
    have hc := Classical.choose_spec hex
    have hcm : (Classical.choose hex) = ⟨m, by omega⟩ :=
      setBits_inj32 (rowSig_inj_axis hc.symm)
    have hto : toRowM {p : Pt | p.1 ∈ setBits m} = (Classical.choose hex).val := dif_pos hex
    rw [hto, hcm]
    exact ⟨hm1, hm2, rfl⟩
  have hcol_spec : ∀ s ∈ Cf, 1 ≤ toColM s ∧ toColM s < 31 ∧ s = {p : Pt | p.2 ∈ setBits (toColM s)} := by
    intro s hsC
    obtain ⟨⟨a, rfl⟩, hne, hnu⟩ := hCf s hsC
    obtain ⟨m, hm1, hm2, rfl⟩ := colSig_nz_nu hne hnu
    have hex : ∃ m0 : Fin 32, ({p : Pt | p.2 ∈ setBits m} : Sig) = {p : Pt | p.2 ∈ setBits m0.val} :=
      ⟨⟨m, by omega⟩, rfl⟩
    have hc := Classical.choose_spec hex
    have hcm : (Classical.choose hex) = ⟨m, by omega⟩ :=
      setBits_inj32 (colSig_inj_axis hc.symm)
    have hto : toColM {p : Pt | p.2 ∈ setBits m} = (Classical.choose hex).val := dif_pos hex
    rw [hto, hcm]
    exact ⟨hm1, hm2, rfl⟩
  let RM := Rf.image toRowM
  let CM := Cf.image toColM
  have hRM_c : RM.card = 4 := by
    rw [Finset.card_image_of_injOn (fun s1 hs1 s2 hs2 h => by
      have e1 := (hrow_spec s1 hs1).2.2
      have e2 := (hrow_spec s2 hs2).2.2
      rw [e1, e2, h])]
    exact hRc
  have hCM_c : CM.card = 4 := by
    rw [Finset.card_image_of_injOn (fun s1 hs1 s2 hs2 h => by
      have e1 := (hcol_spec s1 hs1).2.2
      have e2 := (hcol_spec s2 hs2).2.2
      rw [e1, e2, h])]
    exact hCc
  obtain ⟨r0, r1, r2, r3, hr01, hr12, hr23, hrs⟩ := finset_sort4 hRM_c
  obtain ⟨c0, c1, c2, c3, hc01, hc12, hc23, hcs⟩ := finset_sort4 hCM_c
  have hr_bnd : ∀ r ∈ [r0, r1, r2, r3], 1 ≤ r ∧ r < 31 := by
    intro r hr
    obtain ⟨s, hsR, rfl⟩ := Finset.mem_image.mp ((hrs r).mpr hr)
    exact ⟨(hrow_spec s hsR).1, (hrow_spec s hsR).2.1⟩
  have hc_bnd : ∀ c ∈ [c0, c1, c2, c3], 1 ≤ c ∧ c < 31 := by
    intro c hc
    obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.mp ((hcs c).mpr hc)
    exact ⟨(hcol_spec s hsC).1, (hcol_spec s hsC).2.1⟩
  have hr_ok : (List.range 5).all (fun i => (List.range 5).all (fun j =>
      BoolCheck.pleM BoolCheck.posM 0 true i j ||
      [r0, r1, r2, r3].any (fun m => Nat.testBit m i && !Nat.testBit m j))) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [Bool.or_eq_true]
    by_cases hple : BoolCheck.pleM BoolCheck.posM 0 true i j = true
    · exact Or.inl hple
    · right
      by_contra hany
      have hfalse : BoolCheck.pleM BoolCheck.posM 0 true i j = false := Bool.eq_false_iff.mpr hple
      simp only [BoolCheck.pleM, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_zero, Bool.not_false,
        Bool.and_true, List.all_eq_false, List.mem_range] at hfalse
      obtain ⟨z, hz, hcond⟩ := hfalse
      simp only [↓reduceIte, Bool.ite_eq_true_distrib, Bool.not_eq_true'] at hcond
      by_cases hzi : Nat.testBit BoolCheck.posM (5 * i + z) = true
      · have hz0 : Nat.testBit 0 (5 * i + z) = false := by simp
        simp only [hzi, hz0, decide_true, and_self, ↓reduceIte] at hcond
        have hsep := @foldl_mono_pair (↑W0 : Set Sig) hs ⟨i, hi⟩ ⟨j, hj⟩ (fun s hsW z0 hmem => by
          simp only [Finset.mem_coe, hW0eq, Finset.mem_union] at hsW
          rcases hsW with hsR | hsC
          · by_contra hnj
            have hs_eq := (hrow_spec s hsR).2.2
            have hm_mem : toRowM s ∈ [r0, r1, r2, r3] := (hrs _).mp (Finset.mem_image_of_mem toRowM hsR)
            have hi_bit : Nat.testBit (toRowM s) i = true := by
              rw [hs_eq] at hmem; simpa [setBits] using hmem
            have hj_bit : Nat.testBit (toRowM s) j = false := Bool.eq_false_iff.mpr fun hb => by
              apply hnj; rw [hs_eq]; simpa [setBits] using hb
            exact hany (List.any_eq_true.mpr ⟨toRowM s, hm_mem, by simp [hi_bit, hj_bit]⟩)
          · obtain ⟨⟨b, rfl⟩, _, _⟩ := hCf s hsC
            exact hmem)
        have hin : ((⟨i, hi⟩, ⟨z, hz⟩) : Pt) ∈ sigOfMask BoolCheck.posM := by simpa [sigOfMask] using hzi
        have hout : ((⟨j, hj⟩, ⟨z, hz⟩) : Pt) ∈ sigOfMask BoolCheck.posM := hsep (sigOfMask BoolCheck.posM) hfold ⟨z, hz⟩ hin
        have hout' : Nat.testBit BoolCheck.posM (5 * j + z) = true := by simpa [sigOfMask] using hout
        exact hcond hout'
      · have hzi' : Nat.testBit BoolCheck.posM (5 * i + z) = false := Bool.eq_false_iff.mpr hzi
        simp [hzi'] at hcond
  have hc_ok : (List.range 5).all (fun i => (List.range 5).all (fun j =>
      BoolCheck.pleM BoolCheck.posM 0 false i j ||
      [c0, c1, c2, c3].any (fun m => Nat.testBit m i && !Nat.testBit m j))) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [Bool.or_eq_true]
    by_cases hple : BoolCheck.pleM BoolCheck.posM 0 false i j = true
    · exact Or.inl hple
    · right
      by_contra hany
      have hfalse : BoolCheck.pleM BoolCheck.posM 0 false i j = false := Bool.eq_false_iff.mpr hple
      simp only [BoolCheck.pleM, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_zero, Bool.not_false,
        Bool.and_true, List.all_eq_false, List.mem_range] at hfalse
      obtain ⟨z, hz, hcond⟩ := hfalse
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.ite_eq_true_distrib, Bool.not_eq_true'] at hcond
      by_cases hzi : Nat.testBit BoolCheck.posM (5 * z + i) = true
      · have hz0 : Nat.testBit 0 (5 * z + i) = false := by simp
        simp only [hzi, hz0, decide_true, and_self, ↓reduceIte] at hcond
        have hsep := @foldl_mono_col (↑W0 : Set Sig) hs ⟨i, hi⟩ ⟨j, hj⟩ (fun s hsW z0 hmem => by
          simp only [Finset.mem_coe, hW0eq, Finset.mem_union] at hsW
          rcases hsW with hsR | hsC
          · obtain ⟨⟨a, rfl⟩, _, _⟩ := hRf s hsR
            exact hmem
          · by_contra hnj
            have hs_eq := (hcol_spec s hsC).2.2
            have hm_mem : toColM s ∈ [c0, c1, c2, c3] := (hcs _).mp (Finset.mem_image_of_mem toColM hsC)
            have hi_bit : Nat.testBit (toColM s) i = true := by
              rw [hs_eq] at hmem; simpa [setBits] using hmem
            have hj_bit : Nat.testBit (toColM s) j = false := Bool.eq_false_iff.mpr fun hb => by
              apply hnj; rw [hs_eq]; simpa [setBits] using hb
            exact hany (List.any_eq_true.mpr ⟨toColM s, hm_mem, by simp [hi_bit, hj_bit]⟩))
        have hin : ((⟨z, hz⟩, ⟨i, hi⟩) : Pt) ∈ sigOfMask BoolCheck.posM := by simpa [sigOfMask] using hzi
        have hout : ((⟨z, hz⟩, ⟨j, hj⟩) : Pt) ∈ sigOfMask BoolCheck.posM := hsep (sigOfMask BoolCheck.posM) hfold ⟨z, hz⟩ hin
        have hout' : Nat.testBit BoolCheck.posM (5 * z + j) = true := by simpa [sigOfMask] using hout
        exact hcond hout'
      · have hzi' : Nat.testBit BoolCheck.posM (5 * z + i) = false := Bool.eq_false_iff.mpr hzi
        simp [hzi'] at hcond
  have hrmem : [r0, r1, r2, r3] ∈ BoolCheck.families4 true :=
    mem_families4 true (hr_bnd r0 (by simp)).1 hr01 hr12 hr23 (hr_bnd r3 (by simp)).2 hr_ok
  have hcmem : [c0, c1, c2, c3] ∈ BoolCheck.families4 false :=
    mem_families4 false (hc_bnd c0 (by simp)).1 hc01 hc12 hc23 (hc_bnd c3 (by simp)).2 hc_ok
  let rs := [r0, r1, r2, r3]
  let cs := [c0, c1, c2, c3]
  have hw_eq : BoolCheck.initWires rs cs =
      [(BoolCheck.rowCylM r0 <<< 6) ||| 0, (BoolCheck.rowCylM r1 <<< 6) ||| 1,
       (BoolCheck.rowCylM r2 <<< 6) ||| 2, (BoolCheck.rowCylM r3 <<< 6) ||| 3,
       (BoolCheck.colCylM c0 <<< 6) ||| 4, (BoolCheck.colCylM c1 <<< 6) ||| 5,
       (BoolCheck.colCylM c2 <<< 6) ||| 6, (BoolCheck.colCylM c3 <<< 6) ||| 7] := rfl
  have hrm_le : ∀ r ∈ rs, BoolCheck.rowCylM r ≤ BoolCheck.full25 := fun r hr =>
    rowCylM_lt_full25 r (by have := hr_bnd r hr; omega)
  have hcm_le : ∀ c ∈ cs, BoolCheck.colCylM c ≤ BoolCheck.full25 := fun c hc =>
    colCylM_lt_full25 c (by have := hc_bnd c hc; omega)
  have hwire_mk : ∀ m wid : Nat, m ≤ BoolCheck.full25 → wid < 8 →
      let w := (m <<< 6) ||| wid
      (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧
      (w &&& 63) < 8 ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
    intro m wid hm hw
    refine ⟨?_, ?_, ?_⟩
    · rw [wire_mask m wid hm (by omega), shift6_shiftRight]; exact hm
    · rw [wire_id m wid (by omega)]; exact hw
    · rw [wire_mask m wid hm (by omega), wire_id m wid (by omega)]
  have hinit_w : ∀ w ∈ BoolCheck.initWires rs cs,
      (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧
      (w &&& 63) < 8 ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
    intro w hw
    rw [hw_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hwire_mk _ 0 (hrm_le r0 (by simp [rs])) (by omega)
    · exact hwire_mk _ 1 (hrm_le r1 (by simp [rs])) (by omega)
    · exact hwire_mk _ 2 (hrm_le r2 (by simp [rs])) (by omega)
    · exact hwire_mk _ 3 (hrm_le r3 (by simp [rs])) (by omega)
    · exact hwire_mk _ 4 (hcm_le c0 (by simp [cs])) (by omega)
    · exact hwire_mk _ 5 (hcm_le c1 (by simp [cs])) (by omega)
    · exact hwire_mk _ 6 (hcm_le c2 (by simp [cs])) (by omega)
    · exact hwire_mk _ 7 (hcm_le c3 (by simp [cs])) (by omega)
  have hinit_id_uniq : ∀ w1 ∈ BoolCheck.initWires rs cs, ∀ w2 ∈ BoolCheck.initWires rs cs,
      w1 &&& 63 = w2 &&& 63 → w1 = w2 := by
    intro w1 hw1 w2 hw2 hid
    have hi0 : ((BoolCheck.rowCylM r0 <<< 6) ||| 0) &&& 63 = 0 := wire_id _ 0 (by omega)
    have hi1 : ((BoolCheck.rowCylM r1 <<< 6) ||| 1) &&& 63 = 1 := wire_id _ 1 (by omega)
    have hi2 : ((BoolCheck.rowCylM r2 <<< 6) ||| 2) &&& 63 = 2 := wire_id _ 2 (by omega)
    have hi3 : ((BoolCheck.rowCylM r3 <<< 6) ||| 3) &&& 63 = 3 := wire_id _ 3 (by omega)
    have hi4 : ((BoolCheck.colCylM c0 <<< 6) ||| 4) &&& 63 = 4 := wire_id _ 4 (by omega)
    have hi5 : ((BoolCheck.colCylM c1 <<< 6) ||| 5) &&& 63 = 5 := wire_id _ 5 (by omega)
    have hi6 : ((BoolCheck.colCylM c2 <<< 6) ||| 6) &&& 63 = 6 := wire_id _ 6 (by omega)
    have hi7 : ((BoolCheck.colCylM c3 <<< 6) ||| 7) &&& 63 = 7 := wire_id _ 7 (by omega)
    rw [hw_eq] at hw1 hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (rw [hi0] at hid; omega) | (rw [hi1] at hid; omega) | (rw [hi2] at hid; omega) | (rw [hi3] at hid; omega) | (rw [hi4] at hid; omega) | (rw [hi5] at hid; omega) | (rw [hi6] at hid; omega) | (rw [hi7] at hid; omega)
  have hinit_nodup : (BoolCheck.initWires rs cs).Nodup := by
    rw [hw_eq]
    have hw_ne : ∀ (m1 wid1 m2 wid2 : Nat), wid1 < 64 → wid2 < 64 → wid1 ≠ wid2 →
        ((m1 <<< 6) ||| wid1) ≠ ((m2 <<< 6) ||| wid2) := by
      intro m1 wid1 m2 wid2 h1 h2 hne heq
      apply hne
      have := congrArg (fun x => x &&& 63) heq
      rwa [wire_id m1 wid1 h1, wire_id m2 wid2 h2] at this
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rcases h with h | h | h | h | h | h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; rcases h with h | h | h | h | h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; rcases h with h | h | h | h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; rcases h with h | h | h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; rcases h with h | h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; rcases h with h | h <;> exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
    · intro h; exact hw_ne _ _ _ _ (by omega) (by omega) (by omega) h
  have hsig_ws : ∀ m wid : Nat, m ≤ BoolCheck.full25 → wid < 8 →
      wireSig ((m <<< 6) ||| wid) = sigOfMask m :=
    fun m wid hm hw => wireSig_mk m wid hm (by omega)
  have hs0 : wireSig ((BoolCheck.rowCylM r0 <<< 6) ||| 0) = {p : Pt | p.1 ∈ setBits r0} := by
    rw [hsig_ws _ _ (hrm_le r0 (by simp [rs])) (by omega), ← rowCylM_eq ⟨r0, by have := hr_bnd r0 (by simp [rs]); omega⟩]
  have hs1 : wireSig ((BoolCheck.rowCylM r1 <<< 6) ||| 1) = {p : Pt | p.1 ∈ setBits r1} := by
    rw [hsig_ws _ _ (hrm_le r1 (by simp [rs])) (by omega), ← rowCylM_eq ⟨r1, by have := hr_bnd r1 (by simp [rs]); omega⟩]
  have hs2 : wireSig ((BoolCheck.rowCylM r2 <<< 6) ||| 2) = {p : Pt | p.1 ∈ setBits r2} := by
    rw [hsig_ws _ _ (hrm_le r2 (by simp [rs])) (by omega), ← rowCylM_eq ⟨r2, by have := hr_bnd r2 (by simp [rs]); omega⟩]
  have hs3 : wireSig ((BoolCheck.rowCylM r3 <<< 6) ||| 3) = {p : Pt | p.1 ∈ setBits r3} := by
    rw [hsig_ws _ _ (hrm_le r3 (by simp [rs])) (by omega), ← rowCylM_eq ⟨r3, by have := hr_bnd r3 (by simp [rs]); omega⟩]
  have hs4 : wireSig ((BoolCheck.colCylM c0 <<< 6) ||| 4) = {p : Pt | p.2 ∈ setBits c0} := by
    rw [hsig_ws _ _ (hcm_le c0 (by simp [cs])) (by omega), ← colCylM_eq ⟨c0, by have := hc_bnd c0 (by simp [cs]); omega⟩]
  have hs5 : wireSig ((BoolCheck.colCylM c1 <<< 6) ||| 5) = {p : Pt | p.2 ∈ setBits c1} := by
    rw [hsig_ws _ _ (hcm_le c1 (by simp [cs])) (by omega), ← colCylM_eq ⟨c1, by have := hc_bnd c1 (by simp [cs]); omega⟩]
  have hs6 : wireSig ((BoolCheck.colCylM c2 <<< 6) ||| 6) = {p : Pt | p.2 ∈ setBits c2} := by
    rw [hsig_ws _ _ (hcm_le c2 (by simp [cs])) (by omega), ← colCylM_eq ⟨c2, by have := hc_bnd c2 (by simp [cs]); omega⟩]
  have hs7 : wireSig ((BoolCheck.colCylM c3 <<< 6) ||| 7) = {p : Pt | p.2 ∈ setBits c3} := by
    rw [hsig_ws _ _ (hcm_le c3 (by simp [cs])) (by omega), ← colCylM_eq ⟨c3, by have := hc_bnd c3 (by simp [cs]); omega⟩]
  have hrc_ne : ∀ r ∈ rs, ∀ c ∈ cs, ({p : Pt | p.1 ∈ setBits r} : Sig) ≠ {p : Pt | p.2 ∈ setBits c} := by
    intro r hr c hc heq
    obtain ⟨s, hsR, hsr⟩ := Finset.mem_image.mp ((hrs r).mpr hr)
    have hse := (hrow_spec s hsR).2.2
    rw [hsr] at hse
    exact row_col_disj ⟨setBits r, rfl⟩ ⟨setBits c, heq⟩ (hse ▸ (hRf s hsR).2.1) (hse ▸ (hRf s hsR).2.2)
  have hr_distinct : ∀ x y : Nat, x ∈ rs → y ∈ rs → x ≠ y →
      ({p : Pt | p.1 ∈ setBits x} : Sig) ≠ {p : Pt | p.1 ∈ setBits y} := by
    intro x y hx hy hne heq
    apply hne
    have hx32 := hr_bnd x hx
    have hy32 := hr_bnd y hy
    exact congrArg Fin.val (setBits_inj32 (a := ⟨x, by omega⟩) (b := ⟨y, by omega⟩) (rowSig_inj_axis heq))
  have hc_distinct : ∀ x y : Nat, x ∈ cs → y ∈ cs → x ≠ y →
      ({p : Pt | p.2 ∈ setBits x} : Sig) ≠ {p : Pt | p.2 ∈ setBits y} := by
    intro x y hx hy hne heq
    apply hne
    have hx32 := hc_bnd x hx
    have hy32 := hc_bnd y hy
    exact congrArg Fin.val (setBits_inj32 (a := ⟨x, by omega⟩) (b := ⟨y, by omega⟩) (colSig_inj_axis heq))
  have hmem_W0 : ∀ s : Sig, s ∈ W0 ↔
      s = {p : Pt | p.1 ∈ setBits r0} ∨ s = {p : Pt | p.1 ∈ setBits r1} ∨
      s = {p : Pt | p.1 ∈ setBits r2} ∨ s = {p : Pt | p.1 ∈ setBits r3} ∨
      s = {p : Pt | p.2 ∈ setBits c0} ∨ s = {p : Pt | p.2 ∈ setBits c1} ∨
      s = {p : Pt | p.2 ∈ setBits c2} ∨ s = {p : Pt | p.2 ∈ setBits c3} := by
    intro s
    rw [hW0eq, Finset.mem_union]
    constructor
    · rintro (hsR | hsC)
      · have hm : toRowM s ∈ RM := Finset.mem_image_of_mem toRowM hsR
        have hlist := (hrs (toRowM s)).mp hm
        have hs_eq := (hrow_spec s hsR).2.2
        rcases List.mem_cons.mp hlist with h0 | h1
        · left; rw [hs_eq, h0]
        · rcases List.mem_cons.mp h1 with h1 | h2
          · right; left; rw [hs_eq, h1]
          · rcases List.mem_cons.mp h2 with h2 | h3
            · right; right; left; rw [hs_eq, h2]
            · rcases List.mem_cons.mp h3 with h3 | h4
              · right; right; right; left; rw [hs_eq, h3]
              · cases h4
      · have hm : toColM s ∈ CM := Finset.mem_image_of_mem toColM hsC
        have hlist := (hcs (toColM s)).mp hm
        have hs_eq := (hcol_spec s hsC).2.2
        rcases List.mem_cons.mp hlist with h0 | h1
        · right; right; right; right; left; rw [hs_eq, h0]
        · rcases List.mem_cons.mp h1 with h1 | h2
          · right; right; right; right; right; left; rw [hs_eq, h1]
          · rcases List.mem_cons.mp h2 with h2 | h3
            · right; right; right; right; right; right; left; rw [hs_eq, h2]
            · rcases List.mem_cons.mp h3 with h3 | h4
              · right; right; right; right; right; right; right; rw [hs_eq, h3]
              · cases h4
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · left; obtain ⟨s, hsR, heq⟩ := Finset.mem_image.mp ((hrs r0).mpr (by simp))
        have hse := (hrow_spec s hsR).2.2; rw [heq] at hse; rwa [← hse]
      · left; obtain ⟨s, hsR, heq⟩ := Finset.mem_image.mp ((hrs r1).mpr (by simp))
        have hse := (hrow_spec s hsR).2.2; rw [heq] at hse; rwa [← hse]
      · left; obtain ⟨s, hsR, heq⟩ := Finset.mem_image.mp ((hrs r2).mpr (by simp))
        have hse := (hrow_spec s hsR).2.2; rw [heq] at hse; rwa [← hse]
      · left; obtain ⟨s, hsR, heq⟩ := Finset.mem_image.mp ((hrs r3).mpr (by simp))
        have hse := (hrow_spec s hsR).2.2; rw [heq] at hse; rwa [← hse]
      · right; obtain ⟨s, hsC, heq⟩ := Finset.mem_image.mp ((hcs c0).mpr (by simp))
        have hse := (hcol_spec s hsC).2.2; rw [heq] at hse; rwa [← hse]
      · right; obtain ⟨s, hsC, heq⟩ := Finset.mem_image.mp ((hcs c1).mpr (by simp))
        have hse := (hcol_spec s hsC).2.2; rw [heq] at hse; rwa [← hse]
      · right; obtain ⟨s, hsC, heq⟩ := Finset.mem_image.mp ((hcs c2).mpr (by simp))
        have hse := (hcol_spec s hsC).2.2; rw [heq] at hse; rwa [← hse]
      · right; obtain ⟨s, hsC, heq⟩ := Finset.mem_image.mp ((hcs c3).mpr (by simp))
        have hse := (hcol_spec s hsC).2.2; rw [heq] at hse; rwa [← hse]
  have hcount_eq : ∀ s : Sig,
      (BoolCheck.initWires rs cs).countP (fun w => decide (wireSig w = s)) =
      if s ∈ W0 then 1 else 0 := by
    intro s
    rw [hw_eq]
    simp only [List.countP_cons, List.countP_nil, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    have hmW := hmem_W0 s
    by_cases hsW : s ∈ W0
    · simp only [hsW, ↓reduceIte]
      have hor := hmW.mp hsW
      rcases hor with e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7
      · have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hr_distinct r0 r1 (by simp [rs]) (by simp [rs]) (by omega) (e0.symm.trans h.symm)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hr_distinct r0 r2 (by simp [rs]) (by simp [rs]) (by omega) (e0.symm.trans h.symm)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hr_distinct r0 r3 (by simp [rs]) (by simp [rs]) (by omega) (e0.symm.trans h.symm)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c0 (by simp [cs]) (e0.symm.trans h.symm)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c1 (by simp [cs]) (e0.symm.trans h.symm)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c2 (by simp [cs]) (e0.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c3 (by simp [cs]) (e0.symm.trans h.symm)
        simp [e0.symm, n1, n2, n3, n4, n5, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hr_distinct r0 r1 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e1)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hr_distinct r1 r2 (by simp [rs]) (by simp [rs]) (by omega) (e1.symm.trans h.symm)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hr_distinct r1 r3 (by simp [rs]) (by simp [rs]) (by omega) (e1.symm.trans h.symm)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c0 (by simp [cs]) (e1.symm.trans h.symm)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c1 (by simp [cs]) (e1.symm.trans h.symm)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c2 (by simp [cs]) (e1.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c3 (by simp [cs]) (e1.symm.trans h.symm)
        simp [n0, e1.symm, n2, n3, n4, n5, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hr_distinct r0 r2 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e2)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hr_distinct r1 r2 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e2)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hr_distinct r2 r3 (by simp [rs]) (by simp [rs]) (by omega) (e2.symm.trans h.symm)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c0 (by simp [cs]) (e2.symm.trans h.symm)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c1 (by simp [cs]) (e2.symm.trans h.symm)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c2 (by simp [cs]) (e2.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c3 (by simp [cs]) (e2.symm.trans h.symm)
        simp [n0, n1, e2.symm, n3, n4, n5, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hr_distinct r0 r3 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e3)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hr_distinct r1 r3 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e3)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hr_distinct r2 r3 (by simp [rs]) (by simp [rs]) (by omega) (h.trans e3)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c0 (by simp [cs]) (e3.symm.trans h.symm)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c1 (by simp [cs]) (e3.symm.trans h.symm)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c2 (by simp [cs]) (e3.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c3 (by simp [cs]) (e3.symm.trans h.symm)
        simp [n0, n1, n2, e3.symm, n4, n5, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c0 (by simp [cs]) (h.trans e4)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c0 (by simp [cs]) (h.trans e4)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c0 (by simp [cs]) (h.trans e4)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c0 (by simp [cs]) (h.trans e4)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hc_distinct c0 c1 (by simp [cs]) (by simp [cs]) (by omega) (e4.symm.trans h.symm)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hc_distinct c0 c2 (by simp [cs]) (by simp [cs]) (by omega) (e4.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hc_distinct c0 c3 (by simp [cs]) (by simp [cs]) (by omega) (e4.symm.trans h.symm)
        simp [n0, n1, n2, n3, e4.symm, n5, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c1 (by simp [cs]) (h.trans e5)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c1 (by simp [cs]) (h.trans e5)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c1 (by simp [cs]) (h.trans e5)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c1 (by simp [cs]) (h.trans e5)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hc_distinct c0 c1 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e5)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hc_distinct c1 c2 (by simp [cs]) (by simp [cs]) (by omega) (e5.symm.trans h.symm)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hc_distinct c1 c3 (by simp [cs]) (by simp [cs]) (by omega) (e5.symm.trans h.symm)
        simp [n0, n1, n2, n3, n4, e5.symm, n6, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c2 (by simp [cs]) (h.trans e6)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c2 (by simp [cs]) (h.trans e6)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c2 (by simp [cs]) (h.trans e6)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c2 (by simp [cs]) (h.trans e6)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hc_distinct c0 c2 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e6)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hc_distinct c1 c2 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e6)
        have n7 : ({p : Pt | p.2 ∈ setBits c3} : Sig) ≠ s := fun h => hc_distinct c2 c3 (by simp [cs]) (by simp [cs]) (by omega) (e6.symm.trans h.symm)
        simp [n0, n1, n2, n3, n4, n5, e6.symm, n7]
      · have n0 : ({p : Pt | p.1 ∈ setBits r0} : Sig) ≠ s := fun h => hrc_ne r0 (by simp [rs]) c3 (by simp [cs]) (h.trans e7)
        have n1 : ({p : Pt | p.1 ∈ setBits r1} : Sig) ≠ s := fun h => hrc_ne r1 (by simp [rs]) c3 (by simp [cs]) (h.trans e7)
        have n2 : ({p : Pt | p.1 ∈ setBits r2} : Sig) ≠ s := fun h => hrc_ne r2 (by simp [rs]) c3 (by simp [cs]) (h.trans e7)
        have n3 : ({p : Pt | p.1 ∈ setBits r3} : Sig) ≠ s := fun h => hrc_ne r3 (by simp [rs]) c3 (by simp [cs]) (h.trans e7)
        have n4 : ({p : Pt | p.2 ∈ setBits c0} : Sig) ≠ s := fun h => hc_distinct c0 c3 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e7)
        have n5 : ({p : Pt | p.2 ∈ setBits c1} : Sig) ≠ s := fun h => hc_distinct c1 c3 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e7)
        have n6 : ({p : Pt | p.2 ∈ setBits c2} : Sig) ≠ s := fun h => hc_distinct c2 c3 (by simp [cs]) (by simp [cs]) (by omega) (h.trans e7)
        simp [n0, n1, n2, n3, n4, n5, n6, e7.symm]
    · simp only [hsW, ↓reduceIte]
      have hnot : ¬ (s = {p | p.1 ∈ setBits r0} ∨ s = {p | p.1 ∈ setBits r1} ∨
          s = {p | p.1 ∈ setBits r2} ∨ s = {p | p.1 ∈ setBits r3} ∨
          s = {p | p.2 ∈ setBits c0} ∨ s = {p | p.2 ∈ setBits c1} ∨
          s = {p | p.2 ∈ setBits c2} ∨ s = {p | p.2 ∈ setBits c3}) := fun h => hsW (hmW.mpr h)
      push Not at hnot
      simp [hnot.1.symm, hnot.2.1.symm, hnot.2.2.1.symm, hnot.2.2.2.1.symm,
        hnot.2.2.2.2.1.symm, hnot.2.2.2.2.2.1.symm, hnot.2.2.2.2.2.2.1.symm, hnot.2.2.2.2.2.2.2.symm]
  refine ⟨rs, cs, hrmem, hcmem, rfl, rfl, hr_bnd, hc_bnd, hinit_w, hinit_nodup, hinit_id_uniq, ?_, ?_⟩
  · intro s
    rw [hcount_eq s]
    by_cases hs : s ∈ W0 <;> simp [hs]
  · intro s hs
    rw [hcount_eq s]
    simp [hs]

def activeAnd (m : Nat) : List Nat → Nat → Nat
  | [], rem => rem
  | w :: rest, rem =>
    if Nat.beq (w &&& m) 0 then activeAnd m rest rem
    else activeAnd m rest (rem &&& w)

lemma activeAnd_zero (m : Nat) (ws : List Nat) : activeAnd m ws 0 = 0 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    dsimp [activeAnd]
    by_cases h : Nat.beq (w &&& m) 0 = true
    · rw [if_pos h]; exact ih
    · have hf : Nat.beq (w &&& m) 0 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_and]
      exact ih

lemma foldRem_eq_activeAnd (m : Nat) (ws : List Nat) (rem : Nat) :
    BoolCheck.foldRem m ws rem = Nat.beq (activeAnd m ws rem) 0 := by
  induction ws generalizing rem with
  | nil => rfl
  | cons w rest ih =>
    dsimp [BoolCheck.foldRem, activeAnd]
    by_cases h : Nat.beq (w &&& m) 0 = true
    · simp only [h, ↓reduceIte]; exact ih rem
    · have hf : Nat.beq (w &&& m) 0 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : Nat.beq (rem &&& w) 0 = true
      · simp only [h0, ↓reduceIte]
        have heq : rem &&& w = 0 := by simpa [Nat.beq_eq] using h0
        rw [heq, activeAnd_zero]
        rfl
      · have hf0 : Nat.beq (rem &&& w) 0 = false := Bool.eq_false_iff.mpr h0
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        exact ih (rem &&& w)

lemma testBit_activeAnd (m : Nat) (ws : List Nat) (rem q : Nat) :
    Nat.testBit (activeAnd m ws rem) q = true ↔
      Nat.testBit rem q = true ∧ ∀ w ∈ ws, w &&& m ≠ 0 → Nat.testBit w q = true := by
  induction ws generalizing rem with
  | nil => simp [activeAnd]
  | cons w rest ih =>
    dsimp [activeAnd]
    by_cases h : Nat.beq (w &&& m) 0 = true
    · have h0 : w &&& m = 0 := by simpa [Nat.beq_eq] using h
      rw [if_pos h, ih]
      simp [h0]
    · have hf : Nat.beq (w &&& m) 0 = false := Bool.eq_false_iff.mpr h
      have hne : w &&& m ≠ 0 := fun h0 => by simp [h0] at hf
      rw [if_neg (fun hh => by rw [hh] at hf; cases hf), ih, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hr, hw⟩, hrest⟩
        refine ⟨hr, fun w0 hmem hne0 => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hw
        · exact hrest w0 hm hne0
      · rintro ⟨hr, hall⟩
        exact ⟨⟨hr, hall w (by simp) hne⟩, fun w0 hm hne0 => hall w0 (by simp [hm]) hne0⟩

lemma and_shift1_ne_zero (w k : Nat) :
    w &&& ((1 <<< k) <<< 6) ≠ 0 ↔ Nat.testBit w (k + 6) = true := by
  have heq : (1 <<< k) <<< 6 = 1 <<< (k + 6) := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : 6 ≤ b
    · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hkb : k + 6 ≤ b
      · simp [hb, hkb, show k ≤ b - 6 by omega, show b - 6 - k = b - (k + 6) by omega]
      · simp [hb, hkb, show ¬ (k ≤ b - 6) by omega]
    · have h1 : Nat.testBit ((1 <<< k) <<< 6) b = false := by
        rw [Nat.testBit_shiftLeft]
        have hf : decide (b ≥ 6) = false := decide_eq_false (by omega)
        rw [hf]; rfl
      have h2 : Nat.testBit (1 <<< (k + 6)) b = false := by
        rw [Nat.testBit_shiftLeft]
        have hf : decide (b ≥ k + 6) = false := decide_eq_false (by omega)
        rw [hf]; rfl
      rw [h1, h2]
  rw [heq]
  constructor
  · intro hne
    by_contra hfalse
    have hf : Nat.testBit w (k + 6) = false := Bool.eq_false_iff.mpr hfalse
    apply hne
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hb : b = k + 6
    · subst hb; simp [hf]
    · by_cases hge : k + 6 ≤ b
      · have hpos : 0 < b - (k + 6) := by omega
        have h1 : Nat.testBit 1 (b - (k + 6)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
        rw [decide_eq_true (show b ≥ k + 6 by omega), h1]; simp
      · rw [decide_eq_false (show ¬ (b ≥ k + 6) by omega)]; simp
  · intro hbit h0
    have := congrArg (fun x => Nat.testBit x (k + 6)) h0
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at this
    simp [hbit, Nat.sub_self] at this

lemma testBit_NEG_iff (b : Nat) :
    Nat.testBit BoolCheck.NEG b = true ↔
      6 ≤ b ∧ b - 6 < 25 ∧ Nat.testBit (BoolCheck.full25 ^^^ BoolCheck.posM) (b - 6) = true := by
  dsimp [BoolCheck.NEG]
  rw [Nat.testBit_shiftLeft]
  by_cases hb : 6 ≤ b
  · simp only [hb, decide_true, Bool.true_and, true_and]
    by_cases h25 : b - 6 < 25
    · simp [h25]
    · have hx : BoolCheck.full25 ^^^ BoolCheck.posM ≤ BoolCheck.full25 := by
        have hlt : BoolCheck.full25 < 2 ^ 25 := by decide
        have h1 : BoolCheck.full25 ^^^ BoolCheck.posM < 2 ^ 25 := Nat.xor_lt_two_pow hlt (lt_of_le_of_lt posM_le hlt)
        have heq : BoolCheck.full25 = 2 ^ 25 - 1 := by decide
        omega
      have hf : Nat.testBit (BoolCheck.full25 ^^^ BoolCheck.posM) (b - 6) = false := testBit_lt25 hx (by omega)
      simp [hf, show ¬ (b - 6 < 25) by omega]
  · simp [hb]

def PosGood (ws : List Nat) : Prop :=
  ∀ k ∈ BoolCheck.posIdx, ∀ q : Nat, q < 25 →
    Nat.testBit (BoolCheck.full25 ^^^ BoolCheck.posM) q = true →
    ∃ w ∈ ws, Nat.testBit w (k + 6) = true ∧ Nat.testBit w (q + 6) = false

lemma compatibleM_of_PosGood {ws : List Nat} (h : PosGood ws) (chg : Nat) :
    BoolCheck.compatibleM ws chg BoolCheck.POS = true := by
  have hall : ∀ k ∈ BoolCheck.posIdx,
      BoolCheck.foldRem ((1 <<< k) <<< 6) ws BoolCheck.NEG = true := by
    intro k hk
    rw [foldRem_eq_activeAnd, Nat.beq_eq]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_contra htrue
    have hb : Nat.testBit (activeAnd ((1 <<< k) <<< 6) ws BoolCheck.NEG) b = true := by
      cases htb : Nat.testBit (activeAnd ((1 <<< k) <<< 6) ws BoolCheck.NEG) b
      · exact absurd htb htrue
      · rfl
    rw [testBit_activeAnd, testBit_NEG_iff] at hb
    rcases hb with ⟨⟨hb6, h25, hneg⟩, hw_all⟩
    obtain ⟨w, hw, hwk, hwq⟩ := h k hk (b - 6) h25 hneg
    have hqeq : b - 6 + 6 = b := by omega
    rw [hqeq] at hwq
    have hw_ne : w &&& ((1 <<< k) <<< 6) ≠ 0 := (and_shift1_ne_zero w k).mpr hwk
    have hwt := hw_all w hw hw_ne
    rw [hwt] at hwq
    cases hwq
  dsimp [BoolCheck.POS]
  suffices hs : ∀ l : List Nat, (∀ k ∈ l, BoolCheck.foldRem ((1 <<< k) <<< 6) ws BoolCheck.NEG = true) →
      BoolCheck.compatibleM ws chg (l.map (fun k => (1 <<< k) <<< 6)) = true from
    hs BoolCheck.posIdx hall
  intro l hl
  induction l with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, BoolCheck.compatibleM]
    by_cases hc : Nat.beq (((1 <<< k) <<< 6) &&& chg) 0 = true
    · simp only [hc, ↓reduceIte]; exact ih (fun x hx => hl x (by simp [hx]))
    · have hf : Nat.beq (((1 <<< k) <<< 6) &&& chg) 0 = false := Bool.eq_false_iff.mpr hc
      have hfold := hl k (by simp)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hfold, Bool.true_and]
      exact ih (fun x hx => hl x (by simp [hx]))

lemma testBit_and_FMASK {w q : Nat} (hq : q < 25) :
    Nat.testBit (w &&& BoolCheck.FMASK) (q + 6) = Nat.testBit w (q + 6) := by
  rw [Nat.testBit_and, testBit_FMASK]
  have h6 : 6 ≤ q + 6 := by omega
  have hsub : q + 6 - 6 = q := by omega
  simp [h6, hsub, full25_bit ⟨q, hq⟩]

lemma posGood_of_tmask {ws : List Nat} (ht : ∃ w ∈ ws, w &&& BoolCheck.FMASK = BoolCheck.TMASK) :
    PosGood ws := by
  obtain ⟨w, hw, hwm⟩ := ht
  intro k hk q hq hneg
  refine ⟨w, hw, ?_, ?_⟩
  · have hk25 := posIdx_lt k hk
    have hpk := posIdx_mem k hk
    rw [← testBit_and_FMASK hk25, hwm]
    dsimp [BoolCheck.TMASK]
    simp [Nat.testBit_shiftLeft, hpk]
  · have hfn : Nat.testBit BoolCheck.full25 q = true := full25_bit ⟨q, hq⟩
    rw [Nat.testBit_xor, hfn, Bool.true_xor, Bool.not_eq_true'] at hneg
    rw [← testBit_and_FMASK hq, hwm]
    dsimp [BoolCheck.TMASK]
    simp [Nat.testBit_shiftLeft, hneg]

lemma posGood_step {ws ws' : List Nat} (hp : PosGood ws')
    (hstep : ∀ w ∈ ws', w ∈ ws ∨ ∃ a b, a ∈ ws ∧ b ∈ ws ∧
      (w &&& BoolCheck.FMASK = (a &&& BoolCheck.FMASK) &&& (b &&& BoolCheck.FMASK) ∨
       w &&& BoolCheck.FMASK = (a &&& BoolCheck.FMASK) ||| (b &&& BoolCheck.FMASK))) :
    PosGood ws := by
  intro k hk q hq hneg
  obtain ⟨w, hw, hwk, hwq⟩ := hp k hk q hq hneg
  have hk25 := posIdx_lt k hk
  rcases hstep w hw with hw0 | ⟨a, b, ha, hb, heq⟩
  · exact ⟨w, hw0, hwk, hwq⟩
  · rw [← testBit_and_FMASK hk25] at hwk
    rw [← testBit_and_FMASK hq] at hwq
    rcases heq with hand | hor
    · rw [hand, Nat.testBit_and, Bool.and_eq_true, testBit_and_FMASK hk25, testBit_and_FMASK hk25] at hwk
      rw [hand, Nat.testBit_and, Bool.and_eq_false_iff, testBit_and_FMASK hq, testBit_and_FMASK hq] at hwq
      rcases hwq with haq | hbq
      · exact ⟨a, ha, hwk.1, haq⟩
      · exact ⟨b, hb, hwk.2, hbq⟩
    · rw [hor, Nat.testBit_or, Bool.or_eq_true, testBit_and_FMASK hk25, testBit_and_FMASK hk25] at hwk
      rw [hor, Nat.testBit_or, testBit_and_FMASK hq, testBit_and_FMASK hq] at hwq
      have hqab : Nat.testBit a (q + 6) = false ∧ Nat.testBit b (q + 6) = false := by
        cases h1 : Nat.testBit a (q + 6) <;> cases h2 : Nat.testBit b (q + 6) <;> simp_all
      rcases hwk with hak | hbk
      · exact ⟨a, ha, hak, hqab.1⟩
      · exact ⟨b, hb, hbk, hqab.2⟩

structure GateStep where
  a : Nat
  b : Nat
  op : Bool
  rest : List Nat

def stepOut (st : GateStep) : Nat :=
  let va := st.a &&& BoolCheck.FMASK
  let vb := st.b &&& BoolCheck.FMASK
  if st.op then va &&& vb else va ||| vb

def stepKey (st : GateStep) : Nat :=
  let ida := st.a &&& 63
  let idb := st.b &&& 63
  let mn := if ida ≤ idb then ida else idb
  let mx := if ida ≤ idb then idb else ida
  mn * 32 + mx

structure ValidTrace (rs cs : List Nat) where
  dupStep : Nat
  hdup : dupStep ≤ 5
  ws : Fin 9 → List Nat
  steps : Fin 8 → GateStep
  hrs : rs.length = 4 ∧ ∀ r ∈ rs, 1 ≤ r ∧ r < 31
  hcs : cs.length = 4 ∧ ∀ c ∈ cs, 1 ≤ c ∧ c < 31
  h0 : ws 0 = BoolCheck.initWires rs cs
  hperm : ∀ t : Fin 8, (ws t.castSucc).Perm ((steps t).a :: (steps t).b :: (steps t).rest)
  hnext : ∀ t : Fin 8,
    ws t.succ =
      if t.val = dupStep then (stepOut (steps t) ||| (8 + t.val)) :: (stepOut (steps t) ||| (8 + t.val)) :: (steps t).rest
      else (stepOut (steps t) ||| (8 + t.val)) :: (steps t).rest
  hne_mask : ∀ t : Fin 8, ((steps t).a &&& BoolCheck.FMASK) ≠ ((steps t).b &&& BoolCheck.FMASK)
  hdiff : ∀ t : Fin 8,
    let z := stepOut (steps t)
    z ≠ (steps t).a &&& BoolCheck.FMASK ∧
    z ≠ (steps t).b &&& BoolCheck.FMASK ∧
    z ≠ 0 ∧ z ≠ BoolCheck.FMASK
  hnfree : ∀ t : Fin 8, sigOfMask ((stepOut (steps t)) >>> 6) ∉ FreeSet
  htgt : ∃ w ∈ ws ⟨8, Nat.lt_succ_self 8⟩, w &&& BoolCheck.FMASK = BoolCheck.TMASK

lemma initWires_props {rs cs : List Nat}
    (hrs : rs.length = 4 ∧ ∀ r ∈ rs, 1 ≤ r ∧ r < 31)
    (hcs : cs.length = 4 ∧ ∀ c ∈ cs, 1 ≤ c ∧ c < 31) :
    let ws := BoolCheck.initWires rs cs
    ws.length = 8 ∧
    (∀ w ∈ ws, (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (w &&& 63) < 8 ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63))) ∧
    (∀ w1 ∈ ws, ∀ w2 ∈ ws, w1 &&& 63 = w2 &&& 63 → w1 = w2) ∧
    (∀ x : Nat, ws.countP (fun w => decide ((w &&& 63) = x)) ≤ 1) := by
  rcases hrs with ⟨hrlen, hrb⟩
  rcases hcs with ⟨hclen, hcb⟩
  rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | rs'⟩⟩⟩⟩ <;> simp at hrlen
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | cs'⟩⟩⟩⟩ <;> simp at hclen
  have hw_eq : BoolCheck.initWires [r0, r1, r2, r3] [c0, c1, c2, c3] =
      [(BoolCheck.rowCylM r0 <<< 6) ||| 0, (BoolCheck.rowCylM r1 <<< 6) ||| 1,
       (BoolCheck.rowCylM r2 <<< 6) ||| 2, (BoolCheck.rowCylM r3 <<< 6) ||| 3,
       (BoolCheck.colCylM c0 <<< 6) ||| 4, (BoolCheck.colCylM c1 <<< 6) ||| 5,
       (BoolCheck.colCylM c2 <<< 6) ||| 6, (BoolCheck.colCylM c3 <<< 6) ||| 7] := rfl
  have hr_le : ∀ r ∈ [r0, r1, r2, r3], BoolCheck.rowCylM r ≤ BoolCheck.full25 := fun r hr =>
    rowCylM_lt_full25 r (by have := hrb r hr; omega)
  have hc_le : ∀ c ∈ [c0, c1, c2, c3], BoolCheck.colCylM c ≤ BoolCheck.full25 := fun c hc =>
    colCylM_lt_full25 c (by have := hcb c hc; omega)
  have hmk : ∀ m wid : Nat, m ≤ BoolCheck.full25 → wid < 8 →
      let w := (m <<< 6) ||| wid
      (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (w &&& 63) < 8 ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
    intro m wid hm hw
    refine ⟨?_, ?_, ?_⟩
    · rw [wire_mask m wid hm (by omega), shift6_shiftRight]; exact hm
    · rw [wire_id m wid (by omega)]; exact hw
    · rw [wire_mask m wid hm (by omega), wire_id m wid (by omega)]
  have hi0 : ((BoolCheck.rowCylM r0 <<< 6) ||| 0) &&& 63 = 0 := wire_id _ 0 (by omega)
  have hi1 : ((BoolCheck.rowCylM r1 <<< 6) ||| 1) &&& 63 = 1 := wire_id _ 1 (by omega)
  have hi2 : ((BoolCheck.rowCylM r2 <<< 6) ||| 2) &&& 63 = 2 := wire_id _ 2 (by omega)
  have hi3 : ((BoolCheck.rowCylM r3 <<< 6) ||| 3) &&& 63 = 3 := wire_id _ 3 (by omega)
  have hi4 : ((BoolCheck.colCylM c0 <<< 6) ||| 4) &&& 63 = 4 := wire_id _ 4 (by omega)
  have hi5 : ((BoolCheck.colCylM c1 <<< 6) ||| 5) &&& 63 = 5 := wire_id _ 5 (by omega)
  have hi6 : ((BoolCheck.colCylM c2 <<< 6) ||| 6) &&& 63 = 6 := wire_id _ 6 (by omega)
  have hi7 : ((BoolCheck.colCylM c3 <<< 6) ||| 7) &&& 63 = 7 := wire_id _ 7 (by omega)
  refine ⟨by rw [hw_eq]; rfl, ?_, ?_, ?_⟩
  · intro w hw; rw [hw_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmk _ 0 (hr_le r0 (by simp)) (by omega)
    · exact hmk _ 1 (hr_le r1 (by simp)) (by omega)
    · exact hmk _ 2 (hr_le r2 (by simp)) (by omega)
    · exact hmk _ 3 (hr_le r3 (by simp)) (by omega)
    · exact hmk _ 4 (hc_le c0 (by simp)) (by omega)
    · exact hmk _ 5 (hc_le c1 (by simp)) (by omega)
    · exact hmk _ 6 (hc_le c2 (by simp)) (by omega)
    · exact hmk _ 7 (hc_le c3 (by simp)) (by omega)
  · intro w1 hw1 w2 hw2 hid; rw [hw_eq] at hw1 hw2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7] at hid <;> first | rfl | omega
  · intro x; rw [hw_eq]
    simp only [List.countP_cons, List.countP_nil, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ 8 ≤ x) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
    all_goals first
      | (simp; done)
      | (have n0 : 0 ≠ x := by omega
         have n1 : 1 ≠ x := by omega
         have n2 : 2 ≠ x := by omega
         have n3 : 3 ≠ x := by omega
         have n4 : 4 ≠ x := by omega
         have n5 : 5 ≠ x := by omega
         have n6 : 6 ≠ x := by omega
         have n7 : 7 ≠ x := by omega
         rw [decide_eq_false n7, decide_eq_false n6, decide_eq_false n5, decide_eq_false n4,
             decide_eq_false n3, decide_eq_false n2, decide_eq_false n1, decide_eq_false n0]
         simp)

lemma stepOut_mk {a b : Nat} {op : Bool}
    (ha : (a &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25)
    (hb : (b &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25) :
    let ma := (a &&& BoolCheck.FMASK) >>> 6
    let mb := (b &&& BoolCheck.FMASK) >>> 6
    let m := if op then ma &&& mb else ma ||| mb
    m ≤ BoolCheck.full25 ∧
    stepOut ⟨a, b, op, []⟩ = m <<< 6 := by
  dsimp [stepOut]
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨or_le_full25 ha hb, ?_⟩
    rw [← shift6_or, ← and_FMASK_eq_shift a, ← and_FMASK_eq_shift b]
  · simp only [↓reduceIte]
    refine ⟨and_le_full25 ha, ?_⟩
    rw [← shift6_and, ← and_FMASK_eq_shift a, ← and_FMASK_eq_shift b]

lemma vt_wire {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ∀ t : Fin 9, ∀ w ∈ vt.ws t,
      (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧
      (w &&& 63) < 8 + t.val ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro w hw
    rw [vt.h0] at hw
    obtain ⟨_, hw', _, _⟩ := initWires_props vt.hrs vt.hcs
    obtain ⟨h1, h2, h3⟩ := hw' w hw
    exact ⟨h1, by simpa using h2, h3⟩
  | succ t ih =>
    have hperm := vt.hperm t
    have ha_in : (vt.steps t).a ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).a)).mpr (by simp)
    have hb_in : (vt.steps t).b ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).b)).mpr (by simp)
    obtain ⟨ha_m, _, _⟩ := ih _ ha_in
    obtain ⟨hb_m, _, _⟩ := ih _ hb_in
    obtain ⟨hm, hso⟩ := stepOut_mk (op := (vt.steps t).op) ha_m hb_m
    have hso' : stepOut (vt.steps t) = ((if (vt.steps t).op then ((vt.steps t).a &&& BoolCheck.FMASK) >>> 6 &&& ((vt.steps t).b &&& BoolCheck.FMASK) >>> 6 else ((vt.steps t).a &&& BoolCheck.FMASK) >>> 6 ||| ((vt.steps t).b &&& BoolCheck.FMASK) >>> 6)) <<< 6 := hso
    have hnw_wid : 8 + t.val < 64 := by omega
    have hnw_prop :
        let nw := stepOut (vt.steps t) ||| (8 + t.val)
        (nw &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧
        (nw &&& 63) < 8 + (t.val + 1) ∧
        nw = ((nw &&& BoolCheck.FMASK) ||| (nw &&& 63)) := by
      dsimp; rw [hso']
      refine ⟨?_, ?_, ?_⟩
      · rw [wire_mask _ _ hm hnw_wid, shift6_shiftRight]; exact hm
      · rw [wire_id _ _ hnw_wid]; omega
      · rw [wire_mask _ _ hm hnw_wid, wire_id _ _ hnw_wid]
    intro w hw
    rw [vt.hnext t] at hw
    split_ifs at hw <;> simp only [List.mem_cons] at hw
    · rcases hw with rfl | rfl | hrest
      · exact hnw_prop
      · exact hnw_prop
      · have hw_t : w ∈ vt.ws t.castSucc := (hperm.mem_iff (a := w)).mpr (by simp [hrest])
        obtain ⟨h1, h2, h3⟩ := ih w hw_t
        exact ⟨h1, by simp [Fin.val_castSucc] at h2; simp; omega, h3⟩
    · rcases hw with rfl | hrest
      · exact hnw_prop
      · have hw_t : w ∈ vt.ws t.castSucc := (hperm.mem_iff (a := w)).mpr (by simp [hrest])
        obtain ⟨h1, h2, h3⟩ := ih w hw_t
        exact ⟨h1, by simp [Fin.val_castSucc] at h2; simp; omega, h3⟩

lemma vt_uniq {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ∀ t : Fin 9, ∀ w1 ∈ vt.ws t, ∀ w2 ∈ vt.ws t, w1 &&& 63 = w2 &&& 63 → w1 = w2 := by
  intro t
  induction t using Fin.induction with
  | zero =>
    rw [vt.h0]
    exact (initWires_props vt.hrs vt.hcs).2.2.1
  | succ t ih =>
    have hperm := vt.hperm t
    have ha_in : (vt.steps t).a ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).a)).mpr (by simp)
    have hb_in : (vt.steps t).b ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).b)).mpr (by simp)
    obtain ⟨ha_m, _, _⟩ := vt_wire vt t.castSucc _ ha_in
    obtain ⟨hb_m, _, _⟩ := vt_wire vt t.castSucc _ hb_in
    obtain ⟨hm, hso⟩ := stepOut_mk (op := (vt.steps t).op) ha_m hb_m
    have hso' : stepOut (vt.steps t) = _ := hso
    have hnw_id : (stepOut (vt.steps t) ||| (8 + t.val)) &&& 63 = 8 + t.val := by
      rw [hso', wire_id _ _ (by omega)]
    intro w1 hw1 w2 hw2 hid
    rw [vt.hnext t] at hw1 hw2
    have hrest_sub : ∀ x ∈ (vt.steps t).rest, x ∈ vt.ws t.castSucc ∧ (x &&& 63) < 8 + t.val := by
      intro x hx
      have hx' := (hperm.mem_iff (a := x)).mpr (by simp [hx])
      exact ⟨hx', by simpa [Fin.val_castSucc] using (vt_wire vt t.castSucc x hx').2.1⟩
    split_ifs at hw1 hw2 <;> simp only [List.mem_cons] at hw1 hw2
    · rcases hw1 with rfl | rfl | h1 <;> rcases hw2 with rfl | rfl | h2
      · rfl
      · rfl
      · exfalso; have hlt := (hrest_sub w2 h2).2; rw [hnw_id] at hid; omega
      · rfl
      · rfl
      · exfalso; have hlt := (hrest_sub w2 h2).2; rw [hnw_id] at hid; omega
      · exfalso; have hlt := (hrest_sub w1 h1).2; rw [hnw_id] at hid; omega
      · exfalso; have hlt := (hrest_sub w1 h1).2; rw [hnw_id] at hid; omega
      · exact ih w1 (hrest_sub w1 h1).1 w2 (hrest_sub w2 h2).1 hid
    · rcases hw1 with rfl | h1 <;> rcases hw2 with rfl | h2
      · rfl
      · exfalso; have hlt := (hrest_sub w2 h2).2; rw [hnw_id] at hid; omega
      · exfalso; have hlt := (hrest_sub w1 h1).2; rw [hnw_id] at hid; omega
      · exact ih w1 (hrest_sub w1 h1).1 w2 (hrest_sub w2 h2).1 hid

lemma vt_hne_id {rs cs : List Nat} (vt : ValidTrace rs cs) (t : Fin 8) :
    (vt.steps t).a &&& 63 ≠ (vt.steps t).b &&& 63 := by
  intro hid
  have hperm := vt.hperm t
  have ha := (hperm.mem_iff (a := (vt.steps t).a)).mpr (by simp)
  have hb := (hperm.mem_iff (a := (vt.steps t).b)).mpr (by simp)
  have heq := vt_uniq vt t.castSucc _ ha _ hb hid
  exact vt.hne_mask t (congrArg (fun x => x &&& BoolCheck.FMASK) heq)

lemma vt_cnt {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ∀ t : Fin 9, ∀ x : Nat,
      (x ≠ 8 + vt.dupStep → (vt.ws t).countP (fun w => decide ((w &&& 63) = x)) ≤ 1) ∧
      (vt.ws t).countP (fun w => decide ((w &&& 63) = 8 + vt.dupStep)) ≤ (if vt.dupStep < t.val then 2 else 0) := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro x
    rw [vt.h0]
    have h4 := (initWires_props vt.hrs vt.hcs).2.2.2 x
    have h2 := (initWires_props vt.hrs vt.hcs).2.1
    refine ⟨fun _ => h4, ?_⟩
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Nat.le_zero]
    rw [List.countP_eq_zero]
    intro w hw
    have hlt := (h2 w hw).2.1
    simp; omega
  | succ t ih =>
    intro x
    have hperm := vt.hperm t
    have ha_in : (vt.steps t).a ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).a)).mpr (by simp)
    have hb_in : (vt.steps t).b ∈ vt.ws t.castSucc := (hperm.mem_iff (a := (vt.steps t).b)).mpr (by simp)
    obtain ⟨ha_m, _, _⟩ := vt_wire vt t.castSucc _ ha_in
    obtain ⟨hb_m, _, _⟩ := vt_wire vt t.castSucc _ hb_in
    obtain ⟨hm, hso⟩ := stepOut_mk (op := (vt.steps t).op) ha_m hb_m
    have hso' : stepOut (vt.steps t) = _ := hso
    have hnw_id : (stepOut (vt.steps t) ||| (8 + t.val)) &&& 63 = 8 + t.val := by
      rw [hso', wire_id _ _ (by omega)]
    have hrest_le : ∀ y : Nat,
        (vt.steps t).rest.countP (fun w => decide ((w &&& 63) = y)) ≤
        (vt.ws t.castSucc).countP (fun w => decide ((w &&& 63) = y)) := by
      intro y
      rw [hperm.countP_eq]
      simp only [List.countP_cons]
      omega
    have hzero_cur : (vt.steps t).rest.countP (fun w => decide ((w &&& 63) = 8 + t.val)) = 0 := by
      rw [List.countP_eq_zero]
      intro w hw
      have hwt := (hperm.mem_iff (a := w)).mpr (by simp [hw])
      have hlt : (w &&& 63) < 8 + t.val := by
        simpa [Fin.val_castSucc] using (vt_wire vt t.castSucc w hwt).2.1
      simp; omega
    rw [vt.hnext t]
    refine ⟨fun hxd => ?_, ?_⟩
    · split_ifs with htd
      · simp only [List.countP_cons, hnw_id]
        by_cases hxt : 8 + t.val = x
        · exfalso; exact hxd (htd ▸ hxt.symm)
        · have h0 : decide (8 + t.val = x) = false := decide_eq_false hxt
          simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have hle1 := le_trans (hrest_le x) ((ih x).1 hxd)
          omega
      · simp only [List.countP_cons, hnw_id]
        by_cases hxt : 8 + t.val = x
        · subst hxt; rw [hzero_cur]; simp
        · have h0 : decide (8 + t.val = x) = false := decide_eq_false hxt
          simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have hle1 := le_trans (hrest_le x) ((ih x).1 hxd)
          omega
    · by_cases htd : t.val = vt.dupStep
      · rw [if_pos htd]
        have heqd : 8 + t.val = 8 + vt.dupStep := by omega
        have hzero_d : (vt.steps t).rest.countP (fun w => decide ((w &&& 63) = 8 + vt.dupStep)) = 0 :=
          heqd ▸ hzero_cur
        simp only [List.countP_cons, hnw_id, heqd, decide_true, ↓reduceIte, Fin.val_succ, hzero_d]
        split_ifs <;> omega
      · rw [if_neg htd]
        simp only [List.countP_cons, hnw_id, Fin.val_succ]
        have hne_dt : 8 + t.val ≠ 8 + vt.dupStep := fun h => htd (by omega)
        have h0 : decide (8 + t.val = 8 + vt.dupStep) = false := decide_eq_false hne_dt
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have h2 := le_trans (hrest_le (8 + vt.dupStep)) ((ih (8 + vt.dupStep)).2)
        simp only [Fin.val_castSucc] at h2
        split_ifs at h2 ⊢ <;> omega

lemma vt_len {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ∀ t : Fin 9, (vt.ws t).length = if t.val ≤ vt.dupStep then 8 - t.val else 9 - t.val := by
  intro t
  induction t using Fin.induction with
  | zero =>
    rw [vt.h0, (initWires_props vt.hrs vt.hcs).1]
    simp
  | succ t ih =>
    have hperm := vt.hperm t
    have hlen_p : (vt.ws t.castSucc).length = (vt.steps t).rest.length + 2 := by
      rw [hperm.length_eq]; simp
    have hdup := vt.hdup
    have hlt := t.isLt
    rw [vt.hnext t]
    simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
    split_ifs <;> simp only [List.length_cons] at * <;> split_ifs at ih <;> omega

lemma vt_posGood {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ∀ t : Fin 9, PosGood (vt.ws t) := by
  suffices h : ∀ (d k : Nat) (hk : k ≤ 8), 8 - k = d → PosGood (vt.ws ⟨k, by omega⟩) by
    intro t; exact h (8 - t.val) t.val (by omega) rfl
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hk8 : k = 8 := by omega
    subst hk8
    exact posGood_of_tmask vt.htgt
  | succ d' ih =>
    intro k hk hd
    have hk8 : k < 8 := by omega
    let jk : Fin 8 := ⟨k, hk8⟩
    have ih' := ih (k + 1) (by omega) (by omega)
    have ih'' : PosGood (vt.ws jk.succ) := by
      have : jk.succ = ⟨k + 1, by omega⟩ := rfl
      rw [this]; exact ih'
    have hek : vt.ws ⟨k, by omega⟩ = vt.ws jk.castSucc := rfl
    rw [hek]
    refine posGood_step ih'' (fun w hw => ?_)
    have hperm := vt.hperm jk
    have ha_in : (vt.steps jk).a ∈ vt.ws jk.castSucc := hperm.mem_iff.mpr (by simp)
    have hb_in : (vt.steps jk).b ∈ vt.ws jk.castSucc := hperm.mem_iff.mpr (by simp)
    obtain ⟨ha_m, _, _⟩ := vt_wire vt jk.castSucc _ ha_in
    obtain ⟨hb_m, _, _⟩ := vt_wire vt jk.castSucc _ hb_in
    obtain ⟨hm, hso⟩ := stepOut_mk (op := (vt.steps jk).op) ha_m hb_m
    have hso' : stepOut (vt.steps jk) = _ := hso
    have hnw_mask : (stepOut (vt.steps jk) ||| (8 + jk.val)) &&& BoolCheck.FMASK =
        stepOut (vt.steps jk) := by
      rw [hso', wire_mask _ _ hm (by omega)]
    rw [vt.hnext jk] at hw
    have hout : ∃ a b, a ∈ vt.ws jk.castSucc ∧ b ∈ vt.ws jk.castSucc ∧
        ((stepOut (vt.steps jk) ||| (8 + jk.val)) &&& BoolCheck.FMASK =
          (a &&& BoolCheck.FMASK) &&& (b &&& BoolCheck.FMASK) ∨
         (stepOut (vt.steps jk) ||| (8 + jk.val)) &&& BoolCheck.FMASK =
          (a &&& BoolCheck.FMASK) ||| (b &&& BoolCheck.FMASK)) := by
      refine ⟨(vt.steps jk).a, (vt.steps jk).b, ha_in, hb_in, ?_⟩
      rw [hnw_mask]
      dsimp [stepOut]
      cases (vt.steps jk).op <;> simp
    split_ifs at hw <;> simp only [List.mem_cons] at hw
    · rcases hw with rfl | rfl | hrest
      · exact Or.inr hout
      · exact Or.inr hout
      · exact Or.inl (hperm.mem_iff.mpr (by simp [hrest]))
    · rcases hw with rfl | hrest
      · exact Or.inr hout
      · exact Or.inl (hperm.mem_iff.mpr (by simp [hrest]))

lemma pickWire_of_countP {p : Nat → Bool} {l : List Nat} (hp : 0 < l.countP p) :
    ∃ w ∈ l, p w = true ∧ l.Perm (w :: l.erase w) := by
  induction l with
  | nil => simp at hp
  | cons hd tl ih =>
    by_cases hpd : p hd = true
    · refine ⟨hd, by simp, hpd, ?_⟩
      simp [List.erase_cons_head]
    · have hf : p hd = false := Bool.eq_false_iff.mpr hpd
      have htl : 0 < tl.countP p := by
        simp only [List.countP_cons, hf, Bool.false_eq_true, ↓reduceIte] at hp
        omega
      obtain ⟨w, hwtl, hpw, hperm⟩ := ih htl
      have hne : w ≠ hd := fun heq => by rw [heq] at hpw; exact hpd hpw
      have heq : (hd :: tl).erase w = hd :: tl.erase w := by
        simp [List.erase_cons, beq_iff_eq, Ne.symm hne]
      refine ⟨w, by simp [hwtl], hpw, ?_⟩
      rw [heq]
      exact (hperm.cons hd).trans (List.Perm.swap w hd _)

open Classical in
lemma validTrace_of_gateSeq {W0 Rf Cf Wt : Finset Sig} (gs : GateSeq 8 W0 Wt)
    (hW0 : ↑W0 ⊆ FreeSet) (hW0eq : W0 = Rf ∪ Cf) (hdisj : Disjoint Rf Cf)
    (hRf : ∀ s ∈ Rf, RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hCf : ∀ s ∈ Cf, ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hRc : Rf.card = 4) (hCc : Cf.card = 4)
    (htgt : Wt = {sigOfMask BoolCheck.posM})
    {hs : List Gate} (hfold : sigOfMask BoolCheck.posM ∈ hs.foldl step (↑W0 : Set Sig))
    {i j_dup : Fin 8} {u : Sig}
    (hij : i.val < j_dup.val) (hj_le6 : j_dup.val ≤ 6)
    (hjd_all : ∀ j : Fin 8, j ≠ j_dup → (gs.W j.castSucc).card = (gs.W j.succ).card + 1)
    (hjd_eq : (gs.W j_dup.castSucc).card = (gs.W j_dup.succ).card)
    (huU : u ∈ (gs.W j_dup.succ).erase (gateOut (gs.g j_dup)))
    (hu_eq : u = (gs.g j_dup).1 ∨ u = (gs.g j_dup).2.1)
    (hgi : gateOut (gs.g i) = u)
    (hu_path : ∀ k : Fin 8, i.val < k.val → k.val ≤ j_dup.val → u ∈ gs.W k.castSucc) :
    ∃ rs cs : List Nat, rs ∈ BoolCheck.families4 true ∧ cs ∈ BoolCheck.families4 false ∧ Nonempty (ValidTrace rs cs) := by
  obtain ⟨rs, cs, hrmem, hcmem, hrlen, hclen, hrb, hcb, hinit_w, _, _, hc1, hc0⟩ :=
    extract_rs_cs hW0eq hdisj hRf hCf hRc hCc hfold
  have hcount0 : ∀ s : Sig,
      (BoolCheck.initWires rs cs).countP (fun w => decide (wireSig w = s)) =
      if s ∈ W0 then 1 else 0 := fun s => by
    by_cases hsW : s ∈ W0
    · rw [if_pos hsW]; exact (hc1 s).mp hsW
    · rw [if_neg hsW]; exact hc0 s hsW
  let GoodState : (k : Nat) → k ≤ 8 → List Nat → Prop := fun k hk ws_k =>
    (∀ w ∈ ws_k, (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (w &&& 63) < 8 + k ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63))) ∧
    (∀ s : Sig, ws_k.countP (fun w => decide (wireSig w = s)) =
      (if s ∈ gs.W ⟨k, by omega⟩ then 1 else 0) + (if i.val < k ∧ k ≤ j_dup.val ∧ s = u then 1 else 0))
  have hbuild : ∀ (k : Nat) (hk : k ≤ 8),
      ∃ (ws : Fin (k + 1) → List Nat) (steps : Fin k → GateStep),
        ws 0 = BoolCheck.initWires rs cs ∧
        (∀ t : Fin k, (ws t.castSucc).Perm ((steps t).a :: (steps t).b :: (steps t).rest)) ∧
        (∀ t : Fin k, ws t.succ =
          if t.val = i.val then (stepOut (steps t) ||| (8 + t.val)) :: (stepOut (steps t) ||| (8 + t.val)) :: (steps t).rest
          else (stepOut (steps t) ||| (8 + t.val)) :: (steps t).rest) ∧
        (∀ t : Fin k, ((steps t).a &&& BoolCheck.FMASK) ≠ ((steps t).b &&& BoolCheck.FMASK)) ∧
        (∀ t : Fin k,
          let z := stepOut (steps t)
          z ≠ (steps t).a &&& BoolCheck.FMASK ∧
          z ≠ (steps t).b &&& BoolCheck.FMASK ∧
          z ≠ 0 ∧ z ≠ BoolCheck.FMASK) ∧
        (∀ t : Fin k, sigOfMask ((stepOut (steps t)) >>> 6) ∉ FreeSet) ∧
        GoodState k hk (ws ⟨k, Nat.lt_succ_self k⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ => BoolCheck.initWires rs cs, Fin.elim0, rfl,
        fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, ?_⟩
      refine ⟨fun w hw => ?_, fun s => ?_⟩
      · exact hinit_w w hw
      · simp only [Fin.zero_eta, gs.W_start, Nat.not_lt_zero, false_and, ↓reduceIte]
        simpa using hcount0 s
    | succ k ih =>
      intro hk1
      have hk : k ≤ 8 := by omega
      obtain ⟨ws, steps, h0', hperm', hnext', hne', hdiff', hnfree', ⟨hw_k, hcnt_k⟩⟩ := ih hk
      let ws_k := ws ⟨k, Nat.lt_succ_self k⟩
      let jk : Fin 8 := ⟨k, by omega⟩
      have hjk_cast : (⟨k, by omega⟩ : Fin 9) = jk.castSucc := rfl
      have hs1_mem : (gs.g jk).1 ∈ gs.W jk.castSucc := by rw [(gs.used jk).2]; simp
      have hs2_mem : (gs.g jk).2.1 ∈ gs.W jk.castSucc := by rw [(gs.used jk).2]; simp
      have hne_s12 := active_inputs_ne (gs.active jk).1 (gs.active jk).2.1 (gs.active jk).2.2
      have hcp1 : 0 < ws_k.countP (fun w => decide (wireSig w = (gs.g jk).1)) := by
        rw [hcnt_k, hjk_cast]; simp [hs1_mem]
      obtain ⟨a, ha_mem, hpa, hperm_a⟩ := pickWire_of_countP hcp1
      have hsig_a : wireSig a = (gs.g jk).1 := of_decide_eq_true hpa
      let ws_a := ws_k.erase a
      have hcp2 : 0 < ws_a.countP (fun w => decide (wireSig w = (gs.g jk).2.1)) := by
        have hpeq := hperm_a.countP_eq (p := fun w => decide (wireSig w = (gs.g jk).2.1))
        rw [hcnt_k, hjk_cast, if_pos hs2_mem] at hpeq
        rw [List.countP_cons, hsig_a, decide_eq_false hne_s12] at hpeq
        simp only [Bool.false_eq_true, ite_false] at hpeq
        dsimp [ws_a]; split_ifs at hpeq <;> omega
      obtain ⟨b, hb_mem, hpb, hperm_b⟩ := pickWire_of_countP hcp2
      have hsig_b : wireSig b = (gs.g jk).2.1 := of_decide_eq_true hpb
      let rest := ws_a.erase b
      have hperm_ab : ws_k.Perm (a :: b :: rest) := hperm_a.trans (hperm_b.cons a)
      let st_k : GateStep := ⟨a, b, (gs.g jk).2.2, rest⟩
      have ha_w := hw_k a ha_mem
      have hb_w := hw_k b (List.mem_of_mem_erase hb_mem)
      obtain ⟨hm_out, hso_out⟩ := stepOut_mk (op := (gs.g jk).2.2) ha_w.1 hb_w.1
      have hso_out' : stepOut st_k = _ := hso_out
      have hso_shift : (stepOut st_k) >>> 6 =
          (if (gs.g jk).2.2 then ((a &&& BoolCheck.FMASK) >>> 6) &&& ((b &&& BoolCheck.FMASK) >>> 6)
           else ((a &&& BoolCheck.FMASK) >>> 6) ||| ((b &&& BoolCheck.FMASK) >>> 6)) := by
        rw [hso_out', shift6_shiftRight]
      have hsig_out : sigOfMask ((stepOut st_k) >>> 6) = gateOut (gs.g jk) := by
        rw [hso_shift]
        dsimp [gateOut, wireSig] at hsig_a hsig_b ⊢
        cases (gs.g jk).2.2
        · simp only [Bool.false_eq_true, ↓reduceIte, ← sigOfMask_union, hsig_a, hsig_b]
        · simp only [↓reduceIte, ← sigOfMask_inter, hsig_a, hsig_b]
      have hsub_free : FreeSet ⊆ gs.A jk.castSucc := by
        rw [← gs.A_start]; exact gsA_mono gs (Nat.zero_le _)
      have hfree_out : sigOfMask ((stepOut st_k) >>> 6) ∉ FreeSet := by
        rw [hsig_out]; exact fun h => (gs.active jk).2.2 (hsub_free h)
      have hne_ab_mask : (st_k.a &&& BoolCheck.FMASK) ≠ (st_k.b &&& BoolCheck.FMASK) := by
        intro h; apply hne_s12
        rw [← hsig_a, ← hsig_b]
        simp only [wireSig, st_k] at h ⊢
        rw [h]
      have hdiff_k :
          let z := stepOut st_k
          z ≠ st_k.a &&& BoolCheck.FMASK ∧ z ≠ st_k.b &&& BoolCheck.FMASK ∧ z ≠ 0 ∧ z ≠ BoolCheck.FMASK := by
        have hza : stepOut st_k ≠ a &&& BoolCheck.FMASK := by
          intro h
          have h1 := congrArg (fun x => sigOfMask (x >>> 6)) h
          rw [hsig_out] at h1
          have h2 : sigOfMask ((a &&& BoolCheck.FMASK) >>> 6) = (gs.g jk).1 := hsig_a
          rw [h2] at h1
          exact (gs.active jk).2.2 (h1 ▸ (gs.active jk).1)
        have hzb : stepOut st_k ≠ b &&& BoolCheck.FMASK := by
          intro h
          have h1 := congrArg (fun x => sigOfMask (x >>> 6)) h
          rw [hsig_out] at h1
          have h2 : sigOfMask ((b &&& BoolCheck.FMASK) >>> 6) = (gs.g jk).2.1 := hsig_b
          rw [h2] at h1
          exact (gs.active jk).2.2 (h1 ▸ (gs.active jk).2.1)
        have hz0 : stepOut st_k ≠ 0 := by
          intro h; apply hfree_out; rw [h]; simp [sigOfMask_zero]; exact Or.inl ⟨∅, rfl⟩
        have hzf : stepOut st_k ≠ BoolCheck.FMASK := by
          intro h; apply hfree_out
          have hf6 : BoolCheck.FMASK >>> 6 = BoolCheck.full25 := by decide
          rw [h, hf6, sigOfMask_full25]; exact Or.inl ⟨Set.univ, by ext p; simp⟩
        exact ⟨hza, hzb, hz0, hzf⟩
      let nw := stepOut st_k ||| (8 + k)
      let ws_next := if k = i.val then nw :: nw :: rest else nw :: rest
      have hnw_wid : 8 + k < 64 := by omega
      have hnw_mask_eq : stepOut st_k = ((stepOut st_k) >>> 6) <<< 6 := by
        rw [hso_out', shift6_shiftRight]
      have hnw_w : (nw &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (nw &&& 63) < 8 + (k + 1) ∧
          nw = ((nw &&& BoolCheck.FMASK) ||| (nw &&& 63)) := by
        dsimp [nw]; rw [hnw_mask_eq, hso_shift]
        refine ⟨?_, ?_, ?_⟩
        · rw [wire_mask _ _ hm_out hnw_wid, shift6_shiftRight]; exact hm_out
        · rw [wire_id _ _ hnw_wid]; omega
        · rw [wire_mask _ _ hm_out hnw_wid, wire_id _ _ hnw_wid]
      have hnw_sig : wireSig nw = gateOut (gs.g jk) := by
        dsimp [wireSig, nw]
        rw [hnw_mask_eq, hso_shift, wire_mask _ _ hm_out hnw_wid, shift6_shiftRight, ← hso_shift, hsig_out]
      have hw_next : ∀ w ∈ ws_next, (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (w &&& 63) < 8 + (k + 1) ∧
          w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
        intro w hw
        dsimp [ws_next] at hw
        split_ifs at hw <;> simp only [List.mem_cons] at hw
        · rcases hw with rfl | rfl | hrest
          · exact hnw_w
          · exact hnw_w
          · have hw' := hw_k w ((hperm_ab.mem_iff (a := w)).mpr (by simp [hrest]))
            exact ⟨hw'.1, by omega, hw'.2.2⟩
        · rcases hw with rfl | hrest
          · exact hnw_w
          · have hw' := hw_k w ((hperm_ab.mem_iff (a := w)).mpr (by simp [hrest]))
            exact ⟨hw'.1, by omega, hw'.2.2⟩
      have hcnt_next : ∀ s : Sig, ws_next.countP (fun w => decide (wireSig w = s)) =
          (if s ∈ gs.W ⟨k + 1, by omega⟩ then 1 else 0) + (if i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u then 1 else 0) := by
        intro s
        have hjk_succ : (⟨k + 1, by omega⟩ : Fin 9) = jk.succ := rfl
        rw [hjk_succ]
        have hrest_cnt : rest.countP (fun w => decide (wireSig w = s)) =
            ((if s ∈ gs.W jk.castSucc then 1 else 0) + (if i.val < k ∧ k ≤ j_dup.val ∧ s = u then 1 else 0)) -
              ((if (gs.g jk).1 = s then 1 else 0) + (if (gs.g jk).2.1 = s then 1 else 0)) := by
          have hp := hperm_ab.countP_eq (p := fun w => decide (wireSig w = s))
          rw [hcnt_k, hjk_cast] at hp
          simp only [List.countP_cons, hsig_a, hsig_b] at hp
          by_cases h1 : (gs.g jk).1 = s <;> by_cases h2 : (gs.g jk).2.1 = s
          · exfalso; exact hne_s12 (h1.trans h2.symm)
          · rw [decide_eq_true h1, decide_eq_false h2] at hp
            rw [if_pos h1, if_neg h2]; simp only [Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false] at hp
            omega
          · rw [decide_eq_false h1, decide_eq_true h2] at hp
            rw [if_neg h1, if_pos h2]; simp only [Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false] at hp
            omega
          · rw [decide_eq_false h1, decide_eq_false h2] at hp
            rw [if_neg h1, if_neg h2]; simp only [Bool.false_eq_true, ite_false] at hp
            omega
        have hg_mem := (gs.used jk).1
        have hW_eq := (gs.used jk).2
        have hnotin_jk : gateOut (gs.g jk) ∉ gs.W jk.castSucc := gateSeq_out_not_mem_W gs hW0 jk
        dsimp [ws_next]
        by_cases hki : k = i.val
        · have hji : jk ≠ j_dup := by intro h; have hv := congrArg Fin.val h; dsimp [jk] at hv; omega
          have hplus := (gateSeq_step_card gs jk).2.mp (hjd_all jk hji)
          have hnotW1 : (gs.g jk).1 ∉ gs.W jk.succ := fun hm =>
            hplus.1 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs1_mem), hm⟩)
          have hnotW2 : (gs.g jk).2.1 ∉ gs.W jk.succ := fun hm =>
            hplus.2 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs2_mem), hm⟩)
          have hgi_k : gateOut (gs.g jk) = u := by
            have : jk = i := Fin.ext hki
            rw [this, hgi]
          rw [if_pos hki]
          simp only [List.countP_cons, hnw_sig, hgi_k, hrest_cnt]
          have hn1u : (gs.g jk).1 ≠ u := fun h => hnotin_jk (hgi_k ▸ h ▸ hs1_mem)
          have hn2u : (gs.g jk).2.1 ≠ u := fun h => hnotin_jk (hgi_k ▸ h ▸ hs2_mem)
          have hu_succ : u ∈ gs.W jk.succ := hgi_k ▸ hg_mem
          have hu_notin : u ∉ gs.W jk.castSucc := hgi_k ▸ hnotin_jk
          have hk_lt_i : ¬ (i.val < k) := by omega
          have hi_lt_k1 : i.val < k + 1 := by omega
          have hk1_le_jd : k + 1 ≤ j_dup.val := by omega
          by_cases hsu : s = u
          · subst s; simp [hu_notin, hn1u, hn1u.symm, hn2u, hn2u.symm, hu_succ, hk_lt_i, hi_lt_k1, hk1_le_jd]
          · by_cases hs1 : (gs.g jk).1 = s
            · subst s; simp [hs1_mem, hnotW1, hne_s12, hn1u, hn1u.symm, hk_lt_i, hsu, show ¬ u = (gs.g jk).1 from fun h => hsu h.symm]
            · by_cases hs2 : (gs.g jk).2.1 = s
              · subst s; simp [hs2_mem, hnotW2, hne_s12.symm, hn2u, hn2u.symm, hk_lt_i, hsu, show ¬ u = (gs.g jk).2.1 from fun h => hsu h.symm]
              · have heqv : s ∈ gs.W jk.castSucc ↔ s ∈ gs.W jk.succ := by
                  rw [hW_eq]; simp [Ne.symm hs1, Ne.symm hs2, Finset.mem_erase, show s ≠ u from hsu, hgi_k]
                have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                rw [if_neg hm1]
                simp [hs1, hs2, heqv, hsu, show u ≠ s from fun h => hsu h.symm, hk_lt_i]
        · rw [if_neg hki]
          simp only [List.countP_cons, hnw_sig, hrest_cnt]
          by_cases hkj : k = j_dup.val
          · have hjk_eq : jk = j_dup := Fin.ext hkj
            have huU' : u ∈ (gs.W jk.succ).erase (gateOut (gs.g jk)) := hjk_eq ▸ huU
            have hu_eq' : u = (gs.g jk).1 ∨ u = (gs.g jk).2.1 := hjk_eq ▸ hu_eq
            have hcard_jk : (gs.W jk.castSucc).card = (gs.W jk.succ).card := by
              rw [hjk_eq]; exact hjd_eq
            have hnot_other : ∀ v : Sig, v ∈ (gs.W jk.succ).erase (gateOut (gs.g jk)) →
                v = (gs.g jk).1 ∨ v = (gs.g jk).2.1 →
                ((gs.g jk).1 = v ∧ (gs.g jk).2.1 ∉ (gs.W jk.succ).erase (gateOut (gs.g jk))) ∨
                ((gs.g jk).2.1 = v ∧ (gs.g jk).1 ∉ (gs.W jk.succ).erase (gateOut (gs.g jk))) := by
              intro v hvU hvo
              rcases hvo with rfl | rfl
              · left; refine ⟨rfl, fun hm => ?_⟩
                have hwe : gs.W jk.castSucc = (gs.W jk.succ).erase (gateOut (gs.g jk)) := by
                  rw [hW_eq, Finset.insert_eq_of_mem hm, Finset.insert_eq_of_mem hvU]
                have := congrArg Finset.card hwe
                have hc1 := Finset.card_erase_of_mem hg_mem
                have hc2 := Finset.card_pos.mpr ⟨_, hg_mem⟩
                omega
              · right; refine ⟨rfl, fun hm => ?_⟩
                have hwe : gs.W jk.castSucc = (gs.W jk.succ).erase (gateOut (gs.g jk)) := by
                  rw [hW_eq, Finset.insert_eq_of_mem hvU, Finset.insert_eq_of_mem hm]
                have := congrArg Finset.card hwe
                have hc1 := Finset.card_erase_of_mem hg_mem
                have hc2 := Finset.card_pos.mpr ⟨_, hg_mem⟩
                omega
            rcases hnot_other u huU' hu_eq' with ⟨h1eq, hnot2⟩ | ⟨h2eq, hnot1⟩
            · have huW' : u ∈ gs.W jk.succ := Finset.mem_of_mem_erase huU'
              have hnotW2' : (gs.g jk).2.1 ∉ gs.W jk.succ := fun hm =>
                hnot2 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs2_mem), hm⟩)
              have hne_go_u : gateOut (gs.g jk) ≠ u := fun h => hnotin_jk (h ▸ h1eq ▸ hs1_mem)
              have hlt1 : i.val < k := by omega
              have hle1 : k ≤ j_dup.val := by omega
              have hnle : ¬ (k + 1 ≤ j_dup.val) := by omega
              have hu_cast : u ∈ gs.W jk.castSucc := h1eq ▸ hs1_mem
              have hn13 : (gs.g jk).1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs1_mem)
              have hn23 : (gs.g jk).2.1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs2_mem)
              by_cases hsu : s = u
              · subst s
                have h2n : (gs.g jk).2.1 ≠ u := h1eq ▸ hne_s12.symm
                simp [h1eq, h2n, h2n.symm, hne_go_u, hne_go_u.symm, huW', hu_cast, hlt1, hle1, hnle]
              · have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u) := fun ⟨_, h, _⟩ => hnle h
                have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                have h1ns : (gs.g jk).1 ≠ s := fun h => hsu (h.symm.trans h1eq)
                rw [if_neg hm1, if_neg hm0]
                by_cases hs2 : s = (gs.g jk).2.1
                · subst s; simp [hs2_mem, hnotW2', h1eq ▸ hne_s12, hsu, h1ns, hn23, hn23.symm, show u ≠ (gs.g jk).2.1 from fun h => hsu h.symm]
                · by_cases hs3 : s = gateOut (gs.g jk)
                  · subst s; simp [hnotin_jk, hg_mem, hne_go_u, hne_go_u.symm, hs2, h1eq, hsu, h1ns, hn13, hn23]
                  · have heqv : s ∈ gs.W jk.castSucc ↔ s ∈ gs.W jk.succ := by
                      rw [hW_eq]; simp [h1eq ▸ hsu, hs2, Finset.mem_erase, hs3]
                    simp [h1eq, hsu, show u ≠ s from fun h => hsu h.symm, h1ns, hs2, Ne.symm hs2, hs3, Ne.symm hs3, heqv]
            · have huW' : u ∈ gs.W jk.succ := Finset.mem_of_mem_erase huU'
              have hnotW1' : (gs.g jk).1 ∉ gs.W jk.succ := fun hm =>
                hnot1 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs1_mem), hm⟩)
              have hne_go_u : gateOut (gs.g jk) ≠ u := fun h => hnotin_jk (h ▸ h2eq ▸ hs2_mem)
              have hlt1 : i.val < k := by omega
              have hle1 : k ≤ j_dup.val := by omega
              have hnle : ¬ (k + 1 ≤ j_dup.val) := by omega
              have hu_cast : u ∈ gs.W jk.castSucc := h2eq ▸ hs2_mem
              have hn13 : (gs.g jk).1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs1_mem)
              have hn23 : (gs.g jk).2.1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs2_mem)
              by_cases hsu : s = u
              · subst s
                have h1n : (gs.g jk).1 ≠ u := h2eq ▸ hne_s12
                simp [h2eq, h1n, h1n.symm, hne_go_u, hne_go_u.symm, huW', hu_cast, hlt1, hle1, hnle]
              · have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u) := fun ⟨_, h, _⟩ => hnle h
                have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                have h2ns : (gs.g jk).2.1 ≠ s := fun h => hsu (h.symm.trans h2eq)
                rw [if_neg hm1, if_neg hm0]
                by_cases hs1 : s = (gs.g jk).1
                · subst s; simp [hs1_mem, hnotW1', h2eq ▸ hne_s12.symm, hsu, h2ns, hn13, hn13.symm, show u ≠ (gs.g jk).1 from fun h => hsu h.symm]
                · by_cases hs3 : s = gateOut (gs.g jk)
                  · subst s; simp [hnotin_jk, hg_mem, hne_go_u, hne_go_u.symm, hs1, h2eq, hsu, h2ns, hn13, hn23]
                  · have heqv : s ∈ gs.W jk.castSucc ↔ s ∈ gs.W jk.succ := by
                      rw [hW_eq]; simp [hs1, h2eq ▸ hsu, Finset.mem_erase, hs3]
                    simp [h2eq, hsu, show u ≠ s from fun h => hsu h.symm, h2ns, hs1, Ne.symm hs1, hs3, Ne.symm hs3, heqv]
          · have hjk_ne : jk ≠ j_dup := fun h => hkj (congrArg Fin.val h)
            have hplus := (gateSeq_step_card gs jk).2.mp (hjd_all jk hjk_ne)
            have hnotW1 : (gs.g jk).1 ∉ gs.W jk.succ := fun hm =>
              hplus.1 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs1_mem), hm⟩)
            have hnotW2 : (gs.g jk).2.1 ∉ gs.W jk.succ := fun hm =>
              hplus.2 (Finset.mem_erase.mpr ⟨fun h => hnotin_jk (h ▸ hs2_mem), hm⟩)
            have hn13 : (gs.g jk).1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs1_mem)
            have hn23 : (gs.g jk).2.1 ≠ gateOut (gs.g jk) := fun h => hnotin_jk (h ▸ hs2_mem)
            by_cases hmid : i.val < k ∧ k < j_dup.val
            · have hk1_le : k + 1 ≤ j_dup.val := hmid.2
              have hu_succ : u ∈ gs.W jk.succ := by
                have hsucc_lt : k + 1 < 8 := by omega
                let jk1 : Fin 8 := ⟨k + 1, hsucc_lt⟩
                have hjeq : jk.succ = jk1.castSucc := rfl
                rw [hjeq]
                exact hu_path jk1 (by dsimp [jk1]; omega) (by dsimp [jk1]; omega)
              have hu_cast : u ∈ gs.W jk.castSucc := hu_path jk (by dsimp [jk]; omega) (by dsimp [jk]; omega)
              have hne_go_u : gateOut (gs.g jk) ≠ u := by
                intro h
                have hua : u ∈ gs.A i.succ := by
                  rw [← hgi, gs.A_step i, step_eq_insert (gs.active i).1 (gs.active i).2.1]; exact Set.mem_insert _ _
                exact (gs.active jk).2.2 (h ▸ gsA_mono gs (show i.succ.val ≤ jk.castSucc.val by simp [jk]; omega) hua)
              have hn1u : (gs.g jk).1 ≠ u := fun h => hnotW1 (h ▸ hu_succ)
              have hn2u : (gs.g jk).2.1 ≠ u := fun h => hnotW2 (h ▸ hu_succ)
              by_cases hsu : s = u
              · subst s
                simp [hmid.1, hmid.2, hk1_le, show k ≤ j_dup.val by omega, hu_succ, hu_cast,
                      hne_go_u, hne_go_u.symm, hn1u, hn1u.symm, hn2u, hn2u.symm, show i.val < k + 1 by omega]
              · have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                rw [if_neg hm1, if_neg hm0]
                by_cases hs1 : (gs.g jk).1 = s
                · subst s; simp [hs1_mem, hnotW1, hne_s12, hn13, hn13.symm, hsu, show ¬ u = (gs.g jk).1 from fun h => hsu h.symm]
                · by_cases hs2 : (gs.g jk).2.1 = s
                  · subst s; simp [hs2_mem, hnotW2, hne_s12.symm, hn23, hn23.symm, hsu, show ¬ u = (gs.g jk).2.1 from fun h => hsu h.symm]
                  · by_cases hs3 : s = gateOut (gs.g jk)
                    · subst s; simp [hnotin_jk, hg_mem, hsu, hn13, hn13.symm, hn23, hn23.symm]
                    · have heqv : s ∈ gs.W jk.castSucc ↔ s ∈ gs.W jk.succ := by
                        rw [hW_eq]; simp [Ne.symm hs1, Ne.symm hs2, Finset.mem_erase, hs3]
                      simp [hs1, hs2, hs3, Ne.symm hs3, heqv, hsu, show u ≠ s from fun h => hsu h.symm]
            · have heqv_mid : (i.val < k ∧ k ≤ j_dup.val) ↔ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val) := by omega
              by_cases hs1 : (gs.g jk).1 = s
              · subst s
                have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ (gs.g jk).1 = u) := by
                  intro ⟨_, h2', h3'⟩
                  have hk1_8 : k + 1 < 8 := by omega
                  have : u ∈ gs.W jk.succ := by
                    let jk1 : Fin 8 := ⟨k + 1, hk1_8⟩
                    have hjeq : jk.succ = jk1.castSucc := rfl
                    rw [hjeq]; exact hu_path jk1 (by dsimp [jk1]; omega) (by dsimp [jk1]; omega)
                  exact hnotW1 (h3' ▸ this)
                have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ (gs.g jk).1 = u) := fun ⟨h1', h2', h3'⟩ =>
                  hm1 ⟨by omega, by omega, h3'⟩
                rw [if_neg hm1, if_neg hm0]
                simp [hs1_mem, hnotW1, hne_s12, hn13, hn13.symm]
              · by_cases hs2 : (gs.g jk).2.1 = s
                · subst s
                  have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ (gs.g jk).2.1 = u) := by
                    intro ⟨_, h2', h3'⟩
                    have hk1_8 : k + 1 < 8 := by omega
                    have : u ∈ gs.W jk.succ := by
                      let jk1 : Fin 8 := ⟨k + 1, hk1_8⟩
                      have hjeq : jk.succ = jk1.castSucc := rfl
                      rw [hjeq]; exact hu_path jk1 (by dsimp [jk1]; omega) (by dsimp [jk1]; omega)
                    exact hnotW2 (h3' ▸ this)
                  have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ (gs.g jk).2.1 = u) := fun ⟨h1', h2', h3'⟩ =>
                    hm1 ⟨by omega, by omega, h3'⟩
                  rw [if_neg hm1, if_neg hm0]
                  simp [hs2_mem, hnotW2, hne_s12.symm, hn23, hn23.symm]
                · by_cases hs3 : s = gateOut (gs.g jk)
                  · subst s
                    have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ gateOut (gs.g jk) = u) := by
                      intro ⟨h1', _, h3'⟩
                      have hua : u ∈ gs.A i.succ := by
                        rw [← hgi, gs.A_step i, step_eq_insert (gs.active i).1 (gs.active i).2.1]; exact Set.mem_insert _ _
                      exact (gs.active jk).2.2 (h3' ▸ gsA_mono gs (show i.succ.val ≤ jk.castSucc.val by simp [jk]; omega) hua)
                    have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ gateOut (gs.g jk) = u) := fun ⟨h1', h2', h3'⟩ =>
                      hm1 ⟨by omega, by omega, h3'⟩
                    rw [if_neg hm1, if_neg hm0]
                    simp [hnotin_jk, hg_mem, hn13, hn13.symm, hn23, hn23.symm]
                  · have heqv : s ∈ gs.W jk.castSucc ↔ s ∈ gs.W jk.succ := by
                      rw [hW_eq]; simp [Ne.symm hs1, Ne.symm hs2, Finset.mem_erase, hs3]
                    by_cases hsu : s = u
                    · subst s; simp [hs1, hs2, hs3, Ne.symm hs3, heqv, heqv_mid]
                    · have hm1 : ¬ (i.val < k + 1 ∧ k + 1 ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                      have hm0 : ¬ (i.val < k ∧ k ≤ j_dup.val ∧ s = u) := fun ⟨_, _, h⟩ => hsu h
                      rw [if_neg hm1, if_neg hm0]
                      simp [hs1, hs2, hs3, Ne.symm hs3, heqv]
      let ws' : Fin (k + 2) → List Nat := fun p => if hp : p.val ≤ k then ws ⟨p.val, by omega⟩ else ws_next
      let steps' : Fin (k + 1) → GateStep := fun p => if hp : p.val < k then steps ⟨p.val, hp⟩ else st_k
      refine ⟨ws', steps', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ws'] using h0'
      · intro t
        by_cases ht : t.val < k
        · have e1 : ws' t.castSucc = ws ⟨t.val, by omega⟩ := dif_pos (by simp; omega)
          have e2 : steps' t = steps ⟨t.val, ht⟩ := dif_pos ht
          rw [e1, e2]; exact hperm' ⟨t.val, ht⟩
        · have htk : t.val = k := by omega
          have e1 : ws' t.castSucc = ws_k := by
            dsimp [ws']; split_ifs
            · exact congrArg ws (Fin.ext (by simp [htk]))
            · simp [Fin.val_castSucc] at *; omega
          have e2 : steps' t = st_k := dif_neg ht
          rw [e1, e2]; exact hperm_ab
      · intro t
        by_cases ht : t.val < k
        · have e1 : ws' t.succ = ws (⟨t.val, ht⟩ : Fin k).succ := by
            dsimp [ws']; split_ifs
            · rfl
            · simp [Fin.val_succ] at *; omega
          have e2 : steps' t = steps ⟨t.val, ht⟩ := dif_pos ht
          rw [e1, e2]; exact hnext' ⟨t.val, ht⟩
        · have htk : t.val = k := by omega
          have e1 : ws' t.succ = ws_next := dif_neg (by simp; omega)
          have e2 : steps' t = st_k := dif_neg ht
          rw [e1, e2, htk]
      · intro t
        by_cases ht : t.val < k
        · dsimp [steps']; rw [dif_pos ht]; exact hne' ⟨t.val, ht⟩
        · dsimp [steps']; rw [dif_neg ht]; exact hne_ab_mask
      · intro t
        by_cases ht : t.val < k
        · dsimp [steps']; rw [dif_pos ht]; exact hdiff' ⟨t.val, ht⟩
        · dsimp [steps']; rw [dif_neg ht]; exact hdiff_k
      · intro t
        by_cases ht : t.val < k
        · dsimp [steps']; rw [dif_pos ht]; exact hnfree' ⟨t.val, ht⟩
        · dsimp [steps']; rw [dif_neg ht]; exact hfree_out
      · have e1 : ws' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = ws_next := dif_neg (by simp)
        rw [e1]; exact ⟨hw_next, hcnt_next⟩
  obtain ⟨ws, steps, h0, hperm, hnext, hne_mask, hdiff, hnfree, hw8, hcnt8⟩ := hbuild 8 (le_refl 8)
  have htgt_cnt : 0 < (ws ⟨8, Nat.lt_succ_self 8⟩).countP (fun w => decide (wireSig w = sigOfMask BoolCheck.posM)) := by
    rw [hcnt8]
    have h8 : (⟨8, by omega⟩ : Fin 9) = ⟨8, Nat.lt_succ_self 8⟩ := rfl
    rw [h8, gs.W_end, htgt]
    simp
  obtain ⟨w, hw8_mem, hpw, _⟩ := pickWire_of_countP htgt_cnt
  have hwt_sig : wireSig w = sigOfMask BoolCheck.posM := of_decide_eq_true hpw
  have hwt_mask : w &&& BoolCheck.FMASK = BoolCheck.TMASK := by
    have h1 : (BoolCheck.posM <<< 6 &&& BoolCheck.FMASK) >>> 6 = BoolCheck.posM := by
      rw [← Nat.or_zero (BoolCheck.posM <<< 6), wire_mask _ 0 posM_le (by omega), shift6_shiftRight]
    have hsig2 : wireSig (BoolCheck.posM <<< 6) = sigOfMask BoolCheck.posM := by
      dsimp [wireSig]; rw [h1]
    have hinj := wireSig_inj (hwt_sig.trans hsig2.symm)
    rw [← Nat.or_zero (BoolCheck.posM <<< 6), wire_mask _ 0 posM_le (by omega)] at hinj
    exact hinj
  exact ⟨rs, cs, hrmem, hcmem, ⟨⟨i.val, by omega, ws, steps, ⟨hrlen, hrb⟩, ⟨hclen, hcb⟩, h0, hperm, hnext, hne_mask, hdiff, hnfree, ⟨w, hw8_mem, hwt_mask⟩⟩⟩⟩

lemma perm_swap2 {α : Type*} (a b x : α) (l : List α) :
    (a :: b :: x :: l).Perm (x :: a :: b :: l) :=
  ((List.Perm.swap b x l).symm.cons a).trans (List.Perm.swap a x (b :: l)).symm

lemma perm_erase_of_cons {x : Nat} {l1 l2 : List Nat} (h : (x :: l1).Perm l2) :
    l1.Perm (l2.erase x) ∧ x ∈ l2 := by
  have hx : x ∈ l2 := (h.mem_iff (a := x)).mp (by simp)
  have h2 : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx
  exact ⟨(List.perm_cons x).mp (h.trans h2), hx⟩

lemma perm_two_nat {a b x y : Nat} {l1 l2 : List Nat}
    (h : (a :: b :: l1).Perm (x :: y :: l2))
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    ∃ rest', l1.Perm (x :: y :: rest') ∧ l2.Perm (a :: b :: rest') := by
  have hx_mem : x ∈ a :: b :: l1 := (h.mem_iff (a := x)).mpr (by simp)
  simp only [List.mem_cons] at hx_mem
  rcases hx_mem with rfl | rfl | hx1
  · exfalso; exact hax rfl
  · exfalso; exact hbx rfl
  · let l1' := l1.erase x
    have hl1 : l1.Perm (x :: l1') := List.perm_cons_erase hx1
    have hp1 : (x :: a :: b :: l1').Perm (x :: y :: l2) := by
      refine List.Perm.trans ?_ h
      exact (perm_swap2 a b x l1').symm.trans ((List.Perm.cons b hl1).cons a).symm
    have hp2 : (a :: b :: l1').Perm (y :: l2) := (List.perm_cons x).mp hp1
    have hy_mem : y ∈ a :: b :: l1' := (hp2.mem_iff (a := y)).mpr (by simp)
    simp only [List.mem_cons] at hy_mem
    rcases hy_mem with rfl | rfl | hy1
    · exfalso; exact hay rfl
    · exfalso; exact hby rfl
    · let rest' := l1'.erase y
      have hl1' : l1'.Perm (y :: rest') := List.perm_cons_erase hy1
      have hr1 : l1.Perm (x :: y :: rest') := hl1.trans (hl1'.cons x)
      have hp3 : (y :: a :: b :: rest').Perm (y :: l2) := by
        refine List.Perm.trans ?_ hp2
        exact (perm_swap2 a b y rest').symm.trans ((List.Perm.cons b hl1').cons a).symm
      have hr2 : (a :: b :: rest').Perm l2 := (List.perm_cons y).mp hp3
      exact ⟨rest', hr1, hr2.symm⟩

lemma perm_one_nat {a b x : Nat} {l1 l2 : List Nat}
    (h : (a :: b :: l1).Perm (x :: l2))
    (hax : a ≠ x) (hbx : b ≠ x) :
    ∃ rest', l1.Perm (x :: rest') ∧ l2.Perm (a :: b :: rest') := by
  have hx_mem : x ∈ a :: b :: l1 := (h.mem_iff (a := x)).mpr (by simp)
  simp only [List.mem_cons] at hx_mem
  rcases hx_mem with rfl | rfl | hx1
  · exfalso; exact hax rfl
  · exfalso; exact hbx rfl
  · let rest' := l1.erase x
    have hl1 : l1.Perm (x :: rest') := List.perm_cons_erase hx1
    have hp1 : (x :: a :: b :: rest').Perm (x :: l2) := by
      refine List.Perm.trans ?_ h
      exact (perm_swap2 a b x rest').symm.trans ((List.Perm.cons b hl1).cons a).symm
    have hr2 : (a :: b :: rest').Perm l2 := (List.perm_cons x).mp hp1
    exact ⟨rest', hl1, hr2.symm⟩

def weightPrefix {rs cs : List Nat} (vt : ValidTrace rs cs) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if hk : k < 8 then weightPrefix vt k * 1024 + stepKey (vt.steps ⟨k, hk⟩)
    else weightPrefix vt k

def seqWeight {rs cs : List Nat} (vt : ValidTrace rs cs) : Nat := weightPrefix vt 8

lemma stepKey_lt_1024 {rs cs : List Nat} (vt : ValidTrace rs cs) (t : Fin 8) :
    stepKey (vt.steps t) < 1024 := by
  have hperm := vt.hperm t
  have ha_in : (vt.steps t).a ∈ vt.ws t.castSucc := hperm.mem_iff.mpr (by simp)
  have hb_in : (vt.steps t).b ∈ vt.ws t.castSucc := hperm.mem_iff.mpr (by simp)
  have ha_lt : ((vt.steps t).a &&& 63) < 16 := by
    have := (vt_wire vt t.castSucc _ ha_in).2.1
    simp only [Fin.val_castSucc] at this; omega
  have hb_lt : ((vt.steps t).b &&& 63) < 16 := by
    have := (vt_wire vt t.castSucc _ hb_in).2.1
    simp only [Fin.val_castSucc] at this; omega
  dsimp [stepKey]
  split_ifs <;> omega

lemma weight_lt_of_prefix {rs cs : List Nat} (vt1 vt2 : ValidTrace rs cs) (t : Fin 8)
    (hagree : ∀ s : Fin 8, s.val < t.val → stepKey (vt2.steps s) = stepKey (vt1.steps s))
    (hstep : stepKey (vt2.steps t) < stepKey (vt1.steps t)) :
    seqWeight vt2 < seqWeight vt1 := by
  have hpre : ∀ k : Nat, k ≤ t.val → weightPrefix vt2 k = weightPrefix vt1 k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk8 : k < 8 := by omega
      dsimp [weightPrefix]
      rw [dif_pos hk8, dif_pos hk8, ih (by omega), hagree ⟨k, hk8⟩ (by simp; omega)]
  have hlt : ∀ k : Nat, t.val < k → k ≤ 8 → weightPrefix vt2 k < weightPrefix vt1 k := by
    intro k htk hk8
    induction k with
    | zero => omega
    | succ k ih =>
      have hk_8 : k < 8 := by omega
      dsimp [weightPrefix]
      rw [dif_pos hk_8, dif_pos hk_8]
      by_cases hkt : k = t.val
      · have heq := hpre k (by omega)
        have hfin : (⟨k, hk_8⟩ : Fin 8) = t := Fin.ext hkt
        rw [heq, hfin]; omega
      · have ih' := ih (by omega) (by omega)
        have hlt2 := stepKey_lt_1024 vt2 ⟨k, hk_8⟩
        omega
  exact hlt 8 t.isLt (le_refl 8)

def swapId (t id : Nat) : Nat :=
  if id = 8 + t then 8 + (t + 1)
  else if id = 8 + (t + 1) then 8 + t
  else id

def swapWire (t w : Nat) : Nat :=
  (w &&& BoolCheck.FMASK) ||| swapId t (w &&& 63)

lemma swapId_lt_16 {t id : Nat} (ht : t + 1 < 8) (hid : id < 16) : swapId t id < 16 := by
  dsimp [swapId]; split_ifs <;> omega

lemma swapId_self_of_lt {t id : Nat} (hid : id < 8 + t) : swapId t id = id := by
  dsimp [swapId]
  rw [if_neg (by omega), if_neg (by omega)]

lemma swapId_t {t : Nat} : swapId t (8 + t) = 8 + (t + 1) := by
  simp [swapId]

lemma swapId_t1 {t : Nat} : swapId t (8 + (t + 1)) = 8 + t := by
  dsimp [swapId]
  rw [if_neg (by omega), if_pos rfl]

lemma swapWire_mask {t w : Nat} (ht : t + 1 < 8)
    (hm : (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25) (hid : (w &&& 63) < 16) :
    (swapWire t w &&& BoolCheck.FMASK) = (w &&& BoolCheck.FMASK) := by
  dsimp [swapWire]
  have h1 := swapId_lt_16 ht hid
  rw [and_FMASK_eq_shift w, wire_mask _ _ hm (by omega), ← and_FMASK_eq_shift w]

lemma swapWire_id {t w : Nat} (ht : t + 1 < 8)
    (hm : (w &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25) (hid : (w &&& 63) < 16) :
    (swapWire t w &&& 63) = swapId t (w &&& 63) := by
  dsimp [swapWire]
  have h1 := swapId_lt_16 ht hid
  rw [and_FMASK_eq_shift w, wire_id _ _ (by omega)]

lemma swapWire_self_of_lt {t w : Nat}
    (hw : w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63))) (hid : (w &&& 63) < 8 + t) :
    swapWire t w = w := by
  dsimp [swapWire]
  rw [swapId_self_of_lt hid]
  exact hw.symm

lemma swapWire_mk_t {t m : Nat} (ht : t + 1 < 8) (hm : m ≤ BoolCheck.full25) :
    swapWire t ((m <<< 6) ||| (8 + t)) = (m <<< 6) ||| (8 + (t + 1)) := by
  dsimp [swapWire]
  rw [wire_mask m (8 + t) hm (by omega), wire_id m (8 + t) (by omega), swapId_t]

lemma swapWire_mk_t1 {t m : Nat} (ht : t + 1 < 8) (hm : m ≤ BoolCheck.full25) :
    swapWire t ((m <<< 6) ||| (8 + (t + 1))) = (m <<< 6) ||| (8 + t) := by
  dsimp [swapWire]
  rw [wire_mask m (8 + (t + 1)) hm (by omega), wire_id m (8 + (t + 1)) (by omega), swapId_t1]

lemma stepOut_swap {t a b : Nat} {op : Bool} {r1 r2 : List Nat} (ht : t + 1 < 8)
    (ha_m : (a &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25) (ha_id : (a &&& 63) < 16)
    (hb_m : (b &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25) (hb_id : (b &&& 63) < 16) :
    stepOut ⟨swapWire t a, swapWire t b, op, r1⟩ = stepOut ⟨a, b, op, r2⟩ := by
  dsimp [stepOut]
  rw [swapWire_mask ht ha_m ha_id, swapWire_mask ht hb_m hb_id]

def NoBackward {rs cs : List Nat} (vt : ValidTrace rs cs) : Prop :=
  ∀ t : Fin 8, ∀ ht : t.val + 1 < 8,
    let t1 : Fin 8 := ⟨t.val + 1, ht⟩
    (vt.steps t1).a &&& 63 = 8 + t.val ∨
    (vt.steps t1).b &&& 63 = 8 + t.val ∨
    stepKey (vt.steps t) < stepKey (vt.steps t1)

lemma swapAdj {rs cs : List Nat} (vt : ValidTrace rs cs) (t : Fin 8) (ht : t.val + 1 < 8)
    (hna : (vt.steps ⟨t.val + 1, ht⟩).a &&& 63 ≠ 8 + t.val)
    (hnb : (vt.steps ⟨t.val + 1, ht⟩).b &&& 63 ≠ 8 + t.val)
    (hkey : stepKey (vt.steps ⟨t.val + 1, ht⟩) ≤ stepKey (vt.steps t)) :
    ∃ vt' : ValidTrace rs cs, seqWeight vt' < seqWeight vt := by
  let t1 : Fin 8 := ⟨t.val + 1, ht⟩
  let st0 := vt.steps t
  let st1 := vt.steps t1
  have ha0_in : st0.a ∈ vt.ws t.castSucc := (vt.hperm t).mem_iff.mpr (by simp [st0])
  have hb0_in : st0.b ∈ vt.ws t.castSucc := (vt.hperm t).mem_iff.mpr (by simp [st0])
  have ha0_p := vt_wire vt t.castSucc _ ha0_in
  have hb0_p := vt_wire vt t.castSucc _ hb0_in
  have ha0_lt : (st0.a &&& 63) < 8 + t.val := by
    dsimp [st0]; simpa [Fin.val_castSucc] using ha0_p.2.1
  have hb0_lt : (st0.b &&& 63) < 8 + t.val := by
    dsimp [st0]; simpa [Fin.val_castSucc] using hb0_p.2.1
  have ha1_in : st1.a ∈ vt.ws t1.castSucc := (vt.hperm t1).mem_iff.mpr (by simp [st1])
  have hb1_in : st1.b ∈ vt.ws t1.castSucc := (vt.hperm t1).mem_iff.mpr (by simp [st1])
  have ha1_p := vt_wire vt t1.castSucc _ ha1_in
  have hb1_p := vt_wire vt t1.castSucc _ hb1_in
  have ha1_lt : (st1.a &&& 63) < 8 + t.val := by
    have hlt : (st1.a &&& 63) < 8 + (t.val + 1) := by
      dsimp [st1]; simpa [Fin.val_castSucc, t1] using ha1_p.2.1
    dsimp [st1, t1] at hna hlt ⊢; omega
  have hb1_lt : (st1.b &&& 63) < 8 + t.val := by
    have hlt : (st1.b &&& 63) < 8 + (t.val + 1) := by
      dsimp [st1]; simpa [Fin.val_castSucc, t1] using hb1_p.2.1
    dsimp [st1, t1] at hnb hlt ⊢; omega
  have hst_key_lt : stepKey st1 < stepKey st0 := by
    by_contra hge
    have heq : stepKey st1 = stepKey st0 := by
      dsimp [st0, st1, t1] at hge
      change stepKey (vt.steps ⟨t.val + 1, ht⟩) = stepKey (vt.steps t)
      omega
    have hne0 := vt_hne_id vt t
    have hne1 := vt_hne_id vt t1
    dsimp [stepKey] at heq
    have hmin_eq : (st1.a &&& 63 = st0.a &&& 63 ∧ st1.b &&& 63 = st0.b &&& 63) ∨
        (st1.a &&& 63 = st0.b &&& 63 ∧ st1.b &&& 63 = st0.a &&& 63) := by
      split_ifs at heq <;> omega
    have hmem_rest : ∀ w ∈ vt.ws t1.castSucc, (w &&& 63) < 8 + t.val → w ∈ st0.rest := by
      intro w hw hwlt
      have hsucc : t1.castSucc = t.succ := Fin.ext (by simp [t1])
      rw [hsucc, vt.hnext t] at hw
      obtain ⟨_, hso⟩ := stepOut_mk (op := st0.op) ha0_p.1 hb0_p.1
      have hso' : stepOut st0 = _ := hso
      have hnw_id : (stepOut (vt.steps t) ||| (8 + t.val)) &&& 63 = 8 + t.val := by
        dsimp [st0] at hso'; rw [hso', wire_id _ _ (by omega)]
      split_ifs at hw <;> simp only [List.mem_cons] at hw
      · rcases hw with hw1 | hw1 | hr
        · rw [hw1, hnw_id] at hwlt; omega
        · rw [hw1, hnw_id] at hwlt; omega
        · exact hr
      · rcases hw with hw1 | hr
        · rw [hw1, hnw_id] at hwlt; omega
        · exact hr
    by_cases hda : (st0.a &&& 63) ≠ 8 + vt.dupStep
    · have hle1 := (vt_cnt vt t.castSucc (st0.a &&& 63)).1 hda
      have hpeq := (vt.hperm t).countP_eq (p := fun w => decide ((w &&& 63) = (st0.a &&& 63)))
      dsimp [st0] at hpeq hle1 ⊢
      rw [List.countP_cons, List.countP_cons, decide_eq_true rfl, decide_eq_false hne0.symm] at hpeq
      have hzero_rest : st0.rest.countP (fun w => decide ((w &&& 63) = (st0.a &&& 63))) = 0 := by
        dsimp [st0]; simp only [Bool.false_eq_true, ite_true, ite_false] at hpeq; omega
      have hrest_no : ∀ w ∈ st0.rest, (w &&& 63) ≠ (st0.a &&& 63) := by
        intro w hw heqw
        have hpos : 0 < st0.rest.countP (fun w => decide ((w &&& 63) = (st0.a &&& 63))) :=
          List.countP_pos_iff.mpr ⟨w, hw, decide_eq_true heqw⟩
        omega
      rcases hmin_eq with ⟨ha_eq, _⟩ | ⟨_, hb_eq⟩
      · exact hrest_no st1.a (hmem_rest st1.a ha1_in ha1_lt) ha_eq
      · exact hrest_no st1.b (hmem_rest st1.b hb1_in hb1_lt) hb_eq
    · have hdb : (st0.b &&& 63) ≠ 8 + vt.dupStep := by
        dsimp [st0] at hda ⊢; intro h; apply hne0; omega
      have hle1 := (vt_cnt vt t.castSucc (st0.b &&& 63)).1 hdb
      have hpeq := (vt.hperm t).countP_eq (p := fun w => decide ((w &&& 63) = (st0.b &&& 63)))
      dsimp [st0] at hpeq hle1 ⊢
      rw [List.countP_cons, List.countP_cons, decide_eq_true rfl, decide_eq_false hne0] at hpeq
      have hzero_rest : st0.rest.countP (fun w => decide ((w &&& 63) = (st0.b &&& 63))) = 0 := by
        dsimp [st0]; simp only [Bool.false_eq_true, ite_true, ite_false] at hpeq; omega
      have hrest_no : ∀ w ∈ st0.rest, (w &&& 63) ≠ (st0.b &&& 63) := by
        intro w hw heqw
        have hpos : 0 < st0.rest.countP (fun w => decide ((w &&& 63) = (st0.b &&& 63))) :=
          List.countP_pos_iff.mpr ⟨w, hw, decide_eq_true heqw⟩
        omega
      rcases hmin_eq with ⟨_, hb_eq⟩ | ⟨ha_eq, _⟩
      · exact hrest_no st1.b (hmem_rest st1.b hb1_in hb1_lt) hb_eq
      · exact hrest_no st1.a (hmem_rest st1.a ha1_in ha1_lt) ha_eq
  let nw0 := stepOut st0 ||| (8 + t.val)
  let nw1 := stepOut st1 ||| (8 + (t.val + 1))
  let nw0' := stepOut st0 ||| (8 + (t.val + 1))
  let nw1' := stepOut st1 ||| (8 + t.val)
  obtain ⟨hm0, hso0⟩ := stepOut_mk (op := st0.op) ha0_p.1 hb0_p.1
  obtain ⟨hm1, hso1⟩ := stepOut_mk (op := st1.op) ha1_p.1 hb1_p.1
  have hso0' : stepOut st0 = _ := hso0
  have hso1' : stepOut st1 = _ := hso1
  have hnw0_id : nw0 &&& 63 = 8 + t.val := by dsimp [nw0]; rw [hso0', wire_id _ _ (by omega)]
  have hnw1_id : nw1 &&& 63 = 8 + (t.val + 1) := by dsimp [nw1]; rw [hso1', wire_id _ _ (by omega)]
  have hnw0_swap : swapWire t.val nw0 = nw0' := by
    dsimp [nw0, nw0']; rw [hso0']; exact swapWire_mk_t ht hm0
  have hnw1_swap : swapWire t.val nw1 = nw1' := by
    dsimp [nw1, nw1']; rw [hso1']; exact swapWire_mk_t1 ht hm1
  have hsucc : t1.castSucc = t.succ := Fin.ext (by simp [t1])
  have ha1_ne0 : st1.a ≠ nw0 := fun h => hna (by rw [h, hnw0_id])
  have hb1_ne0 : st1.b ≠ nw0 := fun h => hnb (by rw [h, hnw0_id])
  have hperm_t1 : (st1.a :: st1.b :: st1.rest).Perm
      (if t.val = vt.dupStep then nw0 :: nw0 :: st0.rest else nw0 :: st0.rest) := by
    refine (vt.hperm t1).symm.trans ?_
    rw [hsucc, vt.hnext t]
  have hex_rest' : ∃ rest',
      st0.rest.Perm (st1.a :: st1.b :: rest') ∧
      st1.rest.Perm (if t.val = vt.dupStep then nw0 :: nw0 :: rest' else nw0 :: rest') := by
    by_cases htd : t.val = vt.dupStep
    · rw [if_pos htd] at hperm_t1
      obtain ⟨rest', hr1, hr0⟩ := perm_two_nat hperm_t1 ha1_ne0 ha1_ne0 hb1_ne0 hb1_ne0
      exact ⟨rest', hr0, by rw [if_pos htd]; exact hr1⟩
    · rw [if_neg htd] at hperm_t1
      obtain ⟨rest', hr1, hr0⟩ := perm_one_nat hperm_t1 ha1_ne0 hb1_ne0
      exact ⟨rest', hr0, by rw [if_neg htd]; exact hr1⟩
  obtain ⟨rest', hperm_r0, hperm_r1⟩ := hex_rest'
  let dupStep' :=
    if vt.dupStep = t.val then t.val + 1
    else if vt.dupStep = t.val + 1 then t.val
    else vt.dupStep
  have hdup' : dupStep' ≤ 5 := by
    dsimp [dupStep']
    split_ifs with h1 h2
    · have hlen := vt_len vt t1.castSucc
      simp only [Fin.val_castSucc] at hlen
      dsimp [t1] at hlen
      rw [if_neg (by omega)] at hlen
      have hp_eq := (vt.hperm t1).length_eq
      dsimp [t1] at hp_eq
      have hr1_eq := hperm_r1.length_eq
      dsimp [st1, t1] at hr1_eq
      rw [if_pos h1.symm] at hr1_eq
      simp only [List.length_cons] at hp_eq hr1_eq
      omega
    · have := vt.hdup; omega
    · exact vt.hdup
  have hrest'_lt : ∀ w ∈ rest', w ∈ vt.ws t.castSucc ∧ (w &&& 63) < 8 + t.val ∧
      w = ((w &&& BoolCheck.FMASK) ||| (w &&& 63)) := by
    intro w hw
    have hw_r0 : w ∈ st0.rest := (hperm_r0.mem_iff (a := w)).mpr (by simp [hw])
    have hw_ws : w ∈ vt.ws t.castSucc := ((vt.hperm t).mem_iff (a := w)).mpr (by dsimp [st0] at hw_r0; simp [hw_r0])
    have hp := vt_wire vt t.castSucc w hw_ws
    exact ⟨hw_ws, by simp only [Fin.val_castSucc] at hp; exact hp.2.1, hp.2.2⟩
  have hrest'_swap : rest'.map (swapWire t.val) = rest' := by
    have hmap_id : ∀ l : List Nat, (∀ w ∈ l, swapWire t.val w = w) → l.map (swapWire t.val) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons, hl x (by simp), ih (fun y hy => hl y (by simp [hy]))]
    exact hmap_id rest' (fun w hw => swapWire_self_of_lt (hrest'_lt w hw).2.2 (hrest'_lt w hw).2.1)
  let st0' : GateStep := ⟨st1.a, st1.b, st1.op, st0.a :: st0.b :: rest'⟩
  let st1' : GateStep := ⟨st0.a, st0.b, st0.op, if t.val = dupStep' then nw1' :: nw1' :: rest' else nw1' :: rest'⟩
  have hst0'_out : stepOut st0' = stepOut st1 := rfl
  have hst1'_out : stepOut st1' = stepOut st0 := rfl
  have hstep_swap : ∀ s : Fin 8, t.val + 1 < s.val →
      let st := vt.steps s
      ((st.a &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (st.a &&& 63) < 16) ∧
      ((st.b &&& BoolCheck.FMASK) >>> 6 ≤ BoolCheck.full25 ∧ (st.b &&& 63) < 16) := by
    intro s hs
    have ha := ((vt.hperm s).mem_iff (a := (vt.steps s).a)).mpr (by simp)
    have hb := ((vt.hperm s).mem_iff (a := (vt.steps s).b)).mpr (by simp)
    have pa := vt_wire vt s.castSucc _ ha
    have pb := vt_wire vt s.castSucc _ hb
    exact ⟨⟨pa.1, by simp [Fin.val_castSucc] at pa; omega⟩,
           ⟨pb.1, by simp [Fin.val_castSucc] at pb; omega⟩⟩
  let steps' : Fin 8 → GateStep := fun s =>
    if s.val = t.val then st0'
    else if s.val = t.val + 1 then st1'
    else if t.val + 1 < s.val then
      ⟨swapWire t.val (vt.steps s).a, swapWire t.val (vt.steps s).b, (vt.steps s).op, (vt.steps s).rest.map (swapWire t.val)⟩
    else vt.steps s
  let ws_t1' :=
    if t.val = dupStep' then nw1' :: nw1' :: st0'.rest else nw1' :: st0'.rest
  let ws_t2' :=
    if t.val + 1 = dupStep' then nw0' :: nw0' :: st1'.rest else nw0' :: st1'.rest
  let ws' : Fin 9 → List Nat := fun k =>
    if k.val ≤ t.val then vt.ws k
    else if k.val = t.val + 1 then ws_t1'
    else if k.val = t.val + 2 then ws_t2'
    else (vt.ws k).map (swapWire t.val)
  have ht2_perm : ws_t2'.Perm ((vt.ws t1.succ).map (swapWire t.val)) := by
    dsimp [ws_t2', st1']
    rw [vt.hnext t1]
    simp only [t1]
    have hmap_r1 : (st1.rest.map (swapWire t.val)).Perm
        (if t.val = vt.dupStep then nw0' :: nw0' :: rest' else nw0' :: rest') := by
      have hm := hperm_r1.map (swapWire t.val)
      split_ifs at hm ⊢ <;> simpa [List.map_cons, hnw0_swap, hrest'_swap] using hm
    by_cases hc0 : t.val = vt.dupStep
    · have hne1 : t.val + 1 ≠ vt.dupStep := by omega
      have hc0' : t.val ≠ dupStep' := by dsimp [dupStep']; rw [if_pos hc0.symm]; omega
      have hc1' : t.val + 1 = dupStep' := by dsimp [dupStep']; rw [if_pos hc0.symm]
      rw [if_pos hc0] at hmap_r1
      rw [if_pos hc1', if_neg hc0', if_neg hne1]
      dsimp [nw1', st1, t1] at hnw1_swap hmap_r1 ⊢
      rw [List.map_cons, hnw1_swap]
      exact (perm_swap2 nw0' nw0' _ rest').trans (hmap_r1.symm.cons _)
    · by_cases hc1 : t.val + 1 = vt.dupStep
      · have hc0' : t.val = dupStep' := by dsimp [dupStep']; rw [if_neg (Ne.symm hc0), if_pos hc1.symm]
        have hc1' : t.val + 1 ≠ dupStep' := by omega
        rw [if_neg hc0] at hmap_r1
        rw [if_neg hc1', if_pos hc0', if_pos hc1]
        dsimp [nw1', st1, t1] at hnw1_swap hmap_r1 ⊢
        rw [List.map_cons, List.map_cons, hnw1_swap]
        exact (perm_swap2 nw1' nw1' nw0' rest').symm.trans ((hmap_r1.symm.cons _).cons _)
      · have hc0' : t.val ≠ dupStep' := by dsimp [dupStep']; rw [if_neg (Ne.symm hc0), if_neg (Ne.symm hc1)]; exact hc0
        have hc1' : t.val + 1 ≠ dupStep' := by dsimp [dupStep']; rw [if_neg (Ne.symm hc0), if_neg (Ne.symm hc1)]; exact hc1
        rw [if_neg hc0] at hmap_r1
        rw [if_neg hc1', if_neg hc0', if_neg hc1]
        dsimp [nw1', st1, t1] at hnw1_swap hmap_r1 ⊢
        rw [List.map_cons, hnw1_swap]
        exact (List.Perm.swap _ nw0' rest').trans (hmap_r1.symm.cons _)
  refine ⟨⟨dupStep', hdup', ws', steps', vt.hrs, vt.hcs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [ws'] using vt.h0
  · intro s
    by_cases hs_lt : s.val < t.val
    · have e1 : ws' s.castSucc = vt.ws s.castSucc := by
        dsimp [ws']; rw [if_pos (by simp [Fin.val_castSucc]; omega)]
      have e2 : steps' s = vt.steps s := by
        dsimp [steps']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e1, e2]; exact vt.hperm s
    · by_cases hs0 : s.val = t.val
      · have e1 : ws' s.castSucc = vt.ws s.castSucc := by
          dsimp [ws']; rw [if_pos (by simp [Fin.val_castSucc, hs0])]
        have e2 : steps' s = st0' := by dsimp [steps']; rw [if_pos hs0]
        rw [e1, e2, show s = t from Fin.ext hs0]
        dsimp [st0']
        have hp1 : (st0.a :: st0.b :: st1.a :: st1.b :: rest').Perm (st1.a :: st1.b :: st0.a :: st0.b :: rest') :=
          (perm_swap2 st0.a st0.b st1.a (st1.b :: rest')).trans
            ((perm_swap2 st0.a st0.b st1.b rest').cons st1.a)
        exact (vt.hperm t).trans (((hperm_r0.cons st0.b).cons st0.a).trans hp1)
      · by_cases hs1 : s.val = t.val + 1
        · have e1 : ws' s.castSucc = ws_t1' := by
            dsimp [ws']; rw [if_neg (by simp [Fin.val_castSucc]; omega), if_pos (by simp [Fin.val_castSucc, hs1])]
          have e2 : steps' s = st1' := by
            dsimp [steps']; rw [if_neg (by omega), if_pos hs1]
          rw [e1, e2]
          dsimp [ws_t1', st0', st1']
          split_ifs
          · have h1 := perm_swap2 nw1' nw1' st0.a (st0.b :: rest')
            have h2 := (perm_swap2 nw1' nw1' st0.b rest').cons st0.a
            exact h1.trans h2
          · exact (perm_swap2 st0.a st0.b nw1' rest').symm
        · have hs_gt : t.val + 1 < s.val := by omega
          have e2 : steps' s = ⟨swapWire t.val (vt.steps s).a, swapWire t.val (vt.steps s).b,
              (vt.steps s).op, (vt.steps s).rest.map (swapWire t.val)⟩ := by
            dsimp [steps']; rw [if_neg (by omega), if_neg (by omega), if_pos hs_gt]
          rw [e2]
          by_cases hs2 : s.val = t.val + 2
          · have e1 : ws' s.castSucc = ws_t2' := by
              have hscv : s.castSucc.val = s.val := rfl
              dsimp [ws']
              simp only [hscv, if_neg (show ¬ (s.val ≤ t.val) by omega),
                if_neg (show s.val ≠ t.val + 1 by omega), if_pos hs2]
            rw [e1]
            have hsc : s.castSucc = t1.succ := Fin.ext (by simp [t1, hs2])
            rw [← hsc] at ht2_perm
            exact ht2_perm.trans (by simpa [List.map_cons] using (vt.hperm s).map (swapWire t.val))
          · have e1 : ws' s.castSucc = (vt.ws s.castSucc).map (swapWire t.val) := by
              have hscv : s.castSucc.val = s.val := rfl
              dsimp [ws']
              simp only [hscv, if_neg (show ¬ (s.val ≤ t.val) by omega),
                if_neg (show s.val ≠ t.val + 1 by omega), if_neg hs2]
            rw [e1]
            simpa [List.map_cons] using (vt.hperm s).map (swapWire t.val)
  · intro s
    by_cases hs_lt : s.val + 1 ≤ t.val
    · have e1 : ws' s.succ = vt.ws s.succ := by
        dsimp [ws']; rw [if_pos (by simp [Fin.val_succ]; exact hs_lt)]
      have e2 : steps' s = vt.steps s := by
        dsimp [steps']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hd1 : s.val = dupStep' ↔ s.val = vt.dupStep := by
        dsimp [dupStep']; split_ifs <;> omega
      rw [e1, e2, vt.hnext s]
      by_cases hds : s.val = vt.dupStep
      · have hds' := hd1.mpr hds
        rw [if_pos hds, if_pos hds']
      · have hds' : s.val ≠ dupStep' := fun h => hds (hd1.mp h)
        rw [if_neg hds, if_neg hds']
    · by_cases hs0 : s.val = t.val
      · have e1 : ws' s.succ = ws_t1' := by
          dsimp [ws']; rw [if_neg (by simp [Fin.val_succ, hs0]), if_pos (by simp [Fin.val_succ, hs0])]
        have e2 : steps' s = st0' := by dsimp [steps']; rw [if_pos hs0]
        rw [e1, e2, hs0]; dsimp [ws_t1', st0', nw1']; rw [hst0'_out]
      · by_cases hs1 : s.val = t.val + 1
        · have e1 : ws' s.succ = ws_t2' := by
            dsimp [ws']; rw [if_neg (by simp [Fin.val_succ, hs1]), if_neg (by simp [Fin.val_succ, hs1]), if_pos (by simp [Fin.val_succ, hs1])]
          have e2 : steps' s = st1' := by
            dsimp [steps']; rw [if_neg (by omega), if_pos hs1]
          rw [e1, e2, hs1]; dsimp [ws_t2', nw0']; rw [hst1'_out]
        · have hs_gt : t.val + 1 < s.val := by omega
          have e1 : ws' s.succ = (vt.ws s.succ).map (swapWire t.val) := by
            dsimp [ws']; rw [if_neg (by simp [Fin.val_succ]; omega), if_neg (by simp [Fin.val_succ]; omega), if_neg (by simp [Fin.val_succ]; omega)]
          have e2 : steps' s = ⟨swapWire t.val (vt.steps s).a, swapWire t.val (vt.steps s).b,
              (vt.steps s).op, (vt.steps s).rest.map (swapWire t.val)⟩ := by
            dsimp [steps']; rw [if_neg (by omega), if_neg (by omega), if_pos hs_gt]
          have hd1 : s.val = dupStep' ↔ s.val = vt.dupStep := by
            dsimp [dupStep']; split_ifs <;> omega
          have hps := hstep_swap s hs_gt
          have houts : stepOut (steps' s) = stepOut (vt.steps s) := by
            rw [e2]; exact stepOut_swap ht hps.1.1 hps.1.2 hps.2.1 hps.2.2
          have ha_in := ((vt.hperm s).mem_iff (a := (vt.steps s).a)).mpr (by simp)
          have hb_in := ((vt.hperm s).mem_iff (a := (vt.steps s).b)).mpr (by simp)
          obtain ⟨hm_s, hso_s⟩ := stepOut_mk (op := (vt.steps s).op)
            (vt_wire vt s.castSucc _ ha_in).1 (vt_wire vt s.castSucc _ hb_in).1
          have hso_s' : stepOut (vt.steps s) = _ :=
            (rfl : stepOut (vt.steps s) = stepOut ⟨(vt.steps s).a, (vt.steps s).b, (vt.steps s).op, []⟩).trans hso_s
          have hnw_sw : swapWire t.val (stepOut (vt.steps s) ||| (8 + s.val)) =
              (stepOut (vt.steps s) ||| (8 + s.val)) := by
            have hid_lt : ((stepOut (vt.steps s) ||| (8 + s.val)) &&& 63) = 8 + s.val := by
              rw [hso_s', wire_id _ _ (by omega)]
            have hm_le : (((stepOut (vt.steps s) ||| (8 + s.val)) &&& BoolCheck.FMASK) >>> 6) ≤ BoolCheck.full25 := by
              rw [hso_s', wire_mask _ _ hm_s (by omega), shift6_shiftRight]; exact hm_s
            have hw_eq : (stepOut (vt.steps s) ||| (8 + s.val)) =
                (((stepOut (vt.steps s) ||| (8 + s.val)) &&& BoolCheck.FMASK) |||
                 ((stepOut (vt.steps s) ||| (8 + s.val)) &&& 63)) := by
              rw [hso_s', wire_mask _ _ hm_s (by omega), wire_id _ _ (by omega)]
            have hid_s : swapId t.val ((stepOut (vt.steps s) ||| (8 + s.val)) &&& 63) =
                (stepOut (vt.steps s) ||| (8 + s.val)) &&& 63 := by
              rw [hid_lt]
              dsimp [swapId]
              rw [if_neg (by omega), if_neg (by omega)]
            dsimp [swapWire]
            rw [hid_s]
            exact hw_eq.symm
          rw [e1, vt.hnext s, houts]
          rw [e2]; dsimp
          by_cases hds : s.val = vt.dupStep
          · have hds' : s.val = dupStep' := hd1.mpr hds
            rw [if_pos hds, if_pos hds', List.map_cons, List.map_cons, hnw_sw]
          · have hds' : s.val ≠ dupStep' := fun h => hds (hd1.mp h)
            rw [if_neg hds, if_neg hds', List.map_cons, hnw_sw]
  · intro s
    dsimp [steps']
    split_ifs with h0 h1 hgt
    · exact vt.hne_mask t1
    · exact vt.hne_mask t
    · have hps := hstep_swap s hgt
      rw [swapWire_mask ht hps.1.1 hps.1.2, swapWire_mask ht hps.2.1 hps.2.2]
      exact vt.hne_mask s
    · exact vt.hne_mask s
  · intro s
    dsimp [steps']
    split_ifs with h0 h1 hgt
    · exact vt.hdiff t1
    · exact vt.hdiff t
    · have hps := hstep_swap s hgt
      have hso : stepOut ⟨swapWire t.val (vt.steps s).a, swapWire t.val (vt.steps s).b, (vt.steps s).op,
          (vt.steps s).rest.map (swapWire t.val)⟩ = stepOut (vt.steps s) :=
        stepOut_swap ht hps.1.1 hps.1.2 hps.2.1 hps.2.2
      dsimp; rw [hso, swapWire_mask ht hps.1.1 hps.1.2, swapWire_mask ht hps.2.1 hps.2.2]
      exact vt.hdiff s
    · exact vt.hdiff s
  · intro s
    dsimp [steps']
    split_ifs with h0 h1 hgt
    · exact vt.hnfree t1
    · exact vt.hnfree t
    · have hps := hstep_swap s hgt
      have hso : stepOut ⟨swapWire t.val (vt.steps s).a, swapWire t.val (vt.steps s).b, (vt.steps s).op,
          (vt.steps s).rest.map (swapWire t.val)⟩ = stepOut (vt.steps s) :=
        stepOut_swap ht hps.1.1 hps.1.2 hps.2.1 hps.2.2
      rw [hso]; exact vt.hnfree s
    · exact vt.hnfree s
  · obtain ⟨w, hw, hwm⟩ := vt.htgt
    have e8 : ws' ⟨8, Nat.lt_succ_self 8⟩ =
        if t.val = 6 then ws_t2' else (vt.ws ⟨8, Nat.lt_succ_self 8⟩).map (swapWire t.val) := by
      dsimp [ws']
      by_cases h6 : t.val = 6
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos h6]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h6]
    have hwp := vt_wire vt ⟨8, Nat.lt_succ_self 8⟩ w hw
    have hwid : (w &&& 63) < 16 := by simpa using hwp.2.1
    have hsw_m : (swapWire t.val w &&& BoolCheck.FMASK) = BoolCheck.TMASK := by
      rw [swapWire_mask ht hwp.1 hwid, hwm]
    by_cases h6 : t.val = 6
    · have ht1_s : t1.succ = ⟨8, Nat.lt_succ_self 8⟩ := Fin.ext (by simp [t1, h6])
      rw [← ht1_s] at hw
      have hmem : swapWire t.val w ∈ ws_t2' :=
        ht2_perm.mem_iff.mpr (List.mem_map_of_mem (f := swapWire t.val) hw)
      rw [e8, if_pos h6]
      exact ⟨swapWire t.val w, hmem, hsw_m⟩
    · rw [e8, if_neg h6]
      exact ⟨swapWire t.val w, List.mem_map_of_mem (f := swapWire t.val) hw, hsw_m⟩
  · refine weight_lt_of_prefix vt _ t ?_ ?_
    · intro s hs
      have hs0 : s.val ≠ t.val := by omega
      have hs1 : s.val ≠ t.val + 1 := by omega
      have hsgt : ¬ (t.val + 1 < s.val) := by omega
      have es : steps' s = vt.steps s := by
        dsimp [steps']; rw [if_neg hs0, if_neg hs1, if_neg hsgt]
      exact congrArg stepKey es
    · have e0 : steps' t = st0' := by dsimp [steps']; rw [if_pos rfl]
      dsimp; rw [e0]; exact hst_key_lt

lemma exists_min_validTrace {rs cs : List Nat} (hv : Nonempty (ValidTrace rs cs)) :
    ∃ vt : ValidTrace rs cs, NoBackward vt := by
  have hmain : ∀ w : Nat, ∀ vt : ValidTrace rs cs, seqWeight vt = w →
      ∃ vt' : ValidTrace rs cs, NoBackward vt' := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro vt hw
      by_cases hnb : NoBackward vt
      · exact ⟨vt, hnb⟩
      · simp only [NoBackward, not_forall, not_or, not_lt] at hnb
        obtain ⟨t, ht, hna, hnb', hle⟩ := hnb
        obtain ⟨vt', hlt⟩ := swapAdj vt t ht hna hnb' hle
        exact ih (seqWeight vt') (hw ▸ hlt) vt' rfl
  obtain ⟨vt⟩ := hv
  exact hmain (seqWeight vt) vt rfl

def pairKey (a b : Nat) : Nat :=
  let ida := a &&& 63
  let idb := b &&& 63
  let mn := if ida ≤ idb then ida else idb
  let mx := if ida ≤ idb then idb else ida
  mn * 32 + mx

def pairCond (top : Bool) (lastId lastKey a b : Nat) : Bool :=
  let ida := a &&& 63
  let idb := b &&& 63
  !Nat.beq ida idb &&
  !(top && ((ida < 4 && idb < 4) || (ida >= 4 && idb >= 4))) &&
  !(ida != lastId && idb != lastId && pairKey a b <= lastKey)

lemma pairKey_symm (a b : Nat) : pairKey a b = pairKey b a := by
  dsimp [pairKey]
  split_ifs <;> omega

lemma pairCond_symm (top : Bool) (lastId lastKey a b : Nat) :
    pairCond top lastId lastKey a b = pairCond top lastId lastKey b a := by
  dsimp [pairCond]
  rw [pairKey_symm a b]
  have h1 : Nat.beq (a &&& 63) (b &&& 63) = Nat.beq (b &&& 63) (a &&& 63) :=
    Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, Nat.beq_eq, eq_comm])
  have h2 : ((decide (a &&& 63 < 4) && decide (b &&& 63 < 4)) ||
        (decide (a &&& 63 ≥ 4) && decide (b &&& 63 ≥ 4))) =
      ((decide (b &&& 63 < 4) && decide (a &&& 63 < 4)) ||
        (decide (b &&& 63 ≥ 4) && decide (a &&& 63 ≥ 4))) := by
    by_cases ha4 : a &&& 63 < 4 <;> by_cases hb4 : b &&& 63 < 4
    · rw [decide_eq_true ha4, decide_eq_true hb4, decide_eq_false (by omega : ¬ (a &&& 63 ≥ 4)),
          decide_eq_false (by omega : ¬ (b &&& 63 ≥ 4))]
    · rw [decide_eq_true ha4, decide_eq_false hb4, decide_eq_false (by omega : ¬ (a &&& 63 ≥ 4)),
          decide_eq_true (by omega : b &&& 63 ≥ 4)]
      rfl
    · rw [decide_eq_false ha4, decide_eq_true hb4, decide_eq_true (by omega : a &&& 63 ≥ 4),
          decide_eq_false (by omega : ¬ (b &&& 63 ≥ 4))]
      rfl
    · rw [decide_eq_false ha4, decide_eq_false hb4, decide_eq_true (by omega : a &&& 63 ≥ 4),
          decide_eq_true (by omega : b &&& 63 ≥ 4)]
  have h3 : ((a &&& 63 != lastId && b &&& 63 != lastId && pairKey b a ≤ lastKey)) =
      ((b &&& 63 != lastId && a &&& 63 != lastId && pairKey b a ≤ lastKey)) := by
    rw [Bool.and_comm (a &&& 63 != lastId) (b &&& 63 != lastId)]
  rw [h1, h2, h3]

lemma loopI_true {F : Nat → Nat → Nat → List Nat → Bool}
    (top : Bool) (lastId lastKey a : Nat) (rest : List Nat) :
    ∀ xs p1 p2 b, b ∈ xs →
      (p1.reverse ++ p2.reverse ++ xs).Perm (b :: rest) →
      pairCond top lastId lastKey a b = true →
      (∀ r', r'.Perm rest → F (pairKey a b) a b r' = true) →
      BoolCheck.loopI F top lastId lastKey a p1 p2 xs = true
  | [], _, _, _, hb, _, _, _ => by simp at hb
  | x :: xs', p1, p2, b, hb, hp, hc, hf => by
    dsimp [BoolCheck.loopI]
    simp only [Bool.or_eq_true]
    by_cases hbx : x = b
    · left
      subst hbx
      have hc' := hc
      dsimp [pairCond] at hc'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
      have h1 := hc'.1.1
      have h2 := hc'.1.2
      have h3 : (((a &&& 63) != lastId && (x &&& 63) != lastId && pairKey a x ≤ lastKey)) = false := hc'.2
      have h3' : ¬ (((a &&& 63) != lastId && (x &&& 63) != lastId &&
          (if (a &&& 63) ≤ (x &&& 63) then a &&& 63 else x &&& 63) * 32 +
          (if (a &&& 63) ≤ (x &&& 63) then x &&& 63 else a &&& 63) ≤ lastKey)) = true := by
        change ¬ (((a &&& 63) != lastId && (x &&& 63) != lastId && pairKey a x ≤ lastKey)) = true
        rw [h3]; decide
      rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg h3']
      have hp_eq : (p1.reverseAux (p2.reverseAux xs')).Perm rest := by
        rw [List.reverseAux_eq, List.reverseAux_eq]
        have hperm1 : (x :: (p1.reverse ++ (p2.reverse ++ xs'))).Perm (p1.reverse ++ p2.reverse ++ (x :: xs')) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := p1.reverse ++ p2.reverse) (a := x) (l₂ := xs')).symm
        exact (List.perm_cons x).mp (hperm1.trans hp)
      exact hf _ hp_eq
    · right
      have hb' : b ∈ xs' := by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exfalso; exact hbx rfl
        · exact hb'
      apply loopI_true top lastId lastKey a rest xs' p1 (x :: p2) b hb' _ hc hf
      have hperm0 : (p1.reverse ++ (x :: p2).reverse ++ xs').Perm (p1.reverse ++ p2.reverse ++ (x :: xs')) := by
        simp only [List.reverse_cons, List.append_assoc]
        exact List.Perm.append_left p1.reverse
          (by simpa [List.append_assoc] using (List.perm_middle (l₁ := p2.reverse) (a := x) (l₂ := xs')).symm)
      exact hperm0.trans hp

lemma loopO_aux {F : Nat → Nat → Nat → List Nat → Bool}
    (top : Bool) (lastId lastKey : Nat) (a b : Nat) (rest : List Nat) :
    ∀ xs p1,
      (p1.reverse ++ xs).Perm (a :: b :: rest) →
      a ∈ xs →
      b ∈ xs.erase a →
      pairCond top lastId lastKey a b = true →
      (∀ r', r'.Perm rest → F (pairKey a b) a b r' = true) →
      (∀ r', r'.Perm rest → F (pairKey a b) b a r' = true) →
      BoolCheck.loopO F top lastId lastKey p1 xs = true
  | [], _, _, ha, _, _, _, _ => by simp at ha
  | x :: xs', p1, hp, ha, hb, hc, hfab, hfba => by
    dsimp [BoolCheck.loopO]
    simp only [Bool.or_eq_true]
    by_cases hxa : x = a
    · left
      subst hxa
      rw [List.erase_cons_head] at hb
      have hp1 : (p1.reverse ++ [] ++ xs').Perm (b :: rest) := by
        have h1 : (x :: (p1.reverse ++ xs')).Perm (x :: b :: rest) :=
          List.perm_middle.symm.trans hp
        simpa using (List.perm_cons x).mp h1
      exact loopI_true top lastId lastKey x rest xs' p1 [] b hb hp1 hc hfab
    · by_cases hxb : x = b
      · left
        subst hxb
        have ha' : a ∈ xs' := by
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exfalso; exact hxa rfl
          · exact ha'
        have hp1 : (p1.reverse ++ [] ++ xs').Perm (a :: rest) := by
          have h1 : (x :: (p1.reverse ++ xs')).Perm (x :: a :: rest) :=
            List.perm_middle.symm.trans (hp.trans (List.Perm.swap x a rest))
          simpa using (List.perm_cons x).mp h1
        have hc' : pairCond top lastId lastKey x a = true := by
          rw [pairCond_symm]; exact hc
        apply loopI_true top lastId lastKey x rest xs' p1 [] a ha' hp1 hc'
        intro r' hr'
        rw [pairKey_symm]
        exact hfba r' hr'
      · right
        have ha' : a ∈ xs' := by
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exfalso; exact hxa rfl
          · exact ha'
        have hb' : b ∈ xs'.erase a := by
          rw [List.erase_cons_tail (by simp [hxa])] at hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb'
          · exfalso; exact hxb rfl
          · exact hb'
        have hp1 : ((x :: p1).reverse ++ xs').Perm (a :: b :: rest) := by
          have h1 : ((x :: p1).reverse ++ xs').Perm (p1.reverse ++ x :: xs') := by
            simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
            exact List.Perm.append_left p1.reverse (List.Perm.refl (x :: xs'))
          exact h1.trans hp
        exact loopO_aux top lastId lastKey a b rest xs' (x :: p1) hp1 ha' hb' hc hfab hfba

lemma loopO_true {F : Nat → Nat → Nat → List Nat → Bool}
    (top : Bool) (lastId lastKey : Nat) {xs : List Nat} (a b : Nat) (rest : List Nat)
    (hp : xs.Perm (a :: b :: rest))
    (hc : pairCond top lastId lastKey a b = true)
    (hfab : ∀ r', r'.Perm rest → F (pairKey a b) a b r' = true)
    (hfba : ∀ r', r'.Perm rest → F (pairKey a b) b a r' = true) :
    BoolCheck.loopO F top lastId lastKey [] xs = true := by
  have ha : a ∈ xs := hp.mem_iff.mpr (by simp)
  have hb : b ∈ xs.erase a := by
    have he := (perm_erase_of_cons hp.symm).1
    exact he.symm.mem_iff.mpr (by simp)
  exact loopO_aux top lastId lastKey a b rest xs [] (by simpa using hp) ha hb hc hfab hfba

lemma rowSig_gateOut {s1 s2 : Sig} {op : Bool} (h1 : RowSig s1) (h2 : RowSig s2) :
    RowSig (gateOut (s1, s2, op)) := by
  rcases h1 with ⟨a1, rfl⟩
  rcases h2 with ⟨a2, rfl⟩
  dsimp [gateOut]
  cases op
  · refine ⟨a1 ∪ a2, ?_⟩; ext p; simp
  · refine ⟨a1 ∩ a2, ?_⟩; ext p; simp

lemma colSig_gateOut {s1 s2 : Sig} {op : Bool} (h1 : ColSig s1) (h2 : ColSig s2) :
    ColSig (gateOut (s1, s2, op)) := by
  rcases h1 with ⟨a1, rfl⟩
  rcases h2 with ⟨a2, rfl⟩
  dsimp [gateOut]
  cases op
  · refine ⟨a1 ∪ a2, ?_⟩; ext p; simp
  · refine ⟨a1 ∩ a2, ?_⟩; ext p; simp

lemma sigOfMask_rowCylM (r : Nat) (hr : r < 32) :
    RowSig (sigOfMask (BoolCheck.rowCylM r)) := by
  refine ⟨setBits r, ?_⟩
  exact (rowCylM_eq ⟨r, hr⟩).symm

lemma sigOfMask_colCylM (c : Nat) (hc : c < 32) :
    ColSig (sigOfMask (BoolCheck.colCylM c)) := by
  refine ⟨setBits c, ?_⟩
  exact (colCylM_eq ⟨c, hc⟩).symm

lemma initWire_axis {rs cs : List Nat}
    (hrs : rs.length = 4 ∧ ∀ r ∈ rs, 1 ≤ r ∧ r < 31)
    (hcs : cs.length = 4 ∧ ∀ c ∈ cs, 1 ≤ c ∧ c < 31)
    {w : Nat} (hw : w ∈ BoolCheck.initWires rs cs) :
    ((w &&& 63) < 4 → RowSig (sigOfMask ((w &&& BoolCheck.FMASK) >>> 6))) ∧
    (4 ≤ (w &&& 63) → ColSig (sigOfMask ((w &&& BoolCheck.FMASK) >>> 6))) := by
  rcases hrs with ⟨hrlen, hrb⟩
  rcases hcs with ⟨hclen, hcb⟩
  rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | rs'⟩⟩⟩⟩ <;> simp at hrlen
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | cs'⟩⟩⟩⟩ <;> simp at hclen
  have hw_eq : BoolCheck.initWires [r0, r1, r2, r3] [c0, c1, c2, c3] =
      [(BoolCheck.rowCylM r0 <<< 6) ||| 0, (BoolCheck.rowCylM r1 <<< 6) ||| 1,
       (BoolCheck.rowCylM r2 <<< 6) ||| 2, (BoolCheck.rowCylM r3 <<< 6) ||| 3,
       (BoolCheck.colCylM c0 <<< 6) ||| 4, (BoolCheck.colCylM c1 <<< 6) ||| 5,
       (BoolCheck.colCylM c2 <<< 6) ||| 6, (BoolCheck.colCylM c3 <<< 6) ||| 7] := rfl
  rw [hw_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hrm : ∀ r ∈ [r0, r1, r2, r3], ∀ id < 4,
      (((BoolCheck.rowCylM r <<< 6) ||| id) &&& 63) = id ∧
      (((BoolCheck.rowCylM r <<< 6) ||| id) &&& BoolCheck.FMASK) >>> 6 = BoolCheck.rowCylM r ∧
      r < 32 := by
    intro r hr id hid
    have hlt : r < 32 := by have := hrb r hr; omega
    have hle := rowCylM_lt_full25 r hlt
    exact ⟨wire_id _ _ (by omega), by rw [wire_mask _ _ hle (by omega), shift6_shiftRight], hlt⟩
  have hcm : ∀ c ∈ [c0, c1, c2, c3], ∀ id < 8,
      (((BoolCheck.colCylM c <<< 6) ||| id) &&& 63) = id ∧
      (((BoolCheck.colCylM c <<< 6) ||| id) &&& BoolCheck.FMASK) >>> 6 = BoolCheck.colCylM c ∧
      c < 32 := by
    intro c hc id hid
    have hlt : c < 32 := by have := hcb c hc; omega
    have hle := colCylM_lt_full25 c hlt
    exact ⟨wire_id _ _ (by omega), by rw [wire_mask _ _ hle (by omega), shift6_shiftRight], hlt⟩
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hid, hm, hlt⟩ := hrm r0 (by simp) 0 (by omega)
    refine ⟨fun _ => by rw [hm]; exact sigOfMask_rowCylM r0 hlt, fun h => by rw [hid] at h; omega⟩
  · obtain ⟨hid, hm, hlt⟩ := hrm r1 (by simp) 1 (by omega)
    refine ⟨fun _ => by rw [hm]; exact sigOfMask_rowCylM r1 hlt, fun h => by rw [hid] at h; omega⟩
  · obtain ⟨hid, hm, hlt⟩ := hrm r2 (by simp) 2 (by omega)
    refine ⟨fun _ => by rw [hm]; exact sigOfMask_rowCylM r2 hlt, fun h => by rw [hid] at h; omega⟩
  · obtain ⟨hid, hm, hlt⟩ := hrm r3 (by simp) 3 (by omega)
    refine ⟨fun _ => by rw [hm]; exact sigOfMask_rowCylM r3 hlt, fun h => by rw [hid] at h; omega⟩
  · obtain ⟨hid, hm, hlt⟩ := hcm c0 (by simp) 4 (by omega)
    refine ⟨fun h => by rw [hid] at h; omega, fun _ => by rw [hm]; exact sigOfMask_colCylM c0 hlt⟩
  · obtain ⟨hid, hm, hlt⟩ := hcm c1 (by simp) 5 (by omega)
    refine ⟨fun h => by rw [hid] at h; omega, fun _ => by rw [hm]; exact sigOfMask_colCylM c1 hlt⟩
  · obtain ⟨hid, hm, hlt⟩ := hcm c2 (by simp) 6 (by omega)
    refine ⟨fun h => by rw [hid] at h; omega, fun _ => by rw [hm]; exact sigOfMask_colCylM c2 hlt⟩
  · obtain ⟨hid, hm, hlt⟩ := hcm c3 (by simp) 7 (by omega)
    refine ⟨fun h => by rw [hid] at h; omega, fun _ => by rw [hm]; exact sigOfMask_colCylM c3 hlt⟩

lemma top_cross_of_hnfree {rs cs : List Nat} (vt : ValidTrace rs cs) :
    ¬ (((vt.steps 0).a &&& 63 < 4 ∧ (vt.steps 0).b &&& 63 < 4) ∨
       (4 ≤ (vt.steps 0).a &&& 63 ∧ 4 ≤ (vt.steps 0).b &&& 63)) := by
  let st0 := vt.steps 0
  have ha_in : st0.a ∈ BoolCheck.initWires rs cs := by
    rw [← vt.h0]; exact ((vt.hperm 0).mem_iff (a := st0.a)).mpr (by simp [st0])
  have hb_in : st0.b ∈ BoolCheck.initWires rs cs := by
    rw [← vt.h0]; exact ((vt.hperm 0).mem_iff (a := st0.b)).mpr (by simp [st0])
  have ha_ax := initWire_axis vt.hrs vt.hcs ha_in
  have hb_ax := initWire_axis vt.hrs vt.hcs hb_in
  have ha_p := vt_wire vt 0 _ (((vt.hperm 0).mem_iff (a := st0.a)).mpr (by simp [st0]))
  have hb_p := vt_wire vt 0 _ (((vt.hperm 0).mem_iff (a := st0.b)).mpr (by simp [st0]))
  obtain ⟨_, hso⟩ := stepOut_mk (op := st0.op) ha_p.1 hb_p.1
  have hso' : stepOut st0 = _ := hso
  have hsig_out : sigOfMask ((stepOut st0) >>> 6) =
      gateOut (sigOfMask ((st0.a &&& BoolCheck.FMASK) >>> 6),
               sigOfMask ((st0.b &&& BoolCheck.FMASK) >>> 6), st0.op) := by
    rw [hso', shift6_shiftRight]
    dsimp [gateOut]
    cases st0.op
    · simp only [Bool.false_eq_true, ↓reduceIte, ← sigOfMask_union]
    · simp only [↓reduceIte, ← sigOfMask_inter]
  intro h
  rcases h with ⟨ha4, hb4⟩ | ⟨ha4, hb4⟩
  · have hr : RowSig (sigOfMask ((stepOut st0) >>> 6)) := by
      rw [hsig_out]; exact rowSig_gateOut (ha_ax.1 ha4) (hb_ax.1 hb4)
    exact vt.hnfree 0 (Or.inl hr)
  · have hc : ColSig (sigOfMask ((stepOut st0) >>> 6)) := by
      rw [hsig_out]; exact colSig_gateOut (ha_ax.2 ha4) (hb_ax.2 hb4)
    exact vt.hnfree 0 (Or.inr hc)

lemma explore44_of_vt {rs cs : List Nat} (vt : ValidTrace rs cs) (hnb : NoBackward vt) :
    ∀ k : Nat, ∀ hk : k ≤ 8, ∀ ws : List Nat,
      let t_val := 8 - k
      let n := if t_val ≤ vt.dupStep then 8 - t_val else 9 - t_val
      let dup := if t_val ≤ vt.dupStep then 1 else 0
      let lastId := if ht0 : t_val = 0 then 99 else 8 + (t_val - 1)
      let lastKey := if ht0 : t_val = 0 then 0 else stepKey (vt.steps ⟨t_val - 1, by omega⟩)
      ws.Perm (vt.ws ⟨t_val, by omega⟩) →
      BoolCheck.explore44 k n dup lastId lastKey (8 + t_val) ws = true := by
  intro k
  induction k with
  | zero =>
    intro hk ws t_val n dup lastId lastKey hperm
    dsimp [BoolCheck.explore44]
    obtain ⟨w, hw, hwm⟩ := vt.htgt
    have hw' : w ∈ ws := hperm.mem_iff.mpr hw
    exact List.any_eq_true.mpr ⟨w, hw', by simp [hwm]⟩
  | succ k ih =>
    intro hk ws t_val n dup lastId lastKey hperm
    have ht_lt : t_val < 8 := by dsimp [t_val]; omega
    let t : Fin 8 := ⟨t_val, ht_lt⟩
    let st := vt.steps t
    have hn_le : ¬ (n > k + 2) := by
      dsimp [n, t_val]; split_ifs <;> omega
    have hdn : ¬ (dup == 1 && n == k + 2) = true := by
      dsimp [dup, n, t_val]; split_ifs <;> simp <;> omega
    dsimp [BoolCheck.explore44]
    rw [if_neg hn_le, if_neg hdn]
    have ht_eq_fin : (⟨t_val, by omega⟩ : Fin 9) = t.castSucc := Fin.ext rfl
    rw [ht_eq_fin] at hperm
    have hperm_ab : ws.Perm (st.a :: st.b :: st.rest) := hperm.trans (vt.hperm t)
    have hpc : pairCond (Nat.beq k 7) lastId lastKey st.a st.b = true := by
      have hne_id := vt_hne_id vt t
      dsimp [pairCond]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false']
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact beq_false_of_ne hne_id
      · by_cases hk7 : k = 7
        · have ht0 : t = 0 := Fin.ext (by dsimp [t, t_val]; omega)
          have hcross : ¬ ((st.a &&& 63 < 4 ∧ st.b &&& 63 < 4) ∨ (4 ≤ st.a &&& 63 ∧ 4 ≤ st.b &&& 63)) := by
            dsimp [st]; rw [ht0]; exact top_cross_of_hnfree vt
          have h1 : Nat.beq k 7 = true := by simp [hk7]
          simp only [h1, Bool.true_and]
          by_cases ha4 : (st.a &&& 63) < 4 <;> by_cases hb4 : (st.b &&& 63) < 4
          · exfalso; exact hcross (Or.inl ⟨ha4, hb4⟩)
          · simp [ha4, hb4, show ¬ (4 ≤ st.a &&& 63) by omega]
          · simp [ha4, hb4, show ¬ (4 ≤ st.b &&& 63) by omega]
          · exfalso; exact hcross (Or.inr ⟨by omega, by omega⟩)
        · have h1 : Nat.beq k 7 = false := beq_false_of_ne hk7
          simp [h1]
      · by_cases ht0 : t_val = 0
        · have hlastId : lastId = 99 := if_pos ht0
          have hlastKey : lastKey = 0 := dif_pos ht0
          have hpos : 0 < pairKey st.a st.b := by
            have hne' := hne_id
            dsimp [st, pairKey] at hne' ⊢
            split_ifs <;> omega
          have hnot_le : decide (pairKey st.a st.b ≤ 0) = false :=
            decide_eq_false (by omega)
          have hpne : pairKey st.a st.b ≠ 0 := by omega
          rw [hlastId, hlastKey]; simp [hnot_le, hpne]
        · have hlt1 : (t_val - 1) + 1 < 8 := by omega
          let t_prev : Fin 8 := ⟨t_val - 1, by omega⟩
          have ht_succ : (⟨t_prev.val + 1, hlt1⟩ : Fin 8) = t := Fin.ext (by dsimp [t_prev, t]; omega)
          have hlastId : lastId = 8 + (t_val - 1) := if_neg ht0
          have hlastKey : lastKey = stepKey (vt.steps t_prev) := dif_neg ht0
          have hnb_p := hnb t_prev hlt1
          rw [ht_succ] at hnb_p
          rw [hlastId, hlastKey]
          rcases hnb_p with ha_eq | hb_eq | hk_lt
          · have hne_f : ((st.a &&& 63) != 8 + (t_val - 1)) = false := by
              change ((vt.steps t).a &&& 63 != 8 + (t_val - 1)) = false
              rw [ha_eq]; exact bne_self_eq_false _
            simp [hne_f]
          · have hne_f : ((st.b &&& 63) != 8 + (t_val - 1)) = false := by
              change ((vt.steps t).b &&& 63 != 8 + (t_val - 1)) = false
              rw [hb_eq]; exact bne_self_eq_false _
            simp [hne_f]
          · have hk_eq : pairKey st.a st.b = stepKey (vt.steps t) := rfl
            have hle_f : decide (pairKey st.a st.b ≤ stepKey (vt.steps t_prev)) = false := by
              rw [hk_eq]; exact decide_eq_false (by omega)
            simp [hle_f]
    have hstep_ok : ∀ u v : Nat, ((u = st.a ∧ v = st.b) ∨ (u = st.b ∧ v = st.a)) →
        ∀ r', r'.Perm st.rest →
        (fun key a b rest =>
          let va := a &&& BoolCheck.FMASK
          let vb := b &&& BoolCheck.FMASK
          let z1 := va &&& vb
          let z2 := va ||| vb
          (if z1 != va && z1 != vb && z1 != 0 && z1 != BoolCheck.FMASK then
             let nw := z1 ||| (8 + t_val)
             let nxt := nw :: rest
             if BoolCheck.compatibleM nxt (va ^^^ vb) BoolCheck.POS then
               BoolCheck.explore44 k (n - 1) dup (8 + t_val) key (8 + t_val + 1) nxt ||
               (if dup > 0 && n <= k + 1 && n >= 3 then
                  BoolCheck.explore44 k n (dup - 1) (8 + t_val) key (8 + t_val + 1) (nw :: nxt)
                else false)
             else false
           else false) ||
          (if z2 != va && z2 != vb && z2 != 0 && z2 != BoolCheck.FMASK then
             let nw := z2 ||| (8 + t_val)
             let nxt := nw :: rest
             if BoolCheck.compatibleM nxt z2 BoolCheck.POS then
               BoolCheck.explore44 k (n - 1) dup (8 + t_val) key (8 + t_val + 1) nxt ||
               (if dup > 0 && n <= k + 1 && n >= 3 then
                  BoolCheck.explore44 k n (dup - 1) (8 + t_val) key (8 + t_val + 1) (nw :: nxt)
                else false)
             else false
           else false)) (pairKey st.a st.b) u v r' = true := by
      intro u v huv r' hr'
      have hua_vb : u &&& BoolCheck.FMASK &&& (v &&& BoolCheck.FMASK) =
          (st.a &&& BoolCheck.FMASK) &&& (st.b &&& BoolCheck.FMASK) := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Nat.and_comm _ _
      have huo_vb : (u &&& BoolCheck.FMASK) ||| (v &&& BoolCheck.FMASK) =
          (st.a &&& BoolCheck.FMASK) ||| (st.b &&& BoolCheck.FMASK) := by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Nat.or_comm _ _
      have hdiff_uv : ∀ z : Nat,
          (z != st.a &&& BoolCheck.FMASK && z != st.b &&& BoolCheck.FMASK && z != 0 && z != BoolCheck.FMASK) =
          (z != u &&& BoolCheck.FMASK && z != v &&& BoolCheck.FMASK && z != 0 && z != BoolCheck.FMASK) := by
        intro z
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [Bool.and_comm (z != st.b &&& BoolCheck.FMASK) (z != st.a &&& BoolCheck.FMASK)]
      have hnext_val : 8 - k = t_val + 1 := by dsimp [t_val]; omega
      have ih_app := ih (by omega : k ≤ 8)
      have hn_next : (if 8 - k ≤ vt.dupStep then 8 - (8 - k) else 9 - (8 - k)) =
          if t_val = vt.dupStep then n else n - 1 := by
        dsimp [n, t_val]; split_ifs <;> omega
      have hdup_next : (if 8 - k ≤ vt.dupStep then 1 else 0) =
          if t_val = vt.dupStep then dup - 1 else dup := by
        dsimp [dup, t_val]; split_ifs <;> omega
      have hlast_t : (if ht0' : 8 - k = 0 then 99 else 8 + (8 - k - 1)) = 8 + t_val := by
        rw [dif_neg (by omega)]; dsimp [t_val]; omega
      have hk_fin : (⟨8 - k - 1, by omega⟩ : Fin 8) = t := Fin.ext (by dsimp [t, t_val]; omega)
      have hlkey_t : (if ht0' : 8 - k = 0 then 0 else stepKey (vt.steps ⟨8 - k - 1, by omega⟩)) = pairKey st.a st.b := by
        rw [dif_neg (by omega), hk_fin]; rfl
      have hnext_id : 8 + (8 - k) = 8 + t_val + 1 := by dsimp [t_val]; omega
      have hws_fin : (⟨8 - k, by omega⟩ : Fin 9) = t.succ := Fin.ext (by dsimp [t, t_val]; omega)
      have h_branch : ∀ nw' : Nat, nw' = stepOut st ||| (8 + t_val) →
          ∀ chg : Nat,
          (if BoolCheck.compatibleM (nw' :: r') chg BoolCheck.POS then
             BoolCheck.explore44 k (n - 1) dup (8 + t_val) (pairKey st.a st.b) (8 + t_val + 1) (nw' :: r') ||
             (if dup > 0 && n <= k + 1 && n >= 3 then
                BoolCheck.explore44 k n (dup - 1) (8 + t_val) (pairKey st.a st.b) (8 + t_val + 1) (nw' :: nw' :: r')
              else false)
           else false) = true := by
        intro nw' hnw' chg
        have hcomp_ok : BoolCheck.compatibleM (nw' :: r') chg BoolCheck.POS = true := by
          apply compatibleM_of_PosGood
          intro k' hk' q hq hn
          have hpg := vt_posGood vt t.succ k' hk' q hq hn
          obtain ⟨w0, hw0, hw0k, hw0q⟩ := hpg
          have hw0_perm : w0 ∈ (nw' :: r') := by
            rw [vt.hnext t] at hw0
            dsimp [t] at hw0
            dsimp [st, t] at hnw'
            split_ifs at hw0 <;> simp only [List.mem_cons] at hw0 ⊢
            · rcases hw0 with rfl | rfl | hr0
              · left; exact hnw'.symm
              · left; exact hnw'.symm
              · right; exact (hr'.symm.mem_iff (a := w0)).mp hr0
            · rcases hw0 with rfl | hr0
              · left; exact hnw'.symm
              · right; exact (hr'.symm.mem_iff (a := w0)).mp hr0
          exact ⟨w0, hw0_perm, hw0k, hw0q⟩
        simp only [hcomp_ok, ↓reduceIte, Bool.or_eq_true]
        by_cases htd : t_val = vt.dupStep
        · right
          have hcanDup : (dup > 0 && n <= k + 1 && n >= 3) = true := by
            have hdup5 := vt.hdup
            dsimp [dup, n, t_val]
            simp only [show 8 - (k + 1) ≤ vt.dupStep by dsimp [t_val] at htd; omega, ↓reduceIte]
            simp; dsimp [t_val] at htd; omega
          simp only [hcanDup, ↓reduceIte]
          have hperm_succ : (nw' :: nw' :: r').Perm (vt.ws ⟨8 - k, by omega⟩) := by
            rw [hws_fin, vt.hnext t, if_pos (by dsimp [t]; exact htd), hnw']
            exact (hr'.cons _).cons _
          have ih_run := ih_app (nw' :: nw' :: r') hperm_succ
          rwa [hn_next, hdup_next, hlast_t, hlkey_t, hnext_id, if_pos htd, if_pos htd] at ih_run
        · left
          have hperm_succ : (nw' :: r').Perm (vt.ws ⟨8 - k, by omega⟩) := by
            rw [hws_fin, vt.hnext t, if_neg (by dsimp [t]; exact htd), hnw']
            exact hr'.cons _
          have ih_run := ih_app (nw' :: r') hperm_succ
          rwa [hn_next, hdup_next, hlast_t, hlkey_t, hnext_id, if_neg htd, if_neg htd] at ih_run
      have hdiff_t := vt.hdiff t
      rw [Bool.or_eq_true]
      cases hop : st.op
      · right
        have hz_eq : st.a &&& BoolCheck.FMASK ||| st.b &&& BoolCheck.FMASK = stepOut st := by
          dsimp [stepOut]; rw [hop]; rfl
        have hcond_t : ((u &&& BoolCheck.FMASK) ||| (v &&& BoolCheck.FMASK) != u &&& BoolCheck.FMASK &&
            (u &&& BoolCheck.FMASK) ||| (v &&& BoolCheck.FMASK) != v &&& BoolCheck.FMASK &&
            (u &&& BoolCheck.FMASK) ||| (v &&& BoolCheck.FMASK) != 0 &&
            (u &&& BoolCheck.FMASK) ||| (v &&& BoolCheck.FMASK) != BoolCheck.FMASK) = true := by
          rw [huo_vb, ← hdiff_uv, hz_eq]
          simp only [bne_iff_ne, Bool.and_eq_true]
          exact ⟨⟨⟨hdiff_t.1, hdiff_t.2.1⟩, hdiff_t.2.2.1⟩, hdiff_t.2.2.2⟩
        dsimp only
        rw [if_pos hcond_t]
        exact h_branch _ (by rw [huo_vb, hz_eq]) _
      · left
        have hz_eq : (st.a &&& BoolCheck.FMASK) &&& (st.b &&& BoolCheck.FMASK) = stepOut st := by
          dsimp [stepOut]; rw [hop]; rfl
        have hcond_t : ((u &&& BoolCheck.FMASK) &&& (v &&& BoolCheck.FMASK) != u &&& BoolCheck.FMASK &&
            (u &&& BoolCheck.FMASK) &&& (v &&& BoolCheck.FMASK) != v &&& BoolCheck.FMASK &&
            (u &&& BoolCheck.FMASK) &&& (v &&& BoolCheck.FMASK) != 0 &&
            (u &&& BoolCheck.FMASK) &&& (v &&& BoolCheck.FMASK) != BoolCheck.FMASK) = true := by
          rw [hua_vb, ← hdiff_uv, hz_eq]
          simp only [bne_iff_ne, Bool.and_eq_true]
          exact ⟨⟨⟨hdiff_t.1, hdiff_t.2.1⟩, hdiff_t.2.2.1⟩, hdiff_t.2.2.2⟩
        dsimp only
        rw [if_pos hcond_t]
        exact h_branch _ (by rw [hua_vb, hz_eq]) _
    exact loopO_true (Nat.beq k 7) lastId lastKey st.a st.b st.rest hperm_ab hpc
      (hstep_ok st.a st.b (Or.inl ⟨rfl, rfl⟩))
      (hstep_ok st.b st.a (Or.inr ⟨rfl, rfl⟩))

lemma run44_of_validTrace {rs cs : List Nat} (hv : Nonempty (ValidTrace rs cs)) :
    BoolCheck.run44 (BoolCheck.initWires rs cs) = true := by
  obtain ⟨vt, hnb⟩ := exists_min_validTrace hv
  have hcomp : BoolCheck.compatibleM (BoolCheck.initWires rs cs) BoolCheck.FMASK BoolCheck.POS = true := by
    apply compatibleM_of_PosGood
    intro k hk q hq hn
    have hpg := vt_posGood vt 0 k hk q hq hn
    rwa [vt.h0] at hpg
  have hperm0 : (BoolCheck.initWires rs cs).Perm (vt.ws ⟨8 - 8, by omega⟩) := by
    change (BoolCheck.initWires rs cs).Perm (vt.ws 0)
    rw [← vt.h0]
  have hexp := explore44_of_vt vt hnb 8 (le_refl 8) (BoolCheck.initWires rs cs) hperm0
  dsimp [BoolCheck.run44]
  rw [hcomp, Bool.true_and]
  simpa using hexp

open Classical in
lemma no_eight_of_gseq
    (hno9 : ∀ f : Formula, f.leafCount ≤ 9 → f.eval ≠ sigOfMask BoolCheck.posM)
    (hall : (BoolCheck.families4 true).all (fun rs =>
      (BoolCheck.families4 false).all (fun cs => BoolCheck.run44 (BoolCheck.initWires rs cs) == false)) = true)
    {W0 : Finset Sig} {hs : List Gate}
    (gseq8 : GateSeq 8 W0 {sigOfMask BoolCheck.posM})
    (hW0 : ↑W0 ⊆ FreeSet) (hW0_8 : W0.card = 8)
    {Rf Cf : Finset Sig} (hW0eq : W0 = Rf ∪ Cf) (hdisj : Disjoint Rf Cf)
    (hRf : ∀ s ∈ Rf, RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hCf : ∀ s ∈ Cf, ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    (hRc : Rf.card = 4) (hCc : Cf.card = 4)
    (hfold_mem : sigOfMask BoolCheck.posM ∈ hs.foldl step (↑W0 : Set Sig)) : False := by
  rcases gateSeq_dup_or_trace gseq8 hW0 hW0_8 rfl with ⟨f, hfe, hfl⟩ |
      ⟨i, j_dup, u, hij, hj_le6, hjd_all, hjd_eq, huU, hu_eq, hgi, hu_path⟩
  · exact hno9 f (by omega) hfe
  · obtain ⟨rs, cs, hrs, hcs, hv⟩ := validTrace_of_gateSeq gseq8 hW0 hW0eq hdisj hRf hCf hRc hCc rfl
      hfold_mem hij hj_le6 hjd_all hjd_eq huU hu_eq hgi hu_path
    have hrun : BoolCheck.run44 (BoolCheck.initWires rs cs) = true := run44_of_validTrace hv
    simp only [List.all_eq_true, beq_iff_eq] at hall
    have hfalse := hall rs hrs cs hcs
    rw [hrun] at hfalse
    exact absurd hfalse (by decide)

open Classical in
theorem no_eight_gates
    (hneR : BoolCheck.noEmbed3B BoolCheck.posM 0 true = true)
    (hneC : BoolCheck.noEmbed3B BoolCheck.posM 0 false = true)
    (hno9 : ∀ f : Formula, f.leafCount ≤ 9 → f.eval ≠ sigOfMask BoolCheck.posM)
    (hall : (BoolCheck.families4 true).all (fun rs =>
      (BoolCheck.families4 false).all (fun cs => BoolCheck.run44 (BoolCheck.initWires rs cs) == false)) = true) :
    ¬ (∃ gs : List Gate, gs.length ≤ 8 ∧ sigOfMask BoolCheck.posM ∈ gs.foldl step FreeSet) := by
  rintro ⟨gs_orig, hlen, hmem⟩
  let gs_pr := pruneRedundant FreeSet gs_orig
  have hact : AllActive FreeSet gs_pr := pruneRedundant_active FreeSet gs_orig
  have hlen_pr : gs_pr.length ≤ 8 := le_trans (length_pruneRedundant FreeSet gs_orig) hlen
  have hmem_pr : sigOfMask BoolCheck.posM ∈ gs_pr.foldl step FreeSet := by
    dsimp [gs_pr]; rw [foldl_pruneRedundant]; exact hmem
  have hsub_pr : (↑({sigOfMask BoolCheck.posM} : Finset Sig) : Set Sig) ⊆ gs_pr.foldl step FreeSet := by
    simpa using Set.singleton_subset_iff.mpr hmem_pr
  have hspec := usedSlice_spec (W := {sigOfMask BoolCheck.posM}) hact hsub_pr
  rcases h_slice : usedSlice ({sigOfMask BoolCheck.posM} : Finset Sig) gs_pr with ⟨W0, hs⟩
  rw [h_slice] at hspec
  obtain ⟨hW0, hhs_len, htr, hB⟩ := hspec
  have hs_le8 : hs.length ≤ 8 := le_trans hhs_len hlen_pr
  obtain ⟨_, hfold_w0⟩ := hB (↑W0 : Set Sig) (Set.Subset.refl _) hW0
  obtain ⟨hact_free, _⟩ := hB FreeSet hW0 (Set.Subset.refl _)
  have hfold_mem : sigOfMask BoolCheck.posM ∈ hs.foldl step (↑W0 : Set Sig) :=
    hfold_w0 (Finset.mem_singleton_self _)
  have hneed := need_eight hneR hneC (fun s hs0 => hW0 hs0) hfold_mem
  have hcard_le := exactTrace_card_le htr
  rw [Finset.card_singleton] at hcard_le
  obtain ⟨g, Ws, As, hWs0, hWsEnd, hAs0, hAstep, hAact, hWused⟩ := exactTrace_to_gateSeq htr hact_free
  have hgseq : Nonempty (GateSeq hs.length W0 {sigOfMask BoolCheck.posM}) :=
    ⟨⟨g, Ws, As, hWs0, hWsEnd, hAs0, hAstep, hAact, hWused⟩⟩
  by_cases hfull : W0.card = 1 + hs.length
  · rcases hgseq with ⟨gseq⟩
    have hf_ex := gateSeq_formula_of_allPlusOne gseq hW0 rfl (by simpa [Finset.card_singleton] using hfull)
    obtain ⟨f, hfe, hfl⟩ := hf_ex
    exact hno9 f (by omega) hfe
  · have hW0_8 : W0.card = 8 := by omega
    have hhs_8 : hs.length = 8 := by omega
    let Rf := W0.filter (fun s => RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    let Cf := W0.filter (fun s => ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ)
    have hdisj : Disjoint Rf Cf := Finset.disjoint_left.mpr (fun s h1 h2 => by
      have p1 := (Finset.mem_filter.mp h1).2
      have p2 := (Finset.mem_filter.mp h2).2
      exact row_col_disj p1.1 p2.1 p1.2.1 p1.2.2)
    have hsub : Rf ∪ Cf ⊆ W0 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_u : (Rf ∪ Cf).card = Rf.card + Cf.card := Finset.card_union_of_disjoint hdisj
    have hle_u : (Rf ∪ Cf).card ≤ W0.card := Finset.card_le_card hsub
    have hR_ge : 4 ≤ Rf.card := hneed.1
    have hC_ge : 4 ≤ Cf.card := hneed.2.1
    have hRc : Rf.card = 4 := by omega
    have hCc : Cf.card = 4 := by omega
    have hW0eq : W0 = Rf ∪ Cf := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hRf : ∀ s ∈ Rf, RowSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ := fun s hs => (Finset.mem_filter.mp hs).2
    have hCf : ∀ s ∈ Cf, ColSig s ∧ s ≠ ∅ ∧ s ≠ Set.univ := fun s hs => (Finset.mem_filter.mp hs).2
    have hgseq8 : GateSeq 8 W0 {sigOfMask BoolCheck.posM} :=
      ⟨fun j => g ⟨j.val, by omega⟩,
       fun k => Ws ⟨k.val, by omega⟩,
       fun k => As ⟨k.val, by omega⟩,
       hWs0,
       by have he8 : (⟨8, by omega⟩ : Fin (hs.length + 1)) = ⟨hs.length, Nat.lt_succ_self hs.length⟩ :=
            Fin.ext (by simp [hhs_8])
          rw [he8]; exact hWsEnd,
       hAs0,
       fun j => hAstep ⟨j.val, by omega⟩,
       fun j => hAact ⟨j.val, by omega⟩,
       fun j => hWused ⟨j.val, by omega⟩⟩
    exact no_eight_of_gseq hno9 hall hgseq8 hW0 hW0_8 hW0eq hdisj hRf hCf hRc hCc hfold_mem

end Dag44
end P69733

namespace FastCheck

def p2 (hi lo : Nat) : Nat := hi * 32768 + lo
def POS : List Nat := [(1 <<< 6), (1 <<< 12), (1 <<< 23), (1 <<< 13), (1 <<< 17), (1 <<< 19), (1 <<< 21), (1 <<< 28), (1 <<< 24), (1 <<< 30), (1 <<< 26)]
def NEG : Nat := (p2 21675 20352)
def FMASK : Nat := (p2 65535 32704)
def TMASK : Nat := (p2 43860 12352)
def foldRem (m : Nat) : List Nat → Nat → Bool
  | [], rem => Nat.beq rem 0
  | w::ws, rem =>
    if Nat.beq (w &&& m) 0 then foldRem m ws rem
    else
      let rem' := rem &&& w
      if Nat.beq rem' 0 then true else foldRem m ws rem'

def compatibleM (ws : List Nat) (chg : Nat) : List Nat → Bool
  | [] => true
  | m::ms =>
    if Nat.beq (m &&& chg) 0 then compatibleM ws chg ms
    else foldRem m ws NEG && compatibleM ws chg ms

def loopI (step : Nat → Nat → Nat → List Nat → Bool)
    (top : Bool) (lastId lastKey a : Nat) (p1 p2 : List Nat) : List Nat → Bool
  | [] => false
  | b::xs =>
    let ida := a &&& 63
    let idb := b &&& 63
    (if Nat.beq ida idb then false
     else if top && ((ida < 4 && idb < 4) || (ida >= 4 && idb >= 4)) then false
     else
       let mn := if ida ≤ idb then ida else idb
       let mx := if ida ≤ idb then idb else ida
       let key := mn * 32 + mx
       if ida != lastId && idb != lastId && key <= lastKey then false
       else step key a b (p1.reverseAux (p2.reverseAux xs))) ||
    loopI step top lastId lastKey a p1 (b::p2) xs

def loopO (step : Nat → Nat → Nat → List Nat → Bool)
    (top : Bool) (lastId lastKey : Nat) : List Nat → List Nat → Bool
  | _, [] => false
  | p1, a::xs => loopI step top lastId lastKey a p1 [] xs || loopO step top lastId lastKey (a::p1) xs

def explore44 : Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _, ws => ws.any (fun w => Nat.beq (w &&& FMASK) TMASK)
  | k+1, n, dup, lastId, lastKey, nextId, ws =>
    if n > k + 2 then false
    else if dup == 1 && n == k + 2 then false
    else
      let canDup := dup > 0 && n <= k + 1 && n >= 3
      loopO (fun key a b rest =>
        let va := a &&& FMASK
        let vb := b &&& FMASK
        let z1 := va &&& vb
        let z2 := va ||| vb
        (if z1 != va && z1 != vb && z1 != 0 && z1 != FMASK then
           let nw := z1 ||| nextId
           let nxt := nw :: rest
           if compatibleM nxt (va ^^^ vb) POS then
             explore44 k (n - 1) dup nextId key (nextId + 1) nxt ||
             (if canDup then explore44 k n (dup - 1) nextId key (nextId + 1) (nw :: nxt) else false)
           else false
         else false) ||
        (if z2 != va && z2 != vb && z2 != 0 && z2 != FMASK then
           let nw := z2 ||| nextId
           let nxt := nw :: rest
           if compatibleM nxt z2 POS then
             explore44 k (n - 1) dup nextId key (nextId + 1) nxt ||
             (if canDup then explore44 k n (dup - 1) nextId key (nextId + 1) (nw :: nxt) else false)
           else false
         else false)) (Nat.beq k 7) lastId lastKey [] ws

def run44 (ws : List Nat) : Bool :=
  compatibleM ws FMASK POS && explore44 8 8 1 99 0 8 ws



lemma pos_eq : POS = BoolCheck.POS := by decide +kernel
lemma neg_eq : NEG = BoolCheck.NEG := by decide +kernel
lemma fmask_eq : FMASK = BoolCheck.FMASK := by decide +kernel
lemma tmask_eq : TMASK = BoolCheck.TMASK := by decide +kernel

lemma foldRem_eq (m : Nat) (ws : List Nat) (rem : Nat) :
    foldRem m ws rem = BoolCheck.foldRem m ws rem := by
  induction ws generalizing rem with
  | nil => rfl
  | cons w ws ih =>
    simp only [foldRem, BoolCheck.foldRem]
    split_ifs <;> simp [ih]

lemma compatibleM_eq (ws : List Nat) (chg : Nat) (ms : List Nat) :
    compatibleM ws chg ms = BoolCheck.compatibleM ws chg ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [compatibleM, BoolCheck.compatibleM]
    split_ifs
    · exact ih
    · rw [neg_eq, foldRem_eq, ih]

lemma loopI_eq (s1 s2 : Nat → Nat → Nat → List Nat → Bool)
    (hs : ∀ a b c d, s1 a b c d = s2 a b c d)
    (top : Bool) (lastId lastKey a : Nat) (p1 p2 xs : List Nat) :
    loopI s1 top lastId lastKey a p1 p2 xs = BoolCheck.loopI s2 top lastId lastKey a p1 p2 xs := by
  induction xs generalizing p2 with
  | nil => rfl
  | cons b xs ih =>
    simp only [loopI, BoolCheck.loopI]
    congr 1
    · split_ifs <;> simp [hs]
    · exact ih (b :: p2)

lemma loopO_eq (s1 s2 : Nat → Nat → Nat → List Nat → Bool)
    (hs : ∀ a b c d, s1 a b c d = s2 a b c d)
    (top : Bool) (lastId lastKey : Nat) (p1 xs : List Nat) :
    loopO s1 top lastId lastKey p1 xs = BoolCheck.loopO s2 top lastId lastKey p1 xs := by
  induction xs generalizing p1 with
  | nil => rfl
  | cons a xs ih =>
    simp only [loopO, BoolCheck.loopO]
    rw [loopI_eq s1 s2 hs, ih (a :: p1)]

lemma explore44_eq (k n dup lastId lastKey nextId : Nat) (ws : List Nat) :
    explore44 k n dup lastId lastKey nextId ws =
      BoolCheck.explore44 k n dup lastId lastKey nextId ws := by
  induction k generalizing n dup lastId lastKey nextId ws with
  | zero => simp only [explore44, BoolCheck.explore44, fmask_eq, tmask_eq]
  | succ k ih =>
    simp only [explore44, BoolCheck.explore44]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => loopO_eq _ _ ?_ _ _ _ _ _))
    intro key a b rest
    simp only [fmask_eq, pos_eq, compatibleM_eq, ih]

lemma run44_eq (ws : List Nat) : run44 ws = BoolCheck.run44 ws := by
  simp only [run44, BoolCheck.run44, fmask_eq, pos_eq, compatibleM_eq, explore44_eq]

def covMask (m : Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      if Nat.testBit m i && !Nat.testBit m j then acc2 ||| (1 <<< (5 * i + j)) else acc2) acc) 0

def pleMask (isRow : Bool) : Nat :=
  (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      if BoolCheck.pleM BoolCheck.posM 0 isRow i j then acc2 ||| (1 <<< (5 * i + j)) else acc2) acc) 0

def fam4D (a b c pm3 : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (d, cd) :: xs => if (pm3 ||| cd) == BoolCheck.full25 then [a, b, c, d] :: fam4D a b c pm3 xs else fam4D a b c pm3 xs

def fam4C (a b pm2 : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (c, cc) :: xs => fam4D a b c (pm2 ||| cc) xs ++ fam4C a b pm2 xs

def fam4B (a pm1 : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (b, cb) :: xs => fam4C a b (pm1 ||| cb) xs ++ fam4B a pm1 xs

def fam4A (pm : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (a, ca) :: xs => fam4B a (pm ||| ca) xs ++ fam4A pm xs

def cands : List (Nat × Nat) :=
  ((List.range 31).drop 1).map (fun m => (m, covMask m))

def families4Fast (isRow : Bool) : List (List Nat) :=
  fam4A (pleMask isRow) cands

lemma mem_fam4D {a b c pm3 d cd : Nat} {l : List (Nat × Nat)}
    (hd : (d, cd) ∈ l) (heq : (pm3 ||| cd) = BoolCheck.full25) :
    [a, b, c, d] ∈ fam4D a b c pm3 l := by
  induction l with
  | nil => cases hd
  | cons p xs ih =>
    rcases p with ⟨x, cx⟩
    dsimp [fam4D]
    rcases List.mem_cons.mp hd with h | h
    · cases h; rw [if_pos (beq_iff_eq.mpr heq)]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih h)
      · exact ih h

lemma mem_fam4C {a b pm2 c cc d cd : Nat} {l : List (Nat × Nat)}
    (hp : l.Pairwise (fun p q => p.1 < q.1))
    (hc : (c, cc) ∈ l) (hd : (d, cd) ∈ l) (hcd : c < d)
    (heq : ((pm2 ||| cc) ||| cd) = BoolCheck.full25) :
    [a, b, c, d] ∈ fam4C a b pm2 l := by
  induction l with
  | nil => cases hc
  | cons p xs ih =>
    rcases p with ⟨x, cx⟩
    dsimp [fam4C]
    rw [List.mem_append]
    rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
    rcases List.mem_cons.mp hc with h1 | h1
    · cases h1
      left
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; omega
        · exact h2
      exact mem_fam4D hd' heq
    · right
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; have := hhead (c, cc) h1; omega
        · exact h2
      exact ih htail h1 hd'

lemma mem_fam4B {a pm1 b cb c cc d cd : Nat} {l : List (Nat × Nat)}
    (hp : l.Pairwise (fun p q => p.1 < q.1))
    (hb : (b, cb) ∈ l) (hc : (c, cc) ∈ l) (hd : (d, cd) ∈ l) (hbc : b < c) (hcd : c < d)
    (heq : (((pm1 ||| cb) ||| cc) ||| cd) = BoolCheck.full25) :
    [a, b, c, d] ∈ fam4B a pm1 l := by
  induction l with
  | nil => cases hb
  | cons p xs ih =>
    rcases p with ⟨x, cx⟩
    dsimp [fam4B]
    rw [List.mem_append]
    rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
    rcases List.mem_cons.mp hb with h1 | h1
    · cases h1
      left
      have hc' : (c, cc) ∈ xs := by
        rcases List.mem_cons.mp hc with h2 | h2
        · cases h2; omega
        · exact h2
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; omega
        · exact h2
      exact mem_fam4C htail hc' hd' hcd heq
    · right
      have hc' : (c, cc) ∈ xs := by
        rcases List.mem_cons.mp hc with h2 | h2
        · cases h2; have := hhead (b, cb) h1; omega
        · exact h2
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; have := hhead (b, cb) h1; omega
        · exact h2
      exact ih htail h1 hc' hd'

lemma mem_fam4A {pm a ca b cb c cc d cd : Nat} {l : List (Nat × Nat)}
    (hp : l.Pairwise (fun p q => p.1 < q.1))
    (ha : (a, ca) ∈ l) (hb : (b, cb) ∈ l) (hc : (c, cc) ∈ l) (hd : (d, cd) ∈ l)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : ((((pm ||| ca) ||| cb) ||| cc) ||| cd) = BoolCheck.full25) :
    [a, b, c, d] ∈ fam4A pm l := by
  induction l with
  | nil => cases ha
  | cons p xs ih =>
    rcases p with ⟨x, cx⟩
    dsimp [fam4A]
    rw [List.mem_append]
    rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
    rcases List.mem_cons.mp ha with h1 | h1
    · cases h1
      left
      have hb' : (b, cb) ∈ xs := by
        rcases List.mem_cons.mp hb with h2 | h2
        · cases h2; omega
        · exact h2
      have hc' : (c, cc) ∈ xs := by
        rcases List.mem_cons.mp hc with h2 | h2
        · cases h2; omega
        · exact h2
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; omega
        · exact h2
      exact mem_fam4B htail hb' hc' hd' hbc hcd heq
    · right
      have hb' : (b, cb) ∈ xs := by
        rcases List.mem_cons.mp hb with h2 | h2
        · cases h2; have := hhead (a, ca) h1; omega
        · exact h2
      have hc' : (c, cc) ∈ xs := by
        rcases List.mem_cons.mp hc with h2 | h2
        · cases h2; have := hhead (a, ca) h1; omega
        · exact h2
      have hd' : (d, cd) ∈ xs := by
        rcases List.mem_cons.mp hd with h2 | h2
        · cases h2; have := hhead (a, ca) h1; omega
        · exact h2
      exact ih htail h1 hb' hc' hd'

lemma cands_pw : cands.Pairwise (fun p q => p.1 < q.1) := by decide +kernel

lemma covMask_spec : ((List.range 31).all fun m => (List.range 5).all fun i => (List.range 5).all fun j =>
    Nat.testBit (covMask m) (5 * i + j) == (Nat.testBit m i && !Nat.testBit m j)) = true := by
  decide +kernel

lemma pleMask_spec : ([true, false].all fun isRow => (List.range 5).all fun i => (List.range 5).all fun j =>
    Nat.testBit (pleMask isRow) (5 * i + j) == BoolCheck.pleM BoolCheck.posM 0 isRow i j) = true := by
  decide +kernel

lemma covMask_lt : ((List.range 31).all fun m => covMask m < 1 <<< 25) = true := by decide +kernel
lemma pleMask_lt : ([true, false].all fun isRow => pleMask isRow < 1 <<< 25) = true := by decide +kernel

lemma mem_cands_of_mem_rng {m : Nat} (hm : m ∈ (List.range 31).drop 1) :
    (m, covMask m) ∈ cands :=
  List.mem_map_of_mem hm

lemma rng_lt_31 {m : Nat} (hm : m ∈ (List.range 31).drop 1) : m < 31 :=
  List.mem_range.mp (List.mem_of_mem_drop hm)

lemma families4_sub_fast (isRow : Bool) (xs : List Nat)
    (h : xs ∈ BoolCheck.families4 isRow) : xs ∈ families4Fast isRow := by
  dsimp [BoolCheck.families4] at h
  rcases List.mem_flatMap.mp h with ⟨a, ha, h⟩
  rcases List.mem_flatMap.mp h with ⟨b, hb, h⟩
  by_cases hba : b ≤ a
  · rw [if_pos hba] at h; cases h
  rw [if_neg hba] at h
  rcases List.mem_flatMap.mp h with ⟨c, hc, h⟩
  by_cases hcb : c ≤ b
  · rw [if_pos hcb] at h; cases h
  rw [if_neg hcb] at h
  rcases List.mem_filterMap.mp h with ⟨d, hd, h⟩
  by_cases hdc : d ≤ c
  · rw [if_pos hdc] at h; cases h
  rw [if_neg hdc] at h
  split_ifs at h with hok
  · cases h
    have ha31 : a < 31 := rng_lt_31 ha
    have hb31 : b < 31 := rng_lt_31 hb
    have hc31 : c < 31 := rng_lt_31 hc
    have hd31 : d < 31 := rng_lt_31 hd
    have h1s : 1 <<< 25 = 2 ^ 25 := by decide
    have hf25 : BoolCheck.full25 = 2 ^ 25 - 1 := by decide
    have hlt_all : ((((pleMask isRow ||| covMask a) ||| covMask b) ||| covMask c) ||| covMask d) < 2 ^ 25 := by
      have hp : pleMask isRow < 2 ^ 25 := h1s ▸ of_decide_eq_true ((List.all_eq_true.mp pleMask_lt) isRow (by cases isRow <;> simp))
      have hca : covMask a < 2 ^ 25 := h1s ▸ of_decide_eq_true ((List.all_eq_true.mp covMask_lt) a (List.mem_range.mpr ha31))
      have hcb' : covMask b < 2 ^ 25 := h1s ▸ of_decide_eq_true ((List.all_eq_true.mp covMask_lt) b (List.mem_range.mpr hb31))
      have hcc : covMask c < 2 ^ 25 := h1s ▸ of_decide_eq_true ((List.all_eq_true.mp covMask_lt) c (List.mem_range.mpr hc31))
      have hcd : covMask d < 2 ^ 25 := h1s ▸ of_decide_eq_true ((List.all_eq_true.mp covMask_lt) d (List.mem_range.mpr hd31))
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow hp hca) hcb') hcc) hcd
    have hfull : ((((pleMask isRow ||| covMask a) ||| covMask b) ||| covMask c) ||| covMask d) = BoolCheck.full25 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 25
      · have hq : k / 5 < 5 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
        have hr : k % 5 < 5 := Nat.mod_lt k (by omega)
        have hkr : 5 * (k / 5) + k % 5 = k := by omega
        have hfb : Nat.testBit BoolCheck.full25 k = true := by
          rw [hf25, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
        rw [hfb, ← hkr]
        have hok_ij := (List.all_eq_true.mp ((List.all_eq_true.mp hok) (k / 5) (List.mem_range.mpr hq))) (k % 5) (List.mem_range.mpr hr)
        have hp_ij : Nat.testBit (pleMask isRow) (5 * (k / 5) + k % 5) = BoolCheck.pleM BoolCheck.posM 0 isRow (k / 5) (k % 5) := by
          have h1 := (List.all_eq_true.mp pleMask_spec) isRow (by cases isRow <;> simp)
          have h2 := (List.all_eq_true.mp h1) (k / 5) (List.mem_range.mpr hq)
          have h3 := (List.all_eq_true.mp h2) (k % 5) (List.mem_range.mpr hr)
          exact beq_iff_eq.mp h3
        have hc_ij : ∀ m, m < 31 → Nat.testBit (covMask m) (5 * (k / 5) + k % 5) = (Nat.testBit m (k / 5) && !Nat.testBit m (k % 5)) := by
          intro m hm
          have h1 := (List.all_eq_true.mp covMask_spec) m (List.mem_range.mpr hm)
          have h2 := (List.all_eq_true.mp h1) (k / 5) (List.mem_range.mpr hq)
          have h3 := (List.all_eq_true.mp h2) (k % 5) (List.mem_range.mpr hr)
          exact beq_iff_eq.mp h3
        simp only [Nat.testBit_or, hp_ij, hc_ij a ha31, hc_ij b hb31, hc_ij c hc31, hc_ij d hd31]
        rcases Bool.or_eq_true _ _ |>.mp hok_ij with hp1 | hc1
        · simp [hp1]
        · simp only [Bool.or_false, Bool.or_eq_true] at hc1
          rcases hc1 with h1 | hc1
          · simp [h1]
          · rcases hc1 with h1 | hc1
            · simp [h1]
            · rcases hc1 with h1 | h1 <;> simp [h1]
      · have hfb : Nat.testBit BoolCheck.full25 k = false := by
          rw [hf25, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
        have hpow : (2 : Nat) ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt_b : Nat.testBit ((((pleMask isRow ||| covMask a) ||| covMask b) ||| covMask c) ||| covMask d) k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_all hpow)
        rw [hfb, hlt_b]
    exact mem_fam4A cands_pw (mem_cands_of_mem_rng ha) (mem_cands_of_mem_rng hb)
      (mem_cands_of_mem_rng hc) (mem_cands_of_mem_rng hd) (by omega) (by omega) (by omega) hfull

def r4List : List (List Nat) := [[2, 12, 20, 25], [2, 12, 22, 25], [2, 14, 20, 25], [3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [4, 10, 18, 25], [4, 10, 22, 25], [4, 14, 18, 25], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 14, 18, 25], [5, 14, 19, 24], [6, 9, 18, 28], [6, 9, 19, 28], [6, 9, 20, 26], [6, 9, 21, 26], [6, 10, 17, 28], [6, 10, 20, 25], [6, 11, 17, 28], [6, 11, 21, 24], [6, 12, 17, 26], [6, 12, 18, 25], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 20], [9, 14, 18, 21], [9, 14, 19, 20], [10, 12, 17, 22], [10, 12, 22, 25], [10, 13, 17, 22], [10, 13, 19, 20], [10, 13, 22, 25], [11, 12, 17, 22], [11, 12, 18, 21], [11, 12, 22, 25], [11, 13, 22, 24], [14, 18, 20, 25], [14, 18, 21, 25], [14, 19, 20, 25], [14, 19, 21, 24], [14, 22, 27, 29]]
def c4List : List (List Nat) := [[2, 9, 12, 21], [2, 9, 14, 21], [2, 11, 12, 21], [3, 6, 8, 21], [3, 8, 14, 21], [3, 9, 14, 20], [3, 9, 14, 21], [3, 10, 12, 21], [3, 10, 13, 20], [3, 12, 21, 26], [3, 12, 22, 25], [3, 13, 20, 26], [3, 13, 22, 24], [3, 14, 20, 25], [3, 14, 21, 24], [3, 14, 21, 25], [5, 10, 19, 28], [5, 10, 22, 25], [5, 11, 18, 28], [5, 11, 22, 24], [5, 11, 22, 28], [5, 14, 18, 25], [5, 14, 19, 24], [5, 14, 19, 25], [6, 8, 11, 21], [6, 9, 10, 21], [6, 9, 19, 28], [6, 9, 21, 26], [6, 10, 13, 17], [6, 11, 12, 17], [6, 11, 12, 21], [6, 11, 17, 28], [6, 11, 21, 24], [6, 11, 21, 28], [6, 13, 17, 26], [6, 13, 19, 24], [7, 9, 10, 20], [7, 9, 18, 28], [7, 9, 20, 26], [7, 10, 12, 17], [7, 10, 17, 28], [7, 10, 20, 25], [7, 12, 17, 26], [7, 12, 18, 25], [9, 14, 18, 21], [9, 14, 19, 20], [9, 14, 19, 21], [10, 13, 17, 22], [10, 13, 19, 20], [11, 12, 17, 22], [11, 12, 18, 21], [11, 12, 21, 22], [11, 14, 23, 29]]
def ir0 : List Nat := [(p2 1 30720), (p2 2046 1), (p2 63550 2), (p2 65472 1987)]
def ir1 : List Nat := [(p2 1 30720), (p2 2046 1), (p2 63551 30722), (p2 65472 1987)]
def ir2 : List Nat := [(p2 1 30720), (p2 2047 30721), (p2 63550 2), (p2 65472 1987)]
def ir3 : List Nat := [(p2 1 32704), (p2 2046 1), (p2 63550 1986), (p2 65473 30723)]
def ir4 : List Nat := [(p2 1 32704), (p2 2046 1), (p2 63551 30722), (p2 65472 1987)]
def ir5 : List Nat := [(p2 1 32704), (p2 2046 1985), (p2 63550 2), (p2 65473 30723)]
def ir6 : List Nat := [(p2 1 32704), (p2 2046 1985), (p2 63551 30722), (p2 65472 3)]
def ir7 : List Nat := [(p2 1 32704), (p2 2047 30721), (p2 63550 2), (p2 65472 1987)]
def ir8 : List Nat := [(p2 1 32704), (p2 2047 30721), (p2 63550 1986), (p2 65472 3)]
def ir9 : List Nat := [(p2 62 0), (p2 1985 30721), (p2 63489 30722), (p2 65472 1987)]
def ir10 : List Nat := [(p2 62 0), (p2 1985 30721), (p2 63551 30722), (p2 65472 1987)]
def ir11 : List Nat := [(p2 62 0), (p2 2047 30721), (p2 63489 30722), (p2 65472 1987)]
def ir12 : List Nat := [(p2 62 1984), (p2 1985 30721), (p2 63489 32706), (p2 65534 3)]
def ir13 : List Nat := [(p2 62 1984), (p2 1985 30721), (p2 63551 30722), (p2 65472 1987)]
def ir14 : List Nat := [(p2 62 1984), (p2 1985 32705), (p2 63489 30722), (p2 65534 3)]
def ir15 : List Nat := [(p2 62 1984), (p2 1985 32705), (p2 63551 30722), (p2 65472 3)]
def ir16 : List Nat := [(p2 62 1984), (p2 2047 30721), (p2 63489 30722), (p2 65472 1987)]
def ir17 : List Nat := [(p2 62 1984), (p2 2047 30721), (p2 63489 32706), (p2 65472 3)]
def ir18 : List Nat := [(p2 63 30720), (p2 1984 1985), (p2 63489 30722), (p2 65534 3)]
def ir19 : List Nat := [(p2 63 30720), (p2 1984 1985), (p2 63489 32706), (p2 65534 3)]
def ir20 : List Nat := [(p2 63 30720), (p2 1984 1985), (p2 63550 2), (p2 65473 30723)]
def ir21 : List Nat := [(p2 63 30720), (p2 1984 1985), (p2 63550 1986), (p2 65473 30723)]
def ir22 : List Nat := [(p2 63 30720), (p2 1985 30721), (p2 63488 1986), (p2 65534 3)]
def ir23 : List Nat := [(p2 63 30720), (p2 1985 30721), (p2 63550 2), (p2 65472 1987)]
def ir24 : List Nat := [(p2 63 30720), (p2 1985 32705), (p2 63488 1986), (p2 65534 3)]
def ir25 : List Nat := [(p2 63 30720), (p2 1985 32705), (p2 63550 1986), (p2 65472 3)]
def ir26 : List Nat := [(p2 63 30720), (p2 2046 1), (p2 63488 1986), (p2 65473 30723)]
def ir27 : List Nat := [(p2 63 30720), (p2 2046 1), (p2 63489 30722), (p2 65472 1987)]
def ir28 : List Nat := [(p2 63 30720), (p2 2046 1985), (p2 63488 1986), (p2 65473 30723)]
def ir29 : List Nat := [(p2 63 30720), (p2 2046 1985), (p2 63489 32706), (p2 65472 3)]
def ir30 : List Nat := [(p2 63 32704), (p2 1984 1985), (p2 63489 30722), (p2 65534 3)]
def ir31 : List Nat := [(p2 63 32704), (p2 1984 1985), (p2 63550 2), (p2 65473 30723)]
def ir32 : List Nat := [(p2 63 32704), (p2 1985 30721), (p2 63488 1986), (p2 65534 3)]
def ir33 : List Nat := [(p2 63 32704), (p2 1985 30721), (p2 63550 2), (p2 65472 1987)]
def ir34 : List Nat := [(p2 63 32704), (p2 2046 1), (p2 63488 1986), (p2 65473 30723)]
def ir35 : List Nat := [(p2 63 32704), (p2 2046 1), (p2 63489 30722), (p2 65472 1987)]
def ir36 : List Nat := [(p2 1984 1984), (p2 2047 30721), (p2 63489 30722), (p2 63550 3)]
def ir37 : List Nat := [(p2 1984 1984), (p2 2047 30721), (p2 63489 30722), (p2 63550 1987)]
def ir38 : List Nat := [(p2 1984 1984), (p2 2047 30721), (p2 63489 32706), (p2 63550 3)]
def ir39 : List Nat := [(p2 1985 30720), (p2 2046 1), (p2 63488 1986), (p2 63551 30723)]
def ir40 : List Nat := [(p2 1985 30720), (p2 2046 1), (p2 63551 30722), (p2 65472 1987)]
def ir41 : List Nat := [(p2 1985 30720), (p2 2046 1985), (p2 63488 1986), (p2 63551 30723)]
def ir42 : List Nat := [(p2 1985 30720), (p2 2046 1985), (p2 63489 32706), (p2 63550 3)]
def ir43 : List Nat := [(p2 1985 30720), (p2 2046 1985), (p2 63551 30722), (p2 65472 1987)]
def ir44 : List Nat := [(p2 1985 32704), (p2 2046 1), (p2 63488 1986), (p2 63551 30723)]
def ir45 : List Nat := [(p2 1985 32704), (p2 2046 1), (p2 63489 30722), (p2 63550 1987)]
def ir46 : List Nat := [(p2 1985 32704), (p2 2046 1), (p2 63551 30722), (p2 65472 1987)]
def ir47 : List Nat := [(p2 1985 32704), (p2 2046 1985), (p2 63551 30722), (p2 65472 3)]
def ir48 : List Nat := [(p2 2047 30720), (p2 63489 30721), (p2 63550 2), (p2 65472 1987)]
def ir49 : List Nat := [(p2 2047 30720), (p2 63489 30721), (p2 63550 1986), (p2 65472 1987)]
def ir50 : List Nat := [(p2 2047 30720), (p2 63489 32705), (p2 63550 2), (p2 65472 1987)]
def ir51 : List Nat := [(p2 2047 30720), (p2 63489 32705), (p2 63550 1986), (p2 65472 3)]
def ir52 : List Nat := [(p2 2047 30720), (p2 63551 30721), (p2 65473 32706), (p2 65534 1987)]
def initRList : List (List Nat) := [ir0, ir1, ir2, ir3, ir4, ir5, ir6, ir7, ir8, ir9, ir10, ir11, ir12, ir13, ir14, ir15, ir16, ir17, ir18, ir19, ir20, ir21, ir22, ir23, ir24, ir25, ir26, ir27, ir28, ir29, ir30, ir31, ir32, ir33, ir34, ir35, ir36, ir37, ir38, ir39, ir40, ir41, ir42, ir43, ir44, ir45, ir46, ir47, ir48, ir49, ir50, ir51, ir52]
def initCList : List (List Nat) := [[(p2 4228 4228), (p2 19026 19013), (p2 25368 25350), (p2 44395 11591)], [(p2 4228 4228), (p2 19026 19013), (p2 29596 29574), (p2 44395 11591)], [(p2 4228 4228), (p2 23254 23237), (p2 25368 25350), (p2 44395 11591)], [(p2 6342 6340), (p2 12684 12677), (p2 16912 16902), (p2 44395 11591)], [(p2 6342 6340), (p2 16912 16901), (p2 29596 29574), (p2 44395 11591)], [(p2 6342 6340), (p2 19026 19013), (p2 29596 29574), (p2 42281 9479)], [(p2 6342 6340), (p2 19026 19013), (p2 29596 29574), (p2 44395 11591)], [(p2 6342 6340), (p2 21140 21125), (p2 25368 25350), (p2 44395 11591)], [(p2 6342 6340), (p2 21140 21125), (p2 27482 27462), (p2 42281 9479)], [(p2 6342 6340), (p2 25368 25349), (p2 44395 11590), (p2 54965 22151)], [(p2 6342 6340), (p2 25368 25349), (p2 46509 13702), (p2 52851 20039)], [(p2 6342 6340), (p2 27482 27461), (p2 42281 9478), (p2 54965 22151)], [(p2 6342 6340), (p2 27482 27461), (p2 46509 13702), (p2 50737 17927)], [(p2 6342 6340), (p2 29596 29573), (p2 42281 9478), (p2 52851 20039)], [(p2 6342 6340), (p2 29596 29573), (p2 44395 11590), (p2 50737 17927)], [(p2 6342 6340), (p2 29596 29573), (p2 44395 11590), (p2 52851 20039)], [(p2 10570 10564), (p2 21140 21125), (p2 40167 7366), (p2 59193 26375)], [(p2 10570 10564), (p2 21140 21125), (p2 46509 13702), (p2 52851 20039)], [(p2 10570 10564), (p2 23254 23237), (p2 38053 5254), (p2 59193 26375)], [(p2 10570 10564), (p2 23254 23237), (p2 46509 13702), (p2 50737 17927)], [(p2 10570 10564), (p2 23254 23237), (p2 46509 13702), (p2 59193 26375)], [(p2 10570 10564), (p2 29596 29573), (p2 38053 5254), (p2 52851 20039)], [(p2 10570 10564), (p2 29596 29573), (p2 40167 7366), (p2 50737 17927)], [(p2 10570 10564), (p2 29596 29573), (p2 40167 7366), (p2 52851 20039)], [(p2 12684 12676), (p2 16912 16901), (p2 23254 23238), (p2 44395 11591)], [(p2 12684 12676), (p2 19026 19013), (p2 21140 21126), (p2 44395 11591)], [(p2 12684 12676), (p2 19026 19013), (p2 40167 7366), (p2 59193 26375)], [(p2 12684 12676), (p2 19026 19013), (p2 44395 11590), (p2 54965 22151)], [(p2 12684 12676), (p2 21140 21125), (p2 27482 27462), (p2 35939 3143)], [(p2 12684 12676), (p2 23254 23237), (p2 25368 25350), (p2 35939 3143)], [(p2 12684 12676), (p2 23254 23237), (p2 25368 25350), (p2 44395 11591)], [(p2 12684 12676), (p2 23254 23237), (p2 35939 3142), (p2 59193 26375)], [(p2 12684 12676), (p2 23254 23237), (p2 44395 11590), (p2 50737 17927)], [(p2 12684 12676), (p2 23254 23237), (p2 44395 11590), (p2 59193 26375)], [(p2 12684 12676), (p2 27482 27461), (p2 35939 3142), (p2 54965 22151)], [(p2 12684 12676), (p2 27482 27461), (p2 40167 7366), (p2 50737 17927)], [(p2 14798 14788), (p2 19026 19013), (p2 21140 21126), (p2 42281 9479)], [(p2 14798 14788), (p2 19026 19013), (p2 38053 5254), (p2 59193 26375)], [(p2 14798 14788), (p2 19026 19013), (p2 42281 9478), (p2 54965 22151)], [(p2 14798 14788), (p2 21140 21125), (p2 25368 25350), (p2 35939 3143)], [(p2 14798 14788), (p2 21140 21125), (p2 35939 3142), (p2 59193 26375)], [(p2 14798 14788), (p2 21140 21125), (p2 42281 9478), (p2 52851 20039)], [(p2 14798 14788), (p2 25368 25349), (p2 35939 3142), (p2 54965 22151)], [(p2 14798 14788), (p2 25368 25349), (p2 38053 5254), (p2 52851 20039)], [(p2 19026 19012), (p2 29596 29573), (p2 38053 5254), (p2 44395 11591)], [(p2 19026 19012), (p2 29596 29573), (p2 40167 7366), (p2 42281 9479)], [(p2 19026 19012), (p2 29596 29573), (p2 40167 7366), (p2 44395 11591)], [(p2 21140 21124), (p2 27482 27461), (p2 35939 3142), (p2 46509 13703)], [(p2 21140 21124), (p2 27482 27461), (p2 40167 7366), (p2 42281 9479)], [(p2 23254 23236), (p2 25368 25349), (p2 35939 3142), (p2 46509 13703)], [(p2 23254 23236), (p2 25368 25349), (p2 38053 5254), (p2 44395 11591)], [(p2 23254 23236), (p2 25368 25349), (p2 44395 11590), (p2 46509 13703)], [(p2 23254 23236), (p2 29596 29573), (p2 48623 15814), (p2 61307 28487)]]

lemma hfastR : families4Fast true = r4List := by decide +kernel
lemma hfastC : families4Fast false = c4List := by decide +kernel
lemma hinitR : r4List.map (fun rs => (List.range 4).map (fun i => (BoolCheck.rowCylM rs[i]! <<< 6) ||| i)) = initRList := by decide +kernel
lemma hinitC : c4List.map (fun cs => (List.range 4).map (fun i => (BoolCheck.colCylM cs[i]! <<< 6) ||| (i + 4))) = initCList := by decide +kernel

lemma all_run44_of_init
    (hrows : initRList.all (fun ir => initCList.all (fun ic => run44 (ir ++ ic) == false)) = true) :
    (BoolCheck.families4 true).all (fun rs =>
      (BoolCheck.families4 false).all (fun cs => BoolCheck.run44 (BoolCheck.initWires rs cs) == false)) = true := by
  rw [List.all_eq_true]
  intro rs hrs
  rw [List.all_eq_true]
  intro cs hcs
  have hrs' : rs ∈ r4List := hfastR ▸ families4_sub_fast true rs hrs
  have hcs' : cs ∈ c4List := hfastC ▸ families4_sub_fast false cs hcs
  have hir : ((List.range 4).map (fun i => (BoolCheck.rowCylM rs[i]! <<< 6) ||| i)) ∈ initRList :=
    hinitR ▸ List.mem_map_of_mem hrs'
  have hic : ((List.range 4).map (fun i => (BoolCheck.colCylM cs[i]! <<< 6) ||| (i + 4))) ∈ initCList :=
    hinitC ▸ List.mem_map_of_mem hcs'
  have h1 := (List.all_eq_true.mp hrows) _ hir
  have h2 := (List.all_eq_true.mp h1) _ hic
  have hinit_def : ((List.range 4).map (fun i => (BoolCheck.rowCylM rs[i]! <<< 6) ||| i)) ++
      ((List.range 4).map (fun i => (BoolCheck.colCylM cs[i]! <<< 6) ||| (i + 4))) = BoolCheck.initWires rs cs := rfl
  rw [hinit_def, run44_eq] at h2
  exact h2

lemma hrow0 : initCList.all (fun ic => run44 (ir0 ++ ic) == false) = true := by decide +kernel
lemma hrow1 : initCList.all (fun ic => run44 (ir1 ++ ic) == false) = true := by decide +kernel
lemma hrow2 : initCList.all (fun ic => run44 (ir2 ++ ic) == false) = true := by decide +kernel
lemma hrow3 : initCList.all (fun ic => run44 (ir3 ++ ic) == false) = true := by decide +kernel
lemma hrow4 : initCList.all (fun ic => run44 (ir4 ++ ic) == false) = true := by decide +kernel
lemma hrow5 : initCList.all (fun ic => run44 (ir5 ++ ic) == false) = true := by decide +kernel
lemma hrow6 : initCList.all (fun ic => run44 (ir6 ++ ic) == false) = true := by decide +kernel
lemma hrow7 : initCList.all (fun ic => run44 (ir7 ++ ic) == false) = true := by decide +kernel
lemma hrow8 : initCList.all (fun ic => run44 (ir8 ++ ic) == false) = true := by decide +kernel
lemma hrow9 : initCList.all (fun ic => run44 (ir9 ++ ic) == false) = true := by decide +kernel
lemma hrow10 : initCList.all (fun ic => run44 (ir10 ++ ic) == false) = true := by decide +kernel
lemma hrow11 : initCList.all (fun ic => run44 (ir11 ++ ic) == false) = true := by decide +kernel
lemma hrow12 : initCList.all (fun ic => run44 (ir12 ++ ic) == false) = true := by decide +kernel
lemma hrow13 : initCList.all (fun ic => run44 (ir13 ++ ic) == false) = true := by decide +kernel
lemma hrow14 : initCList.all (fun ic => run44 (ir14 ++ ic) == false) = true := by decide +kernel
lemma hrow15 : initCList.all (fun ic => run44 (ir15 ++ ic) == false) = true := by decide +kernel
lemma hrow16 : initCList.all (fun ic => run44 (ir16 ++ ic) == false) = true := by decide +kernel
lemma hrow17 : initCList.all (fun ic => run44 (ir17 ++ ic) == false) = true := by decide +kernel
lemma hrow18 : initCList.all (fun ic => run44 (ir18 ++ ic) == false) = true := by decide +kernel
lemma hrow19 : initCList.all (fun ic => run44 (ir19 ++ ic) == false) = true := by decide +kernel
lemma hrow20 : initCList.all (fun ic => run44 (ir20 ++ ic) == false) = true := by decide +kernel
lemma hrow21 : initCList.all (fun ic => run44 (ir21 ++ ic) == false) = true := by decide +kernel
lemma hrow22 : initCList.all (fun ic => run44 (ir22 ++ ic) == false) = true := by decide +kernel
lemma hrow23 : initCList.all (fun ic => run44 (ir23 ++ ic) == false) = true := by decide +kernel
lemma hrow24 : initCList.all (fun ic => run44 (ir24 ++ ic) == false) = true := by decide +kernel
lemma hrow25 : initCList.all (fun ic => run44 (ir25 ++ ic) == false) = true := by decide +kernel
lemma hrow26 : initCList.all (fun ic => run44 (ir26 ++ ic) == false) = true := by decide +kernel
lemma hrow27 : initCList.all (fun ic => run44 (ir27 ++ ic) == false) = true := by decide +kernel
lemma hrow28 : initCList.all (fun ic => run44 (ir28 ++ ic) == false) = true := by decide +kernel
lemma hrow29 : initCList.all (fun ic => run44 (ir29 ++ ic) == false) = true := by decide +kernel
lemma hrow30 : initCList.all (fun ic => run44 (ir30 ++ ic) == false) = true := by decide +kernel
lemma hrow31 : initCList.all (fun ic => run44 (ir31 ++ ic) == false) = true := by decide +kernel
lemma hrow32 : initCList.all (fun ic => run44 (ir32 ++ ic) == false) = true := by decide +kernel
lemma hrow33 : initCList.all (fun ic => run44 (ir33 ++ ic) == false) = true := by decide +kernel
lemma hrow34 : initCList.all (fun ic => run44 (ir34 ++ ic) == false) = true := by decide +kernel
lemma hrow35 : initCList.all (fun ic => run44 (ir35 ++ ic) == false) = true := by decide +kernel
lemma hrow36 : initCList.all (fun ic => run44 (ir36 ++ ic) == false) = true := by decide +kernel
lemma hrow37 : initCList.all (fun ic => run44 (ir37 ++ ic) == false) = true := by decide +kernel
lemma hrow38 : initCList.all (fun ic => run44 (ir38 ++ ic) == false) = true := by decide +kernel
lemma hrow39 : initCList.all (fun ic => run44 (ir39 ++ ic) == false) = true := by decide +kernel
lemma hrow40 : initCList.all (fun ic => run44 (ir40 ++ ic) == false) = true := by decide +kernel
lemma hrow41 : initCList.all (fun ic => run44 (ir41 ++ ic) == false) = true := by decide +kernel
lemma hrow42 : initCList.all (fun ic => run44 (ir42 ++ ic) == false) = true := by decide +kernel
lemma hrow43 : initCList.all (fun ic => run44 (ir43 ++ ic) == false) = true := by decide +kernel
lemma hrow44 : initCList.all (fun ic => run44 (ir44 ++ ic) == false) = true := by decide +kernel
lemma hrow45 : initCList.all (fun ic => run44 (ir45 ++ ic) == false) = true := by decide +kernel
lemma hrow46 : initCList.all (fun ic => run44 (ir46 ++ ic) == false) = true := by decide +kernel
lemma hrow47 : initCList.all (fun ic => run44 (ir47 ++ ic) == false) = true := by decide +kernel
lemma hrow48 : initCList.all (fun ic => run44 (ir48 ++ ic) == false) = true := by decide +kernel
lemma hrow49 : initCList.all (fun ic => run44 (ir49 ++ ic) == false) = true := by decide +kernel
lemma hrow50 : initCList.all (fun ic => run44 (ir50 ++ ic) == false) = true := by decide +kernel
lemma hrow51 : initCList.all (fun ic => run44 (ir51 ++ ic) == false) = true := by decide +kernel
lemma hrow52 : initCList.all (fun ic => run44 (ir52 ++ ic) == false) = true := by decide +kernel

lemma hrows_all : initRList.all (fun ir => initCList.all (fun ic => run44 (ir ++ ic) == false)) = true := by
  simp only [initRList, List.all_cons, List.all_nil, Bool.and_true, hrow0, hrow1, hrow2, hrow3, hrow4, hrow5, hrow6, hrow7, hrow8, hrow9, hrow10, hrow11, hrow12, hrow13, hrow14, hrow15, hrow16, hrow17, hrow18, hrow19, hrow20, hrow21, hrow22, hrow23, hrow24, hrow25, hrow26, hrow27, hrow28, hrow29, hrow30, hrow31, hrow32, hrow33, hrow34, hrow35, hrow36, hrow37, hrow38, hrow39, hrow40, hrow41, hrow42, hrow43, hrow44, hrow45, hrow46, hrow47, hrow48, hrow49, hrow50, hrow51, hrow52]

end FastCheck


lemma P69733.main_of_tnum (tnum : Nat) (ht : BoolCheck.posM = tnum)
    (hall : (BoolCheck.families4 true).all (fun rs =>
      (BoolCheck.families4 false).all (fun cs => BoolCheck.run44 (BoolCheck.initWires rs cs) == false)) = true) :
    ¬ (∃ gs : List P69733.Gate, gs.length ≤ 8 ∧ P69733.targetSet tnum ∈ gs.foldl P69733.step P69733.FreeSet) := by
  rw [← ht]
  exact P69733.no_eight_gates (by decide +kernel) (by decide +kernel)
    (fun f hf => (P69733.no_nine_formula f hf).1) hall

end PEqualNP.Outside.L_meta_69733

open PEqualNP.Outside.L_meta_69733 in
theorem PEqualNP.Outside.L_meta_69733 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 22456513 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  P69733.main_of_tnum _ (by decide)
    (FastCheck.all_run44_of_init FastCheck.hrows_all)
