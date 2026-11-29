import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61253

namespace CrownAntichain

abbrev Point := Fin 5 × Fin 5

def row (r : Set (Fin 5)) : Set Point := {p | p.1 ∈ r}

def col (c : Set (Fin 5)) : Set Point := {p | p.2 ∈ c}

def MonotoneFrom (L : List (Set Point)) (t : Set Point) : Prop :=
  ∀ p q : Point, (∀ A ∈ L, p ∈ A → q ∈ A) → p ∈ t → q ∈ t

theorem rowMono (r c : List (Set (Fin 5))) {t : Set Point}
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∀ i j : Fin 5, (∀ k, i ∈ r.get k → j ∈ r.get k) →
    ∀ y, (i,y) ∈ t → (j,y) ∈ t := by
  intro i j hrow y hi
  apply h (i,y) (j,y) _ hi
  intro A hA hp
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k, hkr⟩ := List.mem_iff_get.mp hR
    subst R
    exact hrow k hp
  · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
    exact hp

theorem colMono (r c : List (Set (Fin 5))) {t : Set Point}
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∀ i j : Fin 5, (∀ k, i ∈ c.get k → j ∈ c.get k) →
    ∀ x, (x,i) ∈ t → (x,j) ∈ t := by
  intro i j hcol x hi
  apply h (x,i) (x,j) _ hi
  intro A hA hp
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hA
    exact hp
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k, hkc⟩ := List.mem_iff_get.mp hC
    subst C
    exact hcol k hp

private theorem pad3 {m : ℕ} (s : Fin m → Set (Fin 5)) (hm : m ≤ 3) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ k, i ∈ s k → j ∈ s k := by
  classical
  refine ⟨fun i k => if hk : k.val < m then decide (i ∈ s ⟨k.val, hk⟩)
    else false, ?_⟩
  intro i j h k hi
  have hk : k.val < 3 := by have := k.isLt; omega
  simpa [k.isLt] using h ⟨k.val, hk⟩ (by simp [k.isLt, hi])

theorem rowCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hr : r.length ≤ 3) (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ y, (i,y) ∈ t → (j,y) ∈ t := by
  obtain ⟨code, hcode⟩ := pad3 r.get hr
  exact ⟨code, fun i j hij => rowMono r c h i j (hcode i j hij)⟩

theorem colCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hc : c.length ≤ 3) (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ x, (x,i) ∈ t → (x,j) ∈ t := by
  obtain ⟨code, hcode⟩ := pad3 c.get hc
  exact ⟨code, fun i j hij => colMono r c h i j (hcode i j hij)⟩

end CrownAntichain

namespace CrownBridge

def Child {α : Type*} : α ⊕ Bool → Type
  | .inl _ => Empty
  | .inr _ => Bool

abbrev Expr (α : Type*) := WType (@Child α)

def Expr.atom {α : Type*} (a : α) : Expr α :=
  WType.mk (.inl a) (fun x : Empty => x.elim)

def Expr.node {α : Type*} (i : Bool) (l r : Expr α) : Expr α :=
  WType.mk (.inr i) (fun b : Bool => if b then r else l)

noncomputable def Expr.fold {α γ : Type*} (leaf : α → γ) (join : Bool → γ → γ → γ) : Expr α → γ :=
  WType.rec (motive := fun _ => γ) (fun
    | .inl a, _, _ => leaf a
    | .inr i, _, child => join i (child false) (child true))

@[simp] theorem Expr.fold_atom {α γ : Type*} (leaf : α → γ) (join : Bool → γ → γ → γ)
    (a : α) : Expr.fold leaf join (.atom a) = leaf a := rfl

@[simp] theorem Expr.fold_node {α γ : Type*} (leaf : α → γ) (join : Bool → γ → γ → γ)
    (i : Bool) (l r : Expr α) : Expr.fold leaf join (.node i l r) =
      join i (Expr.fold leaf join l) (Expr.fold leaf join r) := rfl

theorem Expr.induct {α : Type*} {motive : Expr α → Prop}
    (atom : ∀ a, motive (Expr.atom a))
    (node : ∀ i l r, motive l → motive r → motive (Expr.node i l r))
    (e : Expr α) : motive e := by
  induction e with
  | mk label children ih =>
    cases label with
    | inl a =>
      have heq : children = (fun x : Empty => (x.elim : Expr α)) := by
        funext x
        exact x.elim
      rw [heq]
      exact atom a
    | inr i =>
      have heq : Expr.node i (children false) (children true) = WType.mk (.inr i) children := by
        apply congrArg (@WType.mk (α ⊕ Bool) (@Child α) (Sum.inr i))
        funext x
        cases x <;> rfl
      rw [← heq]
      exact node i _ _ (ih false) (ih true)

noncomputable def Expr.leaves {α : Type*} : Expr α → List α :=
  Expr.fold (fun a => [a]) (fun _ l r => l ++ r)

noncomputable def Expr.eval {β : Type*} : Expr (Set β) → Set β :=
  Expr.fold id (fun i l r => if i then l ∩ r else l ∪ r)

theorem Expr.leaves_atom {α : Type*} (a : α) : (Expr.atom a).leaves = [a] := rfl
theorem Expr.leaves_node {α : Type*} (i : Bool) (l r : Expr α) :
    (Expr.node i l r).leaves = l.leaves ++ r.leaves := rfl
theorem Expr.eval_atom {β : Type*} (a : Set β) : (Expr.atom a).eval = a := rfl
theorem Expr.eval_node {β : Type*} (i : Bool) (l r : Expr (Set β)) :
    (Expr.node i l r).eval = (if i then l.eval ∩ r.eval else l.eval ∪ r.eval) := rfl

theorem Expr.mono {β : Type*} (e : Expr (Set β)) {p q : β}
    (h : ∀ s ∈ e.leaves, p ∈ s → q ∈ s) (hp : p ∈ e.eval) : q ∈ e.eval := by
  induction e using CrownBridge.Expr.induct with
  | atom s => exact h s (by simp [Expr.leaves_atom]) hp
  | node j l r hl hr =>
    have h₁ := hl (fun s hs => h s (List.mem_append_left _ hs))
    have h₂ := hr (fun s hs => h s (List.mem_append_right _ hs))
    cases j with
    | false => exact Or.imp h₁ h₂ hp
    | true => exact ⟨h₁ hp.1, h₂ hp.2⟩

noncomputable def Expr.subst {α : Type*} [DecidableEq α] (t a b : α) (i : Bool) : Expr α → Expr α :=
  Expr.fold (fun v => if v = t then .node i (.atom a) (.atom b) else .atom v) Expr.node

theorem Expr.subst_atom {α : Type*} [DecidableEq α] (t a b v : α) (i : Bool) :
    (Expr.atom v).subst t a b i = (if v = t then .node i (.atom a) (.atom b) else .atom v) := rfl
theorem Expr.subst_node {α : Type*} [DecidableEq α] (t a b : α) (i j : Bool) (l r : Expr α) :
    (Expr.node j l r).subst t a b i = .node j (l.subst t a b i) (r.subst t a b i) := rfl

private theorem Expr.subst_eval {β : Type*} [DecidableEq (Set β)] (a b : Set β) (i : Bool)
    (e : Expr (Set β)) (t : Set β) (ht : t = if i then a ∩ b else a ∪ b) :
    (e.subst t a b i).eval = e.eval := by
  induction e using CrownBridge.Expr.induct with
  | atom v =>
    by_cases h : v = t
    · simpa [Expr.subst_atom, Expr.subst_node, h, Expr.eval_atom, Expr.eval_node] using ht.symm
    · simp [Expr.subst_atom, h, Expr.eval_atom]
  | node j l r hl hr => simp only [Expr.subst_node, Expr.eval_node, hl, hr]

private theorem Expr.subst_mem {α : Type*} [DecidableEq α] (e : Expr α) (t a b : α)
    (i : Bool) (x : α) (hx : x ∈ (e.subst t a b i).leaves) :
    (x ∈ e.leaves ∧ x ≠ t) ∨ x = a ∨ x = b := by
  induction e using CrownBridge.Expr.induct with
  | atom v =>
    by_cases hv : v = t
    · simpa [Expr.subst_atom, Expr.subst_node, hv, Expr.leaves_atom, Expr.leaves_node] using Or.inr (a := x = v ∧ x ≠ t)
        (show x = a ∨ x = b by simpa [Expr.subst_atom, Expr.subst_node, hv, Expr.leaves_atom, Expr.leaves_node] using hx)
    · have h : x = v := by simpa [Expr.subst_atom, Expr.subst_node, hv, Expr.leaves_atom, Expr.leaves_node] using hx
      exact Or.inl ⟨by simp [h, Expr.leaves_atom], h ▸ hv⟩
  | node j l r hl hr =>
    rcases List.mem_append.mp hx with hx | hx
    · rcases hl hx with h | h
      · exact .inl ⟨List.mem_append_left _ h.1, h.2⟩
      · exact .inr h
    · rcases hr hx with h | h
      · exact .inl ⟨List.mem_append_right _ h.1, h.2⟩
      · exact .inr h

private theorem Expr.subst_length {α : Type*} [DecidableEq α] (e : Expr α) (t a b : α)
    (i : Bool) : (e.subst t a b i).leaves.length = e.leaves.length + e.leaves.count t := by
  induction e using CrownBridge.Expr.induct with
  | atom v => by_cases h : v = t <;> simp [Expr.subst_atom, Expr.leaves_atom, Expr.leaves_node, h]
  | node j l r hl hr => simp only [Expr.subst_node, Expr.leaves_node, List.length_append,
      List.count_append, hl, hr]; omega

def Step {β : Type*} (A : Set (Set β)) (g : Set β × Set β × Bool) : Set (Set β) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

private theorem nodup_of_card {α : Type*} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset α))).mp h

theorem extract {β : Type*} [DecidableEq (Set β)] (gs : List (Set β × Set β × Bool))
    (A : Set (Set β)) (t : Set β) (ht : t ∈ gs.foldl Step A) :
    ∃ e : Expr (Set β), e.eval = t ∧ (∀ a ∈ e.leaves, a ∈ A) ∧
      e.leaves.toFinset.card ≤ gs.length + 1 ∧
      (e.leaves.toFinset.card = gs.length + 1 →
        e.leaves.Nodup ∧ e.leaves.length = gs.length + 1) := by
  induction gs generalizing A with
  | nil => exact ⟨.atom t, rfl, by simpa [Expr.leaves_atom, Expr.leaves_node] using ht, by simp [Expr.leaves_atom],
      by simp [Expr.leaves_atom]⟩
  | cons g gs ih =>
    obtain ⟨e, he, hbase, hsize, htight⟩ := ih (Step A g) ht
    let v := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases fresh : v ∈ e.leaves ∧ v ∉ A
    · obtain ⟨hv, hn⟩ := fresh
      have hg := hbase v hv
      rcases hg with hg | hg
      · exact (hn hg).elim
      let f := e.subst v g.1 g.2.1 g.2.2
      have hcover : f.leaves.toFinset ⊆ insert g.1 (insert g.2.1 (e.leaves.toFinset.erase v)) := by
        intro x hx
        rcases e.subst_mem v g.1 g.2.1 g.2.2 x (List.mem_toFinset.mp hx) with h | h | h
        · simp [h.1, h.2]
        · simp [h]
        · simp [h]
      have h₁ := Finset.card_le_card hcover
      have h₂ := Finset.card_insert_le g.1 (insert g.2.1 (e.leaves.toFinset.erase v))
      have h₃ := Finset.card_insert_le g.2.1 (e.leaves.toFinset.erase v)
      have hmem : v ∈ e.leaves.toFinset := List.mem_toFinset.mpr hv
      have h₄ := Finset.card_erase_of_mem hmem
      have h₅ := Finset.card_pos.mpr ⟨v,hmem⟩
      have hstep : f.leaves.toFinset.card ≤ e.leaves.toFinset.card + 1 := by omega
      refine ⟨f, (e.subst_eval _ _ _ v rfl).trans he, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · intro x hx
        rcases e.subst_mem v g.1 g.2.1 g.2.2 x hx with h | h | h
        · rcases hbase x h.1 with hx | hx
          · exact hx
          · exact (h.2 hx.2.2).elim
        · exact h ▸ hg.1
        · exact h ▸ hg.2.1
      · simp only [List.length_cons]
        intro h
        obtain ⟨heN,heL⟩ := htight (by omega)
        have hcount := (List.nodup_iff_count_le_one.mp heN) v
        have hlen := e.subst_length v g.1 g.2.1 g.2.2
        change f.leaves.length = _ at hlen
        have hfin := f.leaves.toFinset_card_le
        have hlen' : f.leaves.toFinset.card = f.leaves.length := by omega
        exact ⟨nodup_of_card hlen', by omega⟩
    · refine ⟨e, he, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · intro x hx
        rcases hbase x hx with ha | ha
        · exact ha
        · have heq : x = v := ha.2.2
          subst x
          by_contra h
          exact fresh ⟨hx, h⟩
      · simp only [List.length_cons]
        omega

theorem splitSources {α ρ κ : Type*} [DecidableEq α] (L : ρ → α) (R : κ → α)
    (s : Finset α) (hs : ∀ a ∈ s, (∃ b, a = L b) ∨ (∃ c, a = R c)) :
    ∃ (rows : List ρ) (cols : List κ), rows.length + cols.length ≤ s.card ∧
      ∀ a ∈ s, a ∈ rows.map L ++ cols.map R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], [], by simp, by simp⟩
  | @insert a s hnot ih =>
    obtain ⟨r, c, hnum, hcover⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    rcases hs a (Finset.mem_insert_self _ _) with ⟨v, hv⟩ | ⟨v, hv⟩
    · refine ⟨v::r, c, ?_, ?_⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem hnot]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hv]
        · simpa only [List.map_cons, List.cons_append, List.mem_cons] using
            (Or.inr (a := x = L v) (hcover x hx))
    · refine ⟨r, v::c, ?_, ?_⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem hnot]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hv]
        · rcases List.mem_append.mp (hcover x hx) with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

end CrownBridge

namespace CrownFormula

open CrownBridge

noncomputable def value {α : Type*} (e : Expr α) (f : α → Bool) : Bool :=
  Expr.fold f (fun i l r => if i then l && r else l || r) e

theorem value_atom {α : Type*} (a : α) (f : α → Bool) : value (.atom a) f = f a := rfl
theorem value_or {α : Type*} (l r : Expr α) (f : α → Bool) :
    value (.node false l r) f = (value l f || value r f) := rfl
theorem value_and {α : Type*} (l r : Expr α) (f : α → Bool) :
    value (.node true l r) f = (value l f && value r f) := rfl

theorem value_congr {α : Type*} (e : Expr α) {f g : α → Bool}
    (h : ∀ a ∈ e.leaves, f a = g a) : value e f = value e g := by
  induction e using CrownBridge.Expr.induct with
  | atom a => exact h a (by simp [Expr.leaves_atom])
  | node inter l r ihl ihr =>
    have hl := ihl fun a ha => h a (List.mem_append_left _ ha)
    have hr := ihr fun a ha => h a (List.mem_append_right _ ha)
    cases inter <;> simp only [value_or, value_and, hl, hr]

theorem value_monotone_on {α : Type*} (e : Expr α) {f g : α → Bool}
    (h : ∀ a ∈ e.leaves, f a = true → g a = true)
    (hf : value e f = true) : value e g = true := by
  induction e using CrownBridge.Expr.induct with
  | atom a => exact h a (by simp [Expr.leaves_atom]) hf
  | node inter l r ihl ihr =>
    have hl := ihl fun a ha => h a (List.mem_append_left _ ha)
    have hr := ihr fun a ha => h a (List.mem_append_right _ ha)
    cases inter
    · simp only [value_or, Bool.or_eq_true] at hf ⊢
      exact hf.imp hl hr
    · simp only [value_and, Bool.and_eq_true] at hf ⊢
      exact ⟨hl hf.1, hr hf.2⟩

theorem value_monotone {α : Type*} (e : Expr α) {f g : α → Bool}
    (h : ∀ a, f a = true → g a = true) (hf : value e f = true) : value e g = true :=
  value_monotone_on e (fun a _ => h a) hf

theorem value_membership {β : Type*} (e : Expr (Set β)) (p : β) (f : Set β → Bool)
    (h : ∀ a ∈ e.leaves, f a = true ↔ p ∈ a) : value e f = true ↔ p ∈ e.eval := by
  induction e using CrownBridge.Expr.induct with
  | atom a => exact h a (by simp [Expr.leaves_atom])
  | node inter l r ihl ihr =>
    have hl := ihl fun a ha => h a (List.mem_append_left _ ha)
    have hr := ihr fun a ha => h a (List.mem_append_right _ ha)
    cases inter <;> simp [value_or, value_and, Expr.eval_node, hl, hr]

end CrownFormula

namespace NewSixExtraction

open CrownAntichain CrownBridge

def sources : Set (Set Point) :=
  {t | (∃ a : Set (Fin 5), t = row a) ∨ (∃ a : Set (Fin 5), t = col a)}

abbrev Feature := Sum (Fin 3) (Fin 4)

def atCell (r : Fin 5 → Fin 3 → Bool) (c : Fin 5 → Fin 4 → Bool) (i j : Fin 5) :
    Feature → Bool
  | .inl k => r i k
  | .inr k => c j k

private noncomputable def coding {n : ℕ} (s : Fin n → Set (Fin 5)) : Fin 5 → Fin n → Bool :=
  fun i k => @decide (i ∈ s k) (Classical.propDecidable _)

private def leafSet (r : Fin 3 → Set (Fin 5)) (c : Fin 4 → Set (Fin 5)) : Feature → Set Point
  | .inl k => row (r k)
  | .inr k => col (c k)

private theorem atCell_leafSet (r : Fin 3 → Set (Fin 5)) (c : Fin 4 → Set (Fin 5)) (i j : Fin 5)
    (a : Feature) :
    atCell (coding r) (coding c) i j a = true ↔ (i,j) ∈ leafSet r c a := by
  cases a <;> simp [atCell, coding, leafSet, row, col]

private noncomputable def relabel {α β : Type*} (f : α → β) : Expr α → Expr β :=
  Expr.fold (fun a => .atom (f a)) Expr.node

private theorem relabel_atom {α β : Type*} (f : α → β) (a : α) :
    relabel f (.atom a) = .atom (f a) := rfl
private theorem relabel_node {α β : Type*} (f : α → β) (i : Bool) (l r : Expr α) :
    relabel f (.node i l r) = .node i (relabel f l) (relabel f r) := rfl

private theorem relabel_leaves {α β : Type*} (f : α → β) (e : Expr α) :
    (relabel f e).leaves = e.leaves.map f := by
  induction e using CrownBridge.Expr.induct with
  | atom a => rfl
  | node inter l r hl hr => simp [relabel_node, Expr.leaves_node, hl, hr]

private theorem relabel_value {α β : Type*} (f : α → β) (e : Expr α) (g : β → Bool) :
    CrownFormula.value (relabel f e) g = CrownFormula.value e (g ∘ f) := by
  induction e using CrownBridge.Expr.induct with
  | atom a => rfl
  | node inter l r hl hr => cases inter <;> simp [relabel_node, CrownFormula.value_or, CrownFormula.value_and, hl, hr]

theorem extractTight (t : Set Point) (gs : List (Set Point × Set Point × Bool))
    (hg : gs.length ≤ 6) (ht : t ∈ gs.foldl Step sources)
    (hb : ∀ rs cs : List (Set (Fin 5)),
      MonotoneFrom (rs.map row ++ cs.map col) t → 3 ≤ rs.length ∧ 4 ≤ cs.length) :
    ∃ (rows : Fin 5 → Fin 3 → Bool) (cols : Fin 5 → Fin 4 → Bool) (e : Expr Feature),
      e.leaves.Nodup ∧ e.leaves.length = 7 ∧ ∀ i j, CrownFormula.value e
        (atCell rows cols i j) = true ↔ (i,j) ∈ t := by
  classical
  obtain ⟨e, he, hsrc, hsize, htight⟩ := extract gs sources t ht
  obtain ⟨rs, cs, hcounts, hcover⟩ := splitSources row col e.leaves.toFinset
    (fun a ha => hsrc a (List.mem_toFinset.mp ha))
  have hmono : MonotoneFrom (rs.map row ++ cs.map col) t := by
    rw [← he]
    intro p q h
    exact e.mono (fun a ha => h a (hcover a (List.mem_toFinset.mpr ha)))
  obtain ⟨h₁,h₂⟩ := hb rs cs hmono
  have hrl : rs.length = 3 := by omega
  have hcl : cs.length = 4 := by omega
  obtain ⟨hn, hen⟩ := htight (by omega)
  let r (k : Fin 3) := rs.get (Fin.cast hrl.symm k)
  let c (k : Fin 4) := cs.get (Fin.cast hcl.symm k)
  have hhas (a : Set Point) (ha : a ∈ e.leaves) : ∃ f, leafSet r c f = a := by
    rcases List.mem_append.mp (hcover a (List.mem_toFinset.mpr ha)) with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hs
      exact ⟨Sum.inl (Fin.cast hrl k), by simpa [leafSet, r] using congrArg row hk⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hs
      exact ⟨Sum.inr (Fin.cast hcl k), by simpa [leafSet, c] using congrArg col hk⟩
  let index (a : Set Point) : Feature :=
    if h : ∃ f, leafSet r c f = a then Classical.choose h else .inl 0
  have hindex (a : Set Point) (ha : a ∈ e.leaves) : leafSet r c (index a) = a := by
    simp only [index, dite_eq_left (hhas a ha)]
    exact Classical.choose_spec (hhas a ha)
  refine ⟨coding r, coding c, relabel index e, ?_, ?_, ?_⟩
  · rw [relabel_leaves]
    apply List.Nodup.map_on _ hn
    intro a ha b hb hab
    exact (hindex a ha).symm.trans ((congrArg (leafSet r c) hab).trans (hindex b hb))
  · rw [relabel_leaves, List.length_map]
    omega
  · intro i j
    rw [relabel_value]
    have hmemb := CrownFormula.value_membership e (i,j)
      (atCell (coding r) (coding c) i j ∘ index) (by
        intro a ha
        exact (atCell_leafSet r c i j (index a)).trans (by rw [hindex a ha]))
    simpa only [he] using hmemb

private abbrev Cube := Fin 3 → Bool

private abbrev CubeLE (a b : Cube) : Prop := ∀ k, a k = true → b k = true

private def Opposite (a : Cube) : Finset Cube :=
  Finset.univ.filter fun b => ¬ CubeLE a b ∧ ¬ CubeLE b a

private theorem opposite_card : ∀ a : Cube, (Opposite a).card ≤ 3 := by decide

theorem noCodeOfIsolated (s : Fin 5 → Set (Fin 5)) (i : Fin 5)
    (hinj : Function.Injective s)
    (hiso : ∀ j, j ≠ i → ¬ (s i ⊆ s j) ∧ ¬ (s j ⊆ s i)) :
    ¬ ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ a b, (∀ k, code a k = true → code b k = true) → s a ⊆ s b := by
  rintro ⟨code, href⟩
  have he : Function.Injective code := by
    intro a b hab
    apply hinj
    apply Set.Subset.antisymm
    · apply href
      simp only [hab, imp_self, implies_true]
    · apply href
      simp only [hab, imp_self, implies_true]
  let J := (Finset.univ : Finset (Fin 5)).erase i
  have hcard : (J.image code).card = 4 := by
    rw [Finset.card_image_of_injective _ he]
    simp [J, Finset.card_erase_of_mem]
  have hle : J.image code ⊆ Opposite (code i) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hji := (Finset.mem_erase.mp hj).1
    obtain ⟨h1,h2⟩ := hiso j hji
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h1 (href i j hc),
      fun hc => h2 (href j i hc)⟩
  have hBound := (Finset.card_le_card hle).trans (opposite_card (code i))
  omega

def matrixMask (n : ℕ) (a b : Fin 5) : Bool := Nat.testBit n (5 * a.val + b.val)

def matrixTarget (m : Fin 5 → Fin 5 → Bool) : Set CrownAntichain.Point :=
  {p | m p.1 p.2 = true}

abbrev DistinctNeighborhoods (m : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ a b, a = b ∨ ∃ k, m a k ≠ m b k

abbrev IsolatedNeighborhood (m : Fin 5 → Fin 5 → Bool) (i : Fin 5) : Prop :=
  ∀ j, j = i ∨ (∃ k, m i k = true ∧ m j k = false) ∧
    (∃ k, m j k = true ∧ m i k = false)

theorem noCodeOfIsolatedMatrix (m : Fin 5 → Fin 5 → Bool) (i : Fin 5)
    (hdiff : DistinctNeighborhoods m) (hiso : IsolatedNeighborhood m i) :
    ¬ ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ a b, (∀ k, code a k = true → code b k = true) →
      ∀ k, m a k = true → m b k = true := by
  apply noCodeOfIsolated (fun a => { k | m a k = true }) i
  · intro a b hab
    rcases hdiff a b with h | ⟨k, hk⟩
    · exact h
    · exfalso
      have hh := Set.ext_iff.mp hab k
      change (m a k = true ↔ m b k = true) at hh
      exact hk (Bool.eq_iff_iff.mpr hh)
  · intro j hj
    obtain ⟨⟨k, hik, hjk⟩, ⟨l, hjl, hil⟩⟩ := (hiso j).resolve_left hj
    constructor
    · intro h
      have := h hik
      exact Bool.noConfusion (hjk.symm.trans this)
    · intro h
      have := h hjl
      exact Bool.noConfusion (hil.symm.trans this)

theorem boundsThreeFour (m : Fin 5 → Fin 5 → Bool) (j : Fin 5)
    (hr : DistinctNeighborhoods m) (hc : DistinctNeighborhoods (fun x y => m y x))
    (hj : IsolatedNeighborhood (fun x y => m y x) j)
    (rs cs : List (Set (Fin 5))) (h : MonotoneFrom (rs.map row ++ cs.map col) (matrixTarget m)) :
    3 ≤ rs.length ∧ 4 ≤ cs.length := by
  classical
  constructor
  · let f (a : Fin 5) (k : Fin rs.length) : Bool := decide (a ∈ rs.get k)
    have inj : Function.Injective f := by
      intro a b he
      rcases hr a b with eq | ⟨k,hk⟩
      · exact eq
      · exfalso
        have hbits {x y : Fin 5} (hxy : f x = f y) (i : Fin rs.length)
            (hx : x ∈ rs.get i) : y ∈ rs.get i := by
          have hx' : f x i = true := decide_eq_true hx
          have hy' : f y i = true := (congrFun hxy i).symm.trans hx'
          exact of_decide_eq_true hy'
        have hab := rowMono rs cs h a b (hbits he) k
        have hba := rowMono rs cs h b a (hbits he.symm) k
        exact hk (Bool.eq_iff_iff.mpr ⟨hab, hba⟩)
    have hcard := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    by_contra! hlo
    have hs : rs.length = 0 ∨ rs.length = 1 ∨ rs.length = 2 := by omega
    rcases hs with hs | hs | hs <;> simp [hs] at hcard
  · by_contra! hlo
    exact noCodeOfIsolatedMatrix (fun a b => m b a) j hc hj
      (colCode3 rs cs (by omega) h)

abbrev target : Set Point := matrixTarget (matrixMask 30905409)

theorem extract61253 (gs : List (Set Point × Set Point × Bool)) (hg : gs.length ≤ 6)
    (ht : target ∈ gs.foldl Step sources) :
    ∃ (r : Fin 5 → Fin 3 → Bool) (c : Fin 5 → Fin 4 → Bool) (e : Expr Feature),
      e.leaves.Nodup ∧ e.leaves.length = 7 ∧ ∀ i j, CrownFormula.value e
        (atCell r c i j) = true ↔ (i,j) ∈ target :=
  extractTight target gs hg ht
    (boundsThreeFour (matrixMask 30905409) 1 (by decide) (by decide) (by decide))

end NewSixExtraction

namespace NewSixCodes

abbrev P (i j : Fin 5) : Prop := Nat.testBit 30905409 (5 * i.val + j.val) = true
abbrev Bits := Fin 3 → Bool
abbrev Code := Fin 5 → Bits

abbrev Single (x : Bits) (u : Fin 3) : Prop := ∀ k, x k = true ↔ k = u
abbrev Double (x : Bits) (u v : Fin 3) : Prop := ∀ k, x k = true ↔ k = u ∨ k = v

private abbrev Le (x y : Bits) : Prop := ∀ k, x k = true → y k = true

private abbrev Shape (a b c d e : Bits) : Prop := ∃ u v w : Fin 3,
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
  Single a u ∧ Single c v ∧ Single b w ∧ Double e u v ∧ (Double d u w ∨ Double d v w)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem shape_check : ∀ a b : Bits, ¬ Le a b → ¬ Le b a →
    ∀ c : Bits, ¬ Le c a → ¬ Le b c → ¬ Le c b →
    ∀ d : Bits, ¬ Le d a → ¬ Le d b → ¬ Le d c →
    ∀ e : Bits, ¬ Le e a → ¬ Le b e → ¬ Le e b → ¬ Le e c → ¬ Le d e → ¬ Le e d →
    Shape a b c d e := by
  decide +kernel

theorem row_codes (code : Code)
    (h : ∀ i i', (∀ k, code i k = true → code i' k = true) → ∀ j, P i j → P i' j) :
    ∃ u v w : Fin 3, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      Single (code 0) u ∧ Single (code 2) v ∧ Single (code 1) w ∧
      Double (code 4) u v ∧ (Double (code 3) u w ∨ Double (code 3) v w) := by
  have excluded (i i' : Fin 5) (j : Fin 5) (hp : P i j) (hn : ¬ P i' j) :
      ¬ Le (code i) (code i') := fun hl => hn (h i i' hl j hp)
  exact shape_check (code 0) (code 1)
    (excluded 0 1 0 (by decide) (by decide)) (excluded 1 0 1 (by decide) (by decide))
    (code 2) (excluded 2 0 2 (by decide) (by decide))
    (excluded 1 2 1 (by decide) (by decide)) (excluded 2 1 0 (by decide) (by decide))
    (code 3) (excluded 3 0 1 (by decide) (by decide))
    (excluded 3 1 0 (by decide) (by decide)) (excluded 3 2 1 (by decide) (by decide))
    (code 4) (excluded 4 0 2 (by decide) (by decide))
    (excluded 1 4 1 (by decide) (by decide)) (excluded 4 1 0 (by decide) (by decide))
    (excluded 4 2 3 (by decide) (by decide))
    (excluded 3 4 1 (by decide) (by decide)) (excluded 4 3 4 (by decide) (by decide))

end NewSixCodes

namespace NewSixLca

open CrownBridge CrownFormula

def assign {α : Type*} [DecidableEq α] (u v : α) (f : α → Bool) (a b : Bool) (x : α) : Bool :=
  if x = u then a else if x = v then b else f x

private def gate (i x y : Bool) : Bool := if i then x && y else x || y

private theorem gate_comm (i x y : Bool) : gate i x y = gate i y x := by
  cases i <;> simp [gate, Bool.or_comm, Bool.and_comm]

private theorem value_node {α : Type*} (i : Bool) (l r : Expr α) (f : α → Bool) :
    value (.node i l r) f = gate i (value l f) (value r f) := rfl

private theorem fixedFirst {α : Type*} [DecidableEq α] (e : Expr α) (u v : α)
    (h : u ∉ e.leaves) (f : α → Bool) (a a' b : Bool) :
    value e (assign u v f a b) = value e (assign u v f a' b) := by
  apply value_congr
  intro x hx
  have hxu : x ≠ u := fun h' => h (h' ▸ hx)
  simp [assign, hxu]

private theorem fixedSecond {α : Type*} [DecidableEq α] (e : Expr α) (u v : α)
    (h : v ∉ e.leaves) (f : α → Bool) (a b b' : Bool) :
    value e (assign u v f a b) = value e (assign u v f a b') := by
  apply value_congr
  intro x hx
  have hxv : x ≠ v := fun h' => h (h' ▸ hx)
  simp [assign, hxv]

private theorem fixedBoth {α : Type*} [DecidableEq α] (e : Expr α) (u v : α)
    (hu : u ∉ e.leaves) (hv : v ∉ e.leaves) (f : α → Bool) (a b : Bool) :
    value e (assign u v f a b) = value e (assign u v f false false) :=
  (fixedFirst e u v hu f a false b).trans (fixedSecond e u v hv f false b false)

private theorem and_uses_both {α : Type*} [DecidableEq α] (e : Expr α) (u v : α) (f : α → Bool)
    (h : ∀ a b, value e (assign u v f a b) = (a && b)) : u ∈ e.leaves ∧ v ∈ e.leaves := by
  constructor
  · by_contra ha
    have hh := fixedFirst e u v ha f false true true
    simp [h] at hh
  · by_contra hb
    have hh := fixedSecond e u v hb f true false true
    simp [h] at hh

private theorem one_side (i k z : Bool) (w : Bool → Bool → Bool)
    (h : ∀ a b, gate i (w a b) z = gate k a b) : ∀ a b, w a b = gate k a b := by
  cases i <;> cases z
  · simpa [gate] using h
  · have h0 := h false false
    cases k <;> simp [gate] at h0
  · have h1 := h true true
    cases k <;> simp [gate] at h1
  · simpa [gate] using h

private theorem cross_kind (i k : Bool) (L R : Bool → Bool)
    (h : ∀ a b, gate i (L a) (R b) = gate k a b) : i = k := by
  cases i <;> cases k
  · rfl
  · have h01 : (L false || R true) = false := h false true
    have h10 : (L true || R false) = false := h true false
    have h11 : (L true || R true) = true := h true true
    simp [(Bool.or_eq_false_iff.mp h01).2, (Bool.or_eq_false_iff.mp h10).1] at h11
  · have h01 : (L false && R true) = true := h false true
    have h10 : (L true && R false) = true := h true false
    have h00 : (L false && R false) = false := h false false
    simp [(Bool.and_eq_true_iff.mp h01).1, (Bool.and_eq_true_iff.mp h10).2] at h00
  · rfl

private theorem unique_split {α : Type*} [DecidableEq α] (u : α) (l r : List α)
    (hc : (l ++ r).count u ≤ 1) : (u ∈ l → u ∉ r) ∧ (u ∈ r → u ∉ l) := by
  have neither (hl : u ∈ l) (hr : u ∈ r) : False := by
    have hL := List.count_pos_iff.mpr hl
    have hR := List.count_pos_iff.mpr hr
    rw [List.count_append] at hc
    omega
  exact ⟨neither, fun hr hl => neither hl hr⟩

theorem no_and_or {α : Type*} [DecidableEq α] (e : Expr α) (u v : α) (_hne : u ≠ v)
    (hu : e.leaves.count u ≤ 1) (hv : e.leaves.count v ≤ 1) (f g : α → Bool)
    (hand : ∀ a b, value e (assign u v f a b) = (a && b))
    (hor : ∀ a b, value e (assign u v g a b) = (a || b)) : False := by
  revert hu hv hand hor
  induction e using Expr.induct with
  | atom a =>
    intro _ _ hand _
    obtain ⟨hu, hv⟩ := and_uses_both _ u v f hand
    simp only [Expr.leaves_atom, List.mem_singleton] at hu hv
    exact _hne (hu.trans hv.symm)
  | node i l r ihl ihr =>
    intro hu hv hand hor
    obtain ⟨hU, hV⟩ := and_uses_both _ u v f hand
    simp only [Expr.leaves_node] at hu hv hU hV
    obtain ⟨huL, huR⟩ := unique_split u l.leaves r.leaves hu
    obtain ⟨hvL, hvR⟩ := unique_split v l.leaves r.leaves hv
    have count_l_u : l.leaves.count u ≤ 1 := by rw [List.count_append] at hu; omega
    have count_l_v : l.leaves.count v ≤ 1 := by rw [List.count_append] at hv; omega
    have count_r_u : r.leaves.count u ≤ 1 := by rw [List.count_append] at hu; omega
    have count_r_v : r.leaves.count v ≤ 1 := by rw [List.count_append] at hv; omega
    have passL (w : α → Bool) (k : Bool) (hru : u ∉ r.leaves) (hrv : v ∉ r.leaves)
        (h : ∀ a b, value (.node i l r) (assign u v w a b) = gate k a b) :
        ∀ a b, value l (assign u v w a b) = gate k a b := by
      apply one_side i k (value r (assign u v w false false))
      intro a b
      simpa only [value_node, fixedBoth r u v hru hrv w a b] using h a b
    have passR (w : α → Bool) (k : Bool) (hlu : u ∉ l.leaves) (hlv : v ∉ l.leaves)
        (h : ∀ a b, value (.node i l r) (assign u v w a b) = gate k a b) :
        ∀ a b, value r (assign u v w a b) = gate k a b := by
      apply one_side i k (value l (assign u v w false false))
      intro a b
      rw [gate_comm i]
      simpa only [value_node, fixedBoth l u v hlu hlv w a b] using h a b
    have crossLR (w : α → Bool) (k : Bool) (hru : u ∉ r.leaves) (hlv : v ∉ l.leaves)
        (h : ∀ a b, value (.node i l r) (assign u v w a b) = gate k a b) : i = k := by
      apply cross_kind i k (fun a => value l (assign u v w a false))
        (fun b => value r (assign u v w false b))
      intro a b
      simpa only [value_node, fixedFirst r u v hru w a false b,
        fixedSecond l u v hlv w a b false] using h a b
    have crossRL (w : α → Bool) (k : Bool) (hlu : u ∉ l.leaves) (hrv : v ∉ r.leaves)
        (h : ∀ a b, value (.node i l r) (assign u v w a b) = gate k a b) : i = k := by
      apply cross_kind i k (fun b => value l (assign u v w false b))
        (fun a => value r (assign u v w a false))
      intro b a
      rw [gate_comm k]
      simpa only [value_node, fixedFirst l u v hlu w a false b,
        fixedSecond r u v hrv w a b false] using h a b
    rcases List.mem_append.mp hU with hUL | hUR
    · rcases List.mem_append.mp hV with hVL | hVR
      · exact ihl count_l_u count_l_v (passL f true (huL hUL) (hvL hVL) hand)
          (passL g false (huL hUL) (hvL hVL) hor)
      · have hi := crossLR f true (huL hUL) (hvR hVR) hand
        have hj := crossLR g false (huL hUL) (hvR hVR) hor
        simp [hi] at hj
    · rcases List.mem_append.mp hV with hVL | hVR
      · have hi := crossRL f true (huR hUR) (hvL hVL) hand
        have hj := crossRL g false (huR hUR) (hvL hVL) hor
        simp [hi] at hj
      · exact ihr count_r_u count_r_v (passR f true (huR hUR) (hvR hVR) hand)
          (passR g false (huR hUR) (hvR hVR) hor)

end NewSixLca

namespace NewSixFinish

open NewSixExtraction CrownFormula

private def base (c : Fin 5 → Fin 4 → Bool) (j : Fin 5) : Feature → Bool
  | .inl _ => false
  | .inr k => c j k

private abbrev input (u v : Fin 3) (c : Fin 5 → Fin 4 → Bool) (j : Fin 5) (a b : Bool) :=
  NewSixLca.assign (Sum.inl u : Feature) (.inl v) (base c j) a b

private theorem readOnce {α : Type*} [DecidableEq α] (e : CrownBridge.Expr α)
    (hn : e.leaves.Nodup) (z : α) : e.leaves.count z ≤ 1 :=
  (List.nodup_iff_count_le_one.mp hn) z

private theorem matchCell (r : NewSixCodes.Code) (c : Fin 5 → Fin 4 → Bool)
    (u v : Fin 3) (i j : Fin 5) (a b : Bool)
    (hr : ∀ k, (if k = u then a else if k = v then b else false) = r i k) :
    input u v c j a b = atCell r c i j := by
  funext f
  cases f with
  | inl k => simpa [input, NewSixLca.assign, base, atCell] using hr k
  | inr k => simp [input, NewSixLca.assign, base, atCell]

theorem impossible (r : NewSixCodes.Code) (c : Fin 5 → Fin 4 → Bool)
    (e : CrownBridge.Expr Feature) (hn : e.leaves.Nodup)
    (he : ∀ i j, value e (atCell r c i j) = true ↔ NewSixCodes.P i j) : False := by
  have hrefl (i i' : Fin 5) (hle : ∀ k, r i k = true → r i' k = true)
      (j : Fin 5) (hp : NewSixCodes.P i j) : NewSixCodes.P i' j := by
    apply (he i' j).1
    apply value_monotone e _ ((he i j).2 hp)
    intro f
    cases f with
    | inl k => exact hle k
    | inr _ => exact id
  obtain ⟨u, v, w, huv, _, _, hA, hC, _, hE, _⟩ := NewSixCodes.row_codes r hrefl
  have evalCell (i j : Fin 5) : value e (atCell r c i j) =
      Nat.testBit 30905409 (5 * i.val + j.val) := Bool.eq_iff_iff.mpr (he i j)
  have A (j : Fin 5) : input u v c j true false = atCell r c 0 j := by
    apply matchCell
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [hA k]
    by_cases h : k = u <;> simp [h]
  have C (j : Fin 5) : input u v c j false true = atCell r c 2 j := by
    apply matchCell
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [hC k]
    by_cases h : k = u
    · subst k
      simp [huv]
    · simp [h]
  have E (j : Fin 5) : input u v c j true true = atCell r c 4 j := by
    apply matchCell
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [hE k]
    by_cases h : k = u <;> simp [h]
  have zero (j : Fin 5) (hz : ¬ NewSixCodes.P 1 j) :
      value e (input u v c j false false) = false := by
    cases h : value e (input u v c j false false) with
    | false => rfl
    | true =>
      exfalso
      apply hz ((he 1 j).1 (value_monotone e ?_ h))
      intro f
      cases f with
      | inl k => simp [input, NewSixLca.assign, base]
      | inr k => exact id
  have hand : ∀ a b, value e (input u v c 4 a b) = (a && b) := by
    intro a b
    cases a <;> cases b
    · exact zero 4 (by decide)
    · rw [C, evalCell]; decide
    · rw [A, evalCell]; decide
    · rw [E, evalCell]; decide
  have hor : ∀ a b, value e (input u v c 0 a b) = (a || b) := by
    intro a b
    cases a <;> cases b
    · exact zero 0 (by decide)
    · rw [C, evalCell]; decide
    · rw [A, evalCell]; decide
    · rw [E, evalCell]; decide
  exact NewSixLca.no_and_or e (.inl u) (.inl v) (fun h => huv (Sum.inl.inj h))
    (readOnce e hn _) (readOnce e hn _)
    (base c 4) (base c 0) hand hor

end NewSixFinish
end PEqualNP.Outside.L_meta_61253

open PEqualNP.Outside.L_meta_61253

theorem PEqualNP.Outside.L_meta_61253 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30905409 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hg, ht⟩
  obtain ⟨r, c, e, hn, _, he⟩ := NewSixExtraction.extract61253 gs hg ht
  exact NewSixFinish.impossible r c e hn he

