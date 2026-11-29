import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61517

namespace CrownAntichain

abbrev Point := Fin 5 × Fin 5

def target : Set Point :=
  {p | Nat.testBit 30235073 (5 * p.1.val + p.2.val) = true}

def row (r : Set (Fin 5)) : Set Point := {p | p.1 ∈ r}

def col (c : Set (Fin 5)) : Set Point := {p | p.2 ∈ c}

theorem rowWitness (i j : Fin 5) (h : i ≠ j) :
    ∃ y, (i, y) ∈ target ∧ (j, y) ∉ target := by
  have hw : ∀ i j : Fin 5, i = j ∨ ∃ y : Fin 5,
      Nat.testBit 30235073 (5 * i.val + y.val) = true ∧
      Nat.testBit 30235073 (5 * j.val + y.val) ≠ true := by decide
  exact (hw i j).resolve_left h

theorem colWitness (i j : Fin 5) (h : i ≠ j) :
    ∃ x, (x, i) ∈ target ∧ (x, j) ∉ target := by
  have hw : ∀ i j : Fin 5, i = j ∨ ∃ x : Fin 5,
      Nat.testBit 30235073 (5 * x.val + i.val) = true ∧
      Nat.testBit 30235073 (5 * x.val + j.val) ≠ true := by decide
  exact (hw i j).resolve_left h

private def chain (a b c : Bool) : Fin 3 :=
  if b && !c then 1 else if a && !b then 2 else 0

private theorem chain_comparable : ∀ a b c d e f : Bool,
    chain a b c = chain d e f →
    ((a = true → d = true) ∧ (b = true → e = true) ∧ (c = true → f = true)) ∨
    ((d = true → a = true) ∧ (e = true → b = true) ∧ (f = true → c = true)) := by
  decide

theorem sourceBound {m : ℕ} (s : Fin m → Set (Fin 5))
    (sep : ∀ i j : Fin 5, i ≠ j → ∃ k, i ∈ s k ∧ j ∉ s k) : 4 ≤ m := by
  classical
  by_contra! hm
  let bit (i : Fin 5) (k : Fin 3) : Bool :=
    if hk : k.val < m then decide (i ∈ s ⟨k.val, hk⟩) else false
  let f (i : Fin 5) : Fin 3 := chain (bit i 0) (bit i 1) (bit i 2)
  have reflects (i j : Fin 5) (hb : ∀ k : Fin 3, bit i k = true → bit j k = true) :
      ∀ k, i ∈ s k → j ∈ s k := by
    intro k hi
    have hk : k.val < 3 := by omega
    simpa [bit, k.isLt] using hb ⟨k.val, hk⟩ (by simp [bit, k.isLt, hi])
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases chain_comparable _ _ _ _ _ _ hij with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · obtain ⟨k, hi, hj⟩ := sep i j hne
      apply hj (reflects i j ?_ k hi)
      intro a
      fin_cases a
      · exact h0
      · exact h1
      · exact h2
    · obtain ⟨k, hj, hi⟩ := sep j i (Ne.symm hne)
      apply hi (reflects j i ?_ k hj)
      intro a
      fin_cases a
      · exact h0
      · exact h1
      · exact h2
  have := Fintype.card_le_of_injective f hf
  simp at this

theorem rowBound {m : ℕ} (r : Fin m → Set (Fin 5))
    (lift : ∀ i j : Fin 5, (∀ k, i ∈ r k → j ∈ r k) →
      ∀ y, (i, y) ∈ target → (j, y) ∈ target) : 4 ≤ m := by
  classical
  apply sourceBound r
  intro i j hij
  obtain ⟨y, hiy, hjy⟩ := rowWitness i j hij
  by_contra! h
  exact hjy (lift i j h y hiy)

theorem colBound {m : ℕ} (c : Fin m → Set (Fin 5))
    (lift : ∀ i j : Fin 5, (∀ k, i ∈ c k → j ∈ c k) →
      ∀ x, (x, i) ∈ target → (x, j) ∈ target) : 4 ≤ m := by
  classical
  apply sourceBound c
  intro i j hij
  obtain ⟨x, hxi, hxj⟩ := colWitness i j hij
  by_contra! h
  exact hxj (lift i j h x hxi)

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

theorem rowListBound (r c : List (Set (Fin 5)))
    (h : MonotoneFrom (r.map row ++ c.map col) target) : 4 ≤ r.length :=
  rowBound r.get (rowMono r c h)

theorem colListBound (r c : List (Set (Fin 5)))
    (h : MonotoneFrom (r.map row ++ c.map col) target) : 4 ≤ c.length :=
  colBound c.get (colMono r c h)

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

theorem oneSideCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hlen : r.length + c.length ≤ 7)
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    (∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ y, (i,y) ∈ t → (j,y) ∈ t) ∨
    (∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ x, (x,i) ∈ t → (x,j) ∈ t) := by
  by_cases hr : r.length ≤ 3
  · exact Or.inl (rowCode3 r c hr h)
  · exact Or.inr (colCode3 r c (by omega) h)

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

theorem mono_support {β : Type*} [DecidableEq (Set β)] (gs : List (Set β × Set β × Bool))
    (A : Set (Set β)) (t : Set β) (ht : t ∈ gs.foldl Step A) :
    ∃ s : Finset (Set β), s.card ≤ gs.length + 1 ∧ (∀ a ∈ s, a ∈ A) ∧
      ∀ p q : β, (∀ a ∈ s, p ∈ a → q ∈ a) → p ∈ t → q ∈ t := by
  obtain ⟨e, rfl, hb, hc, _⟩ := extract gs A t ht
  refine ⟨e.leaves.toFinset, hc, fun a ha => hb a (List.mem_toFinset.mp ha), ?_⟩
  intro p q h
  exact e.mono fun a ha => h a (List.mem_toFinset.mpr ha)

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

def drop {α : Type*} [DecidableEq α] (f : α → Bool) (a : α) : α → Bool :=
  fun b => if b = a then false else f b

def Necessary {α : Type*} [DecidableEq α] (e : Expr α) (active : α → Bool) : Prop :=
  ∀ a ∈ e.leaves, active a = true → value e (drop active a) = false

theorem necessary_of_bad {α : Type*} [DecidableEq α] (e : Expr α) (active : α → Bool)
    (h : ∀ a ∈ e.leaves, active a = true → ∃ f : α → Bool,
      value e f = false ∧ (∀ b ∈ e.leaves, drop active a b = true → f b = true)) :
    Necessary e active := by
  intro a ha hact
  obtain ⟨f, hf, hle⟩ := h a ha hact
  cases hv : value e (drop active a) with
  | false => rfl
  | true =>
    have ht := value_monotone_on e hle hv
    simp [hf] at ht

def on {α : Type*} (active fixed f : α → Bool) : α → Bool :=
  fun a => if active a then f a else fixed a

def Fits {α : Type*} (e : Expr α) (active fixed : α → Bool) (req : Finset α) : Prop :=
  ∀ f : α → Bool, value e (on active fixed f) = true ↔ ∀ a ∈ req, f a = true

private theorem drop_other {α : Type*} [DecidableEq α] (e : Expr α)
    (f : α → Bool) (a : α) (ha : a ∉ e.leaves) : value e (drop f a) = value e f := by
  apply value_congr
  intro b hb
  have hne : b ≠ a := fun h => ha (h ▸ hb)
  simp [drop, hne]

private theorem value_fixed {α : Type*} (e : Expr α) (active fixed f : α → Bool)
    (h : ∀ a ∈ e.leaves, active a = false) : value e (on active fixed f) = value e fixed := by
  apply value_congr
  intro a ha
  simp [on, h a ha]

theorem reduce {α : Type*} [DecidableEq α] (e : Expr α) (active : α → Bool)
    (hn : e.leaves.Nodup) (hpos : value e active = true) (hmin : Necessary e active)
    (fixed : α → Bool) :
    ∃ req : Finset α, (∀ a ∈ req, a ∈ e.leaves ∧ active a = true) ∧ Fits e active fixed req := by
  induction e using CrownBridge.Expr.induct with
  | atom a =>
    change active a = true at hpos
    exact ⟨{a}, by simp [Expr.leaves_atom, hpos], by intro f; simp [value_atom, on, hpos]⟩
  | node inter l r ihl ihr =>
    obtain ⟨hnl, hnr, hsep⟩ := List.nodup_append'.mp hn
    have out_right (a) (ha : a ∈ l.leaves) : a ∉ r.leaves :=
      List.disjoint_left.mp hsep ha
    have out_left (a) (ha : a ∈ r.leaves) : a ∉ l.leaves :=
      fun hb => out_right a hb ha
    have meml (a) (ha : a ∈ l.leaves) : a ∈ (Expr.node inter l r).leaves :=
      List.mem_append_left _ ha
    have memr (a) (ha : a ∈ r.leaves) : a ∈ (Expr.node inter l r).leaves :=
      List.mem_append_right _ ha
    cases inter
    · simp only [value_or, Bool.or_eq_true] at hpos
      have ml : Necessary l active := by
        intro a ha hact
        have hz := hmin a (meml a ha) hact
        cases h : value l (drop active a) with
        | false => rfl
        | true => simp [value_or, h] at hz
      have mr : Necessary r active := by
        intro a ha hact
        have hz := hmin a (memr a ha) hact
        cases h : value r (drop active a) with
        | false => rfl
        | true => simp [value_or, h] at hz
      rcases hpos with hl | hr
      · have hright : ∀ a ∈ r.leaves, active a = false := by
          intro a ha
          cases hact : active a with
          | false => rfl
          | true =>
            have hz := hmin a (memr a ha) hact
            have hw := (drop_other l active a (out_left a ha)).trans hl
            simp [value_or, hw] at hz
        obtain ⟨req, hreq, hfit⟩ := ihl hnl hl ml
        cases hfix : value r fixed with
        | false =>
          refine ⟨req, ?_, ?_⟩
          · intro a ha
            exact ⟨meml a (hreq a ha).1, (hreq a ha).2⟩
          · intro f
            simpa [value_atom, value_or, value_and, value_fixed r active fixed f hright, hfix] using hfit f
        | true =>
          refine ⟨∅, by simp, ?_⟩
          intro f
          simp [value_or, value_fixed r active fixed f hright, hfix]
      · have hleft : ∀ a ∈ l.leaves, active a = false := by
          intro a ha
          cases hact : active a with
          | false => rfl
          | true =>
            have hz := hmin a (meml a ha) hact
            have hw := (drop_other r active a (out_right a ha)).trans hr
            simp [value_or, hw] at hz
        obtain ⟨req, hreq, hfit⟩ := ihr hnr hr mr
        cases hfix : value l fixed with
        | false =>
          refine ⟨req, ?_, ?_⟩
          · intro a ha
            exact ⟨memr a (hreq a ha).1, (hreq a ha).2⟩
          · intro f
            simpa [value_atom, value_or, value_and, value_fixed l active fixed f hleft, hfix] using hfit f
        | true =>
          refine ⟨∅, by simp, ?_⟩
          intro f
          simp [value_or, value_fixed l active fixed f hleft, hfix]
    · simp only [value_and, Bool.and_eq_true] at hpos
      obtain ⟨hl, hr⟩ := hpos
      have ml : Necessary l active := by
        intro a ha hact
        have hw := (drop_other r active a (out_right a ha)).trans hr
        simpa [value_atom, value_or, value_and, hw] using hmin a (meml a ha) hact
      have mr : Necessary r active := by
        intro a ha hact
        have hw := (drop_other l active a (out_left a ha)).trans hl
        simpa [value_atom, value_or, value_and, hw] using hmin a (memr a ha) hact
      obtain ⟨sl, hsl, hfl⟩ := ihl hnl hl ml
      obtain ⟨sr, hsr, hfr⟩ := ihr hnr hr mr
      refine ⟨sl ∪ sr, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact ⟨meml a (hsl a ha).1, (hsl a ha).2⟩
        · exact ⟨memr a (hsr a ha).1, (hsr a ha).2⟩
      · intro f
        simp only [value_and, Bool.and_eq_true, hfl f, hfr f]
        constructor
        · rintro ⟨ha, hb⟩ a hm
          rcases Finset.mem_union.mp hm with hm | hm
          · exact ha a hm
          · exact hb a hm
        · intro h
          exact ⟨fun a ha => h a (Finset.mem_union_left _ ha),
            fun a ha => h a (Finset.mem_union_right _ ha)⟩

theorem required_subset {α : Type*} [DecidableEq α] (e : Expr α)
    {active fixed larger : α → Bool} {req req' : Finset α}
    (h : ∀ a, fixed a = true → larger a = true)
    (hf : Fits e active fixed req) (hf' : Fits e active larger req') : req' ⊆ req := by
  let f : α → Bool := fun a => decide (a ∈ req)
  have hv : value e (on active fixed f) = true := (hf f).mpr (by simp [f])
  have hl : value e (on active larger f) = true := by
    apply value_monotone e _ hv
    intro a ha
    cases hc : active a <;> simp_all only [on, Bool.false_eq_true, ↓reduceIte]
  intro a ha
  simpa [f] using (hf' f).mp hl a ha

end CrownFormula

namespace CrownBlocks

abbrev Code := Fin 5 → Fin 4 → Bool

def EqInactive (f : Code) (i j : Fin 5) : Prop := ∀ k,
  f 0 k = false → f i k = f j k

def SubInactive (f : Code) (i j : Fin 5) : Prop := ∀ k,
  f 0 k = false → f i k = true → f j k = true

def AllInactive (f : Code) (i : Fin 5) : Prop := ∀ k,
  f 0 k = true → f i k = false

def Shape (f : Code) : Prop := ∃ p : Fin 4 → Fin 5, Function.Injective p ∧
  (∀ k, p k ≠ 0) ∧ EqInactive f (p 0) (p 1) ∧
  (EqInactive f (p 2) (p 3) ∨ (SubInactive f (p 2) (p 3) ∧ AllInactive f (p 3)))

abbrev P (i j : Fin 5) : Prop := Nat.testBit 30235073 (5 * i.val + j.val) = true

def Rectangular (r c : Code) : Prop := ∀ i i' j j',
  EqInactive r i i' → EqInactive c j j' → P i j → P i' j' → P i j' ∧ P i' j

def Exceptional (r c : Code) : Prop := ∀ i i' j j',
  EqInactive r i i' → SubInactive c j j' → AllInactive c j' →
  P i j → ¬ P i j' → ¬ P i' j'

private theorem all_positive_block : ∀ i i' j j' : Fin 5,
    i ≠ 0 → i' ≠ 0 → j ≠ 0 → j' ≠ 0 → i ≠ i' → j ≠ j' →
    (P i j → P i' j' → P i j' ∧ P i' j) →
    (P i j' → P i' j → P i j ∧ P i' j') →
    P i j ∧ P i j' ∧ P i' j ∧ P i' j' := by
  decide +kernel

private theorem row_has_missing : ∀ i : Fin 5, i ≠ 0 → ∃ j : Fin 5, j ≠ 0 ∧ ¬ P i j := by
  decide +kernel

private theorem col_has_missing : ∀ j : Fin 5, j ≠ 0 → ∃ i : Fin 5, i ≠ 0 ∧ ¬ P i j := by
  decide +kernel

private theorem row_miss_unique : ∀ i j j' : Fin 5,
    i ≠ 0 → j ≠ 0 → j' ≠ 0 → ¬ P i j → ¬ P i j' → j = j' := by
  decide +kernel

private theorem col_miss_unique : ∀ i i' j : Fin 5,
    i ≠ 0 → i' ≠ 0 → j ≠ 0 → ¬ P i j → ¬ P i' j → i = i' := by
  decide +kernel

private theorem cover_four : ∀ p : Fin 4 → Fin 5, Function.Injective p →
    (∀ k, p k ≠ 0) → ∀ i : Fin 5, i ≠ 0 → i = p 0 ∨ i = p 1 ∨ i = p 2 ∨ i = p 3 := by
  decide +kernel

private theorem full_block {r c : Code} (hrect : Rectangular r c)
    {i i' j j' : Fin 5} (hi : i ≠ 0) (hi' : i' ≠ 0) (hj : j ≠ 0) (hj' : j' ≠ 0)
    (hii : i ≠ i') (hjj : j ≠ j') (hr : EqInactive r i i') (hc : EqInactive c j j') :
    P i j ∧ P i j' ∧ P i' j ∧ P i' j' := by
  apply all_positive_block i i' j j' hi hi' hj hj' hii hjj
  · exact hrect i i' j j' hr hc
  · exact hrect i i' j' j hr (fun k hk => (hc k hk).symm)

theorem impossible {rows cols : Code} (hr : Shape rows) (hc : Shape cols)
    (hrect : Rectangular rows cols) (hex : Exceptional rows cols) : False := by
  obtain ⟨r, hri, hrnz, hr₀, hrs⟩ := hr
  obtain ⟨c, hci, hcnz, hc₀, hcs⟩ := hc
  have r01 : r 0 ≠ r 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hri h)
  have c01 : c 0 ≠ c 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hci h)
  obtain ⟨h00, h01, h10, h11⟩ := full_block hrect (hrnz 0) (hrnz 1) (hcnz 0) (hcnz 1)
    r01 c01 hr₀ hc₀
  rcases hrs with hr₂ | ⟨hrsub, hrall⟩
  · have r23 : r 2 ≠ r 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hri h)
    obtain ⟨h20, _, h30, _⟩ := full_block hrect (hrnz 2) (hrnz 3) (hcnz 0) (hcnz 1)
      r23 c01 hr₂ hc₀
    obtain ⟨i, hinz, hi⟩ := col_has_missing (c 0) (hcnz 0)
    rcases cover_four r hri hrnz i hinz with h | h | h | h
    · exact hi (h ▸ h00)
    · exact hi (h ▸ h10)
    · exact hi (h ▸ h20)
    · exact hi (h ▸ h30)
  · rcases hcs with hc₂ | ⟨hcsub, hcall⟩
    · have c23 : c 2 ≠ c 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hci h)
      obtain ⟨h02, h03, _, _⟩ := full_block hrect (hrnz 0) (hrnz 1) (hcnz 2) (hcnz 3)
        r01 c23 hr₀ hc₂
      obtain ⟨j, hjnz, hj⟩ := row_has_missing (r 0) (hrnz 0)
      rcases cover_four c hci hcnz j hjnz with h | h | h | h
      · exact hj (h ▸ h00)
      · exact hj (h ▸ h01)
      · exact hj (h ▸ h02)
      · exact hj (h ▸ h03)
    · have c23 : c 2 ≠ c 3 := fun h => (by decide : (2 : Fin 4) ≠ 3) (hci h)
      have hlast (i : Fin 5) (hi : i ≠ 0) (hi₀ : P i (c 0)) (hi₁ : P i (c 1)) :
          ¬ P i (c 2) ∨ ¬ P i (c 3) := by
        obtain ⟨j, hjnz, hj⟩ := row_has_missing i hi
        rcases cover_four c hci hcnz j hjnz with h | h | h | h
        · exact False.elim (hj (h ▸ hi₀))
        · exact False.elim (hj (h ▸ hi₁))
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (h ▸ hj)
      have clash {i i' : Fin 5} (hi : i ≠ 0) (hi' : i' ≠ 0) (hii : i ≠ i')
          (heq : EqInactive rows i i') (hz : ¬ P i (c 3)) : False := by
        have hp : P i (c 2) := Classical.byContradiction
          (fun hn => c23 (row_miss_unique i (c 2) (c 3) hi (hcnz 2) (hcnz 3) hn hz))
        have hz' := hex i i' (c 2) (c 3) heq hcsub hcall hp hz
        exact hii (col_miss_unique i i' (c 3) hi hi' (hcnz 3) hz hz')
      rcases hlast (r 0) (hrnz 0) h00 h01 with hz₂ | hz₃
      · rcases hlast (r 1) (hrnz 1) h10 h11 with hz₂' | hz₃'
        · exact r01 (col_miss_unique (r 0) (r 1) (c 2) (hrnz 0) (hrnz 1) (hcnz 2) hz₂ hz₂')
        · exact clash (hrnz 1) (hrnz 0) (Ne.symm r01) (fun k hk => (hr₀ k hk).symm) hz₃'
      · exact clash (hrnz 0) (hrnz 1) r01 hr₀ hz₃

end CrownBlocks

namespace CrownReduced

open CrownBlocks CrownFormula

abbrev Feature := Sum (Fin 4) (Fin 4)

def atCell (rows cols : Code) (i j : Fin 5) : Feature → Bool
  | .inl k => rows i k
  | .inr k => cols j k

def Shadow (side : Code) : Prop := ∀ k, side 0 k = true → ∃ i : Fin 5,
  i ≠ 0 ∧ ∀ l, l ≠ k → side 0 l = true → side i l = true

private theorem isolated : P 0 0 := by decide +kernel
private theorem isolated_row : ∀ i : Fin 5, i ≠ 0 → ¬ P i 0 := by decide +kernel
private theorem isolated_col : ∀ j : Fin 5, j ≠ 0 → ¬ P 0 j := by decide +kernel

private def frozen (rows cols : Code) (i j : Fin 5) : Feature → Bool :=
  fun a => if atCell rows cols 0 0 a then false else atCell rows cols i j a

private theorem frozen_grows (rows cols : Code) {i j j' : Fin 5}
    (h : SubInactive cols j j') : ∀ a, frozen rows cols i j a = true →
      frozen rows cols i j' a = true := by
  intro a ha
  cases a with
  | inl k => exact ha
  | inr k =>
    cases h0 : cols 0 k with
    | false =>
      have hb := h k h0 (by simpa [frozen, atCell, h0] using ha)
      simpa [frozen, atCell, h0] using hb
    | true => simp [frozen, atCell, h0] at ha

private theorem fit_cell {rows cols : Code} {e : CrownBridge.Expr Feature} {req : Finset Feature}
    (hval : ∀ i j, value e (atCell rows cols i j) = true ↔ P i j)
    {i j u v : Fin 5} (hf : Fits e (atCell rows cols 0 0) (frozen rows cols i j) req)
    (hr : EqInactive rows i u) (hc : EqInactive cols j v) :
    P u v ↔ ∀ a ∈ req, atCell rows cols u v a = true := by
  have hon : on (atCell rows cols 0 0) (frozen rows cols i j) (atCell rows cols u v) =
      atCell rows cols u v := by
    funext a
    cases a with
    | inl k =>
      cases h : rows 0 k with
      | false => simpa [on, frozen, atCell, h] using hr k h
      | true => simp [on, atCell, h]
    | inr k =>
      cases h : cols 0 k with
      | false => simpa [on, frozen, atCell, h] using hc k h
      | true => simp [on, atCell, h]
  rw [← hval u v]
  simpa only [hon] using hf (atCell rows cols u v)

private theorem all_needed (e : CrownBridge.Expr Feature) (rows cols : Code)
    (hrow : Shadow rows) (hcol : Shadow cols)
    (hval : ∀ i j, value e (atCell rows cols i j) = true ↔ P i j) :
    Necessary e (atCell rows cols 0 0) := by
  apply necessary_of_bad
  intro a _ ha
  have eval_bad (i j : Fin 5) (hn : ¬ P i j) : value e (atCell rows cols i j) = false := by
    cases hv : value e (atCell rows cols i j) with
    | false => rfl
    | true => exact False.elim (hn ((hval i j).mp hv))
  cases a with
  | inl k =>
    obtain ⟨i, hi, hkeep⟩ := hrow k ha
    refine ⟨atCell rows cols i 0, eval_bad i 0 (isolated_row i hi), ?_⟩
    intro b _ hb
    cases b with
    | inl l =>
      by_cases h : l = k
      · subst l
        simp [drop] at hb
      · exact hkeep l h (by simpa [drop, atCell, h] using hb)
    | inr l => simpa [drop, atCell] using hb
  | inr k =>
    obtain ⟨j, hj, hkeep⟩ := hcol k ha
    refine ⟨atCell rows cols 0 j, eval_bad 0 j (isolated_col j hj), ?_⟩
    intro b _ hb
    cases b with
    | inl l => simpa [drop, atCell] using hb
    | inr l =>
      by_cases h : l = k
      · subst l
        simp [drop] at hb
      · exact hkeep l h (by simpa [drop, atCell, h] using hb)

theorem row_separates (e : CrownBridge.Expr Feature) (rows cols : Code)
    (hval : ∀ i j, value e (atCell rows cols i j) = true ↔ P i j) :
    ∀ i i' : Fin 5, i ≠ i' → ∃ k, rows i k = true ∧ rows i' k = false := by
  intro i i' hne
  obtain ⟨j, hp, hn⟩ := CrownAntichain.rowWitness i i' hne
  by_contra h
  apply hn ((hval i' j).mp ?_)
  apply value_monotone e _ ((hval i j).mpr hp)
  intro a ha
  cases a with
  | inl k =>
    cases hk : rows i' k with
    | false => exact False.elim (h ⟨k, ha, hk⟩)
    | true => exact hk
  | inr k => exact ha

theorem col_separates (e : CrownBridge.Expr Feature) (rows cols : Code)
    (hval : ∀ i j, value e (atCell rows cols i j) = true ↔ P i j) :
    ∀ j j' : Fin 5, j ≠ j' → ∃ k, cols j k = true ∧ cols j' k = false := by
  intro j j' hne
  obtain ⟨i, hp, hn⟩ := CrownAntichain.colWitness j j' hne
  by_contra h
  apply hn ((hval i j').mp ?_)
  apply value_monotone e _ ((hval i j).mpr hp)
  intro a ha
  cases a with
  | inl k => exact ha
  | inr k =>
    cases hk : cols j' k with
    | false => exact False.elim (h ⟨k, ha, hk⟩)
    | true => exact hk

theorem no_crown (e : CrownBridge.Expr Feature) (rows cols : Code)
    (hn : e.leaves.Nodup) (hr : Shape rows) (hc : Shape cols)
    (hrow : Shadow rows) (hcol : Shadow cols)
    (hval : ∀ i j, value e (atCell rows cols i j) = true ↔ P i j) : False := by
  have hpos := (hval 0 0).mpr isolated
  have hmin := all_needed e rows cols hrow hcol hval
  have reduced (i j : Fin 5) : ∃ req : Finset Feature,
      Fits e (atCell rows cols 0 0) (frozen rows cols i j) req := by
    obtain ⟨req, _, hfit⟩ := reduce e (atCell rows cols 0 0) hn hpos hmin (frozen rows cols i j)
    exact ⟨req, hfit⟩
  have same (f : Code) (i : Fin 5) : EqInactive f i i := fun _ _ => rfl
  apply impossible hr hc
  · intro i i' j j' hr₀ hc₀ hp hp'
    obtain ⟨req, hreq⟩ := reduced i j
    have h₀ := (fit_cell hval hreq (same rows i) (same cols j)).mp hp
    have h₁ := (fit_cell hval hreq hr₀ hc₀).mp hp'
    constructor
    · apply (fit_cell hval hreq (same rows i) hc₀).mpr
      intro a ha
      cases a with
      | inl k => exact h₀ _ ha
      | inr k => exact h₁ _ ha
    · apply (fit_cell hval hreq hr₀ (same cols j)).mpr
      intro a ha
      cases a with
      | inl k => exact h₁ _ ha
      | inr k => exact h₀ _ ha
  · intro i i' j j' heq hi _ hp hfail hp'
    obtain ⟨req, hreq⟩ := reduced i j
    obtain ⟨req', hreq'⟩ := reduced i j'
    have hsub := required_subset e (frozen_grows rows cols hi) hreq hreq'
    have h₀ := (fit_cell hval hreq (same rows i) (same cols j)).mp hp
    have h₁ := (fit_cell hval hreq' heq (same cols j')).mp hp'
    apply hfail ((fit_cell hval hreq' (same rows i) (same cols j')).mpr ?_)
    intro a ha
    cases a with
    | inl k => exact h₀ _ (hsub ha)
    | inr k => exact h₁ _ ha

end CrownReduced

namespace CrownFourCode

abbrev Code := Fin 5 → Fin 4 → Bool
def Anti (f : Code) := ∀ i j, i ≠ j → ∃ k, f i k = true ∧ f j k = false
def EqInactive (f : Code) (i j : Fin 5) := ∀ k, f 0 k = false → f i k = f j k
def SubInactive (f : Code) (i j : Fin 5) := ∀ k, f 0 k = false → f i k = true → f j k = true
def AllInactive (f : Code) (j : Fin 5) := ∀ k, f 0 k = true → f j k = false

abbrev B := BitVec 4
def mask (f : Code) (i : Fin 5) : B := BitVec.ofBoolListLE [f i 0, f i 1, f i 2, f i 3]
@[simp] theorem bit (f : Code) (i : Fin 5) (k : Fin 4) : (mask f i).getLsbD k.val = f i k := by
  simp only [mask, BitVec.getLsbD_ofBoolListLE]
  fin_cases k <;> rfl

@[simp] theorem bit_elem (f : Code) (i : Fin 5) (k : Fin 4) : (mask f i)[k.val] = f i k := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact bit f i k

private abbrev Sep (a b : B) := a &&& ~~~b ≠ 0
private abbrev Inc (a b : B) := Sep a b ∧ Sep b a
private def Five (z a b c d : B) := Inc z a ∧ Inc z b ∧ Inc z c ∧ Inc z d ∧
  Inc a b ∧ Inc a c ∧ Inc a d ∧ Inc b c ∧ Inc b d ∧ Inc c d
private theorem five {f : Code} (h : Anti f) : Five (mask f 0) (mask f 1) (mask f 2) (mask f 3) (mask f 4) := by
  have ds (i j : Fin 5) (ij : i ≠ j) : Sep (mask f i) (mask f j) := by
    obtain ⟨k, h₁, h₂⟩ := h i j ij
    intro he
    have hh := congrArg (fun v : B => v.getLsbD k.val) he
    simp [k.isLt, h₁, h₂] at hh
  have inc (i j : Fin 5) (ij : i ≠ j) : Inc (mask f i) (mask f j) := ⟨ds i j ij, ds j i (Ne.symm ij)⟩
  exact ⟨inc 0 1 (by decide), inc 0 2 (by decide), inc 0 3 (by decide), inc 0 4 (by decide),
    inc 1 2 (by decide), inc 1 3 (by decide), inc 1 4 (by decide), inc 2 3 (by decide),
    inc 2 4 (by decide), inc 3 4 (by decide)⟩

private abbrev Two (a : B) := a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 9 ∨ a = 10 ∨ a = 12

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem weight_root : ∀ z : B, ¬ Two z →
    ∀ a : B, Inc z a → ∀ b : B, Inc z b → Inc a b →
    ∀ c : B, Inc z c → Inc a c → Inc b c →
    ∀ d : B, Inc z d → Inc a d → Inc b d → Inc c d → False := by
  decide +kernel

private theorem weight_bits (z a b c d : B) (h : Five z a b c d) :
    Two z ∧ Two a ∧ Two b ∧ Two c ∧ Two d := by
  have first (z a b c d : B) (hx : Five z a b c d) : Two z := by
    by_contra hn
    obtain ⟨za,zb,zc,zd,ab,ac,ad,bc,bd,cd⟩ := hx
    exact weight_root z hn a za b zb ab c zc ac bc d zd ad bd cd
  have rev {u v : B} (hv : Inc u v) : Inc v u := ⟨hv.2, hv.1⟩
  have wz := first z a b c d h
  obtain ⟨za,zb,zc,zd,ab,ac,ad,bc,bd,cd⟩ := h
  exact ⟨wz, first a z b c d ⟨rev za,ab,ac,ad,zb,zc,zd,bc,bd,cd⟩,
    first b z a c d ⟨rev zb,rev ab,bc,bd,za,zc,zd,ac,ad,cd⟩,
    first c z a b d ⟨rev zc,rev ac,rev bc,cd,za,zb,zd,ab,ad,bd⟩,
    first d z a b c ⟨rev zd,rev ad,rev bd,rev cd,za,zb,zc,ab,ac,bc⟩⟩

theorem weight_two (f : Code) (h : Anti f) (i : Fin 5) :
    (Finset.univ.filter (fun k : Fin 4 => f i k = true)).card = 2 := by
  have w := weight_bits _ _ _ _ _ (five h)
  have all : ∀ b : B, Two b → (Finset.univ.filter (fun k : Fin 4 => b.getLsbD k.val = true)).card = 2 := by
    intro b hb
    rcases hb with h|h|h|h|h|h <;> subst b <;> decide
  have wi : Two (mask f i) := by
    fin_cases i <;> first | exact w.1 | exact w.2.1 | exact w.2.2.1 | exact w.2.2.2.1 | exact w.2.2.2.2
  simpa only [bit] using all (mask f i) wi

private abbrev E (z a b : B) := a &&& ~~~z = b &&& ~~~z
private abbrev S (z a b : B) := a &&& ~~~z &&& ~~~b = 0
private abbrev O (z a : B) := a &&& z = 0
private abbrev G (z a b c d : B) := E z a b ∧ (E z c d ∨ (S z c d ∧ O z d) ∨ (S z d c ∧ O z c))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem shape_check : ∀ z : B, Two z →
    ∀ a : B, Two a → Inc z a → ∀ b : B, Two b → Inc z b → Inc a b →
    ∀ c : B, Two c → Inc z c → Inc a c → Inc b c →
    ∀ d : B, Two d → Inc z d → Inc a d → Inc b d → Inc c d →
    G z a b c d ∨ G z a c b d ∨ G z a d b c ∨ G z b c a d ∨ G z b d a c ∨ G z c d a b := by
  decide +kernel

private theorem shape_bits (z a b c d : B) (h : Five z a b c d) :
    G z a b c d ∨ G z a c b d ∨ G z a d b c ∨ G z b c a d ∨ G z b d a c ∨ G z c d a b := by
  obtain ⟨wz,wa,wb,wc,wd⟩ := weight_bits z a b c d h
  obtain ⟨za,zb,zc,zd,ab,ac,ad,bc,bd,cd⟩ := h
  exact shape_check z wz a wa za b wb zb ab c wc zc ac bc d wd zd ad bd cd

private theorem ofE {f : Code} {i j : Fin 5} (h : E (mask f 0) (mask f i) (mask f j)) : EqInactive f i j := by
  intro k hk
  have hb := congrArg (fun v : B => v.getLsbD k.val) h
  simpa [k.isLt, hk] using hb

private theorem ofS {f : Code} {i j : Fin 5} (h : S (mask f 0) (mask f i) (mask f j)) : SubInactive f i j := by
  intro k hk hi
  have hb := congrArg (fun v : B => v.getLsbD k.val) h
  simpa [k.isLt, hk, hi] using hb

private theorem ofO {f : Code} {i : Fin 5} (h : O (mask f 0) (mask f i)) : AllInactive f i := by
  intro k hk
  have hb := congrArg (fun v : B => v.getLsbD k.val) h
  simpa [hk] using hb

def Shape (f : Code) := ∃ p : Fin 4 → Fin 5, Function.Injective p ∧ (∀ k, p k ≠ 0) ∧
  EqInactive f (p 0) (p 1) ∧ (EqInactive f (p 2) (p 3) ∨ (SubInactive f (p 2) (p 3) ∧ AllInactive f (p 3)))

private theorem ofG {f : Code} {i j k l : Fin 5}
    (h : G (mask f 0) (mask f i) (mask f j) (mask f k) (mask f l))
    (hu : Function.Injective (![(i : Fin 5),j,k,l] : Fin 4 → Fin 5))
    (hu' : Function.Injective (![(i : Fin 5),j,l,k] : Fin 4 → Fin 5))
    (hn : ∀ t : Fin 4, (![(i : Fin 5),j,k,l] : Fin 4 → Fin 5) t ≠ 0)
    (hn' : ∀ t : Fin 4, (![(i : Fin 5),j,l,k] : Fin 4 → Fin 5) t ≠ 0) : Shape f := by
  obtain ⟨h₁, h₂ | ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩⟩ := h
  · exact ⟨![i,j,k,l],hu,hn,ofE h₁,Or.inl (ofE h₂)⟩
  · exact ⟨![i,j,k,l],hu,hn,ofE h₁,Or.inr ⟨ofS h₂,ofO h₃⟩⟩
  · exact ⟨![i,j,l,k],hu',hn',ofE h₁,Or.inr ⟨ofS h₂,ofO h₃⟩⟩

theorem shape (f : Code) (h : Anti f) : Shape f := by
  rcases shape_bits _ _ _ _ _ (five h) with h₁|h₁|h₁|h₁|h₁|h₁ <;>
    exact ofG h₁ (by decide) (by decide) (by decide) (by decide)

def Shadow (f : Code) := ∀ k, f 0 k = true → ∃ i : Fin 5, i ≠ 0 ∧
  ∀ l, l ≠ k → f 0 l = true → f i l = true

private def flag (k : Fin 4) : B := (1 : B) <<< k.val
private theorem flag_bit : ∀ k l : Fin 4, (flag k).getLsbD l.val = decide (l = k) := by decide
@[simp] private theorem flag_elem (k l : Fin 4) : (flag k)[l.val] = decide (l = k) := by
  rw [← BitVec.getLsbD_eq_getElem]
  exact flag_bit k l
private abbrev Drop (z m a : B) := z &&& ~~~m &&& ~~~a = 0

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem shadow_check : ∀ z : B, Two z →
    ∀ a : B, Two a → Inc z a → ∀ b : B, Two b → Inc z b → Inc a b →
    ∀ c : B, Two c → Inc z c → Inc a c → Inc b c →
    ∀ d : B, Two d → Inc z d → Inc a d → Inc b d → Inc c d →
    ∀ m : B, (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8) → z &&& m ≠ 0 →
    Drop z m a ∨ Drop z m b ∨ Drop z m c ∨ Drop z m d := by
  decide +kernel

private theorem shadow_bits (z a b c d m : B) (h : Five z a b c d)
    (hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8) (hz : z &&& m ≠ 0) :
    Drop z m a ∨ Drop z m b ∨ Drop z m c ∨ Drop z m d := by
  obtain ⟨wz,wa,wb,wc,wd⟩ := weight_bits z a b c d h
  obtain ⟨za,zb,zc,zd,ab,ac,ad,bc,bd,cd⟩ := h
  exact shadow_check z wz a wa za b wb zb ab c wc zc ac bc d wd zd ad bd cd m hm hz

theorem shadow (f : Code) (hf : Anti f) : Shadow f := by
  intro k hk
  have hm : flag k = 1 ∨ flag k = 2 ∨ flag k = 4 ∨ flag k = 8 := by fin_cases k <;> decide
  have hz : mask f 0 &&& flag k ≠ 0 := by
    intro contr
    have q := congrArg (fun v : B => v.getLsbD k.val) contr
    simp [hk] at q
  have finish (i : Fin 5) (hi : i ≠ 0) (hh : Drop (mask f 0) (flag k) (mask f i)) :
      ∃ i : Fin 5, i ≠ 0 ∧ ∀ l, l ≠ k → f 0 l = true → f i l = true := by
    refine ⟨i,hi,?_⟩
    intro l hl hzero
    have q := congrArg (fun v : B => v.getLsbD l.val) hh
    simpa [flag_bit, hl, l.isLt, hzero] using q
  rcases shadow_bits _ _ _ _ _ _ (five hf) hm hz with h|h|h|h <;> exact finish _ (by decide) h

end CrownFourCode

namespace CrownIndexed

open CrownAntichain CrownBridge

def sources : Set (Set Point) :=
  {t | (∃ a : Set (Fin 5), t = row a) ∨ (∃ a : Set (Fin 5), t = col a)}

noncomputable def coding (s : Fin 4 → Set (Fin 5)) : CrownBlocks.Code :=
  fun i k => @decide (i ∈ s k) (Classical.propDecidable _)

private def leafSet (r c : Fin 4 → Set (Fin 5)) : CrownReduced.Feature → Set Point
  | .inl k => row (r k)
  | .inr k => col (c k)

private theorem atCell_leafSet (r c : Fin 4 → Set (Fin 5)) (i j : Fin 5)
    (a : CrownReduced.Feature) :
    CrownReduced.atCell (coding r) (coding c) i j a = true ↔ (i,j) ∈ leafSet r c a := by
  cases a <;> simp [CrownReduced.atCell, coding, leafSet, row, col]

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

theorem extractIndexedFull (gs : List (Set Point × Set Point × Bool))
    (hg : gs.length ≤ 7) (ht : target ∈ gs.foldl Step sources) :
    ∃ (rows cols : Fin 4 → Set (Fin 5)) (e : Expr CrownReduced.Feature),
      e.leaves.Nodup ∧ e.leaves.length = 8 ∧ ∀ i j, CrownFormula.value e
        (CrownReduced.atCell (coding rows) (coding cols) i j) = true ↔ CrownBlocks.P i j := by
  classical
  obtain ⟨e, he, hsrc, hsize, htight⟩ := extract gs sources target ht
  obtain ⟨rs, cs, hcounts, hcover⟩ := splitSources row col e.leaves.toFinset
    (fun a ha => hsrc a (List.mem_toFinset.mp ha))
  have hmono : MonotoneFrom (rs.map row ++ cs.map col) target := by
    rw [← he]
    intro p q h
    exact e.mono (fun a ha => h a (hcover a (List.mem_toFinset.mpr ha)))
  have hrl : rs.length = 4 := by
    have := rowListBound rs cs hmono
    have := colListBound rs cs hmono
    omega
  have hcl : cs.length = 4 := by
    have := colListBound rs cs hmono
    omega
  obtain ⟨hn, hen⟩ := htight (by omega)
  let r (k : Fin 4) := rs.get (Fin.cast hrl.symm k)
  let c (k : Fin 4) := cs.get (Fin.cast hcl.symm k)
  have hhas (a : Set Point) (ha : a ∈ e.leaves) : ∃ f, leafSet r c f = a := by
    rcases List.mem_append.mp (hcover a (List.mem_toFinset.mpr ha)) with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hs
      exact ⟨Sum.inl (Fin.cast hrl k), by simpa [leafSet, r] using congrArg row hk⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hs
      exact ⟨Sum.inr (Fin.cast hcl k), by simpa [leafSet, c] using congrArg col hk⟩
  let index (a : Set Point) : CrownReduced.Feature :=
    if h : ∃ f, leafSet r c f = a then Classical.choose h else .inl 0
  have hindex (a : Set Point) (ha : a ∈ e.leaves) : leafSet r c (index a) = a := by
    simp only [index, dite_eq_left (hhas a ha)]
    exact Classical.choose_spec (hhas a ha)
  refine ⟨r, c, relabel index e, ?_, ?_, ?_⟩
  · rw [relabel_leaves]
    apply List.Nodup.map_on _ hn
    intro a ha b hb hab
    exact (hindex a ha).symm.trans ((congrArg (leafSet r c) hab).trans (hindex b hb))
  · rw [relabel_leaves, List.length_map]
    omega
  · intro i j
    rw [relabel_value]
    have hmemb := CrownFormula.value_membership e (i,j)
      (CrownReduced.atCell (coding r) (coding c) i j ∘ index) (by
        intro a ha
        exact (atCell_leafSet r c i j (index a)).trans (by rw [hindex a ha]))
    simpa [he, CrownAntichain.target, CrownBlocks.P] using hmemb

theorem extractIndexed (gs : List (Set Point × Set Point × Bool))
    (hg : gs.length ≤ 7) (ht : target ∈ gs.foldl Step sources) :
    ∃ (rows cols : Fin 4 → Set (Fin 5)) (e : Expr CrownReduced.Feature),
      e.leaves.Nodup ∧ ∀ i j, CrownFormula.value e
        (CrownReduced.atCell (coding rows) (coding cols) i j) = true ↔ CrownBlocks.P i j := by
  obtain ⟨r, c, e, hn, _, hv⟩ := extractIndexedFull gs hg ht
  exact ⟨r, c, e, hn, hv⟩

end CrownIndexed

namespace CrownSeven

theorem no_program (gs : List (Set CrownAntichain.Point × Set CrownAntichain.Point × Bool))
    (hg : gs.length ≤ 7)
    (ht : CrownAntichain.target ∈ gs.foldl CrownBridge.Step CrownIndexed.sources) : False := by
  obtain ⟨r, c, e, hn, hv⟩ := CrownIndexed.extractIndexed gs hg ht
  let rows := CrownIndexed.coding r
  let cols := CrownIndexed.coding c
  have hrow := CrownReduced.row_separates e rows cols hv
  have hcol := CrownReduced.col_separates e rows cols hv
  exact CrownReduced.no_crown e rows cols hn (CrownFourCode.shape rows hrow)
    (CrownFourCode.shape cols hcol) (CrownFourCode.shadow rows hrow)
    (CrownFourCode.shadow cols hcol) hv

theorem refutes : ¬ (∃ gs : List (Set CrownAntichain.Point × Set CrownAntichain.Point × Bool),
    gs.length ≤ 7 ∧ CrownAntichain.target ∈ gs.foldl CrownBridge.Step CrownIndexed.sources) := by
  rintro ⟨gs, hg, ht⟩
  exact no_program gs hg ht

theorem literal_refutes : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
    gs.length ≤ 7 ∧
    {p : Fin 5 × Fin 5 | Nat.testBit 30235073 (5 * p.1.val + p.2.val) = true} ∈
      gs.foldl
        (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
          A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
        {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  refutes

end CrownSeven

end PEqualNP.Outside.L_meta_61517

theorem PEqualNP.Outside.L_meta_61517 : ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30235073 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) :=
  PEqualNP.Outside.L_meta_61517.CrownSeven.literal_refutes
