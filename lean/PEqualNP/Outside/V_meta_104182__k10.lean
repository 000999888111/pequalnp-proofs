import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_104182__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffff0fffcfff0) 64) 0xffffff8088880000
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c
def fT : BFn 7 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [3, 4, 5, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 80, 81, 81, 81, 81, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 19, 68, 69, 70, 23, 39, 71, 40, 72, 41, 73, 42, 74, 27, 43, 75, 44, 76, 45, 77, 46, 78, 31, 47, 79, 48, 19, 49, 19, 50, 82, 52, 84, 23, 53, 85, 23, 54, 86, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 40, 48, 41, 49, 42, 50, 39, 43, 51, 44, 52, 100, 39, 45, 53, 101, 39, 46, 54, 102, 68, 72, 69, 73, 70, 74, 82, 71, 75, 83, 82, 84, 88, 112, 83, 85, 89, 113, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x38e3c, 0x38c1f1cc3c3c3c3b, 0x99ccebc71e1c6078, 0xe60e0e0e0dcce675], fw [0x3f004, 0x7f0f11f0e4e4e4eb, 0xe1f0f3f8001f8780, 0xf870707071f0f879], fw [0x9248, 0x895ffe40ff00ff03, 0xfe00fc00000007ff, 0x7f807f81ff007e], fw [0x12491, 0x12a22295ffff0003, 0xffff000000000000, 0x7fff8001ffff80], fw [0x2493f, 0xe404452afffffffc, 0x804022001fe00000, 0x7ffffffe000000], fw [0x3ffe2, 0xfffff49494955, 0x2a9541ffe00007ff, 0xff80000000000000], fw [0x3ffff, 0xfff8880092929282, 0x552a9dfffffff800, 0x0]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 16
  | 5 => 226
  | 6 => 1123
  | 7 => 942
  | 8 => 67
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff8e3f7b9d]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xd3712f7eb2b5cba8, 0xb1de9c02a4249b92, 0x97e1dc80930ce460, 0x7392e2f76e884fb2, 0x66736bb059310abf, 0x41fa4d053e874e2b, 0x359f8ce225a44a0b, 0x1a4c5d0c098d922f]]
def HTl5 : List ℕ := [fw [0x3f18349e3e8df136, 0x3e8472193e696c1b, 0x3de3ae0d3dd3a638, 0x3d360cd73c6902c1, 0x3a5325ce3a2bd6e5, 0x3a29b74137b8fb4f, 0x35d2f0b432915aed, 0x3290c4cc31c0982a, 0x31a375143164fad2, 0x312bfd1430e58522, 0x2d0a3ffa2c4bc1dd, 0x2af9fd6228f98d51, 0x28f8dad728cfa69c, 0x28c5a5df283d86a9, 0x27e0c32927a2e937, 0x27634a87261915d8, 0x24a120e3245e9282, 0x236cde3a235a3e1d, 0x2321b80022b454fc, 0x1fff6c841ffcc324, 0x1ec205501b180052, 0x1adc265d1a0b310d, 0x1778893b16927c37, 0x14a2fd1314058a61, 0x13361fac123c6533, 0x11114737110f04da, 0xffc7eba0e5afaf2, 0xdab55370bef4a81, 0xbc0ed820828510c, 0x7f2506505a3d646, 0x3b6b11902aa5853, 0x27352020093e1af], fw [0x8beb6504894d00e6, 0x88c01f0888b5b09e, 0x883407de875cd838, 0x8624093e85e3ce54, 0x859888d184889c73, 0x845eea118155fc79, 0x80b7fd5d8084502c, 0x805dbecd7f619099, 0x7e0a15277b295729, 0x760d57c67392e2f7, 0x714f605270c94791, 0x702e6d506f25a795, 0x6f01f41a6e292566, 0x6d6018b66c61b6dc, 0x6c19d7536bb13a62, 0x6906993e687131b9, 0x657ca16264afd2b1, 0x63fc05f963f3b2cc, 0x63c94b236087890e, 0x5dfe73825c176000, 0x5be721f75b6446b9, 0x5ad7a1b8595c049f, 0x59208bf95892a84f, 0x5582dd43548af675, 0x5431c30953ac60a8, 0x4faec6ba4e9d789f, 0x4ca0e1de46629347, 0x457b479444c970d7, 0x43a8a5244331d81e, 0x4252033842060e67, 0x41bfd895416566a2, 0x3fe0a7983f770886], fw [0xd4b0029bd427aaa6, 0xd2dba0cbd1968490, 0xcfb76312ceb9c679, 0xce351a22cded89f6, 0xcdbbdae6cd2e3dfd, 0xc8e4e5c5c8288016, 0xc7320a41c40df51f, 0xc1820b74c140df98, 0xc115a8f3beb1df16, 0xbe68bc65bcfd58f1, 0xbcbe10c5bbc0551e, 0xbaf4d3febaa075b3, 0xb7cbe9f7b661a6ab, 0xb56abcdab500eb3b, 0xb4534b41b149451e, 0xae89522aae3e7296, 0xae0ded2fac292afb, 0xabb87dd0ab849de2, 0xab62bcf7aae9af83, 0xaa0ae13da94f8d0f, 0xa6e46047a6a7867d, 0xa6070b1ba5bc770d, 0xa37dffbea35b8818, 0xa0d12c6f9e6cf3dd, 0x9d5ea42d9ccc7e1d, 0x9a9e395b99f5318b, 0x983108b395bf22f5, 0x954d99e193f7c994, 0x934f11bc91eed9ab, 0x90d3f5858f92dbb6, 0x8e51c57a8e125e9a, 0x8da3c7738ca590cc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfb925062f95382ec, 0xf75d0ef4f3ed4e3c, 0xf2fc0fc5f2867fab, 0xf103684bf09b7404, 0xef50a56bef15d0af, 0xeee0f984ee09c9de, 0xebb535e0eb9ecd9c, 0xeb43cd4fead33da8, 0xe9097ffce8f94a02, 0xe87de68ee8650d51, 0xe6842250e4073044, 0xe3cf77cde1c1823d, 0xe1c028a2dcd2ee02, 0xdba3a027db5e6f47, 0xd99e1970d7c41f12, 0xd78fc3dfd751ce08, 0xd714e884d5ca1343]]
def HTl6 : List ℕ := [fw [0xe58570c0df9612b, 0xde2d94d0da64cb7, 0xd9d884a0d6f2b4b, 0xd54104c0d0132c8, 0xc988dd00c9022eb, 0xc694f290c2de946, 0xc20c9720bd5d7ed, 0xbcdd88c0bc4ab9c, 0xbc0ed820b9ed572, 0xb65d9460abea4d0, 0xabb53840abb3bf1, 0x96aec62095afb3d, 0x91cb38208701b63, 0x84b37da082e089a, 0x817ffb40703c6f3, 0x6f3960506e177ff, 0x6d398f80684fd7e, 0x65e020205de7e58, 0x5943dc805760b58, 0x51b047805004065, 0x4ff0f7a04f3b035, 0x4b21eb90414dc3e, 0x400b1d803fe90f6, 0x3d5226903d3f17e, 0x3b86d90034b1804, 0x2e8c8d502df86e0, 0x2aa8a710231f976, 0x2169a55020adfce, 0x207db4f010eec9b, 0xd9e9e400cb604b, 0xc3620600a848ed, 0x9fa311002ceda3], fw [0x1d0a7e771c85b0e4, 0x1c5e39591c094393, 0x1be0cf7d1b9dd872, 0x1b9409bd1b526aa5, 0x1b415ea71b3f1dbd, 0x1b3f12b91b328b66, 0x1af701aa1a42c933, 0x1a2df9af1a021188, 0x19b1c7ab1988c670, 0x197e8fdc188ffe89, 0x18860ce01885508d, 0x187b1b48186b6064, 0x1848e3c7175cc1b2, 0x175ac34c173e14cb, 0x1700f092163ba03a, 0x1566803e153fc351, 0x1452bb65144677f3, 0x1443d8f8142a7189, 0x141c71ed14130d4c, 0x13b76792137d7949, 0x1373482812cba28c, 0x12b4490d12b3b50f, 0x12a87f47129392d5, 0x12863a8f12597b3d, 0x1258b0c8122e50f0, 0x1213277c120e1cb6, 0x11fb097c11e73ef7, 0x1160214c10ad499a, 0x1008401c0ffc7eba, 0xff9f65d0fc21a33, 0xfbc46bf0fb6daff, 0xf6e80b40f0fc1e7], fw [0x2c05e9a62b8535bb, 0x2b222bb32b1df9ec, 0x2afb4b862af35cc4, 0x2a3c6ca42a0932ab, 0x28b3810428aa2469, 0x28a424d628a2c882, 0x2865e22c285e9504, 0x280396f827b8f921, 0x27a411f7278b4738, 0x27855ca92717cf52, 0x26f9192126d8b119, 0x26d13ef2265dc740, 0x26593b692640220b, 0x263414de25928d1f, 0x254eede725325356, 0x251afbc224f03253, 0x24bf320e24a47b87, 0x2474804723b0e7e0, 0x23850ef8237c832b, 0x2349675b22d7958a, 0x2232e99a221f1e14, 0x21c01d0b208a76f7, 0x206db3a9205ce400, 0x20325e252011946c, 0x1fdf3ff41fa8476b, 0x1fa65eb61f9ef582, 0x1f929c3e1f4dc837, 0x1f3b527f1ef67864, 0x1ec3c4c71eabf546, 0x1e8462201e105ca1, 0x1e021e021dbe5226, 0x1db763391d4acff1], fw [0x3dd581833dc3e4dc, 0x3db4cf643d644ddc, 0x3d27d94a3d214d79, 0x3d0cea4f3ca3a9d1, 0x3b79dd3e3b45ab4c, 0x3b445d253af6c519, 0x3a63e8913a29b741, 0x3a06338039a718cd, 0x398567bd397de1cc, 0x387381d137d4908e, 0x37b6b00a37b52805, 0x378fafe0377d10ce, 0x37578cf436fc82b5, 0x366852ed362fd232, 0x35ccf461355b4af0, 0x352dbb523442053e, 0x341f2d2933f82860, 0x33dd2262333eb503, 0x331b10cc32b20466, 0x32956ffb32663fd0, 0x31b60ee83110da63, 0x30d7efa630a08049, 0x309bfa72307ef9ee, 0x304f01cd3026f047, 0x2fa161d32f9fab5d, 0x2f6ce9242f0f5b63, 0x2f0f3a902ec801fa, 0x2e9ec82f2decff2b, 0x2dbf3c3f2db41738, 0x2da771212c7acbcd, 0x2c5b904a2c215db2, 0x2c1bd2792c157bd0], fw [0x4a2fbb544a1741b6, 0x4965da55494fa41f, 0x492016ef4916c24c, 0x49169dd248ca2fca, 0x48c7b6a048c4867e, 0x487cb14a48413c0f, 0x48240f1c47e69590, 0x4791a1da4770e235, 0x4769d2ce4717c20c, 0x47131d9a46cd9c88, 0x46c688c246a1e367, 0x45a6303c4533cabe, 0x4530b2e545227d01, 0x44a5a0c844803050, 0x447d62fe4401166f, 0x43b0fccc4392693c, 0x438b98b04387ca34, 0x433b6db44322311d, 0x42f87ebb42c5608c, 0x42a6573c426ebdfe, 0x424e83804214c943, 0x420bc9c9420264b0, 0x4170942d416b0a1b, 0x412f76984108ad56, 0x410297fd40f1e0fa, 0x40d3564040bcaf1e, 0x40b2122340a8a6ac, 0x407a296b3fd6effb, 0x3f85b7173f7d1362, 0x3ef753773ed5862f, 0x3ea1a8ea3e847219, 0x3e3051aa3e0088cb], fw [0x587a5097576139a8, 0x574f329b572b0139, 0x56ca9d5d56c4e0ca, 0x563b966856363993, 0x561a4b3256195505, 0x56028c6255f20cc6, 0x55ed588755dbfb03, 0x55c1581d558145ef, 0x54eb5856548dba78, 0x5473b11653e60009, 0x538c39c25388515d, 0x52915e3e528ace28, 0x52611bc652534205, 0x51e8a66651e05e52, 0x511a02e850a72baa, 0x5075a18e5060ddf6, 0x4ffb93af4f5cba7b, 0x4f59813c4f347fe8, 0x4f32c6e74f033eb4, 0x4ef3974c4ec74378, 0x4e92f87c4e8cdd1a, 0x4e8a81624e66f53f, 0x4e5ff0824e2c4b73, 0x4e065e964d59c8af, 0x4d0e20be4ceb5a24, 0x4c9aba914c8f4498, 0x4c7a8ec84c60ff07, 0x4c3d1a7a4c12fe43, 0x4c0c46dc4be00c0a, 0x4bb552a14b754a68, 0x4b652fc44b0167a1, 0x4a69e7874a4abf55], fw [0x66884fe66683ab37, 0x665836896644b9d5, 0x663fbf6266333a68, 0x6629b3a1661e2d42, 0x659f41e065411b27, 0x6527df23651117ec, 0x650ba92c6505a5ec, 0x64dc822f6485a18f, 0x64560bb763b5be83, 0x6357f79463034215, 0x62f3ad8f62ead3c0, 0x62e35103629bed3f, 0x6227e10e61f9fb49, 0x61f6fc6961f51cc2, 0x61b3e6dd61a661be, 0x6151437160c84ba8, 0x608be7275fff7200, 0x5fa7fe4f5f6ac119, 0x5f609b785f3c99a3, 0x5f0ab33b5efe7417, 0x5e933b925e3e5b3e, 0x5e397a2f5d9760df, 0x5d8f85cf5cef8e4a, 0x5cdc064c5cdb37a7, 0x5c53f72f5c247147, 0x5bf838d75b6612c7, 0x5b4c790f5b28791d, 0x5b2331105aea006e, 0x5a4c1d575a1567d1, 0x59e2b3a259b2bea1, 0x5903edbc58ed5d58, 0x58c1c5955884a70b], fw [0x777e2719770cb521, 0x76e8d2d076dc80af, 0x7677c63d7563eeb2, 0x7550f78975492609, 0x74a9b832746e42f7, 0x741949f773d251f8, 0x73bea8c27335f25a, 0x7300004572c990b9, 0x7235b50272259b00, 0x72048a4a7202c34b, 0x7195a8d17176e442, 0x715db9cd711645be, 0x70f5856f70f45101, 0x7010faff6fe2d9c8, 0x6f5950416f1d4bef, 0x6ed35e246eb22dbb, 0x6e519d366e47ee34, 0x6e455b326e2309d3, 0x6dc3361d6db7cad4, 0x6d9a35766d222da7, 0x6d1ee9476cda1537, 0x6c3723c96be88986, 0x6bdb732d6bacdd2b, 0x6ba63e746b60d5e2, 0x6b481a346ae157f6, 0x6aceafd26aaefd16, 0x6a1e328c6a02886b, 0x6906993e68a475e7, 0x687b731f678a40eb, 0x678035c5676d15e1, 0x6768d456674ecbb0, 0x674be9ff669f317b], fw [0x84d019ff84b51f59, 0x8465845084448252, 0x841d38cc83fd5fed, 0x83c70bd08396ad0a, 0x834179278320e76d, 0x83103a8a82689d50, 0x82675eed81f86361, 0x81d39e3781a70a29, 0x819ba88181450d8f, 0x81169398810f91f0, 0x810b352b80f7a293, 0x80d8328f80b7fd5d, 0x80afe396809783b1, 0x807b6f3a7ff27a5d, 0x7faf3d9d7f891d73, 0x7f3fe67d7ecdc945, 0x7e6cc41d7db6e71d, 0x7dadf83d7d78caf4, 0x7d3aa5697d02510f, 0x7cd05fe07cbca25d, 0x7c87411d7c3cc336, 0x7c222e477bf83d1d, 0x7bbb05af7b980fa2, 0x7b82ba797b57a56f, 0x7b4857ba7b225dda, 0x7aca694a79cb932f, 0x79a2caa6799b19eb, 0x7986cf97796a4752, 0x7969ca2a79624827, 0x793001b878ed677d, 0x7888a65778720f22, 0x780d12f277e774df], fw [0x96d9a92596bad056, 0x96a012cc96870cda, 0x96405891962ab1cb, 0x95eb62b2954bb9d5, 0x953762239522a017, 0x950154b694d90a7f, 0x946b3e6e92d8e166, 0x929050ed923c4cfb, 0x915b2dcf9151bf2b, 0x9118175c90b62451, 0x908315e2904e1ae1, 0x900003438fbce426, 0x8f933fa38f17daa8, 0x8f06a8128e838961, 0x8e7221ce8e4abfec, 0x8df7a9d68dcf5add, 0x8da3c7738d8a7bc0, 0x8ca2af768c5f5dc4, 0x8c41703a8c253f68, 0x8c0f6b798bb80d11, 0x8ac0427a8a94ec29, 0x8a29e8798993e871, 0x8933b5338914085d, 0x88b5b09e888fa09e, 0x8872c0e5885d4a3e, 0x882c428e87e200a4, 0x87920c1d8782eca2, 0x877476e1872f8041, 0x86dd3a2586c214c0, 0x86b6e3f5868f47c1, 0x868a606a86841d21, 0x8621fee185fc4ace], fw [0xa94356b4a93f51bd, 0xa9359ce3a91fa4e7, 0xa90ca420a8ed9010, 0xa8d3d556a84a8d73, 0xa83eb7fea831a597, 0xa7f3a47fa7ac9590, 0xa7238d24a682703e, 0xa553ffbda4f84fc9, 0xa43802afa42fdcf7, 0xa40bc89fa3bf8a13, 0xa3715387a2e043be, 0xa2cbe1c6a2a115cb, 0xa22daa55a1bc5fe7, 0xa16f8a3aa14e8d66, 0xa10f1a12a0ce3601, 0xa0c053aca0aaccca, 0xa0a4a2a4a09141f0, 0xa066bffda0664736, 0xa05d65caa05b16e7, 0xa059bd4ca0132e43, 0x9f3664269f18d13b, 0x9eb082679e0160a8, 0x9dbe652b9d860a23, 0x9d677b2f9d2f6e56, 0x9cac9af49c865a95, 0x9c18230b9b55abb0, 0x9b28adb99b0eb345, 0x9a8ecdd09a3d34d1, 0x99c8fb8298f1b605, 0x98dabbe6984d1412, 0x97fed32c97e0854a, 0x97ba24b6971065b0], fw [0xb560a108b555432d, 0xb54a38c4b5101414, 0xb4d9de32b47e8e93, 0xb443824ab3bd11e6, 0xb3a1e785b3a176a6, 0xb3881a59b35a42a0, 0xb3546fb2b32e8075, 0xb2f157eab2f138a1, 0xb2b4eb24b2b12409, 0xb290a91bb2512a38, 0xb24e4cb9b1f2a357, 0xb1d5253bb10b8263, 0xb0a9d241b09d1333, 0xb068bd70b0688a45, 0xb03025baafe6d66e, 0xafc3b3f2afc25a57, 0xafbe0d5faf9cfcf5, 0xaf147809aeeae00e, 0xae920037ae2af994, 0xae1f97acae148f36, 0xae0dc6d1ae034115, 0xae02a4cbadc47549, 0xad96184aad7a8e2e, 0xad2cced3ad2471fe, 0xacfb645dac980b61, 0xac3aec08ac339baf, 0xac0275b1aaaf4ed6, 0xaa527795aa4ee59d, 0xaa33cc2caa1fa97b, 0xa9fb6de8a9f5a262, 0xa9c70188a9a5d1dc, 0xa99f19d1a9676825], fw [0xc4be56d1c4b3a0db, 0xc482ceabc4030713, 0xc3e72b9ec35d16dc, 0xc34e2fd3c26c73c1, 0xc26111c7c25be208, 0xc22605a1c1d090a3, 0xc162f991c118ff98, 0xc0ee423bc0dc892d, 0xc0c20985c0ad0955, 0xc0973018c0934962, 0xc071e3c0c05c80db, 0xc008ec89bf6dc400, 0xbf290d22bf059a00, 0xbe8019d3be039b9d, 0xbde34987bdc60ad3, 0xbdb0e09cbd8834b7, 0xbd78c273bd386780, 0xbd322ef3bce32b39, 0xbc5f3143bc025e86, 0xbba54c27bb956afa, 0xbb35bc7abb075fd0, 0xba7ba77fb9ee5dd1, 0xb9b782a8b9856c7a, 0xb94db403b8e358d3, 0xb83c7261b7ed1796, 0xb7ceb9c7b7b4cfb3, 0xb7831c5db73fbe73, 0xb6e88513b6c7b457, 0xb6a94f13b68d6714, 0xb67827dbb63b397c, 0xb622c9f1b5d4353b, 0xb5d3424db57365c8], fw [0xd4983d7bd47d2919, 0xd433cd86d3af8f3d, 0xd38a1584d33c91b8, 0xd30127dcd2eb0999, 0xd2e5c5bcd299e32b, 0xd1db40a2d1cf5b75, 0xd1c8136bd12dee36, 0xd0c07537d0ad43b2, 0xd05f0c56d05a3dc7, 0xcf90ff07cf639b23, 0xcf611d5bcf4f4169, 0xcf391bdacee167df, 0xce59b506ce1d5af8, 0xcde452ebcdb2c0a9, 0xcd820283cd5f6163, 0xcd063883cce6946f, 0xcc1ebd25cb92219e, 0xcafa07d5cad00a41, 0xcace059fca88df26, 0xca5a8227ca3e87c9, 0xca2483c2c9fa0639, 0xc9948217c989faf5, 0xc97813ffc958822c, 0xc94e4c9fc913e768, 0xc8ce8662c8c10e96, 0xc8b4e241c874fddf, 0xc837159ac804bbe1, 0xc7d9ca56c755b4a1, 0xc72ed996c6fe5bfd, 0xc6b422d4c691260a, 0xc65ee3b4c5d8c7cb, 0xc5a96641c5420902], fw [0xdfa8d100df8b1862, 0xdec70dcfde6f012b, 0xde6c203cde6b264b, 0xddcd3465ddccbaf9, 0xddc5a02cddbc7d26, 0xdd8a300ddd8287db, 0xdd6166acdd5b99f5, 0xdd51ddf0dd2df450, 0xdce3900ddcb2a272, 0xdcb0764edc5d2ca2, 0xdc14af3ddc02d654, 0xdc0101addbb972f8, 0xdb9a95fedb351936, 0xdb247c97da7c3340, 0xda6323d4da0f4987, 0xd9f9fa5bd9f17c31, 0xd9dac334d9c31f32, 0xd984cdbdd958bd35, 0xd934ed4ad8b7f4b7, 0xd89f9849d85b43a4, 0xd8478b31d837057f, 0xd82ef5a7d8289484, 0xd8228003d7a81b7c, 0xd756c05ad71f25a0, 0xd70ed0e2d6e931e9, 0xd6b7effdd69776a1, 0xd68077dbd656ff79, 0xd6298480d6121de0, 0xd609e603d605ea67, 0xd5f4f4b8d5edfda9, 0xd585b77cd53e47d7, 0xd5381d13d4f54f1b], fw [0xea2ba4efea09d37c, 0xe9db9540e9a66416, 0xe95f35dbe94652f6, 0xe93d7b61e8969e5a, 0xe885a3a0e87de68e, 0xe8628766e79321f6, 0xe7926f7ce77777f6, 0xe768b2fae750725c, 0xe72b83c1e69e9b9f, 0xe68b5ab3e686ae22, 0xe63c7ddce62fa1c0, 0xe627f25be624e465, 0xe5f3766ce5e6208f, 0xe59d8a70e57abaeb, 0xe577d059e56c7355, 0xe54e6ceee51d46c5, 0xe4c36b75e4b31c31, 0xe4879180e45d29f3, 0xe43e9ce7e4328614, 0xe41a758ce3db392f, 0xe36fc006e336733e, 0xe3299168e3234d91, 0xe2ca9e3ee2ba6dfc, 0xe2a52ec3e2a3b818, 0xe23cf9fce23cef86, 0xe20672dfe1cc5a3e, 0xe1c1823de1b5d260, 0xe13e72e2e13c17ec, 0xe12352fde0f57c96, 0xe0f0cccde0d33f8e, 0xe0631bfee0608711, 0xe012e9dfdfff98d4], fw [0xf8c56b8af86391ac, 0xf79337b2f71298a6, 0xf710ced0f6fbbf01, 0xf6fb0c87f6b5ab1d, 0xf6b47a32f64a2465, 0xf62043fcf5a51ae7, 0xf523801ff512822a, 0xf50e4ab5f4dd5b5e, 0xf46c8559f45d700a, 0xf356cbfaf32a02eb, 0xf2bd1edef2a365ef, 0xf28bea9cf27c4726, 0xf27b11bff2711102, 0xf2473416f246cc39, 0xf20eb77df1e732c3, 0xf1c32f76f1bd1ce8, 0xf17dd434f16f0fea, 0xf08f374df073f91a, 0xf0712962f03d09b9, 0xf0372ad2f012714d, 0xefc591b9efb2aef8, 0xeefb069ceee0f984, 0xee9f483fee7cc1ed, 0xee5ad31eee4c8c06, 0xed9cc253ed877c25, 0xed3b7a47ed1f101b, 0xece048cfeccd2323, 0xecc43700ec5849a0, 0xebf69b9febdddc7d, 0xebdb3075ebccbcd4, 0xeb48b016eb0014ba, 0xead0ae6dea83fb9d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffdc9625, 0xffb8dba4ffa762ae, 0xff7ade43ff70ab9f, 0xff5d38d1ff52b299, 0xff2e2ec4feae6140, 0xfe90c41bfe7cebdd, 0xfe7a3c3dfe74e9be, 0xfe607681fddb32e4, 0xfd91eeeefd4f010c, 0xfd2785dbfcbe227f, 0xfc75c195fc6d3add, 0xfc3cc610fc3c2fef, 0xfc2a77b7fbb9eb77, 0xfbb68d28fb6c034d, 0xfb4e5728fa4a6e61, 0xfa23030dfa12922e, 0xf9ff6de3f9b421ac, 0xf8faa7bcf8ecd2e4]]
def HTl7 : List ℕ := [fw [0x12b3b50f12a7d27d, 0x1221e6071213277c, 0x11eca73711b32e81, 0x11a0848d116740cb, 0x1138a23410f56b6e, 0x10dac40f10875888, 0x10551643104c1b26, 0x101581551008401c, 0xfc47a7a0f519b64, 0xef8542b0ecde829, 0xec144310ebee0d3, 0xea3287c0df9612b, 0xde2d94d0dcc5b91, 0xd374df10d2c8d26, 0xd0dec160cb59f35, 0xc9022eb0bd5d7ed, 0xbcdd88c0a5fd81c, 0xa5c403b09bd112b, 0x9aa710e08554383, 0x82e089a082d6156, 0x7ce04be07614b4a, 0x705bdb5065a500f, 0x5885b3605219bc1, 0x493b73a04101d65, 0x3fd0bdb03e3bd2a, 0x3d5226903d3f17e, 0x397fded033f3572, 0x2c3a47802c12710, 0x26111f4024a9176, 0x231f97601fde671, 0x18425dc00e85ca2, 0xdfde0800bd9784], fw [0x216ea195215e4840, 0x20c175b81fed6da9, 0x1fe701901fd45fc7, 0x1fadf78a1f762778, 0x1f4dc8371f257bd1, 0x1e9eeb451e7c3762, 0x1dd71a3a1dd248b8, 0x1da447e51d80248c, 0x1d386db41d34f89c, 0x1d29cb291cef1e6b, 0x1cb046061c9f9417, 0x1c952a311c0b338b, 0x1bd938551bd137eb, 0x1b8922f41b5f847a, 0x1b3f721f1b3942b8, 0x1b37f6ba1ac56e10, 0x19c20dc719abd2e2, 0x1988c67018ce87bc, 0x1885508d187c484c, 0x187530f0183f21c2, 0x18299d2a17ccbfb6, 0x17b1c9be1769d2d1, 0x16fb744b16d8d751, 0x16d4e1a916c9e855, 0x16beb57116ad3835, 0x1638c13615d8f042, 0x15d69e6f14c0bae3, 0x14758fad146b0bcb, 0x1432cea314130d4c, 0x13ac1a1c137ec501, 0x137d794913422112, 0x12cb821712bb4b16], fw [0x365c6bff3585863a, 0x3485dcec345a683e, 0x341177c833f82860, 0x3322505032db1c6b, 0x32b2046632640627, 0x32144ac831fc5a5d, 0x30d28cb5309bfa72, 0x3065880730474c9b, 0x302a12c32feb2a8a, 0x2fd51ec92fca598d, 0x2fa485aa2f94e829, 0x2f926b0e2f5fa68d, 0x2f43de752f24d097, 0x2ec07a242e8e18dc, 0x2e6b998e2e348891, 0x2d4bc2652d28506c, 0x2d0ce4f02c7e9d0f, 0x2b69133e2af1bfff, 0x2ae9332a2acd72c5, 0x2a24b93e29c36965, 0x29aea3d3292aaad2, 0x2910035327e4e557, 0x2743ab8d273af0f7, 0x26d13ef2262beec5, 0x25f3ddc4251d3fe1, 0x251afbc224f6123a, 0x24f1cb3324c742ba, 0x24b2bc1e23f458f0, 0x23de2cb823a8c904, 0x230a9b7c23067429, 0x22e11d2622850e63, 0x21bb00d6218a8312], fw [0x47ad9d07476c7907, 0x47134c5a46ff92f5, 0x46e5fadf4653de91, 0x449459c8447bd0cf, 0x4403a1db4387ca34, 0x4376509642f9f5ee, 0x42d58a1442b658a5, 0x4265c81e424a180f, 0x423b7203420aec34, 0x41ba7c1741b37cbc, 0x41929e044113af0d, 0x409c370d407dc3c7, 0x406d32e1406bd7e1, 0x4069b6293f85b717, 0x3f73aef33f497840, 0x3f25e12e3ef348f8, 0x3ed6cf973ed5862f, 0x3e22b21d3d8f95a1, 0x3ccd07e63cc45bb5, 0x3cb45f703c6eb764, 0x3bea8f283bd0bb06, 0x3bc9bb4d3bb15876, 0x3bad23b83b2da7c6, 0x3abbc2f13a8885cd, 0x3a4d01c039cb0e15, 0x39cac5bf399e1456, 0x3963fdf43933fab9, 0x385c37a73803dbfc, 0x37f5726b37e40380, 0x37ce74fb37ad4df8, 0x373223133731cd41, 0x372281aa3699a21a], fw [0x5636399355c19a1b, 0x55bad6a15520a184, 0x54fdd6a354eb818d, 0x54e96e4353e60009, 0x53c9f20653c387b2, 0x53812fc0531f0769, 0x52e75f2c52e74713, 0x52e164d852e0ad30, 0x528ace2852611bc6, 0x5253420552377339, 0x5176486051622485, 0x5123192250d5e1a5, 0x504fef305024ea7e, 0x4fd7cf984fd5cfec, 0x4f54dc3c4eb2154b, 0x4e7ff0774e6d362e, 0x4e5ff0824e08c67c, 0x4e0654f24dc38cbd, 0x4da8cb154d8b4f28, 0x4d589fe74d421832, 0x4d0bb6784cccb6f3, 0x4c6a7cd34c68ef87, 0x4c24106a4c0c46dc, 0x4bf4b1f84b188181, 0x4af8f26e4ab6a053, 0x4a76a2df4a679844, 0x4a60a63a4a44d177, 0x4a2ccedb4a245ffc, 0x49f6c2cb49458532, 0x48e9329448cc9aff, 0x484d1f0d482d7d1b, 0x48182f4547cd49dd], fw [0x6aaefd166a79a129, 0x6a5637f26a261122, 0x6a08d0f269be996b, 0x69a8440a6948e380, 0x6945748d693e1a78, 0x68e87a47686650d7, 0x67dceb5e66bb52c0, 0x66b25a5a664415fa, 0x66333a686503390c, 0x650116d864893e8f, 0x63a056a163555c76, 0x632a255a629d212d, 0x61f9fb4961658fde, 0x614901a4603e7eb0, 0x602242f9601a088f, 0x5f1b11ee5effdbe0, 0x5ef463095ed253b8, 0x5eacbfde5e397a2f, 0x5e16ec075df95c31, 0x5d7a76f45cdc8a9d, 0x5c7453835c53f72f, 0x5c35202b5bd18c92, 0x5b8cad755b51d77f, 0x5b0698f75ac38284, 0x5a75087f5a68d07d, 0x5a618f7959c9abe1, 0x59aacfa459a3e494, 0x597b07335914e940, 0x588d9a8657961a26, 0x5769c748574f329b, 0x5735e6e8572ad3ba, 0x57163a1256d63695], fw [0x7986cf9778e817ac, 0x78dfdd8a78b1808b, 0x78b174357887f27b, 0x7884af2278511752, 0x7842c59c783d6b5f, 0x782278e1780d12f2, 0x77db153477c96414, 0x77b931f977458869, 0x76684e71762452a3, 0x7622deda760903c2, 0x75d9531d75728c1a, 0x7570b05e75256ec1, 0x74c7afdd74a9b832, 0x74a141f07481f48b, 0x746e42f7745f40a8, 0x742e91cc73d642dd, 0x73bea8c273a6d910, 0x73726cb073632dd2, 0x729ee9b7722ad72a, 0x71ee3cd171eb3cf2, 0x715db9cd7107c522, 0x70923cf0702ddb66, 0x6fa5170d6f560d9b, 0x6f4d7f4a6f06661b, 0x6ee55f396ed35e24, 0x6e9bfd326e961337, 0x6e6878eb6deb2aeb, 0x6d1ee9476d16561d, 0x6d0517186c9c3975, 0x6bb543ec6b31a00b, 0x6b23776c6b234e55, 0x6aceafd26acd3059], fw [0x8983f30e89327dfd, 0x891fb2dc89099185, 0x890159028900ae8e, 0x889164b287f08f86, 0x87e7e14987b9b45d, 0x8773e078876264e5, 0x862a64c48607b0e1, 0x85d0eb7c8541f028, 0x852abab4850b9e0b, 0x8507d02a84b7adaf, 0x841224c983e4900e, 0x8396ad0a8279a093, 0x8279229f82689d50, 0x81ae94f5816868de, 0x8106086b80a1f3d3, 0x809263178066d05b, 0x7ff326cf7f9ea749, 0x7f3691797f1ed0f0, 0x7f0db4187ed5133f, 0x7e80b9477e755a62, 0x7e00bd127dc2818f, 0x7dc24d047d993cd3, 0x7d7714767d587fb0, 0x7d4d52ad7d338581, 0x7c8806957c3cc336, 0x7c3c14437c112e71, 0x7c063a147c04d680, 0x7bea1a3e7b59f88a, 0x7b3266017ab58029, 0x7a9a3d167a3ee0d1, 0x7a35cd647a13f56d, 0x79b5de9379a0f47a], fw [0x9e44211a9d8f1644, 0x9d5afa659ce9f9a9, 0x9c8bf7f09bfafb56, 0x9bebb7229a6be05f, 0x9a26a57d99cc490e, 0x99a41d6a988949cd, 0x98263f0497aebb76, 0x97a441d797507e54, 0x96e8a4d5961fd94e, 0x961dab0d96118598, 0x954bb9d595310b4b, 0x94a73e29949f7f11, 0x949357bf940b1f9b, 0x93d636ba938b6b65, 0x92cd623092b7f742, 0x929fd33291738dd8, 0x90b91dc190b62451, 0x90a9c725908284e1, 0x906ea576905d7143, 0x900a4edc8f17daa8, 0x8eb5739c8def3e82, 0x8de38f9e8dae723b, 0x8cc4bec78cafc06e, 0x8ca20ae48c5f5dc4, 0x8c132e0d8c0ba34a, 0x8bb312518bb29859, 0x8ba5f80e8aff5aa0, 0x8ac0427a8aa08c42, 0x8a8e504a8a8d08b6, 0x8a58747d8a3f0039, 0x8a3804768a31070d, 0x89de093b89a77ddc], fw [0xb0772be5b03f2bb1, 0xb032194ab024f612, 0xafc3b3f2af918bb7, 0xaf25495daf15260b, 0xaf0c42a0aec8b1ed, 0xadf5f43aadc3033d, 0xad7a8e2eacd4fc90, 0xac8d0d18ac62f6c4, 0xab7fb14bab79dd79, 0xab77c566ab639861, 0xab03f3b2aac43941, 0xaa4ee59da9aaa748, 0xa9a5d1dca93f8249, 0xa86db935a8439d91, 0xa80e3e2fa7a8f83c, 0xa786ff72a76fef26, 0xa751cd2da72df303, 0xa71c69eea6ace566, 0xa68a3183a6596329, 0xa5eddc8fa5d63d5e, 0xa5c5186ba537f465, 0xa42fdcf7a4192dac, 0xa4081c1ca3bf8a13, 0xa36cbce3a33d2254, 0xa31fb46aa2eecea1, 0xa2cc1abea235ff3b, 0xa1d007e8a1913f12, 0xa0d68ea6a0c486cd, 0xa0a3e9c4a0650ec7, 0xa05b16e79fb05db1, 0x9fa1f83a9f6719bb, 0x9f242bd99eb3b55c], fw [0xc174204ac0dc892d, 0xc0b97f17c0af8852, 0xc0adb119c0589e0a, 0xbfd748cabf8aa770, 0xbf59d176bf01d4a3, 0xbec93cdfbec1b041, 0xbebded52be799bcd, 0xbe74a95cbe31bb7a, 0xbdd469dabd9263f3, 0xbd8834b7bce32b39, 0xbccc2c72bc9ca5e5, 0xbc856a33bc80d0ef, 0xbc74c78ebc2b8398, 0xbbfe7011bbedb9d0, 0xbbe895b6bbadddf6, 0xbba488d1bb65c071, 0xbb309442bae27a84, 0xbab1b519ba538021, 0xba504610b9b782a8, 0xb9425a81b8bc97b7, 0xb85ebb17b83c7261, 0xb838aa32b6a18f33, 0xb603b4c8b5d2bef4, 0xb52db576b52cb106, 0xb5095498b44daeb2, 0xb42f66c5b41a95cd, 0xb3d9e764b3d9bbc7, 0xb390a698b26c2c8e, 0xb2576bacb234b7c9, 0xb227cb95b2189e6e, 0xb2004534b1917187, 0xb138a4f3b0874844], fw [0xd54a4095d4eee7d5, 0xd4b0827ed40b3e82, 0xd3fb2813d3e927e3, 0xd3d10537d3ad1ad4, 0xd2242c95d219ac56, 0xd1d56051d1c36ad7, 0xd1768c9bd09f0128, 0xd071a6f8cf90ce64, 0xcf7daa19ceca9a52, 0xcec66f9bceaa7a9d, 0xce55db64ce2baafe, 0xcdd8f65ecdb2c0a9, 0xcd088295cd0383db, 0xcbdd6499cbceff22, 0xcb9afc43cb9420a3, 0xcb5132c1cb4c0351, 0xcaba5e17caba57be, 0xca71bf3aca5a8227, 0xc9d9aca7c9d858c6, 0xc9ca1fa6c9c0a8c6, 0xc9bc1d2cc972680d, 0xc949fe21c949cc15, 0xc8b4e241c8a83f21, 0xc82534c2c80be1a9, 0xc7fa835cc755b4a1, 0xc7416bacc679a64f, 0xc580aac0c4c991f7, 0xc4095d16c3e72b9e, 0xc3d130e0c3887736, 0xc36e6ad3c3667acd, 0xc2fc9ed7c2e8205e, 0xc266a0b3c23a1ee3], fw [0xe53ffc45e466bd82, 0xe45f4f8fe45a8c6b, 0xe43e9ce7e425880f, 0xe33e102ce33c6b68, 0xe332f212e3189d31, 0xe2a52ec3e20d6a3f, 0xe1fd8662e1062e6f, 0xe081afebe07642fa, 0xe025b6cddf9e38cf, 0xdf6608d5dee9966b, 0xdee4d86bde53cf5e, 0xde388a27ddef441b, 0xddbe786fdd98f72b, 0xdd48a2f9dd2a3972, 0xdcb8699cdcb0764e, 0xdc9bb2a7dc5fb430, 0xdc53ea6adc4f5a67, 0xdc0af99fdbd9bc13, 0xdb2aea9adae15d02, 0xda277addda22fb22, 0xda22c183d9f17c31, 0xd9c31f32d990964f, 0xd96d8633d95dd5b1, 0xd8d2bf2fd8aa71b2, 0xd88ffdacd889fbc7, 0xd8670506d85dc311, 0xd7a7de8ed794d686, 0xd714afedd6aac09c, 0xd6a461abd6942023, 0xd66e9102d6419e37, 0xd625b1a0d609fff6, 0xd5edfda9d5787de3], fw [0xf3a758daf39e2038, 0xf2a6ad37f28bea9c, 0xf2558f8cf21a178c, 0xf1ec9b7ff1e8f29c, 0xf1a7c811f1792f7c, 0xf16f0feaf14f7d1a, 0xf131bc36f107f1af, 0xf0d5b2cdf0d0a6d6, 0xf0bd4eeaf0a48444, 0xf08f374df0841c3c, 0xf004a68ceff184e1, 0xefb29726efaca447, 0xef20e92feee89672, 0xeee0f984ee3af678, 0xedf40508edefa524, 0xeda12732ed4e51d6, 0xecc43700ecbe99e2, 0xec917e4cec044fb2, 0xeb95be7eeb5533ac, 0xeafaa830ea9ce168, 0xea245156ea084f23, 0xe9ab7a8de96bbedb, 0xe9035e40e8f9335a, 0xe8c25fe3e864cbed, 0xe76d5a1fe73db97b, 0xe7174620e6df8d1f, 0xe6de5d7de67d4cf8, 0xe67acb90e656efd8, 0xe6497dffe639cad7, 0xe5dd76dae58735f0, 0xe5862794e57abaeb, 0xe5593655e54e6cee], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdc9625ffa81883, 0xff869873ff6a791b, 0xff5643c3ff2e2ec4, 0xff0869e3feceb17f, 0xfec4b912fe51337d, 0xfdcd7a95fda39383, 0xfd72faedfd4eab9e, 0xfd3333f0fcfda3e5, 0xfcea2026fccc1b8e, 0xfbd59ffcfbb7de6a, 0xfb728391fb7265e8, 0xfb137c4ffb10900e, 0xfaa8bd58fa58b1e6, 0xfa564510fa4e45af, 0xfa251ed3f8faa7bc, 0xf7b125cbf7347bb2, 0xf6fb0c87f6e175fb, 0xf6a65686f687d2a9, 0xf631d7f2f62636f0, 0xf60f240ff5a51ae7, 0xf55d7c25f526839c, 0xf5131139f4dc8061, 0xf4b98eb0f49c97d1]]
def HTl8 : List ℕ := [fw [0xeda12732ec044fb2, 0xe8f9335ae67d4cf8, 0xddbe786fda22fb22, 0xcbdd6499cb9420a3, 0xcb5132c1c9bc1d2c, 0xbce32b39bae27a84, 0xb52db576b2576bac, 0xb234b7c9b138a4f3, 0xb03f2bb1afc3b3f2, 0xad7a8e2eab639861, 0xa4081c1c97507e54, 0x949357bf90b62451, 0x89a77ddc89099185, 0x87b9b45d85d0eb7c, 0x8541f0287f0db418, 0x7c04d6807a35cd64, 0x7851175277458869, 0x6e6878eb64893e8f, 0x603e7eb05c745383, 0x5bd18c925b8cad75, 0x5a618f7957961a26, 0x57163a1251231922, 0x4fd5cfec4eb2154b, 0x4d8b4f2848cc9aff, 0x476c79073cb45f70, 0x345a683e302a12c3, 0x2e8e18dc2d0ce4f0, 0x2af1bfff292aaad2, 0x27e4e55723de2cb8, 0x218a83121d34f89c, 0x16c9e85512a7d27d, 0x11b32e8100bd9784], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe51337d, 0xfda39383f2a6ad37]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 6 => 18
  | 7 => 15
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x8e3f7b9d
  | 4 => 0x98d922f
  | 5 => fw [0xd5ca13438ca590cc, 0x3f7708860093e1af]
  | 6 => fw [0xf8ecd2e4ea83fb9d, 0xdfff98d4d4f54f1b, 0xc5420902b57365c8, 0xa9676825971065b0, 0x85fc4ace77e774df, 0x669f317b5884a70b, 0x4a4abf553e0088cb, 0x2c157bd01d4acff1, 0xf0fc1e7002ceda3]
  | 7 => fw [0xf49c97d1, 0xe54e6ceed5787de3, 0xc23a1ee3b0874844, 0x9eb3b55c89a77ddc, 0x79a0f47a6acd3059, 0x56d6369547cd49dd, 0x3699a21a218a8312, 0x12bb4b1600bd9784]
  | 8 => 0xf2a6ad3700bd9784
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [0x6342]
def PTl4 : List ℕ := [fw [0xa9350006b22400, 0x7a324002d3210065, 0x3240059352000e30, 0x1004e215002e3530, 0x593300000205001, 0x32400bf20200163, 0x210021320000a330]]
def PTl5 : List ℕ := [fw [0x2aa332017224300, 0xb22000283600191, 0x3400033332002022, 0x4004a31400122340, 0x2542430011213000, 0xb361007320600ab3, 0x400f2b1402f7260, 0x1e031200aa33401, 0x3731300a7323004e, 0x2250023312009332, 0x1002fb3000832320, 0x2a031401b9205008, 0xb362036133103eb2, 0x34007c22100fd332, 0x2b226102a432002, 0xd32501412040000, 0x3140138361028a30, 0x5004a22103862240, 0x151361032e360021, 0x72410222362038b2, 0x23037a21401b4214, 0x21725101c972000, 0x1e33001a02060046, 0x39d213009721, 0x40125313002f0000, 0x339240010a33200f, 0x2b13007833100493, 0x51021f2320046b53], fw [0x79360013221401, 0x963210000301012c, 0x214031220400f2b5, 0x12321403d42100, 0x11c215011b214013, 0xb2310049301013f2, 0x3401052150184204, 0xf8214009f24002, 0x562130102351012c, 0x325017321600ca21, 0x300b530401243260, 0xec234022230200b, 0xb22400a323000e92, 0x14001e2100066360, 0x19d304009920300, 0xc523400cd21000cc, 0x22102143050102a0, 0x201a936100a42350, 0x1f132300e8221028, 0xa304004934101513, 0x20005b21300b8335, 0x7c206013b33001, 0x2633000672340096, 0x324007b321001420, 0x3016433000392120, 0x25836100f0330000, 0x12130064324023b2, 0x30020d326028a360], fw [0x251b5000be31502, 0xd1204006131601dd, 0x22102af316028223, 0x402b720400fc2320, 0x233250271234015, 0x721303ed21301a02, 0x4004f31300df202, 0x22320400b630402, 0x1a214000e2020210, 0x2140137320015221, 0x201e635200ee2030, 0x11b21001f923001c, 0x9b20010275101e42, 0x3402fe3610205361, 0x2fb360020d30201, 0x9820401cb21402e3, 0x34001c322101c821, 0x5004936100f63230, 0x1b621403c532501a, 0xf21401cf21201a42, 0x400333510120332, 0x18d224018c21502, 0x732040125302017b, 0x2040148352025d36, 0x2008c304010c2050, 0x1c432500b123000e, 0x9223012534201833, 0x6100193010310204], fw [0x28a330030e231, 0x44b340041f23000, 0x59240013a332010c, 0x20600be316006133, 0x1029436000022100, 0x91204002333000b, 0x6305000c33201522, 0x2025fb1301f9204, 0x136210016135200, 0xe53310228b130046, 0xa4300aa324010c20, 0x4000d36001253520, 0x128252025fb50009, 0x220503ac34002792, 0x1400ab3120007204]]
def PTl6 : List ℕ := [fw [0x219204002800000, 0x27000012b30500fa, 0x3320315710027620, 0x601b620400392120, 0x21000005db4100f, 0x334002df23500200, 0x1f0000198360, 0x269213017fb5100, 0x5bb4302b23600345, 0x34001852070181b2, 0x10261213005bb620, 0x8e321031a370001, 0x9000006a21300a72, 0x700046b320320315, 0x1d120400b7a1300, 0x43b54026b331003f, 0xb41014b212017fb1, 0x4000d61302ec2210, 0x3cb43007f230013, 0xa31300b2a3002383, 0x5000d000000c000, 0x1ac340003fb6300, 0x48231001b3210135, 0x3130005000030a32, 0x1015672600b2b600, 0x2753400028b43025, 0x133000d3321000ca, 0x1003d213017fb13], fw [0x198340003ca1301, 0x9b3520365f50019a, 0x3600390603011262, 0x112616019b3260, 0x11f620007f221001, 0xa3700210b6101d93, 0x5003713040391240, 0x91b43005d00000, 0xe4624038a2400091, 0xb600015210030922, 0x400c520400793050, 0x1742030174204008, 0xf341004536003482, 0x401d3372031a360, 0x71202014730500, 0xba703016d3120298, 0x3400046000017634, 0x4301017d3120, 0x15237000ba704003, 0xf000007e31201e6a, 0x302d92160334205, 0x28b610077b4300, 0x3c0000055304034f, 0x2040365f0301b476, 0x1003073000300000, 0x1b43510137306009, 0xe221014331202802, 0x300f83600300230], fw [0x333601a676100, 0x18325003ca1201e3, 0x205008f31500d222, 0x1007e37202e93130, 0x77605026961400f, 0x1304014020601b73, 0x13039b3300138a43, 0x17f713013325003, 0x4533001d23510005, 0x60400bab43009100, 0x7e32500bab600, 0x1ae312001832400b, 0x7b54032a33000ca3, 0x50006e32102d9232, 0xd7340033922300, 0xe833001a034002d1, 0x34000b2b5400b7b2, 0x30237350011fa430, 0x7e30200e333000f, 0x130502ea37000777, 0x300dd30200c4313, 0x112a43016522100, 0x53372029a61401ad, 0x3320077000011271, 0x500b634000623500, 0x1a36000d1204032, 0x6361032123501a3b, 0x130156a3100d8221], fw [0x4d360004231503, 0x58320005a202038b, 0x305026b350006521, 0x2003d33503413400, 0x1313320349302004, 0xc305021b205000d2, 0x13016fa230197a61, 0x10d212000d71000, 0x30720020530603a3, 0x3040027b62002333, 0x60365f0402792050, 0x1e322100f6b5400d, 0x33200167a3200f33, 0x6001e83060155350, 0xf6b6300ba00000, 0xb7613000f312000d, 0x614002c320002320, 0x300e4b1300deb140, 0x2bd370007d212028, 0x92050039202008a3, 0x502696120156a43, 0xbab02037030400, 0xdd3520365f0202fa, 0x232008b312008f37, 0x10108204034e3050, 0x137370000db62014, 0xa312016e23000553, 0x1302c63700017230], fw [0x79315011c20400, 0x5da3003193300041, 0x21400e6372028436, 0x1003075000162040, 0x12d630006a343003, 0xb2130289203008b3, 0x26006a372006c312, 0x81224001522302, 0xaf24000dd3120013, 0x3720189b60002e21, 0x3012db540197a430, 0x2c214000a20400c, 0xa370000a372037ca, 0x300062030179371, 0x1d8316004e30202, 0x9933000dd326008b, 0x32500a7206018ea4, 0x301d231600563150, 0x35b2060388203022, 0xe2050042305022d2, 0x50023204025f340, 0x2ceb4000a522100, 0x6a30202697160196, 0x3500268371035520, 0x4033e350001d2100, 0x1a03700049336004, 0x232000b035200ba3, 0x1202e93700044321], fw [0xbe325011521200, 0x79301004d321016f, 0xb6300e4b60007b21, 0x4011a370035b2050, 0x3413300079234017, 0xe21300df22500492, 0x50295221015f231, 0x28a05005122100, 0x4b221003730100be, 0x324003d2040167b6, 0x200ac30200bc3040, 0x2230103a9206036, 0x5e50006023400a72, 0x40008f3250045370, 0xbf330026772600, 0x6121400133120026, 0x2040140230036510, 0x1f62100242210, 0xd8240025020501f, 0xa330004f3010005b, 0x6200552340063224, 0x7b204000a35203, 0x943700192240022b, 0xa300367204028e36, 0x201e133000483010, 0x7e3350076212037, 0xa20502bd35000412, 0x300350304015e231], fw [0x2d204008e22400, 0x8b20401d83410077, 0xa0500123010005b5, 0x1662040252b600, 0xcb34301d2341002, 0x3212006435201a3b, 0x62005434000df224, 0xcb31200ca32600, 0x5e351028b3120111, 0x23001fa370033574, 0x3a9204007d2040, 0x23010083230019, 0x7b2300c331200206, 0x31002a20602dc716, 0x76204007c22503, 0x65e03018eb630226, 0x3300341350007120, 0x402d3b6000822430, 0x19a370002b230025, 0xf306009224500652, 0x40365e020285350, 0x3e350013735000, 0xd120501173620126, 0x205005f203024f20, 0x3005e37100ac3120, 0x319360005a204000, 0xdb61003cb0200602, 0x21009323002e9350], fw [0x6023000df23002, 0xd1330025f30500be, 0x3030232205000d71, 0x5001b32600b43010, 0x3b30100b8372011, 0xc20500a520203132, 0x4000163240222332, 0x4535003a120500, 0x2a204017935100ea, 0x20501a9360003230, 0x102b234000a72300, 0x26833202fc330024, 0x563002f524101ceb, 0x43004432000a1203, 0xa5203034633001, 0xba20400bb31200ae, 0x21400f3370009327, 0x2c8a03009b3020, 0x4020402ff204022, 0x3321009b30300b93, 0x4001f93700108205, 0x77b62020e22100, 0x1c301001821000c8, 0x22500f136000b721, 0x300dd33600206210, 0xd3343029833001a, 0xd351015834000db3, 0x14006234000d3372], fw [0x19a350003620502, 0xc63600340a30012e, 0x63000073120138a0, 0x10082323013e3060, 0xed2040062360004, 0x730201b33230218b, 0x1500e7203016b321, 0x23634100dea0302, 0xa5206004c370008c, 0x21200ca306022d20, 0x6013f31500e22050, 0x7620301a6a0200b, 0xab120218b2300dd2, 0x50210b4301ad371, 0x101234024322101, 0xf82040267a4301a0, 0x35000e2212001a34, 0x1e320400b83620, 0xfd21000d1224013, 0xfa0102a520401fd3, 0x5021921200e2243, 0xc430401ad31600, 0xcb20501e033000f9, 0x3710160212001021, 0xc8204029f2040, 0x284332013522302e, 0xf332005720301c63, 0x7000533010028a02], fw [0x27a4101c634000, 0x60224013c204010b, 0x33000692040245a2, 0x5220202d82700, 0x145212015d212017, 0x321005db60036da, 0x3001c23700128205, 0x15121401ac35001, 0x5021200012200288, 0x206034b33200fa35, 0x101f4351026b3060, 0x4b220018eb21008, 0x1230011720501983, 0x502502060114204, 0x14422300ba70203, 0x37332000c6010370, 0x305021b204013d21, 0x300a632100972100, 0x34f26000e8352010, 0x2205010022100ff2, 0x4012e22300b7b21, 0x1c6330037b30500, 0xe6342003c76000fa, 0x37101f9340013e31, 0x20027b0501f93500, 0x242040155315008, 0xe225000320303063, 0x401d3312012da30], fw [0x173204010022401, 0xa6b1400ff20500bf, 0x3400022332005a24, 0x301d2371012eb620, 0x3fb01004c340031, 0xa340014b20301942, 0x2401842200021b50, 0x26b370008630200, 0x25230002b21001d6, 0x204002224000f423, 0x2d820601402400, 0x1a3500356206020, 0x320501103020005b, 0x41017e203017d214, 0x1ad326030220402, 0xb823101602040158, 0x22100e232303a920, 0x5017a213003f6300, 0x2b232001f71400f, 0x6a0301c230400ad2, 0x4004d3700245a24, 0x53221001336203, 0x142300046a6001eb, 0x2040365e04014f21, 0x2000a36201793410, 0x77a60014e312009, 0x1714022e20402053, 0x5016621400f2342], fw [0x2f43120335b0503, 0x7b30602073320218, 0xa01000a34202bd36, 0x1134300057030, 0x1bb22100c922101a, 0xe306006d24002b82, 0x40005bb040035305, 0x144b04000830401, 0xcd212021872102bd, 0x34002a0212030220, 0x50193203005e3610, 0x2c63500263350000, 0x5a6001c820402032, 0x40011332002a205, 0x1cea2003a920703, 0x69205005336200b0, 0x3120251350025734, 0x2d824000466040, 0x5bb03018620500c, 0x9243011320400063, 0x20144b62032d304, 0x1e8316018422500, 0xe932401802040279, 0x204017822401a673, 0x10100210015cb600, 0x179361009b312018, 0xf21200ba760003e3, 0x60026b34001d8371], fw [0x236371031e33200, 0x30b0400be312003e, 0x34001f930602f634, 0x1e322400b63050, 0x2e422101b4b61003, 0x721202e936000453, 0x40004b2300006301, 0x30c33200ba60501, 0xb320500852310160, 0x20502c634001ef20, 0x202e9340019a3400, 0x2a207013131402a, 0x1212008f36100207, 0x4001a82320081220, 0x28a33000c220302, 0x7034000001000042, 0x321002320501c420, 0x401f522501852040, 0x1c0204001e33201b, 0xa2240143210013fb, 0x3007e362019fb03, 0x94221024920401, 0xaf204018520501f4, 0x34101ab204030e30, 0x40013352017fb600, 0x1e9b2101b3206014, 0x7304014020502593, 0x4002c320501dc213], fw [0xb933002ef31502, 0x23224015e2300216, 0x350022822601b322, 0x10345370005b7140, 0x28d2030347330004, 0xe303019837001823, 0x21015c614022d204, 0x5da61008430301, 0xe9b62008f3320335, 0x730000db04039223, 0x2035520502c8a010, 0xe4b52008122100a, 0xf2210127330005c3, 0x30022f22000d5321, 0x101221016020300, 0xf83400289204007e, 0x343000a313017520, 0x40156a6101e42030, 0x33576000f1370003, 0xfa6101fa36001fd3, 0x4001f720302b2305, 0x24f205005ba1200, 0xd820202a520700a7, 0x205013f72101f437, 0x100e83200269a130, 0x21d214031675101e, 0xf205006a31200b63, 0x6001a6b15006a325], fw [0x20a32017c32101, 0x123000543300232, 0x2040196370038020, 0x4025020400b52060, 0x22a2320305306025, 0xe213023a20402282, 0x2500fa36100ba712, 0x232230016e27001, 0xc83010261204025a, 0x35002f33230019a3, 0x201fd33000932400, 0x2053400062370035, 0xfb50030027001862, 0x20178321003e321, 0x39f23001b820403, 0x22a02013324002cd, 0x22101c8221019220, 0x600e636202de2040, 0x5ba51026334002e, 0xf3710003212000da, 0x1300923310165243, 0x107321030e30500, 0x7d20301a821402a1, 0x203018520602d820, 0x500dd37202b23700, 0x2282040192270015, 0x202022f22101ac3, 0x600522030398204], fw [0x151204005221200, 0xe63310356204030f, 0x3400365500006520, 0x3014027002633600, 0x12d23001a672102d, 0xcb4000dd34302a93, 0x7101163050043a32, 0x25723400a637000, 0x3924201252120257, 0x3600209b40000da2, 0x1031a35002923410, 0x1eb221016b330002, 0x3202004731200d33, 0x62007d2020046b50, 0x5537002d823002, 0x53700196340018b, 0x221024d21300b835, 0x20030a3200133420, 0x24b212017f72400c, 0xb35200c430501203, 0x21011520200ca312, 0x210b21003076000, 0xcb32600343310245, 0x2240027a43019223, 0xf8370018f2030, 0x5e33200b4204016, 0x83040021a32029d2, 0x14002c321022d207], fw [0x19b6202a723000, 0x5e3410027b210121, 0x2320315b40011a32, 0x1000db54000cb430, 0x29236102a5205000, 0x320203a12040005b, 0x13004c3060216360, 0xdb63004d30502, 0x6836100113210072, 0x25200b6370010434, 0x145203017d3050, 0xad206003920301a, 0x360001b34300f83, 0x5011272600e8312, 0x379330010430500, 0x3e33000652420384, 0x30500a1312030024, 0x26121200163130, 0x38a20502af260000, 0xc201037424000fb3, 0x5001b92130194270, 0x21d204019220500, 0xf42400250207026e, 0x22402da315003720, 0x2000121301ac3070, 0x337371001b325019, 0x636001aa21200f33, 0x5002ada03028d213], fw [0x9c2, 0x30025f3700285360, 0x38a230004f23102, 0x1c204031f2040050, 0x321001fb430028b6, 0x201b4b510027b630, 0x25134002d0214021, 0x714029a10102106, 0x140021b62038e350, 0x4d3040020b6203, 0x6e305000db050322, 0xa03029c2350189b5, 0x201d127000612320, 0x4e3120269101010, 0x733101b474101942, 0x4005030300ca340]]
def PTl7 : List ℕ := [fw [0x21240000200000, 0x5b23002f2210037, 0xb2100010000009b6, 0x200261000002b700, 0x1a1000009605000, 0xea13000e70400337, 0x50004b410005221, 0x38b20000fa3000, 0x3f100002b6040007, 0xa03001db70003470, 0x5000e32100103060, 0x4b720014b20002, 0xdf020006b62001e7, 0x3000062210021221, 0x9221001a75000, 0x39603001ab500003, 0xb65001aa70001622, 0x1000da230040b400, 0x3b23000a621002, 0x46040002b5100377, 0x40001b54000fa04, 0xca320004b6200, 0x3d20600413030008, 0x1050002b23000c60, 0x40018604000ba320, 0x1b210028713001, 0xe7210006b72003f7, 0x4000aa230000000], fw [0xbb410011a4300, 0xcb72000ab540003, 0x7040018100000d70, 0x5000cb600028b510, 0xbb720008102000, 0x81030015b700009b, 0x54000ab730008106, 0x1b70000400000, 0x1eb3000147040004, 0x1000010a43001f70, 0x30008b43003e6040, 0xfa200009b72000, 0x2b21000fa320002a, 0x700029a040007b41, 0x8b61000274000, 0x212300039100000a, 0x2210007b73000f60, 0x40027b620014b300, 0x3cb500007a70002, 0x91000011715000cb, 0x62002ef600003000, 0x6b15000da6200, 0x28e040010a30002b, 0x71600146040006b7, 0x30005b15002f6070, 0x183210010605000, 0x6605001e321003d6, 0x5002b7140037100], fw [0x2f100000d62300, 0x1f606000d000001b, 0xa430028a61002110, 0x2b6100413700, 0x33a400005707001, 0xb21001c10000103, 0x30001d100001aa43, 0xc000003da0600, 0x39b6000166050019, 0xa32000eb54000560, 0x6001861000021000, 0x28e500026727000, 0xb00000076040017a, 0x2000eb730006a30, 0xa000002ef2000, 0x16a4300090000015, 0xa32001bb600036b3, 0x24a2000126210, 0x80000007623000, 0x70000040b60000db, 0x54003d203000f605, 0x11730002de0500, 0x43210014a32000d, 0xb73002f6050002b5, 0x570500060000, 0x13a12000cb14001, 0x3b70003cb200012a, 0x43002f7150005000], fw [0x15b72000f00000, 0x40a2000166030004, 0xa5000027300041b0, 0x30011a3000121010, 0x292040038b30000, 0x31000002a600013b, 0x43000da30000a604, 0x18b610038a7000, 0x14b72003b1000012, 0xb01000eb700003b2, 0x10002a410013b720, 0x11b150014705003, 0x92030013a500012b, 0x730027b60003e603, 0x2fb71001134000, 0x11b73001d6060037, 0x7210038b50000e00, 0x347060006a700, 0x38a50002ee30002, 0x2a030010b65002ef, 0x50002df05001b100, 0xfb14000bb6000, 0x1d604000b7040010, 0xb730006a60001ca4, 0x3000fb72000a6030, 0x1606001bb40001, 0x6a70003ab500040b, 0x7000137200037b60], fw [0x11370001660600, 0x7a21001cb230028, 0x100001eb210038b6, 0x23700006a710, 0x9b30002fa21001, 0x2a210036b60003da, 0x30003b030022a21, 0x11305000d30400, 0x1e3300024b600005, 0xa210013a20001400, 0x1bb73000a1000, 0x34b700021a43001, 0x3000001ab1500120, 0x39a030018b43, 0x63150020a3200, 0x4b400006b600007, 0x7030011000001aa5, 0x17b43001ab730, 0xa6050033b70001, 0x9b720018b7100053, 0x150040b50001ea43, 0x17b720014a3000, 0x12b61003ca600038, 0xa60003b6030027b3, 0x9b700015b540, 0x28f500012a40001, 0x12b600016b, 0x730007b51002de02], fw [0xd2230006b4100, 0x6a40001eb650026, 0x604003ca300033b0, 0x5002de03000ba300, 0x21a70001fb01002, 0x8f54001eb2300096, 0x40034100002f604, 0x37304004110000, 0x3ba700019b70000d, 0x6240027b40001072, 0x1003da70003f3040, 0x2b40001db54001, 0x9a400011b30002e1, 0x3ba60001db71, 0x157040028f0400, 0x38a200007223003d, 0x60400417060027a2, 0x30026a43001a0000, 0x23500040a50000, 0x2b100017602000e6, 0x30033b400001b30, 0x39b620021a6000, 0x7602000ca300021, 0xb720024a32002210, 0x40023a3200266070, 0x160000012b71000, 0xd305001f60300076, 0x2100150000033100], fw [0xf204002660300, 0x2721001f6040024, 0xb54002df030015b6, 0x1f0000012a500, 0x1ab400023b04001, 0x13150028f650016b, 0x61003b605001e000, 0x24b72003e60600, 0x1176000036070023, 0xb720018b60002660, 0x5001fa03003fb500, 0x103210037b04002, 0x2102003732100221, 0x3001c6070002a50, 0x103700015b3000, 0x4177000221060010, 0xb720011605000f31, 0x4000160500333050, 0x106060030610002, 0xef300022b6100101, 0x14b700013b20, 0x12b51003a35000, 0x1ab700007603001d, 0x9630000a20, 0x30020b5400001050, 0x21b73002b704001, 0xfb540028104002ee, 0x40001a3500020b72], fw [0x13b50000f70400, 0x2460500260000003, 0x7050028e63000360, 0x6000bb70002ab610, 0x1b100029b65003, 0x3770001321200281, 0x200240000005601, 0x29b73002810600, 0x166040040a400028, 0xf61000c1000028b3, 0x200296060040a700, 0x3304000ca70001, 0x6b72002df04000b6, 0x50002a710007100, 0x1d603000db7000, 0x28404003fb300022, 0x1c603003ca5, 0x1074000317030, 0x7b72000e703003, 0xab300011a710010b, 0x50007704001c604, 0x12a41004022000, 0x34b3000247050029, 0x6050019b500026b6, 0x50028f60000e1000, 0x14a600025b43002, 0x7b730003b100039a, 0x700004a600026b23], fw [0x2cb540028e5200, 0x9a30003fb70000b, 0xa70002cb720013b6, 0x7605003ca400, 0x10b060032710000, 0xca210002b60000fb, 0x200011b70002a000, 0x2bb65000ab7000, 0x2ef40000c6210011, 0x330001fa04000b10, 0x2bb2300207060, 0x13a300000a10002, 0x9603002de06003fb, 0x4001ba40000f701, 0x1eb70001720200, 0x36b40000ab600005, 0x70300107050010b4, 0x333700018a610, 0x40a600009a70000, 0xdb30002a102000c6, 0x5002a103002d602, 0x3a7500028f0300, 0x1721002b605002a, 0x1060018705001222, 0x10006b61001bb700, 0x3cb60000da70001, 0x5a62000db72002ab, 0x430004b600017603], fw [0x3e6050017b7000, 0x21a400033b300012, 0x301002f621000d10, 0x1d6210027b700, 0x1d7030028e42002, 0xee52001f3010006a, 0x4200157050028e02, 0x4a40001fa7100, 0xe7210006602002b, 0x6060021621002da0, 0x2000277000023600, 0x146050027100003, 0xe100002ee6100311, 0x20018b700038b40, 0xda600004b3000, 0x1662100301020030, 0x10300156050001a7, 0xd725002de140, 0x2e1030013320002, 0xe1060020b7000072, 0x30013a400006705, 0x2ef63002d10200, 0x2d103001f607002d, 0x101001da21002df1, 0x2002f60300056030, 0x29a03002db43002, 0x8f130028f0200181, 0x10028e130001100], fw [0x18614000132100, 0x2ee600005100000c, 0xa6000247040028f5, 0x30004b5000117210, 0x3ca20000f601003, 0x6100002ef31000e6, 0x5002e502002ee31, 0x6b30000fa6000, 0x3334000001000028, 0xf510012a61001073, 0x3721002df240, 0x1f1010026707002, 0xb603002de24001bb, 0x50000ab620002b30, 0x7705002060200, 0x2fa04002de630028, 0x505001f203000910, 0x2d50000027270, 0x72210018704002, 0x1605000aa2100337, 0x400023a700010b70, 0x1e7060011b2100, 0x40b300024a600038, 0xb700038a30000fb3, 0x16b7000320000, 0x31000002b100000, 0x275000406200018b, 0x210030000003cb30], fw [0xdb60000662100, 0x347040002a310011, 0xb60002ba05003960, 0x40037b3000284060, 0x2b6070021640000, 0xda610028e61002ef, 0x32003ab600006a32, 0x11740000170400, 0xdb050041703001f, 0xb310028e600012a7, 0xc22100187240, 0x12a510017704001, 0x87030040a3000005, 0x17604000eb21, 0x2de53003ab4000, 0x1da70002da030006, 0x100000db04002ba0, 0x600111000019a600, 0x3fb60002fa03003, 0x9a60002920300017, 0x5001f1000005604, 0x1c605002f20400, 0x572700285060016, 0xa210003707000472, 0x1000234000037030, 0x2a400040b20000, 0x7a60003a10000001, 0x3001bb30001e705], fw [0x1c606000d60500, 0x21a300016100001d, 0x2210033b60002d50, 0x10009a600011b050, 0x14a20002b206001, 0x4b60000ba6000296, 0x4002ee210037b50, 0x1ab30000e60400, 0x36040018721002e, 0xf51000fa70001f61, 0x5004170400177020, 0x33730000aa03003, 0x6b500013b400028b, 0x60002df640041705, 0x11b400003b0400, 0x24a30002ef530000, 0x1040001604003d10, 0x19a50003cb700, 0x2321001f204002, 0xdf620009704002e5, 0x5000e7050021630, 0x4a30003ea7000, 0x562100037060001, 0x7060005605002d50, 0x60036b700009a210, 0x28e030026606001, 0x7060015100001c7, 0x6002f203003cb40], fw [0x285000000b3200, 0x305000010340003d, 0x606000fb600014a7, 0x2e500003d6030, 0x117050010305000, 0xd704002e4060004a, 0x32000aa700005607, 0xb604003960500, 0x2330002ee630041, 0xb700004b21000fb7, 0x2ee200007b700, 0x2d401002d202002, 0xde12002ee5000337, 0x600023a200006715, 0x2b205000aa6000, 0x462500207050024, 0xb700008104000571, 0x50003a430018b620, 0x7b600005704002, 0xf6060000b600017b, 0x60003ab700029a70, 0x6b40002de0400, 0x37b700024b200011, 0x77000085000002a4, 0x3000e7060013a600, 0x13a700024a70002, 0xe5060001a3100113, 0x600038a400033330], fw [0x92300010770000c, 0x6250002760002df0, 0x6000332100121000, 0x18a720009a32000, 0x1b20003b6040017a, 0x700016706002d100, 0x1e1000008a2100, 0xcb300012a30003c, 0xa700007a230010b3, 0x1eb400012a600, 0x6a210004b70000, 0x1a300021a2100096, 0x210027b500003303, 0x6a43000d60400, 0x113210013b30001f, 0x605000f705000010, 0x10024b3000001020, 0x333600005a43001, 0xd6050000106001ab, 0x6000057060009b60]]
def PTl8 : List ℕ := [fw [0xe030000f5300, 0xf5100005050000, 0xf100000e420000f1, 0x300005000000e130, 0xe520000000000, 0xe500000e6300001, 0x100001020000106, 0xf610000b3200, 0xb6000004040000, 0xf6500001040000f5, 0x40000a100000e120, 0xf640000400000, 0x504000040300001, 0x30000f420000405, 0xf600000e6400, 0xf500000f620000, 0xe320000e43000040, 0x20000e1000004010, 0xf520000e04000, 0x50200005010000f, 0x320000e530000e54, 0x5030000e5100, 0xe140000f030000, 0xf020000f140000f0, 0x400001050000f120, 0xf430000f63000, 0xe020000e650000e, 0x620000e600000100], fw [0x4, 0x60000e610000506]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 105 (Sgen 105 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_1 : span (Z 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 1 0 = true := h_3_0_1
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_4 : span (Z 4) 4 12 = true := by decide +kernel
theorem j_4_0_16 : span (Z 4) 16 0 = true := @span_join (Z 4) 12 0 4 h_4_0_12 h_4_12_4
theorem z_4 : span (Z 4) 16 0 = true := j_4_0_16
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_10 : span (Z 5) 10 216 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_34 : span (Z 5) 34 192 = true := @span_join (Z 5) 24 192 10 j_5_192_24 h_5_216_10
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_226 : span (Z 5) 226 0 = true := @span_join (Z 5) 192 0 34 j_5_0_192 j_5_192_34
theorem z_5 : span (Z 5) 226 0 = true := j_5_0_226
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1116_7 : span (Z 6) 7 1116 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_19 : span (Z 6) 19 1104 = true := @span_join (Z 6) 12 1104 7 h_6_1104_12 h_6_1116_7
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_67 : span (Z 6) 67 1056 = true := @span_join (Z 6) 48 1056 19 j_6_1056_48 j_6_1104_19
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_163 : span (Z 6) 163 960 = true := @span_join (Z 6) 96 960 67 j_6_960_96 j_6_1056_67
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_355 : span (Z 6) 355 768 = true := @span_join (Z 6) 192 768 163 j_6_768_192 j_6_960_163
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_1123 : span (Z 6) 1123 0 = true := @span_join (Z 6) 768 0 355 j_6_0_768 j_6_768_355
theorem z_6 : span (Z 6) 1123 0 = true := j_6_0_1123
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_936_6 : span (Z 7) 6 936 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_30 : span (Z 7) 30 912 = true := @span_join (Z 7) 24 912 6 j_7_912_24 h_7_936_6
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_78 : span (Z 7) 78 864 = true := @span_join (Z 7) 48 864 30 j_7_864_48 j_7_912_30
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_174 : span (Z 7) 174 768 = true := @span_join (Z 7) 96 768 78 j_7_768_96 j_7_864_78
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_942 : span (Z 7) 942 0 = true := @span_join (Z 7) 768 0 174 j_7_0_768 j_7_768_174
theorem z_7 : span (Z 7) 942 0 = true := j_7_0_942
set_option maxRecDepth 1000000 in
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_36_12 : span (Z 8) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_48_12 : span (Z 8) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_60_7 : span (Z 8) 7 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_19 : span (Z 8) 19 48 = true := @span_join (Z 8) 12 48 7 h_8_48_12 h_8_60_7
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_67 : span (Z 8) 67 0 = true := @span_join (Z 8) 48 0 19 j_8_0_48 j_8_48_19
theorem z_8 : span (Z 8) 67 0 = true := j_8_0_67
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 105 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (19 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104182__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104182__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249537987976364032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249537987976364032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104182__k10.upper, PEqualNP.Outside.V_meta_104182__k10.lower⟩
