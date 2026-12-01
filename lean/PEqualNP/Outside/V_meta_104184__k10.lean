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
namespace PEqualNP.Outside.V_meta_104184__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffff0fffcfff0) 64) 0xffffffc088880000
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
def rowsT : List ℕ := [3, 4, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 18, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 80, 81, 81, 81, 81, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 19, 68, 69, 38, 70, 23, 39, 71, 40, 72, 41, 73, 42, 74, 27, 43, 75, 44, 76, 45, 77, 46, 78, 31, 47, 79, 48, 19, 49, 19, 50, 82, 52, 84, 23, 53, 85, 23, 54, 86, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 40, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 100, 39, 45, 53, 101, 68, 72, 69, 73, 70, 74, 82, 71, 75, 83, 82, 84, 88, 112, 83, 85, 89, 113, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xe38f, 0xe33c38c3c3c3c3b, 0x99cce5e38f0e33c3, 0x8c1c1c1c1b99cce5], fw [0xfc01, 0x1fc047f0e4e4e4eb, 0xe1f0f9fc000fc003, 0xf0e0e0e0e3e1f0f9], fw [0x2492, 0x2257fc90ff00ff03, 0xfe00fe00000003fc, 0xff00ff03fe00fe], fw [0x4924, 0x44a88925ffff0003, 0xffff000000000000, 0xffff0003ffff00], fw [0x924f, 0xf901124afffffffc, 0x804021000ff00000, 0xfffffffc000000], fw [0xfff8, 0x8003ffff49494955, 0x2a9548fff00003ff, 0xff00000000000000], fw [0xffff, 0xfffe200092929282, 0x552a96fffffffc00, 0x0]]
def NN : ℕ → ℕ
  | 3 => 2
  | 4 => 31
  | 5 => 269
  | 6 => 1343
  | 7 => 1095
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc1d1be2eb2ba00b0]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff40a316, 0xfd46c6b2fb7bc0da, 0xee91b157e8e35146, 0xd95ef49bd9135a33, 0xcfb7df23c9fb9cb5, 0xbe401c8bbcb37450, 0xba874541b3eb2cb3, 0xb29ca2259b95bc5e, 0x9b7479e09a8474a1, 0x8edffc398b200ffe, 0x7897babe641912d2, 0x5fa0ad2c451bcaf5, 0x3ce717f13bdf4644, 0x3598197134e451f3, 0x259bc5c5113c1189, 0xe3cba0009937b29]]
def HTl5 : List ℕ := [fw [0x39a4177d396802b4, 0x38ecc0c0379ff2a8, 0x37537186356b9cf0, 0x34bf0f99322357f2, 0x320ceceb31b68aee, 0x31aa28de30b2e4d1, 0x2ed51dc12e447ee5, 0x2ccaae912c496212, 0x29d29bdf2915969d, 0x290c7a5528b276c1, 0x274f0c59263a6b84, 0x2547382724f4e191, 0x22b9464220d90333, 0x1f3763971ead67b0, 0x1e4938071b8805f3, 0x1ac102441a8aaef6, 0x19b07ba718e7552d, 0x18799f5216ed78c9, 0x16b47ee6164084ce, 0x148862bc1454c7b2, 0x135ba6b612bd5ce4, 0x11e6303e11c534ad, 0x113ce6f310db8e4d, 0xe51f9990d6b023c, 0xcbca27f0cb03ccb, 0xcaef32c0c8b3c72, 0xb73c3b40b2ce7ac, 0xa31445109b9c823, 0x9520a5407490ba5, 0x701dcba048e5320, 0x2e47a5901facf8e, 0x192cdc400334980], fw [0x78b9ae65763629a0, 0x74f6031d74e6b71d, 0x74b55110740c07c5, 0x72ee1e01721ea651, 0x712044017023336c, 0x70064fb36bea3c55, 0x6b9706a66b773cd3, 0x6a561294697fbcd3, 0x68fccba068086f80, 0x662b3a30660ddd99, 0x646805b863d78346, 0x61d9c209618e27af, 0x6069a6a76066f735, 0x605adabb60477ef6, 0x5f87cf585f8760ad, 0x5d8df2f45cf47252, 0x5cce12655c1810ae, 0x5afd6cba5a202dcd, 0x5a08ead159fdd1b3, 0x582d2a33580dac9e, 0x57d61f8b5723e583, 0x54dbee6852f37b0c, 0x52674e6a5179e570, 0x4fe10e244e201ad4, 0x4dd2dd0a4d12cab4, 0x4cd9b5764a2bd4c2, 0x492ad626490935db, 0x45bdd85c4564523f, 0x40c6734d3eddf71e, 0x3eb4c6fe3e8059e9, 0x3dfb0d363df74173, 0x3df191993c84bb5d], fw [0xb301b04db2f96612, 0xb2b615e5b19e34a7, 0xb19d2862b1908d76, 0xb17a4080b14e27ad, 0xaefa4169aef7ae32, 0xabc46708ab6e421a, 0xaa34028baa1ba74d, 0xa88bbbeaa5d73d2b, 0xa2ff479da2e0a5e6, 0xa27a6b5aa02e9284, 0xa00cdeae9f10a8c0, 0x9d2a073f9cc61015, 0x9bf8abac9a7c6425, 0x9a18164a98b44a13, 0x97730aa9970e0a64, 0x9687d1bc94e4e5d3, 0x94941d7093d33582, 0x93c2684692f8862a, 0x901a50458fe62f5d, 0x8e67950c8e65203f, 0x8c339b948b7b9be9, 0x8a83309a8a537f9e, 0x8981bf8588169dac, 0x87d7c471873b6691, 0x85e077b084e418da, 0x842e4cec82754b73, 0x82292a5381a322af, 0x8193e7d880c56567, 0x7fafc94e7f787292, 0x7e7a2a2f7e59d99b, 0x7d2d9ba07c69312b, 0x7b070a217a3d6b45], fw [0xef657b2fef38a4db, 0xef1fa973ecf8d5b6, 0xecefc7c7ec60af2b, 0xead00ebce95901fc, 0xe85c8d3be8212267, 0xe6d41bc7e66ff174, 0xe572eefbe55a5b80, 0xe53706dee49fcfa4, 0xe4577c88e4279b7a, 0xe34634cbe2953168, 0xe180b03ee16a2507, 0xe081a861e074850a, 0xdeb5b9e3de1f9102, 0xdd148925dbca7214, 0xdaac8850da905d07, 0xd9fe3ad5d8e35ec8, 0xd842e3fdd7a1bc63, 0xd6e98264d6d6a6e1, 0xd6c1ef95d6c0e7a3, 0xd5ecbb00d4b5e83a, 0xd407c73ecf5c1bd8, 0xcf00fe0cccd3aa3c, 0xcbe1ad15c94efbd2, 0xc7e36c4bc73dde13, 0xc6ad3f37c51a9b4a, 0xc38483afc26699eb, 0xbfa4ec47bd36773d, 0xbb3957b4bb295c8e, 0xbb220694baf5af36, 0xbae70875b9b447cd, 0xb91b3b71b74eff1c, 0xb6a2b540b6561556], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff2f863, 0xffdc6f12fae3b55c, 0xf9e4390af89abc9d, 0xf80004eff75c0f4e, 0xf52218eef353d6ab, 0xf2775ce2f199d0e7, 0xf1584e94f03d9337]]
def HTl6 : List ℕ := [fw [0xbcde3e90b560d1f, 0xb250ea60b21d85b, 0xaea02930adc7d55, 0xa974d1a0a11ee26, 0xa0f914409efa1fc, 0x9bae37e09b8f8ec, 0x94654d908e35042, 0x8e0b53b087d0ead, 0x7cea1cd079f0b9a, 0x79355cf078883a8, 0x769d377074e9dcd, 0x6816c070679e4cd, 0x63052cf060df966, 0x5fc8238058bf3e4, 0x4fbba2404db1214, 0x4cf2ff50423e7c0, 0x42234d5041396fb, 0x3eb1cbd03cb24be, 0x3c8adf303b8d787, 0x3a8c8a402cba296, 0x2afe58902357406, 0x2205231021835c4, 0x200c1a901fec954, 0x1f30de701da1ace, 0x19e4fc80134f70e, 0xf4cd4e00e7d78b, 0xe6f52100aae368, 0x83e022007cdc8c, 0x6fa264004e2283, 0x430a260036a258, 0x2a2e5c001ac8d7, 0x10bf4b00027e62], fw [0x167aaf541648d7fd, 0x1648cb561627770f, 0x162190d915fb622d, 0x15f9a7581583d2e6, 0x157a9ac2155a1644, 0x151e90fb151d8da4, 0x148de9fa1479362a, 0x1474bd1014065ce9, 0x13be113d1386c2dd, 0x13712317136b402a, 0x136957d01368d31f, 0x135ba6b61341a7da, 0x1326d9e612fb42b9, 0x12d097271259bac3, 0x1235f02c122cdad8, 0x1214ca3611fcb579, 0x11d42eb011bfa2d6, 0x11b4b0101170701b, 0x113fbdaa111d06f4, 0x10cf879a10cb4df4, 0x10c88bf61095c0c3, 0x1029cba81003c774, 0xffbfcb20f0fdb9d, 0xec8cb050ea7e567, 0xdfeb25b0da51573, 0xd827a370d6b023c, 0xce360330cd8a7c6, 0xc954ae90c86afa6, 0xc5fd3bd0c5a97bd, 0xc4643de0c3d3fab, 0xc3bb14f0c306784, 0xbfcd9410be59a5e], fw [0x20eb2ce020b7fe54, 0x20aa2f9d20713c65, 0x206d1c10205d8d1b, 0x205c3dff20314d07, 0x1fa01eee1f8a647f, 0x1f82a7d21f7ed5d7, 0x1f7c2ac71f4d1651, 0x1f18df6c1eb22979, 0x1ea0050d1e6cd9f4, 0x1dd344021dbd343c, 0x1d9151a61d53d351, 0x1d4bd9fc1d211f6b, 0x1ccf24121cc9876d, 0x1cb76fc71c8b2c6b, 0x1c4fd2131c4d70f9, 0x1c3011901bfba4cb, 0x1bfac6611be295a3, 0x1bce5db51b943745, 0x1b6bca951b6696c6, 0x1b59f6ed1b5883d4, 0x1b2f78fc1a9c39fb, 0x1a8f1feb1a71f489, 0x1a33ce221a176e0c, 0x1a073fe01959cacd, 0x195299c4192184eb, 0x18b5c1961858a041, 0x182e7be6182bf8aa, 0x1823159b18193a1e, 0x17fa32d817c2be3b, 0x1784c01117559043, 0x1731bc2c16fceb92, 0x16e6307d169a5fb6], fw [0x2e1877342e093caa, 0x2df8c70d2dec14e6, 0x2d361de22d1e4336, 0x2d0531e92cf9f8cd, 0x2cf8b02e2cbaab75, 0x2c9636be2c156513, 0x2c078f4c2bb7117c, 0x2baf46352b41311e, 0x2adb2dee2acd70a5, 0x2a94b1fc2a76a2b0, 0x2a5096122a42706d, 0x2a2bcd892a0f0c75, 0x29bf68d3297cf6d1, 0x2936453928abde96, 0x283ed9d328252120, 0x27d945a52739036a, 0x26b586662696db9f, 0x2685d3fc2672ca57, 0x2606e63225c8689c, 0x25c7a4af25909e87, 0x258ce3bd258b6531, 0x257d0671250b3b18, 0x24ff08e524e8fc6e, 0x24b401a424a5c222, 0x248c324324517e44, 0x23ed4b6123a413ae, 0x23909c5523801f87, 0x2375957423598772, 0x22bda26222832d7d, 0x2257dc8b220dc124, 0x2201b79d21a0e3de, 0x2179cd1b2104a42c], fw [0x3955ceb13953130b, 0x394d47c9393bac17, 0x3918e345391281c2, 0x38ff536638fc32a4, 0x38f5acb438ad1bd0, 0x38a93a653849f55f, 0x38273b5e38126c62, 0x37fa650a37da2f6d, 0x3791282a37091bd7, 0x36cafdae367a8cb4, 0x3674d8c035d75f3c, 0x35bacc6035a856df, 0x359188cf356b9cf0, 0x3559419335273e03, 0x35097d9f34b5ac9d, 0x33c11c54338c5e36, 0x337412c03371288c, 0x336d2db73356fc58, 0x3348784b32eed066, 0x32c3a61132735321, 0x326b764132308425, 0x31b57c1731ae7ea3, 0x311e4d6a30e7603f, 0x30e2e29630c4b11b, 0x30bcefc6309b9a41, 0x305090433039515e, 0x2ffbe2392fa6a6a1, 0x2f5298ee2f3db41e, 0x2f164a0d2ef51fb7, 0x2ed438162ea20d7b, 0x2e640f982e37c3ae, 0x2e2f14ce2e2490ac], fw [0x447b2b00446bb50c, 0x44562c41443a2c0c, 0x4406647643e07517, 0x43c30d3b43820972, 0x437b7ce9436ab845, 0x435687ea433dfca9, 0x433d1ac043253c95, 0x43036cd442b27a75, 0x428ba1f942145405, 0x41eead17418f8d45, 0x416beac1412dcc98, 0x40c7154640969609, 0x4077adef406b0f85, 0x405fc6c4402a329f, 0x40226758401dcf7d, 0x3fef93503fe11d96, 0x3fb452413f440e25, 0x3f1d47613e638a8c, 0x3e46e15d3df469d4, 0x3deea1bc3dd15396, 0x3d6d5f373d698141, 0x3d68c6663d5054d7, 0x3d40b4ba3d3902e7, 0x3ce943203ce8f1a9, 0x3cac5f363c85f1ab, 0x3c7dd00b3c514fcb, 0x3c3d5a153c1596da, 0x3bea02133bc60dec, 0x3ba7603d3b0d5e2e, 0x3a76b1ca3a5cdbc4, 0x3a5b91163a42b39e, 0x3a3b89bf3a0f4068], fw [0x533fdba852e2869e, 0x52ac0da05276c72f, 0x524474b9523879c2, 0x5229876a521f0183, 0x51bc71fd51b3d5dd, 0x50f7fc7950a5e099, 0x509ce64250740903, 0x505d233650392f0f, 0x4fd3f7614fb32714, 0x4f3814ef4f327b1a, 0x4e8fcd884e311f19, 0x4e0f483e4dfdab56, 0x4ddbe9674d743c7e, 0x4d50134a4d0f1882, 0x4c95109b4c8b9cd7, 0x4c7ec8be4bda78c6, 0x4bb1e8fa4b6fa110, 0x4adf35484a7c72de, 0x4a63f7224a587eb7, 0x4a1829db49b7b861, 0x49b7068a4937e3ea, 0x491d95da48d8e21b, 0x48d44f61489e6ae2, 0x4897ba41487f3fc3, 0x47c959d647b675a6, 0x47aebb49474a9cd5, 0x46c0c6db4694a3a0, 0x4688b5ab465c1b89, 0x46289d3a45a896e5, 0x458ec82c4582987f, 0x4571d063456cbbd2, 0x44f343b944ead76f], fw [0x5dc64bae5d990aa9, 0x5d9665fb5d1687dc, 0x5cf260e65cdf7a85, 0x5c86a6f35c76bd86, 0x5c73aed75c568027, 0x5c2279395c08fba0, 0x5bff2b905bca3cc8, 0x5ba253be5b98dd9b, 0x5b81519e5b7971fe, 0x5b775e135b70b141, 0x5b36a38a5aac6c1b, 0x5a9e6bcd5a80d548, 0x5a4ad4035a3f591f, 0x59c74e7b59a66d69, 0x5981b8d85979207f, 0x595dc4b15940cdf5, 0x5903667558f851fb, 0x58f73a2958b9d623, 0x589792a3583451d3, 0x58270bfb57ca213b, 0x575cbbc1572c5924, 0x56e24f6156c719b7, 0x564d6ee656383ab5, 0x5586755055699588, 0x5569453055578255, 0x5545a5b554ff50fc, 0x54de30a8549ed056, 0x5493f291544f9e1e, 0x543583de53ef7e32, 0x53eea7d653e945d8, 0x53d4d92653b938cc, 0x53b0e4ff5346148f], fw [0x6ce9a0056c9a2d1e, 0x6c5521cd6c29eaea, 0x6c121e0f6bca9439, 0x6bbb6f696b5c7ef5, 0x6b4997966b22fab1, 0x6b0e9bde6aebdcff, 0x6a7c79de6a75d030, 0x6a5343de69f1bcdd, 0x6931552c692bdae3, 0x69170d85690b7c68, 0x68d5d8ea68cee9f5, 0x68b6c4ec689e714b, 0x68374977682ff094, 0x67eb16d667896f02, 0x66e2b7cd66bdfad3, 0x66ae858a66770d7e, 0x66331543656b6a7a, 0x654f184664923ab3, 0x64888a23644ab62c, 0x6449c61d63e08612, 0x639a5eb563848556, 0x632ba69662fce868, 0x62adec866273da90, 0x61ceaf0d61bc8b2e, 0x6163843f615bcfdd, 0x6105aaef60d13f89, 0x60752eae6066f735, 0x6011826260115227, 0x5f83ed715f052547, 0x5f0244f85eb2b194, 0x5ea4cb855ea04c57, 0x5e8ee8175e5fd31c], fw [0x7922ea5a788fe84a, 0x7878405777c0863a, 0x778e6b5d769867f5, 0x7673ff1676557c6b, 0x764da19f7630cdfb, 0x75d6a562758c6ebb, 0x7584cf11756896f9, 0x7524b91a751bd6bc, 0x74e6b71d74d7715e, 0x74cf8ef974c19616, 0x74b6c97a74a52399, 0x748c462d744519f5, 0x74264530740c07c5, 0x73f78d0873c9fa2e, 0x738909a773411ee9, 0x731141c772ee1e01, 0x7268e3e371d756c7, 0x71a5233e718ff280, 0x71480c10713d7429, 0x70d9cc7770bb19a6, 0x70b96f69707c1cc3, 0x7041ecbe703a2177, 0x7022fe106fe6cbfa, 0x6fe3ac296fd4b9e9, 0x6fcc0c606f90fadb, 0x6f3155aa6f299c50, 0x6f283dc66f25f793, 0x6efc5ae06ee417e0, 0x6ec5923b6ebec16a, 0x6e6fe8d16e6792d2, 0x6dcc63b56d9ce544, 0x6d86b7136d7725c6], fw [0x839dd863839b5ee9, 0x8386038583634d01, 0x833dec828334522e, 0x83320f5282feffcd, 0x82f1004d82aea3b9, 0x8296aa5d826639e7, 0x825ac5748258c7e5, 0x823f84d881c2161c, 0x81ae80ea819e21f5, 0x815d11c1810067b5, 0x80eec30f809b34f9, 0x8074dd558061b2d2, 0x8050e92e80356bb0, 0x7ff77d647f98fb90, 0x7f95490d7f70246c, 0x7f399ee17f342b5c, 0x7f33ab157f0d67fb, 0x7ecf9ef97e79662a, 0x7e660a657e2d5d1a, 0x7e07507c7dd7b31e, 0x7dcfd5db7d33ed0b, 0x7d188b347cffbab1, 0x7cf27a697cd546e8, 0x7c96bf207c69312b, 0x7c44a80c7c2878e3, 0x7c092aec7bf5943d, 0x7be16db57bc04d8d, 0x7b401e647b147a71, 0x7afbe4657af7bf25, 0x7aec9dd47aea2ea1, 0x7acead157a8a6d26, 0x7a58a0cc793c8423], fw [0x903f9130903cac15, 0x900310d18ff01e9e, 0x8feee4198fdbdf26, 0x8fa710158f680f3a, 0x8f1f73278ee69f2b, 0x8e2612698e04a9b7, 0x8dce1cdb8d7cf8f7, 0x8d0a1b058d053a5d, 0x8c616d938c388f1d, 0x8c33dce68c24db20, 0x8c0fe8938bef342d, 0x8bc475e88b641a7a, 0x8b37a78a8b33ebc7, 0x8aef14368a583134, 0x8a567d99896d937b, 0x8921430c8902b0c5, 0x88b83b1888a15de4, 0x889c8ab7887b96c8, 0x8865a9e8881aa84e, 0x87a3dc5d879fb748, 0x8775a2f2870b80a0, 0x86f07b7286efc72b, 0x86c2c2af86bccd60, 0x86b351c386a4b6d8, 0x868197c18661e3de, 0x862a0d8b85cf3632, 0x85be5e6385b73ac8, 0x85b6257485a0dd46, 0x858812a184f5eac7, 0x84e64639849f5355, 0x845254ab840516e1, 0x83bde72d83a9679f], fw [0x9fac99e09f611834, 0x9f5839b19ec78626, 0x9eab4b659e8b6ea2, 0x9e1115819d87c428, 0x9d6dc0f49d08986e, 0x9ccfb7589cb1e73d, 0x9c8dc9719c7f4cd0, 0x9bfc9dc99bfa6d33, 0x9bcad3199b7ea1c3, 0x9b7670649b6c0c92, 0x9b63dfe09b5cb068, 0x9b4c270f9b14cf23, 0x9a57b1329a55bd96, 0x9a3ba59a9a1cdf4c, 0x99fdbca099c43fe0, 0x99bf075f999fec08, 0x99288acd9890471b, 0x987b5a15985c5e83, 0x9812d04f980efce8, 0x97f0e67697d37456, 0x970ed66596164455, 0x959b75a09599c353, 0x94dcad8594d605a3, 0x94768f1e946f3641, 0x94527b53937fa972, 0x93663628935b4370, 0x9305428c92b452b0, 0x927be8be926fdd09, 0x9255a002921df7b7, 0x9201775d91eb6bfd, 0x91ab243e91323925, 0x90f50043907c16dd], fw [0xac70908dac3a45a2, 0xac00467cabc46708, 0xab58bf46ab175e3b, 0xab01e8c0aae31620, 0xaac1d723aa9b8233, 0xaa8b7da9aa4fe7d9, 0xaa29db3ba9b7d509, 0xa9ab70b3a9a7bdef, 0xa94fcea8a92b66d1, 0xa91c9ae5a9093f20, 0xa8e8ff47a8d510c7, 0xa8857f95a834faf0, 0xa7ffb705a7f09db7, 0xa7ae69f9a7adfd9f, 0xa7a6389ca762a923, 0xa69c9714a63164b9, 0xa5ee5f81a5baea11, 0xa5b5fb6aa5b0b69f, 0xa58fd28fa523de1d, 0xa50ebf26a4ce50a1, 0xa4c37493a4a75bf8, 0xa46ac985a3fa189a, 0xa3e7f774a3310b11, 0xa31cd1b2a28eb4a1, 0xa27ff477a20b3007, 0xa1ee1b10a1df4766, 0xa1b38f74a1a042b4, 0xa1271140a11232c7, 0xa0c35b8aa093d6e2, 0xa08309b6a0699f28, 0xa06777919ff221b1, 0x9fe5a5ad9fca1954], fw [0xb9c2d237b9c2a7e2, 0xb9bc075fb99e1dfa, 0xb95c941eb92f4c71, 0xb91a7d1bb8ddeaa8, 0xb8cff537b8ad0aa5, 0xb893bc40b7d63800, 0xb7bc39f8b7a86c7e, 0xb65b33b7b6406e6a, 0xb62258d2b60294b7, 0xb5cdc37cb5ab912d, 0xb5673d03b52c95d3, 0xb4c4d31ab4a87cd9, 0xb46e2ae4b458c6d0, 0xb452a8cfb451f6ce, 0xb3b31908b3a477be, 0xb38a3c1ab35901fc, 0xb33aa749b2fd0140, 0xb2c32a5eb2756452, 0xb2641be2b2058fe5, 0xb1f1c0f1b180be6c, 0xb145e191b0eb59c2, 0xb0c2549cb0ab6c98, 0xb0a0eb4ab074df6a, 0xb06b7a66b06afde6, 0xb064ab47b027a1a0, 0xb00d3a91aff20e35, 0xaf89ce11af32c369, 0xaf04731daed0feff, 0xaead789fae632685, 0xae5993e2ae552637, 0xad72ac39ad29c5e2, 0xacee7b38ac7a87d4], fw [0xc4fc4121c4b21826, 0xc4a25c56c47ee942, 0xc3fb796dc3f8a728, 0xc3f0dbe1c38ba630, 0xc382c6cac337dc4d, 0xc335497ac2ff5074, 0xc2d3c270c28f121f, 0xc28300f0c26bfeed, 0xc24181e9c20a76fe, 0xc1fdc36ec1e15fcd, 0xc1dd19d2c18fc5df, 0xc1797fbec0d925f2, 0xc0bd583ec0722289, 0xbf98d4b2bf65e0a4, 0xbf4fee05bf34f846, 0xbed4f053bea2183a, 0xbe8c1f79be54c72f, 0xbe09fe48bdf6a504, 0xbdc7ba15bda92be6, 0xbda87747bd8b1431, 0xbd77113abd71adca, 0xbd4e9a51bd36773d, 0xbd330537bd2aecbc, 0xbcffa641bcf8a0b8, 0xbce757cebccdc7ef, 0xbcb72d35bc2769a1, 0xbc211ec2bbf89e10, 0xbbc62ad4bba92141, 0xbb197ec4bafd8ed2, 0xbae70875ba997237, 0xba76bacbba6a77ef, 0xba434d49ba36f2ab], fw [0xcf07bfa9cedd9912, 0xcec4d4a0cea3583e, 0xcea1221cce9d0390, 0xce454468ce142c12, 0xcdf17f92cda5d904, 0xcda071decd88cac5, 0xcd7fcc66cd789c51, 0xcd585016ccf00d16, 0xcca58390cc8915cf, 0xcc46a2b4cc16c532, 0xcbf34ea6cbeca413, 0xcbccf555cb9ef061, 0xcb965be2cb856675, 0xcb6d36facb4e6550, 0xcb4e2b2ccb370b9d, 0xcb2e363dcabb52b7, 0xcab89a4eca916245, 0xca0a13e6c9f711c3, 0xc9ee6725c98defb4, 0xc976090fc91f5163, 0xc896b68ac894f893, 0xc8785080c8718978, 0xc86a215bc85c8ed6, 0xc8430097c83a32bc, 0xc81cf7f2c80cc8c2, 0xc7e872dcc7d3f632, 0xc7cfbc76c784ca6e, 0xc6e57f8cc67f0b36, 0xc67d13b3c64ad256, 0xc63f2926c63ec178, 0xc5b803dec5858294, 0xc54b158cc53124a0], fw [0xda61bcc5da5b7142, 0xda4e1f68da274e32, 0xd9d9f774d9727008, 0xd96788c7d947c84d, 0xd93e4aced9141a3e, 0xd8e11216d8dc106f, 0xd8aca531d8a7ef87, 0xd88dac95d83b1899, 0xd7f21f98d7cd2241, 0xd7bc739cd76bdbbb, 0xd6e8069fd6c1ef95, 0xd6a7bab7d67399cf, 0xd670e491d64a121d, 0xd612e942d5824a66, 0xd547b21cd539814f, 0xd5216d74d50080ae, 0xd498696cd4824a93, 0xd47050afd458e2e3, 0xd43d5c13d42b97bf, 0xd4295297d4132876, 0xd410208fd407a398, 0xd3e0a0d7d3cad095, 0xd37d92cbd34fb5fa, 0xd2ea657fd2d7ff23, 0xd276bb0dd269c627, 0xd25364a2d2437faf, 0xd232d9a2d2302094, 0xd21cc4cfd213e44f, 0xd0a4fee2d059ee57, 0xd0442c26cfee5ae3, 0xcfd09faacfca7b4c, 0xcf2d6082cf12f8e7], fw [0xe587d03fe54d19da, 0xe536982ce4f66161, 0xe4b2de1de4abbaad, 0xe47080efe4617c06, 0xe40ffbd0e3ef4c62, 0xe395f9dbe3599382, 0xe3526168e34dae07, 0xe3419face314433f, 0xe30ebb06e2fe88b3, 0xe2e8ede4e264a0b5, 0xe262e3a2e250570a, 0xe222e942e1ec1b79, 0xe1e55114e1dace60, 0xe152c330e13000cb, 0xe0c0d56fe0b73429, 0xe0a8d858e075338e, 0xe01da9f8e0121184, 0xe00aef82dfcfca8e, 0xdf7c4a2edf3d3f5b, 0xdf2e73dadf218ccc, 0xdef740aadeb6a19c, 0xde57ea58de3fcfb2, 0xde108db7ddf4fefb, 0xdd99e0ecdd8b10cb, 0xdd063557dcdb3e63, 0xdcb96b2fdc8ed88c, 0xdc873606dc85192c, 0xdc5c41cadc42dd99, 0xdc4254c0db92a17a, 0xdb8c4be2db1c6fb3, 0xdb197527dae466f6, 0xdaa68195da85b144], fw [0xee9f3054ee9a6f55, 0xee7a1d58ee6ae9c2, 0xee65c388ee5cd58f, 0xee56ab38ee2b1e69, 0xedf4e348edd8d2d6, 0xedd399b6ed99c920, 0xed950f40ed8da081, 0xed8611a8ed6ece39, 0xed31a341ed105ad7, 0xece31567ecc0f380, 0xec38d8e1ec10befa, 0xebc38130ebc107c7, 0xeb8bfbebeb72e91d, 0xeb5b27c2eb3f2411, 0xeafd1151eaacd01d, 0xea8c6f5cea89fa98, 0xea2c8907ea183f19, 0xea15206eea0e291c, 0xe993d167e9394e6e, 0xe93288b1e932373a, 0xe909e28de8f052ae, 0xe8eeb9c7e8ce5479, 0xe8b8baf6e8a106b7, 0xe87d9406e8666f2c, 0xe7e56922e7d931f6, 0xe7d4da6de78666de, 0xe761062ce73ede1c, 0xe6bbfcf6e68bf92f, 0xe679e326e66cffd8, 0xe6271a35e60f7feb, 0xe5f72e3fe5ebc769, 0xe5c5bacbe5aec214], fw [0xffffffffffdd2731, 0xfeb8a32afeab7e98, 0xfddba26ffd6efacb, 0xfcfa79d1fce681b8, 0xfc84c9d5fbbb263c, 0xfbad13e6fb2a14aa, 0xfb145bc1fadee4e3, 0xfa773a72fa5ee88c, 0xfa38dbeef9de68f6, 0xf9a9d553f9a519eb, 0xf97edce2f96e6b41, 0xf8ff670ff866f7d5, 0xf8442807f82212bf, 0xf7dc55d8f7dc4a0a, 0xf7dbfdc9f7b96e5c, 0xf775af1af771a9d6, 0xf6c8c9e2f6616f6c, 0xf5a667e0f5320788, 0xf4ef8db3f4a3aec2, 0xf49c5a07f44a914c, 0xf3f5c54af35e91ab, 0xf3300a4ef2cc928e, 0xf262596df1fefc2c, 0xf1fa27b8f11ecbe0, 0xf0b4fa9df068a1a7, 0xf04da3daf01b31e7, 0xf01366a0efc6fd63, 0xefc05a46efa55189, 0xef6951a2ef691b37, 0xef657b2fef46b49b, 0xef42953eef1a9a4a, 0xef0e5a01ef0cd96d]]
def HTl7 : List ℕ := [fw [0xdca5e650dbbfc08, 0xda8e9580d6e86cb, 0xccd82530cb92556, 0xca900b10c96b4f7, 0xc86afa60c531112, 0xc1bd45a0ba80e80, 0xb95829f0b30605e, 0xa26cbdc0a11ee26, 0x9d52f05099ae621, 0x982722909686282, 0x924716609239101, 0x8e3504208a1521e, 0x843767507f6b875, 0x76be3550769d377, 0x709b63e06b86533, 0x679e4cd066aec15, 0x658be52063a72d2, 0x60df96605ec057e, 0x5d88ac904e9aa98, 0x4c5396704ba5e3f, 0x42234d504150b83, 0x41038e303db3ef3, 0x3d93f2503a8c8a4, 0x37c7f26036c70cb, 0x36ba54e02f8b2da, 0x280b9ad0254659a, 0x1abb5c001a04a03, 0x19faad70160d14f, 0x11c4e4000ee8f57, 0xac150200a8c334, 0x7210a8005ab540, 0x2e5f3000161565], fw [0x19b91faf19623ca5, 0x195dd2a0195c8404, 0x19385a8a1905ec55, 0x18f35fab18ebc3c0, 0x18dd963a18b7ff0d, 0x18a89b7018936604, 0x183173d1182fb2a8, 0x182929e9181fd6bc, 0x17ea99dc17c97fd8, 0x17b4f87d1762e24b, 0x16e6307d16db722e, 0x16ce7292167d72c5, 0x167a3ffc165cf50c, 0x16400f63163a5c80, 0x161ed6e315fad57e, 0x15ad46d515885fcf, 0x154ad5fe151be457, 0x15098cac14fc8f0f, 0x14a79b1a147a666c, 0x1464a3411445eec9, 0x1414d5b3139aa62c, 0x137d12e61357aa32, 0x133a7a3813354929, 0x1327147b12d4b0cf, 0x128a749d1272e1f8, 0x110499b610d3f2db, 0x108021f1107b09c5, 0x1018fbc40fe7f654, 0xf0c92850f07b682, 0xec3b0920e6b994d, 0xe603f300e4df1c4, 0xe0174350de62a1f], fw [0x29406e7d28e3d6c2, 0x28d7c46428cf18e9, 0x2854ebe227f03409, 0x27e34cfb27b28989, 0x2754fb3f2741255a, 0x26f2156c26b6bf2a, 0x26732dd4261a4ddb, 0x25c7f58625c4c154, 0x25aa56c525a7afd9, 0x2546d95b24a5229e, 0x246c505524517e44, 0x236360ca233d062c, 0x22dd3ad5229bb7a3, 0x2279c2372257dc8b, 0x2243682f222ac3d2, 0x222948f621c05964, 0x20fcd8c820f7aa8f, 0x20e2aa4a20d0bc6f, 0x20c40789208de52d, 0x2074c52f205c3dff, 0x2000735c1f9e4485, 0x1f964b5d1f8bc87f, 0x1f7dc70c1f4d1651, 0x1efbdbac1e9eacb7, 0x1ceb1a781cdb13d1, 0x1c91e3e21c4d70f9, 0x1c4c2b1a1c39de27, 0x1c10cbfa1be2f10f, 0x1b30a9711b2b8656, 0x1afe8fc11a9c39fb, 0x1a1246bd19f5d437, 0x19e6386819cbb318], fw [0x36f0975736cafdae, 0x3691c35d36522cf1, 0x3618384e35e77752, 0x35d21b0635a28a67, 0x359188cf3540cc96, 0x351a22743429e406, 0x33ad2577338e6e14, 0x3311cdda32f928b8, 0x329d6686329b92f2, 0x326c5d8c325da7ad, 0x322350fb320dc908, 0x31f3f76931b764f6, 0x31425d3e31400ed5, 0x313c468831394e10, 0x312a5d3d30fded72, 0x30f182fc30c3cf21, 0x30bcefc630b69db6, 0x30a729512feca622, 0x2f8efb8a2f72ada4, 0x2f6da7c02f5861d9, 0x2efddab52ee83e02, 0x2ea3db922e59598b, 0x2de1f3312dd55dc8, 0x2dcde3ee2d427d74, 0x2d2b20302d1e4336, 0x2d11b4232cfaa043, 0x2c61dab52c142197, 0x2c0f6e362bd6036e, 0x2b1a9f342ae2f364, 0x2ab3308629fac86b, 0x29d2159b29aece43, 0x296f319829426092], fw [0x4580b4fd45710e95, 0x456b3b8a45513686, 0x45339e7644d92e93, 0x4455678c4453fe90, 0x444d9bba4409e73c, 0x43036cd442ce2697, 0x42899f2a42139c93, 0x41b59e9741a23b20, 0x418f8d45415b7d22, 0x4124c34840ca25d9, 0x40c7154640ad54b2, 0x4091a592404ce65c, 0x4037a46d3fef9350, 0x3f8dc0573f66bd25, 0x3f5d04f73f4de22f, 0x3f09b84f3eea6421, 0x3ed88d0e3e991174, 0x3e83536c3e638a8c, 0x3e5de2693df0452a, 0x3d6837e83d21a443, 0x3d0f10da3ce8f1a9, 0x3cd40be23cac5f36, 0x3c334e9c3b8c1745, 0x3aaf965d3a42b39e, 0x3a18af7939ece924, 0x3903380038ad1bd0, 0x3892cad638528c08, 0x384661c138356392, 0x38273b5e380e7294, 0x37b9e499378ba082, 0x377def2d372452ad, 0x37091bd737059897], fw [0x553eab56549067c7, 0x542aca1a53b938cc, 0x5383293153768773, 0x53748c0552e4ecb5, 0x52b1622652a085b7, 0x5263664d5228f7a9, 0x5216c3ef51b3759c, 0x51a27565518ffcf7, 0x51742e42516b020d, 0x5163e08051492665, 0x50ae52925021b464, 0x4f432c314f3685bc, 0x4eead7e14edb7b35, 0x4ebe42624e9c10c3, 0x4e8ddf344e122c71, 0x4d85b4644d473f23, 0x4d046b014cb982e4, 0x4c82b5f54c6fd26b, 0x4c3843b24c3702a3, 0x4c3535e94be7e9f4, 0x4b71a5b34b434075, 0x4b23693a4b04a44e, 0x4aaf93884aa39612, 0x4a742c994a378301, 0x4a195b4e4a1829db, 0x49e80e624993f72f, 0x495014a9492f22c0, 0x483294874825aa31, 0x47d8c756478ba1be, 0x47490f4e472c147e, 0x4672ff7b465d7e4e, 0x4636910245ac6f33], fw [0x60843cbd60115227, 0x5fcfb0365f443540, 0x5f16b7355f0a9827, 0x5f0325e95ecc0898, 0x5e7113aa5e69ac88, 0x5ded17e75dcb42c4, 0x5dc6a3625d629994, 0x5d42da4f5cf7f25b, 0x5cd267d15ca5b5aa, 0x5c938a1f5c7fd167, 0x5c58dac05bedbd8d, 0x5b9257515b87fbef, 0x5b2bde415b13372d, 0x5b08d9405af7b056, 0x5af3de5b5acaeaa5, 0x5aca56a15a472aa3, 0x5a3f591f59f06ead, 0x59e42fb859a2bfe8, 0x59343ee259307c9d, 0x58ef7e8358d8348f, 0x586f121e582d44ee, 0x5807ee2857c8b8ea, 0x57acab8a579fae04, 0x578e9cd75782a048, 0x573e680a56e4908c, 0x56e45f3f56a41ae5, 0x564a77095644b8fa, 0x56383ab555db1c3d, 0x55af2bd155ae264d, 0x5569fcbd556792a8, 0x555ac4575559ae35, 0x5554ff3f554a40c6], fw [0x6f398e786f2aa72f, 0x6f2a4da46f299c50, 0x6f28513c6ef642f6, 0x6ef0b1566ec8a65c, 0x6ebe0c206eb54a2b, 0x6dccfb426d315be5, 0x6d133e6e6c9450a4, 0x6c79062e6c5f55da, 0x6c37559e6c1fccad, 0x6bdfe4536b92c7ed, 0x6b706cee6b69e257, 0x6b2adb1a6ab2bca2, 0x6a9f8cdf6a42fcb4, 0x6a21477069f73fc0, 0x69dab3cb69c82062, 0x6980bf196931552c, 0x682ff09467cbd3a7, 0x67c13c11677f0303, 0x66e2b7cd6674171f, 0x66331543660c9e6b, 0x65bc4788656b6a7a, 0x64bde61f64901ddf, 0x647516c7642efe3d, 0x6420170463e08612, 0x63ac278463a9a6df, 0x639eb0be6344a8e8, 0x632987f962fce868, 0x62b2f6226274b7b0, 0x6216b60461b98a80, 0x61831a94618118cf, 0x615bcfdd613cad33, 0x60e2f38e60bbf302], fw [0x7fd4206b7f9dfc3d, 0x7f557d9b7e394eae, 0x7e2d5d1a7e07507c, 0x7dd230e77d9ab599, 0x7d8f614f7d465fd8, 0x7cd13d037c660569, 0x7c555f947c4a3351, 0x7c443f237bf5943d, 0x7bda569f7b6943f3, 0x7b401e647afe05f4, 0x7af8e4877af7dfc4, 0x7a375c92797b7bbe, 0x796208bf7917c72c, 0x79046b6778962074, 0x77d766137715a381, 0x76f983d876cafcd4, 0x7630989f75fc6c60, 0x75bbb8f77595ac59, 0x758afed67588c8b4, 0x757da537745c5baf, 0x73b8598b73a85018, 0x732e494c7312563c, 0x72b296167268e3e3, 0x7239c48572023fde, 0x71cd58b6718c89db, 0x71480c10713218b9, 0x7106ab42707e8258, 0x705f994b702c71fb, 0x7006f7fb70066117, 0x7002e5847001e0c4, 0x6fe6cbfa6fa57a76, 0x6f65ae426f479426], fw [0x903cac1590007300, 0x8fc13b7d8f6c05aa, 0x8f2e71548ec65e19, 0x8e92716e8e7e8fad, 0x8e3940c38e07b3a4, 0x8da3a38e8d20a878, 0x8cc824a08cbd6fc9, 0x8c77c03f8c5b844e, 0x8c56ccf28c1e1f48, 0x8bc52cfe8ba80bdd, 0x8b9361458b90e507, 0x8b907b3b8af351d6, 0x8a9ba5248a5fe64e, 0x8a08e75b89fbe9d7, 0x89d9514989c0501c, 0x89a78964892186ee, 0x88fc6a34889006c1, 0x87cb07f287a914f0, 0x86d69b62865ef4b9, 0x862a0d8b85cf3632, 0x85caa8db856e1f60, 0x853755e384929e5e, 0x847a898b847501e7, 0x845254ab840516e1, 0x83efc20a83c85933, 0x839d6ec78325a161, 0x82b4951f827b206c, 0x8258c7e58209fd1a, 0x81b1d25a818e282d, 0x81884ffb815874c1, 0x80b88abf8041c455, 0x802034d27fd618f2], fw [0x9d8bb9ed9d6dc0f4, 0x9d06cf139cd88cc3, 0x9cd6d81a9cb13e5c, 0x9c9a33939c3786cc, 0x9c2570439bfa6d33, 0x9bf303949b74c051, 0x9b6b8fc69aba9488, 0x9a39018f99f39c17, 0x99f26dea99ed4b6c, 0x99e1fcf899dfda81, 0x99c96d4c995ea66c, 0x9935c92d99288acd, 0x98fe792498ea58e0, 0x98d8013598c8fbcb, 0x98bf88fe98b6db63, 0x9894c34a9881e099, 0x985c5e8398026f12, 0x97f0e67697a13b65, 0x978539ec974d6670, 0x9701df8a969da991, 0x968ffd4b966245e1, 0x964e2580960240e2, 0x95d401a7958c4e3d, 0x94bb404e949e79d0, 0x9478210e946bb645, 0x93d185f393c160fe, 0x93a0f57293826326, 0x9305428c92dad67e, 0x92d208239286b912, 0x923b0a72923a0dd6, 0x91ab243e918e9191, 0x90faadad90d9268c], fw [0xb09d144ab07e86cd, 0xb064ab47afdeb0e9, 0xafcaf6d5afb5b65c, 0xafa477f7aed92c14, 0xaed71fdeae81a50f, 0xae632685ae619ee0, 0xae5abb8aae2ebb8a, 0xad719a47ad618b60, 0xacb384a1aca638ed, 0xabc8518babbea892, 0xab9ff858ab6afd8e, 0xab09db68aac0e5b8, 0xaa906f37aa7e4b58, 0xa9ff6f60a9effabc, 0xa821c149a7c5e4b9, 0xa7a6389ca78bceb2, 0xa77471bea71a6a83, 0xa7147ed6a70c4c7e, 0xa6d5b115a6871bfe, 0xa6298fd3a5f18262, 0xa5a37bc1a59e067d, 0xa5825e66a3e73e53, 0xa3382e40a26e00ac, 0xa2638014a2517ea4, 0xa23a2310a1f448e9, 0xa1ad8995a18f3fd9, 0xa13abc3ba11e6561, 0xa117fccaa0d297c0, 0xa010f6579fca1954, 0x9f9a304e9ef9fadf, 0x9eea98429e53f71f, 0x9e1097409df187fb], fw [0xbe025ababdd3c692, 0xbdcdd710bdc11d34, 0xbda87747bd993188, 0xbce757cebccdc7ef, 0xbc8bba58bc8a9cfe, 0xbc7f83ddbc2a9b13, 0xbc103d7dbc0ccc8e, 0xbbd7d1c4bb7f6da1, 0xbb66f86cbb58603d, 0xba997237ba552c25, 0xba1b0a9fb9e761f8, 0xb9d52e3eb9c62e4d, 0xb92fb715b903ace8, 0xb8fbe1a1b8dd2746, 0xb84d74c5b808d7ce, 0xb7e7b7bdb7e01eb3, 0xb78205f0b76af9a2, 0xb718c14db6e04263, 0xb6d4021ab699e584, 0xb666a69bb66217e4, 0xb65b33b7b62b721a, 0xb5af11a7b59ebd49, 0xb502f1d7b4a6cdc7, 0xb484177ab449b0d1, 0xb3b528e6b36aaa5e, 0xb350df92b337b849, 0xb3172ca8b3150408, 0xb283b863b227ce14, 0xb1a3d251b190aa1f, 0xb15a8ecbb14bade6, 0xb1387363b130fddc, 0xb0f994b9b0c914cc], fw [0xcee34811cea3583e, 0xcea234c1cea1221c, 0xce484f61ce0a11ad, 0xcd7d3f67ccc16238, 0xcc9544facc94d809, 0xcc533fd6cc48339c, 0xcc46a2b4cb5d1b0d, 0xcb1c859ecb0d06a7, 0xcb09ebdfcae1bfdd, 0xca705baeca1ed1eb, 0xc97ae3bcc93f831e, 0xc9369d7fc92959d2, 0xc91f5163c8f3f7a8, 0xc8736d09c84942bd, 0xc8430097c7efd670, 0xc7e74aadc7cf2825, 0xc66c6d9fc62816d7, 0xc60fd62bc5f5ad35, 0xc5841320c50ce39f, 0xc5037ac0c4fc4121, 0xc4796292c4691c4d, 0xc4601a1bc4312092, 0xc3f8a728c3f0dbe1, 0xc382c6cac35c34e0, 0xc335178cc27292d7, 0xc1cb67e7c1bf651f, 0xc183e08ec17c11ef, 0xc0f0e0abc0db373d, 0xc08543d6c0413e21, 0xc03b72aebf83bfc9, 0xbf7b616ebf5fcb78, 0xbe5c9895be09fe48], fw [0xdf94c263de6c968c, 0xde4a58d3dded3f2a, 0xddc65d10ddb2a441, 0xdd895466dd858c19, 0xdd1c1f78dc792f62, 0xdc1d039adbed8194, 0xdbc702b6db3da8e8, 0xdacd4235daa68195, 0xdaa42fceda17297f, 0xd9c25d8dd9816345, 0xd936182fd9250562, 0xd8c8c3acd8bc7da6, 0xd8aca531d7e13351, 0xd7c14fd3d7b3be8e, 0xd77e8a4dd7747cf1, 0xd6e37077d6e337c0, 0xd6a7bab7d6a1d1ec, 0xd640086cd631dad6, 0xd612e942d57d6e85, 0xd4e69b4ad4d1a8bd, 0xd4bda9d8d4a90847, 0xd452baf3d42b97bf, 0xd41dc029d407a398, 0xd4015963d3f8837e, 0xd3f30575d3e5dd44, 0xd39e4ea2d34fb5fa, 0xd33cef56d33b5afd, 0xd2e35093d2571c67, 0xd2302094d22d1109, 0xd21cc4cfd2150d0a, 0xd1e0a0fad16bc755, 0xd087f76dcf57500b], fw [0xedefbbf9edd399b6, 0xeda92854ed9694eb, 0xed8bd672ed2c89af, 0xed129928ec8f12f2, 0xec7f4afdec38f3da, 0xec3470f6ebd8ed29, 0xeb9727c0eb5875cf, 0xeaa10790ea72ff6e, 0xe9f99b00e98abc11, 0xe9851bb4e965c756, 0xe944c9e0e902977f, 0xe8c5dc16e890e14c, 0xe87733d8e862d4ca, 0xe839dc54e8116fc5, 0xe7781b68e76d0b8f, 0xe6dda66fe6bbfcf6, 0xe6959018e655a59c, 0xe6163ee7e54b311f, 0xe512cd99e4b16817, 0xe4abbaade49bd199, 0xe491dd74e476cb95, 0xe3d68f4de3a83db7, 0xe34a01dde327ae42, 0xe319715ce314433f, 0xe302cd22e2e52bbe, 0xe2b64a13e29b7282, 0xe1b289c0e1b0d759, 0xe1636805e139e60d, 0xe12a5a31e0c0d56f, 0xe0ad9d8ee07e3f3c, 0xe0742a33e0289e6c, 0xdff66b08dfd03c30], fw [0xfe5ea2c9fdfa20f9, 0xfdbfb39ffd4779f5, 0xfcda074afcc142c7, 0xfcaa822cfc79fe83, 0xfc6af9f5fc1eb4d7, 0xfc0d0934fbf3bd5b, 0xfb37247cfb24c0c6, 0xfb0a41bffaa0df5f, 0xfa11a701f9f87825, 0xf9a519ebf913aff3, 0xf8804834f85fb301, 0xf7e3f574f79acf65, 0xf79a3d33f77a2588, 0xf7296b36f620dd6b, 0xf60c7ee5f608390e, 0xf5ad0730f59d6e7b, 0xf5620dddf4d51fcb, 0xf4a17cc5f44a914c, 0xf3c0f363f383974d, 0xf331427cf3096fd6, 0xf2ebf926f2c1f3ae, 0xf2622411f2215ab0, 0xf1df218af1c992c9, 0xf1c751aaf1b4811b, 0xf1a69ddff1427457, 0xf0ffd06ef0b7616b, 0xf068a1a7f0532ccd, 0xefee4136efc4005e, 0xefba2a27efa00c37, 0xef7ebf9fef559bb8, 0xef1a9a4aeed2e4bb, 0xeeaed547ee7276c9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff1cf3e1, 0xfef82f4ffeeeb058, 0xfee62091feb8a32a, 0xfeb7ce6ffe600980]]
def HTl8 : List ℕ := [fw [0xed9694ebe98abc11, 0xe7781b68e6bbfcf6, 0xe4b16817e2e52bbe, 0xe0742a33ddb2a441, 0xd631dad6d087f76d, 0xc97ae3bcc93f831e, 0xc5841320c35c34e0, 0xba997237b6e04263, 0xb227ce14b1a3d251, 0xb0f994b9afa477f7, 0xae81a50faca638ed, 0xabbea8929ef9fadf, 0x9d06cf1399ed4b6c, 0x98ea58e0923a0dd6, 0x8da3a38e8bc52cfe, 0x8a08e75b856e1f60, 0x847a898b82b4951f, 0x7b6943f37af7dfc4, 0x797b7bbe7002e584, 0x6d133e6e6c9450a4, 0x6c5f55da6bdfe453, 0x66e2b7cd639eb0be, 0x618118cf60843cbd, 0x5216c3ef5021b464, 0x4edb7b354409e73c, 0x3f4de22f38528c08, 0x36cafdae36522cf1, 0x351a227433ad2577, 0x31400ed52dcde3ee, 0x2257dc8b14a79b1a, 0x133a7a380a11ee26, 0x76be355036c70cb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff608390e, 0xf4d51fcbefee4136, 0xedefbbf9eda92854]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 5
  | 6 => 21
  | 7 => 18
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xb2ba00b0
  | 4 => 0x9937b29
  | 5 => fw [0xf03d9337, 0xb65615567a3d6b45, 0x3c84bb5d00334980]
  | 6 => fw [0xef0cd96d, 0xe5aec214da85b144, 0xcf12f8e7c53124a0, 0xba36f2abac7a87d4, 0x9fca1954907c16dd, 0x83a9679f793c8423, 0x6d7725c65e5fd31c, 0x5346148f44ead76f, 0x3a0f40682e2490ac, 0x2104a42c169a5fb6, 0xbe59a5e00027e62]
  | 7 => fw [0xfe600980ee7276c9, 0xdfd03c30cf57500b, 0xbe09fe48b0c914cc, 0x9df187fb90d9268c, 0x7fd618f26f479426, 0x60bbf302554a40c6, 0x45ac6f3337059897, 0x2942609219cbb318, 0xde62a1f00161565]
  | 8 => 0xeda92854036c70cb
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
def PTl3 : List ℕ := [0xf3400005342]
def PTl4 : List ℕ := [fw [0x5423100, 0x192050016205000e, 0x3310005331004035, 0x20019331000a3210, 0x163240005314003, 0x4332002b35000813, 0x320026340005f350, 0x92204008c23000, 0x6b22300a1350002f, 0x332001f205001233, 0x200c332100503210, 0x3b331004d214008, 0x53140078323000e3, 0x41001f202001e320]]
def PTl5 : List ℕ := [fw [0x232360000932102, 0x2d32100dd351020a, 0x7140022301007620, 0x2017f32100c93400, 0x152313032332301a, 0x83500147214020d2, 0x1500e3331015d315, 0x27831400c936002, 0x412040290b43013f, 0x221046aa13039421, 0x50249313020d2140, 0xc723101ea34301f, 0x6361045520601b23, 0x12040b204005c342, 0x260b02023e20200, 0xb5304010121601b9, 0x332005d314046ab5, 0x10118341003b2100, 0x2d2313010b316047, 0x5313010931500c83, 0x150174360001c332, 0x5c362020ab4302, 0x50361010b3210165, 0x3510063305014333, 0x2017321400983140, 0x41361004c724000, 0x341046a63401a72, 0x1301cd2210290a12], fw [0xda231044720400, 0xa8360002531303d7, 0x316006332000d131, 0x200c833203bc3500, 0x253203034f332024, 0x82020345362043a3, 0x610335321010e343, 0x32d33203d4a1201, 0x95302009b3210382, 0x3250278315003621, 0x3012663402643020, 0x34201029c331029, 0xb331039f23201632, 0x13026d2050295206, 0x204240012934000, 0x88360009836101c0, 0x204020a724000521, 0x4004e226035e2410, 0x2eb352032633100f, 0x5340014723201653, 0x4100823130397331, 0x32631400df35003, 0x1532400b431401b8, 0x202031621202e733, 0x102f531500123610, 0x26435202e7314008, 0x935002d232505003, 0x600029350007c340], fw [0x7c362034c35100, 0xdf32300b73610126, 0xb53007133200b336, 0x1031220601f42310, 0x1b23020060301020, 0xd2160297252035b3, 0x1300a43430242231, 0xc9350005a35001, 0x6623101b236200a5, 0x21200d93040126b1, 0x3035f303000a3610, 0xd53620232330008, 0xd3140201332026fb, 0x5003482410108314, 0x295212005c32500, 0x12351005630500dd, 0x3410266b03007532, 0x4017932300f93320, 0x2d43310078360038, 0x520202c631401ac3, 0x3100da23202ea330, 0x14721500f821400, 0x7e34103463320060, 0x33104fc36001eb34, 0x1d3221026e3400, 0x285324049f330031, 0x52050181232002b3, 0x61020120600dc221], fw [0x29302013131400, 0xd2323031620401af, 0x3400311223034321, 0x601a136101133250, 0x111324011c313033, 0x5360023c30402c53, 0x6100fd3250294203, 0x4c714010132300, 0xa6224000a31500ea, 0x3240034202027320, 0x300e531401e82120, 0x1b8332020120200c, 0xf335007b32101203, 0x3001a833200f5231, 0xc0325011125103, 0xf820500c83140210, 0x2030063321013a36, 0x2049f36000293120, 0x3053230029360006, 0xe360016032100513, 0x3104262060292216, 0x28f216011c35000, 0x453150195303004e, 0x22500b9360002130, 0x5001d31502572160, 0x1063130019313004, 0xcb4301d036000013, 0x3403ee360027b361], fw [0x110360016a, 0x220008b350012533, 0x20103313004a2030, 0x77331043d352014, 0xa332002132300dd3, 0x61013233100db314]]
def PTl6 : List ℕ := [fw [0x13c214023d31202, 0xcb330030c21401c3, 0x6030361204009430, 0x60003310001c2700, 0x135b300192240008, 0x9323018720400290, 0x17131202d9205, 0xdf62003f220501, 0x6930601703130024, 0x21b3600114a5, 0x21000012f6060, 0x1d000016531501c, 0x73700378221023b7, 0x1400892040418205, 0x1700000a130603, 0xfa23003593700239, 0x20302b6b52001200, 0x14534001573120, 0x4622600a7312002, 0xc305023e325037eb, 0x4015a31202e4212, 0x33c205004f33002, 0x5e23003df240022b, 0x37200ce74001ce37, 0xdd33202883600, 0xc3620192305015, 0xe305000c312029fb, 0x530012b52017cb43], fw [0x9920501ba31501, 0xef3400098a1302bc, 0x304029527001f736, 0x2161201e0b540, 0x155314042da04025, 0x630029fb6301dfb, 0x5103362130203605, 0x114630014f22100, 0x5c350027920601c9, 0x306041827001c320, 0x3011933000823040, 0xf4321004821201f, 0x73400189606037eb, 0x50025c3300046221, 0x1dfb610442b0301, 0x4b20500db3130334, 0x360009b221040222, 0x102f8305016f2300, 0x1f821201d0b1502d, 0xa20500ba230013a3, 0x1202ab3720312350, 0x17634001c3b5400, 0x97305037e3600123, 0x3310223321010320, 0x4001034001c93050, 0x1beb410337370009, 0x212006130301cc2, 0x40012bb140441270], fw [0x121312022d63101, 0x5b303014d330019e, 0x224010d330006f21, 0x288340001d7400, 0x85323005f22101a, 0x3313001d75000523, 0x100232300212b54, 0x340630016033000, 0x3a3510248304020d, 0xb14020b232035f30, 0x6014ea3002f02120, 0x182300230b6002e, 0x3720203b60008c0, 0xb830501e3221, 0x1424002ff31201, 0xe3140283b5003d3, 0x37001e733000ee22, 0x1037e750030a2400, 0x3921002ef34101d, 0xc232021336002cd3, 0x50334370002d204, 0x356321016731301, 0x7d31301c734002d1, 0x20502b6b62001920, 0x501cf20400ed2030, 0x16937000f7b60020, 0xa36002dc20302b43, 0x70006b0000084b50], fw [0x35212022031501, 0x763003d332102e6, 0x20400a1210012333, 0xaab40000d2210, 0xb321007b20403b, 0x123001cc23000d03, 0x60022b326015c321, 0xdb372038921302, 0xf5b23007c35000b0, 0x321023ba03038f30, 0x3013822101612400, 0x1beb01005523001b, 0xc3040230b4301242, 0x603a235002d5340, 0x54225029db6000, 0xaa760017c71500aa, 0xb600109306004624, 0x303c530601106050, 0xec2050024a05007, 0x1203003923202eb3, 0x2402ea324022b325, 0x338b23003a30202, 0xf834000af35001c7, 0x30500af3600135a5, 0x3d73700092b140, 0x2db340000b310036, 0x42040204204028a3, 0x20000d2040009232], fw [0x29713039720403, 0x4236002cc330027c, 0x326000133201f831, 0x400e124001772040, 0x10c0000037635025, 0xc3400018220010f3, 0x62011c7140373b60, 0x1a4304006630100, 0x530202ad2300252, 0x204018d2120126a0, 0x1003223100b42100, 0xaa34000be314022, 0xf370021337002b32, 0x300340b040024625, 0xd632102cd36002, 0x6232600926210407, 0x360020a3400017b6, 0x259b5404193040, 0xc3430204205027, 0x737000f937202883, 0x7000202130236203, 0xac3010251b5402, 0x3530301c932100ce, 0x76000ef23000ce72, 0x1e833102ef3160, 0xe3370034d240024, 0x9b410024b6102213, 0x1503273720232312], fw [0x277340021335000, 0x35241029db410114, 0xb600054221023620, 0x4002020403387150, 0x3224101d6b60025, 0x8a61028632601652, 0x21004e210039b730, 0x2d9206041320402, 0xad27000f53030066, 0x3320063321001032, 0x1020e34001332070, 0x19320600aa730013, 0x1360027c32701e07, 0x150103301036e370, 0x1c1321002324101, 0x16760011c000002e, 0x30400e8240001620, 0x4015220503593050, 0x1cc205004d241017, 0x4204020420600247, 0x61021331400e6221, 0x3532301b132103, 0x2b315005834001e8, 0x3040014241011a36, 0x11a37002612040, 0x212a030262327043, 0x8330020037100023, 0x3015e3060297204], fw [0x2e1b13033a33000, 0x2720700f120301bb, 0x20502c330302f5a0, 0x3040bb0301d13030, 0x252206036f371014, 0x635100ae20300aa6, 0x3501753500175360, 0x103212027730500, 0x4a36001da20702e0, 0x320017837202e330, 0x4040ba04014b3140, 0x232210012b62016, 0xe30501ec30603b73, 0x1200563210128304, 0x179240005223101, 0xb1304015d3620324, 0x204015d372002960, 0x2033434000482420, 0x43c33000ec221003, 0xc3500387b6001ba3, 0x50185216022b313, 0x22030500c130602, 0x4f240018b203001c, 0x22102db370031834, 0x5d22102522050, 0x3ad34000a930401c, 0x730602a8b65017b2, 0x4000ac35201c2320], fw [0x19c27001d063004, 0x412400259725027c, 0x34300ac23102da20, 0x70041214003a3710, 0x9132303d9a30029, 0x22040016214018f3, 0x320092a500258b51, 0x13435003e120600, 0xa822101832040147, 0x21402f5b5402bf34, 0x1e0b6001973500, 0x3a3010032240010, 0x1b2101a835100af3, 0x3001a83610046227, 0x286204043a34001, 0x167200402204004d, 0x232002a20503d237, 0x11520401d22210, 0x1e73600124221035, 0x936001ad23000773, 0x3001da320259603, 0x10162401d823000, 0xcc204008333001ee, 0x2070096330003427, 0x11521302603610, 0x29322101a4305023, 0xd30401883510030b, 0x600188361015c330], fw [0xdb34302d131402, 0xda2040185232000c, 0x3520179231007323, 0x1017d30401e63300, 0x20da3001ba330019, 0x620302d8332041ca, 0x3023530400e8242, 0x6522000e124100, 0x7c37001166250092, 0xa020114631003d20, 0x40429203039f6050, 0x82301009132102c, 0x6720001130202423, 0x5021d20401e9312, 0x5b304003621002, 0x49a3000c1307014d, 0x340043820400c924, 0x1001036001482050, 0x21b304010163400e, 0xd32300db30201453, 0x601b1324014b304, 0x152221002730201, 0xc3a030246312040c, 0x340037e350016123, 0x32230005f2030, 0x41320501d6714011, 0x4a4102f836004073, 0x400251b0302d8204], fw [0x434330011d24000, 0xa13400084604037e, 0xb0300ceb05005923, 0x203d7360003a3410, 0x21f20401bb221005, 0x5232010530303443, 0x520258b210342321, 0x11423102ac23001, 0x1b5204022060060, 0x351033c2030363b4, 0x30037b63006d3500, 0xaa360040b72100a, 0xaa4300c135000ed2, 0x12034d25002f5321, 0x5334001ef37002, 0x7730600493210010, 0x33000ce71003a233, 0x2f427001c3a040, 0x2e52250114602032, 0x531602dd32100693, 0x101f1204006f213, 0x281321018132002, 0x51b21000f3010193, 0x22101356240098b6, 0x250b62006a2130, 0x6735002c9330006, 0x8213001db6201fb3, 0x50019a3040162221], fw [0x4182300024b6200, 0x67360025e20501e4, 0x20401612060101a6, 0x10376306007c3400, 0x18b21200ab203024, 0x7204018963500bf3, 0x10175321024e361, 0xe9370024e37101, 0xca614002961200a0, 0x3410333332009130, 0x300dd371024a3600, 0xdfa3200c7203028, 0xc305038e34001213, 0x503112120029716, 0x402205013b30200, 0xe33040387b540385, 0xb54002e303021430, 0x1004a23002403600, 0x19920303b0b60002, 0x1b61037222002612, 0x1500cea430024361, 0x1c3a05029a20300, 0x673700021602019b, 0x221008d35100f322, 0x10288305020d6050, 0x542030235250023, 0xe37201ef35000943, 0x40013e2030282305], fw [0x12ba32010221000, 0xdb31203a23400161, 0x2050037a0302cd30, 0x400af34001ca6340, 0x4422000a1350005, 0x9230027423002853, 0x500344343039bb50, 0x116a3201fd31201, 0xbd2420114a4300aa, 0xb130107a61027920, 0x4001d73001092310, 0x24a02038c605005, 0x8360001271303f22, 0x4020e370001c204, 0x37b23025e24003, 0xf2230024521201cc, 0x270001922101f935, 0x107a4302b03150, 0x92b52009435003b, 0xb430318305002e3, 0x7001693500091340, 0x101a23019f63501, 0x9b30100103050209, 0x304001d7200084b6, 0x1a330502e52020, 0x2b8206012b761022, 0xd74000fb30101793, 0x1010520601dfa01], fw [0x1c3606015c23100, 0x54313000b35002af, 0x2030123342010423, 0x42730400422100, 0x1371002160500b, 0x8370007b22100cd2, 0x1302fd740008b202, 0x40c3600092b6200, 0x60371017c605010e, 0x32100c433001fc63, 0x203ae2210317b210, 0x10923200dd34102a, 0xc34000ec20401992, 0x1202db350011cb60, 0x53370036f33200, 0xdfb52018f301020e, 0x35002b0241004d21, 0x31837000153210, 0x14eb60002e313038, 0xe37000ceb1300fb3, 0x4021c32400f6312, 0xc372029db5001, 0xa722102b8204010e, 0x220012b7310135a3, 0x200a3321012c3250, 0x15e340027b203012, 0x6a0300a623002496, 0x502813500212a01], fw [0x13320401bea6102, 0x4521301c32060367, 0xa30040735002fa37, 0x2023f3210135b520, 0x1772140070312023, 0xb635023a624019fa, 0x430017b500057330, 0xceb23033733000, 0x642240018224032f, 0x30601a9350002222, 0x1016934001463710, 0x22235000a0371011, 0xa350005b32101bd2, 0x1303b5305023f350, 0x27b22101beb0400, 0xde3710189a4302df, 0x240009a340032a20, 0x4029524000342300, 0x2a72210114b5301d, 0xd33003b0a6102db3, 0x6002af2120071212, 0x8d371004732103, 0x2720600aa750007d, 0x350025430300f020, 0x303a7b0501cab510, 0x3ae22600aab63015, 0x4330026123200c72, 0x120107b230170210], fw [0x107b21024524301, 0x9323101582050129, 0x32102873500116b6, 0x200093160037b140, 0x992040314203017, 0xa35001da23000af3, 0x700030b320126726, 0x20a350032235001, 0x8236101d13240146, 0x3410029b54006f37, 0x334350020b2300, 0x107b63021b370019, 0x42400024b43001d7, 0x60033a3400178362, 0x63350035930400, 0x21b4301caa130276, 0x24002c721200db32, 0x6038e33001682310, 0x417330005c340016, 0x422102cf23000563, 0x700017b4300c9240, 0xbb202025063100, 0xae2120012b130192, 0x21401be630003c36, 0x14ea61013e2120, 0xbe30102a8b03040, 0xe340016c23000202, 0x600009221017e212], fw [0x28e301012c31203, 0x62240029f634020c, 0x2300033320002322, 0x3a7b6101222210, 0x1642060182341005, 0x8305003332100642, 0x2100bb2120063232, 0x418206008920301, 0x9fb2301c93400094, 0x370026e206007f32, 0x2e32501dfb030, 0x3a42060188341037, 0xeb6003c676100263, 0x21010771501fca43, 0x2d9207000923001, 0x2130200223160385, 0xb600020325016530, 0x303ca20400a13700, 0x25522100c6321009, 0x8360020e36000e33, 0x13020a3700086221, 0x53305005f20200, 0x24b1202fe2120126, 0xb230018316006734, 0x2e620500143320, 0x1582040012313000, 0x201011675002042, 0x70027204000e332], fw [0x6e315025220702, 0xfd6150030604006c, 0x30500ff323015f20, 0x5013232101d9b520, 0x21d21401e9302005, 0x8370021c21300643, 0x16027623001ba340, 0x98b43005f33600, 0x512100082212028d, 0x370008022102fdb4, 0x1d0b630092b430, 0x21b600060341005, 0xa230041824000182, 0x250098a120055315, 0x5c321000231300, 0xec32300272050146, 0x31602da20600bc20, 0x40049320008cb430, 0x2f83700133206033, 0xa3500305330037e7, 0x6001363200012624, 0x2b6624002c37000, 0x21715006423001be, 0xb5302b43040084b3, 0x1002c36000913600, 0x4731500b2221006, 0x3160018221007b2, 0x31012337201a3304], fw [0x114612021334000, 0x6e2300212b2300a6, 0x3150012b4100a131, 0x600cc22101593210, 0x30020402f3370020, 0x34100412100338b, 0x30056303009f316, 0xbc206003a36101, 0x8231502c934001fc, 0xb5302fd340004732, 0x1f8304019fb630, 0x38b3300082202002, 0x7206017832502f42, 0x3001982040325306, 0xf760403ab37201, 0x4d370029823000ba, 0x23200ae202017d30, 0x502d335002612070, 0x342320018531400f, 0xf370009730400013, 0x101332050028313, 0x8d341008631502, 0x8523003a7715003c, 0x370012220300cd20, 0x3039024100297060, 0x1e8305007a315008, 0x231401c933001553, 0x4003120500c1340], fw [0x9f332000f33203, 0xd122100d732103fe, 0x6040028303007c36, 0x1753700394a410, 0x16127001f7350028, 0x5360008530300aab, 0x5001052050077304, 0x6033200d032102, 0xfc20201d9b620295, 0x2300037b51024f30, 0x5012f60301783020, 0xf7b130091370011, 0xa30005332100a62, 0x3103b532102cd370, 0x3a763001d0b2300, 0x4730500297250441, 0x230029c20300ba31, 0x500b93160283b600, 0x2782060352b05038, 0x2330039263000b43, 0x2403763050232340, 0xb1315001920301, 0x9c204003a33202fd, 0x63500ad315040c35, 0x1beb6300743050, 0x3572120363a2001f, 0x7370018e232014eb, 0x2100d422001c2325], fw [0x3543040212b6302, 0x972140029603023c, 0x33001e0714012d20, 0x502fdb61021b3050, 0x12fb54009c301040, 0x6361004533201e93, 0x2601a837100be332, 0x43820500f931500, 0x8a22104022070126, 0xb4100fb314010930, 0x501ef360004a3500, 0x2b6a3201fcb63018, 0x32100ce730011cb, 0x4300153050132304, 0x340631008d33200, 0x98760012b7510126, 0xb510318306009132, 0x4007c32101233250, 0x2a93720212b62027, 0x32040092b1301c93, 0x7001e0b210145370, 0xaa740018837102, 0x9fa2300bd23000ea, 0x230029b230000c33, 0x20110b4104412060, 0xd630500b333003c, 0xa20500f6326023bb, 0x23005522100cb370], fw [0x2fda1300, 0x1037002f33040254, 0x304014b20302f424, 0x3c34000f7b500, 0xdd36103a7b04039, 0xfa3000f433002bf3, 0x21032c330023bb63, 0xba22101d131200, 0x9634000f53210145, 0x30501c3a0600b423, 0x203d5306013c2320, 0x40737001cc206006, 0x233203ea34002a93, 0x2012b7210131321, 0x384230014eb5402, 0xbeb60040c370034e, 0x330033c204020634, 0xd20200082040, 0x10f3300220321010, 0x9340041520400a13, 0x2102d92040358624, 0x91350005420201, 0xee23003536320123, 0x32600f6330002c34, 0x4c33104412050, 0xc30200aa35000a, 0x332011822102753, 0x2102b72210109230]]
def PTl7 : List ℕ := [fw [0x13b43000fb3000, 0x41b400026a700012, 0xb320019b05002aa0, 0x3003961500003400, 0x27603000ab52001, 0xd10000206050026b, 0x500025b600002000, 0x23b720029a6000, 0x1b1000004a600025, 0x605001ab70003cb6, 0x30a700034b700, 0xbe430001000001, 0xd3210007b610005f, 0x640002b500020b40, 0x2d715000b40300, 0x162210015f30001b, 0xb3000351020005f6, 0x2000671600432030, 0xb400038605002, 0x2b50003c10000027, 0x1300256040000000, 0xf7500022b7000, 0x1d70600376360005, 0xe230002f10000bf5, 0x4000970700021060, 0x1a30001fb72000, 0x550300024000032a, 0x70003db030001b30], fw [0x3c502000510600, 0xfa400015e51000b, 0xf12001d705000210, 0x2001bb6000154060, 0x2db610015405003, 0x60500237040000b, 0x30000ab71000aa30, 0x276210024b5000, 0x436040005404001f, 0x3210036b21001d70, 0x3001aa3000096050, 0x267400005405000, 0xd716000be23000fb, 0x6000237250003b05, 0x28727000b50300, 0xbf040002e420004, 0x257050005f2, 0x30019a40001aa600, 0x3ce620005f24002, 0x7727000300000367, 0x21001e100002d713, 0x24a70000a62100, 0x8630003b6310010, 0x1040014a60003460, 0x60014b5400346050, 0x3a637003b730000, 0xb506000fa5000111, 0x42a06003fa20], fw [0x41b300009b0400, 0xbf2300077040026, 0xb70000bf24003b70, 0x60015e530001b500, 0x15101000a100002, 0x9a03003fa300002f, 0x2000f7210015e31, 0x2e62000ab7200, 0x3d705000fb210024, 0xb300015a51001660, 0x70001a5000346030, 0x237050014b20000, 0x5000003ce60003c1, 0x2003a6060003730, 0x9706003cf2100, 0x12103003f720003c, 0xf20001fa30000670, 0x600272210002e140, 0x27100001a704000, 0xa70002d10000363, 0x210015e600030b62, 0x1aa20001610000, 0x3b0600113210015, 0x5010002f04003cf5, 0x20039102001fb400, 0xbf140015e30002, 0xa203003ce530037b, 0x700005402003cf53], fw [0x2e61000b00000, 0x33b60000a000003d, 0xb700026b60000072, 0x1000470400292030, 0x3a410009000000, 0x2e64000800000016, 0x150030b72000eb30, 0x41100004271600, 0xab420002f65000a, 0xb30003fb50000762, 0x10015f4100281000, 0x7000000ab70000, 0x51030043a6000054, 0x1bb50000aa31, 0xf321001db0300, 0x1974000021050000, 0x636001fb70003b70, 0x50012b500015e520, 0x276050032b60000, 0xb402000c705000b1, 0x100060000005e53, 0x2db71003a20600, 0x23b60000bf020011, 0xa300026b400019b6, 0xb4040032b620, 0x38604000b405001, 0xaa700030a3000197, 0x50003a700044710], fw [0x21010034b7100, 0x77050006a03000a, 0x1010001b700014a2, 0x3cf030002f140, 0xe000000a221001, 0xfa500008705003a6, 0x4000be530038100, 0x9303003fb4000, 0x3310000046250000, 0x3210001b40000be0, 0x6000c6040026b300, 0x373400032b72000, 0x2f510003631000d0, 0x29605001e704, 0x8a30000fb5000, 0x1550500422030043, 0xa030005e630002e5, 0x20002f5200025010, 0x72210036b60001, 0x5b410025b7000097, 0x500077030037330, 0x37a710015e2400, 0x2d714001e3210020, 0xa30000c0000005e2, 0x5000fb7000193600, 0xaa21000eb70001, 0x4b400037b40000c6, 0x2100263400012a10], fw [0x7050011b3000, 0x40a700002b600027, 0x6060024a50003670, 0x40000a430022b400, 0x9603000be13000, 0x67030011000000e7, 0x2000326040040a21, 0x14a30004360500, 0x1aa040034715000c, 0x60300100000020a6, 0x5e62003ea700, 0xf000003cf04000, 0x5f020004b21000bf, 0x500031000025a70, 0xf100000be2500, 0x377270005e65003f, 0xb70000aa500005e6, 0xd70400086050, 0x15f610003b70003, 0xfa7000086210005f, 0x610025b200024b20, 0x2f60000b60500, 0xea70000ea200015, 0xf630025a20000510, 0x1001ab600027a030, 0x7700036a70001, 0x106001462000321, 0xaa41000b103], fw [0x12000000824000, 0x86320043a70000b, 0xf16000e605001010, 0x30004b6000154030, 0x341000015106001, 0x710000510200076, 0x360015e320025a30, 0x1e604000b10600, 0x5f250020630001c, 0xa0300154010014a5, 0x3774000117060, 0x66050011b70002, 0x86070007a7000154, 0x400286060011704, 0x19305000663100, 0xb400000ab40003c, 0xf500041b70000ab4, 0x10033b400026a500, 0x25b300015f31000, 0xb600005f120008a, 0x4000121060015100, 0x1bb04000da0300, 0x1a2100076040008, 0xb410030a600015b6, 0x1003773000261000, 0x5e13003aa06000, 0x5f13000410000007, 0x4000055020005e03], fw [0x40621000eb2000, 0x1b61000f3500008, 0xa210002500003ce0, 0x30019b7000036060, 0xaa400016605000, 0xbe0500176050000b, 0x200008b400003b20, 0x19605000bf6200, 0x160000007606000d, 0x631001a6040000b7, 0x3000d60700421000, 0x3fa50000be63000, 0x3b40000bf63000b5, 0x20001b100005605, 0x37370001b70400, 0x14a700006a04000a, 0x301003a714000430, 0x40014b5000387150, 0x272030030604002, 0xa32000c615003a7, 0x150004a320000360, 0xd604000be1200, 0x1400000001000015, 0xf240015b310002e5, 0x4000a6350003a300, 0x406030001a70000, 0x11000005b6000096, 0x37000be150029604], fw [0x276040000b2300, 0x2760700116160019, 0x340001b3210014b3, 0x3e6050019b300, 0x2f540015e34000, 0x4b620012a400008a, 0x60000e2210005602, 0x2e60001760300, 0x8221000f6320003, 0xb23001c000003d70, 0x3001b0000022b600, 0xd6030006603000, 0x21000005e050004a, 0x5000117050005e04, 0x16703001010500, 0x19b40001bb210023, 0xa300015f52000da2, 0x1001f1000042a030, 0x401000024a20001, 0xb721000aa7000033, 0x40000b102001c106, 0xaa51000060500, 0x3300024a60000b, 0xf25001d604002aa6, 0xe6210003b300, 0x2e02001a000000, 0x5f60001d303000ab, 0x3100121020019770], fw [0xc2210033b7000, 0x146260003b730015, 0xf650002f64002ab6, 0x16707003ce500, 0x91000013605002, 0x4a30000d70600151, 0x50004b500022100, 0x37050007b7000, 0x21a40003bb70003b, 0xb300028603001010, 0x2001fb600005e020, 0x326050008601001, 0x5f62001c1030003b, 0x72003ab030019730, 0x14a40001a70500, 0xca210008100000e, 0x7040012105003cb5, 0x3050002f320, 0x20000001e706000, 0x2e650013603000bf, 0x6003d3700036304, 0x20a40003777000, 0x1b710002f420013, 0xa60000aa71004133, 0x960400067040, 0x386030020b41003, 0x2a300002f53000be, 0x400166060008a71], fw [0x15e50001422000, 0x187030005e610004, 0x6040004721000c10, 0x15f53001a6250, 0x1a2040012101002, 0x9a700005f53000b1, 0xaa610036b04, 0xab610021a3000, 0x3d1000015503001d, 0x6160028605001963, 0x600033700005f140, 0x211000028703003, 0x6b30003e60400186, 0x2600286040017626, 0x1b304001663600, 0x82300024b700027, 0x7140008b61001660, 0x30027715000fb400, 0x5f030014b60002, 0x3b210015f210005f, 0x15003fb20001e705, 0x2e610002672100, 0x1d6030015e63002d, 0x7040002504001562, 0x40000a300027a040, 0x3b21003a100001, 0x71000020230002a6, 0x50015e640004b72], fw [0x1f6250000b7000, 0x272040008b730023, 0xb700000b150000b1, 0xa40001e6160, 0x3b100009304002, 0x4b40002aa700041b, 0x500007b73002db60, 0x7600021b3000, 0x550500290000009, 0xb210009721004360, 0x3002310000296230, 0x277050006b73001, 0xeb300004a300007b, 0x720004321001d636, 0x20a42001c61400, 0xbe030005f650033, 0xa700006b70002770, 0x7000970400406040, 0x1b635003a605002, 0x4620003ce040005f, 0x4001db700015103, 0x24b600004b3000, 0x3ce200011a31000d, 0x1000015f34000610, 0x1c105000cb610, 0x402210002104001, 0x8705000eb600002e, 0x430005f430012b60], fw [0x30100000b50000, 0x1fb21001ab300020, 0x232003fa40000330, 0x500193700002e530, 0x26b210001a10000, 0xa600009b0300024, 0x60002405000bf15, 0x276160002f6200, 0x31000431000000, 0x7300005f050011b7, 0x10023620001db210, 0x33b500003706003, 0xd70600266250016a, 0x2100226350005105, 0x5100000d62100, 0x1eb700013705001a, 0x6050005e54001c10, 0x20003a400002b320, 0x216250041730000, 0xd727000ca700024a, 0x40000cb710001a60, 0x1b43000710000, 0x1d70400166040002, 0x5060036705000ab7, 0x3000c602002e0000, 0x20632002a100000, 0x9b23001d770003d7, 0x700013a20000cb70], fw [0x33750000260400, 0xb050005b430011, 0xb21003fb60000c60, 0x5002d7050001b200, 0x42606000b105003, 0xfb30002422000055, 0x60028636000be54, 0x37400002e5100, 0x210300296250031, 0x1020013b600037b5, 0x2763600033300, 0x2e13000c704001, 0x6704000e3200037b, 0x600036b700025704, 0x40606000550000, 0x26635002a6040021, 0xa5000256250002e0, 0x400263210008b720, 0x15e200038607000, 0x6a70003335000033, 0x6000d2210013703, 0x11721000ea6000, 0x41b600042604002a, 0x6030022b300004b1, 0x40000a71002e1030, 0x4b04000b505000, 0x3b650002503000d6, 0x500246260036305], fw [0x1e7210015f2000, 0x2f6250001a20002e, 0x6150013b700007b1, 0x50015f600023a320, 0x296030042605003, 0xcf60002c6250002e, 0x320027b71000b602, 0x2b6200006b6500, 0x3a60700024020000, 0xb610008640002a63, 0x5001bb7000422060, 0x296350005504002, 0x6b62002e1060001a, 0x40003c500003a603, 0x19330002d70300, 0x1b600018604003a, 0x20500166210002f4, 0x30005e14003bb400, 0x37210005406003, 0x7350000540100373, 0x600020b300036b05, 0x1fa320025a6000, 0x5f63003d303003f, 0xa600015500001fb3, 0x27a21000d2030, 0x1ea310006203003, 0xb100000d70300291, 0x2ba300007603], fw [0x17604003f32000, 0x17704002f1000034, 0x6040005f54002e10, 0x200076050002f610, 0x1fb62000b504000, 0x6604000db65001ab, 0x200019760001eb21, 0x32a60001370400, 0x29b620002e12000b, 0xe640020a70000b40, 0x1000b40600097030, 0x2502003d704000, 0xbf13001860300406, 0x5000cb600023220, 0x8b30001f72100, 0x26a710042603001b, 0x6040018606003b33, 0xcb4300366300, 0x34a700006606001, 0xfb500002e500005e, 0x120002f03000bb43, 0x237210017b7000, 0x5104000ab010002, 0x50500067050009b6, 0x50005e240037b300, 0x3321000d606003, 0x3b300031105003e1, 0x8b51000b501], fw [0x3aa05000240400, 0xbe0200201000002, 0xf500008a70003663, 0x100361000010b430, 0x2f12000ca60000, 0xe6040002f13000fb, 0x150004b70002db70, 0xc703000550100, 0x9321000e7050015, 0xe4000357030014b7, 0xbe620002e030, 0x3ea60000b104001, 0x1606001010100311, 0x1000be240035614, 0x23b62002bb3000, 0x23b300006204000a, 0xa620005e430042a7, 0x19100000ea300, 0xb21000bf03003, 0x96100008b7000037, 0x7000054030015f50, 0x33632000aa6000, 0x386060011604001d, 0x370000eb54001770, 0x3003775000036050, 0x377600023724003, 0x510500233210015f, 0x400007a210002f63], fw [0x2403001d721003, 0xea30001eb7100003, 0x7000371000011b54]]
def PTl8 : List ℕ := [fw [0x5010000f0300, 0xe6100006040000, 0xe640000f65000010, 0x50000f600000e620, 0xe140000102000, 0xf500000e420000f, 0x200000000000f04, 0x401000010600, 0xe1000004030000, 0x4040000f120000f1, 0x30000f630000f610, 0xe120000502000, 0x5050000e040000e, 0x3200004020000f43, 0xe020000e5000, 0xe5100001030000, 0xe1300005030000e5, 0x3000040600004050, 0xf620000b32000, 0x506000040000001, 0xe600000104, 0xe43000050400, 0xf640000f100000, 0xb600000f320000e6, 0x50000f420000f530, 0xf540000b50000, 0xe030000e540000a, 0x1000005000000e63], fw [0x1010000f140000f, 0x510000e520000f52]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 104 (Sgen 104 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_7 : span (Z 4) 7 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_31 : span (Z 4) 31 0 = true := @span_join (Z 4) 24 0 7 j_4_0_24 h_4_24_7
theorem z_4 : span (Z 4) 31 0 = true := j_4_0_31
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
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_5 : span (Z 5) 5 264 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_29 : span (Z 5) 29 240 = true := @span_join (Z 5) 24 240 5 j_5_240_24 h_5_264_5
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_77 : span (Z 5) 77 192 = true := @span_join (Z 5) 48 192 29 j_5_192_48 j_5_240_29
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_269 : span (Z 5) 269 0 = true := @span_join (Z 5) 192 0 77 j_5_0_192 j_5_192_77
theorem z_5 : span (Z 5) 269 0 = true := j_5_0_269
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
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1332_11 : span (Z 6) 11 1332 = true := by decide +kernel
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
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_23 : span (Z 6) 23 1320 = true := @span_join (Z 6) 12 1320 11 h_6_1320_12 h_6_1332_11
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
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_47 : span (Z 6) 47 1296 = true := @span_join (Z 6) 24 1296 23 j_6_1296_24 j_6_1320_23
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
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_95 : span (Z 6) 95 1248 = true := @span_join (Z 6) 48 1248 47 j_6_1248_48 j_6_1296_47
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_191 : span (Z 6) 191 1152 = true := @span_join (Z 6) 96 1152 95 j_6_1152_96 j_6_1248_95
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_575 : span (Z 6) 575 768 = true := @span_join (Z 6) 384 768 191 j_6_768_384 j_6_1152_191
theorem j_6_0_1343 : span (Z 6) 1343 0 = true := @span_join (Z 6) 768 0 575 j_6_0_768 j_6_768_575
theorem z_6 : span (Z 6) 1343 0 = true := j_6_0_1343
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
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1092_3 : span (Z 7) 3 1092 = true := by decide +kernel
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
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_15 : span (Z 7) 15 1080 = true := @span_join (Z 7) 12 1080 3 h_7_1080_12 h_7_1092_3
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
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_39 : span (Z 7) 39 1056 = true := @span_join (Z 7) 24 1056 15 j_7_1056_24 j_7_1080_15
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_135 : span (Z 7) 135 960 = true := @span_join (Z 7) 96 960 39 j_7_960_96 j_7_1056_39
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_327 : span (Z 7) 327 768 = true := @span_join (Z 7) 192 768 135 j_7_768_192 j_7_960_135
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1095 : span (Z 7) 1095 0 = true := @span_join (Z 7) 768 0 327 j_7_0_768 j_7_768_327
theorem z_7 : span (Z 7) 1095 0 = true := j_7_0_1095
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
theorem h_8_60_9 : span (Z 8) 9 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_21 : span (Z 8) 21 48 = true := @span_join (Z 8) 12 48 9 h_8_48_12 h_8_60_9
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_69 : span (Z 8) 69 0 = true := @span_join (Z 8) 48 0 21 j_8_0_48 j_8_48_21
theorem z_8 : span (Z 8) 69 0 = true := j_8_0_69
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 104 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104184__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104184__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249538262854270976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249538262854270976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104184__k10.upper, PEqualNP.Outside.V_meta_104184__k10.lower⟩
