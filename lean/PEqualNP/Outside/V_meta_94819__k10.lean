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
namespace PEqualNP.Outside.V_meta_94819__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1115135713571357) 64) 0x1357135713571357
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
set_option maxRecDepth 1000000 in
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124, 0, 1, 2, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 28, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 60, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 92, 96, 97, 98, 100, 102, 104, 105, 108, 112, 114, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x8484848484, 0x8484042424242424, 0x2420212121212121, 0x2101090909090909, 0x808484848484848, 0x4042424242424242, 0x212121212121210, 0x1090909090909080, 0x8484848484848404, 0x2424242424242021, 0x2121212121210109, 0x909090909080848, 0x4848484848404242, 0x4242424242021212, 0x1212121210109090, 0x9090909080848484, 0x8484848404242424, 0x2424242021212121, 0x2121210109090909, 0x909080848484848, 0x4848404242424242, 0x4242021212121212, 0x1210109090909090, 0x9080848484848484, 0x8404242424242424, 0x2021212121212121, 0x109090909090908, 0x848484848484840, 0x4242424242424202, 0x1212121212121010, 0x9090909090908084, 0x8484848484840424, 0x2424242424202121, 0x2121212121010909, 0x909090908084848, 0x4848484840424242, 0x4242424202121212, 0x1212121010909090, 0x9090908084848484, 0x8484840424242424, 0x2424202121212121, 0x2121010909090909, 0x908084848484848, 0x4840424242424242, 0x4202121212121212, 0x1010909090909090, 0x8084848484848484, 0x424242424242420, 0x2121212121212101, 0x909090909090808, 0x4848484848484042, 0x4242424242420212, 0x1212121212101090, 0x9090909090808484, 0x8484848484042424, 0x2424242420212121, 0x2121212101090909, 0x909090808484848, 0x4848484042424242, 0x4242420212121212, 0x1212101090909090, 0x9090808484848484, 0x8484042424242424, 0x2420212121212121, 0x217fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff, 0xfffffffffffffff8, 0x3f, 0xffffffffffffffff, 0xfffffffffffff000, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x3fffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x3fffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x3fff, 0xffffffffffffffff, 0xfffffffffff00000, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x3fffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3fffffffffffffff, 0xfffffffffffffff0, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x3fffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x42828282828, 0x2828214141414141, 0x41410a0a0a0a0a0a, 0xa08505050505050, 0x5042828282828282, 0x8214141414141414, 0x10a0a0a0a0a0a0a0, 0x8505050505050504, 0x2828282828282821, 0x414141414141410a, 0xa0a0a0a0a0a0850, 0x5050505050504282, 0x8282828282821414, 0x141414141410a0a0, 0xa0a0a0a0a0850505, 0x505050504282828, 0x2828282821414141, 0x414141410a0a0a0a, 0xa0a0a0850505050, 0x5050504282828282, 0x8282821414141414, 0x141410a0a0a0a0a0, 0xa0a0850505050505, 0x504282828282828, 0x2821414141414141, 0x410a0a0a0a0a0a0a, 0x850505050505050, 0x4282828282828282, 0x1414141414141410, 0xa0a0a0a0a0a0a085, 0x505050505050428, 0x2828282828282141, 0x4141414141410a0a, 0xa0a0a0a0a085050, 0x5050505050428282, 0x8282828282141414, 0x1414141410a0a0a0, 0xa0a0a0a085050505, 0x505050428282828, 0x2828282141414141, 0x4141410a0a0a0a0a, 0xa0a085050505050, 0x5050428282828282, 0x8282141414141414, 0x1410a0a0a0a0a0a0, 0xa085050505050505, 0x428282828282828, 0x2141414141414141, 0xa0a0a0a0a0a0a08, 0x5050505050505042, 0x8282828282828214, 0x14141414141410a0, 0xa0a0a0a0a0a08505, 0x505050505042828, 0x2828282828214141, 0x41414141410a0a0a, 0xa0a0a0a08505050, 0x5050505042828282, 0x8282828214141414, 0x14141410a0a0a0a0, 0xa0a0a08505050505, 0x505042828282828, 0x2828214141414141, 0x41410a0a0a0a0a0a, 0xa7fffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0xffffffffffffffff, 0xffffffffffffffc0, 0x1ff, 0xffffffffffffffff, 0xffffffffffff8000, 0x3ffff, 0xffffffffffe00000, 0xffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x1ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x1fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000001, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x1ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x1fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x1ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff], fw [0x293131313131, 0x3131498989898989, 0x898a4c4c4c4c4c4c, 0x4c52626262626262, 0x6293131313131313, 0x1498989898989898, 0xa4c4c4c4c4c4c4c5, 0x2626262626262629, 0x3131313131313149, 0x8989898989898a4c, 0x4c4c4c4c4c4c5262, 0x6262626262629313, 0x1313131313149898, 0x9898989898a4c4c4, 0xc4c4c4c4c5262626, 0x2626262629313131, 0x3131313149898989, 0x8989898a4c4c4c4c, 0x4c4c4c5262626262, 0x6262629313131313, 0x1313149898989898, 0x9898a4c4c4c4c4c4, 0xc4c5262626262626, 0x2629313131313131, 0x3149898989898989, 0x8a4c4c4c4c4c4c4c, 0x5262626262626262, 0x9313131313131314, 0x98989898989898a4, 0xc4c4c4c4c4c4c526, 0x2626262626262931, 0x3131313131314989, 0x89898989898a4c4c, 0x4c4c4c4c4c526262, 0x6262626262931313, 0x1313131314989898, 0x98989898a4c4c4c4, 0xc4c4c4c526262626, 0x2626262931313131, 0x3131314989898989, 0x89898a4c4c4c4c4c, 0x4c4c526262626262, 0x6262931313131313, 0x1314989898989898, 0x98a4c4c4c4c4c4c4, 0xc526262626262626, 0x2931313131313131, 0x498989898989898a, 0x4c4c4c4c4c4c4c52, 0x6262626262626293, 0x1313131313131498, 0x989898989898a4c4, 0xc4c4c4c4c4c52626, 0x2626262626293131, 0x3131313131498989, 0x898989898a4c4c4c, 0x4c4c4c4c52626262, 0x6262626293131313, 0x1313131498989898, 0x989898a4c4c4c4c4, 0xc4c4c52626262626, 0x2626293131313131, 0x3131498989898989, 0x898a4c4c4c4c4c4c, 0x4c7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x7fffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x0, 0x7fffffffffffffff, 0xffffffffffffffe0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0x0, 0x7fffff, 0xffffffffffffffff, 0xffffffffe0000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x7fffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0, 0x7f, 0xffffffffffffffff, 0xffffffffffffe000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffe000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x0, 0x7fffffffffffff, 0xffffffffffffffff, 0xe000000000000000], fw [0x31c1c1c1c1c1, 0xc1c18e0e0e0e0e0e, 0xe0c707070707070, 0x7063838383838383, 0x831c1c1c1c1c1c1c, 0x18e0e0e0e0e0e0e0, 0xc707070707070706, 0x3838383838383831, 0xc1c1c1c1c1c1c18e, 0xe0e0e0e0e0e0c70, 0x7070707070706383, 0x8383838383831c1c, 0x1c1c1c1c1c18e0e0, 0xe0e0e0e0e0c70707, 0x707070706383838, 0x3838383831c1c1c1, 0xc1c1c1c18e0e0e0e, 0xe0e0e0c70707070, 0x7070706383838383, 0x8383831c1c1c1c1c, 0x1c1c18e0e0e0e0e0, 0xe0e0c70707070707, 0x706383838383838, 0x3831c1c1c1c1c1c1, 0xc18e0e0e0e0e0e0e, 0xc70707070707070, 0x6383838383838383, 0x1c1c1c1c1c1c1c18, 0xe0e0e0e0e0e0e0c7, 0x707070707070638, 0x38383838383831c1, 0xc1c1c1c1c1c18e0e, 0xe0e0e0e0e0c7070, 0x7070707070638383, 0x83838383831c1c1c, 0x1c1c1c1c18e0e0e0, 0xe0e0e0e0c7070707, 0x707070638383838, 0x38383831c1c1c1c1, 0xc1c1c18e0e0e0e0e, 0xe0e0c7070707070, 0x7070638383838383, 0x83831c1c1c1c1c1c, 0x1c18e0e0e0e0e0e0, 0xe0c7070707070707, 0x638383838383838, 0x31c1c1c1c1c1c1c1, 0x8e0e0e0e0e0e0e0c, 0x7070707070707063, 0x838383838383831c, 0x1c1c1c1c1c1c18e0, 0xe0e0e0e0e0e0c707, 0x707070707063838, 0x383838383831c1c1, 0xc1c1c1c1c18e0e0e, 0xe0e0e0e0c707070, 0x7070707063838383, 0x838383831c1c1c1c, 0x1c1c1c18e0e0e0e0, 0xe0e0e0c707070707, 0x707063838383838, 0x383831c1c1c1c1c1, 0xc1c18e0e0e0e0e0e, 0xe0c707070707070, 0x707fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x0, 0x0], fw [0x3e01fe01fe01, 0xfe01f00ff00ff00f, 0xf00f807f807f807f, 0x807c03fc03fc03fc, 0x3e01fe01fe01fe0, 0x1f00ff00ff00ff00, 0xf807f807f807f807, 0xc03fc03fc03fc03e, 0x1fe01fe01fe01f0, 0xff00ff00ff00f80, 0x7f807f807f807c03, 0xfc03fc03fc03e01f, 0xe01fe01fe01f00ff, 0xff00ff00f807f8, 0x7f807f807c03fc0, 0x3fc03fc03e01fe01, 0xfe01fe01f00ff00f, 0xf00ff00f807f807f, 0x807f807c03fc03fc, 0x3fc03e01fe01fe0, 0x1fe01f00ff00ff00, 0xff00f807f807f807, 0xf807c03fc03fc03f, 0xc03e01fe01fe01fe, 0x1f00ff00ff00ff0, 0xf807f807f807f80, 0x7c03fc03fc03fc03, 0xe01fe01fe01fe01f, 0xff00ff00ff00f8, 0x7f807f807f807c0, 0x3fc03fc03fc03e01, 0xfe01fe01fe01f00f, 0xf00ff00ff00f807f, 0x807f807f807c03fc, 0x3fc03fc03e01fe0, 0x1fe01fe01f00ff00, 0xff00ff00f807f807, 0xf807f807c03fc03f, 0xc03fc03e01fe01fe, 0x1fe01f00ff00ff0, 0xff00f807f807f80, 0x7f807c03fc03fc03, 0xfc03e01fe01fe01f, 0xe01f00ff00ff00ff, 0xf807f807f807f8, 0x7c03fc03fc03fc0, 0x3e01fe01fe01fe01, 0xf00ff00ff00ff00f, 0x807f807f807f807c, 0x3fc03fc03fc03e0, 0x1fe01fe01fe01f00, 0xff00ff00ff00f807, 0xf807f807f807c03f, 0xc03fc03fc03e01fe, 0x1fe01fe01f00ff0, 0xff00ff00f807f80, 0x7f807f807c03fc03, 0xfc03fc03e01fe01f, 0xe01fe01f00ff00ff, 0xff00f807f807f8, 0x7f807c03fc03fc0, 0x3fc03e01fe01fe01, 0xfe01f00ff00ff00f, 0xf00f807f807f807f, 0x807fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ffe0001fffe, 0x1fff0000ffff0, 0xfff80007fff80, 0x7ffc0003fffc00, 0x3ffe0001fffe000, 0x1fff0000ffff0000, 0xfff80007fff80007, 0xffc0003fffc0003f, 0xfe0001fffe0001ff, 0xf0000ffff0000fff, 0x80007fff80007ffc, 0x3fffc0003ffe0, 0x1fffe0001fff00, 0xffff0000fff800, 0x7fff80007ffc000, 0x3fffc0003ffe0001, 0xfffe0001fff0000f, 0xfff0000fff80007f, 0xff80007ffc0003ff, 0xfc0003ffe0001fff, 0xe0001fff0000ffff, 0xfff80007fff8, 0x7ffc0003fffc0, 0x3ffe0001fffe00, 0x1fff0000ffff000, 0xfff80007fff8000, 0x7ffc0003fffc0003, 0xffe0001fffe0001f, 0xff0000ffff0000ff, 0xf80007fff80007ff, 0xc0003fffc0003ffe, 0x1fffe0001fff0, 0xffff0000fff80, 0x7fff80007ffc00, 0x3fffc0003ffe000, 0x1fffe0001fff0000, 0xffff0000fff80007, 0xfff80007ffc0003f, 0xffc0003ffe0001ff, 0xfe0001fff0000fff, 0xf0000fff80007fff, 0x80007ffc0003fffc, 0x3ffe0001fffe0, 0x1fff0000ffff00, 0xfff80007fff800, 0x7ffc0003fffc000, 0x3ffe0001fffe0001, 0xfff0000ffff0000f, 0xff80007fff80007f, 0xfc0003fffc0003ff, 0xe0001fffe0001fff, 0xffff0000fff8, 0x7fff80007ffc0, 0x3fffc0003ffe00, 0x1fffe0001fff000, 0xffff0000fff8000, 0x7fff80007ffc0003, 0xfffc0003ffe0001f, 0xffe0001fff0000ff, 0xff0000fff80007ff, 0xf80007ffc0003fff, 0xc0003ffe0001fffe, 0x1fff0000ffff0, 0xfff80007fff80, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3ffffffe0000, 0x1fffffff00000, 0xfffffff800000, 0x7ffffffc000000, 0x3ffffffe0000000, 0x1fffffff00000000, 0xfffffff800000007, 0xffffffc00000003f, 0xfffffe00000001ff, 0xfffff00000000fff, 0xffff800000007fff, 0xfffc00000003ffff, 0xffe00000001fffff, 0xff00000000ffffff, 0xf800000007ffffff, 0xc00000003ffffffe, 0x1fffffff0, 0xfffffff80, 0x7ffffffc00, 0x3ffffffe000, 0x1fffffff0000, 0xfffffff80000, 0x7ffffffc00000, 0x3ffffffe000000, 0x1fffffff0000000, 0xfffffff80000000, 0x7ffffffc00000003, 0xffffffe00000001f, 0xffffff00000000ff, 0xfffff800000007ff, 0xffffc00000003fff, 0xfffe00000001ffff, 0xfff00000000fffff, 0xff800000007fffff, 0xfc00000003ffffff, 0xe00000001fffffff, 0xfffffff8, 0x7ffffffc0, 0x3ffffffe00, 0x1fffffff000, 0xfffffff8000, 0x7ffffffc0000, 0x3ffffffe00000, 0x1fffffff000000, 0xfffffff8000000, 0x7ffffffc0000000, 0x3ffffffe00000001, 0xfffffff00000000f, 0xffffff800000007f, 0xfffffc00000003ff, 0xffffe00000001fff, 0xffff00000000ffff, 0xfff800000007ffff, 0xffc00000003fffff, 0xfe00000001ffffff, 0xf00000000fffffff, 0x800000007ffffffc, 0x3ffffffe0, 0x1fffffff00, 0xfffffff800, 0x7ffffffc000, 0x3ffffffe0000, 0x1fffffff00000, 0xfffffff800000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 15
  | 5 => 154
  | 6 => 562
  | 7 => 439
  | 8 => 75
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff9a8a0ae, 0xdd2c59e2cfa29553, 0xce06462bc4fbdb2d, 0xbefae967b4a643a1, 0xadeb59bfa9c4d1ed, 0x8ccc8a1764ba28a5, 0x5b117fc154dbf5cd, 0x1821f03209271af3]]
def HTl5 : List ℕ := [fw [0x73befd357301b53b, 0x724d7f3170eee7bd, 0x6e81a1df6d3979ae, 0x6d0fa94c6775e045, 0x660b47a462c401c4, 0x61e492d76098516f, 0x5e386f0d5c4209ef, 0x59270177591b58e0, 0x575ac784563be3ee, 0x54d560ac5452d853, 0x53847d005167cbe7, 0x50f5f6a3505f7946, 0x4d9eadea4b477aec, 0x4b00ee6c4791f825, 0x478a5b64417d0061, 0x400daac93d0aba58, 0x36661b15355e20ac, 0x32905cac300af5d4, 0x2e29110e2dff582e, 0x297fdf16297df4c4, 0x26e7a0d521331d88, 0x1f46836a1f262c78, 0x1daf4e6a17e873b8, 0x173ec33d162bc951, 0x158c130314dffa2f, 0x11dedead11961221, 0xfd428640f8608af, 0xe87db520c24a2c2, 0x7ba9fe006518525, 0x5fe5cc705dbbf8d, 0x55a508a028f9b18, 0x20ab87200c40239], fw [0xdad94329d982b246, 0xd982005cd4d85163, 0xd2960357cdac6e72, 0xcccf1cfdcc101f4a, 0xcbbe90e7cbb3acc4, 0xcb7d4cfccac44465, 0xca83ab9dc95aa42d, 0xc7400460c42628c6, 0xc3c8c1bbc3178917, 0xc305b44cc226455f, 0xbfa239e9bf99edae, 0xbf2704b2beeb01d0, 0xbede6ee3bd04c286, 0xbcf388f0b5ba5be8, 0xb5564b74b4a643a1, 0xb2b01cc0b2a38017, 0xb1d0add3ae427ae0, 0xabf532deabab0eb3, 0xa8e3b118a7ceab0c, 0xa6951cf2a4f8aced, 0xa43ef34fa212e4cb, 0x9cd9426999a57cfe, 0x97b24e57937dbcb7, 0x920d2b6591f928c7, 0x8e6ac3968e47d364, 0x8c6afd488b4b8d2e, 0x89a07e39867f5d6e, 0x843fa22c7e152c0a, 0x7bb737287b8fc532, 0x7ac0caad7a9790a1, 0x7a1e2cff79e8a4c3, 0x7988efd775ee945b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe00ef9fc88cb1a, 0xf7b279cdf6d30ae0, 0xf6beceeaf309c1de, 0xf23adb4ff190e560, 0xf1241cdaf0a6f485, 0xecfbe873eabc0c36, 0xe941505ce7f7b0d9, 0xe5d9487ee57ffd4f, 0xe552d888e3e3ae27, 0xe37c646ce1e543c3, 0xdfe47074de133d2d, 0xde113eabdc4ae2c5, 0xdb363301db220650]]
def HTl6 : List ℕ := [fw [0x1bb927891b9b498b, 0x1b6bf9581b3bf10b, 0x1b37b8861ad9b89c, 0x1ad6b4501ad63b31, 0x1ac6adac1ab811e4, 0x1966a47318e69280, 0x17fb0c5d17e8206e, 0x17a98593175918e7, 0x16e26f3f16805083, 0x1650c64616011b3e, 0x1562b9961536b100, 0x1512ddea142c5ee4, 0x139b2df112714a89, 0x1266331b119fc5e2, 0x1153f4141100e08e, 0xfa13bb90f8608af, 0xf5058150f0bcafb, 0xed800280ec07c53, 0xd47fe180cfe9296, 0xcb072e10bb24584, 0xaebe8ca099bf86d, 0x989e2ec0985fce1, 0x9223fee08ee4a85, 0x86681f208610677, 0x818435006d5ae3d, 0x6c1008306845c86, 0x484c962040835e6, 0x36429a9030629bf, 0x2d9507402c7ee68, 0x28f9b180283b95b, 0x1fc2b6d014bb92c, 0x7720b800149191], fw [0x40329d963ff828f4, 0x3f827cbc3ed51243, 0x3ea76a933e904bfc, 0x3dbdf83d3d2de59e, 0x3d1328863cc508d1, 0x3bc6db743bbc679a, 0x3b1937a039d1ecb6, 0x38fda65c3676debb, 0x338cb6663367f9cb, 0x333c2fff331abfaf, 0x331750ba32cff92a, 0x3205cde130e4c8ae, 0x309a35cb2fce9b3a, 0x2f8067092ee9a18b, 0x2e14cef32dff582e, 0x2dc5dbb42d783afe, 0x2d1f0f202c32ea2d, 0x2c1783302b5d95a4, 0x29ff928229c7cb41, 0x266b2fb9265d120a, 0x2652b19125607fa3, 0x24f179f42295e9e0, 0x22290c5a218ec981, 0x205563411fbdf6bb, 0x1fb084cb1faacc57, 0x1fa3a5821f9d2b86, 0x1f8f9ea01f3385e0, 0x1ecfe5871e8281a9, 0x1e631d011e5d87ba, 0x1dc1c0bc1d4c1484, 0x1cf365691c80f597, 0x1c5096aa1bdbc4c3], fw [0x5cea7d7b5c42482c, 0x5b7c13ce5b4939aa, 0x5a4be30e585409bc, 0x580e6c1457b6bbcd, 0x57689028571b0b74, 0x56d07e505697b305, 0x56516ba95564a0a3, 0x54ba759754120f96, 0x53664e205343a7fc, 0x52df39cb51adc041, 0x519dc6d5517d4285, 0x50aee73250a289f4, 0x4ff40fe44fee45d7, 0x4f71a5064eb9e33b, 0x4e9236194e721daa, 0x4e6952654e2060d5, 0x4cbfb0064c9c7ab7, 0x4c652c9a4baa9311, 0x4ba887094b86b993, 0x4b3b88a84aee4e8c, 0x4a72229149ffa1ca, 0x4951540b4937eff1, 0x486dc4a847bf571e, 0x46f3773245e85dd0, 0x45943483452773da, 0x44bc6257446e105a, 0x442fb3164406790a, 0x4395bdc5438c747e, 0x43578d2c4322543a, 0x42f7d84042e55d38, 0x42b4d36941811232, 0x417d006141007b95], fw [0x77c1fad377130ef5, 0x76c976b876b35a09, 0x7606e4a575e1dfa7, 0x754c9a9f74d0f847, 0x7433c7e07415d709, 0x73ee77f17324fd35, 0x72eea5bd72e5a863, 0x72b23f00726977fa, 0x7252998172440180, 0x72299548721f71eb, 0x71be67ac714e52f2, 0x70e96767707c35c6, 0x7009bd3570037433, 0x6fa0831e6f77e963, 0x6f52383b6ee3382b, 0x6ebc00836e5037dc, 0x6e086da96dc01fff, 0x6daddbb86d382f80, 0x6c8b7afe6b2874e0, 0x6ac990c86ab2c8a8, 0x6aad5c1469f9f72f, 0x6867f653680431cb, 0x67cca95467af6dd5, 0x677ea68e674533e3, 0x663ce14265e7b814, 0x65d1cb2a64d10169, 0x64a8eeb5637c15e6, 0x626cd3626124e2e8, 0x611ddf75611c7811, 0x605ad8b9603a1593, 0x5fee6bf65e46a5eb, 0x5d67c3605ceca520], fw [0x9522952d95093d5e, 0x9496a0d793f29406, 0x9396c81c92f8c12d, 0x92c98c9692310d45, 0x91ab947991949f24, 0x916e99fc916d2d2e, 0x90d1ccf290a826e9, 0x900301e68f379597, 0x8eef4ddd8ee1752d, 0x8d7021b58cefbd61, 0x8c749cb58b723d96, 0x8aeabadd8a3a9a03, 0x895f87da8908d617, 0x8895ed1b8875f760, 0x8859ea3987993341, 0x867f3d0786660199, 0x85a2322b85634b1f, 0x845f09db842f250e, 0x840e4b6183bb12e0, 0x83a9c7a0837ae410, 0x81e1bf3e81dbbc97, 0x8191d8758188bebf, 0x8109e07780c37d22, 0x8079b41e80063020, 0x7e38c4d47e152c0a, 0x7df44d467d7db145, 0x7c1f05297c126880, 0x7becd8c77bd12b55, 0x7aaacef57a9790a1, 0x79c1104779999e51, 0x78dd127b78ba2f64, 0x7873731c77eb34df], fw [0xb2b01cc0b23a8c8d, 0xb1d0add3b1669942, 0xb0b45229b00df615, 0xafda86f2afcdea49, 0xafb525b5ac4c53ff, 0xac4790f0ab516e02, 0xab442588ab3f3e4f, 0xab1195cdaa860b25, 0xa9b4e7d2a986bcb0, 0xa966dd92a9640a5c, 0xa8cec554a7ffcacf, 0xa7dfc80ea7d690c3, 0xa7b86d82a727a4e5, 0xa6c7eff9a6728552, 0xa62ae96fa60e1b4a, 0xa5b9cb2ea5441ef6, 0xa540dec9a49ef611, 0xa490eeb9a4482b92, 0xa4422778a43ef34f, 0xa2f0e8c5a2beb81e, 0xa2481904a217cea0, 0xa1695d81a102e010, 0xa0fdfd57a01cbdea, 0x9fcde1759f8c7f53, 0x9f6a432f9f512359, 0x9e48d0b89ddb2a8e, 0x9d4ce1fe9c4fe50b, 0x9c212e4e9be20357, 0x9b2658889aadb0d6, 0x991a898599010672, 0x98b68f3b98858f37, 0x965e75fd963e0566], fw [0xc9cd71ecc987261b, 0xc9791ca4c96623d9, 0xc927a784c8de5771, 0xc8de16f6c7fc056d, 0xc7ae15cfc794b36e, 0xc6e47d20c6850e5f, 0xc6635351c5f7b383, 0xc552366ac493426f, 0xc483673ec41fe2dc, 0xc3510233c27a181a, 0xc2693e9ac1ff43b2, 0xc18876afc1216236, 0xc0c1d232c0bcbcd9, 0xc0301e7ebfda3849, 0xbf671967bf4c2b87, 0xbe7013bcbe3c6b5a, 0xbce1b28fbccbbfb5, 0xbcc457e0bc7284ee, 0xbc516ee4bc156c02, 0xbc08d915bb86d386, 0xbb15fcaabb042518, 0xbaffcdc9bac53a9f, 0xba930543ba4ef7ac, 0xba3d3efeba28bca5, 0xb9200395b9022f84, 0xb8f1e916b88a8d50, 0xb8699fb4b7fff5b7, 0xb7f04cc7b75c1695, 0xb6984185b56ae5ef, 0xb471c2c4b42af49f, 0xb3be5d90b359c15d, 0xb2d38fc6b2b038c5], fw [0xeaa205ecea6d11c8, 0xea326da5e90fb2e5, 0xe8b56bcee89514dc, 0xe7e67668e7d1458b, 0xe790284ae71e36ce, 0xe66bba8ee5221b0b, 0xe51c2436e4c849bd, 0xe47d1938e46ca03c, 0xe431843fe35cb1a7, 0xe2161843e1e543c3, 0xe1ac1d67e15ab4f8, 0xe1575c1ce12115d5, 0xe03fa433dfef1ce2, 0xdfe28039df641b95, 0xde4ee293de3e88a2, 0xde230046dd363601, 0xdd0edaa6dd069d2d, 0xdbe4a731db04fa85, 0xdaf1b23bda1692f8, 0xd991b35fd9754cf7, 0xd94310c8d8f4f113, 0xd84c7082d803ad5b, 0xd7f6c3b6d71c9056, 0xd6ac6a8ed66f8a3b, 0xd622b13ad5935338, 0xd4eb8836d2277010, 0xd17df371cf4aa7f1, 0xcee9f7ffce2e7534, 0xce29c1a7cdc39cd6, 0xcd957947cbfe837c, 0xcb4b9d85cac0e06f, 0xca83ab9dc9f9872f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffba0545ff2866de, 0xfeff2549fd78d691, 0xfcf2a9d4fcd06040, 0xfc2bd252fbe6e0c9, 0xfb9a33ebfb304084, 0xfb2a71b5fa92a439, 0xfa845c13fa0e1d1f, 0xf9cbe819f9422702, 0xf93bd158f8fd9109, 0xf8f2ace6f881a9a7, 0xf7c2abbff72d9f96, 0xf6f82c8ef699a44f, 0xf60fdc0df5fc42cf, 0xf4f30033f4e8d9ba, 0xf4dce3fff39c0b67, 0xf347c49ef1f01d44, 0xf1d73e65f1a3681b, 0xf044b46ef03d7487, 0xf01c65baeffc3c3d, 0xef184d32eed09463, 0xeebb4f92eeb0cda4, 0xee64f504ee4e870c, 0xedab90a4ecd8edd0, 0xec6604d4ec2a01f2, 0xec217ac8eb05c192]]
def HTl7 : List ℕ := [fw [0x293d3c76286971dc, 0x27d1a46027c35c3a, 0x25e8c02e249864dd, 0x239599eb236a58c2, 0x2295043920d77891, 0x2057143d1f163e8c, 0x1de13fc51dc7cfda, 0x1cdaeefd1cc795b8, 0x1c574d591b37b886, 0x1b1ca8aa1b008a1d, 0x19cd587519607aef, 0x18e391bb18e08d6f, 0x18c6381617e8206e, 0x16e23aec14f92f51, 0x14838319142ad3fe, 0x140cd97113e10afa, 0x128d23c81266331b, 0x11aba06310e50821, 0xf909d4d0f574639, 0xf55186a0f1f8f03, 0xcd1df610cb072e1, 0xc36352d0c026a5a, 0xbf4e0720b915c10, 0xb63cd790b62006d, 0xaebe8ca0ad29c86, 0xa72684a0a6f63fe, 0x9f9b7c608384f23, 0x77450ee06845c86, 0x64cff3f0618b4b7, 0x590ec2403ae8a62, 0x37114110340d51f, 0x2fe69880223575f], fw [0x4b497e2b4af7a728, 0x4a78c8e049ff9861, 0x48f827ab486dc4a8, 0x47bb4b3847ab11da, 0x472b7e794725b46c, 0x45e85dd0455bc130, 0x44216f61441ba905, 0x4406790a4312c802, 0x42a1b9b8424bfae4, 0x404cbe6c3fa5333d, 0x3f75cd0e3eab7c64, 0x3ea76a933e2ae5c7, 0x3cc508d13c93e59e, 0x3c4acb1d3c17004a, 0x3bd860633bb2e9e9, 0x3b6721ab3b3de79f, 0x3ac3e3133a8efbc1, 0x3a86fe3a3a2f46d5, 0x39725c9c38522094, 0x37afb4ac37775612, 0x36fc56e8362d4aa7, 0x35a58214359b5eb7, 0x346554333421b111, 0x33f822923368df98, 0x32f3d62f319c4a39, 0x30b7209830b41c4c, 0x3041baec2fce9b3a, 0x2fc2b97d2f88852a, 0x2f56a07d2f40b393, 0x2e8ab94e2e3fe9d2, 0x2e2eb5742e17d71e, 0x2af045e62a0f6067], fw [0x6ec012546ebc0083, 0x6eafc7326e00e54d, 0x6daddbb86d382f80, 0x6d2dde656c0da25d, 0x6b86b7096b345a4e, 0x6b32d7db6afcf85f, 0x6ab2c8a8698a0816, 0x693cc9de68d92b98, 0x68c00bc26852df12, 0x67dd32da674533e3, 0x672461616710ecd8, 0x66d7f1b3663ce142, 0x64e54a4d649540f1, 0x646f9e1563122246, 0x62fc355c6200ff5d, 0x61fb6b9b61e4caa9, 0x61d358e7615c8509, 0x6157175a612af3b2, 0x60e16b2260cbb688, 0x5fcaa7e75eb61523, 0x5e7825c75cbf672b, 0x5b04dbd65adc1597, 0x5ab73b205a40b55b, 0x58554e0a54b1d50d, 0x542413b55421ec10, 0x53fae88253aa2fdb, 0x53a9826c52ce7043, 0x52b38263526b3aa9, 0x4eee2a624e66e3ff, 0x4cdc2ba84c9c0f38, 0x4c875a714bf1e42c, 0x4b50a7a74b4aa500], fw [0x9310cb4c92968fed, 0x9233a7909210018b, 0x91e7eed7916d2d2e, 0x90504c218fd23bba, 0x8ec11ed38e979760, 0x8dcae5498d7573fb, 0x8c5a03c28be90083, 0x8b2a029b8b09646d, 0x8a00fb2b894920b2, 0x88cc0db987ff540a, 0x879bcfa8863aa81e, 0x8618e3c284a7904a, 0x83d6b32783ac0b4a, 0x8397a50e828db551, 0x827117ed82182480, 0x81d8881d81cc4be0, 0x815f35308112e780, 0x804044ac7fcd5bb0, 0x7f9158ce7f0626c9, 0x7ed9ce587e344aa9, 0x7de18a167cc8a9c6, 0x7c6dd5e27c1f0529, 0x7b632f0677c1fad3, 0x77b122b376c40883, 0x76077cad75b67959, 0x754c9a9f73f4f38e, 0x73a6fb0f735673be, 0x7349d71573314ed7, 0x73275df270f87edc, 0x70a67b6b6fe16dbb, 0x6fc840cb6f99d1d8, 0x6f93e22c6f6e6bb2], fw [0xb59409e6b5906331, 0xb56c0a10b51ab6f9, 0xb4a9a8afb2955021, 0xb2373c5eb1ca73d8, 0xb1a1b923afda86f2, 0xaf27bb5caf1abcb9, 0xae48e099ae1f68bb, 0xaddb88a5ab8500ac, 0xab626334ab4d3257, 0xa9e7a75aa971fb22, 0xa89e07d7a8443689, 0xa7d690c3a7b07557, 0xa7ad710ba791e8af, 0xa6d89e73a61c129d, 0xa5d8a160a5071cb9, 0xa39cef84a35553a1, 0xa345e4c7a2e00861, 0xa2b7aeeca26b48fb, 0xa1695d81a0be2b45, 0x9fa8781c9f8301a2, 0x9f6093fd9f4238d2, 0x9d4274559cf84ba7, 0x9cf139c39c94ad61, 0x9c7b8d8b9c22384d, 0x9bc85d4e9b8f37fe, 0x9b7f9a279b476dcb, 0x9a28575a99ebb35d, 0x986775029850c2ba, 0x983a4ea597f1c8ca, 0x9798aa109738f751, 0x965d806a94843405, 0x93f294069326b836], fw [0xdb68f2d4db4d6a78, 0xd94fb4a7d8fb8b5a, 0xd8f4f113d88ecab1, 0xd87ab35fd846e88c, 0xd7c50b47d6b6e67c, 0xd64cb40fd3b18574, 0xd399f46dd369e991, 0xd27fdeebd25d32e9, 0xd23c691ad1f7a2d3, 0xd17df371d07a7f5d, 0xd02c5fa8cf56cec2, 0xcf2e324bcd6dde12, 0xcd0ce197cd01e9a8, 0xcca94351cc9e2cb5, 0xcbfe837ccbf2a1bf, 0xcabaa190ca83ab9d, 0xc9de3592c86558aa, 0xc7ae15cfc6a386d6, 0xc6821686c63f48a9, 0xc4995a1ec41fe2dc, 0xc4018ca2c3f3447c, 0xc3f30d7fc39d761f, 0xc38dbd83c335f211, 0xc27ca09cc2483d80, 0xc219c215bfa7bf1e, 0xbf337402beac2d50, 0xbd47d4e5bd04a27b, 0xbbcab104bb66d58c, 0xb9f629e7b858d0cb, 0xb7f940c7b7f04cc7, 0xb75326d7b69e87fc, 0xb62c99b6b5a78251], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd2d440, 0xffba0545ffae2388, 0xfe952467fe762359, 0xfcfb9ecafbcf4d2a, 0xfb34002bfb304084, 0xf9faca72f93399fd, 0xf854dbe7f8411a37, 0xf7c2abbff7aec645, 0xf74c0021f734c418, 0xf6b81cc6f6663b8a, 0xf3a25373f33a463f, 0xf291368cf0cf1a37, 0xefda181defb9183c, 0xed19386bea0abfd7, 0xe90c13eae8dad6b0, 0xe8043ac1e767bcc7, 0xe6412fa6e5a89fd6, 0xe52f4ce9e5280fed, 0xe4ba927ce3d15008, 0xe2a9e611e2213a12, 0xe1d97481e1a4805d, 0xe1970a6ee15ab4f8, 0xe0c8014be05157a3, 0xdffce25edfef1ce2, 0xdfcc8371df408275, 0xdf173652deee106a, 0xded1a1fade55a563, 0xdd66f8a1dbd51b7f]]
def HTl8 : List ℕ := [fw [0xd02c5fa8cfb221f4, 0xcf7e5721cdee5511, 0xc994a17ec7ae15cf, 0xc335f211c32a1054, 0xc1f21025beac2d50, 0xbd76b73ebbd0c8b3, 0xbb2ab311a512f73a, 0xa2bc6f419ec95744, 0x99ebb35d93f29406, 0x8e9797608b2a029b, 0x879bcfa88709aa4f, 0x85f88d6880808f47, 0x7d7216b37acf13a3, 0x79a88682790ff6b2, 0x7896a3c5735673be, 0x6b2c62236718dc50, 0x66d1406d65e735c7, 0x64e54a4d646f9e15, 0x62be259e60743873, 0x60109a2d5bccaf86, 0x55af945c5213842c, 0x4282139541b03775, 0x3fa5333d3b3de79f, 0x3983697936ad3ba3, 0x330fcef832ea587e, 0x30b41c4c30a9cb31, 0x2f898f292eaec4a7, 0x2b591fa62aa04e2d, 0x27eb8ae1268e0f12, 0x2678222825775867, 0x254f45b30f1f8f03, 0x68eb4ce0223575f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffa7843af, 0xf7c2abbff4330d5f, 0xee6c32ade71186b2, 0xe043827fdc5f7e82, 0xdbd51b7fd788c638, 0xd609108fd30c8a14]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 3
  | 6 => 9
  | 7 => 7
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x9271af3
  | 5 => fw [0xdb220650, 0x75ee945b00c40239]
  | 6 => fw [0xeb05c192, 0xc9f9872fb2b038c5, 0x963e056677eb34df, 0x5ceca52041007b95, 0x1bdbc4c300149191]
  | 7 => fw [0xdbd51b7f, 0xb5a782519326b836, 0x6f6e6bb24b4aa500, 0x2a0f60670223575f]
  | 8 => 0xd30c8a140223575f
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x1724100, 0x262400004302001e, 0x2140004342002724, 0x1000431200592040, 0x5241006d302001, 0xb240003033100183, 0x2100103300006214]]
def PTl5 : List ℕ := [fw [0x78251002010000, 0x74250000725000db, 0x3310042210018125, 0x6825200051000, 0x5e250005625401b, 0x633000be33100083, 0x5100542500200250, 0x39235004e25000, 0xad34000452500043, 0x2500039252008621, 0x400a1330009b3310, 0x5024101b6350000, 0x5102006c35200112, 0x10000e2050083205, 0x1bf243006e33100, 0x5a25300633400056, 0x2530031301012f20, 0x1014835000553300, 0x462150109215004, 0x1225003a23500292, 0x2501012050062642, 0x18b301011735100, 0x4301001c215001a, 0x2150019215001821, 0x500c620100627410, 0x17d101000a331000, 0x8225000933000050, 0x34001b6340], fw [0xf25100cc30100, 0xd25000ca250010e, 0x101017f70100cc35, 0x1006e20501942050, 0x11321501be331003, 0x8250000120100043, 0x41004a22101cc250, 0x19c205010e10201, 0x2b25200083410040, 0x250002010300cb24, 0x10020b1401992250, 0x9b2500006250015, 0x72050023250010e2, 0x40003f2310005103, 0x830100eb25401, 0x5e205005025100ef, 0x250000a250000832, 0x10062104001b3130, 0x10e64001fc250014, 0x12040014201001e3, 0x5100bd2510056243, 0x11f2530005a1401, 0x5b25000817120107, 0x2050020104001625, 0x3923200f32540, 0x102205008b251003, 0x210014b20500872, 0x500005104009f204], fw [0x5f25, 0x2005a25200552510, 0x17d102000320100c, 0x8250006c34200492, 0x510004351011b254, 0x6c302000564200, 0x20742002a2500108, 0x250003f301010221, 0x50099205005d3050, 0x1020201df225006, 0x210301ba25000152, 0x5100952500010251]]
def PTl6 : List ℕ := [fw [0x2923600d821601, 0x44100006d206002e, 0x29340002834, 0x326000b31040, 0x7a100004a100016, 0x500004a64200182, 0x65002e1050023206, 0x1e614006774200, 0x711000078260001f, 0x216012b2540136b3, 0x10011262000e2650, 0x123265001b220010, 0xc2610123205000a2, 0x6401833200016215, 0x11d226001522600, 0x142210136101000d, 0x23600b9214001600, 0xa134100002640, 0xde20500ff352016, 0x6265001610500062, 0x26000520600fb352, 0x7b351000e26001, 0xb22500080000148, 0x36000c6205002e64, 0x20136731007b3010, 0x2c205004a250004, 0x9260004436100452, 0x3001552210026653], fw [0x426200a874100, 0x1216016f2540000, 0x2650008102007561, 0x5004225101152150, 0x422100fc341004, 0xf262006910500022, 0x6300a0206003c261, 0x4d226017c20601, 0x5c226015b254004b, 0x226018c750003f26, 0x10066204003d2630, 0x4a0000075101000, 0xf650007565301601, 0x412260075614, 0x34350003826401, 0x60e04003721601ac, 0x205003d340003923, 0x6006710000272600, 0x38330001d252002, 0xb262002a26300272, 0x6201142160032331, 0x31221002526400, 0x75752001e6150154, 0x2600160f0300be10, 0x4014b26000493510, 0x1162140024264002, 0x3216002226400a13, 0x61006961300ed205], fw [0x2610300c626000, 0x473510160e020032, 0x26500be100002e75, 0x8726400166150, 0x160f04008d226007, 0x5715002b26500282, 0x36000f712007f261, 0x25265002e10100, 0xb3653002d26200ec, 0x2600024265002226, 0x5007561300261020, 0xf1030028262019, 0x2160084340016a2, 0x1400a8642006d204, 0x160f01012320600, 0xbe61300a8a5000d4, 0x701000810301a020, 0x6007b341001e1020, 0x6f3600032250009, 0x6360001a22100c52, 0x6000c2360017220, 0x17c265017a25400, 0xa26500b3752005a, 0x351006026400a920, 0x6005f265005e2640, 0x6d226000f102017, 0x126001b4301006a2, 0x6000f250000c262], fw [0x23210005e26500, 0x80216005c265006b, 0x261001e100005331, 0xa25400592650, 0xed2600011260006, 0x626200c633100072, 0x6501892600063262, 0xb2264006223000, 0x5216002936000c3, 0x3310014320005326, 0x5005126200032650, 0x5b260007d206004, 0xf2650181206001e6, 0x1200002540075714, 0x58230015870100, 0xc232000b210017c, 0x20500ae206005b21, 0x60009220006b3600, 0x1e7130064360007, 0x165000102600026a, 0x100982610009210, 0xa8000004726000, 0x4626000442600042, 0x2600194330003b26, 0x2005425000912620, 0x3a265002ea50001, 0x6101003826500742, 0x60007b361008f265], fw [0x7d205009726200, 0x325000022010026, 0x701018925000ef26, 0x4002e10400bb6500, 0xed2650129100001, 0x7210009226200153, 0x5000382540089226, 0x88265000f10500, 0x36261003526100d4, 0x7410087265006765, 0x8b261001e1050, 0x711030042241006, 0x971200db264002c2, 0x650158a01002b252, 0xe633100b361301, 0xa0205007822600cd, 0x1050166250001610, 0x4002525400812620, 0x802600024254007, 0xe262007d26200222, 0x54002026100de206, 0xb361500cd25300, 0x4a65000081050028, 0x2320071102007426, 0x20049301011a2600, 0x7125000c626500d, 0x206006e23000cd6, 0x540160f020061265], fw [0xd425000ba10300, 0xcd25400bb1010072, 0x262005f250002922, 0xc92650016a150, 0xc32650067a50000, 0x7260006a21600a81, 0x2000870100cc260, 0x32260011a26500, 0xa8750007510000cd, 0xa43006125200a220, 0x6006025400392600, 0x1d315004a10400a, 0xc61300c223000b22, 0x65004635200af226, 0xbd220013670100, 0x42352010d2640044, 0x30100bb250005821, 0x600b310200a13010, 0xb7230000d302009, 0x7206005325400d46, 0x5000ac714004f252, 0xb0260004aa5000, 0xa8101009d265013f, 0x301011f301004026, 0x160e03001e7140, 0x722600007250003, 0xa250002c206000e2, 0x500757120044351], fw [0xcd100018810000, 0xfa102005821000d9, 0x321019630100d821, 0x5002610400063100, 0x160e01015420400e, 0xf26500f823000cd6, 0x5300f72600042261, 0x1f360009b22100, 0x66260001e104004b, 0x2060088250005426, 0xd410200ba1000, 0x6535000e6265001, 0xe613007a10500892, 0x6500a626100b3101, 0x7510500ea26000, 0x161030029330009f, 0x2410016b04019320, 0x5004aa14016d1000, 0xe7260000f104007, 0x5713013826400cd1, 0x1018ca5000e5260, 0x8322600e326000, 0xb5216008225400e1, 0x260007f260007aa0, 0x1009126000081040, 0x1e610007926000d, 0x4103006710400d62, 0x62016233000bb103], fw [0xb721500b120600, 0x2610000fc3010074, 0x205000f613012f26, 0x500b921600b37130, 0x1822640016742011, 0xb101003b260012a2, 0x610193206001d260, 0xba10500d021600, 0x1922000cd2430069, 0xa05001230100d4b3, 0x1009226000087520, 0x3d232004a10300c, 0x8361008135000ac1, 0x50010262000f100, 0x1a235001ac26000, 0x9b22000d4101015b, 0x36101672100008a0, 0x100a3352005b2140, 0x36210009f352002, 0x93500044341008b3, 0x6000b52150004261, 0xb2254001326000, 0xae21600e1301002a, 0x23200d4731007e26, 0xb310001052620, 0x9c216010e260002, 0x210002e10300ac1, 0x1e21000a1351], fw [0x11122101b0206, 0x137260016626001, 0x44103001e712014e, 0x265011a20501aa20, 0x60070221003e2600, 0x1e653003c26000f, 0x4254014b26200cd1, 0x400b36140199205, 0xf3265007a10400, 0x8101008d2060051, 0x260004934100b361, 0x20075104002e7410, 0xfa1000136102019, 0x9260009e20600f02, 0x1200342620026752, 0xe6254011e26000, 0x81000144102002f, 0x2210088260006910, 0x4000865300e02620, 0x1382650049361006, 0x710300dc2540067b, 0x14001e7520188701]]
def PTl7 : List ℕ := [fw [0x13100003426500, 0x136530033226000e, 0x2060003250003af3, 0x100126320002a600, 0x3f664002fa50004, 0x9e01000210600227, 0x40003af05003ae54, 0x49f50003a10000, 0x2ee0400043700035, 0x2040013752003ae4, 0x2000d65300352600, 0x22650005204001, 0x27310012a6500272, 0x40003ae530039664, 0x2d101001326000, 0x322650000106003a, 0x4050001271003121, 0x7000200000366600, 0x3a102002d612003, 0xa505000275000021, 0x500082600013715, 0x264002436000, 0x3af41000d752000d, 0xa160039101001ca0, 0x6002f26500032700, 0x3a4030000665003, 0x61030046270002ef, 0x42000d1000000000], fw [0x3d360002ef0300, 0xd71300121060044, 0x2650013261002b75, 0x1720600021010, 0x1020049650002, 0xef02001361400182, 0x7000122640001272, 0x36101001127600, 0x3af010001220000d, 0x1010012665000026, 0x5001c752003f2540, 0x2ef010036612001, 0x3101000d614000e2, 0x76000b3500012000, 0x46260003230400, 0x3c2650000101000c, 0x226000b272001210, 0x4000a276003af420, 0x3b2650000a54004, 0x4350000324000092, 0x27001b2060008272, 0x8205002da0600, 0x3a4040007206003a, 0xf030039254003826, 0x5003527000062260, 0x52750037276000, 0x4275000920700032, 0x75003a4010013712], fw [0x12a54000025400, 0x1e2710015207001d, 0x264000d216000c22, 0x7000b276001b2760, 0x46250000a272004, 0x9e04003aa05001d6, 0x2000d7140019275, 0xd102001d66500, 0x9221000d2600008, 0x2760049f42001420, 0x7002e100001d0000, 0x182720007207000, 0x62270005276000c2, 0x700042760010370, 0x3276000276000, 0x1d104002fa60001c, 0x1060048265000266, 0x50002a50000d7150, 0x495000047265001, 0x62760049e03002ef, 0x40030260000d660, 0x3e350000210200, 0x3af040046265002e, 0x5000000664000635, 0x243500039a030, 0x131060013615001, 0xc653000e27000007, 0x1002ee010015221], fw [0x5265002ef5000, 0x1722700042650003, 0x265002d206001366, 0x1002a27600292750, 0x92200013660000, 0x4340001420500126, 0x640000100002b665, 0x38330002827200, 0x443600041360002b, 0x27275000010, 0x500131030049f040, 0x227300026275003, 0xae02002527500221, 0x600242750008270, 0xd610003837000, 0x121020003230003f, 0xb030015227002ee5, 0x142270049e020, 0x2ee03000a206002, 0x2264003ae0400122, 0x6500131020022665, 0x11272000d10300, 0x223200021275001d, 0x1060019240001210, 0x1001021700012210, 0x22750002f760000, 0xd6130022104001f2, 0x76000f227000e272], fw [0x24276001d66400, 0x2ba50001c6160002, 0xa65003ae05000010, 0x30038340002f7500, 0x222650013a60001, 0x3b61001427600431, 0x2e502000d716, 0x22102000c20600, 0x1d102001c103001d, 0x1000036100001225, 0x400212760000a640, 0x302720022a54001, 0x12260024370000a2, 0x70001c613001f272, 0x10276001036000, 0x1b270001e272001d, 0x2650038360000f27, 0x6000e226002ba600, 0x1b272000c276001, 0xa227000534100192, 0x76001c102000b262, 0x33410049f0300, 0x44340000a226000a, 0x205002c106001da5, 0x4001827600172070, 0x9217002ee02000, 0x8262002b10600072, 0x76000d2100006276], fw [0xa65003027600, 0x12700022760002e, 0x1020022b20002ee5, 0x1003d27100212650, 0x2ef41001e270002, 0x276002d103001f2, 0x260001321002e403, 0x22100002f10100, 0x1d254000c204002c, 0x101001b226000433, 0x2fa65001a2760, 0x383500019265002, 0xb102002e101002ee, 0x31000d615002e250, 0x33270001371400, 0x1c210002d1020022, 0x7200035272002ef4, 0x3002b26500226640, 0x2ef530031207004, 0x9f01002a272002c1, 0x292760017276, 0x2da16002b10100, 0x210300012100033, 0x2060028276000326, 0x3a50000272760, 0x22101001c100002, 0xe650002627600006, 0x5400252760018260], fw [0x436600039265003, 0x82760000104001c6, 0x15002e404003d370, 0x30270002d21600, 0x3527600043600034, 0x276002b760001321, 0x2d71400026420, 0x2e4010036102003, 0xae03002a226003ae, 0x100292650044370, 0x2ef31001265400, 0x1361300272650043, 0x61500027410049f0, 0x2002626500252650, 0x242650013a61002, 0xee42003af02001a2, 0x60049e50002d100, 0x1b204001a20700, 0x322760049100000d, 0x1040042272000435, 0x2225400006020, 0x93210014206002, 0xf102002e50500443, 0x3000413700023220]]
def PTl8 : List ℕ := [fw [0x1010000e5000, 0x5040000f300000, 0x4020000265000010, 0xe200000e630, 0xa540000f40000, 0xf320000f5200005, 0x10000f650000f43, 0x106000026400, 0x66500000000000, 0x1040000e530000e2, 0x10000e410000f210, 0xe300000502000, 0xe320000e6400006, 0x3100005030000e61, 0xe520000f5400, 0x7300000a650000, 0xf500000f62000040, 0x10000f420000f630, 0x4050000f64000, 0xf61000065400001, 0x20000e510000506, 0xe620000f5300, 0xa640000f600000, 0xe400000f510000e6, 0x50000f4100004060, 0xe600000500000, 0xe100000f1000001, 0x50000e540000103], fw [0xf31000025, 0x4000040300004000, 0xf200000e43000, 0xe3100006640000e, 0x4200005050000404]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4087 (Sgen 4087 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_3 : span (Z 4) 3 12 = true := by decide +kernel
theorem j_4_0_15 : span (Z 4) 15 0 = true := @span_join (Z 4) 12 0 3 h_4_0_12 h_4_12_3
theorem z_4 : span (Z 4) 15 0 = true := j_4_0_15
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
theorem h_5_144_10 : span (Z 5) 10 144 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_58 : span (Z 5) 58 96 = true := @span_join (Z 5) 48 96 10 j_5_96_48 h_5_144_10
theorem j_5_0_154 : span (Z 5) 154 0 = true := @span_join (Z 5) 96 0 58 j_5_0_96 j_5_96_58
theorem z_5 : span (Z 5) 154 0 = true := j_5_0_154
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
theorem h_6_552_10 : span (Z 6) 10 552 = true := by decide +kernel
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
theorem j_6_528_34 : span (Z 6) 34 528 = true := @span_join (Z 6) 24 528 10 j_6_528_24 h_6_552_10
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_82 : span (Z 6) 82 480 = true := @span_join (Z 6) 48 480 34 j_6_480_48 j_6_528_34
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_178 : span (Z 6) 178 384 = true := @span_join (Z 6) 96 384 82 j_6_384_96 j_6_480_82
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_562 : span (Z 6) 562 0 = true := @span_join (Z 6) 384 0 178 j_6_0_384 j_6_384_178
theorem z_6 : span (Z 6) 562 0 = true := j_6_0_562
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
theorem h_7_432_7 : span (Z 7) 7 432 = true := by decide +kernel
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_55 : span (Z 7) 55 384 = true := @span_join (Z 7) 48 384 7 j_7_384_48 h_7_432_7
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_439 : span (Z 7) 439 0 = true := @span_join (Z 7) 384 0 55 j_7_0_384 j_7_384_55
theorem z_7 : span (Z 7) 439 0 = true := j_7_0_439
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
theorem h_8_60_12 : span (Z 8) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_72_3 : span (Z 8) 3 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_27 : span (Z 8) 27 48 = true := @span_join (Z 8) 24 48 3 j_8_48_24 h_8_72_3
theorem j_8_0_75 : span (Z 8) 75 0 = true := @span_join (Z 8) 48 0 27 j_8_0_48 j_8_48_27
theorem z_8 : span (Z 8) 75 0 = true := j_8_0_75
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4087 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94819__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94819__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706306426990892406434827938139935575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706306426990892406434827938139935575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94819__k10.upper, PEqualNP.Outside.V_meta_94819__k10.lower⟩
