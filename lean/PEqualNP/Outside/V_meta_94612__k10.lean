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
namespace PEqualNP.Outside.V_meta_94612__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1555155715551557) 64) 0x1555155715571557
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 114, 116, 118, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x100020004, 0x404000800100020, 0x2020004000800101, 0x100020004000808, 0x800100020004040, 0x4000800100020202, 0x4000800101010, 0x20004000808080, 0x100020004040400, 0x800100020202000, 0x4000800101010002, 0x4000808080010, 0x20004040400080, 0x100020202000400, 0x800101010002000, 0x4000808080010002, 0x4040400080010, 0x20202000400080, 0x101010002000400, 0x808080010002000, 0x4040400080010002, 0x202000400080010, 0x1010002000400080, 0x8080010002000404, 0x400080010002020, 0x2000400080010101, 0x2000400080808, 0x10002000404040, 0x80010002020200, 0x400080010101000, 0x2000400080808001, 0x2000404040008, 0x10002020200040, 0x80010101000200, 0x400080808001000, 0x2000404040008001, 0x2020200040008, 0x10101000200040, 0x80808001000200, 0x404040008001000, 0x2020200040008001, 0x101000200040008, 0x808001000200040, 0x4040008001000202, 0x200040008001010, 0x1000200040008080, 0x8001000200040404, 0x8001000202020, 0x40008001010100, 0x200040008080800, 0x1000200040404000, 0x8001000202020004, 0x8001010100020, 0x40008080800100, 0x200040404000800, 0x1000202020004000, 0x8001010100020004, 0x8080800100020, 0x40404000800100, 0x202020004000800, 0x1010100020004000, 0x8080800100020004, 0x404000800100020, 0x2020004000800101, 0x17fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x7ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x7ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x152a2a5454a8, 0xa8a8a95152a2a545, 0x45454a8a95152a2a, 0x2a2a5454a8a95151, 0x5152a2a5454a8a8a, 0x8a95152a2a545454, 0x54a8a95152a2a2a2, 0xa5454a8a95151515, 0x2a2a5454a8a8a8a9, 0x5152a2a54545454a, 0x8a95152a2a2a2a54, 0x54a8a951515152a2, 0xa5454a8a8a8a9515, 0x2a2a54545454a8a9, 0x5152a2a2a2a5454a, 0x8a951515152a2a54, 0x54a8a8a8a95152a2, 0xa54545454a8a9515, 0x2a2a2a2a5454a8a9, 0x51515152a2a5454a, 0x8a8a8a95152a2a54, 0x545454a8a95152a2, 0xa2a2a5454a8a9515, 0x15152a2a5454a8a8, 0xa8a95152a2a54545, 0x454a8a95152a2a2a, 0x2a5454a8a9515151, 0x52a2a5454a8a8a8a, 0x95152a2a54545454, 0xa8a95152a2a2a2a5, 0x454a8a951515152a, 0x2a5454a8a8a8a951, 0x52a2a54545454a8a, 0x95152a2a2a2a5454, 0xa8a951515152a2a5, 0x454a8a8a8a95152a, 0x2a54545454a8a951, 0x52a2a2a2a5454a8a, 0x951515152a2a5454, 0xa8a8a8a95152a2a5, 0x4545454a8a95152a, 0x2a2a2a5454a8a951, 0x515152a2a5454a8a, 0x8a8a95152a2a5454, 0x5454a8a95152a2a2, 0xa2a5454a8a951515, 0x152a2a5454a8a8a8, 0xa95152a2a5454545, 0x4a8a95152a2a2a2a, 0x5454a8a951515152, 0xa2a5454a8a8a8a95, 0x152a2a54545454a8, 0xa95152a2a2a2a545, 0x4a8a951515152a2a, 0x5454a8a8a8a95152, 0xa2a54545454a8a95, 0x152a2a2a2a5454a8, 0xa951515152a2a545, 0x4a8a8a8a95152a2a, 0x54545454a8a95152, 0xa2a2a2a5454a8a95, 0x1515152a2a5454a8, 0xa8a8a95152a2a545, 0x45454a8a95152a2a, 0x2a7fffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0xfffffffffffffff8, 0x3f, 0xfffffffffffffe00, 0xfff, 0xffffffffffff8000, 0x3ffff, 0xffffffffffffffff, 0xffffffffff000000, 0x7ffffff, 0xffffffffc0000000, 0x1ffffffff, 0xfffffff000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x7ffffffffffff, 0xffc0000000000000, 0x1ffffffffffffff, 0xf000000000000000, 0x7ffffffffffffffc, 0x1f, 0xffffffffffffffff, 0xfffffffffffff800, 0x3fff, 0xfffffffffffe0000, 0xfffff, 0xffffffffff800000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x3fffffffff, 0xfffffe0000000000, 0xfffffffffff, 0xffff800000000000, 0x3ffffffffffff, 0xffe0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xc000000000000001, 0xfffffffffffffff0, 0x7f, 0xfffffffffffffc00, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x1ffffff, 0xfffffffff0000000, 0x7fffffff, 0xfffffffc00000000, 0x1fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x1ffffffffffff, 0xfff0000000000000, 0x7fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff], fw [0x264c4c989931, 0x3131326264c4c989, 0x8989931326264c4c, 0x4c4c989931326262, 0x6264c4c989931313, 0x1326264c4c989898, 0x9931326264c4c4c4, 0xc989931326262626, 0x4c4c989931313132, 0x6264c4c989898993, 0x1326264c4c4c4c98, 0x99313262626264c4, 0xc989931313132626, 0x4c4c989898993132, 0x6264c4c4c4c98993, 0x13262626264c4c98, 0x99313131326264c4, 0xc989898993132626, 0x4c4c4c4c98993132, 0x62626264c4c98993, 0x13131326264c4c98, 0x98989931326264c4, 0xc4c4c98993132626, 0x26264c4c98993131, 0x31326264c4c98989, 0x89931326264c4c4c, 0x4c98993132626262, 0x64c4c98993131313, 0x26264c4c98989899, 0x31326264c4c4c4c9, 0x899313262626264c, 0x4c98993131313262, 0x64c4c98989899313, 0x26264c4c4c4c9899, 0x313262626264c4c9, 0x899313131326264c, 0x4c98989899313262, 0x64c4c4c4c9899313, 0x262626264c4c9899, 0x313131326264c4c9, 0x898989931326264c, 0x4c4c4c9899313262, 0x626264c4c9899313, 0x131326264c4c9898, 0x989931326264c4c4, 0xc4c9899313262626, 0x264c4c9899313131, 0x326264c4c9898989, 0x931326264c4c4c4c, 0x9899313262626264, 0xc4c9899313131326, 0x264c4c9898989931, 0x326264c4c4c4c989, 0x9313262626264c4c, 0x9899313131326264, 0xc4c9898989931326, 0x264c4c4c4c989931, 0x3262626264c4c989, 0x9313131326264c4c, 0x9898989931326264, 0xc4c4c4c989931326, 0x2626264c4c989931, 0x3131326264c4c989, 0x8989931326264c4c, 0x4c7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x3f, 0xffffffffffffffff, 0xfffffffffffff000, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x0, 0x1ffffffffffffff, 0xffffffffffffffff, 0x8000000000000000, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0xfffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0, 0x7f, 0xffffffffffffffff, 0xffffffffffffe000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xffffffe000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x0, 0x7fffffffffffff, 0xffffffffffffffff, 0xe000000000000000], fw [0x387070e0e1c1, 0xc1c1c38387070e0e, 0xe0e1c1c38387070, 0x7070e0e1c1c38383, 0x8387070e0e1c1c1c, 0x1c38387070e0e0e0, 0xe1c1c38387070707, 0xe0e1c1c38383838, 0x7070e0e1c1c1c1c3, 0x8387070e0e0e0e1c, 0x1c383870707070e0, 0xe1c1c38383838707, 0xe0e1c1c1c1c3838, 0x7070e0e0e0e1c1c3, 0x83870707070e0e1c, 0x1c383838387070e0, 0xe1c1c1c1c3838707, 0xe0e0e0e1c1c3838, 0x70707070e0e1c1c3, 0x83838387070e0e1c, 0x1c1c1c38387070e0, 0xe0e0e1c1c3838707, 0x7070e0e1c1c3838, 0x38387070e0e1c1c1, 0xc1c38387070e0e0e, 0xe1c1c3838707070, 0x70e0e1c1c3838383, 0x87070e0e1c1c1c1c, 0x38387070e0e0e0e1, 0xc1c383870707070e, 0xe1c1c3838383870, 0x70e0e1c1c1c1c383, 0x87070e0e0e0e1c1c, 0x383870707070e0e1, 0xc1c383838387070e, 0xe1c1c1c1c383870, 0x70e0e0e0e1c1c383, 0x870707070e0e1c1c, 0x383838387070e0e1, 0xc1c1c1c38387070e, 0xe0e0e1c1c383870, 0x707070e0e1c1c383, 0x838387070e0e1c1c, 0x1c1c38387070e0e0, 0xe0e1c1c383870707, 0x70e0e1c1c383838, 0x387070e0e1c1c1c1, 0xc38387070e0e0e0e, 0x1c1c383870707070, 0xe0e1c1c383838387, 0x70e0e1c1c1c1c38, 0x387070e0e0e0e1c1, 0xc383870707070e0e, 0x1c1c383838387070, 0xe0e1c1c1c1c38387, 0x70e0e0e0e1c1c38, 0x3870707070e0e1c1, 0xc383838387070e0e, 0x1c1c1c1c38387070, 0xe0e0e0e1c1c38387, 0x707070e0e1c1c38, 0x3838387070e0e1c1, 0xc1c1c38387070e0e, 0xe0e1c1c38387070, 0x707fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x0, 0x0, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x0, 0x0], fw [0x3f807f00fe01, 0xfe01fc03f807f00f, 0xf00fe01fc03f807f, 0x807f00fe01fc03fc, 0x3f807f00fe01fe0, 0x1fc03f807f00ff00, 0xfe01fc03f807f807, 0xf00fe01fc03fc03f, 0x807f00fe01fe01fc, 0x3f807f00ff00fe0, 0x1fc03f807f807f00, 0xfe01fc03fc03f807, 0xf00fe01fe01fc03f, 0x807f00ff00fe01fc, 0x3f807f807f00fe0, 0x1fc03fc03f807f00, 0xfe01fe01fc03f807, 0xf00ff00fe01fc03f, 0x807f807f00fe01fc, 0x3fc03f807f00fe0, 0x1fe01fc03f807f00, 0xff00fe01fc03f807, 0xf807f00fe01fc03f, 0xc03f807f00fe01fe, 0x1fc03f807f00ff0, 0xfe01fc03f807f80, 0x7f00fe01fc03fc03, 0xf807f00fe01fe01f, 0xc03f807f00ff00fe, 0x1fc03f807f807f0, 0xfe01fc03fc03f80, 0x7f00fe01fe01fc03, 0xf807f00ff00fe01f, 0xc03f807f807f00fe, 0x1fc03fc03f807f0, 0xfe01fe01fc03f80, 0x7f00ff00fe01fc03, 0xf807f807f00fe01f, 0xc03fc03f807f00fe, 0x1fe01fc03f807f0, 0xff00fe01fc03f80, 0x7f807f00fe01fc03, 0xfc03f807f00fe01f, 0xe01fc03f807f00ff, 0xfe01fc03f807f8, 0x7f00fe01fc03fc0, 0x3f807f00fe01fe01, 0xfc03f807f00ff00f, 0xe01fc03f807f807f, 0xfe01fc03fc03f8, 0x7f00fe01fe01fc0, 0x3f807f00ff00fe01, 0xfc03f807f807f00f, 0xe01fc03fc03f807f, 0xfe01fe01fc03f8, 0x7f00ff00fe01fc0, 0x3f807f807f00fe01, 0xfc03fc03f807f00f, 0xe01fe01fc03f807f, 0xff00fe01fc03f8, 0x7f807f00fe01fc0, 0x3fc03f807f00fe01, 0xfe01fc03f807f00f, 0xf00fe01fc03f807f, 0x807fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff8000fffe, 0x1fffc0007fff0, 0xfffe0003fff80, 0x7fff0001fffc00, 0x3fff8000fffe000, 0x1fffc0007fff0000, 0xfffe0003fff80007, 0xfff0001fffc0003f, 0xff8000fffe0001ff, 0xfc0007fff0000fff, 0xe0003fff80007fff, 0x1fffc0003fff8, 0xfffe0001fffc0, 0x7fff0000fffe00, 0x3fff80007fff000, 0x1fffc0003fff8000, 0xfffe0001fffc0007, 0xfff0000fffe0003f, 0xff80007fff0001ff, 0xfc0003fff8000fff, 0xe0001fffc0007fff, 0xfffe0003fff8, 0x7fff0001fffc0, 0x3fff8000fffe00, 0x1fffc0007fff000, 0xfffe0003fff8000, 0x7fff0001fffc0003, 0xfff8000fffe0001f, 0xffc0007fff0000ff, 0xfe0003fff80007ff, 0xf0001fffc0003fff, 0x8000fffe0001fffc, 0x7fff0000fffe0, 0x3fff80007fff00, 0x1fffc0003fff800, 0xfffe0001fffc000, 0x7fff0000fffe0003, 0xfff80007fff0001f, 0xffc0003fff8000ff, 0xfe0001fffc0007ff, 0xf0000fffe0003fff, 0x80007fff0001fffc, 0x3fff8000fffe0, 0x1fffc0007fff00, 0xfffe0003fff800, 0x7fff0001fffc000, 0x3fff8000fffe0001, 0xfffc0007fff0000f, 0xffe0003fff80007f, 0xff0001fffc0003ff, 0xf8000fffe0001fff, 0xc0007fff0000fffe, 0x3fff80007fff0, 0x1fffc0003fff80, 0xfffe0001fffc00, 0x7fff0000fffe000, 0x3fff80007fff0001, 0xfffc0003fff8000f, 0xffe0001fffc0007f, 0xff0000fffe0003ff, 0xf80007fff0001fff, 0xc0003fff8000fffe, 0x1fffc0007fff0, 0xfffe0003fff80, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7ffffffe000000, 0x3fffffff0000000, 0x1fffffff80000000, 0xfffffffc00000007, 0xffffffe00000003f, 0xffffff00000001ff, 0xfffff80000000fff, 0xffffc00000007fff, 0xfffe00000003ffff, 0xfff00000001fffff, 0xff80000000ffffff, 0xfc00000007ffffff, 0xe00000003fffffff, 0x1fffffff8, 0xfffffffc0, 0x7ffffffe00, 0x3fffffff000, 0x1fffffff8000, 0xfffffffc0000, 0x7ffffffe00000, 0x3fffffff000000, 0x1fffffff8000000, 0xfffffffc0000000, 0x7ffffffe00000003, 0xfffffff00000001f, 0xffffff80000000ff, 0xfffffc00000007ff, 0xffffe00000003fff, 0xffff00000001ffff, 0xfff80000000fffff, 0xffc00000007fffff, 0xfe00000003ffffff, 0xf00000001fffffff, 0x80000000fffffffc, 0x7ffffffe0, 0x3fffffff00, 0x1fffffff800, 0xfffffffc000, 0x7ffffffe0000, 0x3fffffff00000, 0x1fffffff800000, 0xfffffffc000000, 0x7ffffffe0000000, 0x3fffffff00000001, 0xfffffff80000000f, 0xffffffc00000007f, 0xfffffe00000003ff, 0xfffff00000001fff, 0xffff80000000ffff, 0xfffc00000007ffff, 0xffe00000003fffff, 0xff00000001ffffff, 0xf80000000fffffff, 0xc00000007ffffffe, 0x3fffffff0, 0x1fffffff80, 0xfffffffc00, 0x7ffffffe000, 0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 63
  | 5 => 287
  | 6 => 534
  | 7 => 522
  | 8 => 81
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xfffffffff9fe4a72, 0xf983563cf5541107, 0xef1789aeed0d7bd2, 0xea582cfbe922c0b4, 0xe8b8e1a6dee175c8, 0xdcf8f254dc5cf091, 0xd7c54ce7d6fd7603, 0xd6341266d0da7e79, 0xcb175288c7273cce, 0xbfa9df66ba93ba48, 0xb96eb1e3b908e74c, 0xb1850c20a8ff50ea, 0xa51af9b49e495daf, 0x9c9f2b91990532b8, 0x93f6480091568d0c, 0x8be59b1c89dd6ef8, 0x89788d2f82be7668, 0x810c75ed78bba601, 0x6c9c3eeb6be8e041, 0x6536b20a6467db64, 0x6425968e63cab6c1, 0x636b8eb258baae35, 0x543bc44c4d92453d, 0x48e49a0346734cad, 0x43e57eb93af50538, 0x37d9f549368542b8, 0x364974322f5eae71, 0x2e20b26f29ae44d1, 0x21201d2420b2a95f, 0x1e8b497d1a564c99, 0x126162af07e6f120, 0x4b6616904740b48]]
def HTl5 : List ℕ := [fw [0x3628732f35bfa431, 0x34d65888345131f3, 0x3398ccf9336b9430, 0x32902fec32234814, 0x307ea9ba2fc22153, 0x2f4042832f012a61, 0x2ed2d43e2ebd2667, 0x2dadcbd92d981e02, 0x2d9492c62c17b3d2, 0x2b48e3072af2ab6d, 0x2a23daa229c44389, 0x2607c9202488b693, 0x238ca57320b935b5, 0x208655ea204a0f2b, 0x1f8768771e23d63b, 0x1d1432301cde8cdd, 0x1cd16a231c5b494d, 0x1c4f37f11c07d8e7, 0x1b68dee119f63cea, 0x19beb77419000039, 0x18f198601899af0f, 0x179bc16a172f113e, 0x1636546a161fb45e, 0x1242b40010ec0266, 0x105c65fb0ce67db2, 0xb5420af0acd1fd8, 0x98f6d2f09707055, 0x8a54d6d08133a69, 0x66b561c0603cbcb, 0x44f79fa032a7195, 0x3157f2c015154e3, 0xd3b3dd00aa4d9a], fw [0x7c4343d479626f76, 0x78fc3ae678ea5b48, 0x73e6ef827369d892, 0x7349daad7277b397, 0x725909df723aca33, 0x701d56b56ff68d87, 0x6ff29a266cefd00d, 0x6bc7df3e6a52ed4c, 0x69f3bd756633b9aa, 0x65f854e8650eb145, 0x63e05c7f63201925, 0x61ae98db6028ae0a, 0x5e91c83b5e42d94c, 0x5e29bd575dd742ee, 0x5d5697b15d381b83, 0x5c1476075b9d08fe, 0x594f728e577d33c7, 0x572bb79056d82eed, 0x56582b6256175c70, 0x55f69ebc551a4fa3, 0x547be4c453b39afa, 0x528e92955253b3e8, 0x501586474f610bed, 0x4e3950d94da49c95, 0x4b3c8ff94b26e222, 0x495e35bb48816f8d, 0x47b29ec24799083e, 0x445e642441d91d91, 0x419fb0c03edec18f, 0x3ec027773ebdc5be, 0x3e49caf43e417088, 0x3aa5d2f536c76a9a], fw [0xb43453ddb3298bae, 0xb3178116b270e09c, 0xb14a94c8b112b9db, 0xb0d70b27af414570, 0xaec2dd52ae239b11, 0xad008c08ab462e87, 0xaa212622aa09b9c2, 0xa9d5662aa9112f6c, 0xa88153c3a81308f9, 0xa4b8e2b3a3a0b9c6, 0xa265e73fa23b8b92, 0xa0993a429fb24038, 0x9f7c36a09eefd8e3, 0x9d7ac9859be509c2, 0x9b0e41f69a895c99, 0x999f965198144bd7, 0x97b817ab95c24455, 0x95a830cc94b81eb9, 0x946d4f6c93484707, 0x92e70ce691ed9937, 0x91e230cd91711d6c, 0x90707e9f906c424e, 0x903a4bf18e14b2f6, 0x8c31f31f8c27c2fe, 0x8c1c45488b53c3c5, 0x8a0feba389bc6df5, 0x8976d2b388a801e8, 0x884f26f8872a1e93, 0x870bfad585b3f402, 0x84f57f09829d7565, 0x81bc208f7f6fd5ad, 0x7de136497d40c878], fw [0xe6d410bae69c46c8, 0xe5ae45d9e469f81d, 0xe44091dae31b8975, 0xe28834c5e17fa2a9, 0xe179c7e6e05a9a44, 0xe00d7381dfb0400e, 0xdeb110fade8f7836, 0xdc85f293dc16a7a8, 0xdb231f07db17985e, 0xdadf8269daa5148b, 0xd96fd1eed8c95449, 0xd8a6f555d891477e, 0xd8383c18d7fa578f, 0xd7a44be4d6fd7603, 0xd5ebd4e9d5c85f19, 0xd5b5b3c4d5ad81df, 0xd51d041ed4034166, 0xd3c4612fd39b14fc, 0xd282a67bd0a64536, 0xd09b53f2cf285e2a, 0xcd2e032accd00990, 0xcca3b493c97ef25d, 0xc7afea42c4f6624d, 0xc441c752c392d88b, 0xc2b9f64dc1cedd80, 0xc1bbb157c14f80a6, 0xc0bab24bc05a75f6, 0xbca300c5bb98cf01, 0xbb3a9029b908e74c, 0xb8c25691b8450e29, 0xb5aca662b59f74c6, 0xb4dc52a8b4399a88], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffead16ca, 0xfe5aa935fe06db12, 0xfde95e64fdcfa691, 0xfd87bc11fd0d3eb7, 0xfc8e3227f9cc98aa, 0xf8a79045f64e88e2, 0xf6473165f5e15ab2, 0xf59aa95ef5541107, 0xf5331004f2753717, 0xf1cc6e4df13fb153, 0xf05454edef1d984f, 0xeeec4eb9ee8fe2a9, 0xed53006ded4596f8, 0xecf0df15ebe80b65, 0xeb519cefeb41a84a, 0xe9974834e96ca141]]
def HTl6 : List ℕ := [fw [0x232f58a821d549ec, 0x2191427420b935b5, 0x1fe5af771f857322, 0x1e1b16371cf60dd2, 0x1caf2d061c1ed371, 0x1b5e77d619e3f102, 0x19c7b19e18cc7b1e, 0x183cba40174fda1b, 0x16fdcce316d497ba, 0x167cfdcc1636546a, 0x157bcb0f1480396c, 0x1477b90213e9db3d, 0x13b8c64d1336b3f6, 0x133625e4130e8089, 0x1293bde812723bfe, 0x1260ba0f125437e0, 0x11c34d3711399d1e, 0x1132f3a20f158c63, 0xe8f93940d8e398a, 0xd87e1b60d01ac30, 0xcc57caf0b5ac96f, 0xa8048690a1635a8, 0x9e5c776096b04d5, 0x8ce583108c0bf11, 0x889600706c59ced, 0x6b06352068247a7, 0x61b572905ff93b8, 0x5a0948804f80926, 0x4ab5c440495ae6d, 0x411987f03cfe972, 0x1f03bd801621d48, 0x1216b0d00aa4d9a], fw [0x3cd2c8b23c0c41b0, 0x3a84d1f239eda2fb, 0x39e488af39d205c2, 0x3965d15638b5ed9d, 0x384ba25b37e6018c, 0x379d15ed36f88cc4, 0x36efa336367b3d36, 0x3628732f35eae3a1, 0x350b202834be909e, 0x34abe50a34998fec, 0x3483e21533fbfde4, 0x339f8e183351b820, 0x32d6f57f3257998a, 0x31de6f80318a32fc, 0x310f9eb5306db399, 0x3049104d30228208, 0x3002ecab2f68fadd, 0x2f49f8882f48ab34, 0x2f22aac32dc8c110, 0x2d8a7f2e2d6d7807, 0x2d55bbcd2c31da77, 0x2ba766f82b5aa3cf, 0x2af3c7b22a7152f1, 0x2a636e1d29d61281, 0x298c230029480d0a, 0x28d3407d288bc2de, 0x27a9c0be26f9c8f5, 0x264f8331262629d9, 0x261f17e02608d450, 0x25d4c09025c788b4, 0x25a0366724e1eb91, 0x23f8d3c5238f4d93], fw [0x5d9036865d43ef75, 0x5d360e135b881653, 0x5a60ca3d5984548b, 0x597a56a85777daa5, 0x5771427156618b5e, 0x564e1cac5594c67b, 0x5514f6155429c807, 0x53c901485352d15d, 0x53476cb952cbdf8f, 0x5138112a50c7a365, 0x5065b99f501308c5, 0x4fc5f2bc4fa25908, 0x4f1c8b944e584cad, 0x4e48f5d34dbadfd5, 0x4d8602a74d6da0dd, 0x4d48c8b74cd76f54, 0x4cd2d98b4c001b3d, 0x4bd4c0664bbe8589, 0x4b75ab8f4b3c8ff9, 0x4b26e2224b0d1f01, 0x4afd0ad54add2829, 0x498aca9d48e472bd, 0x4884d26948816f8d, 0x481cbedc47b29ec2, 0x47a7994046e21295, 0x46d2cc9645fc0f83, 0x45ed6c4c44acf4e2, 0x443d6321436384b0, 0x433b2052421c675d, 0x41f511c73f7b608f, 0x3ec9e1b13d3907e6, 0x3d1cc3653d0d94d8], fw [0x7a8e2018799fc9ce, 0x78443247766f17e7, 0x757aec5b743ce6b9, 0x73e6ef8273dccb11, 0x7336d35672db0bea, 0x7269d17d7211820c, 0x71b603857117e52e, 0x70e1957d7036af02, 0x702d9b8e701d56b5, 0x6f109b9d6da1cce5, 0x6d7bb8ff6d2df8b0, 0x6cd1733b6c56b09a, 0x6bfa75586bee8b4c, 0x6b86474f6b44a6d7, 0x6b21b08c6aebd908, 0x6a45d77269995388, 0x68dff935688c98f3, 0x6853823367feddfa, 0x67ef2c1b67e2532f, 0x67a9d0ca6767908e, 0x6753c6bc6744e657, 0x66ca23b6660af79e, 0x65416b4764a6260a, 0x649725836424bbce, 0x641c62e26350b978, 0x633d83d862cefc9f, 0x62b94ec8629b3967, 0x61752bb05f4cb088, 0x5f450b685ebeaa4a, 0x5eb53eeb5e87fc15, 0x5e2fa3f05e27aefe, 0x5e0af9275da7f5d8], fw [0x9357b1c892809c99, 0x92382094919b7e44, 0x915b1cc5911e410e, 0x9113182f90c59776, 0x908e51e29078a40b, 0x90012ed78fe0ad70, 0x8f44c7a58eea4cdc, 0x8ebcea358e15e2a6, 0x8dd331768dccd27a, 0x8d0460ab8ca71c1a, 0x8c8672ae8c5683d2, 0x8c4077408b8213b5, 0x8b795c288a5b9645, 0x8a485fa98a3c610b, 0x89e574ba89b1ddcf, 0x8917176088dcabcd, 0x889cfc66882becfa, 0x87c3c39987afc35b, 0x879355a8878aaee1, 0x87829d1184f654ae, 0x8458e7d683ab5243, 0x829d756581ab2702, 0x812dd8d5811fa696, 0x811eb68d811dabcd, 0x80c918427ffa9e31, 0x7f64197b7f53feee, 0x7f4e8aef7f42cfa6, 0x7d5536497ce0d890, 0x7c39bdb27c03c4fd, 0x7bc5076d7b7a3518, 0x7b1efaa67b00bac0, 0x7ac27ca97aa401d4], fw [0xb10cea35b0ecefab, 0xb0d70b27b0a85656, 0xb0a084b3b099be04, 0xaf949e18af349ce3, 0xaea1dc4fae97300b, 0xae0539ffad82172b, 0xac8b20feabe96f37, 0xabd032c6aaea6724, 0xaa8b9740aa2dad54, 0xa982f18aa970ebc4, 0xa910d7d5a8f02e69, 0xa86e605ea7f207f6, 0xa7163d70a6f05d59, 0xa6837dffa63528b7, 0xa55d42dba50e351c, 0xa4d269eda4b8e2b3, 0xa449c0daa2e65b0b, 0xa1ea9ec8a16e3f48, 0xa084288f9fc85c27, 0x9e8add2d9e644555, 0x9d8962519cdd3d21, 0x9cd92a219c46fc94, 0x9c2aec789c1f98b6, 0x9c1f11ed9a59f0e5, 0x9a340b1a9a31353a, 0x9a2fe20b99d910f5, 0x99c0fdcc999f8876, 0x98915c1d981527cd, 0x97eaadc597b8dcd8, 0x96b7c86b968a29a1, 0x95cfd52d95a74368, 0x95515e0a94153a92], fw [0xd072bba2d03d9077, 0xd03a2acbcfc75c8c, 0xcfa520b0cd8c69f7, 0xcd64c844ccceedc8, 0xcb9bf0a0cb59320e, 0xcadad7e0ca2ddce8, 0xc9ab91cfc9a237af, 0xc9429359c918ef27, 0xc8f54c57c86977cd, 0xc8488c8cc8428c50, 0xc7ef374ec7afea42, 0xc72caf8dc7003d9b, 0xc66934adc5ebb7d4, 0xc57707ffc472534f, 0xc461208cc45a0892, 0xc45508fcc2a08a28, 0xc226543cc1e1cb6a, 0xc17c0e78c1014bd7, 0xc0897e86bee7bf11, 0xbe8b9fb7bd8ce764, 0xbc4b4f59bc34ca18, 0xbc145dccba9d2e18, 0xba91d89dba1919e0, 0xb938b16bb826a499, 0xb789b32ab769cd16, 0xb7582aafb6130cc4, 0xb56f189eb4b7c5fc, 0xb4767bbfb4642e51, 0xb43f5d2db423bcef, 0xb3d3d4bcb3b9e88d, 0xb33f25ecb3298ef8, 0xb2d04838b2aecc57], fw [0xf3d70161f2fc545c, 0xf17717f9f0fcb50d, 0xf05bc0efef973f75, 0xef92c7dfef36b88a, 0xeebe9517ee5eddb1, 0xee168ca9ed6c46e5, 0xed023424ecf18444, 0xec9150a2ec20139f, 0xec1f172feace96e1, 0xeabd311feaa3a7d3, 0xea0aa49cea074d88, 0xea063afbe9e2ef47, 0xe92ab4c0e870cf93, 0xe854570de7d8af7d, 0xe7587a27e7465e57, 0xe67b7a86e644c07e, 0xe5cc53c0e40b525b, 0xe191b126e0cc4dcb, 0xdf1c324fdef04c4c, 0xde900ff7de7ec577, 0xddf4992bddd01efb, 0xdbd104a3db8579ba, 0xdb588c98da41d4b0, 0xda3dd4e6da2801fb, 0xd8c95449d7a44be4, 0xd71de0ddd635dc3a, 0xd5ea48e0d5c6b7af, 0xd544d847d522cf60, 0xd4906054d3e24063, 0xd38b04bfd2f5fbdc, 0xd275ed4ed0d797a3, 0xd0cdea0cd080105c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdba2f6ff935458, 0xfdfb87e6fde95e64, 0xfde5da0ffd6aefe6, 0xfc80e52afb0c3241, 0xfa7bd8acf9f6ca50, 0xf9d1beb8f8d1ac8d, 0xf8c5ad59f8ab6c95, 0xf7f46941f6895947, 0xf65b1718f628cd10, 0xf6032999f58e0095, 0xf5655eb1f5331004]]
def HTl7 : List ℕ := [fw [0x2212b50f2035c5d0, 0x1f60b4a51ecb377b, 0x1df7d1381da95ec4, 0x1d2de32e1c839d6a, 0x1c08dac91b953cf0, 0x1a0f307219cc654c, 0x19831ea0191496c1, 0x185e519417dc067b, 0x17d2ac5b174963d3, 0x16a83d3c168db4a2, 0x161fabfa158f5265, 0x14a1e6871404f1bc, 0x12857da81221e940, 0x11ea94ae10b0ad69, 0x10762e981015a09b, 0x100667a50fdc113a, 0xfac83240f8ba504, 0xe87baee0e27ea83, 0xdfba91c0dfac67a, 0xd7da4bf0d47f159, 0xd1b135d0d1833bd, 0xd02e21e0cc57caf, 0xbc6a1ed0b26f553, 0xb20c7b80abd6f21, 0xa8048690a444d89, 0x9d485ea098eb450, 0x91a710308bf6402, 0x6463b9f0555f092, 0x3ffd18e03dd4e94, 0x2c83c7a028c9964, 0xb33635006715a5, 0x432042001d6943], fw [0x3f8963973f22ed95, 0x3e654f733e6520f9, 0x3e4339f13dc7b421, 0x3da602853cc2e809, 0x3c5ef8be3c33b804, 0x3bc0ca183b3cf215, 0x3b19f34d3af6df4d, 0x3acb21213ac1c54e, 0x3a84d1f23a4c9989, 0x39d1d6e839979ee9, 0x389c4cb4386632b8, 0x3838b89a375b296c, 0x37412a53364aad22, 0x36346f4736174259, 0x355dd736348dc6f1, 0x33fcc86c3353cf90, 0x332e3ccb324362a2, 0x322b2c6330228208, 0x2f2ffdcc2d20c0f8, 0x2d1a69242cc084a3, 0x2c9417922bdb1670, 0x2afd995a2ae1b256, 0x2a91a63e29b5ee66, 0x298c15fa2931a003, 0x292845e328875a3f, 0x287e001f280d49a8, 0x280c979e28033d7e, 0x2710993026f9c8f5, 0x264f833125d4c090, 0x257c9d13246dd910, 0x244ae4f323e1d1e5, 0x232f58a8230aea67], fw [0x5b0848fd5af5f156, 0x5a2b9ba25a092d78, 0x5997f30b58e42513, 0x57b0df4b5764d090, 0x57609b085758b159, 0x56feccd856f82e9c, 0x56d2eb54557d22fa, 0x5564327f54fa54e2, 0x54cfee7354a15469, 0x5497fa495340b81d, 0x52b468dd529df44e, 0x5272c86552173e98, 0x51ea6c8051b96022, 0x5137338750c77516, 0x5065b99f500e1ac3, 0x4fd20a524f8e2251, 0x4f2cff884f1d4da9, 0x4efb0c254eab03bb, 0x4e7307e54e0c17a2, 0x4df845444cd76f54, 0x49fb55b049e08412, 0x491e04ec490209e6, 0x48b393f0488e8329, 0x4873bf2848241ea4, 0x481ac48448194c30, 0x47fa49db47f8fc87, 0x471f97d346dbe141, 0x4627bbae459b5bbe, 0x4592019e444e05a1, 0x43a40679436384b0, 0x4354410541cc42a9, 0x414030d740d3e686], fw [0x81d002bf81ab2702, 0x819ee33d80917627, 0x80881c077fa141fd, 0x7e3361527db84b2f, 0x7bac43557b1efaa6, 0x7a8d020f7a624f1e, 0x79b244e178fbac19, 0x78f02ab578a1c798, 0x7703b52476a971da, 0x7672e933759e5bab, 0x757443f173f7fd5b, 0x73d53da873d0ab0e, 0x7312603872b03543, 0x726a50887260f668, 0x6fd9a3f36fd049d3, 0x6f4dcc9a6efe6dff, 0x6e2acf5d6e16241e, 0x6e0fcc4a6da1cce5, 0x6d0aa0a36c4b8ade, 0x6be838fe6ba1451a, 0x6b8709646b268279, 0x6ad973d169edc7d7, 0x68f8be2768811a91, 0x684dc824684202dc, 0x6728bfbf66f94726, 0x6610c5e56587c0a7, 0x64ef9a8b63d5e71e, 0x6367df4062f328fb, 0x62dd6149627fa420, 0x622edc4e60eba803, 0x5fe634b15ee5448a, 0x5e5df6855e1d7f35], fw [0x97bb3f449777b25b, 0x976c0fbb974ddbc9, 0x96d3192896c1ccbc, 0x96c1c9f796470756, 0x95c5519995b77b88, 0x94912e5794361b43, 0x940f4fe193e6e893, 0x93bd7c8a936c25f2, 0x92fe545492c7bc49, 0x928ad7a2926dd7c8, 0x9229313d91e091de, 0x917c9eb391734493, 0x9165cf3d909f0d52, 0x904cdc04903ef963, 0x8fc608dc8f9c81ec, 0x8f44c7a58f3725cc, 0x8d0e030f8cfa5658, 0x8b77e2688b3e097f, 0x8a8343e08a3cb657, 0x89e574ba89ac5cc2, 0x8976ff058918c056, 0x88b5469988a8ba3a, 0x8851f4b98814fd56, 0x87b24a1d874046c5, 0x86f67db586e66244, 0x8690bee4868764c4, 0x86167633859e5907, 0x8578e1de850e8be8, 0x84f654ae84b783df, 0x847a3c9c8458e7d6, 0x840b5eaf83d201df, 0x833b94cf821f98be], fw [0xb9a40edcb7fc0b9a, 0xb7ae31eab7a0dd30, 0xb7684c59b65e8e5c, 0xb5da4571b5b0a460, 0xb5843b63b461dd48, 0xb3d5cb76b383acf8, 0xb2f38eceb2896248, 0xb287539cb2714f1f, 0xb24ff761b1c0ce8e, 0xb18e316ab18678a9, 0xb169039cb0faea12, 0xaef4935daea1dc4f, 0xae903d79ae5ad11b, 0xae34e221ad7d252f, 0xaca5298dab48aee3, 0xab3f54c3a910d7d5, 0xa7b7a014a79a9e2f, 0xa67d23cda650c4d6, 0xa362eba6a34fa9c3, 0xa3456abca341ddfd, 0xa2264f88a1cb4fa6, 0xa177e160a16f5718, 0x9fc1395f9fb7df3f, 0x9f639a979f5f896f, 0x9f44f20e9ef8180c, 0x9df667639dd528c6, 0x9d8962519c88c154, 0x9b924fdf9b6d7ebb, 0x9ae80a1b9a8578b9, 0x9a6d477a990d9cd0, 0x9867dedb9855fe2e, 0x97fedc4297f8218d], fw [0xddaf90b9dd8938a6, 0xdcaf9754dc9e24ee, 0xdbf164b3db393247, 0xdab6e755da86f879, 0xd9c18954d97abe81, 0xd932db92d8f28619, 0xd496898ed305c11a, 0xd2fc66fad255c6a3, 0xd1fcb86fd1f78657, 0xd1eb52add1bff989, 0xd1345c89d0f53183, 0xd0cdea0cd0ad95f1, 0xd03d9077cf6b92c8, 0xcf6238a8cf3736a3, 0xcda99c14cd948e22, 0xcd847395cd7eff96, 0xcd72e20ccd0c6bfe, 0xcb3513ccca55887b, 0xca481697c9fe48dd, 0xc9f4eebdc9aaa9bf, 0xc8fa36bac8f2f150, 0xc88ab46ec7a94631, 0xc7020445c6fce8eb, 0xc63448f5c5ace705, 0xc3ef14afc3ab6102, 0xc39dc349c2dbc421, 0xc23342ddc1ba7515, 0xc070bc8fc06d88df, 0xc041f6b3c000e2bd, 0xbfad9e48bd63fdc8, 0xbd186a6ebd0dee2d, 0xba84ce80b9c1aef4], fw [0xfa64d57ffa64476d, 0xf9a05d87f8f16ec0, 0xf871ad2cf867bea7, 0xf79b35fcf720a310, 0xf6f0f038f6c16788, 0xf6762d97f6227c9d, 0xf5e6a1a8f56d6177, 0xf557406ef539b21b, 0xf5331004f520d200, 0xf4cb2e9cf4bc5b13, 0xf4659d5ef3f39e38, 0xf302de94f2f22603, 0xf2c80fb6f1fb51cd, 0xf1f04d38f1910aba, 0xf113e8fff09a3ddc, 0xf099265ef06cb813, 0xefeee09aefe9f683, 0xeecbe5dfee6299be, 0xecf7ebccecbb51d4, 0xebf1047beafe0afb, 0xe9ab05e1e9914e4e, 0xe7cffd1de7b0d697, 0xe6621fa8e6459c74, 0xe5397855e51b44a7, 0xe4cb0064e2db243a, 0xe23a53cfe20ce5ef, 0xe0a4c040e068953b, 0xdfbe4f77df438cd6, 0xded4991edea0257d, 0xde900ff7de2a535a, 0xde1413abddf7df80, 0xddef1ea4ddc9dedc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffb70e6bfde2059e, 0xfdc717bffcdc2d07, 0xfcd250f6fbae5af5, 0xfb3e54d9fb17fcc6, 0xfad5d652fabb95a5]]
def HTl8 : List ℕ := [fw [0xc1b51a07b7fc0b9a, 0xb4b29523b4ad2124, 0xb461dd48b3d5cb76, 0xb0faea12b02112de, 0xaef4935daad98290, 0xa77018419d0866ff, 0x9cb25cf194ab46bd, 0x903ef9638a738c4a, 0x88b546998626399a, 0x852488f184b783df, 0x803bbe5e7ee960d2, 0x799bf956777afd92, 0x7672e933742877e6, 0x726c2b0d6fe36827, 0x6f431ee46e1483d2, 0x6d4497c16b870964, 0x6a69b65d68fe244d, 0x6587c0a7619070ac, 0x5fcfe9265e31d6b2, 0x5b261ee95afecc9c, 0x57609b08554445ac, 0x54cfee73459b5bbe, 0x4592019e436384b0, 0x422412e43e2cee66, 0x39979ee9353a3930, 0x2e0a02cf2d1a6924, 0x2a91a63e1e894afa, 0x144ee2861404f1bc, 0x13eea63110e40ff4, 0xe27ea830d7da4bf, 0xd02e21e0525f2c6, 0x2c35e7e00fa86da], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff8c731d, 0xff0a2804ff00cde4, 0xfe77855cfcd250f6, 0xfb3e54d9f9b39f31, 0xf6daa4adf4465546, 0xe4007284e1e9b733, 0xde4ec49edb93beec, 0xda310022d3e97362, 0xcd73be02c1e508e3]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 5
  | 6 => 9
  | 7 => 9
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x4740b48
  | 5 => fw [0xe96ca141, 0xb4399a887d40c878, 0x36c76a9a00aa4d9a]
  | 6 => fw [0xf5331004, 0xd080105cb2aecc57, 0x94153a927aa401d4, 0x5da7f5d83d0d94d8, 0x238f4d9300aa4d9a]
  | 7 => fw [0xfabb95a5, 0xddc9dedcb9c1aef4, 0x97f8218d821f98be, 0x5e1d7f3540d3e686, 0x230aea67001d6943]
  | 8 => 0xc1e508e300fa86da
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x8f34000, 0xa33300023320010a, 0x340003724100b834, 0x7241009c3300, 0xe410000c6100006, 0xf3300030331000b3, 0x10007c330006f340, 0xd302003634000, 0x3633000323410030, 0x341000720100d630, 0x3010a33000e03400, 0x106330003233100a, 0xa33000b830300072, 0x13009033000f4331, 0x11010000e832000, 0x4a330010e340003d, 0x34000cd331009322, 0x100e4101009c3400, 0x27340003d330004, 0xa340007c34000cd3, 0x41010634000c6101, 0x37231006634000, 0x903400040330008f, 0x3300050302010e33, 0xe033000663030, 0x7e2030048340002, 0x733000a334000d63, 0x400048303007e204]]
def PTl5 : List ℕ := [fw [0x3a210002d31502, 0x12602002420200fe, 0x20501fd20501c520, 0x5011570301d43030, 0x2c60201db202020, 0x3205009a10200991, 0x2009a1030099103, 0x96251002720500, 0x9010300232050090, 0x1010122205014e35, 0x8225102022510, 0x3c00000e330101a, 0xa702010825000ae2, 0x500e4235017d703, 0xf9100009070301, 0x36350009910000a9, 0x33200b1205007110, 0x3014520501402050, 0x71104010221000b, 0xd205000070101a32, 0x5018220201de201, 0x6120500cb33000, 0xa930201c9220001a, 0x23001c3230019521, 0x5014e34000963030, 0x262100013212001, 0x220009ab3000532, 0x201c72050000000], fw [0x64205002c71201, 0xa9235003c6020042, 0x320009ab20009ab4, 0x634001613510, 0x1ed2200044301007, 0x4205015d20101382, 0x502113400019352, 0x602011510200, 0xc120201151030040, 0x2010115b10003c10, 0x1001b25101422050, 0xe52010156201007, 0x3205021210000862, 0x100ce250003c703, 0xdf20100f910300, 0x2c101007920500f9, 0x1010162205000070, 0x4000f21501b43010, 0xde21500d8205015, 0xb205000010000f72, 0x5002c7040208302, 0x9a000001525000, 0x927030060205002e, 0x212006e202014e33, 0xa722000001010, 0x71703002020500b, 0x53100129205017d1, 0x2013633000a3251], fw [0xca251003c70401, 0xe6205020b2050090, 0x10000ee104002b22, 0xb025000063300, 0x3c1020099b3000c, 0x520500bf20502083, 0x101613010099b20, 0x16e205021133000, 0xd310002c102006b, 0x34000fa251005630, 0x1016535101252200, 0x2c613003d20101b, 0x301016060201b62, 0x1020920501d4251, 0x50340009070401, 0xaa704003b20100ad, 0x20200aa22000a930, 0x1017d704002c1000, 0xda2020092704000, 0x6350002c70300001, 0x20071100015e251, 0x71602011570200, 0x3c10002113500092, 0x104001d205016010, 0x30160101002c6140, 0x132330011e250001, 0xc212018f20500ee7, 0x3000070301d3205], fw [0xee70400dd20500, 0x7170401902050000, 0x1030000104002a22, 0x12b30201342510, 0x1ce7030092702009, 0x9740006b33001e12, 0x100962010186201, 0x17d100004e20500, 0x8a201016525001aa, 0x703004a205009a10, 0x1006920200bb2200, 0x1e2200045205009, 0x9340009210100412, 0x500693100071601, 0x90102005033000, 0x92100010c3010002, 0x315000a20500cb34, 0x13235000352050, 0x2821001aa10000c, 0xe351000c20100b22, 0x50022235001f225, 0x1c0230016010000, 0x9973001632010099, 0xb40006b35000d930, 0x2000820500122150, 0x9933000f970400f, 0x9703005035000042, 0x3500f91040160613], fw [0x6e31201, 0x363400099720007c, 0x302004d232002120, 0x5020d202008b2050, 0x2c103002c10401e, 0x520501ad25100f82, 0x501f62050099320, 0x1121000d220201, 0x7623100d9301009a, 0x60100ee602008120, 0x500cb35000052510, 0x70202005930200c, 0x320500ee10001a22, 0x500ea2050075205]]
def PTl6 : List ℕ := [fw [0x4100000c736000, 0xa365004720100de, 0x2260104615006f10, 0x3006f10400063650, 0x13600004365003, 0x531200a3a0101723, 0x6001552060119102, 0xf6a05015020600, 0x2d31201ef7040014, 0x70300ff306004175, 0x3426100393600, 0x3b3610047101003, 0x8360003736000313, 0x400077361005c704, 0x104102004771501, 0x471400fe10200c7, 0x3500160b50012e33, 0x18920600140000, 0xfc221000f000001, 0xf230004710400461, 0x300b52030046754, 0xf6101004110200, 0x3d26200fb3020041, 0x75400f7360004110, 0x300ac36001681000, 0xc62020018330002, 0xe35001d620600333, 0x1201182060119205], fw [0x4d330011a20600, 0x4221000987130042, 0x321009c206019e36, 0x10e2320047a010, 0x10b206003c365002, 0x53600017306003a3, 0x650104215002d306, 0x101206000f75200, 0x7036001c5100000f, 0xa50009536000ff22, 0x60091362008c3600, 0x11e230005c605000, 0x36001a760500952, 0x610157360005c000, 0x14613008e26200, 0x8d261008c261008d, 0x3600014705018526, 0x10236000b42020, 0xf42060107100012, 0x3261002636500f02, 0x210011306000f650, 0x7c206002336500, 0xef23600a310000fe, 0x100001c365001936, 0x5005b360005e3060, 0x162330001536500e, 0xa23200e823200146, 0x1400123650010326], fw [0x4a360010e23001, 0xe4360006f705005c, 0x7520018360010760, 0x501eff0301ee2060, 0xf10500e0262007, 0x8365015920601003, 0x6000a63600046601, 0x14715006330200, 0x6a365006f712000d, 0x3010046753014d23, 0x6000f10000486510, 0x147130098101001, 0x4105001835000417, 0x52005c1000009210, 0x5ca05005f36500, 0x6426100fe602000f, 0x10401ef100000f25, 0x6f710005d3650, 0x144236006f612006, 0x436001ac206005c2, 0x50041a5001a7205, 0xde22001eff0100, 0x9870301a42060134, 0x3600056365012c23, 0x2000c302006f7030, 0x125236018036000c, 0xa312011e232015e3, 0x400043365006f715], fw [0x44306001a36000, 0x726100c23060042, 0x2210195350014b22, 0x11b36001d13600, 0x4810500bb365018, 0x72320046105005c1, 0x4003420100b8365, 0xf651010720500, 0x4110500493010024, 0x360005c702002136, 0x1e36001a96150, 0xe231200ab365003, 0x135000b126100a72, 0x61004920200a4365, 0xa2365010710101, 0x4d33000476130048, 0x1040047704017923, 0x60046703006f1010, 0x47102004610400d, 0x820200fe103000f7, 0x5300fe7150041104, 0xfe104000fb3000, 0xfa32000141000014, 0x60200c7330002026, 0x2006f61501d52060, 0x119a05004f360007, 0x4360016536001687, 0x4004d360007d316], fw [0xf936001e736001, 0x68103004860100a3, 0x105000e302016810, 0x40005360006f1000, 0x6f602018b36000c, 0x73400084105000e2, 0x12008e36001c5704, 0xeb206007626100, 0x2a206004865201b9, 0x2260168712008a30, 0x10046652014ba200, 0x1a7100005c753012, 0x5230003032000033, 0x600d33600041651, 0x104610000fb2000, 0xe7360014a20601c2, 0x3600022206019536, 0x16320007a3010, 0xd536501a9215001, 0x330100ee36000487, 0x5300622060041b40, 0x5b262003436201, 0xa222101a12360013, 0x2020032351004175, 0x30052201009a3610, 0x5c10500c8365006, 0xf1050087360008a3, 0x61019621600a3713], fw [0xf6605016736000, 0xdc22001eff020119, 0x6020041101002036, 0xdc72100093020, 0xdc10501b9220010, 0x7602014132100453, 0x60012f3620119100, 0xa371400d036001, 0x822100dc1000084, 0x65101ef402012236, 0x5001461000b22610, 0x14712000fb4001e, 0xb22600e236200893, 0x601e923601ef703, 0x11d365001834001, 0x1636501442300111, 0x365010f36501da23, 0x6015e33000683610, 0x103365010520600a, 0x310101b736001efe, 0x300a02060121a10, 0xb5201016062000, 0x1410201722610045, 0x261001471400b236, 0x168101000f1010, 0x1efe04011736000f, 0x8365005c65100db3, 0x60006136000f6703], fw [0xdc603002230101, 0x4105003b2060168, 0x705008b360003620, 0x600a736000342060, 0x17136500dd361003, 0x12360030226002f2, 0x260107a05002e236, 0x1eff0400dca2001, 0x9533000ee261002b, 0x21600f6205002e34, 0xf610500073600, 0x104713014b10000d, 0xc620008536001463, 0x600272260076360, 0x48605017036000, 0x1f2320046605015f, 0x365001622600a370, 0x3005c10100147040, 0x14e21600f6104015, 0x6326009870500832, 0x601ce20200d9360, 0x1f3360014b62001, 0x6870300a3612019b, 0x2060041a10009860, 0x2004810200522610, 0xb63620048703004, 0x7103004610200477, 0x501942060034302], fw [0x15e36000a360200, 0x3133000981000014, 0x103007a206011965, 0x2001410401bb3600, 0x97306000f102000, 0xf7540047601000f1, 0x3001410101bd360, 0x1a7a0500f436100, 0x477140029360006f, 0x7040119605010465, 0x200e036000682060, 0xc03600032360015, 0xe35000c436001c57, 0x301a33650052251, 0x14615011036200, 0x41b2000f6651000b, 0x360005a206005820, 0x10104754003d3600, 0xa310200b1360005, 0x2206007f36000981, 0x2000836001c9202, 0x48205004620500, 0x383300036361014b, 0x60300f236100f675, 0x300c120601133600, 0x1461200cd36000f, 0x6100002e36001071, 0x5002b3120031360], fw [0x6f61401c, 0x570501ef50001ef7, 0x201efe01006b360, 0x2931200dc10300, 0xdc72401a7602013e, 0x36001efe0200f670, 0x2008a2060041b300, 0x182610046651017, 0x320201aa36001953, 0x4001203510014210]]
def PTl7 : List ℕ := [fw [0x12e010008b6000, 0x1d70400282030002, 0x372001e251000565, 0x1000465200036510, 0x13270031753000, 0x3760031762000fb, 0x300012e41004c715, 0x4c6120012e3100, 0x317630008764002f, 0x102002f704003175, 0x20008000002f7140, 0x2c1020020650000, 0x5753000d3210039b, 0x600047510049270, 0x12f54000375300, 0x2c7510005000002c, 0x7630040260000400, 0x31650001e3700, 0x2f7130003000001, 0x2a05004b760002b2, 0x3002c7610030360, 0x12601000f66500, 0x1db600032370002c, 0x753002d350001da6, 0x1001b36000156600, 0x271010000260002, 0x8204004d3700008b, 0x3000277530028270], fw [0x2b2600017b6000, 0x3910200213070008, 0x7520020b65003a76, 0x3001625000371020, 0x20664003f207001, 0x9360003c37000051, 0x500397610012500, 0x2f206000410500, 0x3105000b6500026, 0x2700015101003776, 0x1000a37600037420, 0x5640001d661002, 0xc6600037763004e3, 0x700012e040008660, 0x1a221002776000, 0x2b250000f360004b, 0x7040009376000936, 0x737600013700, 0x31b200017b30000, 0x8a50000131000063, 0x76003b1000005763, 0x5661000476100, 0x466200176650003, 0x76300036610015b6, 0x5000536500043650, 0x33650010272003, 0x53700006230002f6, 0x600121000008661], fw [0x8b40001132100, 0x237000051040027, 0x6010003104001e36, 0x27b30000b1050, 0xc7530010376002, 0xcb65004620700396, 0x500222720008104, 0xb741000f76400, 0xf66100162700040, 0x250001d703005034, 0x2fa0600046500, 0x396020027750002, 0xd321001d36000157, 0x3002f6020013760, 0x4602000510300, 0x866500377600004, 0x101000e372000310, 0x3001d26100433700, 0x412700005654001, 0x7b400027b6500503, 0x60001d715000c761, 0xc662001d70500, 0x376050003654001b, 0x271000d376001470, 0x40009370000b6600, 0x4d3600013b40000, 0xb365000cb60003b1, 0x2003a1020008106], fw [0x12501004b36000, 0x1510500146650013, 0x66500376650012e0, 0x2002064000002700, 0x13360000f104001, 0xc3270008651000c1, 0x5001c3700012505, 0x12f42003a60500, 0xb1040039100002a, 0x3700012e52000564, 0x10012e540012e030, 0x36410014106001, 0x3106001475300137, 0x5200131000049260, 0x8753001250400, 0xc1010012752000c, 0x7030005765000566, 0x4765000b1030, 0x37650031100001, 0x4100004b705002f1, 0x57420034360, 0x351001d10000, 0x2b27000072600043, 0x360000f752000e36, 0x2b2400013a500, 0x31b65000d350002, 0x9272000810500183, 0x700014b060003660], fw [0x2a372002826000, 0x3a10100047540000, 0x361002e270000476, 0x3000376200151040, 0x363700005762002, 0x660000e37000047, 0x64000f7530000371, 0x32360000c65200, 0x371010012e510036, 0x2710004753001410, 0x5001310500037520, 0x151000012f41000, 0xb640001026200282, 0x5000121050013b30, 0x353600012f5100, 0x27b400025372003a, 0x602003eb65000c36, 0x1f30700146020, 0x3eb04000b765003, 0xe664004027000233, 0x720043330000c754, 0x27b200012f5300, 0x1410100131040021, 0x3270023270000f10, 0x5003b66500127020, 0xa350000f760001, 0x21040031b3000222, 0x60001f3270037602], fw [0x4d350000b10000, 0x5035000156020020, 0x104000c7630012e4, 0x20017b20002f1010, 0xa360000b761000, 0xc7640015765000c6, 0x500343500010260, 0xc7040017a1000, 0x371000017753001b, 0x261000a370000b75, 0x1004c20600262600, 0x4d3300006260002, 0xf615002c10000146, 0x5200136510012651, 0x43340000fa5000, 0x1d1050030370002e, 0x2060008b20003032, 0x70017105000c6020, 0x3f2060012f04000, 0x8101001475400137, 0x53004b100003b760, 0xf651002e37200, 0x12e4300087630012, 0x7530012f02000510, 0x1000625000041020, 0x3e7600003101001, 0x2f31000876200171, 0x4004c6060005752], fw [0x3664000364000, 0x15650004c1000022, 0x2700015763001250, 0x2003f32700102700, 0x2d3700015751000, 0xc100002776500141, 0x200131010008a10, 0x1c3600017a5000, 0x4703000c7600020, 0x6410016260001210, 0x1001d76000127030, 0x147640013763001, 0x470600433500012f, 0x50012f32003c327, 0x6240003b60200, 0x1d6120018360002f, 0x7030014763001376, 0x20020765000fb200, 0x112210031660003, 0xab06000f101004bb, 0x60004ca060020743, 0x4c602002f61600, 0x33270000f762003b, 0x60500343700013b6, 0x147030012e530, 0xf763001d714000, 0x1360002c60200176, 0x51000c1020014605], fw [0x2360000410000, 0x5033000201010037, 0x7030004704000510, 0x6001240200041060, 0xd3600003106001, 0x2e0500062700013b, 0x200020753004b703, 0x122050012f0100, 0x207620031b400012, 0x40100112070012e2, 0x1001d10200046600, 0x2d3600020763000, 0x5650000410300503, 0x7000031020017660, 0x3743002075200, 0x1d763002f662000f, 0x1000012f43001d76, 0x4004d340000d3700, 0xfb600012f03003, 0xa100001b37000413, 0x170003650003e750, 0x17101002c76500, 0x1510200193700017, 0x7620005b650004b6, 0x50003b6500056640, 0x157530012605004, 0x92720015761002c6, 0x50000fb400017763], fw [0x2776, 0x20039703000c6650, 0x27763000bb65001, 0xe305000727000002, 0x5000277520046327]]
def PTl8 : List ℕ := [fw [0xf60000010000, 0xf210000e640000, 0x7520000761000076, 0x20000e6500007510, 0xe540000e42000, 0xe3100005050000e, 0x5300006400000e61, 0x7650000f5000, 0xe3200007420000, 0xf200000e500000e4, 0xf3000001040, 0xf400000f53000, 0x4050000f540000f, 0x420000f610000103, 0xf62000050000, 0x6540000e630000, 0x5040000f310000e4, 0x10000e4300001050, 0x5030000741000, 0x763000066000003, 0x650000f650000f41, 0x6500000e5200, 0xe2100007530000, 0x402000040, 0x3000010600004040, 0xf100000101000, 0x74300001020000e, 0x510000e620000502], fw [0xe30, 0xf630000e6000, 0xe200000b650000, 0x6640000f520000f4, 0x30000f5100004060, 0xf640000401000, 0x4000000e100000f, 0x3200005060000501]]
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
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_3 : span (Z 4) 3 60 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_15 : span (Z 4) 15 48 = true := @span_join (Z 4) 12 48 3 h_4_48_12 h_4_60_3
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_63 : span (Z 4) 63 0 = true := @span_join (Z 4) 48 0 15 j_4_0_48 j_4_48_15
theorem z_4 : span (Z 4) 63 0 = true := j_4_0_63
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
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_11 : span (Z 5) 11 276 = true := by decide +kernel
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
theorem j_5_264_23 : span (Z 5) 23 264 = true := @span_join (Z 5) 12 264 11 h_5_264_12 h_5_276_11
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_47 : span (Z 5) 47 240 = true := @span_join (Z 5) 24 240 23 j_5_240_24 j_5_264_23
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_95 : span (Z 5) 95 192 = true := @span_join (Z 5) 48 192 47 j_5_192_48 j_5_240_47
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_0_287 : span (Z 5) 287 0 = true := @span_join (Z 5) 192 0 95 j_5_0_192 j_5_192_95
theorem z_5 : span (Z 5) 287 0 = true := j_5_0_287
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
theorem h_6_528_6 : span (Z 6) 6 528 = true := by decide +kernel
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_54 : span (Z 6) 54 480 = true := @span_join (Z 6) 48 480 6 j_6_480_48 h_6_528_6
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_150 : span (Z 6) 150 384 = true := @span_join (Z 6) 96 384 54 j_6_384_96 j_6_480_54
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_534 : span (Z 6) 534 0 = true := @span_join (Z 6) 384 0 150 j_6_0_384 j_6_384_150
theorem z_6 : span (Z 6) 534 0 = true := j_6_0_534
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
theorem h_7_516_6 : span (Z 7) 6 516 = true := by decide +kernel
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
theorem j_7_504_18 : span (Z 7) 18 504 = true := @span_join (Z 7) 12 504 6 h_7_504_12 h_7_516_6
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
theorem j_7_480_42 : span (Z 7) 42 480 = true := @span_join (Z 7) 24 480 18 j_7_480_24 j_7_504_18
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_138 : span (Z 7) 138 384 = true := @span_join (Z 7) 96 384 42 j_7_384_96 j_7_480_42
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_522 : span (Z 7) 522 0 = true := @span_join (Z 7) 384 0 138 j_7_0_384 j_7_384_138
theorem z_7 : span (Z 7) 522 0 = true := j_7_0_522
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
theorem h_8_72_9 : span (Z 8) 9 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_33 : span (Z 8) 33 48 = true := @span_join (Z 8) 24 48 9 j_8_48_24 h_8_72_9
theorem j_8_0_81 : span (Z 8) 81 0 = true := @span_join (Z 8) 48 0 33 j_8_0_48 j_8_48_33
theorem z_8 : span (Z 8) 81 0 = true := j_8_0_81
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94612__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94612__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565974512553782496836894403794263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565974512553782496836894403794263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94612__k10.upper, PEqualNP.Outside.V_meta_94612__k10.lower⟩
