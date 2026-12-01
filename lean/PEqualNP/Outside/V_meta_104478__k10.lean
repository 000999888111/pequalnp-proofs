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
namespace PEqualNP.Outside.V_meta_104478__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffccc0) 64) 0xfaf0aa0000000000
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
def rowsT : List ℕ := [6, 7, 9, 10, 11, 11, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 42, 42, 44, 44, 44, 46, 46, 46, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 70, 71, 41, 74, 43, 75, 45, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 41, 97, 98, 43, 99, 52, 100, 45, 53, 101, 54, 102, 47, 55, 103, 41, 104, 43, 106, 45, 60, 108, 47, 62, 110, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 84, 100, 71, 85, 101, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xe38e3c, 0x309e7095e736ccdb, 0x32b76e38e3c300e7, 0xe736ccdb32b76], fw [0x24927f, 0xc38f838cf838f0e3, 0xc33bb00003fc38f8, 0x38cf838f0e3c33bb], fw [0xfc0fc4, 0x412297f0ffc0ff03, 0xfc3c3fc0fc000000, 0x3f0ffc0ff03fc3c3], fw [0xfff008, 0x83f423ff2112fffc, 0x3fcfff00003f00, 0x3ff0000fffc003fc], fw [0x492491, 0x17fffd204a40ffff, 0xffc0000000003fff, 0xc000000ffffffc00], fw [0x924922, 0x2bffffffffff5549, 0x5415400000003fff, 0xfffffff000000000], fw [0xffffff, 0xfe494a4a94adaab6, 0xabeabfffffffc000, 0x0]]
def NN : ℕ → ℕ
  | 3 => 2
  | 4 => 22
  | 5 => 351
  | 6 => 1610
  | 7 => 1182
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x9c07d1844ce024b4]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe1a8a88f7ece0af, 0xe920301dc608490f, 0xc3ea6b6fbdccd175, 0x9e38555d985a85b7, 0x974123f17cc19fac, 0x75822b1873321264, 0x72ca1ee8521f2d37, 0x4a88e7834211dd84, 0x3da5220633fc6f37, 0x3018d4b0300efd3f, 0x23315df50f26ce7e]]
def HTl5 : List ℕ := [fw [0x26e0005426d34813, 0x26add3442666553e, 0x24c2f4a5241c4c03, 0x2414466423449dbe, 0x23015c7222a722ba, 0x219b67fe21606555, 0x207d24601fe5cbd9, 0x1ef30f381e980e74, 0x1e4291a21b67b949, 0x1b63629f1ae5cef3, 0x1995c93a19582df0, 0x18aabeb1183bd435, 0x17c9e27217aa5e5f, 0x1740eb0716eecfe4, 0x165eb77c163db608, 0x146f85cf13f0c716, 0x13ac424013041f89, 0x1277ba2011eb33af, 0x1134f078113327d0, 0x10c999bc1051b706, 0xf40a4b30f12b47f, 0xebf771c0ebe6fef, 0xe92032f0e8a361e, 0xddc44a90cfb3c4a, 0xc8dda1f0bc453a2, 0xb97ab2c0b32f746, 0xa8c16c50a6847ae, 0x9dfd6f7096d0502, 0x8eb113f087cb6a6, 0x5b9c37f04da9251, 0x40b76b202f8cb0a, 0x2129ce900b5b186], fw [0x567093e355ec8420, 0x5523031a54ebcf6f, 0x54adadc853f5b5c2, 0x51fb302e518ef969, 0x50c153235093ef10, 0x4f8548f54ec05839, 0x4de399a94dac65fe, 0x4d9a31844d6c17e6, 0x4d4ed8734bc37d4c, 0x4b5bcfbe47c01457, 0x47b1402b475cb715, 0x472fcc8647181df9, 0x470a1db746fa1c1d, 0x467ff01345c0b971, 0x451d89ee440fae47, 0x43087ddb4298c354, 0x41a76bfb3f084976, 0x3c700f263a37f7d0, 0x3972de1437a2f203, 0x36f3ca5634cbb810, 0x3493f71b3462671e, 0x33ebc6623253d6a5, 0x31fc344d3137a59d, 0x2f727f402f47c2aa, 0x2edecdf32e75e487, 0x2e397c372e21911a, 0x2c6b88e32c4b14a8, 0x2b6458302ae6cba7, 0x2abaae792ab403e1, 0x2a8aadd729f9c3d8, 0x2942a43c2908b374, 0x288460a126ff0423], fw [0x8c5ef57a8c4e3bdf, 0x8be6ccba8baaf7d5, 0x8b56d78e8a94c5eb, 0x8a93421e8a35dd8f, 0x89c873dd88d930a2, 0x8770de1386cdfff1, 0x848a3d92847a9be1, 0x84280bb9840bdf4c, 0x82248ab380003414, 0x7ed51eb17d379769, 0x7cb8fffc7c8076ef, 0x7a93b90f7a3e02f5, 0x7a1ba28b793ee015, 0x78f07ed878a13de7, 0x789215ee77f69d34, 0x776e33f276d900ff, 0x765a13ae75e9dba8, 0x741c8d6d73fd8351, 0x72cc521572be92d0, 0x7152ac7d7141038d, 0x6ef8f0216db6ce0b, 0x6cefdcf26c88b911, 0x6b41b34e6b14f091, 0x6b0130ff69837efe, 0x695c248e6919878e, 0x68677463667240d8, 0x6565fd6a625bb04a, 0x618877af60f2a721, 0x60e520cb60072dc5, 0x5fd96b5d5f5e574a, 0x5e2eb91a5cf6bfca, 0x5ac538c556eda644], fw [0xb212a9f1b16c0e87, 0xb1116c2eb0ce8641, 0xb0675e58afb81f84, 0xaf183376abf1477b, 0xabba4619aa2ca516, 0xa9aff602a99add0c, 0xa8cc42d1a81a051c, 0xa789892ba6f54c1e, 0xa6c391e6a632b5f1, 0xa5f6879aa5e4ad06, 0xa4a16c38a339cba7, 0xa313abb7a21e9ccd, 0xa2043b66a133cd26, 0xa1262e2ca11aeb55, 0xa061012f9fa62c23, 0x9f8af1f29f6c7a51, 0x9f302e9d9e9fd3e8, 0x9e9126379e6d50b1, 0x9d9d589e9ccea380, 0x9b8bf2049b544bb3, 0x9a0d74ed96d0a276, 0x96bd789b95e78946, 0x94683836944047ea, 0x9420cb4a9403df60, 0x93e0c21093b5fc7d, 0x925226ab9236f7ef, 0x9141859c90c08a8d, 0x90a71d6f90736392, 0x904535bd8fa9af19, 0x8f1154ae8f0ec3bc, 0x8dc79c658da5077b, 0x8d6e1a778cad65d1], fw [0xe6ad8273e5a8e48e, 0xe4dbfb3ae47a1fd7, 0xe439f8f5e2d3b3ea, 0xe17a759fe1663f56, 0xe148a84ae004639b, 0xdfb36711de0127d3, 0xdaee0ce3dadf27e3, 0xdaaa6badda355e17, 0xd958b72cd952e476, 0xd93dd927d8de9dc4, 0xd83c0bf8d70812d6, 0xd6abf570d5d34f27, 0xd4ebf02bd3dec5af, 0xd2970551d23d3fd2, 0xd1defc4dd1d215cc, 0xd16dd6aed07e5f83, 0xd00e0d3bcfdcc09c, 0xcf8a8773ceeaa8b7, 0xce095095cc0099b3, 0xcb42edd4c8c912c7, 0xc88917bfc6cb06db, 0xc592d099c1cbbb7a, 0xc12b56eec065fc76, 0xbff2f15abe3c0631, 0xbdf107a3bc97a0bb, 0xbc4c5a48ba805dd2, 0xb9978680b93bd646, 0xb825a21db7dbc995, 0xb6dd9a55b6976a49, 0xb68ebb13b6699620, 0xb55a6f88b52da4e4, 0xb4ed5919b266af0b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd438e7, 0xff8532b6ff7e2a84, 0xfee68750fc5c7282, 0xfbd41b62f8d03940, 0xf8c8ed56f81412fd, 0xf762cb35f7406ffa, 0xf6fab137f5ffe6bd, 0xf4c1de48f286330f, 0xf27fe129f1986ed8, 0xf0ade283f07ce393, 0xf037782bf0346165, 0xefbebb1dee333189, 0xed1a093aebcf50ec, 0xea17c5ebe9e48025, 0xe9698bcae882aa6b, 0xe87f51ace745f824]]
def HTl6 : List ℕ := [fw [0xc4966940c2298f4, 0xbf0536b0bd49b05, 0xbcb0cfe0ba9867a, 0xb8ae66f0b0d6621, 0xaf7d79b0ae498af, 0xade56040ac6ddce, 0xa70d4720a63abbc, 0xa447aba0a2c8f9d, 0x9c756f509c65511, 0x9af95e209867b09, 0x94ce4d108f98af6, 0x8ec882008cf121f, 0x8b5a2610875c830, 0x854861b084d09ac, 0x8186739080f6120, 0x806bc3d0803a4ee, 0x7f9d26f077a632d, 0x741754507380ca1, 0x715bdd106ec4c8f, 0x6b112ea0695e155, 0x5e9859605e74edf, 0x55c5f75051bf57a, 0x515c7ee04eb99a2, 0x4da925104c4b359, 0x48994330485db0f, 0x35118ee03152db3, 0x300544202bbced5, 0x2a93e5402635c20, 0x2527a4301b821db, 0x158b6e601195e9f, 0x11407210096f4c0, 0x6a5e0700322ffe], fw [0x13fb8a3e13cc1b11, 0x13b2083a13af37f8, 0x139781921375f765, 0x135d44bf135a4652, 0x134b741513430c2c, 0x133861e2130e5ed7, 0x1307fced12ce942b, 0x12ab5c4612568b70, 0x124c602a124bb027, 0x12300709122c86f3, 0x12042ebc11bf1148, 0x119f7421118e0448, 0x116e64611132963c, 0x10a8b7201061a0c0, 0x1054ceb2104ab56f, 0x1033b093100c0f9c, 0x1009d9110ffff56e, 0xfaf85ef0f59f8a4, 0xf24adb20f16be22, 0xf0e7b540f0218c8, 0xefd10c40ef5f45e, 0xe9b78140e662f96, 0xe57ba750e50cf09, 0xe2cf6160df4ccb3, 0xdf37be10dbc1a6b, 0xdbc06c70dab4d2c, 0xd9843060d925bf1, 0xd7d64970d43de07, 0xd2013c50ce9d15b, 0xcdaa5980cce31b2, 0xc95c94a0c938304, 0xc79bbb70c77b243], fw [0x1e2cb2aa1dfaa979, 0x1dd77f671dcfcfd0, 0x1dccd3341d6a23bf, 0x1d59067b1d5537f4, 0x1d3c187a1ca2cb3c, 0x1c753fc51c40afe3, 0x1c1e659b1b790d5a, 0x1b5394cd1b467450, 0x1b1c861c1aecb927, 0x1aaea7691a8b1871, 0x1a0ee79e19cdff53, 0x19ba0db519b647da, 0x1987526019582df0, 0x19424ef8192b9a72, 0x18f272d018b2402b, 0x188f2b62184c40df, 0x182db3c3181a89e8, 0x17ed92cf17dd2ee8, 0x17b087c9179aebdc, 0x172c38c017260520, 0x1707472916b8bf1b, 0x16994f6116877004, 0x165a7c76165923af, 0x163abd6215f33afa, 0x15c54983157b58f0, 0x156d4aa515486745, 0x1545ff671513a6ac, 0x14f21be014f0fa17, 0x14b77d0f14b2ac1d, 0x147b30e2142e6137, 0x14285858141f8ce6, 0x1417f18a14155d11], fw [0x272147ef26df60d9, 0x26ce8ec826b39036, 0x2658d89e26404561, 0x26033b6d25fd82ce, 0x255a22ac253625f2, 0x2521a7c3251e6a19, 0x2500621624b44cbe, 0x2492edc82490d436, 0x248a2f322478e919, 0x2453d7fe244c3e47, 0x2442036824329aed, 0x242f5df22399ec91, 0x237ec651237eb38c, 0x235cce742348b066, 0x232b475622fef654, 0x22e389ac22a26ca7, 0x22909cd8227d81d2, 0x21cbb7f421a99e59, 0x2195b52f2176f36e, 0x215b97d62143b5c1, 0x21319f06212a3e57, 0x21033d7020f58221, 0x20e8033f20a7d2cd, 0x20a50074206b38b2, 0x200964f21ff1ab1a, 0x1fee37841fe606c4, 0x1fe5cbd91fcfece1, 0x1f763bbd1f6c1617, 0x1f4cf5141efa69eb, 0x1ee33a231edbb8a0, 0x1ec216591eaa2b3c, 0x1e635a111e4291a2], fw [0x31c254dc31b4fd11, 0x319d11f4318ba317, 0x3152298c314eca53, 0x312763f931234073, 0x3103d73430fe829c, 0x308e0010305d0a77, 0x301820532fd13c40, 0x2f947fde2f442bef, 0x2eca68202eb09e6f, 0x2e81651b2e8130ed, 0x2e57585a2e168090, 0x2dfb4c6e2ddf739a, 0x2dd9eca62dc250e1, 0x2d44a8fd2d2d8346, 0x2d2cebf62ce2fea7, 0x2ce06e982cddf6b6, 0x2cbbfb772c60993e, 0x2c4b14a82c46cb25, 0x2c3535b02c2c23a8, 0x2c07ffe02bdc4884, 0x2bc5cafb2b9b4b92, 0x2b89b6632b3378a0, 0x2b2711ae2aac1735, 0x2a99c6452a6a1641, 0x29ee982c29e5d371, 0x29c4e08f29c433bb, 0x29b7648129037ae5, 0x290023b128fb7f8e, 0x28aea7fe28874472, 0x28525d6b28115977, 0x27f393042793bebe, 0x2789fe42276c7efa], fw [0x3af105523ae679bc, 0x3ae01a613ade289c, 0x3acd7e4c3a950c23, 0x3a881be83a71ddae, 0x3a50391b3a37b3f1, 0x3a0d809639e7b819, 0x39e3f72739e1a568, 0x39a272583971f961, 0x39547887392b5542, 0x391ffc6138000e15, 0x37f47b9637edfd42, 0x37cd73f737cb6858, 0x375519ea36ec65b4, 0x36d0374836c1a021, 0x36ac97a3368ab631, 0x368632ea36855657, 0x367f77d936749cbc, 0x36495393363a175e, 0x3628e9bb360d2d97, 0x35d8262b35d7cf37, 0x35bdb81635bb50f9, 0x355800aa35417be1, 0x350e7dbb35050253, 0x34eef48834e08783, 0x34b9a2fb340a229d, 0x3406b2bb33f82142, 0x33d7bc39339b421f, 0x331778963310e5bf, 0x32e471bb32e08a03, 0x3294b70c327b9266, 0x324e8016323c8be0, 0x321a676031f6cd1d], fw [0x463e14ef461f4f5b, 0x460822f6458b6c98, 0x457fd21c455507e8, 0x45483c494542e71e, 0x4534dcbe45172c0c, 0x450b9baf445fe13b, 0x443af1a844219679, 0x4403bdfd43f13c61, 0x43eb6fde43bde164, 0x438e89fa4334cb6d, 0x4266663142638e7d, 0x4251cecc42463e66, 0x41f1ee7141c30dc3, 0x41a7a06a41807027, 0x40f7035340e3d978, 0x40cb3dc440a240f6, 0x409be5f04067db1f, 0x3fff92673fe47d78, 0x3fb1143f3f7420ab, 0x3f588bdc3f223f6c, 0x3ef829943eadd4b0, 0x3e8e99133e8dfe2c, 0x3e775b2f3e6c33cb, 0x3e3500203dcc651b, 0x3d8724853d64a405, 0x3d5d7c473d32e92a, 0x3d0cf6833cf68ac5, 0x3c7887883c711549, 0x3c532ac53c3f46f5, 0x3c1811703bffd099, 0x3bd445d03b957651, 0x3b74e1ed3b441ef2], fw [0x511bacfb51167699, 0x50bce29450ab03b3, 0x508da75d5089d799, 0x506e5eb05014cc1e, 0x4fcc1ce24f6661e2, 0x4f5bc43b4eec05c8, 0x4ecdd4ba4e9ae186, 0x4e82d3aa4e3f9fc7, 0x4dde0aac4d6c17e6, 0x4d5dab004d5c3d58, 0x4d44fe434d38072b, 0x4cc7ebe24c9fff21, 0x4c633c214c633774, 0x4c2f43b14c12ee65, 0x4c0eae584bc2a78f, 0x4bc11d3a4ba5cf0c, 0x4b6934fc4b4dd2e7, 0x4b25a8c04b20f2d6, 0x4b14b00a4adddfc6, 0x4ada598c4abad917, 0x4a9abe8b49cc8d00, 0x49bb92fd49b152cf, 0x4995256f493c3a4b, 0x4902ce2848f26048, 0x48ed9bf248b78714, 0x48a828e4486dd23b, 0x485a0b36485557d8, 0x4802e14547edc610, 0x47c3b97b479b20e5, 0x479178e947828b0e, 0x4730450746f92e05, 0x46b9afd4463ff07b], fw [0x5af96d435aba9c3e, 0x5a8ba46c5a627bea, 0x5a456ed55a3baf11, 0x5a09083759ece9f6, 0x59ec14bd59a1096a, 0x5932d73358ea5391, 0x58e2727958c2d08f, 0x5877e85b58553b90, 0x57fe826757538a53, 0x57306074570c515e, 0x56cac38656c3da05, 0x568f9a8956737338, 0x566f71d2566bd287, 0x563cbdb255f7c2e0, 0x5592680c55870bc5, 0x556a37ec5558908d, 0x552d4e0c552a8218, 0x552060165509865e, 0x54fc7cd754ecb9c6, 0x54cc088e54a7f25e, 0x548ae3ff5465a341, 0x545cf50d545305f3, 0x5423a672541d0fd2, 0x540af61853faba79, 0x53a5142853843d0b, 0x5383ce1353559a91, 0x534b9a5653317113, 0x53164e6752a8153e, 0x52a3faf7519d7f89, 0x516b1e88515f1a83, 0x515ad35d5139d1e9, 0x5127e6d8511c90c4], fw [0x64363a2864134b56, 0x640e260a63e17eeb, 0x63afc94c6397744c, 0x62f466d962d6d026, 0x62c9b7bd62c6546f, 0x62c21ab162a5b997, 0x62837445625c0993, 0x625ba64b624eaaf3, 0x61fea4fa61e089a1, 0x61dc1c3561db469f, 0x61c82c2661c0bb72, 0x61b48a3461b2cfb8, 0x61aacf4761a9ef25, 0x61827c02610472f9, 0x60eaa21160bdcb26, 0x6095dbfa60454277, 0x5fa3445f5f8a1c9c, 0x5f5e39205f446523, 0x5f3874b65edf82f8, 0x5ea766225e79fd3a, 0x5e41b4085e40b99f, 0x5e3a30605e12c10e, 0x5dfd78535dbe2871, 0x5d951e935d8c0176, 0x5d1e693a5d0aeb74, 0x5c92b1b45c9297e2, 0x5c42cdda5c3c3930, 0x5c3ae3af5c077cfa, 0x5bf6631f5be8eec2, 0x5bc6907e5bc2912f, 0x5bb96e4e5b7637bf, 0x5b4b61265b483e90], fw [0x6da0fa406d782e28, 0x6d3d58e76d2c6239, 0x6d2014f76d174db1, 0x6d0a38166cfbeeef, 0x6cbbcbd76cae849e, 0x6cadae696c722cf8, 0x6c6a41946c592677, 0x6c4767656c1c5197, 0x6bea7b406ba3a408, 0x6b74d7386b5df28c, 0x6ad4bf4c6ab03e49, 0x6a8c5d536a8aabdd, 0x6a444d786a3caafa, 0x6a371a416a17ff71, 0x6a11840269dc62f9, 0x69d29ae869cc2b1b, 0x69b6c0bd69aae9ab, 0x69a3e19469841af9, 0x693d37ed68b3ad0d, 0x68b282f568a30971, 0x6882155c685a5b9d, 0x684f652568409b0a, 0x68359be867f1cb3d, 0x67dda57e67d12cff, 0x67aa047c67a02ea4, 0x6767a4c467448aa9, 0x66fcce8266607411, 0x664ead7066390c87, 0x65a47c926519bd3d, 0x64e2091564c2418a, 0x64821a6d6475442b, 0x645b3831644b2c6a], fw [0x79b33bd07988b734, 0x795fd3bd78f2dfca, 0x78a2666e7898e8a1, 0x788f118a78644bf7, 0x782fb17277db4616, 0x7761e6a27743f00e, 0x773ae9f576db9ce1, 0x76cb8b5d766efc2f, 0x7626fa90758ba79e, 0x7586094f75694eb1, 0x755d2a6d754e8d03, 0x753e5e88753413b1, 0x752c76b07529e462, 0x751a8d4474ce2d57, 0x74ccd6f6748492a6, 0x747bf2c5746ca789, 0x73fc7f9473e1777f, 0x735ebac5731057fb, 0x72af789c729b8005, 0x72962b1772505656, 0x722f790b722b5b6e, 0x71d5a8db719dd629, 0x719172b2716aa568, 0x7105a7c670f392c2, 0x70d98dfa7072fa8a, 0x6ff532336ff3167e, 0x6fc7d3f16f79a788, 0x6f656a456f609953, 0x6f3c25a66ecf7710, 0x6ea977746e5ff570, 0x6e42413a6e1ea509, 0x6de87fff6de4496a], fw [0x82bc303882b64d79, 0x82a9346e82a593de, 0x82810e06823e24b9, 0x821439da81ea5363, 0x81d165f08192332b, 0x818dc9b6817576dd, 0x81314a348114746d, 0x81118bc180ea9a1d, 0x80e8dc7380ab7004, 0x8099ed36806e713d, 0x8056fd988044ec8e, 0x80080fe27ff9b004, 0x7fd76b567fc5c23d, 0x7f7eec7d7f71fc4a, 0x7f40dafe7f3a067e, 0x7ef2cf277edd4b28, 0x7eb98e437ea24ba0, 0x7e574f6c7e503687, 0x7e3043357e1ec85e, 0x7df5ef1f7de5bcc2, 0x7dcf311d7db60f51, 0x7d7dea157d6cdb91, 0x7c9dd0637c6f66dc, 0x7c6c97457c677119, 0x7c43a2657c2bd895, 0x7c1a6b457bfd6746, 0x7b8f21547b6cdfdc, 0x7b03bee87ae5c51f, 0x7ae499797ac87e80, 0x7a3e02f57a346e18, 0x7a2823fd7a08d4c4, 0x7a03217979d219de], fw [0x8ce4230b8cc85496, 0x8cb7cceb8c80136a, 0x8c67509a8c251629, 0x8c1da4f68c0bcfe0, 0x8be5c6828bd28288, 0x8bc558f68ba49905, 0x8b900af18b73ec5f, 0x8b6f09278b68a05d, 0x8b64dff08b54c328, 0x8b07655f8b01a433, 0x8abf90358aa9d931, 0x8aa7f3ae8a422e16, 0x8a36d6c689df63e7, 0x89ced4de89c7db06, 0x89a2d716899c6d85, 0x88d9680988b5b744, 0x88a97eaa889fbc70, 0x882788b08797c30d, 0x871ce1d08718e421, 0x86fe756e86cdfff1, 0x86a751f8869a5a7b, 0x86998d9a8668ab13, 0x8637a3998618c54a, 0x8590f6e7855e31cf, 0x85246fd4850588c0, 0x8468313884269895, 0x841ef46483fc5f7a, 0x83e7b45f83dea3fe, 0x83de34f283a1cfbe, 0x832713138313a49f, 0x8304fea183004aa1, 0x82fcf9a782dbbbe8], fw [0x95bfbba8958f1acd, 0x9573908c95696505, 0x952e47dd95290ba3, 0x94e87e3694d4e313, 0x94c9cbd394bca2fa, 0x94ab070c94a5b8a8, 0x9485ab8194616763, 0x943e26c8942eb018, 0x93f77c6d93dcf2db, 0x93d4cb6893be769d, 0x93b5f34693989b85, 0x938cd3ee937b8179, 0x935ae6c79354e9e4, 0x934edb1393149c4d, 0x930381c992d6b392, 0x92a5b289923e519e, 0x9204811391f94824, 0x919a52ea916f8d57, 0x916c5901916bf11b, 0x9150b523914e0dc0, 0x91431d3f913ed52d, 0x91294bb290fa48a7, 0x90c13e04905ad336, 0x901b81378fbdcb1e, 0x8f9bd4248f624d94, 0x8f48e54c8f025c17, 0x8ef915258ef55841, 0x8ecd677a8e797fcd, 0x8e65b1c78e61d22e, 0x8e4f9ac48e44aacc, 0x8e3f37328e154101, 0x8d7c4ad08d7ae2f5], fw [0xa14665c0a145f035, 0xa1262e2ca1104f34, 0xa0e086c2a083fd15, 0x9fe8401a9fceb166, 0x9f2c319b9f25462f, 0x9eaef1d79e9f2997, 0x9e3a6f089e26f5a9, 0x9deee0be9de36b09, 0x9d57cc2b9d4ca41d, 0x9d46dee79d38bcb3, 0x9d2c2e979cc4ca91, 0x9cbbaa529ca52d6a, 0x9c6082a99c4eaa4f, 0x9c1fd72c9c026cc8, 0x9beec3029bc64454, 0x9bb90fd59ba163ce, 0x9b6b80469b0f925a, 0x9af153d09ace17fc, 0x9ab53f389a9acc37, 0x9a7e60d89a6f46bf, 0x9a5ac24299f87905, 0x99ef492599ee89c9, 0x99bf05399998e57d, 0x998d347a98ce4995, 0x989dfc4f97bea312, 0x97b2cd4797a423f7, 0x97942852977de640, 0x9721279c96d11baa, 0x9679f27496421edb, 0x9619f9cb961696d6, 0x95fd842295f94c88, 0x95f5b1c995cc9717], fw [0xab37c4cfab17f480, 0xaa9abec3aa7ea827, 0xaa70ccf8aa701e99, 0xaa3358deaa2ca516, 0xaa24eae0aa16c61e, 0xaa0db416a9fa99c4, 0xa9e171e9a9ddc3fd, 0xa960f2fca90f06fd, 0xa904694fa8ed8cfd, 0xa8ad75e6a8a45ebd, 0xa832f20ca830595b, 0xa81bf25ba7789239, 0xa7258867a6fe19ef, 0xa6e0305fa6bc9b8e, 0xa6b15d55a64dcd7f, 0xa6491105a61d8725, 0xa617ee89a5f9b1b8, 0xa5ed28f6a5db52af, 0xa58c7a2ea57b3e01, 0xa548abc1a51e4088, 0xa502d85da4d804a5, 0xa4af0c65a491ef34, 0xa45f52d9a43e3cc9, 0xa42d43a1a3e9248c, 0xa3b424bca3a04d7e, 0xa395123ea382deea, 0xa36f41faa3630331, 0xa2f59320a23f661f, 0xa231f209a2142b5b, 0xa1d83d68a1d505a4, 0xa1ce8bc3a1ca8d1a, 0xa178332aa14fe050], fw [0xb7f9f0deb7b06b9b, 0xb7af0477b79dc2ec, 0xb79a3a79b7830f9f, 0xb7758e81b6e201cd, 0xb6bd5475b6277d4d, 0xb55a6f88b5520833, 0xb5519c95b52558ef, 0xb502e148b4d37911, 0xb48ea886b438d6ed, 0xb401e47ab3d53d5b, 0xb3d1cbfdb3b46147, 0xb3966e0bb38ce9f8, 0xb361dd19b33bd695, 0xb2b7dbc9b2a958b4, 0xb25db737b1e5ecb5, 0xb1ca2be0b195d9bd, 0xb16c0e87b14d7177, 0xb1458a6db118bced, 0xb0c39eeab07ce10f, 0xb03bdf3bb01d9969, 0xb01a972faff85c99, 0xafc19340afa86658, 0xaf968d7faf7ea262, 0xaf0225b1af00f329, 0xaeffcffbaee093ed, 0xaecafd08aeb8e34e, 0xae9ef796ae7bae13, 0xae3e9ae5ada825f0, 0xad0278b7ac865652, 0xac3e5f54ac04d6a9, 0xabe4bdc1abb41d5d, 0xab7c381dab53c76c], fw [0xc34bf607c34898a7, 0xc3367eedc304166b, 0xc2e8ae86c2bc6542, 0xc262350dc257f1b2, 0xc1e79864c19a45d3, 0xc1674bdfc14ffac1, 0xc1165bdbc066b8fa, 0xc0570e2ac0461fec, 0xc0335f3ac029a29b, 0xc005d6d9bff326c0, 0xbfed71cfbfc0625a, 0xbfb5606ebf83957b, 0xbf6d65f8bf1e6621, 0xbed96525bed635a9, 0xbecf1944be95e6a7, 0xbe01631cbdcec9a7, 0xbdc06d78bda2540f, 0xbd723ffabd6b289c, 0xbd53a6cdbd29c985, 0xbcfe89eebca16cd9, 0xbc9e1af8bc8e76d7, 0xbc3463dfbc2eac3d, 0xbb83da54bb463473, 0xbae37a79baa063a4, 0xba8cca06ba5c01a1, 0xba0c2656b9d329d0, 0xb9c64760b9c0ccf9, 0xb9958f5bb93f081d, 0xb927ea70b90ad541, 0xb8f75f40b8e778a0, 0xb8e4d0c7b8e00fae, 0xb8c80a2ab86ba3ac], fw [0xcd16f8a2ccb92e18, 0xcc7debf4cc3f5fe8, 0xcc2aa726cbd3292a, 0xcbbca66ecbb69b57, 0xcb6f7f73cb50f3fb, 0xcb4364a2cae18fdb, 0xcaa103b4ca8c41c8, 0xca787ac3ca47cdc7, 0xca2b9ea6c9f6c389, 0xc945f7e2c91b8354, 0xc8b1bd58c88cddce, 0xc86e41f2c8572d65, 0xc7f50ff9c7ee95bf, 0xc7da4f6fc7a981b2, 0xc7737775c74713dc, 0xc71dcab9c6c49c71, 0xc6a626fdc67a9b36, 0xc665bbc1c665653a, 0xc65c4553c624452e, 0xc6234283c6213c4f, 0xc61911e9c58e1a21, 0xc58855a9c56dcdbb, 0xc5623a8cc54ca9bd, 0xc5432125c53d58ad, 0xc53c18abc5203520, 0xc49b4042c4978db2, 0xc48b03e3c48a502f, 0xc4658f23c4256765, 0xc3f5d49cc3f2c56b, 0xc3ea077dc3e671c1, 0xc37e8ec8c374edd6, 0xc3619a43c360ca85], fw [0xd6b36bd6d6717580, 0xd65c6983d6586f12, 0xd63b7f5fd62965a5, 0xd628202ad61acd12, 0xd5e012d5d56a744b, 0xd54da7e7d45a072e, 0xd4587fd2d41a4d0a, 0xd412b2d4d3f01dea, 0xd3a7e32bd3a164c2, 0xd397d272d323d899, 0xd2e18103d2d740fd, 0xd2aac179d2aa0be9, 0xd2a84726d299524e, 0xd28f6545d231e329, 0xd21fefaed21acfe7, 0xd1f02465d1d1426c, 0xd1bce87bd1818826, 0xd15e4d59d1367fe2, 0xd10c1276d101c3ac, 0xd0f9a8ebd0ed5e57, 0xd0e25a3dd0de588d, 0xd0bb39e7d0a15fd8, 0xd08cc747d0858b65, 0xd05e0f54d036120c, 0xcfdcc09ccfc6e1a4, 0xcf8c0e0bcf6eb0ef, 0xcf40aaf1cf3c63cb, 0xcf251cd3cf097746, 0xce927d2bce8f64b5, 0xce89c1f5ce5c9264, 0xce59c583ce2de258, 0xce1fecb4cd197626], fw [0xdfda2eaddfbc5f91, 0xdfb36711dfa24be0, 0xdf9d8819df83ba17, 0xdf1e9f53ded6a9ab, 0xded4e91cde879705, 0xde7825b0de613d67, 0xde0c7e51ddaae6dd, 0xdd94a74cdd7a9235, 0xdd4c7644dd32db77, 0xdceb50e5dc7db0d7, 0xdc6958bbdc57eb0e, 0xdc224a0ddc1c3fa9, 0xdbf905b4dbe00e6d, 0xdb96c9a9db7b2c65, 0xdb72f004db4f791f, 0xdb335339daf2d9c4, 0xdae275f5dac86fea, 0xdab34ea5da950fd1, 0xda92b01ada85588c, 0xda7e0f51da6bd43a, 0xda4c4eecda0bbc6b, 0xda0159b8d9a72307, 0xd929cefed91dbc0d, 0xd914be87d907ebce, 0xd9052ecbd89d3d1a, 0xd89208f5d85fdd0f, 0xd84ab78cd847f1f2, 0xd83b970cd7df35e2, 0xd7cda52bd7bc994d, 0xd7a00049d71467a1, 0xd70812d6d6f233de, 0xd6dad053d6d16e3c], fw [0xea2f5d5bea144f57, 0xe9c9146fe980f2ea, 0xe8f5f242e8c32e37, 0xe86d1cfde798512b, 0xe78cdfc3e784f95e, 0xe784610be75530ec, 0xe72a6b59e7276f17, 0xe71448c5e6a0d0f9, 0xe68bb964e677e209, 0xe6699bf7e6467c3a, 0xe625cf4ae621d995, 0xe616ddf7e612cd26, 0xe5fc0051e5f14292, 0xe5e65e2fe5af9169, 0xe5a377eae56a9f6c, 0xe548a903e512d666, 0xe4fe58ede4dc3ca6, 0xe4dbfb3ae4c61c42, 0xe4c42924e46bbedd, 0xe43f990ee3fef92e, 0xe3c85eb2e3c46229, 0xe38244b3e35a4b03, 0xe353251fe2f3e18e, 0xe2eeadb7e2c31933, 0xe2b2027fe2a2c618, 0xe2833298e22ef858, 0xe226a8ebe1d8343a, 0xe1c6d157e1b10893, 0xe19159bae17ca8ad, 0xe0bcfb87e09beff5, 0xe06308f2e0384527, 0xe0303b61e02a81e4], fw [0xf3e35602f3afe23f, 0xf37c36cbf377604e, 0xf36f360ff3455d7c, 0xf3301d71f2fe7a76, 0xf2d7e576f2afbdc5, 0xf279d9a2f24b75dd, 0xf1f37874f1d9b636, 0xf1a6cbb4f1562d5e, 0xf1207cf5f0ade283, 0xf098038bf08b7048, 0xf077bb85f060aab5, 0xf0363778f0110979, 0xf00cebdcefe71a49, 0xefe146bbefc03e16, 0xefa06f62ef936f07, 0xef8a5a7fef707563, 0xef4ad1c6ef43eac6, 0xef13df53ef08e7a6, 0xef02f42beefd33a8, 0xeee73834ee8e8bd1, 0xee82b89eee7734e6, 0xed49c8d3ed40628d, 0xed3fb955ed2edeb3, 0xed131ee5ed015bd0, 0xece8d3a4ecbf242c, 0xec6920f2ec2a87e7, 0xebfad286ebecc263, 0xebdc865bebd5d24b, 0xebcaa222ebc1ff25, 0xeb42c732eb3384cf, 0xeadd7f5dead21c9a, 0xea9e8d5cea944596], fw [0xfec8a2dafeb14648, 0xfea96265fe161144, 0xfdf8f04ffdf86fa6, 0xfdca1826fd9e842a, 0xfd8d5b03fd76841f, 0xfd4da025fd40c9d6, 0xfccdc661fcc8a140, 0xfcc7d75bfcbb7919, 0xfc787a50fc5c7282, 0xfc46938afc2772cf, 0xfbabcb23fb8e73f8, 0xfb78bb53fb78b3d3, 0xfb31ea4bfaf24d76, 0xfa9f7534fa7f60d1, 0xfa2d2d08fa0c3f4f, 0xf9d33365f9aba9cd, 0xf94edaf5f8f827bf, 0xf8e85c3ef8d4f270, 0xf8aa0eeef88e789e, 0xf8684f71f809fa81, 0xf7d2c6d6f7b367b2, 0xf7aa172bf772b7c7, 0xf7315b5af6d12c06, 0xf6b90635f6b059fe, 0xf695d52df6881a93, 0xf666fd0bf6446cf6, 0xf63e2ec5f62b90e6, 0xf5f1dc56f5e153bb, 0xf58ef842f579060f, 0xf548b96df4a53f56, 0xf488bc37f4307e10, 0xf41e5b62f402ea10], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffddb731ffb2ad4c, 0xffb0c593ff494797, 0xff3c5643ff2b9abd, 0xff2206c4fefa73c6, 0xfef31c2ffeddfdc1]]
def HTl7 : List ℕ := [fw [0xed03e3f0e952ae0, 0xe93ee580e1ff47f, 0xdbc06c70dab4d2c, 0xd9843060d8e8148, 0xd78f5550d568f86, 0xd43de070d3fa081, 0xd0bca540ce87b8e, 0xc6476ac0bf0536b, 0xbe4b2f70be19ab1, 0xb6a48780b322df2, 0xb2ad3d60b270718, 0xacdded40ab1afab, 0xa2d1fa10a009423, 0x9e4eb2909cd4f64, 0x9c756f509acb0b7, 0x9970c7b096d7363, 0x93ef56009184b9f, 0x818673907ccf700, 0x77ae81506b02387, 0x6862ac70672eff2, 0x564dd4a04d06571, 0x413726a040b83ec, 0x3b57b5b036a5dd8, 0x36731c8035807c7, 0x3480519033c6c35, 0x279c2b102784a72, 0x1cb828a0161d7a7, 0x14dd8f10129689c, 0xf204fe00cf0d97, 0x9717cb0069e9a1, 0x4a15ba00322ffe, 0xd4a7700074b61], fw [0x1c33a81a1c0a2bf5, 0x1bcc580c1b75c218, 0x1afb25be1ac34127, 0x193de7ad19089a37, 0x18bb5df1189e2873, 0x1862bc09180ee0dc, 0x180acf1c17eacefe, 0x17b2efd517a074d4, 0x173dae8e171f314a, 0x17185b8f16ff2acc, 0x16b3cc4d1677484b, 0x1608185915eef5aa, 0x15c5498315b7686b, 0x15a7043b14e8c470, 0x14b2ac1d14b10cba, 0x148a73241433c4df, 0x140b0c9813fb8a3e, 0x13b05e7a13af37f8, 0x13aa2bdd12da0dea, 0x12d8e3d2129a1b6f, 0x1284d5aa1275c602, 0x12042ebc1204065b, 0x11e431f811e324ae, 0x11a9d9ab116e6461, 0x1158856911379b45, 0x11306cef112ca64f, 0x111985e9107d8eeb, 0x103cdff210070b13, 0xff2267f0faf85ef, 0xfa84b760f9afb04, 0xf62b3f90f24adb2, 0xf2277190f0218c8], fw [0x27a91b6627933c6e, 0x2756c3052732e009, 0x272ee60526e8de49, 0x268dd1f626619480, 0x2660c04d2651ea6c, 0x261f3da626158bd2, 0x2607760525fd82ce, 0x25f9155e25b58231, 0x259e30c2255a22ac, 0x253d3311250afa56, 0x24e3563024d718b0, 0x24c0147e2492edc8, 0x247d0ed02476328d, 0x245a064f24338e8b, 0x243144a5242f5df2, 0x242353a72419a8e0, 0x23a012b8234e1131, 0x231a1409230e3666, 0x22fc4c2222a26ca7, 0x2296ef522296edf0, 0x22811544222b24e1, 0x21d92c5521a35d76, 0x2195b52f21033d70, 0x2097dbe620797528, 0x20660072204c702c, 0x1fee37841fbe0dee, 0x1f94d9bf1f6c6c54, 0x1f2597461edd1f69, 0x1e9d08a01e6286c8, 0x1e4aeb031e2a4c56, 0x1d851ba21d34cc3d, 0x1cfe824a1cd9c2dd], fw [0x346f55d333f587c0, 0x33d10e5633d00ad0, 0x338a412932cac306, 0x32b7306832572898, 0x324957fd322d546e, 0x321a676031ecce50, 0x31c254dc31b83a85, 0x31ac75e43197be39, 0x317aaab631556d80, 0x313dd1bb311d330e, 0x310d9af530e83d22, 0x30df5c0a30894346, 0x303b4f2630311a43, 0x302326a030126e24, 0x300db40e2fe19067, 0x2efa3eb02ecb042f, 0x2e7705332e576614, 0x2dedabdd2dbb834c, 0x2d6fc8092d452fb5, 0x2c886abb2c795d33, 0x2c4d7b302c2f7e2a, 0x2c1e10732b89b663, 0x2b73d76b2b669296, 0x2acfd5de2ab80073, 0x2aa930db2a94d21a, 0x2a6c91492a2bfa3e, 0x29a5617729985d27, 0x29900359296ed095, 0x2960675b2899eaf3, 0x2888a837287db049, 0x285f187d28525d6b, 0x2845293b27dc702e], fw [0x45e815304587cac8, 0x455d0535454224b1, 0x44beab9044bd8178, 0x44a9af5644a90754, 0x4495a79c448296ea, 0x445a63a843e8a401, 0x43e20c0b43c19a93, 0x42dfffbc427850c4, 0x4234288242251d4e, 0x4211d9d241c30dc3, 0x41a1a4b8419aac96, 0x413537c540f6f8d2, 0x40b5cc7440ae6a04, 0x403c9d18402a254b, 0x3fbea7de3fb8522b, 0x3f9893b83f7b5173, 0x3f1d7ec53f10f72b, 0x3ed167e93ecd1934, 0x3e9af2bc3e03bfed, 0x3d9ffc063d8bbd8a, 0x3d5f78013d041ca9, 0x3cfd146f3bf670fc, 0x3b7b8eef3b6679e8, 0x3b4a3bd53a251b77, 0x39ad622e3957022b, 0x3953a70538c21726, 0x38b032cc379efc01, 0x36ec65b436d686bc, 0x36c1a02136abc129, 0x3692f97036402fbd, 0x35c1ea79352dc63c, 0x350dba2c3498e7e2], fw [0x5730607457256faa, 0x5725044656ef97fc, 0x56aaa71d5623e4c3, 0x55e5b68c552c7d1d, 0x5517d6c154539f0e, 0x545305f3543d26fb, 0x541d0fd2540af618, 0x540730da53e9df8a, 0x53959043534ab4d3, 0x525abe9e525952e9, 0x5203630a516b1e88, 0x5089d79950505b41, 0x502012954f9df83e, 0x4f8c4e324f69b948, 0x4ec176484eb5ce3c, 0x4ea2892e4e90248f, 0x4e5960a04e3f9fc7, 0x4dda94284dcd9eef, 0x4dbd58f14dab7e87, 0x4d89640e4d5dab00, 0x4d54f3104ce7a225, 0x4c9fff214c3ea128, 0x4c1e21424b25a8c0, 0x4a9abe8b4a561485, 0x49fcfd9e49f4655f, 0x49f37e8249224c34, 0x491a1b4b48eb43e3, 0x4870248b4866ac35, 0x4720c1d0470bc1f5, 0x4708a41e46fe1edc, 0x46e0fc6246c5b6af, 0x46a0162b4695aa60], fw [0x62a65b2c62a5b997, 0x622051bb62197f3c, 0x61e089a161caaaa9, 0x61a0c05e618c3c55, 0x611970de60e203dc, 0x6080a57a5fa936c5, 0x5fa3445f5f8bcd28, 0x5f67efaf5f5e3920, 0x5f4388075f4140d0, 0x5f253cad5f0b050c, 0x5f09daf45ececfa9, 0x5ea6bd245e711a21, 0x5e34fd7d5db9a141, 0x5d9fe7d35d3d1fba, 0x5cdb04db5cbf7ac9, 0x5c7c4c535c3c3930, 0x5c0ceb8f5bb0f1d8, 0x5b8881b65b5e6b05, 0x5b4505015b1345ff, 0x5aedc6fb5aec1f75, 0x5a9716185a72f9a4, 0x5a624def5a43fa46, 0x5a29c6e159ef1a42, 0x59d03f2659c10dd4, 0x598db90c5977da14, 0x593c472f593b1d17, 0x5936239f591972b0, 0x58d7ff4758a53dbc, 0x58726f9c58663fa0, 0x5838345b58107d23, 0x57b5805f57a4bf81, 0x579a1fd75790a651], fw [0x7092ce8b702871a2, 0x6fc2a0a06fab331d, 0x6edfe98e6ec2e732, 0x6eb164c06ea76280, 0x6e3ea9736e0b54ab, 0x6e062cb76e048041, 0x6df575b36ddca5e4, 0x6d87fb206d7256e4, 0x6d2c62396d28125f, 0x6cf00b3b6c87bef8, 0x6c6b76076c3fb88d, 0x6c2f2de76c2e03cf, 0x6c17bb766c105b4c, 0x6bf156e36bdc647c, 0x6bcae5ff6b8e284b, 0x6b6d339b6b698088, 0x6b5926586b1faee7, 0x6ad9f87f69dc62f9, 0x69b612c468b5624a, 0x686879e0680d13ca, 0x67e6ce5567a6ae45, 0x67633e95671263e2, 0x66f2e93c66aad57c, 0x66a7682966550d1a, 0x663d9b8b66390c87, 0x65571d42652c84c3, 0x6526338f64b75c50, 0x6475442b643fd7fe, 0x643c6c1363e754e7, 0x63a41cea63a2ebcb, 0x636ea5b062f466d9, 0x62ee6b0762b874e6], fw [0x7d6f69057d520b14, 0x7d44db267cfc057d, 0x7cbaa1337c233c9a, 0x7c148e037b8fff81, 0x7b5818277b3c0e78, 0x7affda927af08ff4, 0x7ab966f97a79af20, 0x79dfb4d179701743, 0x7967f0d279628f05, 0x78d6fbfa78599828, 0x7816178277fda881, 0x77cf3fb477a9aec1, 0x76da3b9f767a4542, 0x765a0caf764b4e4e, 0x763b6fab75953ae4, 0x75915e7d7507f0b8, 0x74e342f874ddc149, 0x74aea76b7476205d, 0x746e15427469f0fd, 0x742503157417d826, 0x740d675073da1288, 0x73c4339073694b27, 0x735f7af973526868, 0x7310a93f72bec918, 0x72962b17723b693e, 0x720c2d3671e88195, 0x71e6795371bdbc02, 0x719172b2718fcbed, 0x71757763716400d9, 0x713bf17870fb3e99, 0x70f6418070b9d3f7, 0x70b6058f70ac9610], fw [0x87e6e6c687b1a829, 0x875f5355873a6af0, 0x872e11588713e5c5, 0x86f1be948675e102, 0x8637a3998621c4a1, 0x86066f4a85e3400e, 0x85c503f48533a12e, 0x8501a32d843df08f, 0x842e02838427ba95, 0x840380ed83feea09, 0x83940747838e62e7, 0x837dff998313a49f, 0x82dcfa6482b869d2, 0x82b5875882973cc6, 0x827059f7824ae708, 0x821936e4820596bf, 0x8204b03b81e08cc0, 0x81d2d04681b68aa0, 0x819a4938815ebd5e, 0x8131902b81314a34, 0x811e75f881118bc1, 0x80fe3b6380f8ad83, 0x80e85c6b80e677d7, 0x80dae80b80d9ccb3, 0x807ecfef80478a7c, 0x8044ec8e802f0d96, 0x800e816d7fe2f1f3, 0x7fa83d137f5ebe7a, 0x7f3f25cb7f0aa22e, 0x7ef379617ed3956c, 0x7e601a537e4b2484, 0x7e30e74e7da8bd8a], fw [0x96d1bf8396b9751f, 0x96824bda96824467, 0x96728a2b961c2a0a, 0x95d8422a95cc9717, 0x94f87d7794edf39b, 0x94d308ad94baa673, 0x9404ef619401ff4e, 0x93d4cb6893a759d9, 0x9339484992cc80d6, 0x92c43d6e91e5ac40, 0x91b14d4991af09b3, 0x918bb66a914bf200, 0x913ed52d9128f635, 0x90c69ebe90b2f754, 0x90714dc89036b6e5, 0x902d5323901b8137, 0x8fc55f348facf0d5, 0x8f192bb38f025c17, 0x8ee051a28e82e639, 0x8e80c5008e154101, 0x8d80abe08d4576a5, 0x8d4444678c2897ec, 0x8be7bf518bb7ba97, 0x8b73ec5f8b36bb2c, 0x8b025f0b8b01a433, 0x8aff7f158af7e0e1, 0x8aaff3178a874dbb, 0x8a686a4d8a4239bf, 0x89f5f92d89e2c06e, 0x8973e742896543d1, 0x894c1cd288f22052, 0x88df99c88834230c], fw [0xa69fbfe9a67b7b61, 0xa674f168a55544ba, 0xa502d85da4dfb80f, 0xa455f7eea386ad45, 0xa2b8a91ea221462e, 0xa204e415a1e3c9f0, 0xa1a21730a15e316e, 0xa0e086c2a0df6712, 0xa0a6338ba09a1052, 0xa083fd15a06e1e1d, 0x9fde24f69fda3a41, 0x9f6c98c69f56f48a, 0x9f25462f9f0f6737, 0x9eb617c39e8a4a0b, 0x9e5b05969deac799, 0x9db7ae309d9dc12b, 0x9d2b93259d1feb76, 0x9d0a4e259cc4ca91, 0x9cb0a6159c5109b7, 0x9c168ea19bb90fd5, 0x9b8980149b415e58, 0x9af35c109ad9cd7e, 0x9ab53f389ab1d125, 0x9a9f60409a870b92, 0x9a570a8f9a0f5173, 0x99cb6bfb999d0947, 0x999ae42999159549, 0x98dd9ed398ce4995, 0x98bb8c2e989dfc4f, 0x9839aac0982687e6, 0x9811839d97d5d7f8, 0x97a2113a97328f99], fw [0xb3b46147b39e824f, 0xb39e3d71b3991a43, 0xb38708a1b3626420, 0xb2cb081ab2be6a59, 0xb286043cb23b0ede, 0xb20c94a5b202c6ec, 0xb1ed9a86b1dd17e3, 0xb1451036b0f84e5e, 0xb0d5c24cb070bbb7, 0xb06bb2bbb03bdf3b, 0xafe457f4afe4378f, 0xaf968d7faf7ea262, 0xaf7bebd6af71e61a, 0xaf36fdeeaf1f6229, 0xaf00f329aefec37c, 0xaefd9964aead081b, 0xae9a7b94ae5148dd, 0xae49079aae3e9ae5, 0xae28bbedada825f0, 0xad9ae74aad9246f8, 0xad5d297cacb7465f, 0xacac949dac99f20a, 0xac72641cabae72e6, 0xaa8e896faa5ae953, 0xaa5474e9aa440379, 0xaa2f0b9eaa2ca516, 0xaa16c61ea9e171e9, 0xa9753292a950a44c, 0xa90d3120a88b75b7, 0xa8828b00a8017f65, 0xa79ce4fca769aea9, 0xa73f7ca9a6ec8e5e], fw [0xbfd5b196bfbf4739, 0xbfaa2d17bf744eb7, 0xbf654986beffb710, 0xbeb937f0bea191ba, 0xbe8ffa72be5df726, 0xbdecff1dbd9c583d, 0xbd5ce1e1bd4bee2a, 0xbd462216bcf28799, 0xbcd9fff9bcb4d2c1, 0xbc9d193bbc7192be, 0xbc438b04bc1aa1e8, 0xbbc76ca4bbc75e14, 0xbb7571b8bb6a29fd, 0xbb41086fbb0dc930, 0xbac1de1eb9ffbbca, 0xb9b8f242b9b5aa24, 0xb9a9d134b9a34e06, 0xb976a08ab95d1f5d, 0xb92bcc43b8facd69, 0xb8c80a2ab8bab863, 0xb8b6153fb8b22b32, 0xb8920eadb7eb0cf0, 0xb7e27b43b768b326, 0xb7353773b6e464f8, 0xb6bad31eb66b98ae, 0xb60c583bb5ffdac9, 0xb536e3cab512c434, 0xb4acc4e9b49d0778, 0xb47489deb4351dd6, 0xb433966eb423688c, 0xb417c577b3ea3465, 0xb3d99ffeb3d49029], fw [0xce7dd221ce5d10b5, 0xce368de1ce31ebaf, 0xcdff9daacd8920ba, 0xcd26a2a7cd1b7ba2, 0xcd0ac3d5cc9fc5e9, 0xcc966ecbcc9572ee, 0xcc6ba938cc68a88f, 0xcc430eb9cc3af10e, 0xcc32551ecc1f4af8, 0xcbc6a873cb81f8ae, 0xcb3cde83cadc7aad, 0xcace33a5ca89f3da, 0xca775b5dc970d468, 0xc9331387c91aa317, 0xc88d564fc88cddce, 0xc867d004c77f6753, 0xc77d3437c7664f94, 0xc73c05f8c721320a, 0xc71dcab9c6dd1b1d, 0xc6c776e1c69f4419, 0xc683dc29c67a9b36, 0xc65aedeac5851ced, 0xc5505814c4db7fc8, 0xc4a265dbc469decd, 0xc45508a0c4379632, 0xc40125c0c3cdd0f8, 0xc3b7f200c37e8ec8, 0xc300c2dac2b28788, 0xc1da37c3c1ca746c, 0xc195a97bc13bee52, 0xc138e7dac12fafe8, 0xc0b59d24bfeae0c5], fw [0xdccaa7a4dc9ff005, 0xdc74afb0dc224a0d, 0xdc0d89cfdba60687, 0xdb6e7ca7db5ab6bc, 0xdb589dafdb1cdfb8, 0xdaf61d7bda8e8d52, 0xda350bd0da2eecb0, 0xd9b1a302d98182a2, 0xd929cefed86e8701, 0xd84ab78cd8004d7e, 0xd7e8b1b9d7cda52b, 0xd71467a1d6fe88a9, 0xd6717580d613b790, 0xd5e012d5d5ca33dd, 0xd4eb1681d4740c33, 0xd44c5175d3e2e525, 0xd36c657ed34a6378, 0xd3032152d2e08896, 0xd2c404b8d2b40c13, 0xd237666cd2363fea, 0xd23515d2d226e6da, 0xd219f3dcd1cb6ff8, 0xd1672810d1527bce, 0xd0f56869d0ed3819, 0xd08b36aed0858b65, 0xd06fac6dd058b1b7, 0xd044f9b3d00ab0b4, 0xcfb76350cfac2e4f, 0xcf57248bcf44caf1, 0xcf40aaf1cf097746, 0xcefcbb16cee960f4, 0xced90ebccebd3c70], fw [0xeacef56beaaef00e, 0xea10be55ea0f943d, 0xe9e3a8a1e9c718e9, 0xe9c3bbfee9ac766d, 0xe97eecb4e977c9f4, 0xe93ab6c6e8b0642d, 0xe84ec8ace7c53412, 0xe798512be7827233, 0xe75ebdd2e7594a02, 0xe741a057e73e07c7, 0xe7293156e6e2c847, 0xe6d5cbdde6b802b4, 0xe6263171e5c1d59c, 0xe5bbd729e51c98f6, 0xe50cda94e4538a4e, 0xe41f2bf9e418959b, 0xe40a57ffe3e536bd, 0xe337e06be2618441, 0xe2266eede2084a05, 0xe1c7784ce1b0a001, 0xe19159bae17b7ac2, 0xe1297499e1140a6a, 0xe0eb9d95e0e944d7, 0xe0ba5d2ee0303b61, 0xe01a5c69dffe8703, 0xdfaebca5dfa24be0, 0xdfa0d653df8a4562, 0xdf5b8f47de98a81e, 0xde753f76de52d72d, 0xddf0238cddee7007, 0xdd7cda92dd3dd96e, 0xdd2fc11adcd6c30e], fw [0xfa6981d9fa34870f, 0xf98f0584f986ed04, 0xf978e471f7ea5c7b, 0xf77f4ca2f668afd8, 0xf5ec1277f5d64244, 0xf58540cff504409e, 0xf4c0f20cf4bbcc0d, 0xf406f122f3dc2b8f, 0xf3cddc1ef3c3827f, 0xf3301d71f32ca6ed, 0xf2d9d8c3f2afbdc5, 0xf156a5dff07da506, 0xf0792291f077bb85, 0xf061dc8df0495cce, 0xf03f4277f02cbece, 0xf0243658f00cebdc, 0xefa346cfef467824, 0xef459147ef19ff60, 0xef13df53eee73834, 0xeedc9bb5eed3c5e8, 0xeed1593ceea73ea4, 0xee7e087bee7877d5, 0xee745ef9ee4d9d74, 0xee3db0f4ee0fc670, 0xee0f64aeedff1e41, 0xeda57495ed7a6e0c, 0xed105e34ecd07820, 0xecab6937ec91f59e, 0xec49ba3bec44c827, 0xec11735fec0e384f, 0xebe7bd25ebc245c0, 0xeb954c89eadd7f5d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffed0ebcffc89ae3, 0xffb460b4ff7bd9a6, 0xff64dbacff132099, 0xfef31c2ffeeaed0c, 0xfedfcbd1fec9ecd9, 0xfea850f0fe9b71c8, 0xfe45074dfe44b488, 0xfe161144fdc48261, 0xfdb88123fd669654, 0xfcec329cfcb2d14b, 0xfcaf6751fc41aac1, 0xfc1277bcfbec0546, 0xfba23982fb78b3d3, 0xfb31ea4bfa94bf88, 0xfa7f60d1fa7e63aa]]
def HTl8 : List ℕ := [fw [0xfcec329cfc41aac1, 0xf4bbcc0df077bb85, 0xef459147ee745ef9, 0xebe7bd25ea10be55, 0xea0f943de9ac766d, 0xe93ab6c6e41f2bf9, 0xd1cb6ff8cc3af10e, 0xbe8ffa72bd5ce1e1, 0xbcf28799bb41086f, 0xb95d1f5db7353773, 0xb47489deaf36fdee, 0xaf1f6229ada825f0, 0xa67b7b61a2b8a91e, 0xa204e415a083fd15, 0x9eb617c39ab53f38, 0x8f192bb38637a399, 0x7ed3956c78161782, 0x71e8819571bdbc02, 0x6c2f2de76bf156e3, 0x64b75c5062ee6b07, 0x611970de5d3d1fba, 0x5b5e6b0559ef1a42, 0x593c472f58107d23, 0x545305f34c3ea128, 0x44beab9044a90754, 0x3f1d7ec53d8bbd8a, 0x3a251b773957022b, 0x317aaab62b89b663, 0x2b73d76b29900359, 0x2756c3051bcc580c, 0x18bb5df116081859, 0xc6476ac009717cb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffb460b4ff7bd9a6, 0xff132099fedfcbd1, 0xfec9ecd9fdc48261]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 6
  | 6 => 26
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x4ce024b4
  | 4 => 0xf26ce7e
  | 5 => fw [0xe745f824b266af0b, 0x8cad65d156eda644, 0x26ff042300b5b186]
  | 6 => fw [0xfeddfdc1f402ea10, 0xea944596e02a81e4, 0xd6d16e3ccd197626, 0xc360ca85b86ba3ac, 0xab53c76ca14fe050, 0x95cc97178d7ae2f5, 0x82dbbbe879d219de, 0x6de4496a644b2c6a, 0x5b483e90511c90c4, 0x463ff07b3b441ef2, 0x31f6cd1d276c7efa, 0x1e4291a214155d11, 0xc77b24300322ffe]
  | 7 => fw [0xfa7e63aa, 0xeadd7f5ddcd6c30e, 0xcebd3c70bfeae0c5, 0xb3d49029a6ec8e5e, 0x97328f998834230c, 0x7da8bd8a70ac9610, 0x62b874e65790a651, 0x4695aa603498e7e2, 0x27dc702e1cd9c2dd, 0xf0218c800074b61]
  | 8 => 0xfdc48261009717cb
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
def PTl3 : List ℕ := [0x33120000312]
def PTl4 : List ℕ := [fw [0x78330002, 0x3321003a224003b3, 0x4100373500018231, 0x74314004b30101, 0x22214002d3240045, 0x202012e33100d720, 0x5010b32500f03010, 0x6213003734000b, 0x5350004b323004f2, 0x40007313005e202]]
def PTl5 : List ℕ := [fw [0x26d23403a221602, 0x6621400f620601ac, 0x3210165201030573, 0x25623401d12040, 0xda20600d0206006, 0x324000c721600ca2, 0x10041532104b0206, 0x9520204d623503, 0x40325005325002b9, 0x36100a523202f820, 0x30199304029b2050, 0x3642500126304017, 0x720201ac36002022, 0x120322223036a202, 0x64221012832004, 0x97215007121200f2, 0x21401e5224041b33, 0x1de235022c2160, 0x16f20601d5234036, 0xd32401c8250026f3, 0x610311302003b216, 0x2b1204044525000, 0x2422101ee613001d, 0x224046f225038f32, 0x1039e34000cb7050, 0x23d253000f216001, 0x23200cf22104622, 0x6022236102c4221], fw [0x2224043136101, 0x5220305922030424, 0x2430209332011db2, 0x3020023000733210, 0x27e214059db4100c, 0x710057e361036d3, 0x26020730200bf320, 0x2e251046630401, 0x77240002c31504e3, 0x2500621201045832, 0x4033923100e23020, 0x26421301a135002a, 0x82320307214043d2, 0x4100852150186212, 0x1a132100a6b2402, 0x6524000ce31402de, 0x250003b21501d933, 0x1006831305ee7300, 0x28133202c920500e, 0x122101d131202972, 0x5003586400321350, 0x11705033836103, 0x6d3520299215028d, 0x2340061223028a21, 0x400cba1204983520, 0x38b3210011b24017, 0xa35100bd303044e3, 0x5104bf3250442241], fw [0x160204015e20401, 0x5a215039e35001bf, 0x205002131300a664, 0xdd21201c02510, 0x5d43200359240003, 0x2301012e22500332, 0x40049534103df240, 0x495351002c31001, 0x8205032134000fe, 0x21502ef20300cbb5, 0x2006422000eb2350, 0xad32300c0b23025, 0x335002f520601912, 0x3101e2350014b230, 0x2e6206007330402, 0x45205008d321026a, 0x25005cb32100b221, 0x5046220500c0b040, 0x9c235010f23000c, 0x932102a320600e72, 0x21014b2200231241, 0x2a9202000c33201, 0xa1304001a2500311, 0x31203ef214028e21, 0x300ba242023d2030, 0x39e32101f325003d, 0x5215017f32102452, 0x600122310003204], fw [0x1af36000a820300, 0xe360039c230032e, 0x2200201331007932, 0x3051522103f72500, 0x24220043a221028, 0x321501ac34001eeb, 0x23059924001ff235, 0xbf321062e73000, 0x903300111252006e, 0x23102f5205057731, 0x4054f20302b42130, 0x3b4250013c20303a, 0xa20400c0a1300a6a, 0x3001d422401a3221, 0x95332032323001, 0x8c321020332101c7, 0x225028c203013b31, 0x400cf252045fb030, 0x1a322501a2225023, 0x62020011a3004b33, 0x600011620057d631, 0x3d621201ee71401, 0x8923401bf2120210, 0x25101ea241017b20, 0x404f7234013e3310, 0x38820600cbb4200d, 0x4352016a20501682, 0x500c0b53041d230], fw [0xdc21300d121300, 0xb421000c922400a6, 0xb2100bc22401f720, 0x60055216016c2050, 0x379221013f241035, 0xd20501ab32103102, 0x1401a1330054f204, 0x30632101a132500, 0x8720501c32060089, 0x240003c23002b430, 0x4011db4002362500, 0x2ea31201d1302004, 0x4205047564000442, 0x34013921400cbb03, 0x275351001d22100, 0xe233003ba23002f7, 0x2140011640011db5, 0x4bf30201823300, 0x50fa0301ba25003f, 0xda03031130500f43, 0x30022322101f8362, 0x5e241006036002, 0x96205005036001a1, 0x306007335001eea0, 0x303ae21300292420, 0x85214022f33100a, 0xd313001a20101362, 0x13017124002c9212], fw [0x18230403, 0x9a34203c33200253, 0x360011a220016523, 0x5019f21601de2200, 0x2ed3130220240013, 0xc213013c20503c72, 0x500383240028c221, 0x2c32002b935100, 0x7622004342020249, 0x216016c206035023, 0x201a536002043300, 0x28e20301fd212019, 0xf21402c225000e72, 0x3402753320085216]]
def PTl6 : List ℕ := [fw [0x1a1360011b20500, 0x300000185214032c, 0xa04043620400d025, 0xa8a13029e2500, 0x1f824002bc360022, 0x12250048304009ab, 0x2001d4352013a207, 0x23000040420603, 0xb63600136234023d, 0x2040353221002221, 0x302b162504772400, 0x148340011b20400c, 0xa205001d000022a3, 0x4002c8a40006a203, 0x2c8b13014434104, 0x17b04012f234041a, 0x20700e1340012ca4, 0x202b1a600035a020, 0x602060094330015, 0x6221025a32402d23, 0x5030cb52030bb63, 0x32ca03001523001, 0x14230001636102f3, 0x314042436001a134, 0x11722100b43130, 0xc231004322002b, 0x172100aa31300592, 0x2101122240002000], fw [0x5e000004524003, 0x39205005c0000418, 0x2050359b63015f22, 0x5021f34002043040, 0x6e33001c2b60048, 0xfa60030ce0400cc3, 0x5000ec30202c7321, 0xe2250015264202, 0x3e20402b1b130055, 0x2dc635003970, 0x50155a53004f3010, 0x3cc321011920400b, 0x25000df33100a33, 0x120298a230046a50, 0x3964000f363100, 0x4600001323120042, 0x26c30401e435, 0x10040000014e2210, 0x3392040378221000, 0x1360016234002c73, 0x6201a0a600039a41, 0x1ef724030b71600, 0x3b000003a0000039, 0xee321031536, 0x31321028ea230, 0x16f31302e3370005, 0x5b61014323003273, 0x402b03400145203], fw [0x3ef605029032102, 0x5b250036c31501ba, 0x2040084213030c10, 0x2017fb610107a130, 0x753120191327029, 0xca14017fa5301f12, 0x520298a0102c8b42, 0x2dcb0102c8a6302, 0x5b240034a2040181, 0x203004f204016624, 0x155706014e2400, 0x30cb42030bb53018, 0xc203014a3210291a, 0x1400042030405304, 0x3a320503a320402, 0xca3500062204041b, 0x206039723201b430, 0x70333314016b2310, 0x2a9240042a320028, 0xea50043e360016aa, 0x53013a20302b1a63, 0x6700001af20701, 0x6835002097100258, 0xa6003ad35001a072, 0x396b500023b600, 0x630000378226009, 0xf204020335102e43, 0x62001f250028a305], fw [0x10520401d732500, 0x21312020036003b6, 0x3700484b60023b21, 0x600b2000008e3020, 0x46b120357205030, 0xc50102bc35002e7a, 0x300a7210025a352, 0x1e634001ab20701, 0x7b20400b3362041b, 0x204004323000a200, 0x2b92060055b400, 0x2e1240049760600c, 0x72130104330009aa, 0x5200c4230009a000, 0x31537001fd22001, 0x4022102ff3500093, 0x30b51030cf1, 0x202e7a24024f3500, 0x1a0a420002a20021, 0xa3700060204030b6, 0x14021e35001fc314, 0x256b61010971600, 0x8d000013630400b2, 0x21200b2612024136, 0x1340032ca050, 0xb30402dca61030, 0xa6350238362018c2, 0x400a8a1203ef205], fw [0xf1220029a35201, 0xe82060107b620146, 0x22300b1304014322, 0x402c6a6003da3040, 0xb2a0301d436200e, 0xc21301dcb6102c86, 0x50169a40003bb50, 0x1dca52011520601, 0xe431701002130408, 0x350029f330017d25, 0xce2240359a210, 0x359616007224000d, 0xd23203aa24000ca2, 0x21001c2500432206, 0x258620047330503, 0xca12012a240030b, 0xa230241340003620, 0x401a2204019e2500, 0x158631000020100b, 0xa22100c022401333, 0x400256b51003d204, 0x45315016232101, 0x25231014a30501d4, 0x327035323000a932, 0x10002b2300c82210, 0x16320500c2000019, 0x72500359b5301bea, 0x530328750046b231], fw [0x11e3030359a2300, 0x2a24000703210055, 0xb6300c2b0300f124, 0x20336101873300, 0x50b2303a320600c, 0x52030356312021e2, 0x1301ce710021b232, 0x2d8b6000d023000, 0x8a204030cf1502b9, 0x2040042b6200cc34, 0x40b62030b6100, 0x10821003b5326010, 0x6210001db6001002, 0x4024b205003bb63, 0x209a63003ab6201, 0x9a22100d0204032d, 0x31201023130359b4, 0x1005833200cb3120, 0x2a834001e436101e, 0xa30500af22103c5b, 0x4023b2170000205, 0x30b63032735001, 0x3351039e22103ef, 0xb230203317030b71, 0x300fd212002a2500, 0x1662200283215013, 0xa221049225001ec2, 0x1200f500001ec206], fw [0x39b610258a2302, 0xe4320019b2250129, 0x2210415302011b20, 0x7014436102f22210, 0x4053500238372003, 0x5a040045241037a3, 0x4025a327045e250, 0x1da21202fa30400, 0x5cb50020f612030c, 0xe03006532000e035, 0x18125000013300, 0x33010129223028, 0x3217046920504692, 0x4030ce050405370, 0x41b23103e131201, 0xc723000af3150112, 0x2210238320041761, 0x5026863001222310, 0x973140067b13018, 0x920300b535003c5b, 0x1402383210444304, 0x2fd324009034002, 0x2c232030ce42001b, 0x212008b350005920, 0x40485305043e3040, 0x323a2501b6221030, 0xc105003f304030b6, 0x16020520400a8b60], fw [0x6220503b634003, 0x8aa25021b31201ec, 0x20300c9303030ce3, 0x2005b20500ce3210, 0x18333000d5321044, 0xa34001ed340019d3, 0x3001c722400ef321, 0x32362102f136000, 0x2f31200a8b620071, 0x22101b361201ab22, 0x1005f20303782060, 0x27d23402eb205042, 0x4370036125201a22, 0x2100572030053212, 0x2df33203fcb5400, 0x2232303352300123, 0x360030b715025a36, 0x2019520400692210, 0x92b130055b50011, 0x5204005f206005b2, 0x140107a6102ae204, 0x248305008db6200, 0x8f240002a26003bc, 0x3600046b60004725, 0x11933000ce3040, 0x1c0321009820503e, 0x5a030417716018c2, 0x2101683400342262], fw [0xf936002b8a1300, 0xf3b6300e22040057, 0x20403a320701fd22, 0x502a336100a52140, 0x39a340039a262019, 0x9204031020600213, 0x43040ca020218304, 0x29a362007e36000, 0x92702005f2230399, 0x32001e725002a923, 0x401da213007e3040, 0x952310114312032, 0xd30500c123000f73, 0x32017e35102f9330, 0x19b243001523101, 0xdd21402a0a5302cb, 0x2030029330028b24, 0x1de22103422210, 0x3ad330023e207001, 0xa30201bba0300e93, 0x1201720000155640, 0x285204042220402, 0xd023000f93700035, 0xa06030f30402a331, 0x701aa321015f2210, 0x3b2302002630103c, 0x5a24024137003563, 0x5029a32703fc636], fw [0x42f35002e621401, 0xb620500de20603e7, 0xa24012224001c200, 0x469206020e2230, 0x1db52003223700a, 0xf20201e635000873, 0x50038a626004e243, 0xa6321005722000, 0x556150342252004a, 0x204024a340013e32, 0x1008425202213400, 0x487350030c500002, 0xb221005e60503782, 0x4044730402d6213, 0x8432303b635000, 0x9d301032873001fb, 0x20502a220401a722, 0x302ca340009c2040, 0x3fca2402b8b5000c, 0x52070055a60006e2, 0x4043e3500217324, 0x10021203e233200, 0xaeb60020b2500497, 0x640007a210011522, 0x1032737001556300, 0xd026000f371501f, 0x4232008933000662, 0x500334215009ab12], fw [0x11326025a33001, 0x4521200ea30100fd, 0x204006f21502f1b0, 0x5026522400357210, 0x8220400a630600b, 0x2a12011d21200d02, 0x700b27240050b64, 0x29920302ff21303, 0xd522000322320016, 0x332009d212012cb1, 0x20062236036e2310, 0x2c92030334217017, 0xfb41015d32101dc0, 0x1653140336305, 0x24625001fd24300, 0x3720401556500010, 0x303005a225005923, 0x502b920702e13300, 0x460b600056235036, 0x43500372305005f2, 0x2100542320018312, 0x36124200f5b6100, 0x5561400b271600ae, 0x71003ff20502e335, 0x732000e42120, 0x19b220010971401d, 0xd23203efa030023b, 0x21038432002e3360], fw [0x424305030aa6003, 0x2a3710023b51022e, 0x213030cf0500f5a6, 0x200f5720024f3300, 0x2a22600158715001, 0xdb42042b3400023b, 0x1039534001ee350, 0x158b63035b20400, 0x213020155b230028, 0x33003e7626013330, 0x5019931500026360, 0x1527250167312039, 0xa25201823050329a, 0x5301af2060321226, 0x2bc33001f120200, 0x83236034332402bb, 0x314046e35000ec23, 0x202b220400e03400, 0x25d2050035b13031, 0x4214002e32001432, 0x21011320602a2230, 0x20400de20402, 0x9860601fa207004e, 0x330022124301c9b6, 0x5222103b92040, 0x21325005eb53003, 0x7205010b21203f83, 0x400074225016a640], fw [0x136306003b63500, 0xbc203003a6250207, 0x24000de221001220, 0x402f1b03005b3720, 0x2fc31200a6304010, 0x9715004120200602, 0x501212210030635, 0x9820700b2b6300, 0x50b1400ce226045b, 0xb60024c21000aeb5, 0x3017fb2301fa2040, 0x36321301ee33000c, 0xa22500a8b5300c72, 0x3017fa21005f204, 0x173715035530400, 0xc42360042b53000e, 0x23000c1237008b30, 0x4022530502803210, 0xc0221014a24100b, 0xe22101462140035b, 0x630173a6100b9226, 0x93b63000020603, 0x71330006420300b0, 0x22502ae250021931, 0x2006135000ac2260, 0x1683700497240003, 0x23500497a40002e3, 0x1204163050135203], fw [0x41a20400f5b5300, 0x9360602f832100bb, 0x32100213140092b6, 0xb33430023a610, 0x23e20501ceb6002f, 0x222402e620501c12, 0x2101beb230382204, 0x3e963001b436001, 0x2206000b3200067, 0x63201bbb63032623, 0x2003ba60001da620, 0x143120008320027, 0xb33000b272602a22, 0x50003825003d2302, 0x5c636000c22101, 0xb0b230424340017f, 0x64001fa205005563, 0x5009a320041a2060, 0x3602040014314005, 0x636002431003ff2, 0x4002e330026f207, 0x2c20400b920400, 0xc820304892040165, 0x2310164231031020, 0x500ae6050063b420, 0x289305005eb13012, 0xa301046920700c2b, 0x640098206030cf04], fw [0xf5725010761300, 0xd31300ed303009f, 0x20300b2b53008d62, 0x50092712020f7020, 0x215320011d206009, 0x273000aeb4300032, 0x50038aa2000b3372, 0x3c4a63031cb3101, 0x38321004d3210007, 0x312030cf030050a2, 0x403df34000a2b630, 0x1a20403bc350016, 0xaa60032122101152, 0x2500323210030a61, 0x328614030ce0201, 0x9b630107b530378, 0x20700e3314003574, 0x10002b600042a630, 0xe3330008d631013, 0x33700093b1300113, 0x3000313040026332, 0xe0360011322101, 0x72a4001592100090, 0x3700209b04016320, 0x401c9715008e3300, 0x2542050001370030, 0x43400439330020c3, 0x300d530303a2a42], fw [0xf934000f5b4301, 0x9314010832500a6, 0x210000b22002d8a5, 0x37221040a3400, 0xc93500331340014, 0xe250002f25100e33, 0x5204053600257321, 0x48736000c263600, 0xb32100ec34303e4, 0x20400bb320032124, 0x3008530301892120, 0x3c933001ed220002, 0x2212018625201033, 0x32009523001cd330, 0x4b32102c664003, 0xaa25003d23120002, 0x70101fa206029f34, 0x1372050209b230, 0x2f1b6000a5352024, 0x9312000324003813, 0x4006c3210138330, 0x7530200cb35003, 0x7520501f42150200, 0x34000c2b14002d33, 0x63a6200677300, 0x10a304005ea6303e, 0x63020046a6202be2, 0x1300c03500005204], fw [0x169b63009733201, 0x2c640011b20600c2, 0xa24040223001d222, 0x100b2202005eb600, 0xb26020487340025, 0x8b63013830401152, 0x502f174000d7221, 0xa6350015eb5204, 0x672170376224016c, 0x205006020700b2a1, 0x300aea63026a2500, 0xbb33001da20500f, 0x363200a134300a2a, 0x2302d53040039a60, 0x109b53016720501, 0x7b4301bf330045a, 0xa030256606002432, 0x10171213000c2020, 0x42f34000e037001a, 0xf204045120300532, 0x300953040016315, 0x93a23044c20403, 0x72360000e225004b, 0x251015922503ae25, 0x23d205043e3070, 0x29523001a2206022, 0x1220004c31202ca3, 0x30004121200e2260], fw [0x1bd206041a20500, 0x7f33200222520035, 0x75103c5630046830, 0x50432204007c3400, 0xb53400323220009, 0xb251009261600163, 0x71029625003ad340, 0x29cb6000f5a6303, 0x2f225024222100a3, 0x303020e210045620, 0x3030b606040c6400, 0xb2a02008c332026, 0x9312012334001da3, 0x4001c2300217312, 0x32c20601b430401, 0x4630502e62040035, 0xb160130204019330, 0x30194206017c2200, 0x12c630013e325017, 0xa3050031350009d2, 0x200073300175b62, 0x140203016832101, 0x5271300082400098, 0x2040307312031b21, 0x731001443320, 0x31cb0103e1340001, 0x1321001020401213, 0x3204182070304360], fw [0x1f02060173b5300, 0x6524000143250332, 0x250008e312043730, 0x4015863201273320, 0x9ab3002c6b6200e, 0x126100ec21202422, 0x2503ca24000e1321, 0x315350003322102, 0x6a23003d72320328, 0x716037e2300169b5, 0x3020030701083310, 0x2bb204045e240023, 0xb21500d825200c72, 0x24019e240015c221, 0x1d720601c2b1302, 0x17303019f313005f, 0x205017e332029624, 0x21a30601f03430, 0x1bbb54009032101d, 0x20402c135002e33, 0x400121250037d320, 0x406410093a5001, 0xb0b6403802320085, 0x321026a204017033, 0x258630046e3400, 0x109a230349232028, 0xa24001023240107a, 0x63010020301df312], fw [0x23e20600ed32101, 0xde314005f207009a, 0xb6000ab2300030a4, 0x10148321003d2050, 0x1d6050111221022, 0x20603a620702962, 0x600168360007e313, 0x235332003e20301, 0xa0b5001a1307032b, 0x2040018302001223, 0x1041c20403523040, 0x16c3520190350041, 0x2220009a72002243, 0x50005b30100b2725, 0x31cb0200f210000, 0xa214016a63201d7, 0x203021e3300291a1, 0x2005722400f93050, 0x2602500197203000, 0x4213023223000163, 0x41045532000af204, 0x46ab010002a5303, 0xbc340035e30201f9, 0x225011c32102b920, 0x5016035103742200, 0x404221030cf02039, 0xba040175b5202243, 0x3001f120602d8b03], fw [0x2502140175a1200, 0x4f214024f215004e, 0x24500c6232002f23, 0x2044c25000313600, 0x2a2120420340030, 0xc10001b0636001f2, 0x3000143430022243, 0x42a02015324000, 0x3d234003c23400f5, 0x724001733001f032, 0x5000d3240169a230, 0x3aa3201b4350003, 0x5a5201c2b5302bb2, 0x501e637000c5206, 0x392204021a30402, 0xf176001a062101bb, 0xb1400a6370011520, 0x7002f24101ceb500, 0x30a430067706003, 0x5a05033c32001183, 0x21015ea62002c214, 0x30cb03030bb0400, 0x207022f3300016, 0x3010487370023534, 0x1003130703713400, 0x32362001b0b14017, 0x272003a2a6001703, 0x1200412030136313], fw [0x22202028623600, 0xf3241020710100f1, 0x2510006205040420, 0x7018a32100f73700, 0x13500359b04025, 0x66400078214023d2, 0x602c22500297221, 0x17d2310035a0300, 0xe125100543210066, 0x21201efb43009730, 0x1006d21403883200, 0x275225023d207006, 0xa213044436003723, 0x4001ce6160068221, 0x204350037e25000, 0x67a53002d34001eb, 0x37003a620403efa0, 0x502f425004742300, 0x1dc620026e205037, 0xa36000a2b2001302, 0x60188204016e321, 0xc1305005ca4302, 0x66214010235200aa, 0x301005920600c275, 0x26023600a53010, 0x45c35000de205012, 0x223000552230055a, 0x2301bb6350064204], fw [0x1e6360015f31300, 0xa520600a7213044a, 0x3050298b63009035, 0xc230023b2140, 0x9722401d1204001, 0x1240000e2400055b, 0x620003230046db03, 0xde207013336000, 0x9036002bc30402f4, 0x2300025321010336, 0x100f363001562300, 0x92a53019820401d, 0x4342005562303ae2, 0x210257304004e225, 0x1b6204008424302, 0x9c214029c6140113, 0x2050089340007a33, 0x1bba6402413500, 0xb26230078312029, 0x722601b0a0103c4b, 0x4005cb600019313, 0x1c7221023333000, 0xf561500a2a5001ef, 0x615034634003a620, 0x50042b130175a040, 0x1b0a2400c5204009, 0x43210155b4102353, 0x1500912100155716], fw [0x1e7212011320702, 0xc8b5302e02150109, 0x72002f835000ce22, 0x2b225003c12120, 0x2f21003d6305013, 0x521203c720601342, 0x5200b26060194324, 0x2b204040c24004, 0xca400109b10000d, 0x31202d023202b8b6, 0x31534002c32030, 0x5b31300f5623037, 0xc305003e22001e43, 0x1400b330200cd221, 0x1efa6300ac20400, 0x6620200a43050404, 0x204022f362001132, 0x1dcb0302b1b530, 0xc2b6100fe32100c, 0x2a53004062103782, 0x50155a2101cf330, 0xe22300323a2004, 0x543040328b0401cf, 0x32100ba225032621, 0x5044d20403b32200, 0x240321015eb1203d, 0x312000520302b72, 0x35005722102b4226], fw [0x67616010f23101, 0x236200513010375, 0x204032c606010f23, 0x10c24004612050, 0x303225012c620029, 0x8b53016033201696, 0x603fca04045c340, 0x46e330025624002, 0x56a40035230601af, 0x2050070240047c20, 0x4001b20200242200, 0x2b63320086321000, 0x5221023835202003, 0x50270362029cb50, 0x1d0343021a35000, 0xf364100fd21403bc, 0x3700245321018335, 0x28637001023270, 0x327306011120402d, 0xcb5101a130502fbb, 0x6002f022500f1224, 0x3da350005824101, 0x9324004042050103, 0x34100f430402c130, 0x400e322102c32130, 0x7c22003a6206032, 0xca06024536203643, 0x30028321400e1241], fw [0x1f126, 0x20050a0300412040, 0x451250013f31202e, 0x7a0400b620502a22, 0x700193030489203]]
def PTl7 : List ℕ := [fw [0x6a50002450000, 0x1c7060021604000c, 0x30400333210024b0, 0x2001bb300020f400, 0x107060001321002, 0x3a600024f300011e, 0x6500010000022630, 0xf6400017a7100, 0x100003db500011, 0xf04001bb70000eb6, 0x1002b1000031b300, 0x347400020e62002, 0xe21000f230000fa, 0x53000ea530004a30, 0x6100001ba3000, 0x413200004b60003d, 0xb700015b70003fa7, 0x3f6050041a700, 0x177700021631000, 0xda53001d704001c7, 0x3001d6170040b70, 0x6704001c62600, 0xca2300437030018, 0x60700266050016a2, 0x20506001ba310, 0x187030000000002, 0x7b500027b3000173, 0x4002d100002d707], fw [0x29b030045a7000, 0x400000245060012, 0x1040040603000fa6, 0x10013a5000030000, 0x10603000fa30001, 0x14030020101000cb, 0x600024f620020e41, 0x11105002f10000, 0x396060024e430041, 0xb200016b40000200, 0x20f420020a600, 0x1bb600022506003, 0xeb5000153210011f, 0x1500066030018704, 0x20f61003220300, 0x2361500372040017, 0xb2100114020011f1, 0x3002fb04001c7250, 0x11f32001c204001, 0x1e420013b710020f, 0x32000db040017360, 0x17b600021a7400, 0x22e430010a530020, 0xe300004b70000270, 0x60036a700034b400, 0x226250017b70002, 0x16050028500000d3, 0x21000fb51000f221], fw [0x11104001150400, 0x35000009100000e, 0x6240020f45001150, 0x6002d6050022f320, 0x10b70000e604001, 0x9a700017a63003cb, 0x60000da300018713, 0x6707001c20300, 0x1910000115050027, 0xb70001bb21001860, 0x3001c221001ca210, 0x24e400006b21004, 0x56060029a72002d2, 0x30025a740024400, 0x13b51001572100, 0x17b500000704000f, 0x6300024a62003260, 0x3000fb70001db050, 0x16a420009b60000, 0xd62400173300022a, 0x6000216210028e50, 0x4b200015a4100, 0x13221000cb04003e, 0x6060045a50001c10, 0x14a41000ca600, 0x22e620022e25001, 0x3a530011e62003eb, 0x700012a310014105], fw [0x41b40001c60300, 0x33b40002b6050024, 0xe52002d603000ca7, 0x24101002f6300, 0x2a40003c730002, 0x4e41002064000237, 0x40020e400034b30, 0x8e040028e1200, 0x28e26001ba530005, 0xb300043b40001aa5, 0x200231050029b520, 0x17b30003db30003, 0x1b70003cf04003e7, 0x60020e600028e30, 0x40a030024f6100, 0x2ba030013a210004, 0xa100014104002210, 0x5000fa410028f300, 0x29b420022e45000, 0x201000060100121, 0x3000cb500017100, 0x2e6040011e0600, 0x22f42001fa400019, 0xa520011f02000600, 0x24f420000b230, 0x27a130022f65001, 0x1f36003960300392, 0x50011f650018a51], fw [0x18604001d61300, 0x1c62300031020008, 0xf510020f630004b1, 0x8e240004b720, 0x32a70000fb41000, 0xfa510006606001fa, 0x4200266060040b40, 0x32604002660300, 0x4070300273300034, 0xb50001f7210024f4, 0x50013a4100437400, 0x1ba610029706002, 0xb7030037100002f7, 0x4001b7300028106, 0x8e250028e4600, 0x2b720020e150000, 0x7070025704003ea7, 0x76050028f420, 0x1ea520011f03001, 0x67060028f160022f, 0x410028f400002602, 0x1c713000840400, 0x28f32002c7030035, 0xb70002e605001d21, 0x3001da13001c2230, 0x1ca23001bb51002, 0x11000017b040001b, 0x2300196030043b70], fw [0x28b50001773000, 0x297030020505002f, 0xb500044a50003db6, 0x3db40000e7260, 0x6040008b60000, 0x7b72002122300272, 0x200021a23001ba41, 0x19a400022e5100, 0x2a7060006b230035, 0xb300034340000630, 0x30028e600005b710, 0x3c500000d721000, 0xfa210013b500022e, 0x6000017040006b03, 0x28f45000932100, 0x20e05003cf050015, 0x70300017210011e0, 0x20020630001f1000, 0x2d7170028b60000, 0x8f24002f7060020a, 0x420002221001fb40, 0x2fb300020f2000, 0x2040300201050011, 0x10000376070041a2, 0x24e0500031060, 0xa210010b72001, 0x776000007150024e, 0x320040a200020f65], fw [0x27a20002d20500, 0xab720035100000e, 0x350000eb50002310, 0x40024f400008e640, 0x24f650013a40002, 0x4e600022a4200366, 0x60033b500017350, 0x7060003a3000, 0x670300244020024, 0xf630022e200024f3, 0x200224030024e420, 0x2f7260022101000, 0x85010009b210024f, 0x600001a600040203, 0x97210013b3000, 0x41a400008e200000, 0xb740022f61001d70, 0x7003eb40003eb200, 0x2f6040020f31000, 0x9b720020f1500081, 0x60001b210020e42, 0x20104002050400, 0x8f410022f630002, 0xa210024e150013b4, 0x1002570600205010, 0x13a51001ca04000, 0x81020018100001c6, 0x5000fb31000eb21], fw [0x28105001472000, 0xb6400446300022, 0xf35000f7060011e0, 0x30022f510022e420, 0x221040028f15003, 0x7a0600225040005a, 0x40000fb73000eb73, 0x433400005a5000, 0x22505001cb71000e, 0xa71001c6060008e6, 0x10028f130013b310, 0x16070001b10000, 0x1730001bb41001ca, 0x300225010027a52, 0x1ba51004370500, 0xa0400343210024, 0xe12000eb70000e70, 0x40016a30000db730, 0x26a530016b30000, 0x1b140025a230022f, 0x30000c100000cb73, 0x28e65001820300, 0x321000010604002c, 0x6030008f04002062, 0x2440300007170, 0x13a610023a31000, 0x4b30002410500212, 0x30008f600021623], fw [0x23705000070500, 0x20f600016605002d, 0xa06002ca41003c10, 0x1b740004a200, 0x2ca40000e750002, 0xe100002f6240027b, 0x600002a50001fb70, 0x6617002ba2300, 0x16b70002e6030000, 0x6020013100003d10, 0x34721001ba710, 0x4b63000d706004, 0xa40002560400376, 0x300006370010b73, 0x4a500040a5000, 0x24f310024f15002e, 0xa70003ce05002aa5, 0x1002e6060029a520, 0x241040024504000, 0x3b51003ea400001b, 0x500020e200024501, 0x28a42002b62100, 0x231030007a700029, 0x7230007704002d20, 0x7002160300307100, 0x284030024505000, 0x9a400001b040019b, 0x500002b130001a50], fw [0x3b410005a7000, 0x35b500002b400040, 0xa700009703001fa6, 0x121060008b510, 0x7b630011502001, 0x6a4000021000002b, 0x63003e6030006b74, 0x44b040015b7100, 0x33b70001ca70002b, 0x604000e1000031a5, 0x3001f32100096030, 0x111010000a24000, 0x2b5000146100030a, 0x41001fb500011f52, 0x5b62002fa2300, 0x28f3600456040028, 0xf6500016310028e4, 0x2002f304002c6050, 0x287200028104001, 0x3b700028504002ab, 0x40002a7030011103, 0x11500003010500, 0x2e221002ea21000c, 0xb7000285060013a6, 0x2d607002a7070, 0x1bb310006616000, 0x8e010028505002da, 0x630028e40003ce30], fw [0x1b7210033a4300, 0x5b520040606002f, 0xb70000c604001870, 0x600002040011e120, 0x17750000bb62001, 0x1406000ab6300407, 0x6000e3210005a30, 0x2603000fb4000, 0x2510000366030033, 0x100001fb210035b6, 0x3f10000322230, 0x32a230004626003, 0x104000175000011, 0x2a700001304, 0x41a500028f2000, 0x77060011a02002e, 0x6210001a240027b4, 0x1d30300187160, 0x28f60001b100000, 0x9b63000310100114, 0x182210028e20, 0x2621000133000, 0x241000004b530043, 0x100000eb60001060, 0x60003b600031a600, 0x11e150009b70003, 0xaa02002da0400101, 0x437060022e40], fw [0x3ea50000850600, 0x9626002ca70002b, 0x203002c6060004a7, 0x3ce600008f610, 0x311000007604001, 0xd100000e72100007, 0x160024a400011401, 0x9b130005b2000, 0x86050007626001d, 0x7050032623000fb0, 0x1000eb6400063500, 0x6b500008101000, 0x663700176040004a, 0x7300441000018a03, 0x6750002a10000, 0x10a500013240001d, 0x7030005616000d72, 0x6004423000067210, 0x4a400024e30000, 0x3a610008b410011e, 0x140007b530011f43, 0x10703001862100, 0xdb140001b300029, 0x100000f1000005b7, 0xe3300006b640, 0x29303000cb64000, 0x2a730029b400028f, 0x50003ce04003ea03], fw [0x2b221002ba2100, 0x2b6030009a730005, 0xb60003aa41000fb5, 0x12b52000c6360, 0x6060039b71002, 0xda03000e73000407, 0x200027a700006706, 0x39a63003fa3000, 0x396070020705001c, 0x7040001b07000135, 0x372060029a500, 0x39a040008e60000, 0x8e050011b620038a, 0x420037a530044604, 0x36a43000a62600, 0xdb6400352230035, 0xa230008a61003960, 0x40007a73003e7030, 0xcb140006604003, 0x6a400003a500006a, 0x2400031050034b70, 0x44a300034b2100, 0x1bb4000112040011, 0x604000e3040005a7, 0x2000bb520034a630, 0xcb30000ab03000, 0x4a600018613000eb, 0x300019a500010b64], fw [0x31b400041b6000, 0xca7400006070019, 0xb630010a70001770, 0x40011f050008e410, 0x6140022f40001, 0x8b73000810500376, 0x60041a600007606, 0x35623002773000, 0xd704001d706000b, 0xa720016606002610, 0x17b74000aa730, 0x10b140007702000, 0x5a600009b50002d6, 0x4000f6320021706, 0x3ce52000e63600, 0x221000008f65001b, 0xb50003f640001820, 0x50015a400025b700, 0x186050019606000, 0xf1010011f460021a, 0x700008f200005b40, 0x1760000fa4000, 0x15b63002ab500024, 0xf0500341000032a0, 0x30014b6200077030, 0x27a60003ba42000, 0xdb30000d631000fb, 0x61002b606000eb14], fw [0x9b030010a7400, 0x1363600016040037, 0x605000f621000d10, 0x1410200126150, 0xd606001db74003, 0x3b72001cb6400131, 0x1000c7040007705, 0x337210024f0200, 0x16a700011f120012, 0x1020022f200011e4, 0x30015b5300136400, 0x20f050032605001, 0x4b520002b7000093, 0x30013b010011102, 0x33b30003cf0200, 0x12b42000eb520017, 0x321000fa71000ea7, 0x4001ab030021a030, 0x3e2030027a50000, 0xa130004b50000db, 0x50003cf35003cf54, 0x5b500045a0300, 0x3c400003c101003c, 0x5010011b52000eb0, 0x4003c505003fa420, 0x3a104000db52000, 0xda740010636003c5, 0x400186060000a03], fw [0x10b50001570600, 0xd604001d3050027, 0x2130003104004271, 0x13a7100417200, 0x1ab630002a52002, 0x10000361000012a, 0x620019626000fa31, 0x24b600015b2100, 0x1b3210018a210018, 0x6170006321000f25, 0xfa500011a120, 0x176370001360000, 0x1b600017721001db, 0x3000fa700019b13, 0x9a600027a3000, 0x16b20000db21001e, 0xb730009a50001662, 0x600376040037a040, 0x216060018b63000, 0x8e210033b210001a, 0x630033a410026607, 0x1c604000c32100, 0xcb2100156160017, 0xb140031b600041a3, 0x22e3000267040, 0x115010017370000, 0x1307002762000146, 0x160035b400028100], fw [0x151000001a3000, 0x84010008f620012, 0x1050020f41004510, 0x8f210011e050, 0x34b600007603003, 0x9a05001c6210029b, 0x70003f240003fa40, 0x391000011e5200, 0x1eb6300266040022, 0x500001d6370019a7, 0x3001c63600111060, 0x2c1000011e46004, 0x4a700018a230041b, 0x700008e540027a40, 0x18b510041b3000, 0x17a2400007030011, 0xf16002d7050019b4, 0x2000db700011a040, 0x11e04001b637001, 0xdb64001a620001cb, 0x540004a420021221, 0x21a210018b4100, 0x3ea2000403200025, 0x7050013a700016a7, 0x1001d60300136210, 0xc7210009a70002, 0x2f500015a730011f, 0x4200366050001707], fw [0x621001ea0300, 0x15603003cf600000, 0x6030005a20001070, 0x40009a520033b600, 0x3cf30001fb30001, 0x1f450044a600008e, 0x51001da24001ca74, 0x1f626002050000, 0x11606000f606001f, 0xb60000f2400011f0, 0x60032606002da050, 0x72020007a02000, 0xf65000167050018a, 0x50022f600045203, 0x13a30000270300, 0x4100003ce020039, 0x204002d206000060, 0x50022e50002d6060, 0x4b400006a53000, 0x26060008104001b6, 0x100040b20001aa73, 0x30a020013a3100, 0x31b500020f30001e, 0x627000ca50002570, 0x30029b50002ba700, 0x5a410003103003, 0x96050008f6400141, 0x60009b400000203], fw [0x15705003f6060008, 0xf250008f54002da0, 0x70007602001b3300, 0x27b200008103000, 0x710000456030041b, 0x50000aa520021b64, 0xd304000850500, 0x15b40000fb710008, 0xf010020e430040b5, 0x8504001ba500, 0x24e02000da50002, 0xd20400206210011e, 0x3200002210037717]]
def PTl8 : List ℕ := [fw [0xf01000050400, 0xe510000a300000, 0x40200001040000f6, 0x400004010000f620, 0xf210000e31000, 0xe540000e210000f, 0x340000e410000105, 0xe350000f3000, 0xf650000f200000, 0xf310000e600000e0, 0x50000a6100005060, 0xf610000e32000, 0x60500001010000b, 0x410000f350000b51, 0xe01000040600, 0xe630000f320000, 0xe6100004050000f0, 0x40000f600000e640, 0x5010000e20000, 0x1060000f4100001, 0x20000b600000f24, 0xf510000e2400, 0xe250000e340000, 0x40000004040000e0, 0x4000000000004030, 0xe620000500000, 0x50200001000000f, 0x50000e650000f63], fw [0xf25000, 0xf540000e3000001, 0x300005030000505]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 108 (Sgen 108 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_10 : span (Z 4) 10 12 = true := by decide +kernel
theorem j_4_0_22 : span (Z 4) 22 0 = true := @span_join (Z 4) 12 0 10 h_4_0_12 h_4_12_10
theorem z_4 : span (Z 4) 22 0 = true := j_4_0_22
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
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_3 : span (Z 5) 3 348 = true := by decide +kernel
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
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_15 : span (Z 5) 15 336 = true := @span_join (Z 5) 12 336 3 h_5_336_12 h_5_348_3
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_63 : span (Z 5) 63 288 = true := @span_join (Z 5) 48 288 15 j_5_288_48 j_5_336_15
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_159 : span (Z 5) 159 192 = true := @span_join (Z 5) 96 192 63 j_5_192_96 j_5_288_63
theorem j_5_0_351 : span (Z 5) 351 0 = true := @span_join (Z 5) 192 0 159 j_5_0_192 j_5_192_159
theorem z_5 : span (Z 5) 351 0 = true := j_5_0_351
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
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1608_2 : span (Z 6) 2 1608 = true := by decide +kernel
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
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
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
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_26 : span (Z 6) 26 1584 = true := @span_join (Z 6) 24 1584 2 j_6_1584_24 h_6_1608_2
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
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_74 : span (Z 6) 74 1536 = true := @span_join (Z 6) 48 1536 26 j_6_1536_48 j_6_1584_26
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1610 : span (Z 6) 1610 0 = true := @span_join (Z 6) 1536 0 74 j_6_0_1536 j_6_1536_74
theorem z_6 : span (Z 6) 1610 0 = true := j_6_0_1610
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
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1176_6 : span (Z 7) 6 1176 = true := by decide +kernel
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
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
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
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_30 : span (Z 7) 30 1152 = true := @span_join (Z 7) 24 1152 6 j_7_1152_24 h_7_1176_6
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
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_414 : span (Z 7) 414 768 = true := @span_join (Z 7) 384 768 30 j_7_768_384 j_7_1152_30
theorem j_7_0_1182 : span (Z 7) 1182 0 = true := @span_join (Z 7) 768 0 414 j_7_0_768 j_7_768_414
theorem z_7 : span (Z 7) 1182 0 = true := j_7_0_1182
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
theorem h_8_60_10 : span (Z 8) 10 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_22 : span (Z 8) 22 48 = true := @span_join (Z 8) 12 48 10 h_8_48_12 h_8_60_10
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_70 : span (Z 8) 70 0 = true := @span_join (Z 8) 48 0 22 j_8_0_48 j_8_48_22
theorem z_8 : span (Z 8) 70 0 = true := j_8_0_70
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 108 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (70 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 13]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104478__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104478__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938221460174499783320272896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938221460174499783320272896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104478__k10.upper, PEqualNP.Outside.V_meta_104478__k10.lower⟩
