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
namespace PEqualNP.Outside.V_meta_95082__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1111151511131517) 64) 0x1115151511171517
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 8, 10, 12, 16, 17, 18, 20, 24, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 68, 72, 74, 76, 80, 81, 84, 88, 92, 96, 98, 100, 104, 106, 108, 112, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x40800040800, 0x1020001020004080, 0x40800102000102, 0x4080004080010, 0x2000102000408000, 0x4080010200010200, 0x408000408001020, 0x10200040800040, 0x8001020001020004, 0x800040800102000, 0x1020004080004080, 0x102000102000408, 0x4080010200010, 0x2000408000408001, 0x200010200040800, 0x408001020001020, 0x40800040800102, 0x1020004080004, 0x800102000102000, 0x4080004080010200, 0x102000408000408, 0x10200010200040, 0x8000408001020001, 0x200040800040800, 0x1020001020004080, 0x40800102000102, 0x4080004080010, 0x2000102000408000, 0x4080010200010200, 0x408000408001020, 0x10200040800040, 0x8001020001020004, 0x800040800102000, 0x1020004080004080, 0x102000102000408, 0x4080010200010, 0x2000408000408001, 0x200010200040800, 0x408001020001020, 0x40800040800102, 0x1020004080004, 0x800102000102000, 0x4080004080010200, 0x102000408000408, 0x10200010200040, 0x8000408001020001, 0x200040800040800, 0x1020001020004080, 0x40800102000102, 0x4080004080010, 0x2000102000408000, 0x4080010200010200, 0x408000408001020, 0x10200040800040, 0x8001020001020004, 0x800040800102000, 0x1020004080004080, 0x102000102000408, 0x4080010200010, 0x2fffffffffffc000, 0xffffffff, 0xfffffffffffffff0, 0x3fffff, 0xffffffffffffffff, 0xfc00000000000fff, 0xffffffffffffffff, 0xffff000000000003, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0xfffffffffff, 0xffffffffffff0000, 0x3ffffffff, 0xffffffffffffffc0, 0xffffff, 0xffffffffffffffff, 0xf000000000003fff, 0xffffffff00000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000fff, 0xffffffffffffffff, 0xfffffffffffffffc, 0xfffff, 0xffffffffffffffff, 0xff000000000003ff, 0xffffffffffffffff, 0xffffc00000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000003fff, 0xffffffffffffffff, 0xfffc00000000000f, 0xffffffffffffffff, 0xffffff0000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffff000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xfffffff, 0xffffffffffffffff], fw [0x4809049089012, 0x241242240480904, 0x9089012024124224, 0x480904908901202, 0x4124224048090490, 0x8901202412422404, 0x8090490890120241, 0x2422404809049089, 0x120241242240480, 0x9049089012024124, 0x2240480904908901, 0x2024124224048090, 0x4908901202412422, 0x4048090490890120, 0x2412422404809049, 0x890120241242240, 0x4809049089012024, 0x1242240480904908, 0x9012024124224048, 0x904908901202412, 0x4224048090490890, 0x1202412422404809, 0x490890120241242, 0x2404809049089012, 0x241242240480904, 0x9089012024124224, 0x480904908901202, 0x4124224048090490, 0x8901202412422404, 0x8090490890120241, 0x2422404809049089, 0x120241242240480, 0x9049089012024124, 0x2240480904908901, 0x2024124224048090, 0x4908901202412422, 0x4048090490890120, 0x2412422404809049, 0x890120241242240, 0x4809049089012024, 0x1242240480904908, 0x9012024124224048, 0x904908901202412, 0x4224048090490890, 0x1202412422404809, 0x490890120241242, 0x2404809049089012, 0x241242240480904, 0x9089012024124224, 0x480904908901202, 0x4124224048090490, 0x8901202412422404, 0x8090490890120241, 0x2422404809049089, 0x120241242240480, 0x9049089012024124, 0x2240480904908901, 0x2024124224048090, 0x4908901202412422, 0x4fffffffffffffff, 0xffffffff00000000, 0x3ffffffffffff, 0xffffffffffc00000, 0xffffffffff, 0xfffffffffffff000, 0x3fffffff, 0xfffffffffffffffc, 0xfffff, 0xffffffffffffffff, 0xff000000000003ff, 0xfffffffff0000000, 0x3fffffffffff, 0xfffffffffffc0000, 0xfffffffff, 0xffc00000000000ff, 0xffffffffffffffff, 0xfffff00000000000, 0x3fffffffffffffff, 0xfffffffc00000000, 0xfffffffffffff, 0xffffffffff000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc00000000000f, 0xffffffffffc00000, 0xffffffffff, 0xfffffffffffff000, 0x3fffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x3fffffffff, 0xfffffffffffffc00, 0xfffffff, 0xffffffffffffffff, 0x3ffff, 0xfffffff000000000, 0x3fffffffffffff, 0xfffffffffc000000, 0xfffffffffff, 0xc00000000000ffff, 0xffffffffffffffff, 0xfff000000000003f, 0xffffffffff000000, 0x3ffffffffff, 0xffffffffffffc000, 0xffffffff, 0xfffffffffffffff0, 0x3fffff, 0xffffffffffffffff, 0xfc00000000000fff, 0xffffffffffffffff, 0xfffffffffffffffc, 0xfffff, 0xffffffc000000000, 0xffffffffffffff, 0xfffffffff0000000, 0x3fffffffffff], fw [0xa92922925122a4, 0xa48a49448a929229, 0x25122a4a48a49448, 0xa92922925122a4a4, 0x8a49448a92922925, 0x122a4a48a49448a9, 0x2922925122a4a48a, 0x49448a9292292512, 0x2a4a48a49448a929, 0x22925122a4a48a49, 0x448a92922925122a, 0x4a48a49448a92922, 0x925122a4a48a4944, 0x8a92922925122a4a, 0x48a49448a9292292, 0x5122a4a48a49448a, 0x92922925122a4a48, 0xa49448a929229251, 0x22a4a48a49448a92, 0x922925122a4a48a4, 0x9448a92922925122, 0xa4a48a49448a9292, 0x2925122a4a48a494, 0x48a92922925122a4, 0xa48a49448a929229, 0x25122a4a48a49448, 0xa92922925122a4a4, 0x8a49448a92922925, 0x122a4a48a49448a9, 0x2922925122a4a48a, 0x49448a9292292512, 0x2a4a48a49448a929, 0x22925122a4a48a49, 0x448a92922925122a, 0x4a48a49448a92922, 0x925122a4a48a4944, 0x8a92922925122a4a, 0x48a49448a9292292, 0x5122a4a48a49448a, 0x92922925122a4a48, 0xa49448a929229251, 0x22a4a48a49448a92, 0x922925122a4a48a4, 0x9448a92922925122, 0xa4a48a49448a9292, 0x2925122a4a48a494, 0x48a92922925122a4, 0xa48a49448a929229, 0x25122a4a48a49448, 0xa92922925122a4a4, 0x8a49448a92922925, 0x122a4a48a49448a9, 0x2922925122a4a48a, 0x49448a9292292512, 0x2a4a48a49448a929, 0x22925122a4a48a49, 0x448a92922925122a, 0x4a48a49448a92922, 0x925122a4a48a4944, 0x8fffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0xfffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x3fff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x3fffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x3fffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000], fw [0xce31c31c61c338, 0xc70c71870ce31c31, 0xc61c338c70c71870, 0xce31c31c61c338c7, 0xc71870ce31c31c6, 0x1c338c70c71870ce, 0x31c31c61c338c70c, 0x71870ce31c31c61c, 0x338c70c71870ce31, 0xc31c61c338c70c71, 0x870ce31c31c61c33, 0x8c70c71870ce31c3, 0x1c61c338c70c7187, 0xce31c31c61c338c, 0x70c71870ce31c31c, 0x61c338c70c71870c, 0xe31c31c61c338c70, 0xc71870ce31c31c61, 0xc338c70c71870ce3, 0x1c31c61c338c70c7, 0x1870ce31c31c61c3, 0x38c70c71870ce31c, 0x31c61c338c70c718, 0x70ce31c31c61c338, 0xc70c71870ce31c31, 0xc61c338c70c71870, 0xce31c31c61c338c7, 0xc71870ce31c31c6, 0x1c338c70c71870ce, 0x31c31c61c338c70c, 0x71870ce31c31c61c, 0x338c70c71870ce31, 0xc31c61c338c70c71, 0x870ce31c31c61c33, 0x8c70c71870ce31c3, 0x1c61c338c70c7187, 0xce31c31c61c338c, 0x70c71870ce31c31c, 0x61c338c70c71870c, 0xe31c31c61c338c70, 0xc71870ce31c31c61, 0xc338c70c71870ce3, 0x1c31c61c338c70c7, 0x1870ce31c31c61c3, 0x38c70c71870ce31c, 0x31c61c338c70c718, 0x70ce31c31c61c338, 0xc70c71870ce31c31, 0xc61c338c70c71870, 0xce31c31c61c338c7, 0xc71870ce31c31c6, 0x1c338c70c71870ce, 0x31c31c61c338c70c, 0x71870ce31c31c61c, 0x338c70c71870ce31, 0xc31c61c338c70c71, 0x870ce31c31c61c33, 0x8c70c71870ce31c3, 0x1c61c338c70c7187, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x0, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0], fw [0xf03e03e07e03c0, 0xf80f81f80f03e03e, 0x7e03c0f80f81f80, 0xf03e03e07e03c0f8, 0xf81f80f03e03e07, 0xe03c0f80f81f80f0, 0x3e03e07e03c0f80f, 0x81f80f03e03e07e0, 0x3c0f80f81f80f03e, 0x3e07e03c0f80f81, 0xf80f03e03e07e03c, 0xf80f81f80f03e03, 0xe07e03c0f80f81f8, 0xf03e03e07e03c0f, 0x80f81f80f03e03e0, 0x7e03c0f80f81f80f, 0x3e03e07e03c0f80, 0xf81f80f03e03e07e, 0x3c0f80f81f80f03, 0xe03e07e03c0f80f8, 0x1f80f03e03e07e03, 0xc0f80f81f80f03e0, 0x3e07e03c0f80f81f, 0x80f03e03e07e03c0, 0xf80f81f80f03e03e, 0x7e03c0f80f81f80, 0xf03e03e07e03c0f8, 0xf81f80f03e03e07, 0xe03c0f80f81f80f0, 0x3e03e07e03c0f80f, 0x81f80f03e03e07e0, 0x3c0f80f81f80f03e, 0x3e07e03c0f80f81, 0xf80f03e03e07e03c, 0xf80f81f80f03e03, 0xe07e03c0f80f81f8, 0xf03e03e07e03c0f, 0x80f81f80f03e03e0, 0x7e03c0f80f81f80f, 0x3e03e07e03c0f80, 0xf81f80f03e03e07e, 0x3c0f80f81f80f03, 0xe03e07e03c0f80f8, 0x1f80f03e03e07e03, 0xc0f80f81f80f03e0, 0x3e07e03c0f80f81f, 0x80f03e03e07e03c0, 0xf80f81f80f03e03e, 0x7e03c0f80f81f80, 0xf03e03e07e03c0f8, 0xf81f80f03e03e07, 0xe03c0f80f81f80f0, 0x3e03e07e03c0f80f, 0x81f80f03e03e07e0, 0x3c0f80f81f80f03e, 0x3e07e03c0f80f81, 0xf80f03e03e07e03c, 0xf80f81f80f03e03, 0xe07e03c0f80f81f8, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffc003ff8003ff, 0xffe000ffc003f, 0xf8003ff000ffe000, 0xffc003ff8003ff00, 0xffe000ffc003ff8, 0x3ff000ffe000ff, 0xc003ff8003ff000f, 0xfe000ffc003ff800, 0x3ff000ffe000ffc0, 0x3ff8003ff000ffe, 0xffc003ff8003f, 0xf000ffe000ffc003, 0xff8003ff000ffe00, 0xffc003ff8003ff0, 0xffe000ffc003ff, 0x8003ff000ffe000f, 0xfc003ff8003ff000, 0xffe000ffc003ff80, 0x3ff000ffe000ffc, 0x3ff8003ff000ff, 0xe000ffc003ff8003, 0xff000ffe000ffc00, 0x3ff8003ff000ffe0, 0xffc003ff8003ff, 0xffe000ffc003f, 0xf8003ff000ffe000, 0xffc003ff8003ff00, 0xffe000ffc003ff8, 0x3ff000ffe000ff, 0xc003ff8003ff000f, 0xfe000ffc003ff800, 0x3ff000ffe000ffc0, 0x3ff8003ff000ffe, 0xffc003ff8003f, 0xf000ffe000ffc003, 0xff8003ff000ffe00, 0xffc003ff8003ff0, 0xffe000ffc003ff, 0x8003ff000ffe000f, 0xfc003ff8003ff000, 0xffe000ffc003ff80, 0x3ff000ffe000ffc, 0x3ff8003ff000ff, 0xe000ffc003ff8003, 0xff000ffe000ffc00, 0x3ff8003ff000ffe0, 0xffc003ff8003ff, 0xffe000ffc003f, 0xf8003ff000ffe000, 0xffc003ff8003ff00, 0xffe000ffc003ff8, 0x3ff000ffe000ff, 0xc003ff8003ff000f, 0xfe000ffc003ff800, 0x3ff000ffe000ffc0, 0x3ff8003ff000ffe, 0xffc003ff8003f, 0xf000ffe000ffc003, 0xff8003ff000ffe00, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfffffc000003ff, 0xfff000000fffffc0, 0x3fffff000000, 0xfffffc000003ffff, 0xf000000fffffc000, 0x3fffff000000ff, 0xfffc000003fffff0, 0xfffffc00000, 0x3fffff000000ffff, 0xfc000003fffff000, 0xfffffc000003f, 0xffff000000fffffc, 0x3fffff00000, 0xfffffc000003fff, 0xff000000fffffc00, 0x3fffff000000f, 0xffffc000003fffff, 0xfffffc0000, 0x3fffff000000fff, 0xffc000003fffff00, 0xfffffc000003, 0xfffff000000fffff, 0xc000003fffff0000, 0xfffffc000003ff, 0xfff000000fffffc0, 0x3fffff000000, 0xfffffc000003ffff, 0xf000000fffffc000, 0x3fffff000000ff, 0xfffc000003fffff0, 0xfffffc00000, 0x3fffff000000ffff, 0xfc000003fffff000, 0xfffffc000003f, 0xffff000000fffffc, 0x3fffff00000, 0xfffffc000003fff, 0xff000000fffffc00, 0x3fffff000000f, 0xffffc000003fffff, 0xfffffc0000, 0x3fffff000000fff, 0xffc000003fffff00, 0xfffffc000003, 0xfffff000000fffff, 0xc000003fffff0000, 0xfffffc000003ff, 0xfff000000fffffc0, 0x3fffff000000, 0xfffffc000003ffff, 0xf000000fffffc000, 0x3fffff000000ff, 0xfffc000003fffff0, 0xfffffc00000, 0x3fffff000000ffff, 0xfc000003fffff000, 0xfffffc000003f, 0xffff000000fffffc, 0x3fffff00000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 8
  | 5 => 51
  | 6 => 204
  | 7 => 375
  | 8 => 77
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xbc91d960b5a5d775, 0xa312992a97d62bd6, 0x84c38e3b7e53b97d, 0x7c61257413984c04]]
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc07ef27, 0xeacebf3ce4b218ee, 0xe39cadaadef9c83f, 0xdee80c0cdc4fb027, 0xdc39fd8dcf11a7c2, 0xccbad17ac7e5a79d, 0xc62cab48c45dab2c, 0xc172b27dbd11cafd, 0xbb5f1f02a499d879, 0x9f2063da97e3a38e, 0x90a18fa08e543c44, 0x89c217e0895fdf95, 0x870d7e068381fab2, 0x7cd8e84e6a45a865, 0x65758b4764fdb871, 0x634824f761618572, 0x5abbe86d4aec8114, 0x4a0eb27548846ddd, 0x4211c09c4105fcef, 0x3bc9d63f38adc889, 0x316437872eac898c, 0x2e9ab1052ba3cec0, 0x269dfd5d243e3158, 0x20b06fb81f1ca8c8, 0x9dbd158093340bd, 0x5909f5801e45ee9]]
def HTl6 : List ℕ := [fw [0x4cf9b3144c70c3b8, 0x4bec37714b4bf2ed, 0x4aa0ced74683063b, 0x4408a03c424032e0, 0x4225fea14136c856, 0x40dd054c408043cb, 0x3edd34683ed696c4, 0x3e209d743c36a086, 0x3b9f34b13b6d0172, 0x3a84b02f3a16612e, 0x38d770323704fb66, 0x33af23353123a252, 0x2f3697122f00327a, 0x2ca95c322b3d433e, 0x2ac4c0f52770048c, 0x2707783126b28fc9, 0x24e46d4724bf171f, 0x23c63718230f0611, 0x21613d351f9133af, 0x1f85fca41d709760, 0x1ce0fad31b66def4, 0x1aee5cab1a30f93a, 0x19dc541f178f50a9, 0x16d3eef114a2c717, 0x14511dfb11dd2603, 0xf0a128d0ee6e1ae, 0xc1e415c09713c8f, 0x816eae407927c63, 0x7686535067838a9, 0x5036ee104886331, 0x2a5510d01b0723d, 0x5cc7a300000622], fw [0x9e68492b9bb860f2, 0x99eaecbd9395421c, 0x934745f09118b72e, 0x91022b9b8da46f08, 0x8cc7a9298cbc98e3, 0x8c5b904889f1fbf7, 0x8976a0ab88862984, 0x855f29e3842cbc0b, 0x8301705982496413, 0x810161a9801692a0, 0x7f3b2b077da52980, 0x7a9bd27f7a6bef91, 0x7a4bd9c179678e4e, 0x7923455d77e06d1e, 0x7666a17575d025f5, 0x7588c59974692d7a, 0x72e0deea70936885, 0x6e879aaf6d5968ac, 0x6b292c386a7023e7, 0x6a19442e69a96ebc, 0x6921cb7067c3273e, 0x6746976e659a88d7, 0x658fd4d364d8d2d5, 0x6172e677606fbdbd, 0x5dbc6c8b5be71c9d, 0x5a99bf9d59a731c4, 0x58d5670355fbeed5, 0x557e38cf552c8fb3, 0x5505672a536dbf78, 0x51d70380512cf9cd, 0x4fe5c3074fc25366, 0x4e5b3fad4d365a6f], fw [0xe6440043e6423f85, 0xe4dbbbb5e3708565, 0xdd4ddf7bdc9525a3, 0xdb23484edadfcc15, 0xd965d62bd53df3fc, 0xd4aad47fd338c1c0, 0xd2a8ebffd07397e1, 0xcfd731dfcf11a7c2, 0xcefe856dcefaf8af, 0xce7fe0c0cd99d872, 0xcd533ed3cc45e34e, 0xcab54f2acaae0e9f, 0xc978ac45c59cc6ec, 0xc56415fac435e05f, 0xc3a1d648c336afaa, 0xc26e3273c254dde9, 0xbf249465bcec4f5d, 0xbcb20847bcb09c6d, 0xbbc7d581b9fe766f, 0xb86b8058b75b7dfb, 0xb742132db6090342, 0xb52f77a6b470590d, 0xb2ad7de2b27e799f, 0xb2494174b15ccb79, 0xb017f24aafc6492e, 0xadd8c7cfac38878e, 0xaaa4c09eaa5a8476, 0xaa35ee1aa9fd3d28, 0xa9c15107a82e81fb, 0xa7936c8fa1c8e57b, 0xa14b2f75a0f487a2, 0x9f514d8b9e6ed90c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffa4d20efb260e9f, 0xf88a2fd0f7a75326, 0xf5ced211f5cdc03b, 0xf264df42ef17764e, 0xeaa3befde9e6b992, 0xe7b64b0ce6fc08b9]]
def HTl7 : List ℕ := [fw [0x2735034727124f8a, 0x270c055125e178b9, 0x25079cf72478ee5c, 0x241c47572318a333, 0x230dc00d22b7cca3, 0x2161d9ed20f1d921, 0x20a908f520617794, 0x2054208d20182f07, 0x1fdf10731e02b3c2, 0x1d98c2ce1d4b5307, 0x1cf9a9eb1c8a4376, 0x1b66def41a7998e7, 0x1a27efcb1883acbf, 0x1844b0be171f0d79, 0x170345d116d3b4d8, 0x15d7f84c14c6cd4c, 0x13d289fe126dafba, 0x11f5132c108b134a, 0x106886ce10327d53, 0x10067d020feb9327, 0xfb4d3e60f92a30b, 0xf8a48110d784619, 0xac342e2092d415b, 0x84d5e030781f747, 0x7546f4f0702c633, 0x6e73f5d06789798, 0x623ea5a057ba3e3, 0x38aa97703422173, 0x2ed390b02c574ef, 0x2a79dc90279f62f, 0x248e51f00cfba92, 0x92228400000622], fw [0x54e9abc952c7b5ae, 0x5217f1a951c30941, 0x51a679aa510b50f3, 0x502d7e2e4dc41b44, 0x4d8bcf764b789444, 0x4ae0ef544ace8a91, 0x48ccf606481ab6ee, 0x48132cd247fcd071, 0x47a4d5c4474fed5c, 0x459328424585e788, 0x454172b245343e6c, 0x4335567441e97f9a, 0x4112602d405f1fd8, 0x40521a5b3ef2c811, 0x3e9ddfa93dd208d2, 0x3d0161cd3cc75456, 0x3c6cb7cf3b620dea, 0x3b4726fe3ace56cd, 0x37a391bf352c7eb4, 0x34dc7b0434d93dd6, 0x34c8ba6f3489209a, 0x344f52a6343cbbb2, 0x3437777e32a47fa5, 0x3285222a321c491a, 0x30ac300c3087f284, 0x2f5db4c62f00327a, 0x2dfba4882d67a30f, 0x2d09cd932cd4b51c, 0x2c049adf2b70c2b4, 0x2af120e32a9c9957, 0x2a95e8ef2a6f41c5, 0x285ac21227953ef9], fw [0x7cfc294b7ccf57e2, 0x7c3d73457b0d889f, 0x7af5517a7ab4623d, 0x79f7210979a577ed, 0x7972894276b9457e, 0x762595ff75dfaa41, 0x758e01257588c599, 0x743b3ba0735aca10, 0x73091f1272290b38, 0x71ca576071729b4e, 0x70754aaa70482fb0, 0x6ef89d406ee6f4b3, 0x6e7be2316e4779b3, 0x6d5b24866d3e07e9, 0x6d25c5016d014450, 0x6c27795c6bd290f4, 0x6ae7bbfc694ee928, 0x691849ad66595079, 0x66468f8d662ca539, 0x660945f765b79cdb, 0x64f92c0564edee06, 0x63615f4860e1b53d, 0x60c60bd7604d608e, 0x5f50fa655ef99bdb, 0x5ec0d99b5e4e88ed, 0x5d84c03c5d03ef32, 0x5be4dd185a99bf9d, 0x5a19704d5946e334, 0x5843a79c5709af7a, 0x570087ca56105531, 0x55fb114855beac15, 0x55a237905500c420], fw [0xae41b100ad7e0303, 0xad291a9bacec8374, 0xabb326b4aa8f598a, 0xaa7ef6cda77a5893, 0xa749c1e6a68983a0, 0xa637da84a5d6434b, 0xa5b91110a4bd8fc1, 0xa48ea0e7a47807c6, 0xa362e1cba1dd4bd7, 0xa0a7840ca01738f7, 0x9fc162a09e04fde5, 0x9da79eb99d52b651, 0x9c5955589a04ebe1, 0x99eaecbd998327f3, 0x991e7453964cfaf8, 0x958b4a4193d07088, 0x939ee2449396273d, 0x938c7d81937b40d8, 0x9345364d931a9439, 0x920b8dea9152de2e, 0x90d11fc290981ac5, 0x8f1088268e7a497a, 0x8de930ad8db5c09c, 0x8d79e1798d59c58b, 0x8b0feb448a137111, 0x886b7a4685fbfa49, 0x83f9b75b839ba148, 0x83938cbb8379d735, 0x83322a7d83282e19, 0x823554c58156e9ec, 0x806c28147fd37e82, 0x7e1dddfd7dc5df8d], fw [0xd3f4ce40d3e1fc68, 0xd213940ad1e5c5f4, 0xd1515d6bcf87ec2a, 0xcf46cddbcf11fd22, 0xceaed654ce762562, 0xce2a057eccfce4d9, 0xccb22e04cc68e2c9, 0xcba3c8accba26af3, 0xcb521f90ca5eae9a, 0xca07cee1c9a00104, 0xc8ef661cc8c0e53f, 0xc8772a08c7cd2055, 0xc78bc817c77906fd, 0xc5c417afc4fb6635, 0xc3c5ac60c3740344, 0xc350a2a6c31f42f1, 0xc1f283e3c1aca0e7, 0xbfe6bffabf249465, 0xbe878f79bdb8b848, 0xbd622c7ebd49c02e, 0xbcabba28bb4126a5, 0xbb35cf88bb182ff7, 0xbac0fb42bab2905b, 0xba884a50ba76a1c3, 0xb8769cceb874a5a5, 0xb7e168eeb7d42f8f, 0xb706fcd9b502756f, 0xb2b149cdb1d63c9d, 0xb150205bb1409163, 0xb0fd0ebfb08c68a1, 0xb0501a3caf3083d9, 0xaec7b75cae736cc5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff14550, 0xffde1920fecfe98f, 0xfe2876aafd9d3370, 0xfd894e3afc7b7f26, 0xfbab98e9fb9c6cfa, 0xfb640522f8f61785, 0xf8bc59c0f8676709, 0xf66ba277f5925f5e, 0xf57b94c5f5318692, 0xf40fd406f383cccf, 0xf325d166f2f8c8fa, 0xf2d4284af2d0e8fe, 0xf27f3fe2f204e47c, 0xf148e3eaf01e4df7, 0xf007b4d6eee15232, 0xee8d862bec9e3411, 0xeb6bc700eaa14bab, 0xea4c6343e9eeb781, 0xe91fb33be90ab02e, 0xe8b90712e64f526f, 0xe5fda953e50c0bc9, 0xe26bf773e0862a73, 0xdf0aede8dea2cbcf, 0xde27dc62ddd2f3fa, 0xddcaccb4dbbafb67, 0xda776e9ad8e94147, 0xd7f8db8ed7a3849f, 0xd63b69d0d4d1ca7f]]
def HTl8 : List ℕ := [fw [0xdc8f2641d94bf267, 0xcda03403c7cd2055, 0xc4fb6635c0b4968a, 0xbf1e9503bb75e9d4, 0xba884a50b9c7bb91, 0xb80288d7b1d63c9d, 0xad60fdbaa3222c35, 0x9da79eb99d52b651, 0x99b8c9bb99440596, 0x938c7d8192599d2b, 0x90d11fc28dd336af, 0x8c6d869f7c51e239, 0x7ae602e17660a213, 0x762595ff740f5476, 0x71d76a4a6e4779b3, 0x6952e48f660945f7, 0x65b79cdb62c76d1f, 0x5ef8d22d5d84c03c, 0x597d3dce57379d2d, 0x5554ba1c510b50f3, 0x4be6380f48ea4459, 0x4243899f3ab89bb4, 0x33b7c6952dfba488, 0x2bd8bc2e2a29ea6b, 0x2478ee5c20864a7d, 0x2061779420155539, 0x1ee2cae51cdafb71, 0x1c59379d16b75f84, 0x143d3b8313912553, 0x108b134a0eda417a, 0xc277a270421b777, 0x23b407900922284], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe0ffe54, 0xfc2e895cf8231662, 0xf5360f69f007b4d6, 0xecf47409eba41bb3, 0xe954ffede92256b1, 0xe5373a22e3782980, 0xe291c750df0aede8]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 1
  | 6 => 4
  | 7 => 6
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x13984c04
  | 5 => 0x1e45ee9
  | 6 => fw [0xe6fc08b99e6ed90c, 0x4d365a6f00000622]
  | 7 => fw [0xd4d1ca7fae736cc5, 0x7dc5df8d5500c420, 0x27953ef900000622]
  | 8 => 0xdf0aede800922284
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x83410, 0x313030009342000, 0xa341002534100033, 0x4200253310013304]]
def PTl5 : List ℕ := [fw [0x2d3, 0x4000c8202001b340, 0xa1340006235100, 0x32215001b330002e, 0x2050008212002520, 0x40046352003b3210, 0x43351001b22500a, 0x3203003820500042, 0x1500bf30400b5304, 0x3232001335200, 0x12341006f341007c, 0x350000d352003d34, 0x100a7205005d3300, 0x49341007c330008, 0xa2520014250002e3, 0x52005d3400037341, 0x9b201003b30300, 0x59350003e220009e, 0x352006230400a433, 0x3c30200092510, 0x702150058252008, 0xb35100a434000572, 0x500762120020302]]
def PTl6 : List ℕ := [fw [0x103004c65300, 0x5f35100f9205008a, 0x75400c7340005635, 0x2002975000f83420, 0x303300051305000, 0x7510031312004c1, 0x300c73300005340, 0x29100008736100, 0xf8302008a1050029, 0x64200e734100e510, 0x10236100853410, 0x4431200d4362002, 0x9102016c30300683, 0x200333520031352, 0x11d34000ce35200, 0x533000db330004c, 0x6120037330001935, 0x2006831200c53420, 0x290000153303001, 0xf3300117205011c7, 0x30000f351005f341, 0xb8331010030400, 0x8a10400b134100ac, 0x341011c750008b30, 0x400da36100893050, 0x1534100bc340004, 0xc101004235300a73, 0x12015e3050000000], fw [0x29652004c71300, 0x38301008a6120045, 0x3610025202002a36, 0x1011c10500007420, 0x25361003734000c, 0x935000b264201033, 0x3200b21030017361, 0xf8312003035000, 0x29654016d2020013, 0x3620012362000b36, 0x1008b26101343050, 0xaf3510029741001, 0x5361011c10400e56, 0x4000393120119262, 0x95341002910100, 0x8a65200297030045, 0x351008a103008a71, 0x30119315011c7530, 0x8735200b2650000, 0x654008435100053, 0x50000c330005f361, 0x741002975100, 0xb2020030340011c, 0x74000c0341000073, 0x20000101006c3520, 0x8a7040038361007, 0x4351008a10000153, 0x510070341009a303], fw [0xf3250004c10501, 0x57203004c10400d3, 0x3510068342000735, 0x2005c206004c6030, 0x5a2060149220004, 0xc702002910400ba3, 0x400029103004c205, 0x11c100005533000, 0x105006e20200aa, 0x34000b260300b210, 0x20044206004c7040, 0x45341003f361008, 0xa60300b2702003b3, 0x620000650016c304, 0xc320008a70200, 0x297530088304002d, 0x36300b2751004222, 0x100e564100001040, 0xb2752013e215000, 0x102013130301533, 0x4000c3400063361, 0x19205001720500, 0xe56520166262008f, 0x2050173304001533, 0x1000075300e51010, 0x29743001020500c, 0x361000075200063, 0x61000010000e5750], fw [0x97, 0x3420000640003135, 0x100e5742002d3310, 0x80205004d34000e, 0x5102001e34200291, 0x5006f2060073362]]
def PTl7 : List ℕ := [fw [0xfb40001fa0400, 0x18703000e3600019, 0x3300005650001735, 0x1002d74000316020, 0x221030048b30003, 0x4100002d76100051, 0x1002d7530012660, 0xe340000065300, 0x2b7540020104001f, 0x1040037100000f34, 0x15341001f1020, 0x193500022764001, 0xfb05000c35000333, 0x600012750001c104, 0x2b663000e35000, 0x1c10300012010000, 0x103004a360002337, 0x20048601001f7630, 0x22763000f720001, 0x21050037a0500376, 0x500181050021371, 0x20761001f76200, 0x4534000006020025, 0x7050018103001d36, 0x2576300172720, 0x7040025603002, 0x2650001727000112, 0x500000000000f320], fw [0x31105002126000, 0x3110300153510045, 0x3700005760000737, 0x2210500001040, 0x2d760003c760002, 0xd105001936000023, 0x60002b105002d103, 0x31764003076400, 0x31a050020105002b, 0x104001f105001636, 0xf65200007620, 0x7120047250003, 0x1763003076100121, 0x1001c1050022106, 0xfb30000a27000, 0xdb04002b7610018, 0x605002bb61003b64, 0x3825000412600, 0x20106000d651004, 0xa340001f10600193, 0x700018a06002b764, 0x42350001810600, 0x2db30002b3610005, 0x6410025101000f10, 0x40a50001c1060, 0x44305000f740002, 0x9371002510400307, 0x530033350001d350], fw [0xd760003010500, 0x3b10400186020012, 0x1040034603000f74, 0x3000f10100103700, 0x2d1000005664000, 0xd732000d10100203, 0x41000f7500047260, 0x2d106003b66000, 0x37105000f104004a, 0x3700038270003710, 0x4003b65000127620, 0x5740000d103004, 0x7230004437000226, 0x200311060030106, 0x21270004236000, 0x34105002b1000015, 0x3710000665000573, 0x20005100000f7610, 0x376030020100000, 0xd761003a206000c3, 0x60002b106000e370, 0x18704000075200, 0x510300472700022, 0xa040037205003166, 0x2427000207500, 0x2b7120030100000, 0x741004533000001, 0x200251060023370], fw [0x12754003110100, 0xd742003c6020000, 0x1000000764002076, 0xf662003c1050, 0x187430018101002, 0x712002db40000a2, 0x60003b630003b105, 0x2d101000076100, 0xd753002f350001c, 0x6500018104000575, 0x10005742000f7600, 0x37106002d340001, 0xd3700022660003c1, 0x6001cb300040b40, 0x26370002561300, 0x5661003b1060000, 0x6130016370004920, 0x6003410600057530, 0x132700030660001, 0x9340002d70200311, 0x257020000751, 0x25100000f66500, 0xc370000d6640034, 0x6050004370000066, 0x30012743002b6020, 0x12102000f751002, 0x3351001525000453, 0x60000d7410012b30], fw [0x36270000a27200, 0x40b3000242050018, 0x7640012b20001276, 0x30000106000f7300, 0xf764003c701002, 0xe270001810000333, 0x700020664004a350, 0x1f664000d76300, 0x113720040b100004, 0x350000fb20002f37, 0x510400112700, 0x48b20000f763000, 0x5102002074200221, 0x1004a330001c664, 0x24306000d76200, 0x3d260000f3300040, 0x1060015270001636, 0x10048b4000143700, 0x1c741001f732001, 0x2751000c34000043, 0x6000057630015260, 0x2e206004237000, 0x1c66000001050012, 0x1000000101001c10, 0x1000576200317120, 0xf7530012661004, 0x7240000e33000143, 0x620018751001f660], fw [0x16272000d105001, 0xc763000a20500453, 0x5000113600012106, 0x22100000c33000, 0x22752000d650000e, 0x342003f360002576, 0x50040a2000007030, 0x163050030603001, 0x93720020753000f1, 0x6001f7510020741, 0x1f742001a20700, 0x2266200152400005, 0x105000d106002275, 0x4000630600227030, 0x1c752001c743001, 0xb270004426000206, 0x63001f6610023362, 0x1f753001436000, 0x12103001c6620005, 0x106002c370001876, 0x2001875300213610, 0xf1050025704000, 0xf1030012764000d1, 0x4003cb30000d102]]
def PTl8 : List ℕ := [fw [0xe41000040100, 0xf2000001040000, 0x1020000f63000040, 0x40000f2100007630, 0xf410000f62000, 0x7620000e620000f, 0x6500007510000742, 0xe610000f5100, 0x6610000e530000, 0x75300004020000f5, 0x30000e640000e540, 0x5040000664000, 0x5000000f3200007, 0x4000005030000732, 0x1000000e5100, 0xe3200001030000, 0xf430000f600000e3, 0x7600000f420, 0xe430000502000, 0xe310000f5400006, 0x410000f310000e40, 0x6500000e2100, 0x1010000e500000, 0x4000000f40000040, 0x300004060000e630, 0xe650000000000, 0xe5200004050000e, 0x600000f500000752], fw [0xf640000, 0xf520000e200000f6, 0x100001050000f100, 0x5050000e10000, 0x50100005060000e, 0x420000f300000106]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3772 (Sgen 3772 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_8 : span (Z 4) 8 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 8 0 = true := h_4_0_8
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_3 : span (Z 5) 3 48 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_51 : span (Z 5) 51 0 = true := @span_join (Z 5) 48 0 3 j_5_0_48 h_5_48_3
theorem z_5 : span (Z 5) 51 0 = true := j_5_0_51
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
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_204 : span (Z 6) 204 0 = true := @span_join (Z 6) 192 0 12 j_6_0_192 h_6_192_12
theorem z_6 : span (Z 6) 204 0 = true := j_6_0_204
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
theorem h_7_372_3 : span (Z 7) 3 372 = true := by decide +kernel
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
theorem j_7_360_15 : span (Z 7) 15 360 = true := @span_join (Z 7) 12 360 3 h_7_360_12 h_7_372_3
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_39 : span (Z 7) 39 336 = true := @span_join (Z 7) 24 336 15 j_7_336_24 j_7_360_15
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_87 : span (Z 7) 87 288 = true := @span_join (Z 7) 48 288 39 j_7_288_48 j_7_336_39
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_183 : span (Z 7) 183 192 = true := @span_join (Z 7) 96 192 87 j_7_192_96 j_7_288_87
theorem j_7_0_375 : span (Z 7) 375 0 = true := @span_join (Z 7) 192 0 183 j_7_0_192 j_7_192_183
theorem z_7 : span (Z 7) 375 0 = true := j_7_0_375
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
theorem h_8_72_5 : span (Z 8) 5 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_29 : span (Z 8) 29 48 = true := @span_join (Z 8) 24 48 5 j_8_48_24 h_8_72_5
theorem j_8_0_77 : span (Z 8) 77 0 = true := @span_join (Z 8) 48 0 29 j_8_0_48 j_8_48_29
theorem z_8 : span (Z 8) 77 0 = true := j_8_0_77
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3772 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95082__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95082__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685572574616065746417442152953353495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685572574616065746417442152953353495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95082__k10.upper, PEqualNP.Outside.V_meta_95082__k10.lower⟩
