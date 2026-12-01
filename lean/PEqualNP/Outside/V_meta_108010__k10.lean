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
namespace PEqualNP.Outside.V_meta_108010__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffefefffffcfc) 64) 0xfffcfea8ff000000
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
def rowsT : List ℕ := [34, 33, 33, 16, 8, 3, 2, 36, 40, 40, 17, 9, 5, 3, 38, 48, 48, 18, 10, 7, 4, 40, 49, 49, 19, 11, 9, 5, 96, 64, 64, 20, 12, 10, 6, 104, 65, 65, 21, 13, 11, 7, 72, 72, 22, 14, 12, 10, 73, 73, 23, 15, 13, 11, 96, 96, 33, 34, 14, 12, 104, 104, 34, 36, 15, 13, 36, 38, 18, 14, 38, 40, 19, 15, 48, 64, 20, 16, 49, 65, 21, 17, 72, 22, 18, 73, 23, 19, 96, 65, 20, 104, 73, 21, 22, 23, 33, 34, 36, 38, 35, 35, 37, 24, 24, 35, 66, 37, 42, 44, 25, 25, 37, 67, 39, 50, 52, 26, 26, 39, 68, 41, 51, 53, 27, 27, 41, 69, 97, 66, 68, 28, 28, 42, 70, 105, 67, 69, 29, 29, 43, 71, 74, 76, 30, 30, 44, 74, 75, 77, 31, 31, 45, 75, 98, 100, 41, 50, 46, 76, 106, 108, 42, 52, 47, 77, 44, 54, 50, 78, 46, 56, 51, 79, 56, 80, 52, 80, 57, 81, 53, 81, 88, 54, 82, 89, 55, 83, 112, 97, 84, 120, 105, 85, 86, 87, 97, 98, 100, 102]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1b, 0x2e3c303013f03f81, 0xfe87ca71b2e3c303, 0x13f03f00fc83c26], fw [0xac, 0xd80379566db7162, 0x34ee163ac0d80379, 0x462cb306030e6061], fw [0xce, 0x449126fac9e7ae5c, 0x8995284ce449126f, 0x8c1c72c588185080], fw [0x1, 0x82446e77d3ffdcb8, 0x7260f180182402a3, 0x3c3bed8b06240b10], fw [0xe, 0xdfffd98820c30c18, 0x3c78c180e4db7510, 0x4104081c38408], fw [0xf1, 0xb4955ddf7d0410a1, 0x4e9d3a7f090044cc, 0xf3c0000810e1c387], fw [0xff, 0xfb6aa2238e38e3c7, 0x810204001b248800, 0x30c30c3870000000]]
def NN : ℕ → ℕ
  | 2 => 5
  | 3 => 47
  | 4 => 238
  | 5 => 1160
  | 6 => 2204
  | 7 => 1144
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff829a2139, 0x4c234ff0280fa1c5, 0x25af4f3f045253eb]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc15cf91, 0xfb8bb4a8fb0d2df8, 0xfac9216cf5e16410, 0xf226f6ebe5a1008a, 0xde7c2deed5905ec0, 0xd51a0621ce6c2dc7, 0xcd4ee8bdc50ecd37, 0xc20b7c7bbcbd1398, 0xb871ca58b31d765f, 0xaed43948aa831db7, 0xa83b9955953244b9, 0x8ccaa2068b321bbb, 0x83f1ae7a8074046a, 0x7d3dd1327d251684, 0x6fac0d9e6ccd07a9, 0x6780fd0767033d43, 0x5af40c544ccc3531, 0x43c3af2d4284659b, 0x402413153db2601a, 0x3b57f4c53a3fd7da, 0x37d423ed33b95105, 0x3077d4d4280fa1c5, 0x2784838426b36cdd, 0x1fa842b30ee4547c]]
def HTl4 : List ℕ := [fw [0x49d768874990bd6a, 0x4858b8e7473581d0, 0x467ab298467379c6, 0x440643244284659b, 0x41f9475a412830b3, 0x3ca62fa33b872ad8, 0x3afd0fef3a7e893f, 0x39e20de737ab1e16, 0x37530c8836009618, 0x35a890e43552bf57, 0x354acb9033ea4c10, 0x33496df430f1b76a, 0x2ffec70f2fcf10bf, 0x2e86f43a2dd8b80b, 0x2c18cf1c2b121bb7, 0x2ab548af2a75c609, 0x2961384b27189933, 0x25125bd120401958, 0x1f6dfcf51f64c67e, 0x1e60c9d31ded8935, 0x1b70877f18e7e2b7, 0x17d876a516cbb7a8, 0x168a936c1670d3ce, 0x163ff05a16007883, 0x158027e914cefb2e, 0x13c8cd1d137d1e78, 0x131fd563123f855e, 0x10d3b8e90eff8319, 0xef825550ddd890e, 0xcc044040b81d909, 0x9882a8c092a328f, 0x832eb23055fc532], fw [0x87cbf8858723a430, 0x861b029785d6f60b, 0x853fbbfb83ae867b, 0x830ed59281f5c0dd, 0x808fe5a6803be6f4, 0x7d5f82b47beceac7, 0x7b8807bd7ac95007, 0x79b1331c79622e96, 0x78d3840877cfc314, 0x77457f2f7664ffa3, 0x76579e3a7624f82c, 0x759abce57461a0a5, 0x732aac47726a7c89, 0x71350aac711c8bfe, 0x70aed5296fe93016, 0x6e2638e06e1f1b35, 0x6d38a2c06c77cb66, 0x6be8ff1d6b5addf4, 0x67e931356780fd07, 0x6740f907664fe209, 0x6624c81f6614b005, 0x6476d48562eddd69, 0x62e8273b62a2b558, 0x60c0e626609e335f, 0x6027dac05f3a8c65, 0x5ee23cc05bd877df, 0x5a668de05965cb2d, 0x59556e1356034696, 0x55ccb89b54b49bb0, 0x5248e7c3508267b7, 0x501ac4cf4e55afbe, 0x4b29b64d4a142c4c], fw [0xcd975e18cd923a35, 0xccc59a13cc3bfd48, 0xcbb02559cab7173b, 0xcaa376fdc8af145e, 0xc8ad65d4c79d464a, 0xc6e394f7c54dac74, 0xc36309bcc1efde0f, 0xc13d4a41bed13591, 0xbec7259fbcaf2c74, 0xbb85a96eb9e06864, 0xb997aa37b94df99f, 0xb5fd7a2ab541d125, 0xb485a2f6b31d765f, 0xb2976a88b138da30, 0xb0c1d4aeaf86b642, 0xaf1d68e0ae4c23c2, 0xad9882d3ac3e62eb, 0xab19d285aab6174d, 0xa9e468f5a90c71a8, 0xa82c785fa801451c, 0xa73f65dca6749885, 0xa5a6df91a48cfd49, 0xa3b3de3fa2b030b9, 0xa1116299a0d155d2, 0x9ec6b3079ae3d578, 0x9aabf55499f22916, 0x98dee5c29799da5a, 0x968c2f8490b22661, 0x90a4ec1190289337, 0x8dddb09e8c3d9073, 0x8b835bdb8acb5893, 0x8a8496dd8a20d174], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdc0e67ffc55dbe, 0xff872101fe53b089, 0xfc2e6edafb5e95b4, 0xf91a6654f8007147, 0xf3f4583cf28ed1a1, 0xf21111ddf1f4fc9b, 0xf110f9d1f0a24c78, 0xf033e673efefd9e7, 0xef8ec9f7ef76df89, 0xedcf7da0edb6939e, 0xed3ad959ecce808a, 0xec9c57a7eaf349d0, 0xea5b0d70e8e0f19d, 0xe7c3ac93e7acf497, 0xe74daf66e461e5cd, 0xe2e96d4be15bac4a, 0xdd415fc7dc857e9e, 0xdb6a116cda61fd1c, 0xd9aa2f37d96aa8cb, 0xd79547ced616752b, 0xd514fff7d4a39ffb, 0xd041620ccdc6310a, 0xcdc4e3bacdbcfcb6]]
def HTl5 : List ℕ := [fw [0xe0e9b320e04fcb5, 0xde0a3920db5fa33, 0xd6274970d047c9a, 0xd03957c0ce4d3d1, 0xc8992af0bf27023, 0xbdb72040bb14be7, 0xb978c490b6562c7, 0xb2730fe0aff74ef, 0xab8adff0aa6e064, 0x9fcd9d109c704f5, 0x95799c008ac3810, 0x8a3d6f3089cafb7, 0x882f456086d5753, 0x8468dde08206fa5, 0x7fda7f907ef53cd, 0x7af9d3407665ef8, 0x6f1c1990654f03e, 0x63d76b505fa7164, 0x5e729e7059c4be8, 0x59a5e1104fd34a1, 0x4bf07bb04700335, 0x46c1d8b04241597, 0x41eddd0041387a5, 0x3dac5a003b65877, 0x39fa7ce02fe2ba9, 0x2625c0f02525a83, 0x1bdfcd6018199f1, 0x1727dd6016572d9, 0x110ddbb00fdbd13, 0xdfa96800a89184, 0x923f63008cb5d8, 0x7cb14b000aa16f], fw [0x1cd32ad51cc22cc2, 0x1c8717f91c666341, 0x1c5e2b541be0bda9, 0x1ae764111a75f702, 0x1972a405195a71f4, 0x1914ddbc18f67086, 0x18b14be21832e7da, 0x17c902d817a31728, 0x1719381d1711dd43, 0x16d449351673b330, 0x166db182164ff410, 0x161d91e815fdd0d4, 0x15f0dad815d92d32, 0x159f2c4e158027e9, 0x156c57b114fc839a, 0x14f509a814d2ac94, 0x14b90e7014ae6dc9, 0x14ae02f414865b3e, 0x1452a4da1423f301, 0x1387824e134d798d, 0x1324616c12f0518c, 0x12ed2d7512753522, 0x12513f8212429cf9, 0x120c448111c90da0, 0x1180006a113df9d2, 0x113c937a10d8acf6, 0x104d8ca31049a6f9, 0xfb2bd530fa09094, 0xf61f9350f39b228, 0xec0c8510eb2a025, 0xeaf72160e6c865c, 0xe4a5f600e1c4d09], fw [0x2bfc25d72b62b51b, 0x2b274e932afe46b3, 0x2abfc0452a7f02f8, 0x2a6810e329b5a565, 0x299fca5e29905554, 0x2923adab291d9d2c, 0x2911048b28edcd78, 0x28c87ae92899664e, 0x28946b0928524ce4, 0x27e784ef27b05dfe, 0x27907732273507da, 0x272419e727216b1e, 0x26d4c7ea26cb41eb, 0x26b7d29726538070, 0x26508ed726141c5a, 0x25e4ed6e25b9c9f3, 0x259943932544aa11, 0x253e482224fa1ac6, 0x2498a1d82446a935, 0x2433fc8f23d9065f, 0x23d3411423adacb5, 0x2348470022f84f14, 0x22af7dfd22a7aef9, 0x229c0b492251aede, 0x223b13de21e3e833, 0x216ae69d213f8797, 0x209a518b2040a2f9, 0x2038d432201e4b11, 0x20033b991f805914, 0x1eb555da1e40c934, 0x1e0908ec1dd676e2, 0x1db9890f1d488752], fw [0x3942f4c3385c0cf5, 0x37c4961b37ab1e16, 0x37a06f32377eddfe, 0x3771cc8e374e3950, 0x371fffd53686ac83, 0x364ee92e3606795a, 0x3600961835f097fb, 0x35e54b5535a873de, 0x34d585f03497b5e7, 0x3435cab933ad5833, 0x339c2d4c3340d550, 0x333a4cfe333863d1, 0x332c8e1033296fa2, 0x32a42bf4324d3a7b, 0x319e76a731826d24, 0x315a84b531221580, 0x31202e12311b7bca, 0x30b8eadc30b4b430, 0x308ce396306c9ae3, 0x303035982ff103c8, 0x2fc023a12fa541ba, 0x2f9ad1e82f70f97a, 0x2f3c49422ec1b2de, 0x2e5010142e351b12, 0x2da8d0202d772d3b, 0x2d6a3d6b2d540e7b, 0x2d3b82562d3796da, 0x2d2165372cb06bc1, 0x2cac34a02c584690, 0x2c3fdbd12c2e74dc, 0x2c201e5a2c1f3738, 0x2c11caff2c0db2ee], fw [0x4acb44c84a944db5, 0x4a54cb0f4a4d5c20, 0x4a3bcf644a15892a, 0x49dc9c0649c23c45, 0x498e10974945f857, 0x491ce6134914ed96, 0x4830cc2d479d9760, 0x4791f19347845fc8, 0x47787a45476fa03e, 0x46effab546ee17cd, 0x46953eb74665ae34, 0x4643da19459f3c03, 0x450e662944997450, 0x445b5005442f38b2, 0x43dcc20e43652f9d, 0x4260f4b742504e1d, 0x420eb91c4203171a, 0x41d221c041cbe3a2, 0x41ca1ca2410b4ec9, 0x40506ec83f67b215, 0x3f0fea583efe2102, 0x3ef87c483ec1b6a9, 0x3eb775e53e2b348a, 0x3defa9343dec6da7, 0x3d8deed33d786a87, 0x3d6306123cf5b5f6, 0x3ce2641d3c6cb4bf, 0x3b9e65b13b9a3241, 0x3b2914be3ad23474, 0x3aacb1b13a72d732, 0x3a3cbb5539cc986f, 0x39775a91395b5a42], fw [0x559ee7e85571d3c5, 0x5554449f5514144d, 0x550bcb9254f241bf, 0x54f1832b548500a6, 0x546144e05450a6c6, 0x544978ad5432c804, 0x5408f53b53bb3a73, 0x53b754c952e0347b, 0x52ab1ae9525e8741, 0x51f16996518ab16a, 0x5181312951665f6a, 0x514d9521512c58a7, 0x50ff5fe950f91e96, 0x50e060bc50def19b, 0x50764df1505d5354, 0x505609ea5016f0af, 0x4fd752d14fcbfffa, 0x4fcb6f204fb45803, 0x4f0ecb9c4eb7991d, 0x4e844edb4e841713, 0x4e815a974e76e47a, 0x4e70de5b4e431e44, 0x4e3fb4f84dfc6af2, 0x4dcb0c024d79df1c, 0x4d6b07754d20fe9f, 0x4cfeea924cfdb2ae, 0x4cf15aad4c61196b, 0x4c3302f24bd77290, 0x4bac9ccc4b3f90c7, 0x4b29ff114b1d5b1f, 0x4b12b76a4afc06c1, 0x4af371164ad69f09], fw [0x626db167625f5b3b, 0x6247c70d6241a840, 0x6228582261fb9ec2, 0x61c8f88e61648ad8, 0x60b6d0e760a92238, 0x6063d4e2604c45bf, 0x6035951660226080, 0x5fb1749a5f953de6, 0x5f360f865edf5837, 0x5e53aafb5e530927, 0x5e0e27315dd0edec, 0x5dc71ae15d1c93c2, 0x5d0fe9b05cdfee57, 0x5c8e1d885c58c6ed, 0x5bcecd0c5bb81c63, 0x5b8fb0fc5b77ab5f, 0x5b6cfc075b4f3dd2, 0x5b3f779d5ae1e2c1, 0x5ac339445a77d652, 0x5a5d7c525a4d840c, 0x59da67a859d5dfab, 0x5999c97c598a9dac, 0x5945e9cc58d2b859, 0x58d1035458a532b7, 0x589dba4a58468911, 0x582b54a95825c701, 0x58160aae57cd70bb, 0x57c96dd357763b3d, 0x5749d1e756bdf9f8, 0x569c637b565e274d, 0x55fbeeae55e79ea1, 0x55c4ebda55b14b9c], fw [0x6c30cbb96c257cea, 0x6c1440286bf00c01, 0x6b8bb81e6b4bb0a7, 0x6b1dbc466aeff51b, 0x6ad69a5c6ab3f417, 0x6a7881f36a4eb9ec, 0x6a291a2369f861df, 0x69ed922a69eca5d8, 0x69ebbcd069c12e40, 0x699a69e26950d254, 0x6905060e68f30cdd, 0x68ea172b68bddb43, 0x68a7b2826893106d, 0x687e589d684f3466, 0x6837029867b92bea, 0x67afe30667a35a0c, 0x6793533d67913504, 0x67254aa6671e04c4, 0x66c53fc066a37966, 0x668f10c26689f475, 0x6682f4aa6679a2f0, 0x664344796639a5fc, 0x65fa236765f7062b, 0x65cffc85656fd1bb, 0x64e8d7bc64970ead, 0x6462b75864283090, 0x641afdf763e3ce75, 0x63c868f063aa7b57, 0x63a45bea6378ebe6, 0x634cf15b6314d670, 0x62fe886262bd02cc, 0x62961a6b6275a1bd], fw [0x7887a737786c45fb, 0x783a33e877dc5529, 0x7795367977929cbc, 0x774c4ef0771c7958, 0x76e10b2176a5504d, 0x767bae6b764d3bb5, 0x7623be6b76007157, 0x75f05f3c75b69e21, 0x75b054b17568e20f, 0x756151317519ec26, 0x7439047073ff70e1, 0x73f1a3d0733b7e16, 0x73045a8572f07f5d, 0x72be71e872bac936, 0x72863b2f7172e689, 0x7143f03c711d9723, 0x7113a34270e512d9, 0x70ae32d270914e72, 0x70803e1d706dc476, 0x705740f26fc34928, 0x6f7022516f5ca69b, 0x6ef8ed4c6ee45ef7, 0x6e88e7116e757ac2, 0x6e6c60536e18fbcd, 0x6e0d4a916e04584f, 0x6df9d2516d66d0ee, 0x6d5c1bbb6d57b999, 0x6cf6b42e6cf5ad94, 0x6cf062a86ce0052f, 0x6cdc8d476cbb17de, 0x6ca0b0b46c7f16ce, 0x6c6fbf076c6980e9], fw [0x872ade76870013c1, 0x86ec8f3c86a6dd12, 0x866c6a53865ce0ee, 0x861d66d385dd14e4, 0x853fbbfb843b3dc8, 0x84283af383ae867b, 0x83aa7086835aeb98, 0x827676d48214c542, 0x81f5c0dd81f05a46, 0x8165fd0f8139ccbf, 0x8107bde380cc21b9, 0x80998bf5807c2458, 0x807ab3d9800805fc, 0x7ff2110e7fde3448, 0x7fab4f587f9c7b5c, 0x7f6855137f4789ef, 0x7f3e835f7f2e5b0a, 0x7f1a332a7f084b00, 0x7ed101267ea91f8b, 0x7e893b857e3b8227, 0x7dc21f0c7d7dd1c2, 0x7d50019a7d3c78a1, 0x7d0510117c1ece70, 0x7c1926ae7bb02117, 0x7b78efe67b41bb12, 0x7b40f9f17afdae86, 0x7a9c9e967a8cf139, 0x7a6674767a22047f, 0x7a041d2779a22959, 0x7979f53679581a0a, 0x78fd9ce278dd523f, 0x78d53ef678a2a1df], fw [0x98811b6397fa95aa, 0x97d90a6897d6e934, 0x976ff210970a7d59, 0x96e824e596a30be4, 0x966a66bc962fd113, 0x95f8898495f80e4d, 0x95debc9095ccb1ff, 0x95b3e56a953e13dd, 0x9495ff26945a8363, 0x943807299425f6f2, 0x942285699410aded, 0x93e64d9e93808fe5, 0x932519d092ccbcce, 0x927f6eff927503ab, 0x9267784c92379b46, 0x91ba4305916c4a2e, 0x906d99cc90353575, 0x9021e9f8900a8df3, 0x8fd6c2988fd2adcf, 0x8efc33878ee29651, 0x8ea5a29e8e6e019b, 0x8e0d48128e059e3d, 0x8d4d22298cc092d5, 0x8c964c3c8c89066f, 0x8c86f1108b9bb468, 0x8b8310438b65d1d2, 0x8b160ad78ae9e306, 0x8ae5fd5c8ad3325d, 0x8a0629bb89dd1ded, 0x89d16f9e89a7ee07, 0x894301ec891a020f, 0x87d07f8a8781c132], fw [0xa65f92aba6389a6e, 0xa5c60375a5891adb, 0xa584b66ca55ad80a, 0xa51b5564a4ad6ebd, 0xa48ab76aa486572d, 0xa4767a77a45f7594, 0xa3f5b751a3e82fc7, 0xa322ac7ba2cf9627, 0xa2a3bd56a259827d, 0xa22df4e3a1b97c7d, 0xa1986806a17ea868, 0xa14b38fba143ee76, 0xa0efd6d3a0c866d1, 0xa08dfc83a08a16d9, 0xa062f49a9fdccfc8, 0x9fc951f49f2ad44f, 0x9ed6a1b79eb4710b, 0x9eabe7a79e8af312, 0x9e62ec7c9e332a23, 0x9dff9cee9da4af1b, 0x9d9a48279d7eba8b, 0x9d5330da9cf01a6d, 0x9c68e2269c661e57, 0x9c47df779be18d83, 0x9ba3ad0b9ba3741b, 0x9b7bf3699b4c99d3, 0x9b1959329ab0aaca, 0x9a743a689a6e35a2, 0x9a54bab59a453dba, 0x99ce061899b7327c, 0x99b3b5c49998d4e4, 0x9923100e98da96ba], fw [0xb4800770b46f0ce5, 0xb3d2fbe7b3ba6714, 0xb3959a2fb333e308, 0xb3314549b2fda88e, 0xb29de20bb299652c, 0xb25facd5b20cfba3, 0xb1dbd7cbb17c5ca6, 0xb14b40f9b1143af2, 0xb105c770b0f29f0a, 0xb03e17fab032e900, 0xb020306bb008d856, 0xaf0720dfaee55dec, 0xaebe62b2ae8146c4, 0xae74b21aae41c41e, 0xade37ef0ad907677, 0xad5c7f69ace672c8, 0xac976e00ac8c3e62, 0xac2583d1ac06c26a, 0xac06264babedbf53, 0xabe926a8abdc07f1, 0xabb11bd1aba2c117, 0xaba0cb88ab877a40, 0xab2432a5ab19afe7, 0xaacc3823aac67f73, 0xaa7bd18faa6889a0, 0xaa2b1908aa26295b, 0xaa1e3f57aa00f4bd, 0xa9c69ee6a96e9e6d, 0xa90c3f77a8c8f03a, 0xa8674754a860472e, 0xa80345e6a7be2303, 0xa6eae9eba6b25449], fw [0xc281c31dc28030d4, 0xc25bff4ec23b877d, 0xc213bff3c20b9b54, 0xc1ebc0e5c1d4c485, 0xc146da94c135c277, 0xc1182d28c0d6ddd4, 0xc085e389c0598884, 0xc0386591bff45905, 0xbfd9bf09bfcf3285, 0xbfc1fcf6bfad4236, 0xbfaac3b8bf52f014, 0xbef820aabed9d068, 0xbe6d09b7be5b917e, 0xbdda87fbbdd41e4f, 0xbcd0ddf6bcc3fec5, 0xbc54dceebc0f7686, 0xbbf31d89bbdcb3eb, 0xbbcdd656bb0e70be, 0xbaf962ffbabf6ee1, 0xba7beff6ba3c8baa, 0xba2a70aaba0d021a, 0xb9d7c435b9a645de, 0xb95e2f45b9246539, 0xb8863140b87342d3, 0xb7eb41d1b7a14069, 0xb79b7ec7b744993c, 0xb726a3b6b7116a87, 0xb7113244b6e1c619, 0xb6b67922b6a6062c, 0xb693f050b66402bc, 0xb65a643fb5ef2715, 0xb5839aa3b56a597a], fw [0xd1298b3ed0be2331, 0xd0a9927ed08018f5, 0xd02381a3d0164753, 0xcff2cd21cf7e1661, 0xcf796a25cf1417be, 0xced0e7b2ce967033, 0xce916146ce7588b1, 0xce4a5c1dce3634c2, 0xce2ac475ce1763ad, 0xce11e992cd923a35, 0xcd7ca700cd2fc2e3, 0xccdf0ca2cccb922a, 0xccbc0049cca16e7a, 0xcc87afdfcc6e05e0, 0xcc593670cb898e70, 0xcb652932cb3d2da6, 0xcb370990cb0d3abe, 0xcaf4b71dca2420ed, 0xc9922cb6c939b3ac, 0xc92a4f1cc8d55ec6, 0xc8ce0360c841fb88, 0xc7e4e378c79d464a, 0xc73d53c7c71e03fa, 0xc694ff72c6411162, 0xc6379dc8c633558a, 0xc5e23177c5c1464e, 0xc58c5dd9c56d0916, 0xc569ba33c54fb6af, 0xc4e55646c45cba95, 0xc31fe1bdc3127e86, 0xc2ece985c2eb9c35, 0xc2b8f2b0c28a8c45], fw [0xe01a024bdffb06f7, 0xdfc2704adf8937c7, 0xdf81c5ebdf7808c6, 0xdf5c982ede3c4727, 0xde380e49de07aa18, 0xdde9eed6dddc44d4, 0xddd7ab7bddcfba07, 0xdd9b41d5dd096d03, 0xdd06cf34dcea650e, 0xdce7b928dc707b50, 0xdc17fd49db903c51, 0xdb2d7b1edafcc0c5, 0xdae5994ada9e9352, 0xda6c1271da46d812, 0xd9f0bf36d9d265e9, 0xd9cd7c5fd9889e48, 0xd9638458d92eff1f, 0xd8c3fb3ad8a689f3, 0xd89cffdbd81025c6, 0xd7897dcdd761c872, 0xd709ef4ed6c7d58d, 0xd68264c5d64e1d82, 0xd5afa298d4f81903, 0xd4f70991d49e9204, 0xd4634ed7d458f998, 0xd40f8c10d3e23c38, 0xd3dc054bd3be799d, 0xd3668d81d358214f, 0xd346d792d2dab3dc, 0xd2c4a84fd27ef54a, 0xd27b026ed19f2dc5, 0xd1888732d13a327a], fw [0xef0d7b76eeaf16e7, 0xeea068d1ee7cca1d, 0xee411ecfee411958, 0xee35577bedbd7f04, 0xedb089f2ed925a08, 0xed6e39a0ed4db9b4, 0xed3ad959ed30577b, 0xec7aa92fec5e2bbd, 0xec59d9b6eb9e8773, 0xeb51ea0ceb3b8fe6, 0xeab625e2eaaf1faf, 0xea9c3280ea4860ff, 0xe9fabc3ce9f08d5b, 0xe9f0115ae98655b5, 0xe962931ae91b10b7, 0xe8fc3acce8f92ec5, 0xe86235f1e854e89a, 0xe8230ec7e7abcb47, 0xe761425fe6d10071, 0xe6cda4bbe6b0c11e, 0xe621b3f1e61b6d7c, 0xe611fe29e60618b6, 0xe5fabab2e5afef57, 0xe53c3473e53b3173, 0xe5183ad3e4d37a47, 0xe4b58272e49d9804, 0xe461e5cde35c7e12, 0xe30afa74e2dd4c19, 0xe2c14e6ce2b1d046, 0xe27e3e7ee276ecc5, 0xe26d9fd0e210536e, 0xe05fc8a9e042b114], fw [0xfe3e8c70fe3880e1, 0xfe1b6ec1fd87c051, 0xfd785123fd1c1c6b, 0xfd036847fcf4f2e5, 0xfceb87f3fcaffc7f, 0xfc7102d1fc42df46, 0xfc1244aafbf6494f, 0xfbea8698fbe6792f, 0xfb515d89fb491672, 0xfaf704b0fac6550e, 0xfabcb248fa867da8, 0xfa286adbf9d19b1c, 0xf9caa935f9789cf3, 0xf9771618f9340d7a, 0xf9331672f900978f, 0xf8e48899f889f889, 0xf849ca7ff811e0b1, 0xf7b5bf36f7981c43, 0xf7648bbaf6921be2, 0xf66ead18f668b28e, 0xf5d7e8a3f5c899f4, 0xf5c5ce01f5a30c68, 0xf5492f88f52d5144, 0xf502c6e2f4ec1639, 0xf4eb43dcf37a6904, 0xf2aecb4af28ed1a1, 0xf26b9843f1c6cd31, 0xf1b25e3ef1a9c7ab, 0xf0854e2ff078eb39, 0xf0461fbbf0332ff0, 0xf0102beeefae46a5, 0xef84b9a7ef767f66], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdc0e67ff6b0f6e, 0xff38dfbfff1e9088, 0xfeaee302fea461b5, 0xfe7fd97ffe67022d]]
def HTl6 : List ℕ := [fw [0x6932f70068aefd7, 0x664b24d0618e800, 0x615805805ff6571, 0x58b8cbc0574451e, 0x56a1f3805538cbe, 0x53a471b04fd34a1, 0x4db157a04d8e846, 0x4c7490f0488b1b0, 0x46c896e0456dcf3, 0x41250ce040eba5b, 0x40be40703e780cc, 0x3d958a003d62a91, 0x3b6587703b0767e, 0x3ab92f803933ed7, 0x388b1cb03882867, 0x37117db036172fe, 0x347b21b03430584, 0x32bb53003075c0d, 0x2dcb2ae02cb2143, 0x2c00de402acb5ee, 0x2a30b1802892d12, 0x27eabc502683442, 0x25a238f02414c3d, 0x22a4df7021c4a73, 0x218d68001bb7053, 0x1b4f2ba01b04b2a, 0x16bc799016433b7, 0x1432e3b01022a7f, 0xce7610009fd4c9, 0x89886f00827cc5, 0x262d6a0017294f, 0x172846000e35ce], fw [0xcefbb530c95bb29, 0xc3ff0980c159282, 0xc1102e00bfa5237, 0xbeb6a350bc99dd8, 0xbb09d430b9469fd, 0xb5a3dd40b59e049, 0xb24894f0b179353, 0xb15da9b0b11f4f1, 0xaffe5ad0ac6d71b, 0xaa6e0640a9660b3, 0xa93102c0a914fb8, 0xa7629b20a4216cb, 0xa320e9e0a2807c9, 0xa233c150a1bc223, 0x9fd673309e9f541, 0x9dfc6eb09d52644, 0x9d4bb6f09922109, 0x9795d55095b1469, 0x94aab7c08e10da3, 0x8aa1ea508a73067, 0x89de3b8089cafb7, 0x889afcd08743208, 0x84b19e7083dcf5f, 0x834c6ac08170a07, 0x813e5f00812aafa, 0x7f6929a07af9d34, 0x79bed9d07938a2d, 0x78ea6100777f7fd, 0x769557407671e22, 0x75c9e700732fcfc, 0x7146c2e06efc61b, 0x6ee2cce06d875b4], fw [0x1545038c15343f13, 0x1520fddf14c669e1, 0x14c0387c14a7118f, 0x13dc0e5513da9263, 0x13cdab0a1380e757, 0x136ddfe6136781af, 0x136091f5132fc167, 0x132622ea1324616c, 0x12f0518c12e0418a, 0x12d7c19e126f3fcd, 0x125325bc124c0f23, 0x12360396120c4481, 0x1206c7b611f9e350, 0x11e8e53d11df46c0, 0x11defcaf11c51483, 0x11add074118d1bbc, 0x117f0af8117b4552, 0x117ad9f0115923ac, 0x111cdd6811077624, 0x10bf1ddc10b00f99, 0x10a4a7f41084a65b, 0xfb9e7fb0fa09094, 0xf9caf7d0f974e22, 0xf8d05e80f642868, 0xf4912670ebbf503, 0xeb1fb760e812a6f, 0xe5ec6f40e3fa052, 0xe3b96370dd8045d, 0xd80b55f0d59a055, 0xd56aa200d3ff977, 0xd2f237f0d236eb8, 0xd03957c0cf82a64], fw [0x1d79055f1d6a38cf, 0x1d60c0a51d41154e, 0x1d0e3d6a1cef27c7, 0x1cb72fad1c5d24f3, 0x1c5bc0551c482399, 0x1bfb80651bde8b12, 0x1b7ea8161b7a38eb, 0x1b3ad4d51b2fa639, 0x1b19aa481aec414e, 0x1ae0826e1acce5cc, 0x1a6b628c1a65009d, 0x1a1f58081a17719c, 0x19dfd34919cb24e3, 0x19bf5a5319aed485, 0x196d61b0195ab50a, 0x195a71f4194fac75, 0x18ffbeda18f9f98f, 0x18f668981893587b, 0x185b7929185af6c8, 0x18310e99181f078f, 0x17fb402e17dafb14, 0x17d6367817ce6774, 0x17b4d09417a2816b, 0x179faad917786759, 0x1770c1631761cc59, 0x172d6ab61726b07a, 0x17163d8416b8142a, 0x16941ef9166db182, 0x1653bf44161ce704, 0x15e68e8c15df9c4f, 0x15c10a0615c05c06, 0x15675b74155bf8a1], fw [0x25549781252087a1, 0x2517bc4325058dba, 0x2500103424fd4e99, 0x24fb0b5224cd7515, 0x24c18a632498a1d8, 0x2497b1f5246301bd, 0x245614f3244b2291, 0x240d745923f8951c, 0x23f11bb923e86b59, 0x23d9ff8523d34114, 0x23b850cb236fbb4f, 0x235bd38d2328e579, 0x22fac39d22cd3db3, 0x227ac6f622756a0f, 0x225e4f552239d4a6, 0x22232b8d220858fb, 0x21e50b8421e06775, 0x21d7243c21d0c6a9, 0x21b51c5d21595c28, 0x2146d6d52138837a, 0x212aa7f72122de52, 0x20ebe69820c9bfdc, 0x203a7a302024ff2e, 0x1fc98b7e1fa5bb73, 0x1f9d80461f8ec95e, 0x1f8ebd541f33cb91, 0x1eb70dcf1ea85f1a, 0x1e7f769c1e4e549d, 0x1e4a66261e4455a7, 0x1e40941d1def3364, 0x1dda916d1dc01ec9, 0x1dbb23841db77501], fw [0x2cbf14fb2cba5701, 0x2cac34a02ca59679, 0x2c74f1cb2c590d9a, 0x2bdb65872bce60bc, 0x2bad64fe2b950a04, 0x2b8aa8092b6ac13d, 0x2b2d31d52b274e93, 0x2b1750762b1505fc, 0x2aec58b72addda60, 0x2a6a2fcc2a5e28d4, 0x2a27812929fc3e6b, 0x29e3a43229be6e62, 0x29b9bc4629925456, 0x295c83342945c723, 0x2934eb71291d9d2c, 0x2902587428f4e7cf, 0x28d410ae28c2e5c7, 0x289de797288b2e77, 0x287b1fef28738a99, 0x28726fef28610579, 0x2850281d284fa67e, 0x283788c227fcf899, 0x27cdecf127cae46f, 0x27a67e59279b02dc, 0x2773f2f62756e569, 0x26c52f2226b148ba, 0x26a38ce226813d30, 0x266283df2648cdfb, 0x2646e68d26425bb8, 0x2642344526031bc8, 0x25dd406e25912328, 0x2575df202556ee13], fw [0x360d57033607af69, 0x3603772935e9ca6a, 0x35a83c4f35a1e832, 0x359af8eb355ac24b, 0x3533fdfa35277141, 0x351467af350d9816, 0x34f5c5d53497b5e7, 0x348e6a9034527390, 0x344c3ca3344c0539, 0x3436a2d3341fbb1e, 0x33ed983b33e86f24, 0x33a4e486339a6dac, 0x336c8090335d3cde, 0x3351ed05332aec07, 0x32eb39c632e52ecb, 0x32b4a74e329f2302, 0x3289be8d32270c99, 0x321c6e7132091c98, 0x31d9622131936d3a, 0x313896523086158d, 0x304fcd393034f161, 0x3032909b30292a03, 0x3028abff2fee4db9, 0x2fd36a2c2f998fad, 0x2f34ba862ef350ea, 0x2e9a82152e85a006, 0x2e69ad3e2e351b12, 0x2e28a9d22dff92a6, 0x2da9f0fc2d7a1469, 0x2d58ea112d524b56, 0x2cfdf7b62ceb4e96, 0x2ce898a92ccac9f7], fw [0x3d372cc33cfafee6, 0x3cf5b5f63cf4dfe4, 0x3ce9ac6a3ce4a69b, 0x3cc44fdb3cb8aa0e, 0x3c9f32c03c8834a1, 0x3c7f10a23c664e2c, 0x3c47a65f3c14d048, 0x3bbf79d63bbbf732, 0x3bb4f16b3b8c66af, 0x3b7ab93d3b6f4000, 0x3b4dd3413b28835b, 0x3ad234743ac5f47e, 0x3a56acdd39820880, 0x394f98bd394bb313, 0x393d841139037a89, 0x38ef058d38ed78b1, 0x38a3e106389edd1a, 0x389861e23855e3e0, 0x381a92fe37f44767, 0x37ee361e37e5b51b, 0x37d6a2503787ad32, 0x377623c9376be93d, 0x37540354374104ed, 0x37366f6a37357197, 0x373358703729cf95, 0x3704b63336f29c1d, 0x36f0d51d36ea5170, 0x36dbd3ff36c8d7ed, 0x36aea02736900015, 0x367a9b4a366dd959, 0x36604245365f9ca7, 0x3645d04136320744], fw [0x44f2b87544f2279b, 0x44c5a4e844576c02, 0x44053c0943de5198, 0x43a81312439405df, 0x4384e2e74369d6bf, 0x4323236d42f91670, 0x42f1c47d42ddd728, 0x42abb1c24291bff0, 0x4274b01f42526ddb, 0x4229fd484225a30d, 0x4218132841d221c0, 0x41c44dc141b3dacb, 0x4176d27f416822a1, 0x4164e7c441035073, 0x40f2340240e61146, 0x40d3554740bcae28, 0x40b7105b40924a10, 0x407e9f9040732dbb, 0x406b3e4f40655127, 0x405145c1405104aa, 0x4044139a40396fe5, 0x4022bf3c40099f86, 0x3ffc55923ff1fd43, 0x3f67b2153f510bac, 0x3f3c41a53f310743, 0x3f0354813edc6ab5, 0x3ecf6bb03e8d662f, 0x3e6cb0d23e3ba611, 0x3e3609bc3e00c8bd, 0x3dd33d763d9d8457, 0x3d8e8c6c3d79a45b, 0x3d6766453d405502], fw [0x4bc31bf64b77e16b, 0x4b675d234b65e071, 0x4b22a7294b12b76a, 0x4b02f8fb4accd105, 0x4acb44c84ac5a063, 0x4a988c404a8e5f0a, 0x4a7afd1a4a32840d, 0x4a183ba649f68d0d, 0x49f0562049db0ab8, 0x49abb92149aac583, 0x4998d4fa49775f41, 0x497031284959807f, 0x49516fbc4948fe03, 0x4938603749109a0d, 0x48e2eaba48e1f2ee, 0x48d26952488f5343, 0x48392b704806ecf6, 0x47deb29547d1d364, 0x47853fbc47787a45, 0x476f033b4720f876, 0x470acf3b46eba8a6, 0x46c7ebfc46c64004, 0x46a27ea6468d17e5, 0x467ef80d4676500e, 0x46718137466af20a, 0x465311224635139e, 0x46261864461fd711, 0x460719374600bcee, 0x45dd612545926736, 0x457cc265453da92a, 0x4528484945147d9e, 0x4505e93044fe0b4c], fw [0x5311cbfb52f7a667, 0x52edd35c52eb2a1c, 0x52bed4cf52ab1ae9, 0x528f1acd525e98e6, 0x525ba4a252553aba, 0x52434c3d522c4e1e, 0x51edb51a51e69064, 0x51de28c151d6b4fd, 0x51bf661551a09652, 0x5197e82a51813129, 0x51412a2950ff5fe9, 0x50f5858750ded4de, 0x50cd8ef1507addb5, 0x5075f64d50663018, 0x50509c9b50144341, 0x4ff6902c4fee9a90, 0x4fe9f1bf4f7db2ce, 0x4f73b6b64f558c8a, 0x4f25ec0b4f19dad2, 0x4f0120234efc9826, 0x4ee0c9c94ecfc828, 0x4ec081f74eb15627, 0x4e6ca2474e5e09e1, 0x4e52398d4e3fb4f8, 0x4e2f151a4e029160, 0x4df970d44df7bbcf, 0x4dde70f84dc472c5, 0x4da08ed34d9860e4, 0x4d6d418c4d520d24, 0x4d026a894cef37a1, 0x4c880c0f4c635f59, 0x4c51f87a4be4b273], fw [0x59bdc72859a95586, 0x59a8b05a597f66d9, 0x58ef216b58cbcd36, 0x58cb146558ba0f1c, 0x589fa461588c4a90, 0x5881f0a55867cbc8, 0x584a45d0583b8eeb, 0x582540dd5808539b, 0x57e3bb4757de3e27, 0x57d4c31257c7a5f9, 0x57c7352857c3d5d6, 0x57bcd2e6579c5a38, 0x5797b78f579469e2, 0x576e7f88574f109d, 0x5742ac43573c728a, 0x5722573d570b591e, 0x56eccc3056a12e97, 0x568b435356285756, 0x561f58ed560f57cc, 0x560563fd55dd8962, 0x55cfdab355b6af94, 0x558a8d5d557fada6, 0x5572fe3a555c4d91, 0x554918fb55108790, 0x550e5e435504c70b, 0x54fdb146548500a6, 0x54658284545cc801, 0x5456670d544978ad, 0x540257d553e7b9c3, 0x538a9332537a6376, 0x5379c1a25369b9cd, 0x5334dfac531dbdd8], fw [0x60e9ef8b60a7ce31, 0x608cfc11606feb0d, 0x604c45bf604474c1, 0x603595166016ad96, 0x600aeee95fe07e22, 0x5fd72ced5f9f3a6e, 0x5f7572675f69fb07, 0x5f51f56a5f4fd29e, 0x5f1f363e5f1f1a5a, 0x5f1d693e5f14990d, 0x5f144aa55efde864, 0x5ef010d75ee9d9ea, 0x5ee7e6bb5ed73985, 0x5eaec3c85ea7c5bc, 0x5e951c5b5e778acf, 0x5e2e53f65e2bbe89, 0x5e2b7cad5e10cfa6, 0x5e07aa125db4b1b3, 0x5d88d70d5d5dbb13, 0x5d42ed7f5cfb7add, 0x5ce13a295cdfe465, 0x5ccce0f75cca1287, 0x5cc511f35c64861a, 0x5c4072895c1a698b, 0x5bebf83b5bcecd0c, 0x5bb5c93d5ba9ad25, 0x5ba05b6b5b605e77, 0x5b345aac5b2df144, 0x5b20dbe25b1dbea6, 0x5b15a6245af6b500, 0x5a97205a5a8beb00, 0x5a3ae08d5a0f9037], fw [0x6725d1e866ea4543, 0x66e161eb66d8d26d, 0x66d43e0066b536bb, 0x66999f0466859167, 0x6679aec2666aa8b7, 0x664febc86647fb72, 0x66444f9e663c9d2d, 0x661bf24b65d4eb4d, 0x65a6f69865a34299, 0x65947cf1657df96d, 0x652ca25c6521cc4b, 0x64e8d7bc64db50fe, 0x6492371164835f16, 0x642817c9641fa5c7, 0x640b177263fd8c67, 0x63e8672863b1673e, 0x63a6aadd639c333d, 0x639318ce63828a75, 0x6375bd91636e62fc, 0x6344a85063438c00, 0x633fb4486334030c, 0x6330f7c3632f95fe, 0x632b10ca62fe8862, 0x62b9a242627e7214, 0x62325765621c660f, 0x6206bdaa61cef076, 0x61c7692f61a5cf49, 0x61a2537a61a164ec, 0x6190396461885d31, 0x6184090d6151d8e2, 0x614c3565613af8a3, 0x610276b660fc36a5], fw [0x6fc357116f9abf47, 0x6f48bcfa6f2ad5a2, 0x6ef6ca496ee0a4c3, 0x6ea6b48d6ea0adb1, 0x6e7ed2856e753408, 0x6e544b136e24555d, 0x6dff03216df0fd75, 0x6dc61d146dac6d18, 0x6d92fe766d7b746f, 0x6d78dc8f6d60ec63, 0x6d57aff86d550b24, 0x6cfc1d1d6ccd56e8, 0x6cb955376cb52819, 0x6c73076b6c58a2a8, 0x6c07c39c6bee19fc, 0x6bdf47886bbf29ad, 0x6ba266e66b9fd01e, 0x6b9375f56b832641, 0x6b73f4306b4a76e6, 0x6b3edec36b1717b7, 0x6b0dd3cb6b08db96, 0x6ad70d2c6ad2172a, 0x6ac1160b6a8f9a8a, 0x6a5d3eb569f861df, 0x69df321e699a69e2, 0x695fc5d4695fbceb, 0x687158b8685f8b20, 0x685f28ba682b1300, 0x681fae97681741a2, 0x681737d86805c64b, 0x67ee558d67e6601d, 0x67a2b2fb6761f8ec], fw [0x752ebe77752945c3, 0x7512427475098d4a, 0x7504ecc374f604a4, 0x74c6fbe174c333d7, 0x74bf5ce474b8b28a, 0x74942a54747b5302, 0x745513857452dd45, 0x744b37997440eba5, 0x7439047073f7b9a1, 0x73cfd80673c20bf9, 0x739950b8739659cf, 0x73777b0d73623aa2, 0x735771027336f0a6, 0x730f3f0372e8d787, 0x72c30a8a72b2d44c, 0x72a48a3d727fad8e, 0x727c7bd47276ba15, 0x727589977265cb2b, 0x7263311c724ebb6b, 0x72412c797240f8f0, 0x723caaea722bc88c, 0x721667a971be95bd, 0x71a95d477148e449, 0x7143f03c713fdf29, 0x713665c67113ed55, 0x71088f5170cbdff7, 0x70bfc54e70ba4f3a, 0x709fa86170918954, 0x7069f4417067b26c, 0x705e9689703e3c53, 0x70260f726fdefa0a, 0x6fd38dd46fcf0696], fw [0x7c5c0dfe7c2897f4, 0x7c1347b77be4f7ff, 0x7be0b71f7bca9ff7, 0x7b9322ce7b6f8084, 0x7b2698fb7b082fa9, 0x7b03cd5f7a667476, 0x7a3ec83f7a1b5015, 0x79c307f179902b78, 0x798ae43d7985150f, 0x79581a0a794ef36e, 0x7928c30079218335, 0x79127c7978f3fc58, 0x78a2964a78a02ea7, 0x7892222e788d0cf0, 0x7881a413787c0e3f, 0x7865ad3f783e2c1a, 0x78395e4a780b0222, 0x77e30dd077ae3177, 0x77ac82b677a3379f, 0x779d2f4f77445e27, 0x772aef767724e652, 0x771c795877190dd1, 0x771712c176efb838, 0x76caaf7476a69033, 0x768cb58a766dac95, 0x7664f7067661122b, 0x7660853a7646db62, 0x761ce7d97612cb82, 0x75f2da3475f05f3c, 0x75c0447075bc32bb, 0x75a2dcd37597a6d4, 0x758fae9c7556a697], fw [0x84e207ee84d9e748, 0x84d87dd484d36443, 0x84ce2071847fc16b, 0x844bab19844445cb, 0x8422ec0284194d85, 0x84094ecc83fa5631, 0x83e2500783cc5b19, 0x83b4115583a63b28, 0x83a093f483742651, 0x8368866783598174, 0x83429f1e833fcbaf, 0x82f47d3582d71830, 0x82d68adf82a5f0e2, 0x82a4f99b82a2dceb, 0x8296831e82726059, 0x81bd04b781b0c7fd, 0x81afbeea81ada98b, 0x819233798163625d, 0x80e2f84080c26ce3, 0x80aeefb0809d9bd1, 0x808e8264808c8a4d, 0x807372ec804ee737, 0x803cc35280109b81, 0x7ff9ead87fde3448, 0x7fcb8bb17f63461b, 0x7ed101267e69ba67, 0x7e46ae357e40ba8a, 0x7e3311eb7e03a49d, 0x7dd64a2b7d79fc04, 0x7d209de37cf73805, 0x7cf107fe7cd46154, 0x7ca879ad7c7cebea], fw [0x8b05d31b8afebeb4, 0x8af36a7a8aef3654, 0x8ae9e3068ae5fd5c, 0x8ada1e688acd5f40, 0x8a8fa7f18a6b418a, 0x8a64cc588a5e88be, 0x8a1001b18a008ca7, 0x89d352bb89d16f9e, 0x89c85f2e89bf7a58, 0x89bcb7a189b23654, 0x8993e4fe898dae1e, 0x89813bde8974d6cc, 0x897050c8894c610f, 0x89493de4892fed25, 0x890d0619888e4155, 0x8886354188597b54, 0x8856edc9884bd24b, 0x88381ba08822bbda, 0x882095518819a314, 0x881587d38800ae85, 0x87f3830387bb1bce, 0x879bc800879bbc26, 0x878e30c787810853, 0x877ed770875e53c1, 0x8737731a871b15a8, 0x86f5bb0a86f22a13, 0x86e0fb8086a40fdc, 0x86a0538986850f56, 0x86693a85865c06ee, 0x85d7f42c85aa3737, 0x859452478584a3ad, 0x855bedf08548a273], fw [0x918eb973918bb31d, 0x9189117c91669bd0, 0x9162c4d8915eb1a8, 0x9157950891467d2c, 0x91276c34910845fe, 0x9101373b90db5cf2, 0x90ca658690b76808, 0x90a2abe49073524e, 0x9060e11e90305af4, 0x9021e9f88ffd1398, 0x8fd763458fceae96, 0x8f9af2e38f7b7330, 0x8f551da38f292e8c, 0x8f0fa4b98ef4be93, 0x8eddeaf78e9e445f, 0x8e6fec468e6e09c0, 0x8e48a51b8e46afc7, 0x8e3e34268e0c0043, 0x8de080f18ddd77c7, 0x8dcd85558d214e25, 0x8d0d1e9b8d003ce3, 0x8cffc2e38cfbdf13, 0x8cc87de38c60a3d8, 0x8c4402dd8c401722, 0x8c2027878c1596b0, 0x8c11c6128c0edd60, 0x8c0ecc908c0dd973, 0x8c052ba88bc9c45f, 0x8bb197448ba013fd, 0x8b911f378b88501f, 0x8b7036188b6e7e06, 0x8b56898e8b1f41ff], fw [0x99b0170699ad0fa8, 0x99862e0f99669183, 0x9920fd3a991c6fcc, 0x9912d14f99022e8e, 0x98ee759998da8713, 0x98a6c54a9846f668, 0x9810a68597f9f5dc, 0x97f2a86b97ca75d1, 0x97be70a397bd37ac, 0x97ba2fdd978e15d1, 0x9780d2619754e17a, 0x9754ad5e96e034f8, 0x96bf208196b8e04e, 0x96a9d12596a706d9, 0x96a560e396329be1, 0x962b9b9896168f4e, 0x95f7b9ae95ef1f4c, 0x95cb328c95c4aef9, 0x95b4b4fe95b3df2a, 0x95abd6409589ad15, 0x9585aada9550d39a, 0x95187a7b94ad219c, 0x94842366945a8363, 0x93db298693d2a022, 0x93b1ab8d939cc563, 0x93932dd29306afd2, 0x92fd286792f71c99, 0x92e252ec92cc92cb, 0x92cb679692c295b1, 0x92c100a292ba53b8, 0x920e6a5d91ff9633, 0x91bfe75d91924cd3], fw [0xa20d2b43a1be267b, 0xa1b2f6dda1b24158, 0xa14c3c4ca12f11c4, 0xa12d7ae5a12cdec6, 0xa127c568a12317f2, 0xa11f44caa11477ce, 0xa1000894a0feaf72, 0xa0efd6d3a0c78403, 0xa0ae32bba08dfc83, 0xa067f809a0406862, 0xa0182feca00f5b07, 0xa00ac1c1a00a34ae, 0x9fed37ee9fc6e30a, 0x9fb88e9c9fb602ae, 0x9fb41b2e9f8d34b5, 0x9f893ec09f51d183, 0x9f37fe7b9f27ad38, 0x9eed57619e9556e8, 0x9e49c62e9e32f7f2, 0x9df4ae6a9da4c802, 0x9d8dffcf9d86ffa9, 0x9d529b709d5127ae, 0x9d5071939d1a191b, 0x9d1633719d1326de, 0x9c01a5b39bf8ffc1, 0x9be681909b7d3b49, 0x9b6bb17c9b64980f, 0x9b5f52e99aecbbf0, 0x9ad6c2fc9aafd356, 0x9aab6ee79a819085, 0x9a7cf7699a420ddf, 0x99d1efcd99ced794], fw [0xa9d1c4b0a9ce060f, 0xa9c0152ea9af0f87, 0xa9a6bfeba9a67967, 0xa98e154da98524e9, 0xa92e2d98a8fe46d4, 0xa8f59f6fa8ece830, 0xa8e44b7ca8c8f03a, 0xa8bc52aaa85a9b83, 0xa8246109a80dceb3, 0xa7c49a86a7866550, 0xa7603208a75e4f20, 0xa75bddc6a72fcc9a, 0xa702e61aa7029046, 0xa6e9f50ea6a31521, 0xa68f6006a68ab978, 0xa671f974a65b8185, 0xa6389a6ea62c7feb, 0xa5d47471a5956baa, 0xa584b66ca564d075, 0xa52fb90fa52f90d1, 0xa52dd3a6a51b5564, 0xa4f49bb6a445352f, 0xa422b256a40c1667, 0xa40b4c59a4091fca, 0xa3d451eaa3bf207c, 0xa3a7ff3fa3687c99, 0xa31b3480a315b72c, 0xa2d62a40a2a047ed, 0xa28a2c0ba28631b2, 0xa28337e4a27c221f, 0xa2734e6da26c9760, 0xa2546592a252200d], fw [0xb119d604b1036c66, 0xb0fbbbdeb0f48ed1, 0xb0e1551eb0d9271b, 0xb0c0bcd3b03e17fa, 0xb0352939b002a9b4, 0xafffcddcafe6275c, 0xafc2402caf97f028, 0xaf7f02efaf7b1593, 0xaf7677eeaf512925, 0xaf100f7faefe7cb0, 0xaef4862eaef191ea, 0xaeccfe59ae84e7c0, 0xae724042ae6ca245, 0xae5b88ebae4b1db4, 0xae4adec7ae353160, 0xae0623aeae007366, 0xadf3fb51adedbebe, 0xadb4c002ad628a20, 0xad5057bdad48f68f, 0xad11fa4cace689e3, 0xacd82c30acc914db, 0xacc7f8e4aca32dac, 0xac976e00ac94eb41, 0xac8c7cd9ac6b51b7, 0xac4d5c31ac37eabf, 0xac087e94ac00609d, 0xabdd319dabbaa8cb, 0xabafc81aab9bd32b, 0xab811cbaab663d37, 0xab2c1fabab111033, 0xaac50262aa9af43b, 0xaa61505daa00f4bd], fw [0xb604863ab5fa5ed6, 0xb5e1d0f3b5cd94df, 0xb5cd8411b5ac4052, 0xb5958377b571cc99, 0xb561ba7eb55f1e0c, 0xb553f014b54ec16f, 0xb51b1180b51a241f, 0xb509174db5007784, 0xb4f5eb00b4e4eca3, 0xb4da7500b4d8eebd, 0xb4d17c33b4cff8fb, 0xb4bf3e8cb4ba0190, 0xb4ad9ef8b4a3ab1f, 0xb49e29eeb49c9245, 0xb4800770b47a77ef, 0xb479a88fb459c31e, 0xb4462f67b4318245, 0xb421d9dfb41ed925, 0xb40088e3b3cb0f28, 0xb3a1ad3cb3959a2f, 0xb38f6598b38249f9, 0xb35a25acb34c5bca, 0xb349d16eb3314549, 0xb328e62bb3200ce8, 0xb2f6b4edb2be3298, 0xb29e4bccb29de20b, 0xb275b5c7b2208df5, 0xb21c0e29b21667ca, 0xb20798fdb1f9b823, 0xb1f79671b1de0c9b, 0xb196a9b0b1818884, 0xb1622eeeb1362f01], fw [0xbdb1e830bd68b403, 0xbd0b9bf3bcf1eecd, 0xbcc0c34ebc906b75, 0xbc766b53bc607b4b, 0xbc312ad2bc2fea1a, 0xbc295064bc0b1514, 0xbbffe84fbbe7e2b2, 0xbbda3273bbd5cade, 0xbbce0ccabbc58bdc, 0xbb5e5643bb5a0e05, 0xbb1ee347bb08e9f2, 0xbafe2c04baf9264f, 0xbae7fec9bacdf83b, 0xbab31654bab25533, 0xba93c191ba90c32d, 0xba805037ba5d04ad, 0xba4a9efbb9b73d2f, 0xb9837310b942d9e2, 0xb926735fb8fb9de1, 0xb88d355bb868d083, 0xb8469a38b8393701, 0xb82f9884b7f90279, 0xb7b4ec81b7b144c0, 0xb7a87b98b7a77a9c, 0xb7a224adb7999585, 0xb789503ab76bf2a3, 0xb7661b2ab762abe3, 0xb7623ff8b74db06b, 0xb74b8b79b73253cf, 0xb7127960b6f1de83, 0xb6c7316fb65c7af2, 0xb63ee5a3b60c1b4d], fw [0xc410bbc2c40efcf9, 0xc3f6bb1bc3bd28ae, 0xc39c412cc3774f33, 0xc36ebfb5c3580f0c, 0xc33e1c28c31fe1bd, 0xc31fba4ac2e5d910, 0xc2dde8bac2b8f2b0, 0xc2b1df93c2ae43cc, 0xc28aa360c26e4e0f, 0xc25c0deac2392fe1, 0xc1fe1950c1f24aa5, 0xc1c826f5c1be8878, 0xc1ae685ac16d396d, 0xc153e197c0d05489, 0xc0cad358c0ab2801, 0xc089cd4dc0789e75, 0xc0691bdfc03d7cfb, 0xc033f339c00dac54, 0xbfaac3b8bf9c86cb, 0xbf862addbf6fc017, 0xbf66a777bf5a23af, 0xbf57d443bf52f014, 0xbf4f8f8abf4ad968, 0xbf43028ebf293e66, 0xbf0dd69ebf07117d, 0xbf02991ebef14702, 0xbee8bac9bec7a415, 0xbeb8e531beafdea1, 0xbe8de5cabe861d7d, 0xbe606c27be510797, 0xbe3a62aabe375234, 0xbe1b1c3bbdd3a498], fw [0xccdc64f6cccbbdc6, 0xccbce3d8ccb6dfa5, 0xccb03648ccaa8543, 0xcc83d331cc4fc839, 0xcbbbd045cb762b51, 0xcb280387cb05d3fb, 0xcad65b13ca1ed17e, 0xca1dc20cca0d9f95, 0xc9f9e942c9f0077d, 0xc9c54a7fc98a0752, 0xc97fb213c9634430, 0xc908f4b3c90891e5, 0xc902bdc6c8ee8ff0, 0xc87ed9cac83b6213, 0xc82f3212c829633d, 0xc814d077c80b51b2, 0xc8016c57c7f038b7, 0xc7eb60cac7ce7ffc, 0xc7a1bae9c6f32bfd, 0xc6d03c74c6c5e640, 0xc6b03d85c69c39b8, 0xc6866f27c664d650, 0xc65dea7ec65043b9, 0xc5dac944c5d3fcd0, 0xc5c5d044c5a6d170, 0xc5617b5ec519859c, 0xc5074600c4fb03b9, 0xc4ce1820c4a4cedc, 0xc4a022a0c4989fab, 0xc495ab67c484dbef, 0xc4777969c45d619a, 0xc438a043c433d28f], fw [0xd54d54bcd521bf72, 0xd4f81903d4f3a907, 0xd4e4b754d4db236b, 0xd4aff042d48350a9, 0xd4666a32d422c230, 0xd3e340bad3e23c38, 0xd3db6bb1d3d3beb0, 0xd3c9ef9cd358606c, 0xd358214fd344c0fd, 0xd310a751d2fe63f6, 0xd2f67282d2c1fa50, 0xd2ab6bfad2860750, 0xd2689ba7d2460d6b, 0xd20e71a3d1fdcf4f, 0xd1daf9cdd1d4d5c9, 0xd1a401ccd19125b2, 0xd18bfc2fd1832629, 0xd1554a2cd13eb5c4, 0xd1298b3ed0d27a20, 0xd088dc6ecfeeb878, 0xcfdd3112cfccddee, 0xcfad77a3cf92caec, 0xcf6d908dcf54964a, 0xcf1d09b5cf1777b1, 0xcf012225cefe3831, 0xcef91e64cef3f6d5, 0xce8b93f1ce748fa2, 0xce348e55cdcd426e, 0xcdcc530ecdc3b856, 0xcd6fa6b8cd503c82, 0xcd2dc0a6cd1adbd5, 0xcd10ebb4cd105a88], fw [0xdc7a9400dc1c0c57, 0xdc027495dbf45d36, 0xdbd77999dbb2fc2c, 0xdb976364db92756d, 0xdb486c6cdb4225f7, 0xdb3f7f6edb38b6a4, 0xdb2cd131db21732d, 0xdb19de88dad6a7d2, 0xdaab5f7dda6c1271, 0xda43cce8da22060c, 0xda1ca036da080e75, 0xd9fa32c2d9df90e4, 0xd9dcb9c0d9d265e9, 0xd9ce7969d9b5c741, 0xd9afe2f4d9922375, 0xd98f2f31d912d932, 0xd90a3f8cd8f404b1, 0xd8c4d4fed8a8560c, 0xd89cffdbd889f28d, 0xd883368dd8820237, 0xd855f910d831b2ef, 0xd8056dccd7ead67a, 0xd7e806e7d7dd495e, 0xd7d5a0fdd7bc8643, 0xd7b64f56d7a4f6f9, 0xd79da540d784272a, 0xd78352ded75b7e66, 0xd7370be9d6554c79, 0xd651ee27d64d6561, 0xd605bfe0d5c54088, 0xd569698fd5629fa9, 0xd551a45fd55017d2], fw [0xe3c7214ce3a6be60, 0xe3a38298e3706c8b, 0xe367d1d3e35c7e12, 0xe35c0ff6e359c153, 0xe34a20a0e31baf6b, 0xe300ae3ee2f455ff, 0xe2d7426de2b91283, 0xe2570ff6e227bc1b, 0xe22500b3e1f37b1c, 0xe1d67ddee177f536, 0xe1733c88e158196d, 0xe117efe4e109c348, 0xe102e97ce0e5bbd3, 0xe0e3b70ee0c83447, 0xe0c53feee099b830, 0xe0783d4fe0624861, 0xdfff57c5dff24754, 0xdfdcde5ddfd88c66, 0xdfd5d82adfc2eafb, 0xdf8a6a7ddf8937c7, 0xdf741900df6f197a, 0xdf2c7066df2174b7, 0xdf1745d6df16c9d5, 0xdf075daddead0e30, 0xde92a96dde792a93, 0xde2dc1aede22f347, 0xde1fe740de131a4b, 0xddcfba07ddcd7cba, 0xddca7315dd99a89c, 0xdd87a724dd7ba115, 0xdcd283c2dccb0110, 0xdc97457adc87fada], fw [0xeafea11eeaf5a104, 0xeaef526fead5d0a8, 0xeacd35f0ea8b0b29, 0xea6fe803ea5409bf, 0xea3d9365ea34fcae, 0xea204334ea1028d6, 0xea001a52e9ed2cd1, 0xe9e062c1e9c66172, 0xe9b9a693e9b74aef, 0xe9a30be3e901fac7, 0xe8d4ef7be8ab29a6, 0xe889fa2ae85d657d, 0xe846abcce7d583c5, 0xe79250bee7888529, 0xe774d7d6e7353f2f, 0xe72a8f38e7284f18, 0xe7215cdbe71168b8, 0xe701efc6e6ed85ac, 0xe6d916b9e69e57c5, 0xe69d8596e6857ff9, 0xe66cc1cae65d8289, 0xe647e9dbe612724d, 0xe5fe72b2e5afef57, 0xe59fa3b4e5885764, 0xe570f76be564ef54, 0xe536e469e4ef689c, 0xe4ed1c17e4e83c42, 0xe4d4ff20e4be44ef, 0xe4ab751be4ab7222, 0xe49d37e1e45372c3, 0xe43520bae43433f1, 0xe3d5cf62e3d55102], fw [0xf2ae78ccf29f099e, 0xf28f5fd5f28d6052, 0xf2683799f242d4e6, 0xf1d6b4faf1b96ddc, 0xf190c944f18f7cf2, 0xf18c0226f16ca413, 0xf14883abf11d01ca, 0xf1113f13f10aa186, 0xf0781604f051fe62, 0xeffff01cefed0d89, 0xefe36ac3efcd720c, 0xefb1c224efac27f2, 0xefa4e347ef955800, 0xef712162ef52114c, 0xef4f2356ef1e8a07, 0xeee57f61eed63d8a, 0xee9f556eee990452, 0xee93b4dcee5ac5f5, 0xee27500aee0c5cfc, 0xee087752edbd597c, 0xedb0b104eda98749, 0xed837657ed7b8601, 0xed7082faed6f84b3, 0xed609fc0ed4f7cda, 0xed38992ced0f4f7d, 0xecf6ce66ecf3e994, 0xecdc77b1ecd6cd28, 0xecbed4beecb3ad33, 0xec9c4886ec92dc40, 0xec8b4435ec029bfe, 0xebc6a548eb689376, 0xeb3fc51feb3b8fe6], fw [0xfad3f0affac3045e, 0xfa938219fa6a7b35, 0xfa564055fa4f8e98, 0xfa23ed17fa1b77b5, 0xf9f23391f996bbab, 0xf94cd1f8f94ace0d, 0xf93a401bf9122ce9, 0xf8dd10edf8c66044, 0xf8b40ec8f89ecfa4, 0xf869f055f84b974b, 0xf82fd6bdf824e41f, 0xf811e0b1f7fc9b2a, 0xf7edd9c9f7e0256c, 0xf7d5a924f7a8cfd1, 0xf7891485f77cfd59, 0xf77912f9f7644b3b, 0xf751cfb0f71c0eb3, 0xf6e4b54cf6d77486, 0xf699364cf6379631, 0xf6247589f61c56cc, 0xf60661def5eb3950, 0xf5b62452f5a4fbd4, 0xf58cb427f57d3710, 0xf57ca5e3f53159e5, 0xf52e83faf50eeb66, 0xf502c6e2f45f983a, 0xf413b5fdf400e177, 0xf3a691faf38c2d37, 0xf38bb293f34463ee, 0xf342273cf33cf421, 0xf32bc256f2e9de1f, 0xf2e7c581f2c70084], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffcb09dfff4f86f, 0xffdf6675ffdc0e67, 0xffa9c0d3ff963704, 0xff239247ff1c1efa, 0xff0243c1feedbd6b, 0xfe7fd97ffe4b2baa, 0xfe2c1c6ffe0ec164, 0xfdd2f086fdc3682d, 0xfda9acccfda4f340, 0xfd940fc9fd6bc5fb, 0xfd56ebfcfcd655aa, 0xfc8d176efbf2e773, 0xfb72664efb642f2b, 0xfb3ed5c5fb0de25d]]
def HTl7 : List ℕ := [fw [0xe7664f00dba10f6, 0xd8231a40d56aa20, 0xd21f8a90d01b38f, 0xcdb890f0ca79ee4, 0xc95bb290c4d68f5, 0xc1102e00bbad774, 0xb9469fd0b439f7f, 0xb3048ae0b0d4707, 0xb0654ca0a9660b3, 0xa47b65a09ed225c, 0x9e6f0f708f46385, 0x8949861086dfe76, 0x84cdb65084b19e7, 0x8170a0707fe7a19, 0x772c79e075cbc11, 0x72d80310705ff3b, 0x705b52a06a1926b, 0x67fdc27064395e3, 0x5cb606f05ab5ed6, 0x595c868058b8cbc, 0x56d2a3b04c7490f, 0x4be069d048ae0e3, 0x44591ed03e2ad7e, 0x3d8b3f103b65877, 0x39807cd03857f6f, 0x2a76dda027d629b, 0x266b1f2022a4df7, 0x21ee2df02019be9, 0x1bc73a40137bb5b, 0x1228c9b01210ab2, 0xd755be008098c4, 0x75156b003c9316], fw [0x1e5ba3ec1e4455a7, 0x1e4138f51e2910ef, 0x1e19d5351db1e6f2, 0x1da1d86a1d99286a, 0x1d765ef91d6d18f6, 0x1d41154e1d23b114, 0x1cf4a56c1ccd36d4, 0x1c7d9de41bca455d, 0x1b893c5a1b03f8e9, 0x1ab7dba31a5f6f85, 0x19f42d90197ccd6e, 0x19342cd4191f4d97, 0x1900b80018f66898, 0x189673ca18843479, 0x185b7929184f9df4, 0x18217c1817bbc2d1, 0x17b4d09417608d21, 0x1726b07a17163d84, 0x170bc3ff17071ff0, 0x16dbd4d815e68e8c, 0x14b575cf13cf1795, 0x13a62f1713750d18, 0x12de2d7c1290f14a, 0x128779201267cdc9, 0x121700291215e042, 0x12140be5118f1c40, 0x1183dd6e114c5514, 0x10a5609110565eb4, 0x104062c30f895a52, 0xf3e2a170ef1dd5e, 0xed58d000ed24215, 0xeb1fb760e812a6f], fw [0x2d14ee992d0c6d96, 0x2c9cdc442c92a1b8, 0x2c5a10eb2c1109eb, 0x2bd558a22b4bdd38, 0x2b340f7e2b1082e5, 0x2ac8a0ad2a8baf3e, 0x2a817ac62a4e29bc, 0x2a1c7e502a15a5f8, 0x29e506a929792c0b, 0x2972f51e2956e68f, 0x29467399291450b6, 0x28cb9d012893390b, 0x2851a4822829bffb, 0x2811f241280be746, 0x275b1a3e26b20edf, 0x26a38ce2269139b0, 0x265f4ecd2608530b, 0x260062b525d4598e, 0x255ba9dc254fe27e, 0x2515063423ac5881, 0x238ff1a2235bd38d, 0x234f624d23264b21, 0x22fac39d227fa28c, 0x227903d122720985, 0x2224b03121f18272, 0x2159cc2f21021e02, 0x20e2318b20c9bfdc, 0x209179b820131132, 0x200492db1f90e847, 0x1f86e0351f4e39a4, 0x1f22624a1f0a5cad, 0x1ee074c11ec5f13e], fw [0x3c3187b63c126121, 0x3becf87f3b9d0889, 0x3b9839b23b91aa85, 0x3b5bcc193b277569, 0x3b0419a03adf003e, 0x3ab91fb13a4f00c4, 0x3a3b36193a34d954, 0x3a2ca1ab39ec5d63, 0x39340b1f38d3c2f7, 0x38ab9b62381fceeb, 0x38048fa337792656, 0x36eb063c369d8afa, 0x368edb1c368ba03f, 0x360cc9c135e366a3, 0x35b9357a35b9028b, 0x3591f6ca3577bd25, 0x352af9b2348e6a90, 0x3477c42734527390, 0x344c3ca3341b3103, 0x33f6242b33b41eaa, 0x335cc23732f9f5f1, 0x32ef57e932eb39c6, 0x32c43cd232a05cd6, 0x32875354325de53e, 0x3221b761321064e5, 0x31aeed1c316e5eda, 0x30f913c63095f87b, 0x3072b67d304f3bd6, 0x2fee4db92f714b63, 0x2e7651382e643c8c, 0x2dca99812dc59595, 0x2dbf1a5d2d1affe2], fw [0x4c3211994bc7e712, 0x4b3610474aa66621, 0x4a3516be49abb921, 0x497d1f8849703128, 0x489072484811e297, 0x47e58d4a47b5d348, 0x47825d1d47530699, 0x4720f876470d48df, 0x4704e13c46fd6d78, 0x469d2d434682a9a5, 0x467c72b84676500e, 0x4667e2a445f4476c, 0x45a19630451d48a7, 0x451b6fdb4515530b, 0x44a46b49449a6f31, 0x447c450544078244, 0x43f680a343d563a6, 0x439ab74a432949db, 0x4322579e42fb0661, 0x42ddd72842c7474e, 0x42bf195f42ace478, 0x421e83ce4215f01c, 0x4178b0f5409e99e6, 0x408c98ec406b3e4f, 0x40396fe53ff1fd43, 0x3fb517853f1d4588, 0x3f170e9b3ed17dfe, 0x3e6fb67e3e5f18b2, 0x3e3752883db60bbe, 0x3d79a45b3d5fe3eb, 0x3d056b103c9f32c0, 0x3c8834a13c47b0f1], fw [0x5a3ae08d59b8ef8c, 0x59512e8b594ed044, 0x592ab819592444e2, 0x58cd635858a68623, 0x589c760c58951b77, 0x586b60cb5857b03e, 0x5808539b57d4c312, 0x57590fe056f5a8f1, 0x56c81d675678915d, 0x565f6e1c5622ef20, 0x5610a80655ce86ac, 0x5572fe3a555c4d91, 0x5531a764550e0d3d, 0x54fde5685445eeb9, 0x544421b95416c952, 0x5410926553550c71, 0x532e628d52db6a2e, 0x52af8f88529b7464, 0x5225d0e052092d3a, 0x51f3997251ebca6e, 0x51a9b405519e2fda, 0x518b3e9551412206, 0x50f585875054a9bf, 0x4feb25d04fb2a37b, 0x4fa9da704f7db2ce, 0x4eb86ab64e2d8ee9, 0x4e0291604df285b1, 0x4de0c7974dde70f8, 0x4da08ed34d70fe4b, 0x4d2f0c164cfb7b8d, 0x4cea8e514ca8c41b, 0x4c650f694c632b05], fw [0x67a6660967a3344f, 0x679c4212677573e6, 0x6767e4f46767b16b, 0x673d202466e54e38, 0x66d8d26d66d015c2, 0x666f9cc4666aa8b7, 0x663aa5d0662f47cc, 0x65f2987265e67dc9, 0x65e107b565b841cf, 0x65b6fa506466c3d5, 0x64075d3e639bec83, 0x637b038e636e62fc, 0x6317b5f062d32593, 0x629f950a627e6873, 0x623e98f561dbe094, 0x61ade8e36114d277, 0x61060003610276b6, 0x60ba2e7060a9debc, 0x6065973e604c45bf, 0x60348c466032c775, 0x602f94115fd0c4e8, 0x5f83f7305f1f1a5a, 0x5f14990d5ef010d7, 0x5ed739855eaec3c8, 0x5d9811335d86439b, 0x5d2c7ec65d150e08, 0x5d0d18985cc96b76, 0x5c4c8a635c081a66, 0x5c075f415bff8ae8, 0x5bfaf67b5b96b10d, 0x5b76a4435b6eb3ed, 0x5a535ad75a4884c6], fw [0x752945c374f2442c, 0x73f7b9a17359ca66, 0x73201c7472fd02a6, 0x72c24d6d72b2d44c, 0x72a0b47f727c7bd4, 0x7275899771fb19cf, 0x71d4756c71cfe5f9, 0x7182c679712046ec, 0x71076f9a70792416, 0x704d51766fb8351f, 0x6f6580ba6f420890, 0x6f337cd66ee9c06c, 0x6eb19cb86eabcd8a, 0x6e7ed2856e753408, 0x6e4f7b7b6e483bb0, 0x6e3934f46e1ab4d3, 0x6dc6e7226db8daa9, 0x6db3c56b6d64e495, 0x6d6016c56d550b24, 0x6d0027ce6cd4e9f2, 0x6cc9f01a6c6b16a2, 0x6c51a7f16c2bb243, 0x6c1670b36bf167ef, 0x6b8baf816b87caa6, 0x6b1717b76abe5f4f, 0x6ab667176a4ffe3e, 0x6a38faef6a3889b0, 0x6a3045c56a1cbd1f, 0x6a04f92769bae2cf, 0x68e8c47468ae06b2, 0x687e297d685f8b20, 0x685da92167d98cc7], fw [0x80a56a1d8096ee93, 0x80953681808e8264, 0x80638f448025772f, 0x8015eecf80109b81, 0x8000d6e37ff417bb, 0x7f91fa057f854139, 0x7f36ba2c7f274522, 0x7ee632d37eba9d79, 0x7eb466997e5fae8d, 0x7dacedbc7d7da644, 0x7d5ed41b7d497455, 0x7d474dcc7d405b8f, 0x7d2767007cc2807b, 0x7ca7c0ce7c18e28e, 0x7be4f7ff7bcac857, 0x7babc7d17b82bf69, 0x7b7df31f7afeaca7, 0x7ad74a8a7ad0efb2, 0x7aab5c287a8fc135, 0x7a492a707a009fc3, 0x7985150f79726394, 0x796afe4679400600, 0x79210eac79090882, 0x78dac9d078a2964a, 0x788f3ee2788039ef, 0x7866842a781b35b0, 0x77cca95d77cbb216, 0x779918d4775445a7, 0x76b8ebf4768a1ad8, 0x7661122b7609b0bb, 0x75f05f3c75c4544c, 0x75b53adf759e9911], fw [0x91db37db918bb31d, 0x910d3a0b90a3f3c4, 0x909269f790305af4, 0x9014a1368fa3afe4, 0x8ed6cf818e8d49fe, 0x8e47b5b58e3989ca, 0x8e152e148dcd7dc5, 0x8ce5291e8cc87de3, 0x8ca78adc8bdf98c9, 0x8bb54b248b59545c, 0x8b1e72298af1eb07, 0x8ae9e3068ada97a5, 0x8ad28ebb8a2eaf99, 0x8a1001b189d3da17, 0x89c606d889aadbe1, 0x8993e4fe89813bde, 0x8891484088209551, 0x8800ae8587f34b46, 0x87e10c3387b8d847, 0x87597bd886b9054e, 0x86b26b98868d544b, 0x866d35a7861d3d93, 0x8602156d85879999, 0x8548a2738523cc13, 0x84e30a6184acb1e9, 0x84a5bfac844fe707, 0x8394c23b836f5d96, 0x8364eca18332b8be, 0x8304304282f43dd0, 0x8233d71681ef365e, 0x81875c538146e002, 0x813c4f2b812be423], fw [0x9f75bdf29f27ad38, 0x9ef8b3f89ef4be8a, 0x9ee6cda99ed5c802, 0x9ecd31e29eabdd64, 0x9e54e6139e24ff4f, 0x9e1c57ea9e13a0ab, 0x9d64d8c99d529b70, 0x9d34872e9d1a191b, 0x9c85079b9c829641, 0x9c5685159c4037c6, 0x9bc41b139b5f52e9, 0x9abc24259aab6ee7, 0x9a56718a9a548c21, 0x9a420ddf9a30e49a, 0x996bedaa99496ad1, 0x993204d498e5d8f7, 0x983c6fa79810a685, 0x97fce2bb97c70068, 0x97be70a397acea2d, 0x97a2da9a979a06e8, 0x977b1e0d9774ed86, 0x976eb6999655ca3f, 0x9649d06d962567ed, 0x96168f4e960db3bc, 0x95b4b4fe95361382, 0x95317a3c9530ed29, 0x94ed9b8594dcbb29, 0x945eb6f693707ea9, 0x9310c7af92cb807d, 0x92beb879927953eb, 0x9277e02992772a0e, 0x9240d1969239df59], fw [0xaa43726caa40dc9a, 0xaa2fcfc8aa0ba51e, 0xaa012d7ba9ffa738, 0xa9eea6b8a9e5f707, 0xa9e0ba0ba9c4e269, 0xa9c34ac0a9a6bfeb, 0xa998ca04a98524e9, 0xa9807b99a9583ac0, 0xa8e02cb8a8bc52aa, 0xa8b61e13a880de27, 0xa8731445a87089e9, 0xa84f9ea6a81d6d68, 0xa80dceb3a7cf3c59, 0xa7c50447a7c49a86, 0xa79c6e42a742c6a4, 0xa72e5178a704c516, 0xa6227459a600511e, 0xa5ffdf96a5e7754e, 0xa564d075a5268657, 0xa4a1ce0ea49d3069, 0xa41b3ea9a4184a65, 0xa3bbe932a398f8bd, 0xa3935ac0a38db845, 0xa3719742a32cdc29, 0xa31ab3cca289429b, 0xa2771038a2734e6d, 0xa1efcd56a1c9e627, 0xa1be267ba1bba3bc, 0xa1271918a12317f2, 0xa0d68095a0c28ba6, 0xa09c1e51a052d826, 0x9faaae979f8808d8], fw [0xb782c665b6e540f3, 0xb6b78d44b5f70d04, 0xb5f18bd3b5d1e07c, 0xb5b085c8b5643576, 0xb561ba7eb53464cf, 0xb4d17c33b4a38482, 0xb4967892b47e8cbe, 0xb479a88fb4764805, 0xb469bb09b44ff6e1, 0xb4348f19b42a0dcc, 0xb4295199b40f7344, 0xb35e0aafb3534e07, 0xb341d4b6b2d8a0ab, 0xb2d3b378b2a02cc4, 0xb1e77bc9b1b723f0, 0xb19d23ceb156a295, 0xb15008dfb126a0ca, 0xb1250b56b100eaee, 0xb0f4c545b0ec4457, 0xb0c308c9b0459bc2, 0xafd90daeafb77ba8, 0xaf83bd28af82d185, 0xaf715776aef4862e, 0xaef191eaae6ca245, 0xae69925dae4d2bda, 0xadb3edd6ad5650ff, 0xace689e3acc8dd28, 0xacc04e00ac89645e, 0xabede9eaabafc81a, 0xab32d3c8ab211751, 0xaac50262aabc3bf2, 0xaa8872f9aa7aa88f], fw [0xc47b4ec5c443c230, 0xc438a043c424f0ac, 0xc41aaf50c39b481d, 0xc36ebfb5c35b46d0, 0xc2e5d910c2dde8ba, 0xc2b1df93c2965f33, 0xc276f4fdc2547921, 0xc2392fe1c237a42f, 0xc2371303c2128acd, 0xc2031d71c1dd9820, 0xc1d13dbec17680b4, 0xc124bc43c121c7ff, 0xc0e288c0c09ce3cc, 0xc09cd85ac04ebc02, 0xc02c8c76bf4f8f8a, 0xbf345810bf16bff8, 0xbe375234be2f4a60, 0xbddffe2fbd55ea8d, 0xbd501bb8bd3b88f2, 0xbd16f132bcf53877, 0xbc19e478bbffe84f, 0xbbe7e2b2bbb55afe, 0xbbad27a2bb8b8ecb, 0xbb84a2f9bb2acd91, 0xbb0181bfbaf73d08, 0xba4a9efbba3e04c8, 0xba2dfe7bb9bc63e2, 0xb9ab946ab99e31e4, 0xb95f58beb937743d, 0xb935b574b91d7396, 0xb89e07aeb8957830, 0xb80c918bb804a135], fw [0xd1292d10d0d9b4a7, 0xd0678849d06637e9, 0xcfd217f8cfccddee, 0xcf92caeccf6a8563, 0xcf48be87cf03723b, 0xcef91e64cef531e4, 0xcedc7fbcceb5e7ac, 0xce3991adce30f807, 0xce301e64cdeb8d79, 0xcdcf0e87cdcc530e, 0xcdc3b856cdb0ab08, 0xcda8bab2cd503c82, 0xcd118ef5ccfc5978, 0xcce33ebeccdd07d1, 0xccaa0b59cc7ad510, 0xcb820516cb8027d2, 0xcb7c04f4cb2c785b, 0xca785cdaca1ed17e, 0xc9634430c9497aab, 0xc909f935c908f4b3, 0xc902242cc8ee8ff0, 0xc87f18e7c87ed9ca, 0xc829633dc7d22475, 0xc7acbfcbc791f093, 0xc78f5422c6fb8e44, 0xc6fa0455c6f32bfd, 0xc6b7de2dc690dcf2, 0xc65043b9c61e981b, 0xc5f9329bc5bd76f7, 0xc53fddfdc51570f3, 0xc5074600c503e98d, 0xc4f39669c4d4301e], fw [0xdfb1c3a4df8a6a7d, 0xdf807297df46fbaf, 0xdf071b3cdec9c45e, 0xde28b342ddfba7f6, 0xdca78f05dc5bf7aa, 0xdc5147b3dc481556, 0xdbc51040db937a45, 0xdb252b2ddad6a7d2, 0xda97afe6da599952, 0xda0ef4bdd9e4fd6a, 0xd9838c21d97a2b3e, 0xd95bd935d9236212, 0xd912d932d8fc097d, 0xd8cd76dbd883368d, 0xd870d91bd84bbfb9, 0xd81b0e7ad8056dcc, 0xd7bc8643d7377c15, 0xd668d658d6307bc3, 0xd629a1f7d60c744e, 0xd5eeecc2d5d54e42, 0xd59ef5cad598038d, 0xd5261040d518ffcf, 0xd5160f25d50e1ecf, 0xd4ff44e1d4e215a8, 0xd4b122f8d4aff042, 0xd49ad17bd4632679, 0xd39fe30ed3547a29, 0xd339d2c6d2f67282, 0xd2f43535d2c06117, 0xd2ae5f9fd1bdfdf5, 0xd197adfed17fc59f, 0xd1554a2cd142c4d2], fw [0xf27da477f208c27b, 0xf1baa092f16b1365, 0xf0991ec9f0658e40, 0xefeaf7d9ef9133b0, 0xef7cf8d0ef18ec0c, 0xeee6b33fee38e564, 0xee0c5cfcedbd597c, 0xed38992ced327ba7, 0xed2353a5ed149244, 0xecfc619feccf884c, 0xecb65ef4ec8b03b6, 0xebfe2d01eb430f47, 0xeb23287beb11f1cb, 0xeacbb44feaa3ef8b, 0xea553c75ea35a3e1, 0xe9ecbc58e863ac9c, 0xe80e7dfce7edb8ff, 0xe7b418cde6b781bf, 0xe6935c8ee6315a01, 0xe578b6dde4ef689c, 0xe4d87a9fe4cb9bc2, 0xe4bc107be4ab751b, 0xe497d9dde478c9c7, 0xe4454282e3fcf605, 0xe3ba6d57e3b0fc5a, 0xe3331577e2aa2ed2, 0xe2a23e7ce2963d2e, 0xe287583be21d86e1, 0xe1fd1403e177f536, 0xe0ed5dc3e0783d4f, 0xe0667d9ae0624861, 0xdffc8923dfd88c66], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffed8f91ffb8082e, 0xff58c714ff4ec03f, 0xff1c1efaff160729, 0xff10adb7fdd0d71b, 0xfdc3682dfd5b7f22, 0xfd396370fcd655aa, 0xfcba42a3fcb55e86, 0xfc8dd698fc8356e6, 0xfc3b24a4fbff2e2a, 0xfb3c38cefae0ea99, 0xfab24532fa7a4534, 0xfa60ff91fa23ed17, 0xf93572d1f9329c7d, 0xf8dd10edf8d24b6e, 0xf86e6a91f7f1d9b9, 0xf7d36e64f78eecb8, 0xf780dc05f74302e9, 0xf6dbab30f692800f, 0xf68aec2df669e6b1, 0xf62ee5a4f5f52e86, 0xf5c68d3ff5b040e5, 0xf53de1c5f53de0bc, 0xf534ee44f51bb0ea, 0xf502c6e2f4d0794e, 0xf4ae2d13f442d775, 0xf428fc3cf3a691fa, 0xf371e425f352d4ea, 0xf33cf421f2a87364]]
def HTl8 : List ℕ := [fw [0xc4f39669c36ebfb5, 0xc276f4fdbd501bb8, 0xbc19e478ba2dfe7b, 0xb95f58beb8957830, 0xb80c918bb804a135, 0xb35e0aafaf715776, 0xaa8872f9a4184a65, 0xa3935ac09eabdd64, 0x9d34872e979a06e8, 0x9649d06d927953eb, 0x8ce5291e86b26b98, 0x80109b817eba9d79, 0x7d27670075b53adf, 0x727c7bd46eabcd8a, 0x6b87caa66b1717b7, 0x6a4ffe3e67d98cc7, 0x67a3344f679c4212, 0x639bec83604c45bf, 0x58951b775572fe3a, 0x5416c9524d2f0c16, 0x4cfb7b8d44a46b49, 0x432949db42c7474e, 0x3c47b0f13b9d0889, 0x3591f6ca31aeed1c, 0x30f913c629792c0b, 0x2972f51e2811f241, 0x25150634238ff1a2, 0x1bca455d18217c18, 0x1267cdc90d8231a4, 0xcdb890f0c4d68f5, 0x3d8b3f1027d629b, 0x1bc73a40137bb5b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfab24532f8dd10ed, 0xf442d775d59ef5ca, 0xd4b122f8cce33ebe]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 19
  | 6 => 35
  | 7 => 18
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x45253eb
  | 3 => 0xee4547c
  | 4 => fw [0xcdbcfcb68a20d174, 0x4a142c4c055fc532]
  | 5 => fw [0xfe67022d, 0xef767f66e042b114, 0xd13a327ac28a8c45, 0xb56a597aa6b25449, 0x98da96ba8781c132, 0x78a2a1df6c6980e9, 0x6275a1bd55b14b9c, 0x4ad69f09395b5a42, 0x2c0db2ee1d488752, 0xe1c4d09000aa16f]
  | 6 => fw [0xfb0de25d, 0xf2c70084eb3b8fe6, 0xe3d55102dc87fada, 0xd55017d2cd105a88, 0xc433d28fbdd3a498, 0xb60c1b4db1362f01, 0xaa00f4bda252200d, 0x99ced79491924cd3, 0x8b1f41ff8548a273, 0x7c7cebea7556a697, 0x6fcf06966761f8ec, 0x60fc36a55a0f9037, 0x531dbdd84be4b273, 0x44fe0b4c3d405502, 0x363207442ccac9f7, 0x2556ee131db77501, 0x155bf8a10cf82a64, 0x6d875b4000e35ce]
  | 7 => fw [0xf2a87364dfd88c66, 0xd142c4d2c4d4301e, 0xb804a135aa7aa88f, 0x9f8808d89239df59, 0x812be423759e9911, 0x67d98cc75a4884c6, 0x4c632b053c47b0f1, 0x2d1affe21ec5f13e, 0xe812a6f003c9316]
  | 8 => 0xcce33ebe0137bb5b
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x1, 0x2323000a31200002, 0x100003332000d313]]
def PTl3 : List ℕ := [fw [0x1322000, 0x102400032343007c, 0x3240027234000b23, 0x1001d32400183340, 0x2a341004f334000, 0x6334000533400313, 0x120018212001b302, 0x14341000131200, 0x1d22300542320029, 0x304001c314001531, 0x4001132400083040, 0x4324002d232000, 0x13340080204009e3, 0x230005312001b231, 0x43343001721300, 0x2c303000f342000b, 0x343002c312004723, 0x1004620100452020, 0x673340062334003, 0x8201003720100362, 0x1000e3430038a01]]
def PTl4 : List ℕ := [fw [0x7f343011334300, 0x3e3030122315001f, 0x340002a323039033, 0x1006434200613430, 0x5a35301e6321018, 0x3210004921400d63, 0x5400e2312002e331, 0x42d240006131402, 0x2c32400e23050025, 0x3320020323020c23, 0x400c931500c43150, 0x2b3030096354020, 0x7204008c354005b3, 0x15004a352013d304, 0x22343009530403, 0x2b335016d2340064, 0x640022c321005933, 0x5002430500f12310, 0x3e32300e4243003, 0x6343003435400333, 0x2400dc2010031354, 0x2e354029a35101, 0x4620300293430025, 0x3540046313001c35, 0x4013521400133430, 0x4934200aa232000, 0x4343019735101ae3, 0x320092242004c352], fw [0x9535002eb24300, 0x2632400663240093, 0x31200b2312025f32, 0x4003931501053150, 0x2ca2320026315021, 0xf3540274b0300f92, 0x1300173250016314, 0x8321021731202, 0xa120201fb3540008, 0x324002a221000431, 0x5021c314001e3040, 0x5a35200b723100b, 0xf34101e431200c53, 0x40004c3420322315, 0x1be343027d21302, 0x720301592410191, 0x315026f22100f120, 0x4003234102692320, 0x11030502f2335020, 0x7205002334000ab2, 0x23018235400f3a34, 0x24b242017735401, 0x7334302342320126, 0x3050272301030b33, 0x1004531500542240, 0xac353009e31402e, 0x9341021f230026fa, 0x21003b3430129314], fw [0xb7230002123401, 0x8a304018730500aa, 0x34100b3350018032, 0x5002433401723050, 0x46303001e335001, 0x73340155305014c3, 0x35007e321005c332, 0x16d32400e230302, 0x3c34200ae23102cc, 0x3140277a03011a33, 0x5022f30102072320, 0x3ac2320040343011, 0xb314040ba12003d3, 0x52039b2040274a43, 0x36350002421202, 0x8433200a035200c2, 0x321002035000e932, 0x5033620300647420, 0xe233500dc335003, 0xe33500d232400ff3, 0x1500c23150064741, 0x18831301a831400, 0xa031403aca3201ba, 0x3500064b42017620, 0x200c433103122430, 0x2a824000db340019, 0xc213012421300663, 0x15026334301a8331], fw [0xe10202883150115, 0x332034930501ae31, 0x27b315020e3520, 0x5423001db315003, 0x922000c423401503, 0x3202523150250314, 0xd6332024c31502, 0x4b33501bd3150242, 0x3150043241002122, 0x100c533500c03320, 0xcc23200ab25300a, 0xe34500aa34502243, 0x2500252200001330, 0x71341020033200, 0x6462001ae3150015, 0x33200c633203b535, 0x400f3742000b3430, 0xcc241005c334001, 0xe214004933500c33, 0x52019230503ad304]]
def PTl5 : List ℕ := [fw [0x1d312001d35400, 0x1c354001b3650016, 0x3540351321001134, 0x300bf243000c3320, 0x1102050008354027, 0xb316052331600043, 0x6102753360003334, 0x1fe232005b30107, 0x8d3050185213005d, 0x340079e203050f31, 0x5000d32001ab3600, 0x25d3540064341012, 0xca030101340050b3, 0x5004c00000ef225, 0x1123410415a1400, 0x4e321030c3060184, 0x3310355305017a35, 0x34000010c2300, 0x1e53130132315014, 0x3341013d22102373, 0x2502d9360000f332, 0x33973404dc32401, 0xd8340072720306bd, 0x343000e360001f33, 0x2068330400063600, 0x751305021832501c, 0x31302fb33201203, 0x4004673150163341], fw [0xa635400a436000, 0xa1354000b340009e, 0x361009a335021161, 0x93354022f3320, 0x27b530089343010, 0x1350008834300863, 0x43007f365029a225, 0x7d365028220605, 0x8f23001b2a400076, 0x35404a426000a233, 0x2007333200723530, 0x6f343005a204006, 0xd354006b35400653, 0x43006436500be340, 0x61343006035300, 0x5f3540467314005d, 0x343005b365055c31, 0x6005435400512030, 0x50343004f343004, 0xb352004831400473, 0x5400443240042354, 0x76a205003d35406, 0x96306003a3420038, 0x3540193314016b23, 0x3131300303420, 0x195223002a324002, 0x9314002835400243, 0x430021354001e354], fw [0xaf75206ca35000, 0x6430301123540352, 0x6310110343010e33, 0x5018b3320596b310, 0x10b3430107354008, 0xd36101f921503893, 0x3500b0b530102343, 0xbb23200ff35400, 0xfb343006db5400f9, 0x3540081715082820, 0x500f632500f53540, 0x37231200f435400f, 0x2343023c31200052, 0x503e533000ed354, 0x47a3400094b5300, 0xea324060334000e5, 0x32100e332400e235, 0x400df32400de3320, 0x42336000e161400d, 0x835400d53430081b, 0x34089634000d0343, 0xce335031e33207, 0x44350011231600c3, 0x34300c1342005d30, 0x600a873401123510, 0xba34100b9342005, 0x6b2400b136205b33, 0x1500ae35400ac334], fw [0x18b324069630401, 0x82354006d3310570, 0x352017c33402b222, 0x17b33200643320, 0x177354005b342017, 0x3331017235401713, 0x54004c731036f340, 0x16a343005730100, 0x973410154361015e, 0x342082a204015832, 0x4019530403533510, 0x1573650152343004, 0xca34014d34302baa, 0x51014a3520148342, 0x147353014534201, 0x8130500263530244, 0x341052e326014032, 0x4013d35406663150, 0x6053120034a54013, 0x53510134343012e3, 0x24028f30400a9313, 0x54e31401c131304, 0xbf34001253540078, 0x3210123314038e75, 0x1011d34300b62100, 0x64b3350415a13039, 0xe3150119354017a3, 0x60004c620047a360], fw [0x67202019336205, 0x8c352013670401b2, 0xb53020f342000134, 0x3c34108963600, 0x2093530450b50005, 0x23130172b5400ef3, 0x1301f8332048d325, 0x27a4000eb31400, 0x3a34101f2343004a, 0x316016f214038eb1, 0x3008e36101812030, 0x4a22040143351046, 0xf315003b34104507, 0x5001d6335017db24, 0x1d035301ce34302, 0x231201cc35401cb, 0x3430066360001633, 0x200b531200003150, 0xa6332047a350013, 0x331303f032101a53, 0x42026b20402aa605, 0xafa5301a035301, 0x9f354019d332019c, 0x324019a34302c920, 0x100ae22001973230, 0x193020191342019, 0x354005a205018e3, 0x54012cb24022d313], fw [0x15b331016b21502, 0x73354033d3610211, 0xb53014c303027135, 0x4000730105103260, 0x211b510000301000, 0x314030c3300162a, 0x5401e4361025e343, 0x71230025b35404, 0xcb234036f33001dc, 0x21201ab30503e535, 0x18c341013c3010, 0x24a314006220504c, 0x7206005a22103942, 0x3102453650244354, 0xaa223000036102, 0x3e34306d63040353, 0x3410034721076233, 0x5046030400522130, 0x76a20604a2214023, 0x6343006c34002353, 0x4302333340022305, 0x230354080b34002, 0x2c3540069204022b, 0x34304bf360001230, 0x4083c203010a3430, 0x734b12002a306021, 0x7323007b315007a3, 0x25004b2140244351], fw [0xa8b53074322102, 0xe5342081031402e4, 0x324025a61406c834, 0x20006305011b3350, 0x1a934102d5354000, 0x1310007a30202d13, 0x5404fb2140505221, 0x2ca35407f233600, 0x6340002c3040142, 0x20501d836002bd35, 0x400e1a52028c3060, 0x84b34000be35003b, 0x1330004a301004a3, 0x150734a1205cb352, 0x434002a532402, 0xa43430400221029f, 0x34302db32104cb22, 0x5038eb1202993430, 0x2983410295341029, 0x435400f3323018aa, 0x24028c3240506214, 0x9471400b135202, 0x8634302aa7040314, 0x332082b35000f921, 0x2022ab53017da130, 0x81735027f354020, 0x205027b35402e93, 0x410172a2303c3230], fw [0x446310034334303, 0x4234300ee36103ac, 0x341023020100ef24, 0x300e033104643500, 0x17f3050334343033, 0x3354012235302263, 0x41011b33403b8332, 0x590212029c36100, 0xab32103223520320, 0x31407b1342023430, 0x3029136206f93400, 0x898e20058c34202b, 0xab53030231303163, 0x4305bf3040314325, 0x1fda53005b34102, 0xacb240147332030f, 0x34202aab23030d33, 0x10351304030c3540, 0x30b312011633100a, 0xf732030736500013, 0x6003043430103221, 0x1d732002ff34303, 0x17212052a3040828, 0x206011335202fb34, 0x2067c20301263420, 0x2f7312003a35100e, 0x1713005232302ef3, 0x2402e936502e8314], fw [0x65431403af32503, 0xac36506062340017, 0x3150274323001333, 0x1001130601433610, 0x19e305039f324004, 0xca03023d34106383, 0x2500203010191306, 0x1c73360277a5301, 0xc232607f2303014c, 0x302039e312021330, 0x4020020303102400, 0x38535102d9350008, 0x16200605343011b3, 0x630108312006a203, 0x3e434205d934303, 0x703430450b03036f, 0x343036d332036c34, 0x2082a205039e3060, 0x352b3202a6351036, 0x33430423330035e3, 0x2402263420357343, 0x356353035335401, 0x95324004c6210805, 0x313026f213018720, 0x4034e3540898f200, 0x1cd32302ba72405a, 0x53600096223034a3, 0x42022aa420347354], fw [0x69b603058f20500, 0x4ca24012136101c7, 0x31303ef71301c231, 0x20435343025a3120, 0x8f316042c354045, 0x30404bf35004233, 0x54041934302d0313, 0x81315041332302, 0x48215040b354007c, 0x31603a62040081b1, 0x5000234005343500, 0x71325006f306018, 0x1323046125003f83, 0x65006933602b5341, 0x68831403f334300, 0x6633502db3400090, 0x31303ed31404c720, 0x503e834203e43650, 0x3e134203de34303d, 0xb35403d6335008f3, 0x403d035403ae312, 0x3c9341063621303, 0xc6354006f3150081, 0x7340369b5100d530, 0x103bd33200013500, 0x2d930403b8324016, 0xb23103b433101b73, 0x4203fb3150026326], fw [0x22433104d834304, 0x31340018b30602fd, 0x312000431504cc35, 0x403ba21401613600, 0x2293030161350006, 0xd730050330504bd3, 0x35082b34000b0b52, 0x390a34009621300, 0x6922100a8b5104a5, 0x354052520304a334, 0x3007833000d62140, 0x103335004133003e, 0x6202011e31401c73, 0x300094b52012c724, 0x483342035531300, 0x4e32002b53120282, 0x20400ed303042db2, 0x5047534303483210, 0x3a9332017820402e, 0x136000da335006db, 0x310461343045f354, 0x45e354045a34300, 0xc134004563320453, 0x3650013201000233, 0x1c7335019e3400, 0x3efb530063301050, 0xb302044c34301832, 0x210444354040d330], fw [0x1cb3050027b4104, 0xedb5404332320058, 0x3010162b32005230, 0x1001c36101173400, 0x41f205014c312043, 0x1360053931200052, 0x20460312023f332, 0x49d361025934204, 0xc23060528354004c, 0x63402a6361017a31, 0x50654312002d3120, 0x51e3540026301013, 0x3323051835400ed3, 0x610121315029a221, 0x2ba702051134301, 0x67342039631302f6, 0x22103e4214021533, 0x200c624100a87300, 0x423350015831601d, 0x7321041f202006d7, 0x31065430403d1a52, 0x4f3342014c32502, 0x7e22104f033403c0, 0x20400e734201b834, 0x202c031204e83350, 0x17d72404e435400b, 0xc214001d32601f03, 0x320172754012e315], fw [0xd231204b0a4201, 0x2131402d832300c6, 0x23100dc332004d32, 0x10211b2400093010, 0x3efb51048620304d, 0xa20401fb32600052, 0x6031d304019e360, 0x59e352000e34000, 0x36210068630402ba, 0xb50022023200ff22, 0x59234104f03050, 0x58d3540434a0401e, 0x53050324304017f3, 0x60058535401da305, 0x95312057d35401, 0xcf3040056735020a, 0x21302d435000b621, 0x4042334006963050, 0x23b30501c7306043, 0x135001c0306004c7, 0x4505823400567313, 0x450a53039530105, 0x3530401b7306017a, 0x321008232300e1a0, 0x302ab335055a3430, 0x2e3010034741055, 0x63340022332001e3, 0x3203803400136b52], fw [0x1e5303068832502, 0xd432005d3b530201, 0x3040154351053f36, 0x1037e35102fe3050, 0x5f8b03000534600f, 0x733100d720101452, 0x410636354018a732, 0xa30405e331401, 0x7f304020c32100bb, 0x31301243120512a3, 0x4061b354035c3520, 0x616354033d341026, 0x2304025d306025c3, 0x3503233040412351, 0x1ab34000e1b5305, 0x66230025ab0206b6, 0xb03056e705082a20, 0x602c520404da2050, 0x4c720400c8745031, 0xd305041236104cf3, 0x43023830302d0305, 0x23430500afb2400, 0xb6232022e30405cf, 0x354058f2600056a0, 0x300b071400a86340, 0x228306013335300a, 0x533200a432102f62, 0x301e532304e1305], fw [0x14b31301dc21404, 0xe020206ce334039e, 0x330017d735009032, 0x3030230506c73540, 0x2ba712082b30603d, 0x2340017273102573, 0x1401b9315052a321, 0x763321005121303, 0x69a40004c23401b5, 0x21400c1321041230, 0x1064030600fb3620, 0x4923510162743012, 0x13320282205005e3, 0x4003863020125230, 0x21c340022e23004, 0x6f2030623b53025a, 0xb510476352001f21, 0x30612b5204433400, 0x60cb5302c926002b, 0xa324012c7350612a, 0x14017d61302bab24, 0x36730400a8a5300, 0x36314033e332025d, 0x3130098241003332, 0x50161320055b2020, 0x3fc3400121301042, 0xd7210119361028d3, 0x600113250288306], fw [0x125221039630500, 0xe724500aa21300f9, 0x26207e7312003b36, 0x195321022ab510, 0xff3360727204058, 0xf204024331500fc3, 0x1302a73410386303, 0x23c32600f733603, 0x1d30601dc232037f, 0x305017a340063b20, 0x3000e35000b06200, 0x89635000cc331059, 0xfa040710354003b3, 0x4000a861200de315, 0x81a2001b523206, 0xb6b24070835401f1, 0x312007f33002c920, 0x50094620017f3130, 0x50e304034732107c, 0xe34000bd32500d32, 0x301f33350066321, 0x274315065b30400, 0x4ca2100f33130328, 0x305040e350042235, 0x2001f20301c33120, 0xaa32500a9323076, 0xa204031b305018a7, 0x450502340017f312], fw [0x43230507a436001, 0x6b23205f03310353, 0x36102b4205017425, 0x6b6a5301532240, 0xa8103001d342017, 0xf315004c22101cd2, 0x23053820604c1332, 0x136621048833201, 0x8f3400218221004c, 0x735000a313018523, 0x50167336025ab120, 0x2ab336013122303f, 0x533604cd350030f3, 0x6067f206078b354, 0x5c24001cf30308, 0x282040783331016b, 0x214014632501f333, 0x403d430607773120, 0x41120306ff33003c, 0xe3050098341008d3, 0x2301862210490332, 0x352b53033536103, 0xbf32602e5306012c, 0x32400db331022536, 0x1002823002d43600, 0x12133500c6232039, 0x630403ae305057a2, 0x401fd7340743354], fw [0x4a630501dc22401, 0xa9313083c20501fb, 0x33503cb31505a730, 0x501f431405242030, 0x59f612049131501c, 0x3214057734100f33, 0x2403b234001a6225, 0x162a52013233201, 0xb522406fc306082b, 0x354003a361027ab0, 0x304d431402393400, 0x2653050836205054, 0xd34100ee34101883, 0x4301dc335024c341, 0x62d204006832300, 0xa863000a8b1300a8, 0xa1301bd32507b020, 0x4019821407272050, 0x2ea30500be36001b, 0x533506c320403132, 0x35001d3020451316, 0x2ac73505ce30603, 0x9d3200081220003b, 0x3500660306042da0, 0x4029073504393160, 0x2b1314005d330012, 0xca01018034302433, 0x1403102310133363], fw [0xa83230, 0xe7231030e73501e, 0x9a02029936000722, 0x430098334001d352]]
def PTl6 : List ℕ := [fw [0x28c3500119a2000, 0xb6270002e7100101, 0x615027d316001800, 0xc534301d53040, 0x1f8a21035022101e, 0x430501d432602cc1, 0x100160000138705, 0x18a343014874001, 0xf3352027ea6101f8, 0x60401a4204010430, 0x4001a34100100000, 0x28f754009310102b, 0x930502c610100273, 0x6100d820403b6360, 0x310b50027430202, 0x7430302607200326, 0x221014d221024431, 0x3026110000ec3520, 0x15e372004424303e, 0x8340019272500203, 0x52000a0000376604, 0x1907240192a0101, 0x7d221000e3210063, 0xb4103a8a61031173, 0x1005720300377310, 0x356150131716002, 0x573101fe304023c6, 0x4005da510035b13], fw [0x33a61000732402, 0x6076001293250006, 0x3410004352019170, 0x40010e2300033410, 0x3300002d1350000, 0x2341020d20402923, 0x700003210041b01, 0x126213017361002, 0x8f3060008320032f, 0x206005d1010269f5, 0x2034c22100751010, 0x269e130207221032, 0x620301c2b21035f1, 0x28b31601c9370, 0x195326012134100, 0xce2210031353028f, 0xb060203f520037a3, 0x102a87320105b300, 0xa1361025a332013, 0x5316002600002a57, 0x430147b510025000, 0x1f7330021760500, 0x120301313350130, 0x336003576101ff60, 0x303f120402823270, 0xb83120173a13028, 0x1306014b71201b03, 0x700393a200010104], fw [0x2c23060105a5000, 0x2d335002c354002b, 0x365006d204030e37, 0x19ea02002a3130, 0x131a10002934300c, 0xc37200b034300273, 0x7100273650026331, 0x25343005734100, 0x243430405204025f, 0x2300023354002236, 0x502b030500213430, 0x563410020372001, 0xe51001f35201057, 0x300333340031a302, 0x265100002574100, 0x1e354001d343001c, 0x34101fe306006824, 0x302b0b05001b3520, 0x1a365004c343001, 0x6313012136100153, 0x24039a2210014335, 0x1b8225001235400, 0x113540040000000e, 0x3430265b6002a232, 0x602a0321000d3320, 0x62203000c343000, 0xb352038534101163, 0x21000a3430009332], fw [0x84341005234300, 0x51334003ca6103fc, 0x332004e35402e530, 0x7004b343000a7060, 0xf437103ce70603a, 0xb705004935401213, 0x32044e2040018b64, 0x47354012732101, 0x6521400ee3720016, 0xb640331b0301fa35, 0x45342017d3460, 0x443530420204004, 0x333401fe31203482, 0x60010b53003f354, 0x74305033037000, 0x7340003e343003d, 0x3410410340025234, 0x2d0326003b3210, 0x3a3530159213000, 0xab25001810000b83, 0x42031b34002bea12, 0x31260301fd73502, 0x3f3260036314005c, 0x2ee743003433, 0x4003335400422210, 0x323540030324001, 0x1010275270004d3, 0x420449e200130221], fw [0x26b310025b4302, 0x45206036270302b2, 0xa2100fa212000234, 0x6b34202743270, 0x44120301a737003c, 0x62030041b62017b3, 0x6100693540058734, 0x294205012735000, 0x6731403623600374, 0x3050065332002230, 0x2005fb61003cb610, 0x1a33260449f04026, 0x332602f83400037b, 0x640362b050441605, 0x5b332005a35100, 0x983310016b130035, 0xb24012b20303c023, 0x20033b0100983400, 0x25761019b305003, 0xb220002eb2503053, 0x1701736200102712, 0x45a30500be36000, 0x57365000ab4302f6, 0x3160056365005535, 0x4005435402a57150, 0x11370017b351002, 0x6b640269f1203723, 0x30002b2210053343], fw [0x265a6000cc31301, 0x3121000a7204033f, 0x3360269e20008c32, 0x5010171000c12600, 0x14e6100040b54001, 0x50503b820302603, 0x6002eea600367204, 0x88314008735400, 0x4c31201ffb200084, 0x365033c203008233, 0x100d234000813650, 0x244312001b340025, 0xc204007f33500413, 0x610041a5101e4b30, 0x743700449f2000, 0x33b540037b310079, 0x3410028221007832, 0x3012931203333700, 0x357130261b30007, 0x4324007335401593, 0x3000723430356b60, 0x1b8336007136501, 0x3920301926300070, 0x31401b1316006f31, 0x3032031601ae3160, 0x90306031f326031, 0xb30006e33400313, 0x210119b20021c314], fw [0xb734301f934103, 0xc237000b6354042f, 0x35000b5314005cb1, 0x400b3354002ea130, 0xb2343043c350027, 0x70500b134301053, 0x30002930100ae323, 0xad341026332404, 0x2931400ab3140037, 0xa61006a312009361, 0x6027a73500a83150, 0x306a210277312003, 0x7b5100a53320075b, 0x320025a620277306, 0x1f43120105a6003, 0x30305035932601d4, 0x3240143321009f35, 0x30312a50012f3120, 0x833300010e42001, 0x8a53017b33200993, 0x230138a6001a2221, 0x261a30010932100, 0x5e36200983540129, 0x3200096354009532, 0x40063b620105b500, 0x10f21005fb64009, 0x13240010f1301122, 0x260093630005db62], fw [0xd034300cf36503, 0x6230401f336200ce, 0x35401dc330004730, 0x2039d20301020000, 0x3cb510476204011, 0x9b6000a1b240394b, 0x102c12250429371, 0x400100008820502, 0x9e73500ca354007e, 0xb5400c8343027032, 0x1001237001c2b600, 0x6e3600041a54004, 0x170100c432400572, 0x2101c2b3000e4230, 0xc33240093b1200, 0xc135403a0305021d, 0x224003ca5300bf34, 0x2005da6103066030, 0x1fe37000bd31400b, 0xc332016424004187, 0x2003be22101c9360, 0x37a53037031503, 0x6e326037f37003e4, 0xa5000ba35101c272, 0x100172040035a630, 0x2043050031225008, 0xab630265a5200083, 0x5003dfa300033a23], fw [0x44b371042433000, 0xf0351000530501db, 0x206030c32602a5a3, 0x10066a5300ed3250, 0x30f34001e2221006, 0x3a53013aa5000eb3, 0x2102ff225020c343, 0x208361005fa5301, 0x2aa01019472102b9, 0x3700105321005da5, 0x3005ca6200e83650, 0xe736500e6365000, 0x8327023b34300dba, 0x51005633200e4334, 0x6520300e231402, 0x1c315041d204003c, 0xa310096b54017f72, 0x100e0354025c2030, 0x63060004316011, 0xa01024b20500521, 0x100de33200dd341, 0x3b233001e835004, 0x4c340017d22000d9, 0x3540041b5101fa37, 0x2a5b3100d73430, 0x265603008a71000d, 0x331502193420018a, 0x20041d205005f710], fw [0x4433060010f4100, 0x8aa52008d3210398, 0xb620035315029eb2, 0x1034db30010e3430, 0x793300084204010, 0xd352025322100deb, 0x6403d532700dcb63, 0xdbb620193b1500, 0x733000db61301c2, 0xb5000deb60000322, 0x4314044d3500, 0x109365005fa61010, 0x7315022e342007ea, 0x6301f33430106343, 0x4a20401b536000, 0x75a64000024002f1, 0x3060010a400148b2, 0x1010035400ff3240, 0xfe314014f34000f, 0xd332001b32100aa3, 0x6021f342003cb31, 0xc771300fa31400, 0x9833000f93540330, 0x304038f270047120, 0x600f836500101030, 0xc7b6301db20702c, 0x433100a1b1400d41, 0x4005fa510023212], fw [0x193b1200be37003, 0xf833700382130135, 0x3540269612011073, 0x20010f2301333430, 0x26f3140040a60009, 0x3b62027735001303, 0x51012f334012e343, 0x8312010b22100, 0xdeb32041430400a1, 0xa630362303000637, 0x437101283520, 0x127324022a340023, 0x2206015b33101fe3, 0x501263540124324, 0x170205003c10100, 0x90303004174103c2, 0x305030671402a5a2, 0x102df27001203130, 0xdb71402df206037, 0xa3700049312008d3, 0x430208332002e340, 0x2e2352011c30300, 0x96a130389a60001b, 0x3200016705008323, 0x93a6400273410, 0x41d2030017221011, 0x4343005a35002657, 0x30063b61000a726], fw [0x416326024720600, 0x58a5000083300410, 0x3360010405029f31, 0x6005da3103ca3040, 0x2657240119b63018, 0xd352014633400407, 0x31040d3260145314, 0x17e341005a31201, 0x4431403d9350036c, 0x3500010e50026b37, 0x2a5b4104672300, 0x40b3370153a03017, 0xa341018735101403, 0x1301026150101632, 0x356703013e34304, 0x4f306038f2400400, 0x6050093a420356a6, 0x5932600a93310, 0x35f703033c270004, 0x1a41000231000043, 0x102673320441606, 0x13b352021760300, 0x833310037331027b, 0x332022b332004110, 0x10035313014f3210, 0x2793320131710044, 0xf340045f30501373, 0x13006d2060105b64], fw [0x16b325016a34302, 0x7d321002eb400018, 0x2100047232003531, 0x4003f32001673520, 0x13c3500165365035, 0x123202bb33203567, 0x140316352005e352, 0x16434100e733000, 0xdb10100063210059, 0x324000433200dca5, 0x100dba5301213710, 0x28220003b21001b, 0x3500119a6003d93, 0x600160342019b304, 0x22020400ec30200, 0xa1a610010e4100d4, 0xa520150312007d32, 0x6010eb430192b010, 0x41e3260159354021, 0xc3710131b350063a, 0x310119a500093b42, 0x339204003536101, 0x993400398a6103ca, 0x3050025721003124, 0x3015231502472070, 0x44c370027934101b, 0x5370019376100c7a, 0x52009e202018e340], fw [0x101a34018737100, 0x1050000f63020116, 0x3400080342005937, 0x2002e740007d3240, 0x543010058731005, 0x8b6304762030312a, 0x6000101020443330, 0x2d0221037171404, 0x49100030e3600181, 0x332009310201c233, 0x2b061200a17150, 0x438336017c354012, 0x736002a022101727, 0x1503512150455305, 0x14bb63038034000, 0xe73310148b2500c6, 0x31201763320147b6, 0x3020e34001fa3400, 0x1fa3600173a6103c, 0x2304043432604333, 0x250010e52010b230, 0x5f612026b31203, 0x98b310170343001a, 0x212018a3210433b2, 0x50010e5404363700, 0x39d2040396740016, 0xe352024920402452, 0x21019e0000037714], fw [0xa72503a023203, 0x67203044c36000aa, 0x35001ab351007c36, 0x26f37100842200, 0x18a6001a935202d, 0xf203007d3720063a, 0x4104411000173b64, 0x2fb2060119a5201, 0x72b6402c437000a1, 0xb61003631201c273, 0x39b714010d3130, 0x9373501e232102e, 0x2342006e37000937, 0x14019f3540263372, 0x43b2200270a6100, 0x10504019c3650109, 0x33100f034000df22, 0x1002b20101993310, 0x110a5300b932702f, 0xf3460110b01010ea, 0x6201953540194354, 0x15f305036232100, 0x6672102c52060010, 0x404003ca01036270, 0x5015423003c33260, 0x105a5301a7360018, 0xd354018c34300c71, 0x1018a353023d340], fw [0x33600dc10100, 0xd410300762120330, 0x3150041b41040834, 0x32d317031a3430, 0x593130192b64019, 0x1b25027520501792, 0x5201072210449e14, 0x306205001430202, 0x430400d4102006b, 0x221017b37100d232, 0x103d934001c33410, 0x1b7b53011960403c, 0x370001671300dcb, 0x61027d36001bf354, 0x17201028820301, 0x9a103007d32502e2, 0x362019621201bb34, 0x301ba33100462030, 0x321316014b714013, 0x1a2401b63140147a, 0x5101b434303ff220, 0x3ac725012aa5301, 0xb232401b135201b0, 0x35400f634203b320, 0x501ae353030b7310, 0x2f72030213340002, 0x8230000a743017fb, 0x6403561000270725], fw [0x5f7130194b5403, 0x51336009932101ef, 0x31503c232100b931, 0x2031a35200104000, 0x11970302f6206010, 0x231201eb354014ea, 0x530037a510033754, 0x110b3200dcb5101, 0xe4360043437001e3, 0x324019271501a8b5, 0x301e033201183120, 0x14ba5201de35101d, 0xd3410449e040148a, 0x6301d33600147a52, 0x93716035c30401, 0xd9371015c31203b7, 0x22101a1321021633, 0x1014f33001d53140, 0x2df240000a306021, 0xa340032320301d33, 0x6500af321019eb64, 0xf8204026b35000, 0xb42120064321033a, 0x3430026731005cb1, 0x5002574301a22030, 0x93312000ab0600d, 0x1324044d34001a81, 0x401cd3210131720], fw [0x361325014e61501, 0x7fa530393b200105, 0xa300075a01012a61, 0x401f862101e5b260, 0x1e4b250276330021, 0x33410010402016f3, 0x4301783120356b40, 0x265b6101b4b4301, 0x92714020e3410010, 0xf52020d3320010e4, 0x3011e31603627600, 0x173a23020a34201d, 0xb20500bf3400172a, 0x2303ae3210093610, 0x23d30603fa20602, 0x3f0300f63400204, 0x315021e340040060, 0x4020234300853120, 0x2b7330023d350009, 0x3230260b6000002, 0x100b93260203612, 0x1fe335007f33100, 0xa13140449500006e, 0x340008f2130041b6, 0x10093a020063a510, 0x13110103aca0203b, 0x5a03026560401f43, 0x6501d13400040754], fw [0x41a01020571304, 0x2f3700041b320192, 0x2210041301007573, 0x201ffb63036a3400, 0x936140026b6200a, 0xc3130018b2001921, 0x1035121401c2321, 0x2e6371009e22101, 0x94a2300b93430018, 0x7040192621001a20, 0x20191a630265b620, 0x190a52026b341014, 0xe71002773040362b, 0x60022d3430114231, 0x1f8b24003a20400, 0x41751022a32500df, 0x32301f5b5303ff22, 0x600d4501005cb120, 0x16d20401e4b4001c, 0x1220005a30401e47, 0x600269f2000b9320, 0x306621040060600, 0x9037000667200016, 0xb620222343030d34, 0x221334035d2060, 0x6310100db61400a, 0x1b15027d370021b3, 0x4201743130049330], fw [0x270100015a32000, 0xf5343005f614000a, 0xa140445340008d32, 0x6005d731018a3520, 0x1b4a6100ee325013, 0x1736036c304026b3, 0x60011223103b9a50, 0x58630014430402, 0x51343004a30401a6, 0x31402ff22000b333, 0x1042f36000dba020, 0x203f530270703034, 0x4341002c20300983, 0x50044e2060131714, 0x24a354017534300, 0x63b5102483320217, 0x7030203f05012a10, 0x104252040010f400, 0x30e34001e8340041, 0x4710019ae40005fa, 0x1301b0340007e754, 0x242365016632002, 0xc4350026b34003a0, 0x336011e3140205b2, 0x401ab2040265b500, 0x386213007c37001e, 0x5b54023e3240192a, 0x6100e9302007c340], fw [0x27735301db20401, 0xe83700101101025d, 0xb30027431201e4a6, 0x401f870301153130, 0x83520254221024, 0x7205000634000043, 0x5100e9343022b371, 0x271321000533002, 0xc334003ba61200a1, 0xb130203e02023d30, 0x70291a5001c63140, 0x763120105100001, 0xf42012737000df3, 0x1301b92400011330, 0x9361502dd34002, 0x3c60301c33400117, 0x32301f8606026736, 0x5041d2700402a130, 0xd410003feb30014, 0x7b6100f624002603, 0x5402e4a500081331, 0x197312037a35001, 0x1e371040f35001c2, 0xa53025da2000fe31, 0x3003710100322300, 0x265a500449f30004, 0x1732025e63003053, 0x4002083710258341], fw [0xc0306012e30102, 0xc4340011e33200bb, 0x3030173b61036137, 0x200d821201873410, 0x13301030b721013, 0xc36003066040205a, 0x63004134100b9307, 0x1e83600203a5303, 0x8822100407360090, 0x3050203e0300b031, 0x2003122102ec3300, 0x192102030f350028, 0xa3410203f240270b, 0x2101057040272304, 0x93b52001221000, 0x40a210129326005f, 0xb5102b4330016d22, 0x1020350100203260, 0x3163020001301028, 0x33540192b6200003, 0x1008b30201f5a42, 0x21a3210362b0402, 0x7d342014e7140063, 0x731042c240011230, 0x10251b6503232040, 0x1eb22100e1312007, 0xeb210110b61009a3, 0x20000532703a0215], fw [0x139205009d22100, 0x75b51005f712004b, 0x30101ffa6000c424, 0x38301027e6140, 0x5f6130010401014, 0xe614012734001483, 0x400032220003e321, 0xdeb150018b5000, 0xe320022020301b5, 0x34002af35401a330, 0x4027eb6303333600, 0xce3170119603044, 0xe20701ae3320260b, 0x54015f30402c4360, 0x10b41036c30601, 0xa532601a81030110, 0x33201c021200a171, 0x300e422101477130, 0x26970402c332101a, 0x81020192b3202df2, 0x500012210356b50, 0x3621000269f0403, 0xa333200c5304005c, 0xb1301a3341025db4, 0x17271400de7320, 0x10f51044820401f, 0xfb5000193010203e, 0x5200c7b510251b43], fw [0xaa3400040b6100, 0x35101028b2200333, 0x3500131616001040, 0x301f82210102b020, 0x362b030037732028, 0xf706009d23002707, 0x4037a3400035735, 0x178314024720404, 0x33040033736003c, 0xb01004d301015f30, 0x601d3370005db310, 0x18a300003221024, 0x233202d1351010f7, 0x410269f03002e736, 0x23ca50010e74300, 0x59352029bb6302cd, 0x34200bc23000ec30, 0x6000732101316100, 0xdba610025b15010, 0x161402c93320147b, 0x4102ef34100ea303, 0x305306046fa0300, 0x267050110b4100e9, 0x306006a342000132, 0x10203e0400203310, 0x28a340023ca53030, 0x5350001135001027, 0x43014eb610101232], fw [0xfe340026910003, 0x8cb3004336300119, 0xb5001ab205017371, 0x3002d3320035b210, 0x3c8b61030035400b, 0xd3040096721007d3, 0x1201ff7040453305, 0x2d13040010f5001, 0x737150101a14002b, 0x30202e760302ab24, 0x937360265a530, 0x414704026950001f, 0x510302f433201553, 0x40007030602f1354, 0x1f73500261a5400, 0x903040260a2303c7, 0x23001c9350021b24, 0x1e434001316140, 0x37a36002ec31401f, 0x5102020561303062, 0x2102e9354008b352, 0x25e714025ea6402, 0x5da6302e4332012a, 0xa6101d93410010e1, 0x3039920401e47050, 0x43c336010330702b, 0x26040312604013c3, 0x4001de35001d3340], fw [0x203f5402e4b6401, 0x3927001c2100014b, 0xb5101ff703004a34, 0x10066731014d2430, 0x320342027ea52040, 0x6030083323002a3, 0x30031c3510046221, 0x2a4230006373401, 0x7e30401293070010, 0x501022c213027072, 0x10148b40016a3210, 0x2093240103312013, 0x1615012731600586, 0x34005c72502e7606, 0x18a50044f35001, 0xc934002f26140035, 0x6130252321004c21, 0x20058b5103303060, 0x1e572101e4721030, 0x6a60015c34301173, 0x700c5302013a723, 0x1a8721030933404, 0x41a0301387310269, 0xe120063b3102c9b6, 0x4000aa1302a5b430, 0x743600277370018, 0x7350020310302dbb, 0x403263040269e50], fw [0x203e34014ea6103, 0x4436501b535000ff, 0x3050343343000122, 0x3016874101dc3120, 0x362305014c305006, 0x330009d301000a3, 0x25019a10000b9352, 0x5e343024f24300, 0x221006f3300105, 0xb210305307022534, 0x101e4740007e7320, 0x19b3120203f23033, 0xc35400587300010e, 0x530035b6101a7350, 0x6a362033836500, 0xea220023c7040203, 0x7140306a0501af23, 0x41a61005c7610, 0x270a600075a6100a, 0x1315009031302f4b, 0x64025db5002f2b64, 0x32d36502ec34003, 0x2b31501537410010, 0xe4002c9b320102b6, 0x10362b21018e3310, 0x288205021434203b, 0x3300434350008d3, 0x10327331012ab03], fw [0x173101037661200, 0x903210035a610139, 0x206014ba01028820, 0x402f3212027eb510, 0x27eb61005db41020, 0x3401002d31600392, 0x200cc3260058a63, 0x6c342008031300, 0x12213010d306030e, 0x3050001202004930, 0x202f210101613060, 0x113400047210034, 0xf24000af22100b83, 0x1021760403a1340, 0x2331601f031300, 0x22312008b312015d, 0x30600b0301000532, 0x5009673602f4b320, 0x473603029bb61001, 0xf530131a1400703, 0x3017210101a8100, 0x23f352042f34003, 0x5d221001431200a6, 0x301044e20502e4b3, 0x2015030603723600, 0x93b020311b64034, 0x9354025db600191b, 0x400a3301008a724], fw [0x119704019730600, 0x5f2130203e120312, 0x10001f5101002320, 0x2046537000b03250, 0x2f2a53014bb61019, 0x23150203e1502bf3, 0x5001da73100c7724, 0x2e7204014233203, 0x8f20500f43160050, 0x31201283400269f1, 0x40192b1500a11010, 0x140303015f307027, 0xd340004a326025da, 0x300203e2300dbb61, 0x8e35200ee32600, 0x3d312018930600a1, 0x3130387354018430, 0x50203e5402de3200, 0xa63210173615003, 0x633002aaa1501926, 0x1502f261303bf260, 0xbe35000a333100, 0x1136000a1761001b, 0x3500110a51005db6, 0x103c920400d13010, 0xcd203034c20400c, 0x930102e710000763, 0x72026910301e9331], fw [0x1e575402e7a0500, 0x10f0300cc32401b8, 0x307024f313021a33, 0x101f734003ca3700, 0x1d2203035f705036, 0xd33001b330601b23, 0x16007f3500011312, 0x203405005d33102, 0x1d3210173b620434, 0x3400093710016537, 0x105b60037db640, 0x41351025f22103b, 0x33410010e200269f, 0x230311a530064325, 0x192625030660500, 0x10e030110b510101, 0x214025e715003d33, 0x25eb3102031020, 0xe6370003d340038, 0xcb04013c37000f53, 0x520217a600018b30, 0xdb734003222101, 0x9730300bb3430041, 0x7610042206029420, 0x4001010501043050, 0x192b020393b50030, 0x61000449f5000c53, 0x62031110103c2306], fw [0x84221017361302, 0xd932101a53430132, 0x2040063331008926, 0x200ee32402c61020, 0x5312009032503a, 0x8b63007321301df3, 0x601dc306025db20, 0x21e35001fd71404, 0x41604007030402c3, 0x3310470340022a35, 0x13162402c67030, 0x41a520010e21003, 0x56140221321027a7, 0x150035b0100e0210, 0x2694050010f4300, 0x84337009d3210003, 0x2300092224003ca5, 0x1013121402f33140, 0x813270262340010, 0x2b12012932700692, 0x12017535201c6327, 0x6a352017361400, 0x7d21203262050434, 0x36001e4b60007533, 0x20203505009e2030, 0x14e715014e61300b, 0xb3020445330007c3, 0x500203e130084203], fw [0x38f206044c35001, 0x4330601c7331014d, 0x2250010f54034820, 0x301582240270b600, 0x5f610034d74001f, 0x8b3103627040269e, 0x52012a7340362721, 0x1d335002ef33202, 0x1770503243210269, 0xe510223721010431, 0x2007434001f86030, 0x19d3020465340036, 0x620401da72103e7b, 0x2103ba60300af224, 0x1f5a02010572103, 0x1e321031530701e5, 0xa0300c92130192a0, 0x200e935201963120, 0xf0350001050201f, 0x326014d32100413, 0x32012f305034c205, 0x3bab64024b20400, 0x8e342013621002f8, 0x3500269e1400f431, 0x4023b31200053200, 0x154221006a37201f, 0x86050075a4101ea3, 0x603d93700110734], fw [0x41d20600ce32600, 0x2735101e41000303, 0xb0401b030602aa62, 0x17d2250192a620, 0x12ab010149340005, 0x8103002034200493, 0x1301a734000f6242, 0x7ea61003571500, 0xc6343036c3070449, 0xe500010f20040e22, 0x10203f0202694010, 0x4072210010100012, 0xaa51010fb0302b21, 0x2d1321037da23, 0x10830601ba33002, 0xc1221027d3500094, 0x342000030200ba35, 0x15730100f93300, 0x9435202b073502b, 0xb6302fb20403117, 0x140203f340269102, 0x159210015133204, 0x8314004f2210449, 0xe300150342020b30, 0x6015623000ac3420, 0x2107210209306008, 0xb362005db5101213, 0x51024f2210131232], fw [0x14f331017430603, 0x2e22103baa130377, 0xa500158226002730, 0x103863420269e040, 0xc53120157332006, 0xe35000ed3160269e, 0x300203020168735, 0x1c2b40044160300, 0xd12130075b01018b, 0x203024831502e722, 0x10037614036e3130, 0x8b343025da40027, 0xe71300be34000312, 0x26038f2030205101, 0x36a31300cc32503, 0x443320035b1502c9, 0xb51044f37003a630, 0x6020340200e03160, 0x1ffa500272350031, 0x1b5100b434203936, 0x40203f12007f340, 0x93a6200b431201, 0x230201537360139, 0x20401dc342022f30, 0x600c535201016100, 0x7635200a9312001, 0x7303010fb210414b, 0x400105030269501], fw [0xf4, 0x3150261a4000cf22, 0x102693040075b610, 0x1c2a5003ca306001, 0x8b6000b821200922, 0x120269b040393a60, 0x27ab0101ffa2003, 0xd4220007037000aa, 0x3700133342010334, 0x3017d24302ccb500, 0x100326004721600e, 0xc3430058b53004e2, 0x210058a530091330]]
def PTl7 : List ℕ := [fw [0x22500002171500, 0x2a300002343002b, 0x100000db60000500, 0x3074200013240, 0x2a400000341000, 0xbb50004137000207, 0x16002f754001f725, 0x5321001320400, 0x1b7000057050022, 0xf15000da40001972, 0x10036716001db060, 0x3f203001d321003, 0xda600019b700010a, 0x700016702001d731, 0x23605002070600, 0x21b7000247030023, 0x6060041b60002e73, 0x2001c4030025f500, 0x182030036603002, 0x6a70002d7210010a, 0x210002a50001c713, 0xc103003d60500, 0x2b70500020000000, 0x7050013213003d10, 0xa7100010000, 0x9a71000, 0xb050020b3100246, 0x3002c7230029f32], fw [0x37605000337000, 0xb410003a60000a, 0xb200001b30003f10, 0x1560200007030, 0x347540007354000, 0x96030027a70003ca, 0x2000087060009000, 0x3da30000ba6000, 0x2f70400047210044, 0xf200003b71003bb7, 0x267350031b400, 0x13400014100003, 0x374300063420005b, 0x700002b700025404, 0x53430001b7500, 0x43240009321002d, 0xa5000436040000b2, 0x5002572400107260, 0x357070007b30003, 0xb7050031100000c6, 0x40002c7050002a70, 0x3ef03002471600, 0x327420031743003c, 0x7200025f640040a6, 0x22405002fa030, 0xd725002aa60002, 0x3736000bb70003ef, 0x200033540022725], fw [0x44e200004a7000, 0x16604002a7020001, 0xa630003b400000a7, 0x3003c743000c1060, 0x41100003cb40000, 0x6b42004060500216, 0x5002a725003b743, 0x5b43000bb1000, 0x2b300004b240009, 0x7210001a70000860, 0x700087050001b600, 0x3a743000c000000, 0x7b210039741000a1, 0x500093140038730, 0x30a60003772400, 0x36714003e100000b, 0xb300029405000b00, 0x3ca60000a0000, 0x353060017703000, 0x6b7100083540005b, 0x750015605003ee60, 0x287320004b7100, 0x3575400097050003, 0xb54002a230002772, 0x60027b4000107030, 0x31b300002b43001, 0x3717003ee020004b, 0x400029f650001b24], fw [0x15a700012a4000, 0x2b7030002b20000b, 0x7040019b400027a6, 0x10706002e7140, 0x3ef24000bb74000, 0x9b05000c105000f6, 0x200005a600028a40, 0xab630009b1400, 0x17b700006a630042, 0x1000005a620004a6, 0x30034b6000436070, 0x2f606000da60002, 0xc715000a10400207, 0x40002a200013a21, 0x8b54001932100, 0x6b21000e332000d, 0x342000f105004310, 0x3b6000111000, 0x2aa30003ef51000, 0xc3320041b5000426, 0x50017b21000d703, 0x22f050029f6000, 0x2b600009b25000f, 0x31705003d73, 0x2002b735000b3230, 0x7b540003a63001, 0x570400156040008b, 0x100127050002a62], fw [0x10621002210000, 0x8a310003a300023, 0x6070001330000310, 0x30300217030, 0x30a210031b70001, 0x172100327310008b, 0x7100133540013714, 0x2ca70003172100, 0xfb63000eb32000d, 0xb4200123430009a7, 0x3003f6060029e300, 0x13621000cb32001, 0x5a60000210000097, 0x400037300030a40, 0xd705000074000, 0x3e400000f500000f, 0x104003ef60001c50, 0xea200008a730, 0x3ee53000bb23003, 0x7310006b70002f7, 0x3100357040011343, 0x306002725000, 0x3fa70000eb740008, 0xb41000d6030022e0, 0x60005a700022f040, 0x22101001ce03004, 0x36050007a730044a, 0x5000103540013000], fw [0x32340000970600, 0x13b540034b300003, 0x75000177060015b7, 0x40012b430007b500, 0x1a1050014b74001, 0x8a70001831400173, 0x140005601003b100, 0x35737003970500, 0x3ef5000017050036, 0x607003d604000031, 0x305003f6050, 0x255000028a60003, 0x9100000d100000ea, 0x60000da63002a604, 0x9a70003473100, 0xca610011b430001, 0x721002a630002fa2, 0x10013b2600397400, 0x237160006a30000, 0x8b31000037000357, 0x5000b721000ba61, 0x25e04001634300, 0x10b54000aa510015, 0x31300337260004a3, 0x1d34000143320, 0x2ca600018000001, 0x70000044e6000147, 0x2100156300021603], fw [0x276500001b2000, 0x1a104000ba300024, 0x1000021602001570, 0x50013a13003e7240, 0x361000014a60003, 0xb3050012a620029f, 0x300039b70001da30, 0x3d7150032b7000, 0xa103000a1010013, 0x704001ae64003970, 0x6001b3320003a400, 0x18b750017b75000, 0x9b70003ef6400087, 0x260016b430008703, 0x3b706003932100, 0x3c7260041b700008, 0x605001a3210001a4, 0x15b130011a620, 0x14b32003b716003, 0x4370000032100193, 0x43001d3500015230, 0x3a726004260400, 0x1db210020100000b, 0x10000397360010a2, 0x30044500001d7400, 0x387250041b40000, 0xfa51003773100367, 0x36002b7040008101], fw [0x1c5010037a7000, 0x93050003b70000f, 0x1030006a60000474, 0x1cf5100131000, 0x1ab21001c103002, 0x8a700003754000f1, 0x100057020019b43, 0x1db50000274300, 0x407210001724002f, 0xb310016a62000074, 0x10001a600011b210, 0xeb60001d370001, 0xce53002610000197, 0x6001bb64002a602, 0x15a62001360400, 0x11b300014a610008, 0x7070004321001d75, 0x11b4000167040, 0x32b400024604000, 0x9b21001da7000057, 0x40004a40001af61, 0x8301001b10500, 0x17604000e100000c, 0x1040018b140032a6, 0x3b300017b140, 0x19b75000c101003, 0xe4040005603001ce, 0x2003f736000eb70], fw [0x1db54003710000, 0x19a7000257130007, 0x75400207030003b2, 0x1001921000077210, 0x21b740008603000, 0x4b210030b4000191, 0x376040002b50, 0x19610000672100, 0x3cb200020b250003, 0x7600036606001fb7, 0x4001eb64000c5000, 0x1db30001d770000, 0x1b40000b3210032b, 0x30002c6040006100, 0x6742000d60500, 0x57430009b06002a, 0x7050025e03000472, 0x40016606001cf410, 0x126050020621001, 0xdb26001660300427, 0x350012b400014321, 0x19705002060300, 0x2bb6000417360018, 0xa23003fa030017a2, 0x300037400022f020, 0x307030023341002, 0x2e04001cb520031b, 0x210002b40001bb32], fw [0xb730002a33100, 0x29e2000167050006, 0x7300017304000674, 0x11b700030a700, 0x101000027b20001, 0xda73000bb2100086, 0x4001ae21001ce40, 0x9b030034b4000, 0x24b430008b510008, 0x6060026603001ca4, 0x1002060700417700, 0x30621001cf03001, 0x4b7000097140040a, 0x30001cf32002f206, 0x23b410022b4300, 0x1c50500011000003, 0x7210017b040021b3, 0x20019b30000a5000, 0x56050004730000, 0x875400137270044e, 0x3000343300036706, 0x20b43001fb0300, 0x1eb320022f620013, 0x70300357030006b6, 0x291010022f060, 0x121000044f50004, 0x2a600005a020035b, 0x6002ab300022f13], fw [0x30a62001022100, 0x25e5000366040007, 0xb6000057010021a7, 0x1af14002a6050, 0x56020044401001, 0x6605001771600257, 0x12001af540025a52, 0x2f603002370600, 0x225030025f040025, 0xf43002f331001b10, 0x4001132100097030, 0x147040029705002, 0x5506001b1010019b, 0x21002c6030029f05, 0x30b71000034000, 0x27b500017705002b, 0x32100437310021b6, 0x1a103000bb600, 0xe732000d742001, 0x3705001a1000023a, 0x730003330000c732, 0x22a620022e0200, 0x3bb30002f6040019, 0x1010027a300008b6, 0x10005b60000b7230, 0x225010025f13000, 0xeb30002f6210019b, 0x71001fa62001ea51], fw [0x137540000b4000, 0x217050044f600018, 0x7060010a03002bb2, 0x10028a5000087270, 0x29500001e104003, 0xc320001274300303, 0x420040a700028a63, 0x32740001d33000, 0x13603003ca40001e, 0x10100236030041b3, 0x22f42001cf430, 0x9b040027a72003, 0x23300012a7000037, 0x32001d706002c605, 0x100003e50000, 0x1360700027250020, 0x2210001731000073, 0x60012b42000db400, 0x1ae14002ab31000, 0x4b30000e60500117, 0x430022e030029f04, 0x26a600022e4300, 0x39703001c102000d, 0xa700010603003132, 0x10014b500011b500, 0x1c101002c703002, 0x2e05003ee040026a, 0x6300107540016b70], fw [0x29e32001d73000, 0x1473000341000044, 0xf3000077360000b7, 0x43606001c4050, 0x267050022715002, 0x51030003a700007a, 0x7000093060042a70, 0x27b600022f3500, 0x34b700000b210034, 0xb500044e50001ae6, 0x5002510200217020, 0x22f65000fb20001, 0x67430015b6000217, 0x40037b710029f20, 0x29502004260300, 0x15713001db400027, 0xa400006735001473, 0x2000572100136060, 0x4735002f607002, 0x5f12001ae54001cf, 0x20032342001ce13, 0x30605000060300, 0x14a50001d7210001, 0x321001b710003760, 0x30006b3000221020, 0x1cf010029e60002, 0x9100000335000187, 0x30000b200043603], fw [0x19606003060300, 0x3934100397210009, 0x7700011a60001a72, 0x10004b7000257140, 0x25b61001c100002, 0xf605000eb20002f1, 0xb3300029104, 0x721001974300, 0x181000000a700015, 0xa300012a300025f0, 0x30032b42002ab600, 0x2ab700025e24000, 0x4b500022401001ce, 0x5000097360001b21, 0x1ce54003010000, 0x25f020005604001a, 0x50500246050019b4, 0x10003b50000ea700, 0x1ce010004340003, 0xb42002bb7000087, 0x360013a030018714, 0x17100001771400, 0x1ce430025f540010, 0x6020022e35003cb7, 0x27b70001ae510, 0x22e250016a70003, 0x477000401000000b, 0x10001af24001af62], fw [0x44f040020b4100, 0x25e6500357060022, 0x406003eb51000433, 0x570300137150, 0x22e630003360002, 0x36040027b300029e, 0x2500224030019616, 0x25e020044e0400, 0x11b6000173210010, 0x2030022f450022f1, 0x4003d332003bb050, 0x24a70000e705000, 0xd73500037700025e, 0x54003ee030013a05, 0xc715003cb6000, 0x3210000052020014, 0x3300029f250015b7, 0x193060022e160, 0x3340000b715002, 0xf203001c5040029f, 0x150019b060025406, 0x91000027a2000, 0xa714001ce510008, 0x704001b732000930, 0x30026725003c7050, 0x39b210001740002, 0x2e65001c4040015b, 0x30001af510018606], fw [0x13737001ce4200, 0x3db3200347300012, 0x7250024706001670, 0x30029e6100247430, 0x22f03003f603001, 0xea010014b210014b, 0x3000107050003321, 0x22f63002550500, 0x29e150007b400023, 0x74100206060007a3, 0x25e6200227430, 0x117250018603000, 0x6330002d10300217, 0x320022f320006340, 0x1cf13002540500, 0x39b410013613002d, 0x7040003a61000060, 0x50020743001af210, 0x1e7320029406001, 0x7360025f140025f, 0x6100237040025100, 0x2a60001320300, 0x12b32000f7140018, 0x6050000a40001db7, 0x732100225060, 0x167060016602002, 0x2e12001d7540025e, 0x600006321002fa06], fw [0x2eb600025f6000, 0x25e530013a040018, 0x7360017736003ee5, 0x29f120037a600, 0x29e05000a620002, 0x9e04002973200393, 0x40002f221003ef04, 0x16050019b3100, 0x27a50002a7040028, 0x75400231000000b0, 0x60022f4300277430, 0x21a600032b60003, 0xc6050008a710006b, 0x400025f240018704, 0x16725002950100, 0x1d1000019a710015, 0x7250014715000070, 0x6003022100266040, 0x29401003f604001, 0x320500441000012a, 0x60002c1000029e12, 0x10604002672400, 0x294020029f350029, 0xf6300327050022f2, 0x50040a40003fb410, 0x93040004b60001, 0xc400002060400132, 0x210017721001cf50], fw [0x39b400, 0x41000007100002, 0x9e14001cf53000a1, 0x200351000001a30, 0x93700014b6000, 0x2460600133260000, 0x7700021604003cb3, 0x18a0300157020, 0x1b7150010606002, 0xb7210001b100020a, 0x210018604001d306, 0x2aa70002060500, 0x1a70400081000031, 0xb600010605002810, 0x3bb4000197160, 0x366050013605000, 0x6b50003da7000327, 0x30000a1060001730, 0x606001370700, 0x266050004a600000, 0xb030028a30002930, 0x50007b70002a7310, 0x1af64003ca30002, 0x9b05003ca7000177, 0x4001cf400025400]]
def PTl8 : List ℕ := [fw [0xf51000072100, 0xf1000005050000, 0xe6000004050000e5, 0x100004010000f240, 0xf620000e65000, 0xe5400004060000e, 0x140000e040000f14, 0xf54000010300, 0x1000000f200000, 0xe2100005010000a5, 0xf4300005060, 0xf230000b21000, 0xf500000f610000b, 0x6300005000000f60, 0x402000010400, 0xe6400003210000, 0x10500000000000e5, 0xf520000e520, 0x5030000502000, 0xe100000f650000f, 0x30000e030000f53, 0x102000040000, 0xf1300001060000, 0xe2000001010000e6, 0x20000f630000e630, 0xe130000504000, 0xe230000e4300004, 0x30000e240000e61], fw [0x404000, 0x7040000f640000f, 0x210000e530000f04]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 100 (Sgen 100 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_5 : span (Z 2) 5 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 5 0 = true := h_2_0_5
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_11 : span (Z 3) 11 36 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_23 : span (Z 3) 23 24 = true := @span_join (Z 3) 12 24 11 h_3_24_12 h_3_36_11
theorem j_3_0_47 : span (Z 3) 47 0 = true := @span_join (Z 3) 24 0 23 j_3_0_24 j_3_24_23
theorem z_3 : span (Z 3) 47 0 = true := j_3_0_47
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
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_10 : span (Z 4) 10 228 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_22 : span (Z 4) 22 216 = true := @span_join (Z 4) 12 216 10 h_4_216_12 h_4_228_10
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_46 : span (Z 4) 46 192 = true := @span_join (Z 4) 24 192 22 j_4_192_24 j_4_216_22
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_238 : span (Z 4) 238 0 = true := @span_join (Z 4) 192 0 46 j_4_0_192 j_4_192_46
theorem z_4 : span (Z 4) 238 0 = true := j_4_0_238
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
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1080_12 : span (Z 5) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1092_12 : span (Z 5) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1104_12 : span (Z 5) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1116_12 : span (Z 5) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1128_12 : span (Z 5) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1140_12 : span (Z 5) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_1152_8 : span (Z 5) 8 1152 = true := by decide +kernel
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
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
theorem j_5_1080_24 : span (Z 5) 24 1080 = true := @span_join (Z 5) 12 1080 12 h_5_1080_12 h_5_1092_12
theorem j_5_1104_24 : span (Z 5) 24 1104 = true := @span_join (Z 5) 12 1104 12 h_5_1104_12 h_5_1116_12
theorem j_5_1128_24 : span (Z 5) 24 1128 = true := @span_join (Z 5) 12 1128 12 h_5_1128_12 h_5_1140_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_48 : span (Z 5) 48 1056 = true := @span_join (Z 5) 24 1056 24 j_5_1056_24 j_5_1080_24
theorem j_5_1104_48 : span (Z 5) 48 1104 = true := @span_join (Z 5) 24 1104 24 j_5_1104_24 j_5_1128_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_1056_96 : span (Z 5) 96 1056 = true := @span_join (Z 5) 48 1056 48 j_5_1056_48 j_5_1104_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_392 : span (Z 5) 392 768 = true := @span_join (Z 5) 384 768 8 j_5_768_384 h_5_1152_8
theorem j_5_0_1160 : span (Z 5) 1160 0 = true := @span_join (Z 5) 768 0 392 j_5_0_768 j_5_768_392
theorem z_5 : span (Z 5) 1160 0 = true := j_5_0_1160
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
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2196_8 : span (Z 6) 8 2196 = true := by decide +kernel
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
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
theorem j_6_2184_20 : span (Z 6) 20 2184 = true := @span_join (Z 6) 12 2184 8 h_6_2184_12 h_6_2196_8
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
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_44 : span (Z 6) 44 2160 = true := @span_join (Z 6) 24 2160 20 j_6_2160_24 j_6_2184_20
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
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_92 : span (Z 6) 92 2112 = true := @span_join (Z 6) 48 2112 44 j_6_2112_48 j_6_2160_44
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_284 : span (Z 6) 284 1920 = true := @span_join (Z 6) 192 1920 92 j_6_1920_192 j_6_2112_92
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_668 : span (Z 6) 668 1536 = true := @span_join (Z 6) 384 1536 284 j_6_1536_384 j_6_1920_284
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2204 : span (Z 6) 2204 0 = true := @span_join (Z 6) 1536 0 668 j_6_0_1536 j_6_1536_668
theorem z_6 : span (Z 6) 2204 0 = true := j_6_0_2204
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
theorem h_7_1140_4 : span (Z 7) 4 1140 = true := by decide +kernel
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
theorem j_7_1128_16 : span (Z 7) 16 1128 = true := @span_join (Z 7) 12 1128 4 h_7_1128_12 h_7_1140_4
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
theorem j_7_1104_40 : span (Z 7) 40 1104 = true := @span_join (Z 7) 24 1104 16 j_7_1104_24 j_7_1128_16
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
theorem j_7_1056_88 : span (Z 7) 88 1056 = true := @span_join (Z 7) 48 1056 40 j_7_1056_48 j_7_1104_40
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_184 : span (Z 7) 184 960 = true := @span_join (Z 7) 96 960 88 j_7_960_96 j_7_1056_88
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_376 : span (Z 7) 376 768 = true := @span_join (Z 7) 192 768 184 j_7_768_192 j_7_960_184
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1144 : span (Z 7) 1144 0 = true := @span_join (Z 7) 768 0 376 j_7_0_768 j_7_768_376
theorem z_7 : span (Z 7) 1144 0 = true := j_7_0_1144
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
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (34 : ℕ).testBit i.val, fun i => (35 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108010__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_108010__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300683074999319162787987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300683074999319162787987456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108010__k10.upper, PEqualNP.Outside.V_meta_108010__k10.lower⟩
