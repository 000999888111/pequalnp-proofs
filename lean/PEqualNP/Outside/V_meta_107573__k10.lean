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
namespace PEqualNP.Outside.V_meta_107573__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffefcfcff000000) 64) 0xf0a0000000000000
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
def rowsT : List ℕ := [52, 96, 49, 52, 37, 21, 24, 54, 97, 51, 54, 39, 23, 25, 112, 104, 56, 80, 44, 28, 26, 105, 57, 81, 45, 29, 27, 112, 58, 82, 46, 30, 28, 59, 83, 47, 31, 29, 96, 84, 72, 66, 30, 97, 85, 73, 67, 31, 104, 86, 74, 68, 34, 105, 87, 75, 69, 35, 112, 112, 76, 70, 36, 77, 71, 37, 78, 74, 38, 79, 75, 39, 97, 76, 42, 104, 77, 43, 105, 78, 44, 79, 45, 81, 46, 82, 47, 83, 49, 84, 50, 85, 51, 86, 52, 87, 54, 56, 57, 58, 53, 98, 53, 60, 53, 53, 88, 55, 99, 55, 62, 55, 55, 89, 113, 106, 60, 88, 60, 60, 90, 107, 61, 89, 61, 61, 91, 114, 62, 90, 62, 62, 92, 63, 91, 63, 63, 93, 100, 92, 88, 98, 94, 101, 93, 89, 99, 95, 108, 94, 90, 100, 98, 109, 95, 91, 101, 99, 116, 120, 92, 102, 100, 93, 103, 101, 94, 106, 102, 95, 107, 103, 113, 108, 106, 120, 109, 107, 121, 110, 108, 111, 109, 113, 110, 114, 111, 115, 113, 116, 114, 117, 115, 118, 116, 119, 118, 120, 121, 122]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x49, 0x9ce71e383e0f83e0, 0x7e07bb5499ce71e3, 0x83e0f83e07e03b34], fw [0x9b, 0x4f2a4fd22d6c61ef, 0xc309f829b4f2a4fd, 0x22d6c61ef4101e80], fw [0x1e, 0xa5792b7f56b9cfbd, 0x34d1ebd1ea5792b7, 0xf14a94b9c30c1cb9], fw [0xe0, 0x57fe6c98e7b5bff, 0x7ffa448e0057fe6c, 0x90a5a53bd77da040], fw [0xff, 0xfa849249cc6b5bff, 0xfdf7efdfffa80000, 0xc4294b7bedb76ed], fw [0xff, 0xfffffdb6f394a5ad, 0xb6ddfbff55556d92, 0x4e31084a5965cf9f], fw [0xff, 0xfffffffffffffe52, 0xcb2e1420aaaadb6d, 0xbdef7bc428a2c102]]
def NN : ℕ → ℕ
  | 2 => 9
  | 3 => 68
  | 4 => 314
  | 5 => 1032
  | 6 => 2289
  | 7 => 1352
  | 8 => 72
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffd1aabb55, 0xba74f3efa547a813, 0x979884429774e583, 0x4762a260446e3e9e, 0x3c473d451322f35c]]
def HTl3 : List ℕ := [fw [0xf4cb198eecf3e553, 0xe87de841dce3082c, 0xdc5df0d2db8b8d1b, 0xd8d271d2d11f7a8e, 0xd030ba14ce639032, 0xcb96d990ca090b59, 0xc3b996f3ba91a3ec, 0xb8172ba7b65f809b, 0xabf7a059a80fedd0, 0xa24c8dc8a1394375, 0x999d7150996f2abd, 0x941066c1904acbea, 0x8f26252d8d194e42, 0x8afb9eac7f16ad5a, 0x79c19df17138625d, 0x6ed6fafd6d7f082f, 0x6d79f61e6b0b978b, 0x6684ed5e65727da6, 0x6408575b62a14c49, 0x5dfff04c554e5008, 0x543efc6749861114, 0x4625f65542c84dde, 0x420140e73e41827f, 0x3c57260e3256b8ef, 0x2e92e29f2d16e409, 0x2b2975382855c5cd, 0x27820f731e93f5b3, 0x1d2c5d7319fbe696, 0x139bb6181322f35c, 0xf65314e0ee2fda9, 0x997ef4d08ebc14a, 0x3b58ab40346bf14], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa9d80f1fa038a32, 0xf62d0c12f58a9b98]]
def HTl4 : List ℕ := [fw [0x333856e432bf6b72, 0x32bf432f30a357f4, 0x30133ec72f8543cd, 0x2efd81982ef4281b, 0x2e8e0d502e5363cf, 0x2e3aee682e229ab8, 0x2d6fc8bf2c82e5ee, 0x2c70f11f2c2413ef, 0x29b7d5d628c70bc1, 0x27820f7325652cd7, 0x23c328ef230f8858, 0x22a8e99521caf85b, 0x21a57c4f2150e5a7, 0x21161e181fdf993f, 0x1fc0a4ee1f992e79, 0x1f8bb26c1e4fbf9e, 0x1d4add611d3c754b, 0x1b4f42451a64d709, 0x1a147d4e19b6f5e9, 0x19596f9d17a6b66a, 0x17a5db2b1763268f, 0x168eb31515dc8519, 0x1474ed9012aaa00d, 0x11df9fca11a52c28, 0x10dd42e3107a835c, 0x104d30480920510b, 0x91c801807cd3e99, 0x726afb8070a6b07, 0x646077204a466c5, 0x3b85ac40269b6d2, 0x258fc3d00a1517c, 0x7e19a40061fcce], fw [0x6b878b436af40683, 0x6aee7ee169ad6c1f, 0x6990e77065cee2b6, 0x656bd61165450d99, 0x6408575b63d0c5ca, 0x60b2affd604914ff, 0x5f7a49075f5a5485, 0x5eb55aa85e91bee7, 0x5d8d2aa35b68d8cf, 0x5b06fba55a85126c, 0x59d12549596fee0e, 0x578ebef15756b92f, 0x54d5a3a8542c2313, 0x53fa2e1f52e33164, 0x5256a9fe523c4daf, 0x5233d1b851dc326a, 0x50b6422550698080, 0x4f7af7e54e0203cf, 0x4d8855184d081a92, 0x4cdfca624cc9cc12, 0x4c72c8ed4c33ebea, 0x4afedfd84980b3c7, 0x46f9a48c466fff9c, 0x45891b0c44e87f23, 0x43d422c1435d50e2, 0x42f1feb642dc8677, 0x42a23ddf41760020, 0x4105f7993f88914f, 0x3f8002fe3eba15c4, 0x3d2ba1773cea1698, 0x3bed5f2239dcfc46, 0x39c6f22838e8147d], fw [0xa0d0c85ea0277af4, 0x9f1e2c389eecfa1d, 0x9ce5175b9c795c28, 0x9c1c90409c0a4f3c, 0x9b56e5539b4b1403, 0x9a6b75139a1a1b4f, 0x99604cfe98c189b9, 0x98b3cddd970b5a54, 0x9704f7ef9637c4ba, 0x946d59da941b937a, 0x90435d538f26252d, 0x8df8d01d8d3c8a0d, 0x8bdb42d08abc13ae, 0x89c71b628919f7ab, 0x84eef31b84b43609, 0x83f4b3ff83f23ba5, 0x82b0961481abfc06, 0x8186bad9815fa919, 0x810704f980e2fb01, 0x7fc0932e7f78469e, 0x7f49f0e57e9360bd, 0x7c1d7fc47c0ed937, 0x7a0b0a8679ee74da, 0x79910a5178a46e8a, 0x7808112f772c2747, 0x76e0dcab76210285, 0x7508c7b7739c5e11, 0x737c572c72e6eb35, 0x7194aba1718dcd6e, 0x716d937f71417a81, 0x6d9d5abe6c3d2cde, 0x6c3931b46c0ca29d], fw [0xd5b90025d4df8b9f, 0xd3f088cbd30e0392, 0xd20ea5d6d1c912a0, 0xd1a45a8fd15181d9, 0xcf190d7bceabebb1, 0xcdc3010acd595063, 0xcd461ad4cb80c07a, 0xcb24a57aca33a1ee, 0xc9108df8c82ee341, 0xc8080abac6a18d0b, 0xc4eb99a2c2292826, 0xc180535bbfbc5efc, 0xbf9a6318bf8fa5b7, 0xbe2cacf4bdde4133, 0xbdbc7d0bbd8845b6, 0xbcb23813bc407e75, 0xba530fa4b99a9c95, 0xb85a57dfb6aba9df, 0xb67669fcb5f533e5, 0xb5985f8cb45aad3e, 0xb44c763ab3e9b146, 0xb1734a2eb15b4c34, 0xaf7ec890aec57e46, 0xae5c6b9aaa961470, 0xaa824b6da9e23667, 0xa9258102a91a15da, 0xa87a1e3da72ca709, 0xa633b407a3bb3af2, 0xa3af5b6da397a1b0, 0xa33a4957a28745ef, 0xa24c8dc8a185d2b6, 0xa1786a59a15c6526], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff7caabafed068b1, 0xfe009569fdb7eb34, 0xfd84aeeffcf27a3b, 0xfcb1bf73fab8af06, 0xfa1dcfd2f9afc882, 0xf8e115adf7f1e812, 0xf662f4c0f5a1e7cd, 0xf331f1c7f2d6870b, 0xf2c27746f26ce41c, 0xf21ea774f12fb612, 0xefeaa932ef6d32e7, 0xedadccfded318de9, 0xed2bb05ceb78b99b, 0xeb004239ea66473c, 0xea4ea047e9f734cc, 0xe7de4eace7391291, 0xe5d84f56e48fd62b, 0xe3a26d7de39be76d, 0xe3645d43e208d2e3, 0xe200f1ade0a51280, 0xe06155ace05550f0, 0xdf7c8c8bdee2d03c, 0xde3ca13dddfeb241, 0xddd07babdc7fa255, 0xdb95e2f4daadbae6, 0xda44b345da2bbca9, 0xd957bd16d8ddc655, 0xd7f0ceead7adedc3, 0xd6db72ebd5c90333]]
def HTl5 : List ℕ := [fw [0x122db48f122451b3, 0x11e3cb0b11db14a8, 0x116e7956114ddc66, 0x1113d51e11132198, 0x10b0554a1089438a, 0xff219750fc29d83, 0xeb1ce770ea55ab4, 0xea1e10f0e801576, 0xe423bcf0deb70d2, 0xd8be7550cf65527, 0xccd74b40cc7cff2, 0xc2ce5690bf4ba42, 0xbb818d70b89aba0, 0xb3873a80b0ffb78, 0xac210dc0a800099, 0xa50c03f0a185d4b, 0xa070ae509eb466e, 0x91cd45209180f4b, 0x8e4a70008a3d072, 0x88c04f20869444a, 0x85834f706d7cb65, 0x65a14f60650e459, 0x6502145061e614d, 0x5d61dac04a466c5, 0x472c0df041f5509, 0x41c357003065c44, 0x2ec29da02e079cb, 0x2c5f88202a5f19d, 0x1ee30b600eb69d2, 0xb767df00865252, 0x6b14f2005809a5, 0x16587100033018], fw [0x20059bba1ff601a9, 0x1f3dea631f3d7b2d, 0x1f0230061ed755c3, 0x1e8474cc1e4fbf9e, 0x1dd56b621dabb499, 0x1d61678a1d383adc, 0x1d226a8e1cb90262, 0x1caae8a11c9e410e, 0x1c8fb3c41c8257bf, 0x1c66247e1c52dafe, 0x1c3be0c51c03d2b5, 0x1b7488401b4a3e6d, 0x1b1905f21aec9a02, 0x1accf4b01aa52389, 0x1a54d5331a278b0c, 0x19dea04519cd5b45, 0x1981d2851956922c, 0x18fb0f7e18e7e2a3, 0x182ef5db181fc216, 0x1814c262180ec1ae, 0x180d1aa017e391a9, 0x17b4434d1786f10f, 0x17832c9b177cec15, 0x175e6c2816c65cf3, 0x1698c13b161a32a1, 0x158dbf1a1543dc99, 0x15416eee150379e2, 0x148f2b30148d865f, 0x145dd3d413dc1ca2, 0x13c2ca3913a8157e, 0x138eba511306ac6b, 0x12c0e72e1255300f], fw [0x2ef1b6502ec20b38, 0x2e9551f32e5363cf, 0x2dfca0302dd89977, 0x2dc98c802dc3b10c, 0x2dc228a32d433907, 0x2d3259302d215b18, 0x2d20d2d02ce3ed6f, 0x2c8df1f22c004da3, 0x2bb7b0b72b57c96c, 0x2b33e9ad2acfa1d0, 0x2a74ae742a36fb2e, 0x2a0f891729e169dd, 0x29c85593296295c2, 0x2961642128e16254, 0x28b0dd7128392b0e, 0x278d6ea727661565, 0x26b6269a269eae2d, 0x268a8d0226857d43, 0x265aaeab2658d5cf, 0x25a6780325a22de3, 0x258cb19a255f5e86, 0x2551c5c12524c9c1, 0x2521aa1d24e62927, 0x24d1844b249796a9, 0x2420734b23f7219f, 0x23ccd56f236f9569, 0x2361a67e23520289, 0x230735ab22fcf293, 0x22c9caed22a38c18, 0x22458fcb2205c0e9, 0x21cd09db20c1c923, 0x20b67a20205ada5d], fw [0x3bf61bbe3be4f0f0, 0x3bc561fd3b34044b, 0x3b0b3c4e3adc3f00, 0x3aac6f4c3a2a51b6, 0x3a188e3239c6f228, 0x39bfaee13943f231, 0x390bd0d8388568d3, 0x38596abf38558367, 0x3843b04b382eb9ec, 0x38224506381ca153, 0x38163a3437dbae85, 0x37c0d64c37a769be, 0x370db6f636b412ad, 0x3656417a35f787d7, 0x35dfc44f35b30b0a, 0x359dce6b3598c384, 0x354ceacd3515d7ec, 0x34f501e534d09be3, 0x34808a2634501247, 0x3401a68633abab09, 0x339fc39f3350fc45, 0x3320c97633208dc7, 0x331a3a023300522f, 0x32fa8fd732f7794f, 0x32ef002b32e4d563, 0x32cbe4eb329a306a, 0x328a6a1e327fadb8, 0x3261c6f3323bef8e, 0x320e9c7a3206efaf, 0x3171be7f310f11d3, 0x30df6cbd305736ca, 0x300bc78b2f8a0ac6], fw [0x4ad35ebe4ad11e2a, 0x4ab63f1449edc799, 0x49c842dd49c35312, 0x49b36722497cbdfc, 0x496bad0c49012acb, 0x48fab85248e7e8d0, 0x48a14b4648709344, 0x4835e03d48047355, 0x47df485247b3c825, 0x4783f250474858c4, 0x473c0bc046cfc371, 0x4659e5ab46395447, 0x4636d3c445e11f27, 0x45ba8ae14543c5d3, 0x44f79aa3449cb80f, 0x446af443442340a7, 0x44102e1543dc4caf, 0x436980274361d96c, 0x435c9daf42fc5a68, 0x42f8e03942a4bee1, 0x4281b6cf41a8076b, 0x41480acd410c4f68, 0x40e450734084e6a5, 0x406661da4032a87f, 0x3f81935e3f4c896a, 0x3f33f34b3f1574df, 0x3ea863013e2b700d, 0x3dd3f9093d9ca066, 0x3d8126c53d6ea3e6, 0x3d5c28bc3d4718f9, 0x3cc9979c3cba6c27, 0x3c4bc7103c492c83], fw [0x5b3be3145b06fba5, 0x5a4e3feb5a05ee75, 0x59bf4cc05858dac0, 0x583a286957c17e3d, 0x579d784c5787cfe0, 0x57879681573c86ed, 0x5731a52b572b6b71, 0x572889bd56e3fae8, 0x56c877d356b31aa4, 0x567f1c2e5678ed51, 0x5675ec245630f4ea, 0x554175795531f5e6, 0x5506358f542e16f2, 0x53bae2d55369f3e9, 0x534b0a1452a193a9, 0x5222413651d7b9db, 0x51cd7404515739f6, 0x510b750a50dc3729, 0x50d1203950cfc993, 0x50cb7833506e9258, 0x500a667b4fed5fee, 0x4fd2b3654faabebc, 0x4f7b22694ef2f6b1, 0x4eed84654ee97312, 0x4ee6f0344ee5f96d, 0x4eb940284e6a12f3, 0x4e684e114e4fdf7a, 0x4d07dba44cd627e7, 0x4cb1e0274c4da3c5, 0x4bf88fb14bec6886, 0x4b7ef9b14b390da7, 0x4b2ac75d4b09f728], fw [0x70edcfba70e4e34d, 0x7069daaa7054370c, 0x704135256fceacf1, 0x6f9388ef6f45e9ff, 0x6e8256f66ddf80f5, 0x6db3af256d92dca9, 0x6d7517a46d48b5c7, 0x6d3d26ed6cfa9fd3, 0x6ce010f06c557e0c, 0x6c34a6446b03058a, 0x6af51bbc6a7b138c, 0x6a3452b569e58031, 0x69d755576990e770, 0x698781e86969414b, 0x694742216945251a, 0x69237c0e6890496f, 0x68420cc767ccb121, 0x6795427567644ebe, 0x6636e32f6604cc54, 0x65d0c9f8651065bc, 0x64481b5164477029, 0x63d1325063b3adc7, 0x6347653562f5dbbd, 0x6172ff8a61729058, 0x612453b06123a78c, 0x60fa927e60a47a8e, 0x60541bf260511f31, 0x60399d1f6005e361, 0x5f15d6595eebd938, 0x5cf0b1825cb37939, 0x5c6fb5455bd6fefa, 0x5bc9958f5bc4872d], fw [0x8086cea07fe2e597, 0x7f52dc7f7f07feb7, 0x7eadfc9d7e9ac1ab, 0x7e1430ad7df0a3e7, 0x7df003877d95f886, 0x7d4a15067d398d8d, 0x7d2dd0557d28ae9a, 0x7cfd60a97ce552ea, 0x7cd7676e7bc7c1af, 0x7b2672e57ac7cc13, 0x7a29dcaa79fd5555, 0x79dac9917987e0c5, 0x797305a57904d20a, 0x78d6bf18788c9984, 0x7840249c7808112f, 0x77d070cc777144ec, 0x76d2ead076ae7cef, 0x7689a9c87676eae8, 0x762c5bef7610173e, 0x75a0100d75593809, 0x754343f37526035a, 0x74faec5274aeb3b5, 0x74a8a2e274a88cee, 0x74142abd73b9709c, 0x73aa12fc7379a1a8, 0x7378e65c7352041b, 0x7313185c730d7d81, 0x72e840b972d617dc, 0x72c581de72662696, 0x724fce7c724d2ae9, 0x71d0191d71cb0c03, 0x71326d5471015f87], fw [0x8fc7ef5e8f664f14, 0x8ea6452b8e464777, 0x8e41e74d8e341696, 0x8e1134a18e09fe9e, 0x8df268f88dda8c44, 0x8d92fad88d868bdd, 0x8d7dc05c8d4a9d3a, 0x8cb8156f8ca98c79, 0x8c23c82f8ba45ad1, 0x8b8d53b18b6edfbb, 0x8b6cf4048b5dbcb4, 0x8b2885618b1e45dc, 0x8b16110f8af060a0, 0x8a28381d89e24977, 0x89ca9bb589b2423e, 0x898322a789476a43, 0x8934144d88f9f36d, 0x88c4ad0388b262e9, 0x88341ff0874d4258, 0x8742019d873275cc, 0x8724f6d086d52d65, 0x867095968668d2c6, 0x862c4b2785ce89f6, 0x851b7cf78500d6b3, 0x84711bd4843b2e57, 0x8384d81d8374a203, 0x82f21b7a82c9bc02, 0x82b6577382493943, 0x81cdc05f81ac9613, 0x81967e8d81936d69, 0x8184e58880d108e9, 0x80c4625c80a3b5d5], fw [0x9fc65ac09f76cab4, 0x9f37ee809f10ef0a, 0x9e6cae939e4ea988, 0x9e0b1cb69dd622f1, 0x9d6ce4219d325851, 0x9c96a04e9c8a5348, 0x9bf26d039be37b89, 0x9b4b14039ad7330e, 0x99b96d7f99687c42, 0x99462f36989fd38a, 0x9884770097ee5da9, 0x9790263497398366, 0x96f6d90596e6c818, 0x96cbe16396bd05af, 0x9693921b965d6723, 0x96504a2496408156, 0x96340573954bd78e, 0x94689d9d94146b49, 0x93e3bba593ce0131, 0x93a5d40e939d01a0, 0x9397175993780072, 0x9363a28893252868, 0x92e702d292bd9542, 0x92bab6de92a36ec3, 0x9231f87a922efd80, 0x91d32e0e91a65491, 0x916a195d9113e1f1, 0x90ecd81890d0a492, 0x90b2aab6907f5c54, 0x901bca4f900e930b, 0x8fff06eb8ff2df3b, 0x8ff060608fe02f5c], fw [0xaf9959cfaf8a05c3, 0xaf616e10af1b0faf, 0xaf0933abaeb54cd8, 0xaeb46212ae85af35, 0xae239953ae011f12, 0xadfd4ae2adc84195, 0xadbfc1fbadbc2ee1, 0xad6dece1ad409c25, 0xad197f87acc118d6, 0xaca5daf7ac4fd23d, 0xac314daeabcb6feb, 0xab595188ab352c20, 0xab303949ab00b369, 0xaab76b46aa52f8aa, 0xaa299eebaa2852f9, 0xaa26771caa25cc89, 0xa9e20558a9d4ef6c, 0xa99c96a2a990a813, 0xa88e6cf0a849beb5, 0xa82eb1bda7edc0b4, 0xa7baa49fa70eeb95, 0xa6c9a4c2a68cc0fb, 0xa65d7896a65490fb, 0xa650335ca5cadbde, 0xa41de7fba3f4fbb6, 0xa38e8da8a364a92b, 0xa305af22a2f052e6, 0xa2ed3498a24ed8ed, 0xa11a2909a1093a36, 0xa0c4a010a0a708ba, 0xa088a942a0564f62, 0x9fef496f9fe14a53], fw [0xbd2290ddbd07b006, 0xbcab21a6bc9364ea, 0xbc8e014fbc8a7177, 0xbc69b3e8bc0dc6c9, 0xbbcf7849bb1b83c4, 0xbb0be471bafdc8a2, 0xbab08cb3ba764b6f, 0xba6026ffb953610b, 0xb8865ffeb8740fba, 0xb842c5cfb7ec734d, 0xb799656eb790af0b, 0xb74733e0b73e0cb4, 0xb72b968fb6db2b40, 0xb6d8e62bb6d422ac, 0xb6bb0346b6aba9df, 0xb685fe3eb649bf3e, 0xb5a7b3d8b5a3684c, 0xb588d0adb575abd3, 0xb55e6057b54b27a7, 0xb4fe4fd2b4fba16a, 0xb4dd7b12b43d8d9a, 0xb429afdfb4138c25, 0xb3ee2b5ab394f9e4, 0xb35d4b78b35195df, 0xb34f06c5b31b09c9, 0xb2cbe6f6b2413b8d, 0xb1e5dd84b1e232ae, 0xb15f4c6eb131e818, 0xb0fdfd0cb0f492c7, 0xb0d1298bb088773d, 0xb07bac57b03fb884, 0xb029f5c5afc66fa0], fw [0xcdf9b8accde3b030, 0xcdbb06dfcd0d0084, 0xcc553be3cb40017a, 0xca6e8506ca5fdfe8, 0xca53e53bca0ca7dc, 0xca0260afc9e64a5b, 0xc94dcf5bc8bdf51c, 0xc8b3f454c8a1b06b, 0xc7ff97b8c7e5447e, 0xc7d2983dc78619fb, 0xc76fce23c727f530, 0xc6ec1b2bc6c48587, 0xc5e0b6afc5d64911, 0xc5ad93f4c59e5d33, 0xc544ef11c52c2935, 0xc4a385c7c4a06c29, 0xc48c90b5c47f46b5, 0xc4714fb1c46f33ae, 0xc425691dc4187c33, 0xc3abba66c38b05c5, 0xc3714e6fc361db85, 0xc32b7fe0c32a42bc, 0xc2ed3160c2866996, 0xc26cf7f9c2627bc3, 0xc1b22d7dc171ccf3, 0xc10990c5c0e1dea1, 0xc09e06e1c00d1bcd, 0xbffb7f72bfcd4e4d, 0xbfa41915bf9ac2ca, 0xbee16784be86c312, 0xbe80a41cbdfdcdc6, 0xbd7cfe3bbd23da71], fw [0xdcd9ee32dcb1ef84, 0xdca0f25bdc4b302d, 0xdc41bbe4dc31b4fe, 0xdc30990ddc14963c, 0xdc1157badc0964ce, 0xdbf3667edb6872e7, 0xdb5d8656db3eddeb, 0xdb1b6e81db12f365, 0xdb00a922da2bbca9, 0xd9f9b2bad8ef5701, 0xd8c88f5ed8aa4e33, 0xd80ba934d7d71e49, 0xd7915efdd751694d, 0xd6fd3e1dd6c3c65a, 0xd5999a08d51c318e, 0xd4fd568bd4df8b9f, 0xd4d8bff6d44ab9d0, 0xd445f774d444e37c, 0xd427d403d412198f, 0xd3ea0c38d3d46649, 0xd3bc18d0d3a5f9ac, 0xd30e0392d2fdbd2d, 0xd2b93a3ed21b9922, 0xd20620e3d1ae31bb, 0xd18c3e1dd14b6838, 0xd12a60f3d1053244, 0xd0bb16ead09f9a8c, 0xd017059acf8d82ac, 0xcf4c5b68cf4a2d34, 0xcf463d0ecf2a1cb5, 0xceb22bbbceacaa43, 0xcea99d6ace4e16fc], fw [0xecb90771ebf0ba29, 0xeb9d69e6eb8306e7, 0xeb7d2fe9eb612a87, 0xeb14856eeb04ff77, 0xead3ad48ea92733b, 0xea45b0fdea419b8a, 0xea309611ea1eac6c, 0xe9e78fdee9bfc35f, 0xe99fbc7ae91fbea9, 0xe91d4bbee9048e52, 0xe902c3c2e8f42111, 0xe8ab4884e896b688, 0xe8543ac8e83419ae, 0xe764dfcfe759047e, 0xe70c0f01e60077e7, 0xe5e546dde5d819fe, 0xe5941941e5068889, 0xe4dde8d5e437b727, 0xe33d70c2e33bfa7b, 0xe3290f5be2e77cdb, 0xe2af9b78e2820363, 0xe25c9702e256e34d, 0xe215c508e178f4b0, 0xe1176bd1e105ccd6, 0xe04af2f8e04726b8, 0xe02820f5e0002037, 0xdff67941dfdfdc91, 0xdf7c8c8bdf12a1ad, 0xdedc2b0edea49251, 0xde92be05de015721, 0xdded7d62ddd198b5, 0xdd7670afdd2b9e3b], fw [0xfb67af6cfb62cc20, 0xfaee9c66fa95e5e9, 0xfa6f9388fa6d34ae, 0xfa534ed7fa4bc665, 0xfa1dcfd2fa1da0ef, 0xf9ebba7df9c73e0b, 0xf9a75d13f97ffbb3, 0xf94829d7f89dc184, 0xf8934623f8511322, 0xf8387f0ef7ec2da7, 0xf7aa2027f7830e67, 0xf77cbde9f76f5c3a, 0xf755baa0f704fc6c, 0xf70021a1f6d4b8e0, 0xf6c7c1aaf5abb993, 0xf59babecf58fc17e, 0xf5594f5bf54578a8, 0xf4eeb6fef4c83278, 0xf491377bf4769e3a, 0xf46ea805f41f76b3, 0xf403d317f37d97d0, 0xf3686d92f331f1c7, 0xf2cf9c9ff21b36fe, 0xf2028193f1ea969d, 0xf1abcbf5f09131d6, 0xf08c6710f0753733, 0xf0655550f04f7ae2, 0xf01286abf011da28, 0xf00b6564efe69dc0, 0xefa07672ee7df2d5, 0xee50d995ee446338, 0xee28c718eddef514], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff7caabaff23486f, 0xff1e216cfe370533, 0xfdcf75b1fd6155d1, 0xfcfe7c54fcf19fe6]]
def HTl6 : List ℕ := [fw [0x8388e1a07c9404d, 0x77e0ea307554b4e, 0x72d17e40674eebf, 0x617ada705ecbca9, 0x5bdcc0d05a08559, 0x58e76260574a1db, 0x5266dc004f4c626, 0x48a8b9f0460d070, 0x4577be9043499f4, 0x42486c30422174a, 0x3e3749f03d5b949, 0x3c96b0703b6602b, 0x37a02d1037571c7, 0x31459b303122a4e, 0x30b815802fc16cd, 0x2f9919902ce5111, 0x2c8a76d02afd016, 0x29af66702842935, 0x25da9ea023cb2cd, 0x2398e65023717f2, 0x23350de01c7dc91, 0x1c0631a01aaaeae, 0x1a91aff01905957, 0x17eba53017ea4e3, 0x16e270f01290708, 0x123cd9f01040889, 0xeb1cfb00e412c4, 0xda658b00d62971, 0xa2446e00a22c73, 0x8db272005d58df, 0x502a800047eb00, 0x2f9b3e001c4792], fw [0xeed39c00ebebd94, 0xeb2e7970ea57e70, 0xea55ab40e9edc7c, 0xe8e19330e859559, 0xe357dd70e29379e, 0xe291d800e1c0cfd, 0xe0683070e0455b8, 0xde9dd560de60d1e, 0xde1995c0ddd9050, 0xdd368190da99e3f, 0xda667890d86bd68, 0xd7114820d0d41f2, 0xcb885790c5705dd, 0xc43f3530c33903c, 0xc16729d0c12807a, 0xbe278a10be201ce, 0xb5da6370b58bc6f, 0xb55fe750b54d2e7, 0xb3d64650b14500e, 0xabe056a0a9c8760, 0xa50c03f0a4912bf, 0xa3fe57c09fc7698, 0x9d33a8b098e5ed8, 0x98216c30980f232, 0x955d05509419ab1, 0x93757ed09115cc7, 0x9057a4009046402, 0x8f7083f08de1c31, 0x8d6a2ef08c6d416, 0x8a3d0720898d8a7, 0x88e24e5088cc06e, 0x88362fa085c513a], fw [0x156bae18155851bb, 0x15449c58151d7733, 0x1517482b150b488c, 0x14f5783e14de5583, 0x14da5ad314d5eff0, 0x14d0dcef144c354c, 0x1414f5c613f67ba0, 0x13f639cf13e6c0b0, 0x13e3af081396a9e3, 0x138e580e138decda, 0x1386b40e136fa0e1, 0x1364c8c813541467, 0x133e27161326d091, 0x12e5985012bbc303, 0x129e3c7412867e54, 0x1258dd7612517e75, 0x123d9eeb122ea980, 0x1229957e1217aa3c, 0x120b5b5e11f5ff22, 0x11bc0a7911b63013, 0x1178cd831170ae9b, 0x116e7956115a6923, 0x114032cf113f25c1, 0x1113219810d63084, 0x10b7975710aa4b5f, 0x108a420d107e302b, 0x1063602210516987, 0x101ce0521001e637, 0xfe5a4e80fcd5046, 0xf8e557e0f833fca, 0xf72a7710f4cb68a, 0xf40e7680ef40018], fw [0x1ccbd7a41c9e410e, 0x1c7f66931c73991d, 0x1c62e7691bcf6003, 0x1bc6c5121bc14a70, 0x1b80a9451b5738fb, 0x1b4299f91b282c74, 0x1ae3e51b1acb79b9, 0x1aad64871a9fafa3, 0x1a968e751a875725, 0x1a86dda01a7c521b, 0x1a631cf81a414d4e, 0x19f4006a19f25825, 0x19c13ff619585702, 0x192914751913b839, 0x18eae4af18a8425b, 0x18a36731189d01fe, 0x182963431814c262, 0x180d545617ebbd1e, 0x17e9aae817e6ad5f, 0x17baf52817a6d5b9, 0x179e21c91775c461, 0x176cfcbc175f275e, 0x175e6c28174ec023, 0x170a89c71707a81f, 0x16f4a5f316b9f7a5, 0x16ac8c8a16ac0e95, 0x16aa8a53164e9141, 0x16475943163e0ef6, 0x162a53151617fae3, 0x15fd99d015f85e13, 0x15df535d15cfbbe3, 0x15bcc1ae15a72ccb], fw [0x236638bb232f9c9c, 0x230d4ed02306f75d, 0x22e47e2922d2ee9b, 0x22cad6e122b28976, 0x227041ef226bd806, 0x2257421b2247bc24, 0x2224bb4b21fa0bc3, 0x21e2425321ddc35c, 0x21cd093421ca129d, 0x2192999321886daa, 0x2147a86221458405, 0x20fad88520cac81f, 0x20c900d220b67a20, 0x20aa524e2087b77d, 0x207ef501206e4cb7, 0x202ac24620295257, 0x20283c1220233b54, 0x20167289200b4021, 0x2006b90f1ff6820f, 0x1ff601a91ff0b911, 0x1fa40e211f8e2379, 0x1f7e82111f7e1a83, 0x1f76d65b1f5c437f, 0x1f0f6be91efeb825, 0x1ed334f01e8fb1ff, 0x1e75fed31e451d8b, 0x1e37bce81e375f62, 0x1e2f10801e21712c, 0x1def220e1de92bf8, 0x1dc4be041db4cae4, 0x1d5db1071d540af1, 0x1d3acf121ccbf047], fw [0x2a36fb2e2a0f806e, 0x29fd5ecb29c78b1d, 0x29ba9adb299602d7, 0x297dd16f29776a50, 0x2944d84b290a6f88, 0x29019de328eca276, 0x28e3ec13287062c9, 0x286ee712285761fe, 0x281c61e92815f76a, 0x27e7b6df27d75257, 0x27cc04db279cfc46, 0x2780884027732996, 0x27098ae326fd319f, 0x26faf0e026f6a554, 0x26bebf0f26ae1ae9, 0x26abdc9026770808, 0x263eab3a2637e400, 0x263142cb2630b81a, 0x26236327261bf9a7, 0x26147f6725f9472e, 0x25f55f6f25c0af82, 0x25ad6b16259f7d00, 0x258cb19a25836f3f, 0x2557804f24de728a, 0x24d8d79a24a2f96c, 0x24a243cd246e8ba2, 0x246e46d1245c0537, 0x245bbff32458a96b, 0x2450d3e32441dd51, 0x23fbc41e23ebb627, 0x23c2007923b40eed, 0x23915234236f9569], fw [0x30c3681b30b7d9b9, 0x30b787bb308ffcce, 0x30837dce301b443e, 0x3016bdfb300b40f7, 0x30084db42fdcf101, 0x2fa3b31d2f8aa095, 0x2f5427b12f4a7b26, 0x2f3007422ee256e1, 0x2eda52cf2ec3f349, 0x2eb54c062ea9468d, 0x2e98774d2e66ea04, 0x2e559f672e545358, 0x2e4223b32e341170, 0x2de6a1f22de5fdbf, 0x2dacf72c2d7d0477, 0x2d4efbe22d3ba3c3, 0x2d240e962cfc4094, 0x2cfb4eb12cde6899, 0x2cd923b52cad98bd, 0x2cac1c1b2c5f2179, 0x2c567c782c5397d6, 0x2c27e6802bf2139b, 0x2bbd883f2ba7df7c, 0x2ba0fbd12b901db3, 0x2b8b81d22b6e8cfa, 0x2b48a86f2b341331, 0x2b1ded842b071245, 0x2aed47b22ae6dd33, 0x2acae5612ab7e313, 0x2aac1eae2a9a8c64, 0x2a7e16192a74ae74, 0x2a5a954e2a4f55e6], fw [0x36f19a3b36d19ccb, 0x36c16c34367c9b9c, 0x367b70b136757a5f, 0x361c8f0e360a2a21, 0x3604c1eb36028d05, 0x35f6c2cf35c48cb9, 0x358e43183578a625, 0x35647fab35277904, 0x3516d5c33504ad07, 0x34fef76e34f709ab, 0x34de42cd34dbf54d, 0x34b5f72c34b12540, 0x347ebce834520209, 0x3450124734406e68, 0x34345c93341426ee, 0x33e7c21f33e38519, 0x33c83be633b5b8cb, 0x33923cf1337d397f, 0x337d359b336b8425, 0x336458da33635abf, 0x333cbb3733001ce7, 0x32ce5b6b32cd4934, 0x32baf94e32b82819, 0x32b1a2f332add6ca, 0x32aa6c19325e58b4, 0x325e00b2325b1b7c, 0x3258df163242b1f4, 0x322f49933219ed57, 0x31b2503531960b84, 0x3162bffd311baeff, 0x3114f41f30f7561d, 0x30e5843b30dede88], fw [0x3fa0ce0d3fa0b2c6, 0x3f9fef903f671dc2, 0x3f3667fe3ebf10d8, 0x3eb3a0343ea952fe, 0x3ea0c8363e46fd0e, 0x3e069d893dd2107b, 0x3dc729a63da5849a, 0x3d9333763d55f152, 0x3d3f26c63cbfd4ff, 0x3c9787523c6493e4, 0x3c40b9b43c23ba89, 0x3bf9ae643beab347, 0x3bd0d6163bb57d87, 0x3ba1e7363b761745, 0x3b65f0ec3b639cd3, 0x3b559db73b14973e, 0x3afdca443ad8d0c5, 0x3abfb3343aaff608, 0x3a7af4fa3a4918ec, 0x3a09db863a07315c, 0x39ffe8cf39c28004, 0x39916cb03953395c, 0x3952d4c0393eed17, 0x393be2f438bcfbfc, 0x38a356773876c6fc, 0x386d79b038498bee, 0x380e305137d592d0, 0x37cfdd3737bc2cad, 0x37b46b6837980d15, 0x3782d782376dee73, 0x376651c2374fa2b1, 0x3713069937115431], fw [0x47ca1c7d47a200d9, 0x475cef0d475ce6d2, 0x4744ac0546ec0438, 0x46e6a20746de7c3d, 0x46b9071d46b2d7be, 0x468c4dd846571589, 0x46553100462bfcfe, 0x4604e30d45f19afb, 0x45ec28af45e49db7, 0x45c2699345b060ee, 0x4576e68c4568b73d, 0x454e83c445403f73, 0x44f936b444dae954, 0x44cea3fd449c7d06, 0x4484edd74474c218, 0x446e9bef442aebdb, 0x44253bdb4421ddca, 0x441bc1164402c3c5, 0x43677e51434e4e93, 0x4320b53243070b43, 0x42f8882f42ec5b78, 0x42df7b2542c5a07c, 0x427d9dfb427b3050, 0x423afb3e4206616f, 0x41cfc27441c2bd41, 0x417908d7416e3652, 0x4148f51441127be1, 0x4110a2b9410beed8, 0x40e86d2f408b58d9, 0x407d59bd404306c7, 0x403f14913fe3daed, 0x3fc0c3263fb211ae], fw [0x4eb4d9b54e719cdf, 0x4e4fdf7a4e2a0fbb, 0x4e2071b64e14a955, 0x4deba7ec4de476de, 0x4de1d74a4dd64b1e, 0x4dc663694d7a7c2c, 0x4d74cea04d72e8dc, 0x4d5b18274d538530, 0x4d1379d24cee5ea7, 0x4ce420054cde3f65, 0x4cbbafef4c9b1e3b, 0x4c95189d4c6053a5, 0x4c4da3c54c457cef, 0x4c2369d04c059de6, 0x4bfaa2be4bb40be8, 0x4b7ef9b14b6978f7, 0x4b671e914b58e182, 0x4b3fee444b3f96e1, 0x4b2ac75d4b17c55b, 0x4b0d0c3b4ae9717a, 0x4ae65c214ad5c174, 0x4a8caa774a8818f6, 0x4a4294094a3f285b, 0x49fbfe7949f9bb5b, 0x49eaacd249e67a6b, 0x49c8000349bbbbdc, 0x499ff9fe4985b522, 0x492f503d48fce2c7, 0x48e8fffc48dad835, 0x48d65e2548bdd408, 0x4856fff3481b292e, 0x4802c37047dd742b], fw [0x53e3951153dfbb3d, 0x53d2706c53cd93f8, 0x53b62b2653afd40a, 0x53a8e12653608184, 0x534e87165343d3ac, 0x52fb403152ecb29a, 0x52e79c6852d3c074, 0x52b2601852a36b31, 0x526eea49526d83a4, 0x526aa8d9525eba2e, 0x525bc29a524d398f, 0x5237db8b522aae2c, 0x52214d9b521a60fe, 0x51c3347251b54c0e, 0x519a647e516d38f5, 0x5166670b514ce31f, 0x514ca5a25126a31f, 0x511180c0510f5dcf, 0x50f1826250e80680, 0x50dbc7ee50cfc993, 0x50ca602350bc6faa, 0x50ba6aed508bc3eb, 0x5057e06e500d3619, 0x4ffd7d7a4fde17b5, 0x4fc7a1524fc0018a, 0x4faf252e4faabebc, 0x4fa4fdd04f9e0343, 0x4f8c95b84f59cce7, 0x4f33e4c04f04b2db, 0x4ef6fff54ef38b6f, 0x4eda7faf4ecfce1d, 0x4ec9adb74eb84964], fw [0x5bf2bfed5bd211cc, 0x5bc0edaa5b8902a0, 0x5b71e9745b486886, 0x5b17a0cc5b130067, 0x5b125ad95b0f9217, 0x5b0f162e5b06fba5, 0x5b02f3f25af2f982, 0x5adbb97c5a84ac2a, 0x5a46097f5a401f0e, 0x59ea94da59e1dcb3, 0x59ddd27059d6fff4, 0x5930e5f1590c40dd, 0x58ed3c1a58c57eda, 0x58b81cd758b3a118, 0x5822f7fa57da1c1e, 0x57cdc53157bd493f, 0x57b73b1f57af8a10, 0x579266815774f595, 0x576f39455738be51, 0x56fc32ae56e77ca1, 0x56e3cbc756c541f3, 0x56bc589556a47725, 0x569968945680b9d3, 0x5678ed51564f9169, 0x562fbf725611bb3d, 0x55ea9ed355b03b46, 0x55a6628d55872214, 0x557ceb64553b8ea2, 0x5528d2b454ffe382, 0x54ff906154c5bf49, 0x54a5ac4a548301cb, 0x5442c2f553e9bb53], fw [0x63ed246c63dd6e55, 0x63d8927063b0fe98, 0x638e31a3638a9d3f, 0x636e7ded63334a8e, 0x633149396313a6a9, 0x62b2241062a379bd, 0x629c489462144289, 0x62078eeb61f36ed8, 0x61e6a02761d548db, 0x61b5672861aa6307, 0x617a6484616f9cfb, 0x61651730614e7bd4, 0x6129b829612722c5, 0x6118c70c60fc88a8, 0x6091999c6051f05a, 0x6036d234601b2d78, 0x5ffc777e5ffbc2d7, 0x5ff9640f5fe4b15b, 0x5fe387125fc88775, 0x5f96d1c45f8da039, 0x5f81bfbb5f56b83b, 0x5f40b1115eafb332, 0x5ea536925e8cbfb0, 0x5e7f4caa5e7dd663, 0x5e42cf3d5e3b32ad, 0x5df8e3425de77918, 0x5de3e6305dd81b0c, 0x5dc3df4b5d9a0ea7, 0x5d94a3cc5d7c2686, 0x5d785f1b5d3d6dac, 0x5d2f74545cb37939, 0x5c6a40365c03520d], fw [0x6a988f8e6a941631, 0x6a8cea146a8355b8, 0x6a8259c56a778aa6, 0x6a4b8ad16a171a91, 0x69fa889569edc9a0, 0x69bfcebd6969414b, 0x6955c29b692bf932, 0x69237c0e68fd5d2f, 0x68f301f268d64b6f, 0x68b47b276894ecaa, 0x6885a7ef6843d027, 0x68341aec68200dce, 0x681ed6c1680fad0b, 0x6807e8d667c4049a, 0x67bd930867b14098, 0x67a1baa16797d11e, 0x678d8c0b6771475a, 0x6752f74766eee8f4, 0x66c45d3566bb245c, 0x66ba682566b4bf5d, 0x66af55fd669132a8, 0x667b03be66566156, 0x664bb382660b0c25, 0x660aa8a865c7879d, 0x655a9dbf655694f8, 0x650b431864f09d25, 0x64efaa3264e62f74, 0x64dad1c464d0d4d8, 0x64cd23cc649faa82, 0x648defbc647ea1dd, 0x6445cbff6435fcf9, 0x6426f0fc64250a36], fw [0x73d5220b73c09174, 0x73b8ebfe73aa12fc, 0x73a80ad9731273c9, 0x730d7d8172d9357c, 0x72ca133772b66ad7, 0x726abcd37260a8a9, 0x723819be7226d036, 0x72099d9271ff2a8d, 0x71fcea5a71ec50df, 0x71e6260271c85883, 0x7190b95d7171d459, 0x715706d271566d1b, 0x711557af70e97280, 0x70b40c9b7054b6a7, 0x704135256ffef479, 0x6ffe32546fa36106, 0x6f98400f6f6009c5, 0x6f1e6b2d6edaf6cd, 0x6ed548316ea89d7b, 0x6e93ca8b6e92ae25, 0x6e91a5c66e8256f6, 0x6e7f6f2d6e6fe936, 0x6e05c57f6ddf80f5, 0x6dd11aa36db6c0a6, 0x6d9b9dca6d4e7fa0, 0x6d2861bf6cd93ed6, 0x6c61a91a6c41e83d, 0x6c3236636c2ab081, 0x6bce42f86bc0edd8, 0x6ba731386b9f036d, 0x6b5e85716b56d900, 0x6b271ebd6b1aadff], fw [0x78b7371f788da44c, 0x78884ce17872c812, 0x786b6cef7856288a, 0x785248af7846e62f, 0x7840583c783f4a5d, 0x7838ec6f7823687c, 0x781545bf78046a96, 0x77cf245877ca02e2, 0x77bf839177b0e1d4, 0x77ad51f977a114d1, 0x778d7b437785ab1e, 0x7784122c778321af, 0x7780daac775fd5c4, 0x76e189e176bd85d8, 0x767e7a8b767cad13, 0x764394977635a972, 0x7606a30176033628, 0x75f9a68075cbe5ef, 0x75aca0e775a0100d, 0x75917a6c758ac49e, 0x758542c1756f7273, 0x75187d7474f579e8, 0x74f32fed74e7ad67, 0x74e2a7e874dffc0b, 0x74bcb49974b9fb15, 0x74aa751e74a83574, 0x748a05bf74612d62, 0x745efa0f742752e4, 0x742739cc74150a6e, 0x740c544474078346, 0x74031a1373ec99aa, 0x73eb60b473e3f734], fw [0x8231d4ae8213dad2, 0x81f937108192c03c, 0x817cfa6b817258af, 0x815a18768151907c, 0x8129fdea81291f7a, 0x811a77f380fb3047, 0x803bc299800f903b, 0x7ff897b77fe407ee, 0x7fbb078f7f789ce5, 0x7f2fb0177f20e8b6, 0x7ee535787ec849ba, 0x7ebd3c657eb5d7d9, 0x7e8b156c7e791995, 0x7e57e24e7e49922a, 0x7e23eedc7df00387, 0x7dc096767d7da5b8, 0x7d6470777d3d01c5, 0x7cf0ef1e7ce73f97, 0x7cad67247c94c640, 0x7c896a747c67d2e7, 0x7c18fabf7c14ee74, 0x7baa094a7b19ac75, 0x7b13725a7ada3a9b, 0x7ad9538c7aca7221, 0x7ac7cc137aa9b280, 0x7a7e37c279de22c8, 0x79c3d75b79c39356, 0x79b747f179b00775, 0x796e290b79698c3d, 0x794ee3bc791e0982, 0x79138f8f7903df19, 0x78feca2278c04851], fw [0x89f2463989e5a71c, 0x89db36d989c5f34a, 0x89ba6cbb89476a43, 0x8940fb25891f4814, 0x891a768389085eb9, 0x88d0291888a99624, 0x882d5ad5880e34db, 0x8800bbb587a8eb5b, 0x8742019d87301c96, 0x871a6e998712c6d7, 0x86fdab3586f9f4ba, 0x86e0cc008688d8d2, 0x867952db8674650e, 0x8651d75b8635b359, 0x8630410d862e96dd, 0x86296247860a7393, 0x8603d52f85ec5298, 0x85e93e0785e602d1, 0x85da6d2f85b4a0d3, 0x85accf9b85929c22, 0x855988f38544ebc1, 0x853f49ba850bba5a, 0x84d9308e84d23bcb, 0x8496e03584936b51, 0x846d2374845eb035, 0x845a8560844988d0, 0x843b2e578435e813, 0x841c8cbf8418516f, 0x83a86d128380f192, 0x830eb0fb82d9d0c5, 0x82ce7fed82c1b659, 0x827805e4823adf04], fw [0x920b1d48920a1437, 0x91fb61bb91faa0de, 0x91a9db34917d27e8, 0x9158d8bd9142d07e, 0x912b9ae5910fff50, 0x90dd44f79090b830, 0x90850c049068c753, 0x8f9e77d48f5a6dc6, 0x8f55d4fa8f4c7ec4, 0x8f35d8cd8f1e74cc, 0x8f0e09178ec9e6b5, 0x8ea6452b8e921469, 0x8e6e28198e525b29, 0x8e3827b08e307fee, 0x8e2357d48e09fe9e, 0x8e0713238e02c311, 0x8de56c628dd594c2, 0x8dbf31008dbdee96, 0x8da618018d9b15e2, 0x8d6b331c8d5516db, 0x8d2e15c58d0283b7, 0x8ccd920b8cc7f77e, 0x8ca5af9a8c96d913, 0x8c8fb8498c6713c1, 0x8c38632a8be8e428, 0x8bbeae998bb12468, 0x8bb094d88ba28904, 0x8ba10ee18b69894b, 0x8b6741e78b31dd48, 0x8b188c0c8b097eec, 0x8aa75f528a477f65, 0x8a402dc48a2e8c81], fw [0x9999652299850bcc, 0x995ff2ca995b1d0f, 0x994a7a8b9941f7b7, 0x991bd4bb98d77b18, 0x98d3699f98a13d95, 0x989e6b6f98671058, 0x9865f34a9812bcf5, 0x97f1ca0a97e3f434, 0x97c8800997c3445a, 0x978b92a49749d864, 0x9747d35f97097312, 0x96f56ae696ededb9, 0x96dfee9d96dc02d0, 0x96c7aee496ba208b, 0x96b66423968a75cd, 0x9665898b96516a5d, 0x964e92f7963936bb, 0x962dd1f695edf712, 0x95e3e6ec95c7a23b, 0x957e154f95611a4c, 0x952809d894ee1c36, 0x9496cebe9465c0bd, 0x94650abd944e64b4, 0x9429be86941d07f0, 0x93f6c91b93e3bba5, 0x93d41f1893ce0131, 0x93b06a449399958b, 0x9384ccd893619df9, 0x92dc67b092d30937, 0x92ca0e0492c7c6c3, 0x92c58342926752b5, 0x92273803921564f9], fw [0xa0a708baa0957910, 0xa0930d6fa090e038, 0xa009fcab9feea7db, 0x9fe7143e9fe6df51, 0x9fd1c71c9f9a4bfa, 0x9f8a4d659f84c96f, 0x9f2971b19f20f217, 0x9f0a677c9eec37ef, 0x9eea7d1b9ecc294a, 0x9e9076fd9e8fb6fd, 0x9e8e4e049e7aafa3, 0x9e5fceab9e3add9c, 0x9e33c4e09e1a7b5d, 0x9e07f7a99e070b13, 0x9dd8ea1c9d927dca, 0x9d77a49c9d614915, 0x9d38aec79d34fc5c, 0x9d3258519d024c67, 0x9cddf3b09cbbaacd, 0x9cb669209cb1a335, 0x9ca528049c965c3c, 0x9c74d92c9c41b033, 0x9c03bed69bec0e4a, 0x9bb428c69ba2c373, 0x9b82c3d49b62c61a, 0x9b5673379b115cba, 0x9b0ba2f29afedb32, 0x9aef5e419ae42cf2, 0x9a8a21dd9a883956, 0x9a234db599cb07df, 0x99ca620299c650af, 0x99ab8c9499a16b87], fw [0xa7111449a706480d, 0xa6f94707a6f0abfc, 0xa6d6dbefa6acc707, 0xa69005f6a660125a, 0xa65f7feea6438028, 0xa62b127ba610807a, 0xa5f453f8a5e8ebf9, 0xa5ad7014a5a34f4a, 0xa59ebdb6a5857f60, 0xa554e389a54f5b76, 0xa50ed044a4fee80c, 0xa4d7146aa4be7b94, 0xa4b75986a473caca, 0xa46ff7e3a46d7705, 0xa424ca1da420057e, 0xa40a6b4ba3f6492c, 0xa3d91f7ea3d15b12, 0xa3b503f6a3a26ba9, 0xa3a1f340a3a15fcc, 0xa38f2c91a37762ec, 0xa3760ea6a34362ca, 0xa34235a5a337c026, 0xa2d2e998a2a1dffe, 0xa2833a0ea2264220, 0xa20e8d25a1f4ac62, 0xa1dcdc73a16b39d2, 0xa16615d4a15cdf6a, 0xa1519cf4a14dec1f, 0xa13fab9ca135f24a, 0xa135b09da12abb17, 0xa11448b1a10c9be6, 0xa0d0ade3a0b6d0b6], fw [0xacbefe74aca9eb2c, 0xaca24c9dac8b01f6, 0xac86009bac74501d, 0xac5d04a1ac4cc530, 0xac402a23abeb4996, 0xabea3d81abe29cce, 0xabda3c79abd4830d, 0xab6bcb35ab680794, 0xab5a9e6dab4da36e, 0xab4a6469ab4819c9, 0xab2d6d21ab285429, 0xab1c0ffeaae41dcd, 0xaabba304aaafe9c9, 0xaa8b89e1aa6ddf7f, 0xaa6d6903aa570657, 0xaa4b668eaa330154, 0xaa16346eaa03e71b, 0xaa000d6fa9e7901a, 0xa9d72dd6a9d523b9, 0xa96b048ea95980b7, 0xa9466534a930d5b0, 0xa9126579a9003ab4, 0xa8c7a077a8a2fa32, 0xa8984dcda8926359, 0xa8802c98a8743513, 0xa8576e60a84a267e, 0xa83201c8a82d496a, 0xa82a54fda825c952, 0xa824a9eaa81fb475, 0xa7cfcdd5a7aa008e, 0xa7589047a73e5cce, 0xa736b50ca7330152], fw [0xb3ce2001b3c005b4, 0xb3b2ac96b3a9c5f0, 0xb3a301b3b3920934, 0xb370a5a6b36a7e47, 0xb3612e92b3581617, 0xb32896acb2fb446e, 0xb2d2fd0fb29b47d0, 0xb28b40eab27b9cf5, 0xb25f8c6bb24f92d9, 0xb2430ebdb21806f0, 0xb1e0034eb1d6cce3, 0xb1c2bffeb1b99edd, 0xb185e582b174efb9, 0xb16f2a37b12e7e69, 0xb121a1a4b0e449a9, 0xb0a7f2edb08dfafc, 0xb087304eb0852adf, 0xb04d1a33b04297a0, 0xafe1d438af7ead10, 0xaf0433b3af028d75, 0xaef20f9eaeccca39, 0xaeb40194aea85a21, 0xae770380ae68e022, 0xae3cb0feae2852c4, 0xae27f6baae1b2116, 0xae0e79a4ae011f12, 0xadef316badd78a75, 0xadc9bbc4adc79859, 0xadae1e0bada3ece2, 0xad9c6986ad6ef6e5, 0xad4958c1ad365440, 0xad336782ad30a865], fw [0xbc10ef2fbbd59123, 0xbbcfb522bbb51557, 0xbbb301adbbb1afe5, 0xbb792a86bb771e3c, 0xbb6dd7f8bb6a5508, 0xbab8b1f8ba764b6f, 0xba46dd16b9e4afab, 0xb9b683d0b98cb8f2, 0xb957b058b91f2ce6, 0xb9064995b8df6929, 0xb8d2b090b89a40e8, 0xb876d769b85052b2, 0xb84d4b47b83450e1, 0xb825b5a3b8230074, 0xb7da77ddb7d5748a, 0xb7a18643b7980aec, 0xb78da2f3b76f3e97, 0xb73e3150b725a23f, 0xb6b44b60b6996714, 0xb68d5951b64abb5f, 0xb60b7a20b6032c7d, 0xb5f0b945b5ee4b2f, 0xb5b94d1bb5afeb95, 0xb56c2d99b5636b18, 0xb538da2db533ab8a, 0xb52f89b2b5234ebc, 0xb4cb2b92b4bcbd2a, 0xb48a84a6b488f8f2, 0xb46b6b42b4665142, 0xb465a65bb4280f92, 0xb425b067b4213527, 0xb414475bb3f08872], fw [0xc3a6b2f8c360875e, 0xc358b17ec3082453, 0xc2d8d4a6c2bfe57d, 0xc2b0bafdc2ae672b, 0xc2a725c8c2799246, 0xc26fa020c2666260, 0xc25feb71c24fedb0, 0xc232aea4c22a79f9, 0xc2245d3cc2189a97, 0xc1b108b9c19ec0e3, 0xc1978524c1939287, 0xc17a49eec17835b6, 0xc161fa97c13836e6, 0xc122fb0ac0fb5a29, 0xc0f59590c0ed1128, 0xc0e6b684c0e4eea5, 0xc0a76d2ac092110e, 0xc03cb015c02f9ea8, 0xbfe4bc99bfd98b2d, 0xbf949273bf4ea99b, 0xbf4128cebf2f7a2e, 0xbf1c36fbbef7818a, 0xbeb3a532be9f60f3, 0xbe811ef6be7746f4, 0xbe4dfd88be26997a, 0xbe23d2e1bde970b1, 0xbd93e6bbbd6159e1, 0xbd263a9cbd17ce2f, 0xbd0233e3bccb9f11, 0xbc5d342bbc5d27ae, 0xbc269bc1bc1c5f12, 0xbc16f7fdbc11637c], fw [0xcb5ae2d6cb55c4cd, 0xcb1289c3caec9a9f, 0xca9dd745ca9a4d22, 0xca29bf7aca0ca7dc, 0xca0ac444c9f91e54, 0xc9f7adb4c9ea4b40, 0xc98d5937c9710e55, 0xc92480aac8ecf072, 0xc8e2f557c8e23ba3, 0xc872a83cc8651563, 0xc84a0c82c836fa10, 0xc81bb4d6c81803ca, 0xc7fbc182c7f50fbf, 0xc7af6e95c7a49b77, 0xc79f88c3c79055b4, 0xc78736f6c75e86f7, 0xc756f07fc753a94f, 0xc75235ffc710d696, 0xc6e9d145c6d19f69, 0xc6b41ccac6a32483, 0xc68fa636c67cab1a, 0xc611583bc5ce7962, 0xc5bfbb1fc5b8c6db, 0xc5b6bde0c5b1972a, 0xc5abe9ecc5a479df, 0xc5953531c589041f, 0xc584c865c5526ee9, 0xc54a4188c51d48ec, 0xc4ffba9ec4f54305, 0xc4d8fda3c4d2cc71, 0xc49a436cc46f33ae, 0xc4284993c403fabf], fw [0xd2df1013d2a9c085, 0xd29f08fed276e48f, 0xd225d6cbd2250ee3, 0xd217567ed20dcde4, 0xd1dde418d1a856d4, 0xd1a45c34d1955b67, 0xd157a95dd12a60f3, 0xd11094b1d0a50dd2, 0xd09b7149d07d5be3, 0xd06d65c7d065b0b1, 0xd05c68eed03f163b, 0xd0353c67d00d71cb, 0xcfe29032cf62873d, 0xceaa963cce7c400e, 0xce6afbdece43799d, 0xce3f0f4bce2e8fad, 0xce2984c0ce1b8290, 0xce0bf6bdcdf126fc, 0xcde36f8ccdc26aa4, 0xcdc0dd9acda4647d, 0xcd6ca7b8cd6167d0, 0xcd412641cd24d613, 0xccfd661accee4bd0, 0xcce611deccd67ff2, 0xccc63ad2cca62977, 0xcca2817ccca00e07, 0xcc983e52cc7c5edd, 0xcc7b1f7bcc70b365, 0xcc6d461ccc66d887, 0xcc0947aecbe5273f, 0xcbb3216ccbab5a45, 0xcba6ac75cb8f72cc], fw [0xd9867273d941ac42, 0xd916c5edd9046e8c, 0xd8f192ccd8d8da86, 0xd8c123e9d877bdea, 0xd83deafbd8075cb8, 0xd7f5551cd7f4aeed, 0xd7cd9d2dd7a35e4f, 0xd78b3fedd760601b, 0xd75f91aad744f5b9, 0xd743dbb7d738c722, 0xd7320617d72406fb, 0xd722b364d717f799, 0xd708e2bed6be5b07, 0xd677a001d6751c28, 0xd64071b1d6404460, 0xd5e63ab2d5d33461, 0xd560e481d55af35a, 0xd547ca58d5393ba7, 0xd5246f53d52151f1, 0xd501b48dd4feabeb, 0xd4fd568bd4f89270, 0xd49ea0ded49d2a97, 0xd484fd34d47541fd, 0xd472cdc3d45721f9, 0xd448acf7d408087d, 0xd404c2aed3e3337f, 0xd3c9d6c6d3c82696, 0xd3c6742ed3b3133b, 0xd39f96a5d39cf7fd, 0xd389a300d364f638, 0xd35001e4d349d477, 0xd30ffc04d2f4c487], fw [0xe0aebf4ce099699e, 0xe08e7ed5e07d5c21, 0xe04dbed9e005d195, 0xdfec1499dfdf22f1, 0xdfd44a72dfc99289, 0xdfa72245df89f5fe, 0xdf32bdf8df1d6c62, 0xdf12a1addec9601c, 0xdeb6c3bdde9868ba, 0xde9474c6de47d281, 0xde108aa0ddda68ba, 0xddc440d8ddc10ed5, 0xddb79c63dd72e475, 0xdd709a15dd65a701, 0xdd5dd13bdd4d469e, 0xdd41fa44dd26df8e, 0xdd03c861dcbf3b03, 0xdcb46c3bdcb2fbf3, 0xdc97680edc83df66, 0xdc662f93dc550f8d, 0xdc4e61fedc3026a8, 0xdc293fcddbe0ea68, 0xdbd6a92cdbb39def, 0xdba095bedb7c0e0a, 0xdb6b8474db607fe5, 0xdb3a8eb6dafc1d0b, 0xdae0fbb7dac28a1b, 0xdab25f3ada96552b, 0xda63f3deda55512d, 0xda54f2d6d9e38672, 0xd9c9c9ddd9ae3fc2, 0xd9a73c63d992d590], fw [0xe5eb4978e5dcb510, 0xe5cd23c1e5b202c4, 0xe5a8b69ae598d937, 0xe5941941e58b7e22, 0xe57c971fe5552c2f, 0xe5300fbde51f36db, 0xe5086f28e502fcdc, 0xe5003725e4dda314, 0xe48f3d6ae47f8b6a, 0xe47c947fe466c431, 0xe46557f1e444fcb9, 0xe4159ea5e4009889, 0xe3b7abbbe3ab8b45, 0xe3a12435e390aaa5, 0xe381bdd2e3715dd0, 0xe36c1b15e36b2236, 0xe35feb1fe34bc6b9, 0xe331083fe30c505e, 0xe2bcac23e2a6baf8, 0xe2a148ace29a7852, 0xe2938e55e26580eb, 0xe21dd73ae21329b8, 0xe203a3c1e1fdf709, 0xe1f261f2e1ed972c, 0xe1d73218e1c6856c, 0xe1c30cdde195b552, 0xe1947228e16d4852, 0xe160a387e1445547, 0xe13072bee11e80f8, 0xe0ed0dcce0e9d7d5, 0xe0e92fe3e0e6c5f2, 0xe0b55a42e0afe261], fw [0xed7291dced4c0d3a, 0xed40e3e8ed03d867, 0xecc8df88ecbfd643, 0xecbde9adeca11cff, 0xec9a5036ec64452b, 0xec41b5b5ec3fcb92, 0xec1b0916ebfe21b6, 0xebf71605ebcdc73d, 0xebbfa39eeb7190c1, 0xeb6c6c87eb61b34d, 0xeb1e51a0eb088d2f, 0xeb04ff77eac9c952, 0xeaafe6fcea674a10, 0xea63ec7eea61d7c4, 0xea4de041ea46a718, 0xea309611ea1b53a0, 0xe9de6652e9c432d9, 0xe9a8e88be9a3c76b, 0xe989d776e9845353, 0xe93d5aabe930e2cf, 0xe928b403e91d4bbe, 0xe8c74806e845c230, 0xe828f1c6e813e633, 0xe813b6f4e7ed3252, 0xe7e46829e7cbe271, 0xe7a5655ee782752c, 0xe7128e15e6f39f61, 0xe6f34d10e6e52121, 0xe6e0f0aae6d334ab, 0xe6c712b8e6b35ab0, 0xe6a7ecbde6a42ab8, 0xe6188074e602d865], fw [0xf340da8ef335d9d0, 0xf312897bf2d8228b, 0xf29fbed0f293ab37, 0xf2847d9cf27a4e3a, 0xf2784350f273c940, 0xf266cda1f2667c80, 0xf26653b6f24fb194, 0xf22445ecf214c6b3, 0xf2114f09f1f0ae9f, 0xf1ee5c3ef1cec5df, 0xf1b90817f18bd2ad, 0xf16e37d2f1678798, 0xf15dd8fff1558cb5, 0xf151f321f12f5e1f, 0xf0b2424af09b653d, 0xf0896f53f06b3f16, 0xf0340f03f01d4329, 0xf015a181eff08f98, 0xefe56164efa9620c, 0xef956dedef8f0616, 0xef8993caef82bc3b, 0xef68581cef63378b, 0xef4fe675ef4dcc09, 0xef43e0eaef062258, 0xeeebeedfeedc6660, 0xeed102b2eeb1e36b, 0xee9d5209ee8cf336, 0xee810d58ee80c95c, 0xee757cbeee5fac70, 0xee5d907dee545eea, 0xee3f70c5ee1bd812, 0xee1ba2d3ee184d25], fw [0xfa8290f0fa7e0469, 0xfa78ff48fa771e28, 0xfa72a03bfa5e93a5, 0xfa292f06fa050089, 0xf9ed3509f9e8f620, 0xf9d0d150f9c61464, 0xf99bf3b4f9980751, 0xf95cddacf94c9049, 0xf92a00d3f9194bc0, 0xf9073c84f8fad4b4, 0xf8a07f5bf88f0b33, 0xf83eb69df83e229d, 0xf7fce7cbf7d1bb51, 0xf7cffb61f7c77ad6, 0xf7c3d299f7b21470, 0xf79ce334f77cbde9, 0xf739cc27f6fb297c, 0xf6f88342f6f64b8d, 0xf6e3d016f6dd7f72, 0xf6c71b23f69fb4d7, 0xf696a639f68d7a4f, 0xf68abbf8f6295d9b, 0xf5f9f8f4f5f2a11e, 0xf5d810c7f5b045f7, 0xf51c96d5f5099073, 0xf4961c00f48f5e0a, 0xf469de6ef4654d85, 0xf45f3c4ef445587d, 0xf3f04430f3edde4e, 0xf3d72ff6f3be5534, 0xf3af67baf3a7c21a, 0xf39c2e75f388882c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffed34e2, 0xffe6f3a3ffbc21a9, 0xff8809eeff05e94a, 0xfef93f85fee241e9, 0xfed9c8e0fed8f9bd, 0xfebbb894fe8e461e, 0xfe7e93d3fe6ab1d8, 0xfe57853efe31893d, 0xfe312cb7fe0f1d39, 0xfdfc22c3fddc42c2, 0xfdcde709fd8e1580, 0xfd7fba86fd770532, 0xfd6b622ffd61411b, 0xfd39c2cdfd2c9fb4, 0xfd1948eefd16e0d8, 0xfcdd4991fcdab378, 0xfcc17891fc98a70f, 0xfc83ff4ffc725033, 0xfc7182dffc712b8f, 0xfc5b105bfc43fa65, 0xfc0be539fbf5d10e, 0xfbc4e3c9fbb1f056, 0xfb716524fb51f574, 0xfadc5ad2fad65faa, 0xfaa7c00dfa94b862]]
def HTl7 : List ℕ := [fw [0xa6cd5970a5bde27, 0xa021226099b18c0, 0x98ce768097a59a8, 0x967cb9008dfdf91, 0x8a93e3408a8fd21, 0x7eb178007c8a890, 0x7a8efa907a05df6, 0x75f5406074b6567, 0x7008a8106f66b56, 0x6f270c006bde071, 0x69dabe5066c78a8, 0x64b5ad4063f53e1, 0x5f7f9dc05e424e2, 0x53422210529bb07, 0x4d809e0048a8b9f, 0x48800ad044fbe29, 0x42fa4b803f9caf5, 0x3dbe0fa03d89ce9, 0x3b8238b037a750b, 0x36c8b7a03572f3e, 0x34854b40342979d, 0x32f0cef031554a6, 0x2f9ef6c02d9906a, 0x283ec3f02767dfa, 0x2633c58025c4a81, 0x254a2bf023717f2, 0x223a96102124f8a, 0x1dd09cf01cff75a, 0x1cab4ba01aaaeae, 0x198a264017ea4e3, 0x12da90600c8c4e9, 0x9793040071b1d4], fw [0x1748ea891721df9e, 0x170bfafa1700ad1c, 0x16f4a5f315b203ff, 0x15adc75415918952, 0x1573428615682a92, 0x156555d61530beb7, 0x15212cff150ddcc2, 0x14f5304814cb5055, 0x1488a9141446850e, 0x13a8ec401377e705, 0x1364c8c8133d208c, 0x12f8659012df8aad, 0x12699c251231d93c, 0x1217aa3c120619f9, 0x1197af8310ef5395, 0x1069cd4c0ff0e21b, 0xfa6e6a50f60ed0e, 0xf1cc0270eb2e797, 0xe8595590dd4c939, 0xdaf8a350da92e9d, 0xd998aa80d28f75f, 0xd27f52e0cfbad96, 0xcf480360cd7885f, 0xcd600dc0cd2fe54, 0xcc9387b0c8d17ea, 0xc7554be0c15ec75, 0xc12807a0c07a871, 0xbb91bc00b9be1c0, 0xb6228840b45e3d3, 0xb37d6780b227012, 0xb0af2640ae62d68, 0xad848d40a714a24], fw [0x2247bc24221909d5, 0x21f627e021a0573b, 0x21909cee2160a5fc, 0x2104e33920c3b889, 0x1fc81a201fb54bad, 0x1f82afd61f51e743, 0x1ed6c0291e9cd3df, 0x1e8b62ca1e408c56, 0x1e268dc91e1c5296, 0x1dddc23c1dd0f93e, 0x1dcb1b711dbd89b1, 0x1db4cae41db4c7f2, 0x1d5b3d211d467dda, 0x1d36884a1d1a9df1, 0x1cf68ce31cf14dcf, 0x1cce6bda1c562499, 0x1c4e77ce1c443d2a, 0x1c11f7fd1c01cb14, 0x1ba20e201b9b6610, 0x1afa84ce1af312b2, 0x1ae411301ae33b46, 0x1ab1342f1a65a281, 0x1a33f87a1a2a2b3d, 0x1a1af3ed19f3c67a, 0x19d192e519a016e4, 0x19853ed0197d9205, 0x1960e9e3195cfbf0, 0x192f1bdb18475f70, 0x1844284f18202196, 0x17c61611179272e7, 0x176f90f217633a76, 0x175995421753d03c], fw [0x31c2e65b31ad8a1f, 0x3121f34230b787bb, 0x2f6cc0462f5427b1, 0x2f3007422eda52cf, 0x2e67137d2dbf5d66, 0x2d6c1a482d44cc03, 0x2c640b732c4eaf37, 0x2be2f8d22bbd883f, 0x2b8a25a72b6b4aa4, 0x2b648b082a58b811, 0x2a0486932a025743, 0x29ecfb0729e3573b, 0x29c78b1d295cfcfe, 0x294faefa29019de3, 0x28cfa86828c144fb, 0x28a6d844287062c9, 0x27ecc06327e42885, 0x27d6aa7b27cbbf6f, 0x27b62c05278ea118, 0x2785516327826fbd, 0x277dbf2a27732996, 0x27290b03268c1735, 0x268923af26886202, 0x2645a5a6263d2569, 0x25836f3f2551b9b6, 0x251342bc24f36d0d, 0x24e5463c24bdbb4f, 0x24b48cf524aa6bdc, 0x247562f824713d04, 0x240b9c352409e105, 0x24062e5623e3ad79, 0x233ce8ad22557648], fw [0x3d1c73853d065e74, 0x3cd1a50d3cbd5e19, 0x3c95fd803c8626d3, 0x3c65b2053c47cfc8, 0x3c2b241a3c23ba89, 0x3bd8a2db3bb6d938, 0x3b7e500f3b7540ae, 0x3b717a903b4bdcee, 0x3b45b45c3aecafe7, 0x3ae0963f3aded599, 0x3a4e3e003a205afc, 0x39e6d38e39ddb30f, 0x39c28004393ea447, 0x38e86214387eb362, 0x38498bee383c825f, 0x37cfdd3737b845a5, 0x37aa2ee137851f5e, 0x375854b3374fa2b1, 0x3711543136f16c68, 0x36eaa26136d54625, 0x36cc49323686ade4, 0x361f752735ff9419, 0x35e24c6c35bb4cc0, 0x358d930035830de6, 0x354b03e3354a1f27, 0x35445b8734cceb33, 0x34a3fdc8346a9502, 0x340772a133ef509e, 0x33ec395133d5256d, 0x33c83be633bdc0f7, 0x333f5dfe331469be, 0x330318be322c87a2], fw [0x472d778246ec0438, 0x46e8523046cba1ba, 0x468f7332468c78af, 0x45f19afb45ec28af, 0x45d4fd4445b37dff, 0x45b060ee45783a7f, 0x4568b73d454e83c4, 0x4544c52d45377a60, 0x45329fa844718d26, 0x446d6a7c44609924, 0x43f3008243bb53b8, 0x4386affb43806f4d, 0x436ef902434678d9, 0x42e318d942a062df, 0x4298bb1d427d9dfb, 0x4279906d427463eb, 0x4252b27e423f17b2, 0x41e5006b41d25885, 0x4180c12a41644938, 0x4152e020410d999f, 0x40faa2c340c6a44d, 0x40bc364340a60c15, 0x4076e4a5402b878c, 0x40195f9740086928, 0x3fcf7d163f9fef90, 0x3f8b3fd73f45ae76, 0x3f4307663f141aa2, 0x3ed9c6123e473cfc, 0x3e46fd0e3e29bcfa, 0x3df5be843ddf4975, 0x3db7ab673db17c08, 0x3d89f11b3d7a031a], fw [0x51c728615194bce6, 0x516a404b51151049, 0x50ce2a7450c8674d, 0x509bf45e508bc3eb, 0x4fedefcc4feaff03, 0x4fb6f7f74fb5aa72, 0x4faf252e4f8c95b8, 0x4f6574314f654b73, 0x4f5b3e1a4f34a562, 0x4ec3d71d4e9e5813, 0x4e8d20704e6c7644, 0x4e4fdf7a4e2a0fbb, 0x4e14a9554ded46fb, 0x4deaed064da6571e, 0x4d72f0854d098185, 0x4ce538d94cd7374f, 0x4cd2f1324c5a04d3, 0x4c2776fe4b8938d6, 0x4b5cab174b55a99d, 0x4b2beede4af3331f, 0x4a9ff6854a81253e, 0x4a6d70f94a4abfea, 0x4a39add949fc6332, 0x49dcf80549ae4ac6, 0x49842816495d5e78, 0x493d90b84932d424, 0x49301ae648fce2c7, 0x48d65e2548b4bb46, 0x487508a447ed0807, 0x47ca1c7d479aaf02, 0x477f0eb64772eb59, 0x4744a2df4734956a], fw [0x5c4dbf4f5c18d9af, 0x5bacbaed5b8902a0, 0x5b793e505b54c162, 0x5b125ad95b00ec3a, 0x5add147e5abdd0cb, 0x5aa46d8a5a84ac2a, 0x5a841fd75a46097f, 0x5a19733b5a15ab43, 0x59e6d80b59bb3c50, 0x59aae994598f3511, 0x596816f1594e6ddf, 0x5946957159363e88, 0x590d95bd58ffff6a, 0x589c47c2588840ad, 0x587183f458361076, 0x5822f7fa57fb3744, 0x57f21b1057b7bf0b, 0x579803995796fea7, 0x57903de65787bd95, 0x576bd8c45738be51, 0x572603495680b9d3, 0x566c0ad2562db8cc, 0x562d055c55ea9ed3, 0x55cb2e91558e5c48, 0x553b8ea255326f47, 0x54de990154bf581d, 0x5493804a53ff43b6, 0x53edb55a539b7419, 0x5349c7ee5347d043, 0x533fcc7a533678f7, 0x52faeae652bf91f4, 0x52814374521dd25f], fw [0x6984989869233869, 0x690124cd68e83dce, 0x68d9a2d968b97f9c, 0x68a82e0f683a875f, 0x682840e3681a582b, 0x67fa446367f368c6, 0x67d2b97667cc8334, 0x67a1baa166f83e52, 0x66d3ce4d665a1877, 0x66309197660ea086, 0x65d8d32f655d2f88, 0x650b431864a00a29, 0x6435fcf963fe9005, 0x63d968c763c2bc38, 0x6347561e63040820, 0x6244e1d061e9c8a5, 0x619fcd1e61205031, 0x6118c70c60e75cc6, 0x60be730760afc59e, 0x6086515f60021968, 0x5ff12b6a5fe38712, 0x5fd09e595fb87792, 0x5f784e235f62edcf, 0x5f4274715f40b111, 0x5eef265c5e7b75b6, 0x5e7a8ddf5e7577a5, 0x5e4e116e5e34b3f0, 0x5ded8d3e5dc3df4b, 0x5dadfa475d86c39f, 0x5d7aa0a85d5aa07b, 0x5d5505a05cc946ea, 0x5c9a3cf75c718ea8], fw [0x73cf5b9e73a72dd1, 0x7383765c735921c3, 0x732e84d47326f676, 0x7308cf4a72e3965a, 0x72c11e4d72a8ad94, 0x727ba80f7271c6c9, 0x7225792871fdfaf0, 0x71f0a91671acf7b1, 0x71779b01715a8e16, 0x714c29f070e437ff, 0x70d69e0070b8753b, 0x70ab7de570a46808, 0x706c4a11706a6b52, 0x702979d67019f3df, 0x6fedfffd6fc96248, 0x6f6903926e82b676, 0x6e7b0eb46e6fe936, 0x6e08b7226dbc2a22, 0x6d9962476d192ce7, 0x6ccec12b6c5b4397, 0x6c41e83d6c11c30c, 0x6bfbb32e6bf41e32, 0x6bd6b7226bce42f8, 0x6bb1d0ad6ba73138, 0x6b365c8c6b1f1471, 0x6b01ea016afc84fb, 0x6aeb44596aeb3df4, 0x6ae551326aaa3404, 0x6a9cf4d46a7f399e, 0x6a778aa66a762819, 0x6a4e25766a11db38, 0x69bfcebd69a1155c], fw [0x7f78f5b37f4077ee, 0x7f2d6a277ec71a0e, 0x7eab866d7e96a5fa, 0x7e63b3d37e02080a, 0x7e01a48d7df59466, 0x7df2b5627dc843dd, 0x7da6398f7d1fdeb5, 0x7d023efd7ceaf6e2, 0x7ce240bf7ca80fea, 0x7c6aaf087c3d7fba, 0x7c2df8f07c1c416e, 0x7bf0f1ba7bcd529a, 0x7b965ec07b537655, 0x7b3f9c937b346037, 0x7b0d00bc7af10240, 0x7ad553c67a7307b9, 0x7a45f59b7a1a1119, 0x79cf9a9279cc44c0, 0x7977bce07961ebd1, 0x78b383df787b9eb5, 0x7873f6f37858bcc0, 0x7856288a7840583c, 0x77da82f776f8f1e3, 0x76e189e17677e785, 0x7606a30175f49b6d, 0x75c9463a75bbe0af, 0x75b47c2375aab8ec, 0x75a544d37587d6f7, 0x7580b70a74fb5803, 0x74b755fd748d7aed, 0x7467d2af7427f4a7, 0x742752e473e9bbd2], fw [0x8c6138498c3ed617, 0x8c2dd4c08bfa15f8, 0x8ba10ee18b963c76, 0x8b6741e78b401a9d, 0x8ae9efab8ad03161, 0x8a7c51788a66f53c, 0x89eda98b89dd21e7, 0x89a176d689918b61, 0x895cf43f89570d70, 0x88b4eb3d887c908e, 0x883d32ec87f52e39, 0x873e323b871a6e99, 0x86d66c9c86b48fde, 0x867952db86766b12, 0x8651d75b85f7feda, 0x85f7965d85c63ad9, 0x85c233a585929c22, 0x8544ebc184ff32ae, 0x84f30cd384b5a584, 0x84a15ec08494a36e, 0x846a9444846176c8, 0x8437ed6483c882d1, 0x8311a9e482de5804, 0x82c1b659827e0c82, 0x82682d95823e7513, 0x822918c981b0eeb0, 0x81a0bae9818cd3d8, 0x813ebb2181325589, 0x811a77f3810abcab, 0x807ca3d4806358bd, 0x7ff897b77fc4907a, 0x7fa83c7d7fa5ec3c], fw [0x9c1119e59ba47f50, 0x9b8028809acfff5c, 0x99f54b3499d18de2, 0x99c650af99a06578, 0x9920f9cf98e9edc8, 0x98d5947f97ff1993, 0x97e48f9c97d45644, 0x97d3d5da97b57500, 0x9781c3c29708a0f5, 0x9700a81996ededb9, 0x96dfee9d96c56d05, 0x96bf459f96387077, 0x95bfbe58958368f3, 0x9512902594e48f37, 0x94b73b1a9471270a, 0x9437bb2c9429be86, 0x940a947a93dc97fa, 0x93b50d0d93b0477f, 0x9376b99793619df9, 0x9355dc7e92b2cd10, 0x927578cd92660e42, 0x919db0ff917f59b3, 0x9141626291150567, 0x90e7a32290ad5d62, 0x90579b348ff0e719, 0x8f9e77d48eb14d8c, 0x8eab144a8e816b9a, 0x8e637c838e3827b0, 0x8e02c3118de56c62, 0x8dd615c78d99b82f, 0x8d64eef28d4d3741, 0x8d37db058c6b8f5c], fw [0xa814a937a7cfcdd5, 0xa7b846b2a73e5cce, 0xa719c45da6d1f996, 0xa6ca51d4a6bfc3d6, 0xa660125aa648fa10, 0xa6175eaea5975188, 0xa5622f01a528a02e, 0xa4bef363a4b32c1b, 0xa4664a7ca45e0fa6, 0xa44af64ea40113cd, 0xa3b5aa7ea3a790bd, 0xa3082880a3007ad1, 0xa2709e83a2596bca, 0xa216f4f4a1e9421e, 0xa1e0a19da1c1c69e, 0xa1731eaea16b76ec, 0xa1028b65a0d91417, 0xa0d7b3bda063bd91, 0x9ff7b79a9f92afc6, 0x9f868ccf9f7c5132, 0x9f20f0759f116a7e, 0x9f09c2bc9eec1b66, 0x9ea238e59e7fd4b7, 0x9e31a59c9e037cb9, 0x9dfd50859df3257d, 0x9df212a59deb36e3, 0x9dd580399dbfaf1a, 0x9dadf54c9d991dfe, 0x9cc937b09cc1c9fd, 0x9ca7e09c9c8a6736, 0x9c55461d9c4084b5, 0x9c3b0d289c309f8c], fw [0xb190cec4b174efb9, 0xb1465ac4b0c0e867, 0xb0a023c5b09df59c, 0xb090aa4ab08b9b8a, 0xb01dd130afe8c5ef, 0xafdf6e66af99adc9, 0xaef8c19daef46f95, 0xaee67079aee60f80, 0xaed418d4aed18d3c, 0xaec6ced4aebdbad2, 0xae77fed9ae486642, 0xae3cb0feae0b6c60, 0xae004280add78a75, 0xad4ceb67ad210eb8, 0xaced1042ace002b8, 0xacc002caac5c06a2, 0xac3d30b2ac383690, 0xac1e9ebeac03330b, 0xabf9b59cabf20dda, 0xabbb93eeab763996, 0xab6225a7ab2f5652, 0xab2cc0a2ab285429, 0xaaef9c59aae58f00, 0xaac109e9aa6f3cfc, 0xaa5e4e9aaa1b038d, 0xaa03e71ba9d7e7fd, 0xa9d72dd6a9a9d136, 0xa9a8c5e7a972b254, 0xa928cfd3a8de807c, 0xa8cb0c72a8acfc67, 0xa87d7fa6a8558019, 0xa825c952a8157b7c], fw [0xbd7b6b4cbd2f0f40, 0xbd146765bcda8ba7, 0xbcd13c6bbcb9d764, 0xbc92d3e4bc4d5c77, 0xbc1fb60abc1e1996, 0xbbe86073bbc69ab3, 0xbb6dd7f8bb6cf8c6, 0xbb029f09ba8ba059, 0xb9eba847b94451c0, 0xb9122ac8b90b4496, 0xb8e86712b8bfb713, 0xb89cd51eb87206b2, 0xb8566e31b831b940, 0xb804549fb7f22649, 0xb78da2f3b75afc7c, 0xb74699b8b743fb64, 0xb719f6f7b712c746, 0xb6e5f881b6a79133, 0xb6996714b686b2e2, 0xb63a2dbfb5fff90d, 0xb5f89481b5b35790, 0xb596c500b589274a, 0xb583ca6db56c2d99, 0xb5363ff2b51f789e, 0xb4f9484cb41c95ba, 0xb3eb898eb3e5325a, 0xb3d0d03cb3cc3033, 0xb3581617b34df91a, 0xb320c483b30c148a, 0xb2b0542fb24f92d9, 0xb21eddb2b21a205c, 0xb1c9a766b1b75642], fw [0xc9810c70c97b7195, 0xc923b32dc8c0c1c6, 0xc8aa5d02c87927b5, 0xc873d12bc820c066, 0xc7b51399c786bc22, 0xc734647dc6fafcb2, 0xc6d3f365c6cedef1, 0xc6cd0032c6a57545, 0xc652cd64c64ee81e, 0xc64332dac6121cfb, 0xc5f38fb4c5d02f69, 0xc573d65ec5471d19, 0xc50a6b3ec4f54305, 0xc4994882c46b4c02, 0xc443c115c421a339, 0xc3b6a9dbc395b895, 0xc36efe00c3450583, 0xc33671e0c2f68b83, 0xc2f656b8c2ac45f3, 0xc209ed2ec1e1936a, 0xc1c3be82c1b6bc45, 0xc1ac375fc198f16c, 0xc1985257c10f37c5, 0xc0e4eea5c0cbd3ae, 0xc0747018c062fea8, 0xbf9f96d5bf7cb2ac, 0xbf63b9adbf4b326f, 0xbf44deaabf359e5a, 0xbef7818abec80ba3, 0xbe8c6b9bbe669436, 0xbe4f7becbe4741fa, 0xbe26997abd8e4a80], fw [0xd47c6ef4d42f17fd, 0xd4209a4ad41d86db, 0xd407eb14d4026cab, 0xd3cd4e7bd39f96a5, 0xd37459d4d364d3dd, 0xd349d477d31b047d, 0xd30ffc04d2fa6819, 0xd2f6e56ed2393c74, 0xd2392b3fd1bfc9ce, 0xd18193a0d1803db6, 0xd1539720d14fb481, 0xd14ca112d12c0c33, 0xd12a60f3d0c84f0a, 0xd093ee14d0728f80, 0xd05b8b0dd02a9038, 0xd006f157cf2570f4, 0xcea6e8face96a887, 0xce880faace82b157, 0xce0258b5cde36f8c, 0xcdd2ac13cdc26aa4, 0xcdaf921acda39971, 0xcd914f9fcd7bf363, 0xcd5d4f9ccd36f410, 0xcce4defccc5d4d27, 0xcc59d79acc50b6d9, 0xcc4f6f31cc2bdb1a, 0xcc04502dcb935c11, 0xcb68e066cb3c76d4, 0xcb0fcab2cafed2c4, 0xcaec9a9fca2d3b0e, 0xca0ca7dcca0a0049, 0xc9d6ff33c9d4663c], fw [0xe21329b8e203a3c1, 0xe1dae818e1cbb0c8, 0xe1947228e153950d, 0xe14ce808e14c848b, 0xe146a3c3e10a9228, 0xe0ffc8c2e0fbd498, 0xe0f69e09e0e3ec57, 0xe0653248e01176f0, 0xdfeaefc3dfdd787a, 0xdfbec099df5327cd, 0xdf363f1ddf32bdf8, 0xded7d56bde9a2068, 0xde7b9ec2ddc57547, 0xddafc2c0dd7bc44a, 0xdd4d2314dd26ab88, 0xdd1724bedcfc60a3, 0xdcc85035dcb46c3b, 0xdc48412fdbf5a350, 0xdb1417badad8e229, 0xdaa9226bda6770cd, 0xda669c05da463ef5, 0xda15a640d9e29617, 0xd9333b25d8cdf153, 0xd8b2d5f9d876935b, 0xd821bb50d81a8a27, 0xd807fc60d7f98d5e, 0xd7f5551cd74cb953, 0xd7355332d7349bd0, 0xd711a9e9d6fe0366, 0xd6ddc73bd6913fd9, 0xd5e953dcd561c8a5, 0xd547ca58d540d626], fw [0xef358984ef183132, 0xeeebeedfee9af2e9, 0xee7810f4ee545eea, 0xee1a1866edd30d8d, 0xed2a6a5bed2801e5, 0xec61ee69ec1b0916, 0xebe81987ebd3d057, 0xeb826b86eb708884, 0xeb57d410eb29a75e, 0xeb20b758eb167de0, 0xeb15ad73ea980dde, 0xea6c7dcaea640f68, 0xea571c1cea309611, 0xe9cd9576e9cd85d2, 0xe9c432d9e9535ecf, 0xe91162d7e8e73c3b, 0xe8c51ef3e87432a5, 0xe818aab3e7a5655e, 0xe77c0707e7541026, 0xe74ee723e6f34d10, 0xe6abc16ce68f1dbb, 0xe65c89e2e65aaf80, 0xe6444bafe619d6e2, 0xe6127e75e5fd0a84, 0xe58d66b4e58d1e18, 0xe57051d8e53c5362, 0xe4a20aaae47f28b5, 0xe46736b0e46557f1, 0xe42181f2e41c66f1, 0xe41103ece3db7e56, 0xe3c783d2e3b7abbb, 0xe2272b1de2137266], fw [0xfe9ee8a2fe59489e, 0xfe36a70efe209ec2, 0xfdd262defd739304, 0xfd1c252ffd04616b, 0xfcc4ce74fcba7eea, 0xfcadb648fca021e3, 0xfc6bd9cdfc05ecfb, 0xfbf7946efbbe2d97, 0xfbb1f056fb716524, 0xfb46b767fa99ab70, 0xfa94b862fa542e94, 0xfa0a259dfa050089, 0xf9fc81bcf9e5a363, 0xf9ac8a8df9999aac, 0xf973a336f95e46fa, 0xf89ff08df8245b7e, 0xf7393fd4f6c3e1dd, 0xf6a71213f60eeb1a, 0xf60b2660f5bb2bfd, 0xf5b5966cf5a2895c, 0xf45fe565f4455de3, 0xf366b008f365445f, 0xf30a4b16f306e5b3, 0xf2fac993f2f46c8d, 0xf2cee641f26653b6, 0xf23b95a2f214c6b3, 0xf1fb6ea0f1d66621, 0xf1b90817f18eff9c, 0xf16e37d2f151f321, 0xf1056576f0b7b99b, 0xf061e98ef00fd283, 0xef704d55ef44f5f6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdc810affd98852, 0xffd54734ffa7d20b, 0xffa5982cff8b64b3, 0xff83bcf1ff79b6b8]]
def HTl8 : List ℕ := [fw [0xe3c783d2e203a3c1, 0xe14c848bdd1724be, 0xd364d3ddd1539720, 0xc923b32dc198f16c, 0xbf63b9adbb6dd7f8, 0xbb029f09b2b0542f, 0xb1b75642b174efb9, 0xb01dd130aed418d4, 0xaae58f00a1028b65, 0x9f92afc69acfff5c, 0x99d18de297b57500, 0x9708a0f58d4d3741, 0x8d37db0585929c22, 0x7ceaf6e2787b9eb5, 0x7858bcc075b47c23, 0x6e82b6766dbc2a22, 0x6bf41e326aeb3df4, 0x60be73075f427471, 0x5dadfa475d5505a0, 0x57903de6495d5e78, 0x454e83c4427d9dfb, 0x41e5006b40faa2c3, 0x40c6a44d3db17c08, 0x295cfcfe27e42885, 0x27b62c05278ea118, 0x1d36884a1c562499, 0x19d192e51844284f, 0xfa6e6a50da92e9d, 0xc15ec7507a8efa9, 0x7008a81064b5ad4, 0x53422210342979d, 0x25c4a810254a2bf], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffd54734ff8b64b3, 0xfa0a259df45fe565, 0xeeebeedfed2801e5, 0xe9c432d9e46557f1]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 17
  | 6 => 36
  | 7 => 22
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x1322f35c
  | 3 => 0xf58a9b980346bf14
  | 4 => fw [0xd5c90333, 0xa15c65266c0ca29d, 0x38e8147d0061fcce]
  | 5 => fw [0xfcf19fe6, 0xeddef514dd2b9e3b, 0xce4e16fcbd23da71, 0xafc66fa09fe14a53, 0x8fe02f5c80a3b5d5, 0x71015f875bc4872d, 0x4b09f7283c492c83, 0x2f8a0ac6205ada5d, 0x1255300f00033018]
  | 6 => fw [0xfa94b862f388882c, 0xee184d25e602d865, 0xe0afe261d992d590, 0xd2f4c487cb8f72cc, 0xc403fabfbc11637c, 0xb3f08872ad30a865, 0xa7330152a0b6d0b6, 0x99a16b87921564f9, 0x8a2e8c81823adf04, 0x78c0485173e3f734, 0x6b1aadff64250a36, 0x5c03520d53e9bb53, 0x4eb8496447dd742b, 0x3fb211ae37115431, 0x30dede882a4f55e6, 0x236f95691ccbf047, 0x15a72ccb0ef40018, 0x85c513a001c4792]
  | 7 => fw [0xff79b6b8ef44f5f6, 0xe2137266d540d626, 0xc9d4663cbd8e4a80, 0xb1b75642a8157b7c, 0x9c309f8c8c6b8f5c, 0x7fa5ec3c73e9bbd2, 0x69a1155c5c718ea8, 0x521dd25f4734956a, 0x3d7a031a322c87a2, 0x225576481753d03c, 0xa714a240071b1d4]
  | 8 => 0xe46557f10254a2bf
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
def PTl2 : List ℕ := [fw [0x1321300092300, 0x162300001231000, 0x4231003422000422, 0x300042210000231]]
def PTl3 : List ℕ := [fw [0x5a323009523000, 0x23314004d2210060, 0x2320031223000723, 0x1002da1200252400, 0xd2040043224004, 0xe330000834200b42, 0x4003a2320050302, 0x1f24000f921200, 0x2e20300c3a30002d, 0xb32000f230003820, 0x2000221400062130, 0xc3630000422000a, 0xab20004934100002, 0x3100e82120053203, 0x9120400d134200, 0x9120301002130016, 0x3130009201006530, 0x300c533100532040, 0xb33300007321000, 0x12130002320000f2, 0x2000a82410046304, 0x982210077a3000, 0x94241001a2340017, 0x210002e204009933, 0x1007763000a02140, 0x77230002da02000, 0xf2410092223002b3, 0x23008b2420066241], fw [0x7e23200853, 0x400333240052240]]
def PTl4 : List ℕ := [fw [0x55213007722500, 0x8f23500f22120049, 0x22500a421401fe22, 0xf221301993340, 0xbc000007722301f, 0xc212035025002782, 0x5100542150261205, 0x6723502e2b4202, 0xe2230005021501d2, 0x2230271b0101c422, 0x1017722400422350, 0xdc250017a30502b, 0xb251024a25201b32, 0x2001b53400005232, 0xed3340078a3101, 0xad221013a221015e, 0x304023125001b030, 0x5015030403853400, 0x2942510082204023, 0x22320011225006b2, 0x320217341000c221, 0x166342020221500, 0x10a4101532210078, 0x63100bb224020033, 0x1025f25101722200, 0x10000002e224012, 0x5341019825001e2a, 0x40005422002e2a02], fw [0x3722303f624203, 0x153340100212002b, 0x22001b0304002e22, 0x5031f34002713140, 0x1682240182301007, 0x872001e0243009e3, 0x40032622501ab304, 0x78a4201b234000, 0xa32100643020054, 0x214013e224011821, 0x402a5301005a2240, 0x6735200f6a12006, 0x2342009534000352, 0x2500db2010390241, 0x8a240032a21200, 0x5620202062140206, 0x213037a25202d821, 0x4032622401092130, 0x2fa214016820200b, 0xb22500bc70302717, 0x14002b3410010a43, 0x1d1213013223000, 0x4d24000193210002, 0x205034a242014220, 0x5003e24001043400, 0x2002240075204013, 0x621500f223201f33, 0x52000e22101b0330], fw [0x24f21400fb20202, 0x462150296330023c, 0x22100be312023321, 0x5001073002133040, 0x4b2100350324027, 0x730403ac212001c2, 0x23001f2200172331, 0x17220028821500, 0xdf22300262320152, 0x2130010213005722, 0x1006d25200022020, 0x10e2500005303012, 0xa205011821501453, 0x4101423410116205, 0x111225004221200, 0x372410036250000b, 0x20400a622500c222, 0x3125101273400, 0x100205011c343002, 0x5252000e223001c2, 0x410010712002e223, 0x12210000b20501, 0x9f21200dc22101ac, 0x3040009251000824, 0x1421301922240, 0x524100bca40000, 0x325101e122502ff2, 0x1202be35300d6332], fw [0x1f6221002a20101, 0x2425200213240138, 0x24300b2312000b22, 0x1007c31402623500, 0x27240003934202d, 0x73200108221006d2, 0x40008b3210067240, 0xcf34000f221501, 0x7323000483310369, 0x20500ca214021d34, 0x14e25003672340, 0xa342000220300c, 0x7204003122001472, 0x200093330020d340, 0x25240002222300, 0xa321400053020084, 0x2250147232021b24, 0x2034e24100092210, 0xae23200a423200c, 0x7203004d22100632, 0x2500392500010613, 0x27221500cf33001, 0xbd3400010a130060, 0x2500053214005425, 0xce24102b02230, 0x4f250004825000f, 0x422301a633002532, 0x1401d12420252215], fw [0x6621, 0x123250014e2120, 0x1a32150048230009, 0x532103ef31002242, 0x51004d30201ac252, 0x1a925101a225201, 0x2c22300472500022, 0x31000b421301be25, 0x1020524000a53250, 0xdb3530023334040, 0x7b2001ef21200642, 0x12024b2500013313, 0x1eb242028e25000, 0xfc221000721403b1, 0x20400b6221025921, 0x401d024003692040, 0xbb223016522401c, 0x1240009534100343, 0x3010f2150257212, 0xff213028f30301, 0x65223004b32503b1, 0x2050148235014421, 0x4000a34101ae3510, 0x3b324000b20300f, 0x67230010b2300523, 0x2003b120300bca20]]
def PTl5 : List ℕ := [fw [0x44f74003f973401, 0x7423001732200073, 0x220017723403fb35, 0x6c22004a22320, 0x16c3200165232000, 0xd212046d223005b2, 0x10026e325057c360, 0x91b52049723200, 0xc12120052242054d, 0x33201ac30301ea22, 0x1012420401aa3410, 0xc12150252305013, 0xc21507a324001ce2, 0x5005700000dea51, 0x150314003720507, 0x60214070f2240565, 0x3020045000012673, 0x1025f206013e3140, 0x7fe220035f206034, 0x2a43049420603b4a, 0x1402eb3020334a13, 0x1ce22100f423201, 0x9c332013a2050334, 0xf4004fe230025f20, 0x300e932006d13100, 0x5d92060420234034, 0x2b02063135201e5b, 0x4200dd2430155214], fw [0x4f9251001b30101, 0xbf250041aa14008b, 0x212051a302008723, 0x404e922301eb2320, 0x36434100deb5104f, 0xe332026e34305f42, 0x3003f9a2400f8301, 0x1d31404de25102, 0xf9305002f2200678, 0x30505b531201da23, 0x4028422102eb3050, 0x334e1204dd260046, 0x2a43008034203453, 0x42034335200feb43, 0x3a233005cf25203, 0x34101005622505c3, 0x2500050245003f21, 0x46d2250334f420, 0x21215012a22101c, 0xe31503f9a2300482, 0x3400d3000057fa53, 0xf304039521003, 0x34f2301406010182, 0x652046d226079035, 0xd3b4303753500, 0x15e3200102232025, 0x4314006c22603b4a, 0x53002c2450028234], fw [0x3732230057b2401, 0x1a2140334b020689, 0x230048ba2401cb31, 0x28721207133050, 0x4dc20302cc710009, 0x5b0104e2734010c2, 0x2301072160080215, 0x51b21602a7a0305, 0xc73102033210182, 0x7d21603e030, 0x300f521200b82250, 0x5812320182a5202a, 0x7a04048ba2304dc2, 0x50462a120060236, 0x29120500d361300, 0xdc23100da2350096, 0x22504af73400d021, 0x203af32101332100, 0x3344040334e03071, 0x820605a323000492, 0x20039a2240516232, 0x39e35300be22602, 0xb2351003d2100334, 0xe43048b73400d3a2, 0x102ad350035a2200, 0x5c21500a0312038, 0xe34205cf25004413, 0x23009c2150099224], fw [0x603263003d21501, 0x2123205fe2040264, 0x21303ff3050057b1, 0x2010e243051d2030, 0x2d8221000c343000, 0x6216000334102642, 0x6017b241008e213, 0x4e9a230045b1000, 0x5924001792150178, 0x225012a20502c124, 0x204e2a2401712150, 0x12e22605ba214029, 0xb6100095b1404423, 0x41034620402d0303, 0x162235016023507, 0x6725001732100239, 0x22601e500005ad25, 0x105aa23103a42230, 0x38230029a212044, 0xf730031b22107593, 0x410149241010e221, 0x334501042034205, 0xcc2130577250041a, 0xb2004e2a23032e20, 0x3023133203f9b510, 0x55d6100023332013, 0x7234054b21603fb3, 0x420281234000d312], fw [0x2e232047e31404, 0xe136304aa250003d, 0x2160334f02022022, 0x402a7b4302292100, 0x37d3140025320004, 0x5a52047030403345, 0x2912300264232, 0x75771304dc22106, 0x6321401ce2060344, 0x231044fb1303f9b0, 0x300b722100502130, 0x3272140155210002, 0x121601a935002113, 0x5100d93040715320, 0x35f20504e420403, 0x4333200c524200c4, 0x2300364340033822, 0x1034631400bc2300, 0x41ab130155232041, 0xa7300503350003e3, 0x21031b231018d221, 0x4afa12084b20205, 0xd5352003d2020038, 0x342061a231029f30, 0x10334f1301b02410, 0x334403057fa5403f, 0x9614012a20402642, 0x1201a323503e3b43], fw [0x387223012630101, 0x2d351009b22405a2, 0x22400dea53011534, 0x1037d20608052300, 0x287215048bb03022, 0x5232010d36104e73, 0x4600b82260327215, 0x2f823007fe24007, 0xfb23000ab21002bb, 0x35000b0226029220, 0x1060433400ea3040, 0x239220009622603f, 0x9714015f304025c2, 0x25019433002ec305, 0x84226078f21406, 0xa72130757a510442, 0x340006e301029720, 0x5024f21500d23610, 0x4ae32401ce203006, 0x721000c020604a43, 0x5028d340007ba52, 0x37632100c735000, 0xc535302a1a500767, 0x221001430100b433, 0x1032721600b13610, 0x6213055b21201e, 0x5a40004231205973, 0x34000d3020153a01], fw [0x69e212008a22101, 0xa22402f72120149, 0x240020131302b320, 0x304bd32001902430, 0x132220048b614018, 0xd226037235103345, 0x4001c2240334e40, 0x68a361002423202, 0xbf21402d8a0304af, 0xa0302c5231017323, 0x2000622301c43530, 0xd32130357305016, 0x220207c122001652, 0x16015d2430343351, 0x2a1a40075761302, 0xa3232032621502e0, 0x20301ac2130095a2, 0x306e435007552140, 0x195305002f330014, 0xa5301bc34007872, 0x30072525002f2245, 0x53433500e521400, 0x57a50042d2210009, 0x3210183231048ba5, 0x1006d21303f9a210, 0x22921401ea22000e, 0x7232014234207ff2, 0x1403e1204010a321], fw [0x1a8213065c32403, 0xe524601c12040655, 0x321050c640006c22, 0x505a222501932130, 0x51d206022923200b, 0x1232015521601bb3, 0x12018723204c8203, 0x103340074d33404, 0x97215004823201c9, 0x20403c3213004a25, 0x104f423004e96400, 0x207232048bb0103b, 0x622500ca32100573, 0x2006df2300082225, 0x3a9225029522002, 0xce221003625001ea, 0x243010e226002823, 0x2020f23204682400, 0x669352002d252029, 0x923106b925001ce2, 0x404ba640021f342, 0x15232038921505, 0xe7335051d205001a, 0x252000d210043121, 0x3c921402193510, 0x3462050045a40000, 0x83120210320007bb, 0x2020e3430024360], fw [0x47621302a762100, 0x2d20306c2b400045, 0xb120103212010125, 0x200a03020334f030, 0x11e33004e9a40015, 0x521500d3a5302fa2, 0x30042b304006c223, 0x59b341037a30400, 0x4a350029ba5300ef, 0x25100ee252002031, 0x20509221001c2300, 0x28b23202c2220021, 0x4214028f30200a42, 0x12034334102d4340, 0x6220004223200, 0xfea130153b0304ba, 0xa40064f231004b20, 0x2010723100ca2520, 0x33f332044fa51010, 0xe2250342a5101622, 0x12020f21401d5214, 0x25924300a021000, 0xd3a1300a3252013b, 0x2300181260079322, 0x101b921502452420, 0x902520286343024, 0x423205d521201536, 0x2504dc2040086260], fw [0x89215008621502, 0xa7a2104182140352, 0x32300c123202e021, 0x2019834201e5a500, 0x782500071251006, 0xe260009621300d36, 0x15018225201fa321, 0x2d865101d531203, 0x3f31002a331204be, 0x215004e23005a332, 0x42251034e3510, 0x291204064032001a, 0xb235060524202602, 0x23008633102dd303, 0x239221007f33002, 0xa164000ea3030125, 0x320002d20402a7a5, 0x1027e36002e02060, 0x15632105ef234042, 0xc2160119a4100fea, 0x53050ca40012f240, 0x604320008a26000, 0x3e232002125207c8, 0x35000f4214011d25, 0x47f215047e2250, 0x572320047b225013, 0x5330033d31306913, 0x4025e313049b305], fw [0x327232023926001, 0x512210122250025f, 0x205041d342026420, 0x305782140057b100, 0x1c2210772361026, 0x32310057a52007b7, 0x2300dea31066f216, 0x45a4200de71405, 0x64224021e33204d0, 0x224036432106eb25, 0x5772002fa2360, 0xbf2130403214027, 0x7331021426001732, 0x1601e331400ec213, 0x31e22300f426203, 0xd6b0100f323000f7, 0x2600757b03045022, 0x1033f36100457230, 0xdea01010b221023, 0x922506432500126b, 0x302c222100eb301, 0x334e1007bb30101, 0xd2251008021601c9, 0x25201c825103d671, 0x3066f22000962140, 0xca3400551205002, 0x30200deb0104922, 0x6028d35002a1a31], fw [0xc7330061221501, 0x19a430095714060b, 0x21500dea230816b0, 0x303b1a5101ea2250, 0xc02040095a5403c, 0x232018a21500c73, 0x23010f20600fea54, 0x55c20602a7a5300, 0x7ba43052a2500174, 0x2500153b5101ad23, 0x1012a20600de7340, 0x41823206ec304024, 0x7224026e26004623, 0x300751250007ba51, 0x165252016424101, 0x8a214005772406ea, 0x304026224003e222, 0x25f2610095a510, 0x5af215008831300d, 0x3a540057a5404513, 0x5002ff3420252262, 0x14d251007ba4205, 0x2b2160045a43017f, 0xa0302ff341013824, 0x1000823000f83140, 0x435360029720601b, 0xa21203b1a4104293, 0x500091734066f223], fw [0x57e240008622401, 0xea2260140a24050a, 0x35000f8361067d21, 0x501953040126a240, 0x93100153a53000, 0xe314017f73402513, 0x32007bb4107e2302, 0x2132500140a2303, 0x1925001c72060313, 0x262041422105f020, 0x6020f21500c02050, 0x3062600091a1301f, 0xf25100c72120126a, 0x230153734079b212, 0xde61402f926201, 0xf4240011e32301f2, 0x250071f31001ed25, 0x1eb26204193420, 0x60ca0101e7250010, 0xc30101e426001407, 0x34003734201de240, 0xdea2401f921308, 0x79350039121502cf, 0x24008d52500334e0, 0x2012673401c22310, 0x15e34004fa21206e, 0x8213060e22401a82, 0x15037630401e2313], fw [0x1c225009020300, 0xaf30400ac31301e7, 0x33404baa51051d20, 0x4004030400a83050, 0x25f2040306224021, 0xc34002a2224010e3, 0x5302dd21302a0223, 0x174331009531403, 0xd6714029325106f9, 0x215057a36001e570, 0x3006c224008d3050, 0x3952300679216002, 0x3315018270403832, 0x52037622002a7221, 0x22921601dd34100, 0x532403792500135, 0x3200182a34033440, 0x2602250057b200, 0xc0203005732400c, 0xa34101e5a02053d3, 0x400404340012c350, 0x255250004332400, 0x2e21201e5a120334, 0x50204baa3103b931, 0x5033410000c02210, 0x23e21503b9341015, 0x3a540462b3002602, 0x24051c34004e2a53], fw [0x145325002123200, 0x4325000272230419, 0x21400deb03002323, 0x5002322103062260, 0x62a3500119a51029, 0xb7340010310005c2, 0x140334f10005c216, 0x332251031172000, 0xa03320119a500196, 0x352000b215000723, 0x4000523408052200, 0x23325032525100b, 0xd2130334e13012a2, 0x3033f315045a213, 0xc21004b930200, 0xa021205743200342, 0xa410734341003d21, 0x2032721000e83140, 0x60e225015535200d, 0xf2140140a0100d37, 0x1402ed25004a2214, 0x43e302050235200, 0x3522301c121200ea, 0x213046273002d825, 0x1020231200de1010, 0x212120462a4006c, 0x520301e5a4304653, 0x410095b530090204], fw [0x1cf336023935300, 0xa5243050ea4101c7, 0x31400bd334001c22, 0xcc20203347230, 0x4e9713012e223038, 0xe216039230104b42, 0x2000922450091a14, 0x8d234001c22603, 0x7421304dc20603b0, 0x25103ae261007822, 0x621000822430, 0x334f12017fa12006, 0xe230007e231025f2, 0x21019c315006a243, 0x563203008933404, 0x88252029ba24012f, 0x343000521602fb34, 0x1002221502d86210, 0x2ccb200347216018, 0x23040334e2300f83, 0x5103b4a5000ae212, 0x23c321064123000, 0x41214003d2320040, 0x21403a323100c121, 0x403692510462b520, 0x59335029ba23003, 0xa22500ea32104393, 0x1403512140306225], fw [0x334a120, 0x56b3040543220041, 0x420302bf22000be2, 0x2300b922401e3315]]
def PTl6 : List ℕ := [fw [0x46036002ec22100, 0x5ba1504b93400313, 0x213014332603cc21, 0x2018d32100602210, 0x4513500133243025, 0x633101fca6102253, 0x30002200001e3312, 0x9f212028825300, 0x6bb21018235101f2, 0xa510011205019834, 0x210a5302b83210, 0x16a206032ca52037, 0xea03012b33600982, 0x12005ba1302e3a60, 0x9132104a720301, 0x28315017735201d8, 0x713006bb310208a2, 0x40004b1002563410, 0x5934001e1a54000, 0x6000008e21402782, 0x5204362060004000, 0x48ba6002cd22400, 0xca5001f96130227, 0xa5402f32050443e2, 0x100f9b240231a500, 0x16b352026c22603c, 0xc20402ef33200853, 0x400115231043c212], fw [0x245a53016f34000, 0x5c000024830502c3, 0x24004e4330003621, 0x6005b00001743050, 0x3d02030145302000, 0x5350012b30500962, 0x3000f31204eb204, 0x2d5340025071302, 0x27a21036f232010d, 0x203025e734053030, 0x4032ca1202316230, 0x1762050169304019, 0x204009820600362, 0x10039f330005cb52, 0x164304007024201, 0x6330402ae261011e, 0x3030096204025074, 0x5026922100bf2140, 0x3193420015221004, 0xa33201e034002457, 0x34008c3210216a14, 0xba312004bb5302, 0xbd23200dc2040221, 0x31204e6500006723, 0x20210a5401513210, 0x21061300e021201a, 0xe22001d8b40014f3, 0x350252a540250a61], fw [0x2df214047b23202, 0x50a25028f731019e, 0x303002a215014334, 0x3007530301a9f300, 0x1ad250036f21602e, 0xc2250245a54040f3, 0x5003a8221015c232, 0x478a230291a5405, 0x2430401a6342025e, 0x62104d7204006b00, 0x473a2401252250, 0x21232025ea53028, 0xfa54037cb3100ad3, 0x2104ff204006ba50, 0x122104e435003, 0x4323000650000019, 0x215001821500b722, 0x1027b20600faa120, 0x5ba2002d1252024, 0xf21201222040231a, 0x54037e221037cb21, 0x92242018630402, 0x31a60017eb40043a, 0x20401a9f020250a2, 0x4018130501c43210, 0x48736000d923100d, 0x423002da321017b3, 0x500763400456223], fw [0x295a5300e430400, 0xdd343005a2350411, 0xb5000f8b50005523, 0x500e4b040473b030, 0x291a2104ad204005, 0xb6160112314016e3, 0x6001cfa51019a304, 0xc101006ba3104, 0x56205028fa2302d7, 0x2260467e40015c21, 0x402da30400442350, 0xb620402f525202f, 0x425100d922101a94, 0x100112060148226, 0x394a04037c25002, 0x5ea5401a7b4100ec, 0x20302eb215010f20, 0x401be25001ec3300, 0xfb23201f6341024, 0x830401a9a50027a3, 0x4304bc350040c320, 0x3a302043922003, 0xc97300308b0100fc, 0xa2104e6e030257a4, 0x2bc330038da630, 0x13321201b8a51029, 0x171300b4242016a2, 0x1201d6a130467f50], fw [0x36f214048837004, 0x26a5002e3a540308, 0x71401a9f43011a20, 0x500ca31301a76130, 0x381b03012b225006, 0xd20601aa30402653, 0x1300a82060197343, 0x4e136001b423200, 0x2724301d8a600126, 0x21301a9f5401fca5, 0x100f533003182120, 0x652150153223005, 0xa3300291a23012f3, 0x130177216014a220, 0x4a9213038da5304, 0x174003f6205038e, 0x21201f4a3101d831, 0x30478a60028fa210, 0x6223102ef342024, 0xd340012b315047e2, 0x4012934304ed205, 0xc4321006021603, 0xa8226031722504df, 0x20601a9e5000a230, 0x204dd206037ea130, 0x5272500167226008, 0xb210037ca5100082, 0x17000c71300d6703], fw [0x5c216026334001, 0xc2313004a3010216, 0xb52016d343019520, 0x3031935202b83500, 0x258321005e22000f, 0xb43016a324008f2, 0x2103c4a1300a3351, 0x8c22302ae20601, 0x3120301b421400e7, 0xa60016033200df33, 0x2003320302903300, 0x2ee330005ba1400c, 0xa3420394a0201a7b, 0x610308a2103ea302, 0x13f20401a950500, 0x8424500e4b53015e, 0x3300006b01050a30, 0x40500205049c2030, 0x7e216032d263007, 0xc231032b25200353, 0x101a9f130352303, 0x13732102f833100, 0x2322401ed370014c, 0x343030922601f4b4, 0x20022a50007a2140, 0x2ed2070009206012, 0x420502ed20601403, 0x210308a31005b215], fw [0x22b4000be24600, 0x670100fca4101d4, 0x215040926002e5a1, 0x500c8321027c3520, 0x2f9a5300b9214009, 0xa221003321201217, 0x300632100229b52, 0x821001dd20501, 0x25226011c615017b, 0x24300b7235013d20, 0x3004720603e72120, 0x13230400fcb4303b, 0x2140182321047c2, 0x50030873400b2232, 0x460340030673101, 0xfe303035126303c4, 0xa60022f20400f972, 0xf9b54011b7040, 0xa82160467e50006, 0xe22100f000003803, 0x4003ab20400a2246, 0x60243034624100, 0x5ba50023935000ef, 0x3210394606009f21, 0x302bf206020c2140, 0x25d3630469250030, 0x6a2402f973404e6a, 0x52014eb500075226], fw [0xd422402c821503, 0x7f24102d5321029c, 0x34300dd21300d721, 0x3044b302032c7340, 0x39f37001bb33501b, 0x9312049d3300123b, 0x4103817040155205, 0x11032102f9a5401, 0x21b410272206005b, 0xa1600d0217009a20, 0x40150332011cb430, 0x2622040467b02011, 0xbb5302da37001482, 0x27011d3030234205, 0x2c21001ab31200, 0xcc23503f62040306, 0xb400231704013b20, 0x401e721503402040, 0xa73300241a6001c, 0x620500ac216006b1, 0x103692150308a53, 0xbfa6101a9f5300, 0xaa2050306a5301e4, 0x226019321404e650, 0x304e610503963130, 0x495207036321401e, 0xa35000c320400772, 0x2700fcb610320a54], fw [0xc3212037761600, 0x220204fe330009e, 0x226004a341002736, 0x3c634002ed2050, 0x3f320043620403c, 0x63600320a1302f9a, 0x6103b126300a9b04, 0x4ba33003bb26000, 0x1d352051b205027d, 0x31500b121003a527, 0x3001535204083050, 0x240243017721700d, 0x42260276314032ca, 0x5301d33350223340, 0x5724000f9a3103, 0x63215030861400cf, 0x72101f022502d722, 0x401cd332016a2050, 0xac2100083221000, 0x13610136b4301283, 0x50167227003f224, 0xeb23601b863001, 0x34330006a202016e, 0x3050308a54012100, 0x2a332103632170, 0x1e92040306a51000, 0x6a60003d23000fca, 0x20022d30500d3202], fw [0x15d2060245a6102, 0x7b20702053020202, 0x205001e210037e74, 0x503e625200bfb250, 0xfcb4102c7a31012, 0x2250057352018ab, 0x5303ab2060082320, 0x13301005636002, 0x6f204017500001bb, 0x343000ca20000220, 0x103d5216014a2210, 0x381a510022a23024, 0x5b51037ea1600493, 0x40003a31200e1227, 0x4e6f50011024204, 0x8ba510309224033e, 0x33203902150179b6, 0x3037235002672040, 0x2333020175b4201a, 0x8b020000102000ca, 0x6301ac30503cc205, 0x3182040004a6303, 0xc63500481a520464, 0x26000c320602d634, 0x10265304003b2320, 0x32ca5401fa335039, 0x21701e221404462, 0x2100fd215002e312], fw [0x2e131502d622100, 0x6301004523200f6, 0x2030044221047a22, 0x1034c206014b2250, 0x3402070386205043, 0x7205021071302da3, 0x1501ed35003a9745, 0x47d204020d32401, 0xe620401b3b4201b2, 0xb3202e1205043720, 0x6030673001d62150, 0x41721503c7203045, 0xa70401d421600693, 0x5201a9b32046c232, 0x1922404cf30501, 0x3032103f92530065, 0x3500045302022222, 0x3008323001a9f140, 0x1d334301fe32404c, 0xf340046a20403753, 0x4300fcb510193305, 0x130226027633201, 0xa9504022022103bc, 0x216038620600d022, 0x700c320201d8b510, 0x1403400010302029, 0x920603e020300823, 0x3002803050126216], fw [0x171236025321301, 0x2830400112070099, 0x35201d6b43006ba6, 0x302c131403dba540, 0x3fb330000221200b, 0x6206021a22101823, 0x5003a9a2400bfb02, 0x327341019b22101, 0xcfb4301a9e530065, 0xa63022530400ac21, 0x5005432101162430, 0x103120381a64023, 0xf2210179a2104172, 0x16032335102ddb51, 0x1b3a02000120401, 0x73a61027b205015f, 0x23100f1340008635, 0x2005b21602733400, 0x8b2320438205005, 0x723203f620303c9a, 0x5401fa34300f6206, 0x7d3400467f0201, 0xb3000023122301e8, 0x2210394a63005022, 0x9135004832050, 0x3c4a15005ca63023, 0xa33201e721601673, 0x50005ba630455202], fw [0x28023403c474001, 0x1cb02005834002ae, 0x20400aa20703c633, 0x2ae20700382130, 0x2da36003dba1204e, 0x624002c821600d42, 0x2500372430084232, 0x5d3300308b5204, 0x8830401482430365, 0x3040120205049ea6, 0x195216026c2340, 0x3193020041352008, 0x2231007423203a9a, 0x2503c9a130492204, 0x21a230007522700, 0xb3351023d325005b, 0x650006e30100b032, 0x100f135004482040, 0x3c4a6400c0216026, 0x6331000ca6101253, 0x1025e22101bb321, 0x214304018224600, 0x1b21303db723021d, 0xa51017d216038620, 0x7007330200fcb010, 0x9e3600308101039, 0x4a64018aa2101252, 0x31025d343001e321], fw [0x445a5001cd20503, 0x6a3400021204042d, 0x3040121a60000471, 0x1762040065b500, 0x4e6e400475a60025, 0x2a03006121304562, 0x7022223003cd206, 0x1c621501c424503, 0xdba5002f235001cd, 0x204017723200cd22, 0x5015235000812120, 0x48830600af210046, 0x7e0301a950101222, 0x503dba1300ac217, 0x2f9b51041173402, 0xf971300d535200a2, 0x232032cb0203cd20, 0x4016b21201142050, 0x17340008c210013, 0x4340027b20401a8a, 0x31048ba5001a0340, 0x2bf20402d722500, 0xa9a64038220502bf, 0x207026c205007920, 0x20411a1500472130, 0x31a7140027221004, 0x3243045c26301a72, 0x24037ea04028d313], fw [0x3cf22501dc30404, 0xdd205013b2050411, 0xa6400d930101fd23, 0x6016b20602ed2040, 0x1fd32100a4302052, 0xf3200445a01015b2, 0x1301f4234000f343, 0x467e2300d422700, 0xe0a6300bd24301e1, 0xa5101a9405030922, 0x5011921201462200, 0x3a6a4002ee350007, 0x8213027122602c12, 0x3402310000075213, 0xd0243006022702, 0x6c2230241b43051b, 0x204006f21400eb22, 0x102f910101a91030, 0x4a920600f636301a, 0x9403008b21402b82, 0x3401d924600cfa63, 0x411a6300c321300, 0xbe23201c82070112, 0x305010034002d430, 0x202c1324026c2070, 0xc021702ae22101e, 0x350000c61300de2, 0x4000cb010135304], fw [0x445a6002ea20500, 0xcc32102292350506, 0xa03038da60000c25, 0x2f623101a9e020, 0x1bb325050c74003a, 0x1342035230501ae2, 0x2603833400381a60, 0xea225003623201, 0xe161401d42320358, 0x24304da33004df22, 0x102fd314012e2040, 0xc32050229a6101a, 0xa3240467723038f3, 0x5200cc3300210a51, 0x10b32100e221200, 0xf8a63026c206033f, 0x313030da03003621, 0x7032a35003cd2050, 0x21623502e4232002, 0x9205010e35102102, 0x120006a630068214, 0x44d205005a31204, 0x67f420337305015b, 0x20400e5210030da0, 0x5026333000253210, 0x257a500054320001, 0xa2210349302021d7, 0x20024d33002d3234], fw [0x1963600123a6300, 0x4d2030333203043c, 0x206002a21002da30, 0x5014d362000d2210, 0x59330004ba63023, 0xf23501d33250231a, 0x5200093240006a53, 0x3c3352049a35004, 0x6a207005ca1501a7, 0xa6001cb22601a9e5, 0x2037131204182250, 0x36a305001d320024, 0x171303e222000eb2, 0x400a33500140353, 0x9932001c820404, 0x22340000a3040400, 0x3400467a4202c220, 0x60179a0601462430, 0x294b420481b0201a, 0x9f520242340019f2, 0x2002a5204048d350, 0x38220701a762400, 0x7434201e7232036a, 0x30600c6312013036, 0x11a20302393300, 0x31533001e4221006, 0xba5102fc23401a9e, 0x15037822002cf203], fw [0x4ba13047120401, 0x8d35300be35201a9, 0xe4202a93030241b4, 0x1011030301f46340, 0x4622040275225004, 0x43320308a6104372, 0x4013e301014ea23, 0x40d204003b21501, 0x4423201902060119, 0x22401e1610038d61, 0x301a95030147a640, 0x1f2a500171360033, 0x731504e030400f02, 0x13010d20501e8206, 0xe835001fa32500, 0xf133003e134201ee, 0x226016b2070245a5, 0xbb20503ab2070, 0x54030501d8b13012, 0x2206028fa500245a, 0x5200e1213026b204, 0x467a43035e21504, 0x7d20701032120208, 0x7400339b6100ba33, 0x27d22101e92050, 0x25d36201aa330024, 0x6236003621502106, 0x14011cb0301bc212], fw [0x2a6216007ba5000, 0xa9a53046a206033d, 0x34001b8342018aa2, 0x4029d3020189a630, 0x3cd207036a31501b, 0x7363022c2060185a, 0x24029a2150036214, 0x179221000920400, 0x74210029721601c2, 0x304008430203f533, 0x21663502932260, 0x5321023a221017, 0x9a240178a6201a33, 0x5304df20704df205, 0x3f22200241a5101, 0x8a74002106120250, 0xa0403e13120173a6, 0x30006a2001d6a140, 0x7c22004a9205005, 0x4330007e32001ef3, 0x210071321028e245, 0xcc34201bc20400, 0x40243028a231006b, 0x2500375321015c21, 0x7006b71403523150, 0x2e3b43006333004e, 0x4360021a22500512, 0x24038620400ed350], fw [0x37c65001ea36303, 0x4c20702e3a6200cf, 0xa5202c7a53009434, 0x2008124303e22210, 0xf26002ce216031, 0xab43003d34301252, 0x2700a8210037ea05, 0xd6a60014933004, 0xd2340000025004e6, 0x10003cf22601d234, 0x203f535000bfa640, 0x2f9a51009f210046, 0x7f52003234301a83, 0x20116227023a302, 0xcc320023e22104, 0xec30401a9f40028a, 0x21204f0350008434, 0x3024f22600173600, 0x2b9214030db53037, 0x12140222240047d2, 0x604b935002b4216, 0xdd320031134001, 0xe1a610467f230229, 0x6350017321025d23, 0x2038d101008c2200, 0x307b430272204007, 0x43130478a5004ba3, 0x60003c3500161230], fw [0x1d6620004126001, 0x7f21404322040130, 0x340021936203eb22, 0x500e7a50044d2030, 0x453340044820600b, 0xfa1404e0370003c3, 0x3000be34300f0a13, 0x8216031820601, 0x5a3510032237005c, 0xa1300413020339b3, 0x2002010100512210, 0x2e5a1302bf20503d, 0xa223022030503fa2, 0x25024232103aa212, 0xfc10101a910104, 0x67f4000e7a530047, 0x214004621500a9b0, 0x3039f36000e4a130, 0x17c21400e0a5201f, 0xca6002e021602167, 0x2008a1000145312, 0x2ae20502dd22100, 0xa9a2301f93420262, 0x20700d6a61002326, 0x1b214001f2300, 0x16531200a2343016, 0xa2040178a5002d42, 0x16001a23002e6312], fw [0xf9320000473402, 0x5a22103a822000fc, 0xb310105a23007521, 0x400e7a4302fd3040, 0x4d7203039f340021, 0xa63012620700e4a, 0x63005e215000ca51, 0x215304028032101, 0x5e340026532101a9, 0xe3004022250006a5, 0x4026b2210004a510, 0x22040208a6403b, 0xf20300f0b6200d6a, 0x5101283210068232, 0x189a6101a9e4000, 0x5b25001e1b5100fc, 0xa63009f232002c21, 0x70294b0300542360, 0x52f72000d321200e, 0xe26002fba13028c3, 0x40038db5100cfa42, 0x5126003d931400, 0xf9a1402f32070047, 0x21504ed204004621, 0x201c820601f2a630, 0x4392430382206017, 0x3a62042c30402ab3, 0x1003d2310122207], fw [0x2e330038bb4301, 0xec34001e820500fc, 0xa53000ca2300ad30, 0x300a02210475a500, 0x47e212037ca50022, 0xd3030004a230127a, 0x23007c230008c304, 0x43c20401b2a6000, 0x8d22400f9a640075, 0x215014a22702f320, 0x6017134102553530, 0x40a3240123a21005, 0xb610046750000772, 0x3002b83400121a21, 0x2bc36001a9e3204, 0x5321041f2250071, 0x2520022731008d23, 0x102e1204011ca630, 0x17134000aa204009, 0xe22400fcb2100692, 0x1401b2a50032a352, 0x4dd204031921600, 0xf0a5304832060185, 0xb03021da62014331, 0x2000c7340022a540, 0x472070011204029, 0x34003172130443f, 0x101d6a150241613], fw [0x4ae31201a9f5003, 0x50216027f3600257, 0xa62034b215040830, 0x4034921401e82040, 0x11421502dd621027, 0xa37004c2b03000ca, 0x24007722102c5321, 0x31305048830504, 0xdf2040006a610274, 0x360002f3210004a2, 0x4028935000bfb040, 0x402120340206026, 0x22050147a2302733, 0x50016c217034c205, 0x26e3500241a2102, 0xdc3500105a1300c4, 0x203016b204011cb1, 0x2027221200993210, 0x1da2030094260002, 0x2a63004ba1503207, 0x302823400073221, 0x4e6f03009f30400, 0x1f3430136a23008d, 0x26002a0204008c22, 0x100a020402613400, 0x3eb221015d207032, 0xf3040173b0200103, 0x3025f36002d1b04], fw [0x2be23000cd26000, 0x50203007ba540210, 0xa6200cb250000534, 0xca25002456200, 0xa534100e1214005, 0xba2300d720400413, 0x43029d360006b734, 0x452324015d20501, 0x36a53009e227014b, 0x2200175a62030525, 0x5b620005b6150, 0x1201006bb51006, 0x5734020f23200e0b, 0x2020c2320177214, 0x9435203f534000, 0xbc25200f06150127, 0xa53014a226037234, 0x3722101662040, 0x65a15017b22601f, 0x2a6202a52060123a, 0x51008720604dd207, 0x22a61035821300, 0xe0b0301d62160121, 0xa5100c6302005c73, 0x4017f31301772150, 0x16c232005b734011, 0xca53023630400b83, 0x30010e22000d0225], fw [0xd022100f622101, 0x75a520065a240099, 0x34001a9104005ca1, 0x40105a0400181020, 0x7ba6101a9e1301a, 0x9a52046a22101c82, 0x504e930402cf204, 0x47e32401a9f1500, 0x1d33004062030480, 0x35000f532100c320, 0x700e121501056210, 0x47d20500eb205005, 0xba24006ba2300fca, 0x3104ce23204ff205, 0xde212000821401, 0xa870200bb2040104, 0x21200a53210065a2, 0x30237225007b7130, 0x123730053b340012, 0xb30301ed340004ba, 0x640058321046a205, 0xd4260043f22104, 0x61314009e225016c, 0x21600cd243001031, 0x302a83600281a240, 0x35822102cb330041, 0xa2030291b4000563, 0x2000313040185a63], fw [0x239340016c21400, 0xdc207009534000dc, 0x2060062312028fb4, 0x2fc20500273530, 0x1e823103cb214021, 0xb0301a220403fb3, 0x6002bb34000a9a54, 0x426b4302ef35003, 0xa6a50031d30203c7, 0x20402e5b20011c71, 0x201fd30501cfa230, 0xcb61047e205011, 0xa21303a33020295a, 0x1201d42140098202, 0x1fd340007ba6301, 0x4f22103bf2250280, 0x370012a204042030, 0x4010c21204e03600, 0x3b922600d0226029, 0x6221000cb5100e12, 0x260320a60043b216, 0x4ba350025421200, 0x823120185a130242, 0x35000e4b0302d736, 0x112304006ba240, 0xa9741001f221002, 0xc215028822102193, 0x120197320026c204], fw [0x1cfa53040f34000, 0x7722502c1301003f, 0x330000932501d8a5, 0x1e121000853210, 0xcfa5300c1340020, 0x8a23012d25002712, 0x27004d3210062330, 0x39f350018723200, 0xf0a540241a41007b, 0xb40038da410445b1, 0x3047e20701402240, 0x4635201fca63002, 0x2a60044820700313, 0x2100e073400bf614, 0x148303011f21200, 0xa9a5103e82320099, 0x330043720701ba21, 0x201e1b6103002210, 0xe7a42004b704012, 0x22102dc34001e17, 0x14003222600e0612, 0xcc340047f35000, 0x6622102dda6301e1, 0x101042e23001a434, 0x52fb20016a2070, 0x21a220003f321014, 0x4215003534101a9a, 0x4200d6a540241101], fw [0x10574504af30400, 0x6f22502f5204047e, 0x2060039324007634, 0x100e0a5401277040, 0x1fca530071341041, 0xc2350173a5001622, 0x4000d6a630422350, 0x32d2030105a1600, 0xb232101552210227, 0xa2303a5204017433, 0x1cfa60030da240, 0x3d92040281b03014, 0xf26000fa72305192, 0x3000cb2102dd620, 0x2c9225040c21300, 0x1737000f87340087, 0x204001a220014a23, 0x1fcb2100bf7250, 0x1442140147a03046, 0x710001e422000672, 0x1200e0a530146240, 0x31f350027c35001, 0x452300060353031e, 0x35003a9b03000331, 0x2000c61404832070, 0x13c23200faa5400b, 0xfa65013e25002d16, 0x5200c233200f8a15], fw [0x191215048320402, 0x2a30402e3b6100fa, 0xa630136a54005022, 0x100f8a240105a240, 0x471206001e32001a, 0x32210250a2300e47, 0x6001a22130043221, 0x38f31202c220700, 0x1d31200ff22002c6, 0x36202d1a13046130, 0x401aa31204e6f020, 0x1442160127a51017, 0xc232012a20304ed2, 0x300563250435236, 0x467f0300f0a0200, 0xa6210017a263028a, 0x34201ac332006575, 0x3722604e66400, 0x3d020401a7a50041, 0xc340003722500853, 0x410094302011f205, 0x4a5001a910001, 0x1ca540208a5300fa, 0xa6201a8b04011ba6, 0x5014421700232200, 0x28230013671000e, 0x7a5100f8a2300583, 0x300144210000a321], fw [0x11ba140136a2100, 0x2c21601477130027, 0x22604e6e5000c134, 0x1007e3250458a500, 0x2f9a62025320300c, 0xd220008c203051a3, 0x50011c31201fe312, 0x14e734053230200, 0x9a20601ac22504e6, 0xf400526204004521, 0x201e1b0300dc2050, 0xb835101ad252010, 0x5a250147745006a2, 0x1202b434000e0a12, 0x6e324006122400, 0xb132001a2212004e, 0x20604e0305006d32, 0x5014ea6504435050, 0x3d834002f3204013, 0xd20501b5260046e2, 0x40008215005ca02, 0x28720700ce33000, 0xb13210147a0101a9, 0x50000bc321045620, 0x4025ea5100a83520, 0x227a530063331045, 0xc35000a4312016e3, 0x400dd330017e710], fw [0x28720503a436001, 0x3d204018aa6503a3, 0x36003f537001d221, 0x30189a5104434020, 0x218214036e221050, 0x4303017974501787, 0x23032220403dc360, 0x25ea21017373401, 0xea32100563430012, 0x31003d2a04014ea1, 0x3044340401fe3020, 0x195206017ea2401e, 0xd36001e62150506a, 0x401cc26200ce350, 0x127a24017d20403, 0x6323204a92070147, 0xa24019f2210178a1, 0x401c9260000c7140, 0x175a540173a52026, 0x5220000a31002342, 0x40189a5001d9221, 0x10d2040250a6300, 0x3d22000bf71200cb, 0x342007822404e434, 0x7ba6000c93300, 0x17f232011ca62042, 0x6a6004ac30304062, 0x400c3352011f204], fw [0x18aa140189a2301, 0xa8745000c65000c5, 0x33600ef303002323, 0x54030402092520, 0x8e313019c352018, 0x5a64002d32404b42, 0x2002dda50001c321, 0x390232045222101, 0x81313017ea510200, 0x26201f2a4000bf32, 0x501a7a2404562060, 0x179a140467e02017, 0x8a5200bb32500602, 0x260004310000a234, 0x173a13000723201, 0xda20603b936001f7, 0x24100c2341014ea1, 0x401f3252049d3500, 0x4e6a40038220401e, 0x523200b234002cd2, 0x2700ed3510189734, 0x147a25028520400, 0x14210037ca630190, 0x2070190205000732, 0x403f536001857450, 0x20221203a8370026, 0x22060443f0302012, 0x1300a7321017e713], fw [0x45213011636301, 0x9205005931301a8, 0xa3402cd22501e920, 0x3004021301f97300, 0x189a24048034004d, 0x6330003f21003723, 0x3000543140087205, 0x3bc23201cfa5402, 0x2121602a02050056, 0x232034c204004730, 0x10185a650308b030, 0x137330004621000f, 0xa520037213009c2, 0x21017ea530059350, 0x2ba340013c20502, 0x31b13042e24000ac, 0x2320032215003f31, 0x40179a150178a530, 0x11e3120031234006, 0xba610175a6000033, 0x5200772260173a14, 0x531004d233003, 0x23350049d3400236, 0x32102f9b03032d20, 0x701e4227002a2130, 0x7e34304ad212002, 0x9212000ca2103c33, 0x203a6a6101b3a04], fw [0x1c2312043520402, 0x8a5100c02140067, 0x2130251260014034, 0x1006232000657300, 0x4ba60041a20400f, 0xca6001e8207024b2, 0x5001f273100d2343, 0x1b2a51007ba0104, 0xa92040524305006c, 0x31302d8204000823, 0x201fca5402593320, 0x63321023e26001a, 0x8a35023621601a7a, 0x530234212005b220, 0x1e173401f2a4200, 0x1735004e6e02025e, 0xb010205342023627, 0x3028030400123210, 0x4b520401fb20400f, 0x5331000220500ac2, 0x1400f071401a6313, 0x3ca232004322000, 0x4e212005c61600c0, 0x2320509b2000f071, 0x2005d313016e3700, 0xbfb2400ec20404b, 0xa340044420401c73, 0x202053520340205], fw [0x77220, 0x44820503d2a0501, 0xd2a1300e470401a1, 0x33200b83210006b4, 0x301cfa2101f2a530, 0x16b20500e4750039, 0xe2430210734006b6, 0x500179a030032231, 0x3a5203028030601, 0x424300d02200079, 0x2120071340003d32, 0x1010b33400742130, 0x2c23200b7340007, 0x2214006b61401523, 0x51011ca5201e1a53, 0x2e7340042136000, 0x23221022974000f9, 0xb2000aa206015520, 0x401e1b0200272270, 0x6d204006c210049, 0x320303ab20500793, 0x1401d8a61006f210]]
def PTl7 : List ℕ := [fw [0x3f616001da6300, 0x1e74500141000014, 0xa700020a70002650, 0x2001ca04001fa650, 0x15a04000e721000, 0x6060001b70001ea, 0x76003ee50001ba53, 0x50000021a5100, 0x1aa64000aa07002a, 0xb400014a210001b5, 0x33100002ba730, 0x187030003000002, 0xd1020006b51002b2, 0x3000ba600034740, 0x5b63003860300, 0x21a310041e50001c, 0xa030004b510028a5, 0x20027a510043e600, 0x20000021714002, 0xa210013b200040e, 0x2000bb700046a60, 0x3b53000100000, 0x32b40001b, 0xa52003ee03002eb6, 0x1000aa03001aa630, 0x2b2040043e20001, 0x12030019a740044b, 0x700032f600002b41], fw [0x6605002ea6300, 0x2fa51000bb13002e, 0x303002da41003ab5, 0x1fa24000ab630, 0x46040011a21002, 0x4a250041f030023a, 0x520016e030022734, 0x1ea150026f0200, 0x2640500116210032, 0x740003ab300021a2, 0x3003da030022a510, 0x37130032a50002, 0x51000026e630024a, 0x51001fa23002ba63, 0x602001ea1400, 0x29a40000a2210011, 0x3130024a31000da5, 0x800000217340, 0x2ea730024714001, 0xe626002d104003cb, 0x300009b520020723, 0x7a400021b6000, 0x3570300070000015, 0x204000e740002da5, 0x10020100001e7210, 0x2b6070021a65002, 0x4730001f73400286, 0x20008b530020a54], fw [0x26a540024a6400, 0x23a640016e02002e, 0xb710003a61002fa4, 0x100056150036f030, 0x41f500041e03002, 0x2a6400321050036e, 0x40003d6040032e40, 0x29a21001870500, 0x32e640011a040016, 0x100000c707001420, 0x5002b606002e6140, 0x28a030002500002, 0xb6040043e500024a, 0x630003b510009705, 0x46a500031a1300, 0x2060300257140002, 0x1040043f50002161, 0x40044b6000397020, 0x28b60001f604000, 0xdb5200206130022a, 0x630041e020039a40, 0xb0000025a2500, 0xcb130016e400014, 0xa05002da50002aa3, 0x2f104000a0000, 0x21a240046604002, 0x473400237140005a, 0x710020a63000eb30], fw [0x28a630027a6200, 0x35a5200267030004, 0xa0500062210026a6, 0x3000a20300146040, 0x32f520026e53004, 0x1100002873100277, 0x230013a400040a50, 0x32e420032f4000, 0x316050035b600036, 0xf500028a540027a5, 0x40013a20000e3400, 0x110000022a20001, 0xe20400132120003b, 0x50000aa21000b221, 0x37b03000fb6000, 0x33a630040f400008, 0xb10000e000003ef0, 0x20015604000eb500, 0x62030032502001, 0x1b130003b700025a, 0x640019b200031a73, 0xe3210019a2000, 0x10b530024614000f, 0xb42000eb23000b10, 0x43e3000071030, 0x466030026e65004, 0xe40003ab7000087, 0x400019a400011a06], fw [0x13b70002c72100, 0x19b700010a70003c, 0xb50000e730003570, 0x2002da4300036130, 0x3d2040010605001, 0xf1000029a630003a, 0x5000241000032e50, 0x19b50001f70300, 0x12b23002fa020026, 0xe540039b60002c73, 0x40026e5000112040, 0x5721002b741002, 0xab50001f204000a7, 0x4001f2030036f12, 0x42b60002ca5200, 0x286040040a600031, 0x204000eb700028a6, 0x10027a63002a7230, 0x2ba650029731001, 0x1607000460300146, 0x5003c1000036e42, 0xdb70002110100, 0x22b600035a600026, 0xe12002aa54000470, 0x3003d60300256040, 0x23a60000a207002, 0x9a54002eb5000106, 0x30022b200019b40], fw [0x47a60003820300, 0x3d6060010a040004, 0xa730016e51003120, 0x70013320002ba070, 0x2eb700019330000, 0x3a710016a5000002, 0x10036e50000eb40, 0x3ee020003a7000, 0x2ca640015a060042, 0xb700033b700002a6, 0x20029621002ba710, 0x3f7050006603000, 0x1a720000a2100160, 0x18100002ca70, 0x24b50000da3000, 0x97060011a050030, 0xb700013720002aa6, 0x3000ba70000fb500, 0x13000001e705002, 0x9a61000b62100116, 0x5002e7140033b03, 0x26f42003120300, 0x32405002ca630024, 0x1010015b63003f10, 0x2ba7400112060, 0x14b530013b52003, 0x1a06002ea65000fb, 0x40000eb210032e13], fw [0x34723001270300, 0x2a1000024b700033, 0x7450025b700020a4, 0x327230032e150, 0x9a030040f02001, 0x1a07002532100303, 0x3000132150041f02, 0x2fa52003174500, 0x16f03001ea040039, 0xb400033a61002630, 0x30032a5400367200, 0x8a240030731000, 0x8a300032f12003cb, 0x600018b030024604, 0x31a760007a6100, 0x2e7040030a540032, 0xf030047a40000210, 0x60014603002ea740, 0x1e603000db60004, 0x2b300012a5000283, 0x3100006070000704, 0x364010017e5300, 0x32e230004a70002d, 0xa520031205001830, 0x3000310000466500, 0x6a230015206002, 0xfa4300287030036e, 0x530005a24000da10], fw [0x34a530037a5200, 0x36e6000083400028, 0xb700033a750032a1, 0x30039a6000161010, 0x146210012603003, 0x67230016401000e3, 0x300035713000ba74, 0x36e510031a1500, 0x8a700019a500023, 0x1000032e530013b6, 0x1e707002ba030, 0x14a600010a03000, 0xaa740030a61000c6, 0x60036a140021604, 0x197300035a5400, 0x47040012a700009, 0x1000019b600036f5, 0x20026b020034a520, 0x2b3410005706002, 0xba040033a740032a, 0x1200396020000705, 0x41703001160400, 0x2cb6000165060031, 0xa140007106003371, 0x300007060030a630, 0x39b50001f603003, 0x6e2300356020047a, 0x7000316040002720], fw [0x36f20001fb5100, 0x37a640022a700002, 0x103003a7400013a3, 0x397230010a740, 0x16e65000fa73000, 0xeb60000ea74002c7, 0x4003eb030026100, 0x2ab60000710100, 0x32e540003b610039, 0xa540025a500036a5, 0x30035a6300102040, 0x44b300003a51004, 0x76030036e13003e5, 0x56270045705, 0x19a300019b3000, 0x29221000db500000, 0x60100387140021a7, 0x10038a0500257030, 0x36a520015606002, 0x3a7000031010003a, 0x600003b200016a40, 0x1fa04001210000, 0x37714001fa030038, 0xa250033704001640, 0x2001120500171030, 0x2102000da73002, 0x1b30000b6010018b, 0x70000ca240016405], fw [0x6a71000db2000, 0x26f40003aa600006, 0x7040005a730006b3, 0x100165010039a630, 0x2eb03003b734000, 0x4a610005605003ab, 0x60002bb410007102, 0x287040003a2300, 0x2730003ef500040, 0xf50000ca21000370, 0x4000210500435000, 0x3a7410036e14003, 0xba05000da2000117, 0x4000d2120001a60, 0xa73000420500, 0x3aa650001b200039, 0xa620040f30004274, 0x60400222200, 0xd7300032f23000, 0x1b600022b5000033, 0x210021b510011207, 0x38a64002572100, 0x3d1000030b300020, 0xb410009607003770, 0x30018a6000236030, 0x24a71003eb02000, 0x5a700025b500043e, 0x40002e3040011a74], fw [0x6705002270400, 0xca040013a700019, 0xa60000ea40003610, 0x3ee04003da650, 0x12a740015603000, 0x6a6100047050005a, 0x13003ba640017e41, 0x236040016f6000, 0x4a210040500003c, 0x7210024a30000ea7, 0x20009a72002cb300, 0x3a630003b60001, 0xf6210003604003a6, 0x100016f400037b60, 0x1000016e4200, 0x8a73003ca540007, 0x1040002a510032f5, 0x1a500000a630, 0x17f310014221000, 0x221003ba630008b, 0x40003d2030010100, 0x102030036f2300, 0x3aa24002aa700017, 0x5030024b51000360, 0x30016f120005b210, 0x356030030b60000, 0x27100037704000ea, 0x30002b205003ee60], fw [0x1e7040040e4100, 0x2b605003ef60003e, 0xa540029a60001664, 0xd740003da240, 0x457030016503001, 0x6106000a705003ee, 0x140018a740014a03, 0xda12003810000, 0x14704000ca73003f, 0xa240030b50000372, 0x10024225000c1000, 0x3aa41003ea53000, 0x46050043730000ba, 0x630026f600009a62, 0x3b21000920300, 0x36b400008a500047, 0xa500026e60001b61, 0xb705000aa230, 0x447040006604000, 0x8a63003ef03003f7, 0x450016a620045b03, 0x2e100001060600, 0x15a240038a600013, 0xa5000036140014a7, 0x4000aa06003e7340, 0x13a73003ee51003, 0xd714002c3210008b, 0x210045b040010604], fw [0x20a50000873000, 0x1e1000001a400010, 0x6210009704003c32, 0x100337050040e430, 0x291000041e62002, 0xcb2100371000019a, 0x1300087210001a20, 0x18a70000170300, 0x16f6300133500016, 0xa61003aa61003e40, 0x38604000db400, 0x11a230018704002, 0xab4100156050021b, 0x700029b42000d330, 0x10a23000fa6200, 0xea6300006210040, 0xe620041a13000da6, 0x2002eb60000ca630, 0x137500041e53000, 0x7b30002ab70003ee, 0x6200226040033703, 0x8b30000ba2300, 0x2b206000a707002d, 0xa60000d720000aa1, 0x30046250003a3410, 0x142030021100002, 0x7720003fa25000f1, 0x171060026f03], fw [0x16103001520700, 0xd21300213500029, 0xa300001a620000a7, 0x10006734000c2210, 0x1ba400005745001, 0xb1060004734000da, 0x700023a500020621, 0x15a070006a6500, 0x37140041f420005, 0xa160043e54000660, 0x70004a250042b500, 0x2723003d605000, 0x3a650031a040043f, 0x3000017230000714, 0x9603000aa0400, 0x30a72001f6060002, 0xa540017101001ca7, 0x30011a6300246250, 0x1a540000a65004, 0x4000040f320041e, 0x540016e620010a63, 0x43e620007a5000, 0x1ba620004b60000f, 0xa520018a71000ea5, 0x3001aa73000a6210, 0x161020022620003, 0xef34000671400457, 0x13000b604000c705], fw [0x365000017a5000, 0x6a740031a070020, 0x7030005a75003fa0, 0x30007a5100097070, 0x4a640016104000, 0xdb300016e600013b, 0x500016e610015a05, 0x16030003a2400, 0x21a730009734000a, 0x706003e100000a20, 0x60015a730020a720, 0x373030016f65001, 0x4a630013a62000d2, 0x1400087410009a65, 0x11100001fa7300, 0x6a730030b420001, 0xa630000a74000070, 0x30005a7400046210, 0x1ea240007712000, 0x5321000370300171, 0x20004a630031a03, 0x8a650035a7000, 0x26b030012a630040, 0xa410003610002470, 0x4003ab410043f420, 0x14b700007a43001, 0xf6050024a5000107, 0x5000c2040029a50], fw [0x15a030025a7100, 0x3cb700043f200013, 0xa60000aa240016e1, 0x2000d73400397030, 0x35b50002b100001, 0xeb210017a40000c7, 0x4500175010030b40, 0xda650009a7400, 0x30730000ca61000b, 0x7450024a730023a7, 0x10036f400037b700, 0x165020015a13001, 0xb1020010221000a7, 0x450008a710022b30, 0x14a23000b60300, 0x13a120032e60000d, 0x320000ba21003f70, 0x60026e020022a730, 0x7a52000c607003, 0x5b700018a2300083, 0x21003cb210008100, 0xaa160009a7300, 0x7070024b600012, 0xa530031a05000d34, 0x347100022b700, 0x151000017104001, 0x52050008a7400186, 0x30046a700009605], fw [0x32f20001aa6200, 0x11000008b60002b, 0xa050033b60001174, 0x5001e7060005b700, 0x57050036f60001, 0x741000da14003a1, 0xf730000e741, 0x39b41004510000, 0xa6060011a61000c, 0xa750005704002eb0, 0x40042b41000aa050, 0x423400010a65000, 0xfa54000ea520032e, 0x30019a72000c604, 0xba65001b10300, 0x38a030036e030039, 0xa7000265000022a3, 0xaa2500156070, 0x40100000da13001, 0x7f41002b60300006, 0x30015203000ca74, 0xea60001fa7000, 0x107030018a630017, 0xe310043f400021b5, 0x2ea5000232210, 0x16f420011603000, 0xc6210022a50000ba, 0x64001f2210008a40], fw [0xa6050045b6000, 0x117030020b400031, 0x607002e703001ba4, 0x10033303001aa520, 0x46020008330000, 0x8a6100312060011a, 0x250026f500008b50, 0x2ab30001070400, 0x10a210020a60000f, 0xa600016f500016f0, 0x2000ea6100162400, 0x321000016404002, 0x1750003cb400037b, 0x5000006050021a60, 0x38a700020b5200, 0xba030016e530012, 0x704000a2040011a2, 0x400453030019a620, 0x43f600026503001, 0x92130019a700041f, 0x40001da620011606, 0x10a24002570400, 0x39b70000fa63000e, 0xa640011713001ca0, 0x20010b70001b1040, 0x41f600045304002, 0xcb70003621400021, 0x10039a50001ba51], fw [0x366140017a4300, 0x22a620032e200016, 0x7230031100000ea5, 0x17f5100264000, 0x1ea73001e703001, 0x57450016e54002cb, 0x500042b400014741, 0x41e40001373400, 0x18b600035a400021, 0x7040016a41003fb7, 0x15a160016f520, 0x25b210014a25001, 0x3a150035a5000471, 0xfa30001e615, 0x12741003a34000, 0xda6000287020026, 0xe420046100002161, 0x236210012a520, 0x16e230026f13002, 0xa610023b5100421, 0x22a600028a60, 0x3da04001fa2100, 0x16500002aa720024, 0x3300026f230029a7, 0x5606001ea130, 0x23a21001da52000, 0x66060006707001ca, 0x620028203000c605], fw [0x25b600026e2300, 0x17a5200246100023, 0xa5300042210028a7, 0x18a2400415000, 0xfa500006621001, 0x6a53000a6030022a, 0x520015a75000b605, 0x28a50002610300, 0x28b500031606000b, 0x7040014a610040e3, 0x13a640016e430, 0x323400006a03000, 0xa1000003210000a6, 0x40025a630041e60, 0x40f60001874500, 0x4b7000202210027, 0x10200061000012a6, 0x10016a52000e1000, 0x396030045704001, 0x5a740040e50000da, 0x400018a61003f703, 0x56030011a0300, 0x14a640013a630021, 0xa610023a63004310, 0xf330002ba060, 0x57030012604002, 0xa510017e5400382, 0x50012a64001fa61], fw [0x3ef04001c73400, 0x44100000a6070026, 0xe03001da540044b5, 0x16f23001b7230, 0x164000031603002, 0xaa40001a7340019a, 0x73001ca650038605, 0x26a52001122100, 0x2e1010027105001e, 0x2150004a600017e4, 0x3000b20300325000, 0x3f7040006a21000, 0x56040028a620027a, 0x61000c603003ab40, 0x16e410035b4000, 0x19734002fa500008, 0xb700004100003010, 0x2c1000001a700, 0x19a65003da70002, 0x4b300025a230012a, 0x600018a250026105, 0x27103003ea5100, 0x36e20000a2050026, 0xe140040e600026a6, 0x20044b51001e3210, 0x2b207002d702002, 0x86030026f160013b, 0x40001e6170045b70], fw [0x13b300, 0x5100000fb30002, 0xea510016e500001b, 0x400000b530026e40]]
def PTl8 : List ℕ := [fw [0xe540000a4300, 0xf510000e120000, 0x4040000e52000050, 0xf410000e310, 0xa400000501000, 0x1040000e630000a, 0x500000f650000e02, 0x1020000e6100, 0x1010000e300000, 0xf620000e100000f0, 0x2000050200001060, 0xa610000e41000, 0xe400000f3100005, 0x30000e500000f10, 0xf500000e6500, 0x40100004050000, 0x1030000403000050, 0x60000e5300000000, 0xb300000f64000, 0xf4200005040000f, 0x320000f530000f52, 0x4020000e3200, 0x5050000f630000, 0xf430000f54000040, 0x60000e6200001000, 0xf600000e64000, 0xf400000e5100001, 0x500004000000f61], fw [0xf120, 0xf300000e43000, 0xe600000a520000e, 0x420000a510000712]]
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
theorem h_2_0_9 : span (Z 2) 9 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 9 0 = true := h_2_0_9
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_8 : span (Z 3) 8 60 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_20 : span (Z 3) 20 48 = true := @span_join (Z 3) 12 48 8 h_3_48_12 h_3_60_8
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_0_68 : span (Z 3) 68 0 = true := @span_join (Z 3) 48 0 20 j_3_0_48 j_3_48_20
theorem z_3 : span (Z 3) 68 0 = true := j_3_0_68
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
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_2 : span (Z 4) 2 312 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_26 : span (Z 4) 26 288 = true := @span_join (Z 4) 24 288 2 j_4_288_24 h_4_312_2
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_122 : span (Z 4) 122 192 = true := @span_join (Z 4) 96 192 26 j_4_192_96 j_4_288_26
theorem j_4_0_314 : span (Z 4) 314 0 = true := @span_join (Z 4) 192 0 122 j_4_0_192 j_4_192_122
theorem z_4 : span (Z 4) 314 0 = true := j_4_0_314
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
theorem j_5_960_72 : span (Z 5) 72 960 = true := @span_join (Z 5) 48 960 24 j_5_960_48 j_5_1008_24
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_264 : span (Z 5) 264 768 = true := @span_join (Z 5) 192 768 72 j_5_768_192 j_5_960_72
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_1032 : span (Z 5) 1032 0 = true := @span_join (Z 5) 768 0 264 j_5_0_768 j_5_768_264
theorem z_5 : span (Z 5) 1032 0 = true := j_5_0_1032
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
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_2280_9 : span (Z 6) 9 2280 = true := by decide +kernel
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
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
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
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_33 : span (Z 6) 33 2256 = true := @span_join (Z 6) 24 2256 9 j_6_2256_24 h_6_2280_9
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
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
theorem j_6_2208_81 : span (Z 6) 81 2208 = true := @span_join (Z 6) 48 2208 33 j_6_2208_48 j_6_2256_33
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
theorem j_6_2112_177 : span (Z 6) 177 2112 = true := @span_join (Z 6) 96 2112 81 j_6_2112_96 j_6_2208_81
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_369 : span (Z 6) 369 1920 = true := @span_join (Z 6) 192 1920 177 j_6_1920_192 j_6_2112_177
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_753 : span (Z 6) 753 1536 = true := @span_join (Z 6) 384 1536 369 j_6_1536_384 j_6_1920_369
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_2289 : span (Z 6) 2289 0 = true := @span_join (Z 6) 1536 0 753 j_6_0_1536 j_6_1536_753
theorem z_6 : span (Z 6) 2289 0 = true := j_6_0_2289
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
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1308_12 : span (Z 7) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1320_12 : span (Z 7) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1332_12 : span (Z 7) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_1344_8 : span (Z 7) 8 1344 = true := by decide +kernel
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
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_24 : span (Z 7) 24 1296 = true := @span_join (Z 7) 12 1296 12 h_7_1296_12 h_7_1308_12
theorem j_7_1320_24 : span (Z 7) 24 1320 = true := @span_join (Z 7) 12 1320 12 h_7_1320_12 h_7_1332_12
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
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_1296_48 : span (Z 7) 48 1296 = true := @span_join (Z 7) 24 1296 24 j_7_1296_24 j_7_1320_24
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
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_1248_96 : span (Z 7) 96 1248 = true := @span_join (Z 7) 48 1248 48 j_7_1248_48 j_7_1296_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_192 : span (Z 7) 192 1152 = true := @span_join (Z 7) 96 1152 96 j_7_1152_96 j_7_1248_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_1152_200 : span (Z 7) 200 1152 = true := @span_join (Z 7) 192 1152 8 j_7_1152_192 h_7_1344_8
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_584 : span (Z 7) 584 768 = true := @span_join (Z 7) 384 768 200 j_7_768_384 j_7_1152_200
theorem j_7_0_1352 : span (Z 7) 1352 0 = true := @span_join (Z 7) 768 0 584 j_7_0_768 j_7_768_584
theorem z_7 : span (Z 7) 1352 0 = true := j_7_0_1352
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
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_72 : span (Z 8) 72 0 = true := @span_join (Z 8) 48 0 24 j_8_0_48 j_8_48_24
theorem z_8 : span (Z 8) 72 0 = true := j_8_0_72
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (52 : ℕ).testBit i.val, fun i => (53 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107573__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107573__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145145459305809704910848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277113538857145145459305809704910848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107573__k10.upper, PEqualNP.Outside.V_meta_107573__k10.lower⟩
