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
namespace PEqualNP.Outside.V_meta_104187__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffeeeeee) 64) 0xfffff0f0ff008000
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
def rowsT : List ℕ := [1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 64, 64, 68, 68, 68, 72, 72, 72, 72, 76, 76, 76, 76, 80, 80, 80, 80, 84, 84, 84, 84, 65, 66, 67, 36, 37, 69, 38, 70, 15, 39, 71, 24, 25, 73, 26, 74, 15, 27, 75, 28, 44, 15, 29, 45, 77, 15, 30, 46, 78, 24, 48, 25, 49, 81, 26, 50, 82, 27, 51, 83, 28, 52, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 48, 96, 37, 49, 97, 38, 50, 98, 39, 51, 99, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 65, 66, 96, 69, 70, 100, 73, 74, 88, 104, 77, 78, 92, 108, 81, 82, 88, 112, 85, 86, 92, 116]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x44449e38e38e39c7, 0x7ce6e6a0000071c, 0x71c71ce381e73735], fw [0x88892fc0fc0fc1f8, 0x3c4f8f8c000007e0, 0x7e07e0fc1e07c7c6], fw [0x3, 0xc3c38249249ffe00, 0x3ff20ff1e1e1c000, 0x7ff001ff807f8], fw [0x1, 0x13fc0fff00024a49, 0x7ffff20001fe07ff, 0x800000001ffff800], fw [0x3, 0xfd100492492fffff, 0xc894b001fe000000, 0x7ffffe0000000], fw [0x2, 0x22224ffffff49492, 0x912004b0000007ff, 0xfff8000000000000], fw [0x3, 0xfffff92492492124, 0x2209494ffffff800, 0x0]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 42
  | 5 => 300
  | 6 => 1462
  | 7 => 1114
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffa72476e5]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf6423712f108ef28, 0xec59bfc1ec389b56, 0xda82563bd7a522af, 0xd615f48dbc0001e3, 0xb2964940b2478250, 0xb1abf3f5afaf5c0a, 0xabd3e210a7e24c3a, 0xa7078230a00d0e08, 0x9739e9dc9527ea73, 0x8ad7ee187ec2bad2, 0x74bc15d96e956829, 0x6a103fe05803edb2, 0x4f273e324e4bdfe7, 0x49e8cce1475209bc, 0x40cca0bc3a332d2e, 0x3901147420481613, 0x1d5c37e91a7ec01c, 0x18a1daca16444f5c, 0x16225cb412a981ea, 0x126e922a11edd184, 0xfcff6460bd547db]]
def HTl5 : List ℕ := [fw [0x26e9a4cc2667faba, 0x2517da112511e4ab, 0x24f6b5a624b4db3a, 0x2382e895218f6006, 0x216747cd2140dfa4, 0x21204ed520d3372e, 0x20a0bdd6204e99cc, 0x1f0539071dd4c8bb, 0x1db939911da8ec07, 0x1cf9df771c6ec6de, 0x1c143fc01b7d6406, 0x19ba081219b23577, 0x199233c1194b10a3, 0x183d336917f92b5a, 0x17c1ccf716c94c3d, 0x16a62521167184ff, 0x15def75514b6f150, 0x13fd5abe1233560b, 0x117d8494111ebbb4, 0x110358340f8333e8, 0xf5885ee0f0b3e3c, 0xd3915e50ceec926, 0xc67d4820c46b017, 0xba2ef060b166192, 0xa3b71190995523d, 0x87be7990856ec6c, 0x8285d2d0798ba52, 0x5a8a1ee05409c94, 0x51f782904b045b4, 0x3106db402e569f3, 0x28c91c801699f8b, 0x115849a00b6edb2], fw [0x5e95ff7a5e471244, 0x5c81b6915c050509, 0x5ac8368e5a4e5b3e, 0x5a3c76615a08f06d, 0x59bdb242597b7d12, 0x586f8d0c5803edb2, 0x5753606956e06212, 0x56991d4355eec32b, 0x55c42c385294d175, 0x50b2f4764ebcce1c, 0x4eb6f1424e9972b9, 0x4ca1b86c4b39421b, 0x4b15d20b49f32d3f, 0x49b5b188498d8f6f, 0x48dc5bb4476e2f75, 0x45a769a845168976, 0x44f9b47140d4bbe7, 0x4020081940140cd7, 0x3fb7a67e3f81f2a6, 0x3f545cc63ebe1dbf, 0x3e1eab703d2a31d5, 0x3d11f15437aa5e2b, 0x36a3e511366a3171, 0x35971d9535571202, 0x34bc5088325c7fa6, 0x30f1ab433091b703, 0x302bfa5e2fc49aaa, 0x2f4ad4f32e546ce3, 0x2ca3d2942c7011a4, 0x2b2a31512a30c39e, 0x288abf75287aa6de, 0x27b85045276fe78a], fw [0x96f1d9df9649c073, 0x95faf983947a9b28, 0x90b74f4c90455ce6, 0x8ff7f6f78f2ca348, 0x8f12a5d48dfd7012, 0x8de165908da9c9e8, 0x8c39c01d8beb70a9, 0x8b4aa26b8abaf963, 0x890df8dc87a6d9a1, 0x86df74648512882f, 0x84b1957482929bef, 0x82849d9d80fdcaea, 0x805f4676802de834, 0x7d5c7fc27c57c869, 0x7bdacd147bcc6353, 0x7b0e80d4794a8ae6, 0x782f20f4779ef0c2, 0x76653f6375e0de11, 0x721c7fa2711f8b79, 0x711754a66e5a2c0a, 0x6e29a9c56e0bbaf7, 0x6decbafd6d4591b3, 0x6d0fd07a6ad9d06a, 0x6a5f955c6a3c5a9f, 0x69876760695febe4, 0x68f5dc1a673d3791, 0x66034a696597c25c, 0x65769df164e7148c, 0x6482c7d16463413e, 0x63dbf0bb618f2be8, 0x609d8d015f7bae70, 0x5f3d86b25ea57c6b], fw [0xccd8ea3ecbb8c654, 0xcb7ff835cb4ec0bd, 0xcac52534ca0c013c, 0xc9926448c7dc4788, 0xc51cb219c4ca22bd, 0xc3ac9a75c2a1909c, 0xc22a2068c1f99e23, 0xc188d3c8c0ee088d, 0xbf8cd5f3be82b2b7, 0xbdb601e7bda311dd, 0xbd8b5f73bcc46300, 0xbc9a32a6bc0001e3, 0xbb9af6f3b87e8f45, 0xb70feae5b6e67b90, 0xb6a40b8eb5c55dda, 0xb5c531f5b5a40d8a, 0xb5961f8bb55ae59d, 0xb543bcc6b3c8c5ef, 0xb331afeab30d7b10, 0xb29ffd7bb27570c9, 0xb26a3c42aee4d492, 0xadc71a9dab031197, 0xaac30cefa8d609f3, 0xa7904d34a7098d77, 0xa5b4656ea50c4e0a, 0xa3df1e3aa0af2fcb, 0xa09db2e29f2d3e50, 0x9e75e6319cf96ba5, 0x9cd437d29b86423f, 0x9b72792e991ea1a6, 0x98ed9ae698e8522f, 0x97b44dee97932983], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe602fdcfcdf70db, 0xfbd2df94fb7829d9, 0xfb3fa53dfae2d8f0, 0xfa9cbc30f6cc2258, 0xf579df24f5364a88, 0xf51db290f50f282e, 0xf42650e9f0bf8205, 0xef56369deefa67ca, 0xed88ea5dec8d5750, 0xec8534d7ec4aa6d8, 0xeb746f06ea1e11e8, 0xe83c7e45e7f56d5b, 0xe78c69cbe779d55b, 0xe6957c14e554e88f, 0xe4cc2c02e2aa7afd, 0xe2a36c45e0dd4d0f, 0xddf9ca74dd80dafd, 0xdd3d5864dcb78346, 0xdbc6f195da82563b, 0xd87e9e68d55e2e11, 0xd3f62679d351f0dc, 0xd145dc71d0342b6a]]
def HTl6 : List ℕ := [fw [0xa01b1f309f6ea5b, 0x9ba37800993a1ba, 0x978845d09414585, 0x93ef08e093e99f7, 0x9345f4c09095a22, 0x907b54e08407dde, 0x836ab9e07e241ea, 0x7d51ea807c6de6a, 0x7a4b00e07778af4, 0x771c91e075bf1a7, 0x715e13e05cec472, 0x5ba492f05578569, 0x5540d37053da898, 0x52e3b58050b72d4, 0x4e7c75404d04fa4, 0x4af2b39049201e4, 0x476e0a404543509, 0x449900604495a05, 0x43e195b0439603c, 0x4303a8003c7d9c1, 0x3aaad6403aa08bc, 0x380702d0361ad50, 0x3542597034dc9e0, 0x331632b031dac17, 0x319db5903106db4, 0x309d3ed0307285f, 0x2d4137902769f6d, 0x21c44d8015c633a, 0x13ee811013e4aee, 0x12fa43c00f8dac5, 0xa3b7f100223e11, 0x1d76ff00087412], fw [0x13e1013613548016, 0x13270627131f5073, 0x12f5d59312982837, 0x1288c30a12668501, 0x12447dbf1233560b, 0x11f7363c11cc7909, 0x11b98f2711b69b97, 0x11b3b1301118ac9f, 0x10bc8d0510a82912, 0x107d8e48105749c7, 0x103ffbbb1039238b, 0xf8b2fab0f3e6890, 0xf0d375e0efe2fdd, 0xedda8840e93f0a2, 0xe64243a0e455b62, 0xe3e3a710e26f3b7, 0xe261aee0e03aac8, 0xdfc52ef0de08c9f, 0xdb89dc30db5f235, 0xda808030da347a0, 0xd89a8ce0d2d1b0e, 0xd2260b50d051ef6, 0xcdb71e60cae019a, 0xc2e1e110c06360a, 0xbfb49f10bbfc4a4, 0xbb343c50b830b73, 0xb74a44b0afc538a, 0xaeb4c550aa614a2, 0xa98c3e20a937234, 0xa80b1c20a742b04, 0xa714b000a1de2c2, 0xa1a20740a149e91], fw [0x20d8081920bb91de, 0x2033c27a202da9a5, 0x1fe8d2d01f69785a, 0x1f1631861f0a2a77, 0x1eac650e1e9aba13, 0x1e94ec171e849089, 0x1e083d3d1dfb204b, 0x1d602c8e1d3f65e6, 0x1d3e9f0a1d0d6912, 0x1cbb2f491c38a7ba, 0x1bb5d9871b6949c2, 0x1b4f3f281b2a90cc, 0x1b1826f81ad2a62e, 0x1acb2fcb1aa878c1, 0x1a8420461a643836, 0x1a5d92641a1da8a4, 0x19ffa16819e92863, 0x190b343b18d4e4c4, 0x18976020184e0ba4, 0x17b6b5de1768cb89, 0x1728745416f53b40, 0x16cd76b916a4a367, 0x164ea09716376e40, 0x161170d6160ff6d9, 0x15fb7efd15b7b671, 0x15ab1d601599ec16, 0x151cc21914fc7c64, 0x14ef990614ccf469, 0x14c7590814bc953b, 0x14b07bc9147cbfc7, 0x147cb93214729a0a, 0x147119241427dc49], fw [0x2af128332ad83b4f, 0x2ad1af8e2ab56c74, 0x2a9a38252a931481, 0x2a562adc2a2e5465, 0x2a2a2fb82a291d06, 0x2a10b27a29ff2d2a, 0x29e316fc298a7332, 0x2914a61028d73380, 0x28a891c028a11b36, 0x28531e1b2845f144, 0x2845d97a282cd11c, 0x280209a12773e1f2, 0x274c29892743ef7c, 0x273bf5f726fae5f4, 0x26cfa4db26b9dc93, 0x2691f580268e7cd1, 0x267e4b7f2673c252, 0x26314271261a77be, 0x2604b40b25d5a5f4, 0x25d15bff25682ca7, 0x25133ecc2513020c, 0x248f5670243e6e50, 0x239b6e30238d2e8a, 0x2368161f234fed71, 0x233edf1323211479, 0x23171e9d22db01e7, 0x22b58cfc22aace74, 0x229d4ab6221f8946, 0x21f55f8421f46b9b, 0x21c0e8af21b73671, 0x216f471220f97507, 0x20f6628720e0ec4c], fw [0x345cc662340f6f06, 0x33f7c2c733a63168, 0x3361e77e332a22a0, 0x32e8e74032de758e, 0x32c17bc032b6fc8d, 0x32a6ccf5329646cd, 0x3221a2e331dc2bf0, 0x31c1cb8e31733b63, 0x314806e9313cac28, 0x311c6ae33116b227, 0x30d89e4630d1a9bd, 0x30ab28a63090cee2, 0x3061a15030552f9f, 0x3027e9f7302195bd, 0x2ff1265b2fe6035c, 0x2fd3c6162f7e6e70, 0x2eea8f402ee2fa87, 0x2ed5fe4c2e7ca281, 0x2e6826212e5f98fc, 0x2e3fa44f2dedaee4, 0x2d811e8a2d665d6b, 0x2d2d36c42cfcdde2, 0x2cd556ee2ca9af87, 0x2ca4295a2c9d5cef, 0x2c91a2992c88c83a, 0x2c6301112c5ed535, 0x2c2bc59b2c1a9838, 0x2c1290312bde8e54, 0x2bde00162bdac7e5, 0x2bcbadf32ba83edd, 0x2b8fb6222b89ed74, 0x2b62b0892b2c3c98], fw [0x3edcdc143e82fdb9, 0x3e65c75e3e540251, 0x3e50f8fc3e1682ef, 0x3dae7aed3dad2ac6, 0x3d59256e3d1db940, 0x3d1c128e3cc3babd, 0x3c3b5d723bf6d0bf, 0x3bb8d0683b7a9033, 0x3b74cde13b682303, 0x3b5ddf413b0a21d9, 0x3b08b4413aecd39e, 0x3ae370a43ac6d663, 0x3aa2c0ff3a93d945, 0x3a89b7733a733b77, 0x3a2f345f3a1d629f, 0x39f9470b39e02e66, 0x3955b2ef394f2b6b, 0x3947ac743941d954, 0x388951d638682d6b, 0x3816f4773815a50f, 0x37bbbf6b37b00e4a, 0x377f7881375b2df2, 0x3754330c37432ef8, 0x370d9f0b370be6e8, 0x36f9aa6836e38e4f, 0x36d3842236cd8917, 0x36cc570436c78f57, 0x3692c99b3660416d, 0x35755612355c06a0, 0x3556e666350f4905, 0x34f5fb9c34dec7c4, 0x34d8f98e3464e8db], fw [0x4a5d842a4a5c7a53, 0x4a2e05724a06199a, 0x49ea681f49e18210, 0x49c0d38d49aeaafc, 0x499cdaec49224589, 0x490b217548a7cbeb, 0x4856c80048363f04, 0x482d554947f8f646, 0x4734a1c446a851a9, 0x4698b6b6468a1004, 0x45ace371458870d0, 0x45805452457871f1, 0x4557a8ec454a5dd4, 0x45453d594542a31b, 0x4538252944f6c8ef, 0x44ef82c444b62766, 0x44994201447d5123, 0x4462c842443e307b, 0x43e83b5443cbc08e, 0x43c621cd43c5515f, 0x43b3800d430df479, 0x4301f4de42e5eda5, 0x42d1073842a561d8, 0x427a8ac2426de43f, 0x425f29d941d95841, 0x41d8b10840e050ae, 0x40cb4add40c4cdea, 0x40c0e921406cb06d, 0x403864314033b53b, 0x402d7f143fcb7848, 0x3fb0a97f3f8f4e8a, 0x3f8a41c43f60eed8], fw [0x581f395f580ffe77, 0x580b6d4f5809549a, 0x57bad99257a06109, 0x577eec3757180fc9, 0x5700dcb956edb93e, 0x56bedd9856be2a4a, 0x5684a6205627d5ab, 0x560d2e7456010ce8, 0x55ad128955938f53, 0x553ecf8b553005a8, 0x55282fa2551d71e1, 0x54d302ac54c8cf23, 0x5490b75f5478a823, 0x53cc0b255398a639, 0x537a808c535b64c7, 0x5326e5ee5322aa1c, 0x530e82ff530793f9, 0x52e7255252cd5df0, 0x52cc373852b404d3, 0x5294091a5275df26, 0x519865bf51683226, 0x50f908e650daa152, 0x5094bbf850631861, 0x502f1e284fbc18fc, 0x4faa3f8c4f7dea6d, 0x4f784e8a4f6178b2, 0x4f5c1dbb4ec731b3, 0x4eae5ddb4e8d479d, 0x4e5a8a9f4de9e53a, 0x4d6b4d8b4d5ca379, 0x4d2ef8ef4c6cac4b, 0x4bf0bd154a7e5c29], fw [0x6442c3a2640917e9, 0x63f525db63f264f1, 0x63e15f6763d6439d, 0x63bdc0e563a07061, 0x63558c13633aaf14, 0x62b589ae629a0579, 0x62154fc061f714e8, 0x61f6e81561d2e3cb, 0x6169c547615e62b6, 0x611aa98d610e9d53, 0x609974a15fed8a58, 0x5fbda6455f833823, 0x5f5eeb5f5efc5eea, 0x5ea57c6b5e964a65, 0x5e50bffb5e4e7d38, 0x5e40c6325e0a2e9d, 0x5df4ef225da32dc4, 0x5d7c27c65d704091, 0x5d6c1f825d557d52, 0x5d39f9bb5d33bf59, 0x5cdc160e5c5fb83f, 0x5c4d0c255c2539f8, 0x5bf428225b91da08, 0x5b464e075b2545b4, 0x5af7f8a15a9e88bd, 0x5a5ef9735a413708, 0x5a0ae7915a001bfb, 0x59ec7dd459e79a0a, 0x59daac62599924af, 0x5992d65f595d3640, 0x59409c9c58762825, 0x586175a65830b363], fw [0x6f5becfa6f26e746, 0x6f1f33866ed06008, 0x6eb7e1bf6e6276f8, 0x6e5a2c0a6e03dcbd, 0x6e01312f6dde81b8, 0x6dda872f6db33d88, 0x6d7cee116d61c868, 0x6d2787a86d108ff0, 0x6cff65226cc41996, 0x6ca568816ca4d922, 0x6ca464476c2312e0, 0x6bf4492e6be3dfd3, 0x6babaac46b63c8b9, 0x6b5f1fd36b2cbfce, 0x6b2012956af56029, 0x6a92eb976a7ce067, 0x6a7605b36a609369, 0x6a0c4dd369fd84a0, 0x69dcc83469d7139a, 0x69a6eb43697d8ebf, 0x69636fe36954991c, 0x690c273e690595d3, 0x68ecb67768d435e7, 0x68807027684cc158, 0x684c210767c7f84d, 0x67b44e4c676362fc, 0x6733ad2266cd2a1e, 0x66cceaa166b80dfd, 0x666cff966658776c, 0x659d6548655fe07c, 0x64fffc3064e8a0fd, 0x64e7be4364cbcfdd], fw [0x79f038c679cdfd5c, 0x79bf54a379a59a52, 0x79a1505d799e3038, 0x79856eb57970de50, 0x79634d7f794d92f6, 0x79382105790b3ade, 0x78a590027827db98, 0x781bec5c780e62ae, 0x775aee1f775abf6f, 0x77135481770ed371, 0x76b9cd7476aaf645, 0x767aff3f767ac2d2, 0x76400db076064960, 0x75f5403b75ee737a, 0x75ce8923756f0c3f, 0x7556a51e750f7875, 0x74fbbac374e1aea5, 0x74c656e574b62c74, 0x74ac8072748a4fb2, 0x746f8b78741b25d9, 0x73b8c72e73481aac, 0x733edb7c732a8a84, 0x731e5d4172a69a7d, 0x7298c1ad72956479, 0x726ad85a72478ba9, 0x7202803371d1f35f, 0x715d411b714d3192, 0x70dde95870c8cd42, 0x706b24d670491bcf, 0x700e111c6fe38b3a, 0x6fc5008b6fc266cf, 0x6f976ad36f96f244], fw [0x848ab39f84546428, 0x840ef5e183e9c21a, 0x83e6eadb834e62ce, 0x82fca6b582e706df, 0x82d929ea82bd2c84, 0x82381a7f822f8d5a, 0x822e21e7821108cf, 0x81bd9d4781a662c8, 0x8194f71d8159c01b, 0x814b557281435bed, 0x8139d80b81298ca8, 0x81014e2a80e2a074, 0x80c28ecb80a54b4c, 0x80741db88032f56f, 0x7fdd0bea7fd8c1f5, 0x7fadf4747faa53be, 0x7f59e1d27f4baf62, 0x7eeae1cc7ed71af5, 0x7e95f6c27e93ad41, 0x7e87701c7e679104, 0x7e52e0b17e4aae43, 0x7e4731af7e45d446, 0x7e1851d87de8368e, 0x7d71603f7d464509, 0x7d3094d87ce49a6e, 0x7ce267dd7c7e5528, 0x7c5416307c2defea, 0x7c188d8b7c16c3f0, 0x7bfcc57a7bd05f3c, 0x7bc84ea57b8d9616, 0x7b13e3da7b0bea55, 0x7afdc87d7aaabaac], fw [0x8d6cac348d563462, 0x8cff74458cef6854, 0x8c8e957b8c594634, 0x8c495e258c3821c9, 0x8c2908d98b541522, 0x8b4164538b286dbb, 0x8b2036318ad2ddb9, 0x8ab36eba8aa37880, 0x8a9783b58a5cbe4a, 0x8a23a46c8a08aba8, 0x89d7bceb89b6e54b, 0x8997b0298988f0b6, 0x8985d466895bab5c, 0x89342aa8892ef913, 0x89262c56890debd5, 0x88cda22488caff59, 0x88bfc53d88b25dcb, 0x88a76cbe884940d2, 0x8840596d87f2338f, 0x87dcd3d187cf14dc, 0x87bb2c4f87b68c21, 0x87b011c987936444, 0x87888480874c5190, 0x87331cd0871fd96a, 0x87096489870443d8, 0x86b1157d8680532f, 0x867b4026862ccbbc, 0x862585918614bb0f, 0x85c2adb085bab42b, 0x8591536a857e2916, 0x853833b68509e321, 0x84cb156184a23b3f], fw [0x9a6947899a68ab14, 0x9a01a67199e5df11, 0x9989b9d79940ac7d, 0x98ae54b69878053f, 0x98738a219869365f, 0x97b490bc97909e61, 0x9758de059730f7d8, 0x96e6ee9d96e6eb9f, 0x9689fc78965374ae, 0x961b2c1295e63680, 0x959440f5958aa51c, 0x9530038b95243888, 0x950f9d8395073bff, 0x94d1ca4d94ca9770, 0x9482d491947aa16d, 0x943bb4cf93e7945c, 0x93ad267893a5e304, 0x937c93bb934f1210, 0x93460d2d93206bf6, 0x930697ad93023b87, 0x927aa05191fe0d9c, 0x91e8c6d291e51d31, 0x917d1f2490ffcf8d, 0x90edad9e90cef54d, 0x90b3ed3a90560261, 0x902a92448ff5f2a4, 0x8ff1f9978ff0e19d, 0x8f9ff66a8f88bd7d, 0x8f5f34c58eddd28c, 0x8ed224c58e432fd5, 0x8dc93b698db022c4, 0x8d8f944f8d87c111], fw [0xa7425042a73f419b, 0xa7268a1fa6dca7d6, 0xa6aedb3fa669091b, 0xa5c88638a5a3d75f, 0xa5a2e7e6a58de215, 0xa5331dd1a51774ea, 0xa508ce38a5012793, 0xa4b2a4f2a43883ad, 0xa3baae9ba39b57ed, 0xa37a3382a36df8a7, 0xa3180035a312876b, 0xa2ceda11a2af31e1, 0xa2972611a2946583, 0xa28e9829a289ed99, 0xa2440f93a23629ea, 0xa1d8a25aa17e7eeb, 0xa17b0895a169791a, 0xa14af1eba12c0d25, 0xa0bcd54fa09175fa, 0xa0735c90a0509009, 0xa0091dac9f0c5ac1, 0x9ef1cb979ee17a06, 0x9e55dca79e34b83c, 0x9de3cb679d90c7eb, 0x9d4b661a9cdb15d3, 0x9c77c0499c73b12d, 0x9c5b48819c420fb9, 0x9c2be8fa9bd77f7e, 0x9ba994df9b72792e, 0x9b5560d39b20c66d, 0x9b1651f19aeac205, 0x9acd629c9acc33e0], fw [0xb3f02607b3e7a29d, 0xb3a5c236b3959f3d, 0xb36b21cbb2a87431, 0xb29ffd7bb217646d, 0xb20a0980b1fed00f, 0xb163a552b0fb8ab1, 0xb0f51f34b0c681b0, 0xb0ba4f78b02a1cab, 0xafff55cdafb2d185, 0xaf61ce66af4db7b4, 0xaf41f615af39df8a, 0xaf3733fcaf275821, 0xaf1df415aec7ecff, 0xaebba052aeb4f8d3, 0xae990d8aae5372ba, 0xae1f2acaae112b66, 0xaddadbefadd73d36, 0xadd3711bad3a4b1f, 0xacade430aca14c67, 0xac9d55faac55f427, 0xabfb22e3abf24a81, 0xabc2771babb2e334, 0xab8fbebbab8cd43b, 0xab884eb1aabdad9c, 0xaa8a9be9aa422a0b, 0xaa2d24aaa9ede1d5, 0xa9d10146a96c736e, 0xa96383b1a9301780, 0xa8802d01a84d5cf3, 0xa831e58ba82a09c9, 0xa7a30263a789dfa9, 0xa7466e48a743915c], fw [0xbf2473b7bf224946, 0xbedef46fbedbd396, 0xbe556d97bdf9b9ca, 0xbda28ef5bd8cce49, 0xbd880a49bd5cf209, 0xbd5a8d2fbceb912d, 0xbcde50bbbc43730e, 0xbc37ae44bbe47c44, 0xbaf5e061bae4e5be, 0xbabe9ef7ba755337, 0xba7269acba5ad16d, 0xba56268bba10983c, 0xb9da0ad4b9bb843f, 0xb9a2fdc5b95d26ab, 0xb941f6eeb8c7c441, 0xb8bff53cb89ee72f, 0xb890c23cb85b3d71, 0xb855e32eb849574e, 0xb81cc82fb7fc2055, 0xb7efd041b7ca2b31, 0xb7b18ec3b7a99dac, 0xb79bd838b730df86, 0xb72daa12b7258071, 0xb719de88b69b58b1, 0xb68e2690b67dbe2b, 0xb661432fb65fda07, 0xb63a0f40b631bd90, 0xb61353d3b5f055ff, 0xb56c7772b49846e5, 0xb454600eb4489cfe, 0xb436d476b432434e, 0xb4124d87b40c65a5], fw [0xcd2980a4cd10f7e9, 0xcd0f5890ccca62af, 0xcc93d52acc71e222, 0xcbe7cfe4cbbe40d2, 0xcb59a739cb2ae27d, 0xcb26b94ccad7fb93, 0xca6d7b16ca157712, 0xca0c013cca053fd6, 0xc9faa77ac9a3c410, 0xc99e7d81c8eb3ae6, 0xc8eaef95c8cbaf21, 0xc87e3096c84e925f, 0xc83395b2c7fad0b2, 0xc7ddf4b6c7180f0a, 0xc6d9eac9c6c0afb4, 0xc6b42be3c69443d3, 0xc658d7f8c64aee73, 0xc646b681c64243c3, 0xc62a78d6c6107f2b, 0xc60e43b3c56685c9, 0xc55c76acc490c442, 0xc427eb0cc4218297, 0xc3f9981fc3ee1909, 0xc394f4e9c394c815, 0xc36e95e8c3135733, 0xc3035d6ac2a1909c, 0xc262b46bc23757c9, 0xc1f06601c1d44a47, 0xc1cf5e43c0e89230, 0xc0accb64c0a2a5a7, 0xc08eada6c008e53f, 0xbffd199cbf2f1431], fw [0xd81cee6cd81276d4, 0xd7fe1bfdd7c5d798, 0xd7bcebffd78514da, 0xd778c635d6de3bed, 0xd6ca43c2d68528f0, 0xd65a3b55d655424a, 0xd629a457d61a2fc2, 0xd608737bd5f4d35b, 0xd5b8983bd4e32945, 0xd4d5a392d49f2e07, 0xd4928329d472f938, 0xd449bbf6d442bd87, 0xd4383e54d3da025d, 0xd3d829d5d3c6ba99, 0xd3a5962ed37ed40e, 0xd37a78f7d2e8221e, 0xd2d72b91d29cfb43, 0xd281623fd1f4dfc1, 0xd1e90143d1c6d8e0, 0xd160cf22d149b074, 0xd145dc71d12c7027, 0xd1236c38d0c46788, 0xd01e64a8cffde448, 0xcfe6b84ecfe2a9cd, 0xcfd71fd9cfca5206, 0xcfb6d049cf46f818, 0xcf2cc5c1cf115113, 0xcf022ececedbc9f1, 0xcea72b61ce306c49, 0xce256b21ce031655, 0xcdc82d0bcd9f52af, 0xcd8f4901cd6e2496], fw [0xe1ccc550e1a4ff15, 0xe17f8a2ae171a3ff, 0xe157b56fe131eb46, 0xe0f0e77ce0bf5cb2, 0xe07b3a27e076f032, 0xe03a301be02ceb87, 0xe027ce64e00dc0da, 0xdfc05fb5dfb8d2ff, 0xdf414cffdf33a533, 0xdf0ebd4fdef9b435, 0xdebbd9a6deb2cffe, 0xde6e3c24de485268, 0xde337588de039fdc, 0xdde47346dda7b149, 0xdd86b55cdd781286, 0xdd5062a7dcfeed71, 0xdcb9537ddca58ea4, 0xdc9af3b7dc8b63a0, 0xdc89f608dc68a78a, 0xdc2402c6dc186ec5, 0xdc104dcbdbf01e73, 0xdbe8d5a7db9f093a, 0xdb9bf6badb8aea03, 0xdb03112edb02a4e8, 0xdab7e355daacae1e, 0xda8e6703da66c631, 0xda551611da2a8d4b, 0xda193c56da0f0c8d, 0xd9f579efd9efdd86, 0xd983e09cd8f6d2b3, 0xd8d2f020d88ee0d2, 0xd84c27d1d83d10cf], fw [0xea09bc89e9cc41d5, 0xe9b4804ae9adc4f8, 0xe97b927fe96ee138, 0xe9519bede90dba54, 0xe8f2ad58e8a80d83, 0xe8567b1fe7ed9458, 0xe7adb747e783c44b, 0xe74f43bae7436e92, 0xe73736cce716018b, 0xe6d8eab3e6c3e4e2, 0xe6c16fade6bf17a1, 0xe6839449e66ecaa3, 0xe65a7177e64dd310, 0xe62f81a7e62210c3, 0xe60decaae605f325, 0xe5e09c01e5cb0fc4, 0xe5b1db04e5a164af, 0xe599a209e584583b, 0xe53f5065e50491cb, 0xe4da43afe4b566ec, 0xe4ac2915e4a443c5, 0xe49fa322e49b592d, 0xe4534315e4516af1, 0xe44d0e11e4441763, 0xe4266631e3dee71d, 0xe3bbbd07e39e5d8c, 0xe39d97f2e3365f09, 0xe31399ece3086b7e, 0xe2c6decee29d4a9e, 0xe268804ee24b3718, 0xe22d6f99e208dc41, 0xe1fc9426e1e18a2a], fw [0xf775bedcf6bcd077, 0xf67f162df66459e1, 0xf662ae77f5f80ba8, 0xf5918c85f5547adc, 0xf51ca6d4f518cfaa, 0xf4d232e2f4c68316, 0xf49edb3ef487ee21, 0xf485c299f47f9c91, 0xf478592ef399d4e4, 0xf3589ad6f34955a4, 0xf32ee609f326c390, 0xf2e998e7f2d6bdf2, 0xf2d3e3bdf249d58b, 0xf215fdbff1b17b1b, 0xf1b05feff1a11fa1, 0xf1708050f16d238a, 0xf0eba011f05adaa4, 0xf02b3cdfefb576d5, 0xef605ff4ef37af5d, 0xeefc7f86eec5fbd3, 0xee486b9eee431ac5, 0xee1b6414ee0963de, 0xedff2fa5edeee847, 0xedba136bed8de493, 0xed4456b5ecc0d529, 0xec9cbc0aec99ad63, 0xec632b74ec067f45, 0xebc6db10ebbc465a, 0xeb73acb5eae70129, 0xea9f7d28ea8215b8, 0xea53eaa2ea42d4da, 0xea2402a3ea0e9af5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffcaf4d4ff8b7064, 0xff82d792ff79b8fd, 0xff7832a6ff7630e9, 0xff3f6dcaff3ed634, 0xff1a729dff16e0f7, 0xfefd698dfefc42d5, 0xfef5ba11fed495a6, 0xfec341e2febe0d16, 0xfe5a9047fe3151ef, 0xfe121e69fdf5f564, 0xfdb63b3dfd6db111, 0xfd32c562fceb8a45, 0xfc9bcb79fc7727f4, 0xfc6c2fcffc5adf05, 0xfc4e796bfc3256a2, 0xfbf25005fb8c2958, 0xfb100da1fa6d9097, 0xfa599c4ffa4d626f, 0xfa38fd79fa1a6bb8, 0xfa06830bf991403e, 0xf98caf16f94d5233, 0xf93d38a5f91520a0, 0xf9002dfef8f3f069, 0xf8be2c47f8aa2b94, 0xf8955ba3f8937c20, 0xf8829950f800dc07, 0xf7d15b7ef7b8d001]]
def HTl7 : List ℕ := [fw [0xf9177490f8fbd2f, 0xf8e0e300f4fe739, 0xf2c67a50efe2fdd, 0xe5b823f0e455b62, 0xe261aee0e0e8c3c, 0xdfdd88a0d904780, 0xd85489e0d2fd5fc, 0xd1c59410c767558, 0xc67c0d00c5fe828, 0xc07c8e00bec90e5, 0xbe0484f0bc18ce8, 0xb6efd970ac0827b, 0xa8b42460a672c86, 0xa01b1f30a00fe10, 0x99218820963b9f8, 0x8f97e0008d97143, 0x8597ce80851cf44, 0x84357d508102760, 0x7073e0406f7a559, 0x6ee255f06cbff45, 0x58f7dec05578569, 0x539eb2f0530e6a5, 0x4b508480439603c, 0x431c6800410e054, 0x3ee5d0303e224aa, 0x38d190303542597, 0x3250b1a03120d56, 0x2c9a8b90276cd21, 0x22c90b601cc2e3a, 0x1b9f5a7013ee811, 0xc033c100a9833d, 0x336b01002faacf], fw [0x1bc91c421bb35a1a, 0x1baa301e1b4f3f28, 0x1b361c5d1b32efb4, 0x1b0ea5251af62495, 0x1abdc42c1a9f0e5f, 0x1a3d81691a2c405b, 0x1a0f03c819ed6c0f, 0x19ebd600199d3228, 0x1990ab45195d568f, 0x18d4e4c418bc7cce, 0x18b9cd67187aa616, 0x1834127417e85869, 0x179c799d1757b628, 0x1749b7cb173c01dc, 0x1708a5ad16fa8b03, 0x1625566a1619186e, 0x15e0b97515c58f12, 0x1596d4ff14c9a312, 0x14b07bc914865294, 0x147987a9146e6035, 0x1415188313c3ef6e, 0x13c0eb1113bcba36, 0x135939ad132136c3, 0x130aa7b112c7bc72, 0x12850b361226aa54, 0x1222761f12104f57, 0x11a12617119adf8f, 0x1118ac9f11049044, 0x10be3e6410958d7d, 0x1039238b1010f9e0, 0xfebe0860fe8cd67, 0xfc607640fb374e7], fw [0x2718de8a270e5433, 0x27088e1826e51bf3, 0x26d0949726bad2c6, 0x26974987268a6189, 0x2658f9f42658d90b, 0x262e01f52628e872, 0x25fb517b25d5a5f4, 0x25d15bff25cad6b9, 0x25bce2d7258c283b, 0x25682ca725655904, 0x2549a31f247ca7ff, 0x243e6e5023e00a82, 0x233edf1322e9eb38, 0x22db01e722aace74, 0x22a1864c2297e0fe, 0x224d73aa2237879d, 0x21f55f8421e1a1b6, 0x218eb35c20fbdae8, 0x20f6628720c5d2c2, 0x208f834b2064b5b0, 0x204df968200f18e5, 0x1ffdd95a1fe8d2d0, 0x1f8ac3761f69785a, 0x1f351c6a1eefe828, 0x1eef8d951e96e7d7, 0x1e11d50a1e080383, 0x1de25bb21da898ea, 0x1d7254f81d45d4f4, 0x1d33d50c1cde3662, 0x1ca408ba1c6a14b4, 0x1c38a7ba1c24909d, 0x1c1af76d1c182b0d], fw [0x354364a834fc3a5a, 0x34ebb9b034926963, 0x341f993233f0687a, 0x33694f95332e8995, 0x3318081032d77bd1, 0x32960c66327c569e, 0x30d7b24830197ab4, 0x2fcc674e2fcbc9da, 0x2f7e6e702f5f1e6e, 0x2f593f1b2ed57645, 0x2e7dbc9b2e682621, 0x2e4c94072e1eb428, 0x2e1eb22e2e1536a4, 0x2e0881d92db8f6e2, 0x2da0f99b2d71bbc6, 0x2d46aad42cc60db2, 0x2ca9af872c9cc239, 0x2c788a5f2c605a0a, 0x2c4ff5bc2c4172f2, 0x2c07f0282bde0016, 0x2bb4cd852baac0f5, 0x2b991fc22b89ed74, 0x2b2ea9c32b0d5bfa, 0x2ad744e729da74f1, 0x29b091362998be68, 0x2990d715297c90a0, 0x29681f462923d6b4, 0x2914a6102901fd46, 0x28cf5296289ff196, 0x285762c02800325e, 0x27e742902743ef7c, 0x273bf5f72725a72b], fw [0x4698b6b6468a1004, 0x462a473d457ca22b, 0x45313dc645245fd0, 0x44994201441940d0, 0x43ad5c4543702dd6, 0x4364e75a433a0783, 0x42bac6a442b99d1d, 0x4186b6e7414b5d48, 0x414ad8fd40bad456, 0x4047121f4022cbf2, 0x3f4c464e3f23648d, 0x3f1157023ec2af45, 0x3eb8e8453e14e72a, 0x3db2ab643dad2ac6, 0x3c9eeb193c437c18, 0x3c3d27eb3c17ba3e, 0x3c16e4cb3bb99ed7, 0x3b80567d3b20db96, 0x3aecee073ac8448a, 0x3ac040363a733b77, 0x3a54dc6d3a0de844, 0x39f9470b39e02e66, 0x3947068638f4630b, 0x38d75f8438a6a320, 0x388b3dad388951d6, 0x38682d6b3867c0b8, 0x37f35143375bed82, 0x3752f29037098d11, 0x36fc729b36d40161, 0x36c78f57369bd73b, 0x3650ec4c360c0a80, 0x3604e6dc35969006], fw [0x5367c13b534a34c0, 0x533dffb252da8232, 0x52b5a23f52416d0e, 0x5212aab251d75385, 0x518baf2d51516fe0, 0x5146fcad511416d6, 0x50cf942b50b0ae8c, 0x4fbd65554fb394cd, 0x4faed59b4f5c1dbb, 0x4f4c6f5d4f4291cd, 0x4ed389c84e6329f4, 0x4e53b0964e3e4a01, 0x4e389e7e4ddd30a2, 0x4dc6a7e44db8e25d, 0x4db0fbd34d9dc39d, 0x4d8119954d28d4a8, 0x4cfb3f6f4cae0f9e, 0x4caa214b4c7b8d0f, 0x4c57e68e4c3dabb6, 0x4c00388b4bfa271e, 0x4bd98cae4ba58796, 0x4b60519a4b543d95, 0x4a9e0ffd4a9456f7, 0x4a67b0864a0f7410, 0x4a012e6f49d87371, 0x49a23ee9499bcf6e, 0x490b217549046bad, 0x48b3736348a7cbeb, 0x487f76e24866836e, 0x482bb85c4806d869, 0x47e001f14782cee0, 0x476c6ee446b3d820], fw [0x6401740e63616ba7, 0x63558c136314fb5e, 0x628f9e886230aff3, 0x619eaae96154bde3, 0x6146941760f9bc3c, 0x60da163460bb13ac, 0x609b4a026038b3db, 0x60089e4e5fb03cad, 0x5f5cec1c5f47d7d7, 0x5e18464a5e14392f, 0x5e03bb0a5cdc156b, 0x5cd9b6e65cc57452, 0x5c1d1d585bf310dc, 0x5bc2e0ac5bc15b9d, 0x5b91da085b8eaf10, 0x5b7384365a413708, 0x5a24ad3c5a23bdc3, 0x5a0ae79159ad3384, 0x599e59bc591e5b36, 0x58f36ecb58d8cce7, 0x58b8ebae586fb02c, 0x57e464f357e0d4b2, 0x57b8c914574b886e, 0x56fb91df56edb93e, 0x56dc236856da4446, 0x56a6933c561e4f8d, 0x5603076b559c2298, 0x55938f535589ea05, 0x54f9f23b54b914bf, 0x548b1618544b4731, 0x53ed012753cb8fe7, 0x5398a639539318ac], fw [0x74c81d9a745ae873, 0x7407ff3b73eea3c9, 0x73df0d4373d0e76b, 0x73b8c53373984fbd, 0x73481aac732448da, 0x728b54ce726a14fa, 0x723fa945720fa8ed, 0x71dcfe6871c46c7e, 0x7196eee271100ba3, 0x710f37a370a56888, 0x6fb4d0c26fa18bfd, 0x6f8edab26f691638, 0x6f54dd1c6f3cfc98, 0x6ed6fc686ec618f3, 0x6e7373786e72234a, 0x6e10357d6de5829f, 0x6dc851076d3c2522, 0x6c2b005f6bf1b54f, 0x6bd92c946bba3c91, 0x6b941b2a6b6a39fe, 0x6b5f1fd36ae69403, 0x6ae0afe46ad89a0b, 0x6ac5a45a6a3ac51b, 0x6998dd3f6944ca9d, 0x68fdb66668b1e1cc, 0x68a4bbe268445700, 0x67c7f84d6795d396, 0x6790df6f67396459, 0x670fb74c66322012, 0x662dce86655c787e, 0x64f6d320648e32c2, 0x648052e764205b56], fw [0x80c28ecb80b645d1, 0x8091c77f804759cf, 0x8042e9f0802dc981, 0x7f805b647f75cd39, 0x7f7328e27f6cbefa, 0x7f67f0d87f0aeda2, 0x7f0835e07eb59eea, 0x7e8dd7197e53427d, 0x7e4c70b57dbb5e75, 0x7db4e33a7d7f1406, 0x7d71603f7d4dbd0b, 0x7cb6594a7c56de63, 0x7c54d9a07c452af5, 0x7c3eed937c2defea, 0x7bfe99147bf64303, 0x7bc927907bb53c0e, 0x7b5bf2697a9a65d0, 0x7a5a55e77a2ed982, 0x7a167edb79c6ef7d, 0x79bf54a379b9f078, 0x79b4da91799e3038, 0x795aab0b79354d62, 0x78aafe8f7888f55d, 0x787f516e77f756bb, 0x77f296ec77da3019, 0x773fcd70771b602b, 0x76adf383761d6808, 0x760d235076077bfb, 0x75c875ff75be7b44, 0x75a519fe759c3e05, 0x758763e17569680d, 0x753d6c0974fbbac3], fw [0x8f8993358f80c83c, 0x8f4aca9e8efcaab1, 0x8ebce2658e9571f1, 0x8e5ed7758ddd39da, 0x8d91e9ce8d87c111, 0x8d16fae48cfe8847, 0x8c76977e8c3dc1dc, 0x8bd757ad8ba8ad9d, 0x8b7c98aa8b4c2838, 0x8b37313c8ad2ddb9, 0x8a12b5db89d7bceb, 0x89d62ea2899d1f3c, 0x896d80d38934d905, 0x892ef91389135906, 0x88a2a1ba8840596d, 0x883cb65c880f5609, 0x87e9daed87cf14dc, 0x87c59b0487681637, 0x87641d8487359b09, 0x87331cd086fa8d8d, 0x86c67e2286a438ee, 0x866c09ce86667cee, 0x8625859185fa1883, 0x85ebe5a685a4655f, 0x85091fbd85068c07, 0x84f73ebc84d60e02, 0x84c3c73a847e38bf, 0x8444ed2d843a5620, 0x841a66af83e41738, 0x837b8955836f52f2, 0x833fb48982e8570a, 0x80dac24580cc31de], fw [0xa091c7ee9f67d706, 0x9f65708d9f60dd82, 0x9f4993a09f2bc5c6, 0x9f137c8c9e985cf1, 0x9e2615179ddf686e, 0x9dc59e389da99ae7, 0x9d6efb729d4edf7c, 0x9ce1aa559cd56a8b, 0x9ca3bd6e9c5b4881, 0x9bfa0f419bbf9a0a, 0x9b1383849a86c902, 0x9a5a96509a59273e, 0x9a545e039a407d40, 0x9a385d0b99a5b2f9, 0x99620cef995d272b, 0x992078ff98f4542e, 0x98e5e50198dc6e05, 0x98c4ed4098b2ffb2, 0x9854e3c1981f59b3, 0x97c5c4ba97a9e190, 0x9725615496ef1a89, 0x96d4715c965374ae, 0x964b6ba89634be43, 0x95c104cd948e96b7, 0x9479f8e393c222dc, 0x93b9604f93853a4c, 0x934e6c7c9333a5db, 0x930c542892e14b60, 0x92ae091692067e42, 0x9153448d9122f142, 0x910e13db9078949a, 0x9050cd2d8fe98b59], fw [0xaf39df8aaf3733fc, 0xaf32b1c6af27fc17, 0xaf015831aedc783e, 0xae68e9dcadecf5a4, 0xaddadbefadcb2d91, 0xad4565a8ad033cff, 0xacf03f5eacee4f94, 0xac48d304ac456618, 0xac1c81d1ac158613, 0xabe52eebabb2e334, 0xab4e62a3aacb863d, 0xaac16bddaa8a9be9, 0xaa422a0baa33b2be, 0xa9dabeafa96383b1, 0xa88e3244a88e0185, 0xa86f6726a84e9941, 0xa840e599a820fd1d, 0xa80dc7dea7e72db8, 0xa7e478aca7e1741c, 0xa7a52993a7220d1b, 0xa6b57594a6b08ff6, 0xa669091ba6567ca7, 0xa5eacefca5e36bcc, 0xa5a82347a516f10b, 0xa4c3ffb8a424a8cc, 0xa416da06a3fcae40, 0xa3a31e04a38cfb6b, 0xa385467da2c25cc7, 0xa2946583a22c1a79, 0xa21c5a3da219a0a9, 0xa2102499a13605b5, 0xa1061350a0f3d82c], fw [0xbe2a2c55bdf0b172, 0xbdc6960bbd991c51, 0xbd462ba5bd349be1, 0xbc92f763bc5f89da, 0xbc2c21d3bc18d904, 0xbc144b5ebc0e1fa6, 0xbbc92201bac92737, 0xba856926ba56268b, 0xba55f140ba10983c, 0xb9f2426ab9b5543b, 0xb977ee8ab94f3dcd, 0xb9490f91b941dd53, 0xb8f28236b8cd5120, 0xb895525ab81b9f25, 0xb7fd3329b7efd041, 0xb7e9b6abb7e57afd, 0xb79d196ab743261d, 0xb64e4665b631bd90, 0xb57aea2cb57a5013, 0xb4c4eacdb477debb, 0xb475cb07b466e3db, 0xb44bcab1b4124d87, 0xb3d1dbdbb3a3b7e6, 0xb36d7a46b325c12c, 0xb317cc35b300e139, 0xb2fa6f4bb229dd6a, 0xb1fed00fb1e42d8d, 0xb164dff9b14ab6d3, 0xb122d4ddb102f7d5, 0xb0f7fdd1b0617f93, 0xafe56167afc5bae1, 0xafa9290eaf437894], fw [0xcb454076cb302702, 0xcad88952cacea8d3, 0xcaa634bcca51aa84, 0xca3810abca370b7c, 0xca079dcdc9d8a487, 0xc9ca2595c975e091, 0xc9655237c92a00c4, 0xc8de625ec8b1e735, 0xc89a2051c88f54bb, 0xc87bb694c85c15b0, 0xc7dcdab6c7da3bbb, 0xc6c31534c6b42be3, 0xc69443d3c6100c1e, 0xc5d10cb5c5b71194, 0xc563f707c4edf9f9, 0xc4ec4507c4e815da, 0xc4aab1b3c430614d, 0xc3bf3e68c3b79e1c, 0xc3881f2cc35ecf10, 0xc2eeefc4c2dadd82, 0xc2a6f0c6c28828aa, 0xc2528eb5c24bbcf6, 0xc210c512c1d8a775, 0xc173031ac0e7b984, 0xc0c1c28bc0b65e31, 0xc0a55219c083f2d5, 0xbffaf4bdbfeba1b7, 0xbfa97163bf8e421c, 0xbf89454abf0f49eb, 0xbeeae607beb68861, 0xbeb67487beb516d3, 0xbeadce6cbe9e8185], fw [0xd775237ad7552301, 0xd751867cd73f4750, 0xd7306211d707b391, 0xd6ca43c2d6bdbf40, 0xd6a13362d6a05f1e, 0xd65e4459d65a3b55, 0xd5fda8f9d5ddb5e0, 0xd5d2a2dbd5c9adeb, 0xd580ed32d579d3e7, 0xd4e32945d47656a0, 0xd4383e54d4174e2d, 0xd3c1566ed2aff6b9, 0xd2905b53d28ae83f, 0xd258f40fd21b6f07, 0xd203c366d1ae39e0, 0xd11db169d11ccc03, 0xd117ecf9d0f8dc28, 0xd0a55b97d0864da8, 0xd026d2c1cffde448, 0xcfc63761cf8b3bcd, 0xcf883b92cf5f574b, 0xcec8f104cec7ec9b, 0xceb777f0ce667f44, 0xce5b7477ce256b21, 0xce0d98e6ce080805, 0xcde3bccbcdd01e6e, 0xcdceb9f5cd55ba9c, 0xcd50afbacd305ac7, 0xcd2db588cd2980a4, 0xcd10f7e9ccddb5f8, 0xcccc3e87cc58e9bb, 0xcbf9d32acb63d297], fw [0xe8663d6be85d361c, 0xe7e49fd0e6d8eab3, 0xe6c3e4e2e6c185f9, 0xe65a61b8e560eb5c, 0xe5545eb7e4fe3b03, 0xe4bb494ae42f5632, 0xe3d0ee2de36176a7, 0xe34268cce2cc9f0f, 0xe23c161de22ecbd3, 0xe1ee1126e1d0b16d, 0xe12ff5bce11770d8, 0xe10184cbe0a72c2f, 0xe04c83cbe027ce64, 0xe00aed37dff34b9c, 0xded91613dec61803, 0xdec20cf4deb11a8e, 0xdeac87b5dea9f2de, 0xde4c5b91de175f34, 0xde0270f2dd781286, 0xdd43d847dcf307dd, 0xdcdd1bd0dcaa553b, 0xdc8b63a0dc498651, 0xdc48d2d6dc081fcf, 0xdbe9e85bdb8f2a0b, 0xdb738b06db35177e, 0xdad59c97dab4ad18, 0xda750137da4ebfc5, 0xd9e9027fd9ba9563, 0xd9983b1cd9564466, 0xd8c17bb1d8c01a5c, 0xd88ee0d2d853d6ab, 0xd81a286dd7a8e8e8], fw [0xf98caf16f95e7c78, 0xf9322791f9250e20, 0xf9002dfef8d346d6, 0xf8d31c37f897e468, 0xf824712df81103b4, 0xf7844932f770a04e, 0xf72424f3f6cc6831, 0xf65f330af632083b, 0xf629df58f57ff037, 0xf48d1d8ef45bc3f9, 0xf436e406f4100d8e, 0xf40d61d6f3ec9ab9, 0xf3ad18eff34c3753, 0xf2e42bccf272b290, 0xf26736cef260dadf, 0xf25a52daf1b05fef, 0xf1799594f10acf1e, 0xf02d8baff0278095, 0xefe8f8dbef9941c5, 0xef8c6e61eeca7398, 0xee9ec383ee245261, 0xedc88b31eda87fc9, 0xed89d033ed7b68e5, 0xed75a757ed1d4966, 0xecf6c9c4ece8af5c, 0xecdd95a9ec9f7ae3, 0xec8328bfec6efc91, 0xeac30a05ea7ffa90, 0xea5ed456ea4d9a32, 0xea05eaaee96dc05d, 0xe95f9d9ce90410a7, 0xe8d08c42e899ef90], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff24124ffe572c5, 0xffc9f403ffaa541e, 0xff8b7064ff6950b5, 0xfefd698dfeecc920, 0xfecfa127fea5dd0e, 0xfe7501c7fe34785b, 0xfe1fd05ffdccc6e3, 0xfdaab30dfd723afe, 0xfd442273fd1316ec, 0xfccb0eebfc3f5b84, 0xfbb46d0afb8c2958, 0xfa839c05fa7fb2ba, 0xfa5a0eaef991403e]]
def HTl8 : List ℕ := [fw [0xed7b68e5e4bb494a, 0xe23c161ddc498651, 0xdb8f2a0bd9e9027f, 0xd4174e2dd258f40f, 0xcec7ec9bc9d8a487, 0xc89a2051c7da3bbb, 0xc210c512c0b65e31, 0xbf89454abeb516d3, 0xbd349be1ba56268b, 0xb9b5543bb631bd90, 0xacf03f5ea9dabeaf, 0xa86f67269a545e03, 0x99a5b2f98efcaab1, 0x8e5ed775836f52f2, 0x804759cf7d4dbd0b, 0x7cb6594a7c56de63, 0x7bf643037888f55d, 0x6ed6fc686ae69403, 0x684457005f47d7d7, 0x5e14392f5b738436, 0x5a0ae791591e5b36, 0x56fb91df55938f53, 0x5146fcad4f5c1dbb, 0x4d9dc39d4a0f7410, 0x45245fd03bb99ed7, 0x3947068638a6a320, 0x354364a8268a6189, 0x25655904224d73aa, 0x2237879d200f18e5, 0x1708a5ad13c0eb11, 0x10be3e640f917749, 0x410e05401b9f5a7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd442273, 0xfb8c2958f7844932, 0xf45bc3f9f436e406]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 5
  | 6 => 23
  | 7 => 18
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xa72476e5
  | 4 => 0xbd547db
  | 5 => fw [0xd0342b6a, 0x979329835ea57c6b, 0x276fe78a00b6edb2]
  | 6 => fw [0xf7b8d001, 0xea0e9af5e1e18a2a, 0xd83d10cfcd6e2496, 0xbf2f1431b40c65a5, 0xa743915c9acc33e0, 0x8d87c11184a23b3f, 0x7aaabaac6f96f244, 0x64cbcfdd5830b363, 0x4a7e5c293f60eed8, 0x3464e8db2b2c3c98, 0x20e0ec4c1427dc49, 0xa149e9100087412]
  | 7 => fw [0xf991403ee899ef90, 0xd7a8e8e8cb63d297, 0xbe9e8185af437894, 0xa0f3d82c8fe98b59, 0x80cc31de74fbbac3, 0x64205b56539318ac, 0x46b3d82035969006, 0x2725a72b1c182b0d, 0xfb374e7002faacf]
  | 8 => 0xf436e40601b9f5a7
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
def PTl3 : List ℕ := [0x15330]
def PTl4 : List ℕ := [fw [0x8f23, 0x20051321003d3510, 0x3b3510019321005, 0xb30200ba21300112, 0x2100a63400052351, 0xe252000a25200, 0x3c31400203140045, 0x3510026314006c21, 0x3009420300753400, 0x43200033223002, 0x835000b8313001c2, 0x1200083120041341, 0x2420200b135100, 0x623230027223001a, 0x223003f312004a32, 0x40035331011c3020, 0x1d352002b242002, 0x6331001522500073, 0x120020331004d312]]
def PTl5 : List ℕ := [fw [0x3d8202014c30300, 0x1f2150225712001f, 0x21404e636002b932, 0x4013d32401953320, 0x206360044cb23019, 0x332001e32301363, 0x210043332024a320, 0x84323000832500, 0xd33320002325011c, 0x334003e214006d33, 0x2006121300bd3230, 0x225b230497b1200b, 0x631300f732400ad2, 0x610155331044cb24, 0x6c331002230200, 0xf620300760000021, 0x3120032331003032, 0x3035e36200c53140, 0x2a33202c531501a, 0xb360028420602822, 0x600773310048362, 0x7436101e836100, 0xf232502b336100a8, 0x33201db361001436, 0x1002233000213300, 0xa0302000133001f, 0x231000936000533, 0x21000ea21007c332], fw [0x2b6206024233103, 0xd235202312620055, 0x22100b6212026c31, 0x50035220013a3500, 0x31323001e214007, 0x6212021f323000eb, 0x101c4332004a321, 0x48931500ef23201, 0x3135101a93140022, 0x31202d3351000e61, 0x300ce215018e3230, 0x76612035e324007, 0x671501ce33101d12, 0x3039022101f9323, 0x2a426000bd21400, 0x9633002f22210325, 0x2120048324018322, 0x100f733201533310, 0x19a3230197323014, 0xc304023a31200a03, 0x1500f321200f3213, 0x147314000eb0400, 0x30320029a360014c, 0x3130032224044cb1, 0x20143332006c3320, 0xf63620065315013, 0x1361011c25100513, 0x35013a3320115203], fw [0xce214023b35000, 0xa0360000d31301a3, 0x3240076a13024a31, 0x20471751039f3140, 0x1a9203023d212007, 0x4351030e216023e2, 0x401843130065360, 0x16e223024c33200, 0x133102e32060330, 0x25100e2312014221, 0x2010a36100b83620, 0x10921402fa260012, 0xb3210344313005a2, 0x41030c32101d6213, 0x1a8332027a33203, 0x21313026b33102b0, 0x26001e933200b834, 0x20055323035b3130, 0x2e5314039426101d, 0x5315038663101c83, 0x36050b31501bd341, 0xb3314008336002, 0x81331024936000a3, 0x33501a222501a222, 0x4006530201b23150, 0x269361003521001a, 0x4335008d321048e3, 0x620154201009c202], fw [0x16e314001f36000, 0x8a2210225b120469, 0x360003022103e231, 0x3007431404783310, 0xce216003e216007, 0x7220016e31500563, 0x610168332012e362, 0x36231000e61401, 0x8d330003e215010a, 0x325028c332002130, 0x2027920100483520, 0x26f314012431502a, 0xd314004f22100043, 0x6100223600021360, 0x76a12024124100, 0x56252035b31500c5, 0x31503cb323010732, 0x50225b2400c23140, 0x19d3230183242007, 0x722100b323201872, 0x1502e12200100331, 0x279705031f33500, 0x82202006833203be, 0x323000eb52005431, 0x4009231402f02050, 0x424351003f313023, 0xf3130041203002e3, 0x2402ad22402ad223], fw [0x87, 0x32501e8252018436, 0x5c32400593140, 0x1db252000633103f, 0x4210003231503102, 0x4104c6206002e323, 0x235314025c32500, 0x5635102852210034, 0x2050279a0302ad31, 0x300b026003b82010, 0x45533001ce22101b, 0xc321010a32001473, 0x13020723200f3330, 0x1e2323003031300, 0x1b332000eb510357, 0x31400fb33100e221, 0x30370213027e3410, 0x3f9210033d32100f, 0xc212000eb0303f9a, 0x1000303100029303]]
def PTl6 : List ℕ := [fw [0x25000004227100, 0xeb205036e3600204, 0x3060008350024d22, 0x1001a37003233040, 0x91224005933202e, 0x7b51002c22102e4b, 0x35007534301b0261, 0xc0312001b37201, 0x48b64002a3030091, 0x221020a372005422, 0x1001600000cf3430, 0xa9710009d30401e, 0x8314011625002196, 0x1602166160077205, 0x37a03004133202, 0xe7b530282204012d, 0x361001200001c034, 0x41f2050190a410, 0x12d35101f231200f, 0xe312000c00000cb3, 0x40038f2600143350, 0x3c1250025935002, 0xffb240003340000d, 0x3140000372013823, 0x1021e33200040000, 0x13fb1300ae343039, 0xb03000137102493, 0x6200d86150051321], fw [0x20133000af31301, 0xf420400fb3410018, 0x3500408205006a26, 0x202db312010db600, 0x6d3130227325025, 0x9b0302cb23003043, 0x61023b3150049000, 0x109221006531302, 0x40372028f36202b8, 0x3500045000025723, 0x201c831202f83400, 0x3a00000a9a51013, 0x3360018d30400380, 0x45a250224b60, 0x37000045030600, 0x9833202f76400019, 0x332002931203adb5, 0x30f33003813210, 0x9fb020056341013, 0xf721027e360016d2, 0x5018c3150227372, 0x21f203020a32501, 0xdd26001c03700186, 0x23200f2304031b34, 0x214315001e3710, 0x153204034831302b, 0x2030024371025eb, 0x5000d73120112203], fw [0x2e7a31027d33602, 0xa02005b7140094, 0x92000000931, 0x201b333201247400, 0x25eb60002433200f, 0xd321003937000ae3, 0x7200c1b04025e713, 0x2c2306029331200, 0x3760200830000008, 0x3400372204007c00, 0x15b341034f3400, 0x1312500286232014, 0xb630026431500483, 0x6001d7a0200efa51, 0x11737001de20501, 0xa0b62006d0000270, 0x20302fc305008a26, 0x2feb0500cd3120, 0x294650005c36001a, 0x3713023820401a3b, 0x23037e34003fbb04, 0x1aa2500190b2301, 0x1a304001a330002b, 0x31303df20403a020, 0x402d120500013320, 0x375313005b00001b, 0x3700045a21009f7, 0x50042e351016d206], fw [0x326305009bb5000, 0x4020301a3b600102, 0x3210101312032525, 0x721202143620, 0x1da313019c31202d, 0x335000d8a0500973, 0x3200c90000050340, 0x1f3220006530400, 0x38b0400513040420, 0xa05002b316013222, 0x1033920300f73600, 0xc200000c1000009, 0xc2400023205032eb, 0x6201cbb630090360, 0x232205008235000, 0x8b20400af34001ca, 0x3430093220006530, 0x200ad00000d73130, 0x7e350000f20300a, 0x9000000d35102a62, 0x5006220400ca306, 0xa70000420a0600, 0x7ca5100a5000026d, 0x3300044202032337, 0xcf312009f0000, 0xf1360038437000f, 0xb33200422040386b, 0x24008f2200174260], fw [0x34530400ab30602, 0x1432503703500069, 0x22601ba240008534, 0x18332103df2050, 0x32d3500069221023, 0xd325028220602802, 0x4013e75101a3b50, 0x4832100c433200, 0xec3710106204010c, 0x3040122321006923, 0x4420300573130, 0x318362013530500b, 0xc33103bf21303633, 0x3203c83050007202, 0x54205002571301, 0x2735002f76420063, 0x321002b304031b36, 0x4b34302782060, 0x7cb0503f9321028, 0x220701e925000a22, 0x2000f526000eb221, 0xd730402f535000, 0x2b305021d3240140, 0x20400bc226004131, 0x401a0620003f3250, 0xf43310109230038, 0x6b2301a5250003f2, 0x2101fb2200183362], fw [0x2431403ec26000, 0x5921202bf3040166, 0x34002d7321017233, 0x2001121003233050, 0x42a360015e32102c, 0x334001da352007e3, 0x2100f4321007ca31, 0x166312020071301, 0x1f315033d3600217, 0x34003ec240008e31, 0x5001c34102c63040, 0x1b0303033b360011, 0x80000236325008f2, 0x21001b3010019301, 0x15b332007e33001, 0x1137104302500068, 0x204006820301ca36, 0x2007f313037e3600, 0x903400064321007, 0x9336011474100fe3, 0x70024f324004e240, 0x2fd340039ab5002, 0x24b23025ea6102da, 0x3060010340032a36, 0x41934000947610, 0xb262503bf215000, 0x1314011f317011d3, 0x1402463620056225], fw [0x25436102dc34000, 0x94b1300c534000f4, 0x307002a305037426, 0x151315026cb640, 0x106205003e301003, 0xb30100363500004b, 0x210215350022c305, 0x2c8350009731400, 0xb8350013e00002f2, 0x2040340203003770, 0x6019431303392210, 0xaf330022d306031, 0x3315028a323022d3, 0x7000cf32500af360, 0x10922000ae36200, 0xca324018d3120326, 0x30402006020094b1, 0x5014223003f93500, 0x272400234371026, 0x2b63015730400b63, 0x1500b53310234351, 0x18030401b036000, 0x4563503242210362, 0x3600384305003936, 0x34b250013d2210, 0x15632101a3b0102c, 0x7a2101ec270030a2, 0x21034f360037a205], fw [0x209321017c20602, 0x403520012b1400b4, 0x3210370370001935, 0x200ca303020e3400, 0x1e30101ba332008, 0x535001cbb5100393, 0x5001c634000e8230, 0x15221000831002, 0x9a2600114b610013, 0x2400037b63032336, 0x9fb0301543140, 0xf2120384306016, 0xa2050216b6001943, 0x32024c34001c0360, 0x2c4360000836002, 0xf93500003360009f, 0xb0400d2205009d30, 0x5008b20601353070, 0x1453240025b5102b, 0xf350006d60204503, 0x5006d7060090370, 0x9f614010eb6003, 0x86b50018b3240003, 0x3100186261036d35, 0x18c37100c43140, 0x4503700111332020, 0xa36200a4b5000823, 0x6002933050407340], fw [0x1157610025b5403, 0x86b6001493040041, 0x2050016b53000333, 0x407350005c3300, 0x3ec20700a9b60010, 0xf221000337002f77, 0x13039ab60000cb53, 0x5622002c7b2302, 0x2d3210292250035b, 0x34000583160004b1, 0x4034b2600016b240, 0x127312006d202020, 0x53060408204017c2, 0x40012b5301bb342, 0x207370018a32100, 0x293520124760026c, 0x65002c836002c7b6, 0x1013620501f82310, 0x2c23003c6250011, 0xf361019c37001382, 0x300004b250223350, 0x421206022c33000, 0x1e341002c2200012, 0xb10019f22102e321, 0x202f421300202120, 0x20d20401ad352037, 0x36002e7a0103e13, 0x5004422150257214], fw [0x400312020732303, 0xf34001d77310045, 0xb1403c431500a532, 0x401c835201da3720, 0xb3210107312011, 0x1314003ab14025f2, 0x401353600076305, 0x7cb21002937200, 0xd13060037b35030b, 0xb130384304013eb1, 0x3007531204503040, 0x16c22101d700002f, 0x6205016b31600947, 0x4100792210211243, 0x151361007225002, 0xfeb03016333201ca, 0x3120062205001e36, 0x1044c33000cd3040, 0x239204008d342003, 0xab5201b0323009fa, 0x510025b13001a340, 0xf430400e930103, 0x4a20501ab3410140, 0x2210224a510025a4, 0x10456303036c2040, 0x1fe22101ed321012, 0x475001493160049b, 0x1600723420124730], fw [0x94b64033d34000, 0x3221000b2b1500b1, 0xb15012c210002925, 0x92b6501173040, 0x7cb6100adb6400f, 0x436000d4b0201953, 0x2100de31500a9b61, 0x336207016c20502, 0x2d33100a7b650322, 0xb640025b61029f20, 0x600a4b640083b430, 0xe0303011736001f, 0xc321033620603a02, 0x6007cb64018c361, 0x5632300a7b0400, 0x9bb51005b632035c, 0x3620153212007831, 0x201de203021d3310, 0x4c30101b8203039, 0x3203040e20402f62, 0x604193500322b13, 0x18c336040733002, 0xe62040248314018c, 0x31401f7a04017335, 0x100ab31600422210, 0x4d3210145203010, 0xe7150336205010d7, 0x150049b1402d1260], fw [0x16f31400b2b1401, 0x78230006535000ad, 0xb6300efb61025032, 0x1013fb6000456200, 0xa9b6300eab5301b, 0x304042f2500440b, 0x5000a7b630190b51, 0x2d1240005bb6100, 0xc2b530103321020e, 0x35000a4b6300f137, 0xec35100933010, 0x35a250009fb2401b, 0x30500b2b6200b1b, 0x6400d8b2500aa350, 0x1be231005c33101, 0x4a30201122700419, 0x37003f930601b820, 0x5024f33100f13400, 0x1c637001ab33200a, 0x9b5401d77510092b, 0x14000730101b6315, 0x21971000c9b5300, 0x45b6101c0350042d, 0x3400078210029a20, 0x502db36001b03260, 0x19534000bc37002c, 0x230400a220300c1b, 0x65009bb2400cb330], fw [0xd53500016b3102, 0x903040288270024d, 0x2060037a0500f934, 0x37a0404082060, 0x38f250003535100d, 0xfb1300cf30200103, 0x2103ec2030025642, 0x105b2100d8b2402, 0x3220401e123100c6, 0x301043e304027f26, 0x11220400efb540, 0x3f3304032eb60015, 0xb301011d20200d73, 0x500083b51027b260, 0x281371035622101, 0x90b21030b72100bd, 0x301014b721026aa0, 0x100b922003722700, 0x321250014634000c, 0x9b5203fd20601373, 0x5000b33010207304, 0xfe330040820700, 0xc720602ed3500345, 0x3060345370013222, 0x8b20300c2b120, 0xc1b6301d0315006, 0xdb13018162002892, 0x32024e3300236206], fw [0x3e8340013fb1502, 0x8f33001146300050, 0x31303512120115b1, 0x2001b3140049b050, 0x139b610124b53008, 0x3b5003c3b2400723, 0x6201ad312006da04, 0xd9313003f31600, 0xd531302e03140020, 0x24301ec240020732, 0x103b4b62034f3500, 0x17205029a270006, 0x5306000a3120118b, 0x53017a2050008321, 0x21122600ca31300, 0x7630403332700390, 0x760020f22601ce20, 0x5007536200b1b210, 0x2053040204316007, 0xca410124b6403b4b, 0x1301433600105b54, 0x219b6000f735000, 0xec36101ff205032e, 0xb500016b01003a62, 0x1fe206026f3400, 0x60352001c332011, 0x8b24001b31500193, 0x15008f230007f303], fw [0xbb25003f937001, 0x48b1300513500333, 0x2500052101003636, 0x19f33500862130, 0xcf3720016b50013, 0xfb14013eb5300ca3, 0x7201e92600050312, 0x3934000ada1300, 0xada1203593210139, 0xb64014bb5301a835, 0x148b24009f6510, 0x3200016a6100b, 0x2624031462000b63, 0x6000b3362006b243, 0xefb6000ae31201, 0x3530401c733000a4, 0xa01024931502ed32, 0x100f737000703600, 0x3120303e6b62004, 0xe232010e616010d6, 0x1601f93400088260, 0x251321006031501, 0x48b15037220600f0, 0x30102233210124b6, 0x2038327002dc3700, 0x25313008d35200a, 0xa360003923201ff2, 0x1203e532400bc305], fw [0xc1b140265b2101, 0xbc35200cd30600c6, 0x21201b335100d832, 0x50181b5401c73420, 0xa137000ef710009, 0x3335001a305000e2, 0x1302dd22100cb316, 0x9737103ac20501, 0x30250042a3500281, 0x3510013202006530, 0x3007035000f73400, 0x13d2060293304042, 0xa0400f9350013e7, 0x61004624001a0b14, 0x84304001320300, 0xbc306018d30601a7, 0x35100853600259b0, 0x40045b6201b53050, 0x30a27001ce204012, 0xa210028131400fd3, 0x3000a57260003305, 0x59202003530100, 0x321035b36002e4, 0x60202dc35000a330, 0x600f430502613320, 0x1a836002e3203022, 0xbb51002320400603, 0x1300aa370018f260], fw [0x117305000033000, 0x12b1201322300358, 0x352000cb5200c431, 0x50002204022d3050, 0x1bdb2501b1330037, 0x340016824000de3, 0x50006da020004b13, 0x1315012824003, 0xec20502fb204029f, 0x2040270240000f22, 0x30158240014f3400, 0x2b331301ca352039, 0xb020090350037e3, 0x2101a0b1302ee304, 0x282205031020600, 0xbc3150093203023f, 0x706001b362006922, 0x1c836200c43710, 0x3fbb0303d220503d, 0xb30500af31401bdb, 0x61036e304010da13, 0x1f2305023a20401, 0x90b6001d53120030, 0x340000b310001321, 0x2009731500293240, 0x41e20300e720401a, 0xb5202fb20603d83, 0x5200a33050136206], fw [0x9a230019222000, 0x38b24003931301a8, 0x34000ae302008237, 0x49b13034a2040, 0x42207033320600e, 0x305012521202e4a, 0x2009f2510035371, 0x375305003ab1300, 0x4220602882300038, 0xb630025b6402e8a2, 0x100f135003b82300, 0xd8b600334220014, 0x52210372250001e3, 0x3200ff314015e320, 0xbb260033134000, 0xc532102c632100bc, 0x304035b350012b33, 0x2001a32100882210, 0x14937000b2623001, 0x6b64016735000d73, 0x600422050016b62, 0x2d8313016c20400, 0x12b63020020202c8, 0x37000c723001b337, 0x101bdb6400a83210, 0x14f320002b370039, 0x75002043310004b, 0x650016b510003321], fw [0x216b63033320303, 0x72203022f3210119, 0x2300049721001a36, 0x83b5201502210, 0x2d3300001301034, 0x13600341350037b2, 0x3009d3060072312, 0x6531200b630201, 0x3e741010f2300037, 0x7130163316000e21, 0x2023a20500fb3010, 0x25a3500004620021, 0x9b510216b5101192, 0x21005bb630133340, 0x2d120702b020501, 0x7d3500035361037a, 0x206017c221003534, 0x1041936002e42020, 0x18f250013eb1200a, 0x82420259b5000c32, 0x5004453600049b25, 0x438350018333001, 0x5d221030d31200c1, 0x716012730402c7b6, 0x5d33001972040, 0x2dd230002b210016, 0x4304003ab6203362, 0x40219b640216b64], fw [0x1a837000a5b2401, 0x4f3300384321004f, 0x360004e27002feb2, 0x1003766200b2b130, 0xb1b130269250025, 0x3b24002430100562, 0x43009bb6400a5620, 0x6d713009bb6202, 0xd5b5000fe30401ec, 0x242028a31502e7b6, 0x2382030092b250, 0x2352040072372026, 0xab51029a204007a2, 0x100072352004f305, 0x70340007037000, 0x2565200d9303007b, 0x34000b6303013730, 0x40181b5000f23070, 0x29362009d370002, 0x5640009bb5302ee3, 0x6000e82410083b63, 0x34830600f525003, 0xeb3310133350004f, 0x3400220204007cb2, 0x40092b130253b510, 0x2feb6100d935003a, 0x9221001e351000d3, 0x1035b3700062203], fw [0x6a321000131600, 0xd220300d6231043e, 0x350010022000f522, 0x100eab5201023400, 0x456304026ab5400d, 0x4b030087324002b3, 0x1200dfb1200d0232, 0x3f9304009f76001, 0x9e210002b3030198, 0x321011a306004573, 0x1014731202dc3600, 0x5b630037823100f, 0x933000c2b6302aa3, 0x1500fd36202c6350, 0x259b54033c30603, 0x6c20502d120300cb, 0x360033320400e822, 0x10124a1203072400, 0x253b5300b2b0200b, 0x1b2401b721203a02, 0x301f23040093221, 0x2ee350020725102, 0xe0250018337202e8, 0xb60006c3040224b5, 0x8622401333700, 0x1122500207350000, 0x6321034f370008d3, 0x6200d476000c1b62], fw [0x21020500b631204, 0x30501c92250064, 0x34001c63500105b6, 0x403f330501953500, 0x6033201be315008, 0x2340001b313006b2, 0x20001931302ee370, 0xa5640002431500, 0xbc3210207306010e, 0xb63022d30401bdb0, 0x503ada6102da3310, 0x3320302f0230038, 0x3240016c30203a83, 0x610385b600105b23, 0x16c20601d133600, 0x483500181b610448, 0x303008a303025976, 0x2b020400862250, 0x2f1205000d371002, 0xb36001f420303a83, 0x1403603210114721, 0xec332003931201, 0xdd25000d73700035, 0x3320087352016c20, 0x7041f20400dfb640, 0xad706024e340030, 0xbb0500d4b64041e2, 0x40006b22502e6205], fw [0x44212001, 0x330003322101c63, 0x6000853700065370, 0x97316010736201, 0xe8371029a203000f, 0x2020390b04010e72, 0x6010d726009bb610, 0x345305005a205007, 0xcb0302e7b640190a, 0x10400304031f220, 0x2b8304000d33201, 0xdf225008d313000d, 0x31602a6203012d37, 0x1028020602e7b210, 0x2201026d340042, 0xa03007a330009ba, 0x100ee260020f212, 0x24d20500c620200, 0x9730100483400075, 0x35202c8340000632, 0x1fa34001122060, 0x114b6303b3212009, 0xa231035a26000aa3, 0x403bb2140390a51]]
def PTl7 : List ℕ := [fw [0x2000001872100, 0x17210018b400008, 0x70300093050010a7, 0x2b3600012b640, 0x38a70001a730003, 0x61000012f5300166, 0x40025b300003a70, 0x11b63000460400, 0x7a200013b610039, 0xa600025606002bb7, 0x10036b300044b300, 0xa020012b12000, 0x9b04000b7050007a, 0x40000fa700010b73, 0x17e34002bb0300, 0x11b5100017300009, 0x7210014e630029b2, 0x10018a300005b500, 0x6205002cf30002, 0x21020010b6100372, 0x300046210001000, 0xfb72002ab5200, 0xab03001e221002c, 0xe0400037060007b5, 0x14e53002bb500, 0x396040000000000, 0x83060012e6300197, 0x40009760002b613], fw [0xfa500017e5200, 0x12102001a370003f, 0x1000006a21000271, 0x60039a500014f630, 0x136060018b74000, 0xf706000eb40001ab, 0x7100111010009603, 0x14101003e60300, 0x17b630014e130019, 0xb730012e02002db6, 0x10016b010010b400, 0x10a40003fa70001, 0x4e1200050000037b, 0x40003db300018b21, 0x124020015b7100, 0x7a3000426060017, 0xb120012f63003db7, 0x1b700009b600, 0x16b730004000001, 0x4f130012105001b6, 0x3000426040040a60, 0x12e530010b6000, 0x17e0200157210015, 0xb630011104000a37, 0x12e5200030000, 0x44b200014b52001, 0x3b720003b500012f, 0x60003db500003b30], fw [0x17401002e10100, 0x3c7050014e05002c, 0xf04003c703002ce3, 0xa00000171020, 0xea520002605003, 0x8b61001c72500093, 0x70000a304003d100, 0x3ba70001cb6300, 0x1622100090000008, 0xb700005a70001920, 0x30014e42001a3600, 0x1bb61000b313001, 0xa340001440500125, 0x100080000007000, 0x12650001410200, 0x8a50003bb20001c, 0x3040009703001740, 0x20018b7000087500, 0x60000027603000, 0xa321000b725000a3, 0x60032b71000a603, 0x2db510038b5000, 0x1ab2400171050037, 0xb700036b62002b70, 0x30012f400030b610, 0x19b25001aa30001, 0x2401000e3210001a, 0x600044a500014402], fw [0xb0000005a7100, 0x9625001b1010018, 0x750003ab61003ba6, 0x1eb63001aa600, 0xa040017f14004, 0x260700175040012e, 0x650008604002fb30, 0x19204001250600, 0x2100002b7500014, 0xf030005321003672, 0x10014f54000fb700, 0x1e604002c100001, 0x2e64001db040000a, 0x100175010003606, 0x372050037a7000, 0x460500145040030, 0xb40001b105003ea7, 0x23250021a700, 0xcb600040a70000, 0x22210007a5000377, 0x30020b600006a05, 0x1cb750030b5000, 0x4607001db720044, 0xa60001cb72000c32, 0x1000b60600145050, 0x1cb500017e42000, 0x8b06001240000372, 0x2003c321003f605], fw [0xa350001c32100, 0x12f500003b70003b, 0xa40000f000002035, 0x5b60003fa600, 0x3bb600008a70001, 0x7f42000ca700006b, 0x510044b500012f13, 0x22104003db6200, 0x1a75000166030001, 0x740002d6210023b7, 0x40014f420021a600, 0x24b51001ab30000, 0x42210010a300014e, 0x32003ea400022b62, 0xa770000e00000, 0x21b740020b250023, 0xb620017e65001671, 0x70018330001ca700, 0x175060009321002, 0x93210002602000a1, 0x9b05000c000, 0x39713002ea0300, 0x2ea020017e630022, 0xb510021b01001671, 0x500257020020b730, 0x47070001340001, 0xfb130014e610012e, 0x3200046030014506], fw [0xcb40002a70400, 0x411000017f53003f, 0xb510006704004260, 0x50010a410014f610, 0x2fb500013000001, 0x2505000ab0400307, 0x4000241010030703, 0x9770001200000, 0x2704002ef05000a, 0xb700014400002164, 0x14f4300061000, 0x3ea600026b73000, 0x2604001570600110, 0x3f6400025b73, 0x32605004160300, 0x1c7030025b700030, 0xb030011705002bb6, 0x174000005a500, 0x2d6030008704001, 0x2f65000cb7000137, 0x6000ab060010000, 0x2e500000eb5000, 0x26b6200221010018, 0x32100211010019a6, 0x1000830300216050, 0x3a500012f54003, 0x971400125000014f, 0x530024104002ef02], fw [0x24b400002b1600, 0x1c3700029b230001, 0xb24003db60002d60, 0x40037702001ab500, 0x1ab60002fb70001, 0xe603002b77000171, 0x100041000012e50, 0x13704001a00000, 0x1b650019000002f, 0x7300020100003ab6, 0xea5000297300, 0x7b300017505000, 0xb53003f240000cb, 0x3000180000009303, 0xb7140019a2100, 0x17000000ea71002d, 0x60500160000018b5, 0x17e300005b700, 0x27b750042603000, 0x1b21001f60400145, 0x1000d604002b303, 0x3bb50002a70300, 0x6606001c7600017, 0xf650012e03000d30, 0x400121010028b620, 0x39650003ba50002, 0x7b63000862600001, 0x40014a040030b60], fw [0x10b52002cf5200, 0x6705002ce020006, 0xb6500026030025a5, 0x970400153210, 0x38b70002fb60000, 0x11000004b73000f6, 0x6000f100002ee05, 0xa7500005b5200, 0x326030017f020032, 0xa030022705003970, 0x40008b0300121000, 0x3b610004602001, 0x2e40004060300001, 0x60002b140025604, 0x4b64001810000, 0x217050021a400044, 0xa40002bb24001962, 0x10038702002b3210, 0xd6050041a70000, 0x5b640003b530010a, 0x210002b250002a21, 0x3cb05002ab7000, 0x16615001b0000036, 0x321002bb730004b7, 0x50029b74001aa510, 0x1aa500025602002, 0xfb40003c7210003b, 0x64002ab63001c603], fw [0xb3250007b6300, 0xab750001b100020, 0xb70000b704002ef1, 0x30037705001aa310, 0x9b62000eb70001, 0xa7700027100002ef, 0x40006b63002e105, 0x416050029b5000, 0x2ee06002ee53002b, 0x3500022000002100, 0x1d6050008b250, 0x2bb700007b51003, 0x9250002ee52001f0, 0x10b720004705, 0x2cf620001b6000, 0xab16002c1050006, 0xb24000f603001620, 0x4001eb5000175000, 0x16203002ce52000, 0x9b150017f30001e0, 0x2db740006703, 0x2db720021a6100, 0x36b70003bb400027, 0x7040008b16002ee0, 0x40007b640017e600, 0x29b300032607001, 0x96060005b610007b, 0x700038602002cb63], fw [0xeb62000ea3000, 0xbb750003100002c, 0xf140010100002500, 0x2705002e5060, 0x30340000db65002, 0xc504000cb64001fa, 0x700031101002f100, 0x1a40001360400, 0x1610000013210006, 0x605001c350003bb7, 0x103002c5010, 0x3e1000030303000, 0xbb16002ee42003c3, 0x5002f740001e621, 0x4704002c63000, 0x17100000e100002e, 0x4060038a40001461, 0x4001a7600019a030, 0x2e102003b640001, 0xa740001c30300087, 0x600416040017e04, 0xab14001910000, 0x2cf50000ca500015, 0x1000021a51001cb2, 0x1003c7070009b030, 0x9b140000102002, 0x4000002c401003db, 0x40002e4020008b14], fw [0x40a50003a70700, 0xf7030021b51001f, 0x100000fb52000a70, 0x3003ea50002a1000, 0x10b64002bb40003, 0x7a400013a5000106, 0x210021a310044b70, 0x7b60002f33000, 0x196050004b31002e, 0xe15003cb21001873, 0x2e5010005b200, 0x29100000eb61000, 0xd705003ba300036b, 0x400009b70000fb64, 0x2db70002070300, 0xb6050016a210008, 0xb500009100000db6, 0x30037603000cb630, 0x2ce650032604000, 0x2316001e606002c5, 0x6000eb54002ce63, 0x1ca51000bb1400, 0x97050004703000d, 0xb04000ab21002da0, 0x5002ef64000cb520, 0x19a040025706002, 0xe504003163000167, 0x6001cb040004706], fw [0x29330002b37000, 0x2c500002da70002c, 0xf53002cf42002d10, 0x10a500012b130, 0x17f500014500003, 0x6b50001d6030012f, 0x640014f02002ef63, 0x11b52002ba6000, 0x5603002d2210013, 0xb520012e540005a4, 0x32203001a3300, 0x197060023a40001, 0x2b540010b62003c7, 0x40026a60000eb60, 0x44a30002cf1200, 0x6b310001a700039, 0xa70000b6070011b4, 0x3001ea500014e020, 0x39660003b240003, 0x8b400037a6000297, 0x50002b1000012f42, 0x40100000a70600, 0x10b530006621000f, 0xb61003ba20002ef4, 0x20001a5000042030, 0x17e50001ea21000, 0x56260001a30002d6, 0x6002ee32000eb21], fw [0x3a704000b72700, 0x17e620027a700006, 0xa71000d6020017f6, 0x4002c10100066030, 0xb7060012106002, 0xe50500081000004a, 0x30025a700016301, 0x11106001763000, 0x17e12000d7030007, 0xa700014e62002160, 0x3000a704003a7050, 0x196070036b60001, 0x4f64001560500083, 0x4002c505003a703, 0x16b74001660500, 0x2ef1500213010014, 0xe520015b640044a2, 0x1c61300141000, 0x1c7040013a70001, 0x4b53001cb60003f6, 0x30015a700016b61, 0x12e62002ef4300, 0x16606002cf650008, 0x3700019b71003760, 0x50006604003bb300, 0x15b210004a21002, 0xb74000037010013b, 0x63000e7210012e12], fw [0x1c721000b60300, 0x1b5000347050002, 0x72500027030001b4, 0x2b1300276050, 0x236020006a70001, 0xe7060017e54001c1, 0x14406000ea70, 0x1b20000b60400, 0x10a60002ef06000c, 0xb210034000001710, 0x6000b314002f3400, 0x1b300025a30000, 0x10500207500014e, 0x1400051000014e60, 0x39603001662100, 0x29b700009623000a, 0x6040012f03001960, 0x40001b7500124060, 0x19713001e100001, 0x4106000460100057, 0x21001ab400025b50, 0x8603001d70300, 0xcb310000b630012, 0xf020016705002b76, 0x2a7000310000, 0xf7040016607001, 0xcb610001b23000d6, 0x30044a700003704], fw [0x37a03001410300, 0x16a0400121040016, 0xa030017f34001022, 0x10014f520024b600, 0x1cb700014e64000, 0x9360001fb62000ca, 0x710005b720005703, 0x11103000370200, 0x2d205000fb500018, 0x3500023b600014f0, 0x4001c770001eb520, 0x4b240011500000, 0x571300197140005b, 0x6300121030037b60, 0x44b40003870600, 0x30b700012f120020, 0xb7100126400012f4, 0x1003c7060003b730, 0x111020044640000, 0x50000257040004b, 0x710002b750039260, 0x17f04000010100, 0x18b30000c1000002, 0xb720017406002972, 0x10005b2100157050, 0x212400044240004, 0x1606002cf02001eb, 0x61002ee030003b62], fw [0x14502001ab7000, 0x14f050019221001c, 0x3600019726002ce6, 0xab50000ab250, 0x20a500023702000, 0x9b7200026060020b, 0x5000387030012403, 0x26602001250200, 0x17103001a100000a, 0xb130008b750007b7, 0x1002fa30001ea700, 0x93040009b13001, 0x4e030006b7400174, 0x40038a500008b04, 0x17f60002bb2100, 0x6b72000b1000004, 0x60600062210029b4, 0x8b130007b620, 0x1f605001a350000, 0xda70001fa60000cb, 0x500005b40001b500, 0x207040017f1200, 0x17e640006b610017, 0xf310014404001d60, 0x40032606000f6040, 0x3c1000009b21000, 0x8770000a3030014e, 0x40007b40002bb61], fw [0x8350002ce5000, 0x1c750000ca400029, 0x3500003a30001740, 0x300026210017f540, 0xdb74000db70000, 0xcb720015703000e7, 0x13000eb630044b60, 0x42100001cb0300, 0x21100000d7040023, 0x7030039100000bb2, 0x5000db620014f140, 0xcb610015b70000, 0x7b2000036040041a, 0x500027060014b60, 0x2cf60003010000, 0x1f603001b103000b, 0xb13000c7210005a6, 0x131000018b600, 0x124040037602004, 0x2b05002ab600026b, 0x600027b61002ab50, 0xa721002ef0300, 0x1750200136030036, 0xb21002e100001960, 0x30014f600007a600, 0x3a100001b102002, 0xda21000b71300144, 0x300036020027606], fw [0x2760, 0x40037a05000fb630, 0x386060001330002, 0x9b60002b340002ee, 0x2002b7210009a70, 0x40a40000eb3000, 0x157040032100002a, 0xb610003601000d10, 0x386030002b700, 0x12e130012e60000, 0x100000eb740037a, 0x2003fa400041205]]
def PTl8 : List ℕ := [fw [0xf510000f3000, 0xe100000e640000, 0x5060000e620000f5, 0x3000050300005050, 0xe300000405000, 0x10000004000000f, 0x6100001040000e41, 0xe400000b6200, 0xf410000b500000, 0xe610000e230000e5, 0x100004020000f430, 0x4010000500000, 0x102000040300001, 0x10000f500000e63, 0xf250000f2300, 0x4060000e430000, 0x1060000e600000f6, 0x30000e500000b510, 0xf620000e42000, 0xb420000f200000b, 0x5300001030000f10, 0xf210000e3100, 0x4040000e200000, 0xf650000e650000e2, 0x50000e4500005020, 0xf400000e21000, 0xf6000005010000f, 0x450000e530000105], fw [0x50400000000000f, 0x640000f420000f31]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 97 (Sgen 97 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_1 : span (Z 3) 1 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 1 0 = true := h_3_0_1
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_6 : span (Z 4) 6 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_18 : span (Z 4) 18 24 = true := @span_join (Z 4) 12 24 6 h_4_24_12 h_4_36_6
theorem j_4_0_42 : span (Z 4) 42 0 = true := @span_join (Z 4) 24 0 18 j_4_0_24 j_4_24_18
theorem z_4 : span (Z 4) 42 0 = true := j_4_0_42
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_108 : span (Z 5) 108 192 = true := @span_join (Z 5) 96 192 12 j_5_192_96 h_5_288_12
theorem j_5_0_300 : span (Z 5) 300 0 = true := @span_join (Z 5) 192 0 108 j_5_0_192 j_5_192_108
theorem z_5 : span (Z 5) 300 0 = true := j_5_0_300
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
theorem h_6_1452_10 : span (Z 6) 10 1452 = true := by decide +kernel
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
theorem j_6_1440_22 : span (Z 6) 22 1440 = true := @span_join (Z 6) 12 1440 10 h_6_1440_12 h_6_1452_10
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
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_118 : span (Z 6) 118 1344 = true := @span_join (Z 6) 96 1344 22 j_6_1344_96 j_6_1440_22
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_310 : span (Z 6) 310 1152 = true := @span_join (Z 6) 192 1152 118 j_6_1152_192 j_6_1344_118
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_694 : span (Z 6) 694 768 = true := @span_join (Z 6) 384 768 310 j_6_768_384 j_6_1152_310
theorem j_6_0_1462 : span (Z 6) 1462 0 = true := @span_join (Z 6) 768 0 694 j_6_0_768 j_6_768_694
theorem z_6 : span (Z 6) 1462 0 = true := j_6_0_1462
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
theorem h_7_1104_10 : span (Z 7) 10 1104 = true := by decide +kernel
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
theorem j_7_1056_58 : span (Z 7) 58 1056 = true := @span_join (Z 7) 48 1056 10 j_7_1056_48 h_7_1104_10
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_154 : span (Z 7) 154 960 = true := @span_join (Z 7) 96 960 58 j_7_960_96 j_7_1056_58
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_346 : span (Z 7) 346 768 = true := @span_join (Z 7) 192 768 154 j_7_768_192 j_7_960_154
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1114 : span (Z 7) 1114 0 = true := @span_join (Z 7) 768 0 346 j_7_0_768 j_7_768_346
theorem z_7 : span (Z 7) 1114 0 = true := j_7_0_1114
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
  refine prove_base 7 97 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (1 : ℕ).testBit i.val, fun i => (65 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 14]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104187__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104187__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917831130616284141651525632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917831130616284141651525632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104187__k10.upper, PEqualNP.Outside.V_meta_104187__k10.lower⟩
