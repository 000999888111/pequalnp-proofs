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
namespace PEqualNP.Outside.V_meta_94352__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1517155715571557) 64) 0x1557155715571557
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20, 22, 24, 26, 28, 32, 33, 34, 36, 38, 40, 42, 44, 48, 49, 50, 52, 54, 56, 58, 60, 64, 65, 66, 68, 70, 72, 74, 76, 80, 81, 82, 84, 86, 88, 90, 92, 96, 97, 98, 100, 102, 104, 106, 108, 112, 113, 114, 116, 120, 122, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x101010101010101, 0x202020202020202, 0x404040404040404, 0x808080808080808, 0x1010101010101010, 0x2020202020202020, 0x4040404040404040, 0x8080808080808081, 0x101010101010102, 0x202020202020204, 0x404040404040408, 0x808080808080810, 0x1010101010101020, 0x2020202020202040, 0x4040404040404080, 0x8080808080808101, 0x101010101010202, 0x202020202020404, 0x404040404040808, 0x808080808081010, 0x1010101010102020, 0x2020202020204040, 0x4040404040408080, 0x8080808080810101, 0x101010101020202, 0x202020202040404, 0x404040404080808, 0x808080808101010, 0x1010101010202020, 0x2020202020404040, 0x4040404040808080, 0x8080808081010101, 0x101010102020202, 0x202020204040404, 0x404040408080808, 0x808080810101010, 0x1010101020202020, 0x2020202040404040, 0x4040404080808080, 0x8080808101010101, 0x101010202020202, 0x202020404040404, 0x404040808080808, 0x808081010101010, 0x1010102020202020, 0x2020204040404040, 0x4040408080808080, 0x8080810101010101, 0x101020202020202, 0x202040404040404, 0x404080808080808, 0x808101010101010, 0x1010202020202020, 0x2020404040404040, 0x4040808080808080, 0x8081010101010101, 0x102020202020202, 0x204040404040404, 0x408080808080808, 0x810101010101010, 0x1020202020202020, 0x2040404040404040, 0x4080808080808080, 0x8101010101010101, 0x7fffffffffffffff, 0x1, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x3f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x3ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffe0000, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x122a2a2a2a2a2a2a, 0x2454545454545454, 0x48a8a8a8a8a8a8a8, 0x9151515151515151, 0x22a2a2a2a2a2a2a2, 0x4545454545454544, 0x8a8a8a8a8a8a8a89, 0x1515151515151512, 0x2a2a2a2a2a2a2a24, 0x5454545454545448, 0xa8a8a8a8a8a8a891, 0x5151515151515122, 0xa2a2a2a2a2a2a245, 0x454545454545448a, 0x8a8a8a8a8a8a8915, 0x151515151515122a, 0x2a2a2a2a2a2a2454, 0x54545454545448a8, 0xa8a8a8a8a8a89151, 0x51515151515122a2, 0xa2a2a2a2a2a24545, 0x4545454545448a8a, 0x8a8a8a8a8a891515, 0x1515151515122a2a, 0x2a2a2a2a2a245454, 0x545454545448a8a8, 0xa8a8a8a8a8915151, 0x515151515122a2a2, 0xa2a2a2a2a2454545, 0x45454545448a8a8a, 0x8a8a8a8a89151515, 0x15151515122a2a2a, 0x2a2a2a2a24545454, 0x5454545448a8a8a8, 0xa8a8a8a891515151, 0x5151515122a2a2a2, 0xa2a2a2a245454545, 0x454545448a8a8a8a, 0x8a8a8a8915151515, 0x151515122a2a2a2a, 0x2a2a2a2454545454, 0x54545448a8a8a8a8, 0xa8a8a89151515151, 0x51515122a2a2a2a2, 0xa2a2a24545454545, 0x4545448a8a8a8a8a, 0x8a8a891515151515, 0x1515122a2a2a2a2a, 0x2a2a245454545454, 0x545448a8a8a8a8a8, 0xa8a8915151515151, 0x515122a2a2a2a2a2, 0xa2a2454545454545, 0x45448a8a8a8a8a8a, 0x8a89151515151515, 0x15122a2a2a2a2a2a, 0x2a24545454545454, 0x5448a8a8a8a8a8a8, 0xa891515151515151, 0x5122a2a2a2a2a2a2, 0xa245454545454545, 0x448a8a8a8a8a8a8a, 0x8915151515151515, 0x122a2a2a2a2a2a2a, 0x7fffffffffffffff, 0xfffffffffffffffe, 0x3, 0xfffffffffffffff8, 0xf, 0xffffffffffffffff, 0xffffffffffffffc0, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x7ff, 0xfffffffffffff000, 0x1fff, 0xffffffffffffc000, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x7ffff, 0xfffffffffff00000, 0x1fffff, 0xffffffffffc00000, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x7ffffff, 0xfffffffff0000000, 0x1fffffff, 0xffffffffc0000000, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x7ffffffff, 0xfffffff000000000, 0x1fffffffff, 0xffffffc000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x7ffffffffff, 0xfffff00000000000, 0x1fffffffffff, 0xffffc00000000000, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x7ffffffffffff, 0xfff0000000000000, 0x1fffffffffffff, 0xffc0000000000000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x7ffffffffffffff, 0xf000000000000000, 0x1fffffffffffffff, 0xc000000000000000, 0x7fffffffffffffff], fw [0x244c4c4c4c4c4c4c, 0x4898989898989898, 0x9131313131313131, 0x2262626262626262, 0x44c4c4c4c4c4c4c4, 0x8989898989898989, 0x1313131313131312, 0x2626262626262624, 0x4c4c4c4c4c4c4c48, 0x9898989898989891, 0x3131313131313122, 0x6262626262626244, 0xc4c4c4c4c4c4c489, 0x8989898989898913, 0x1313131313131226, 0x262626262626244c, 0x4c4c4c4c4c4c4898, 0x9898989898989131, 0x3131313131312262, 0x62626262626244c4, 0xc4c4c4c4c4c48989, 0x8989898989891313, 0x1313131313122626, 0x2626262626244c4c, 0x4c4c4c4c4c489898, 0x9898989898913131, 0x3131313131226262, 0x626262626244c4c4, 0xc4c4c4c4c4898989, 0x8989898989131313, 0x1313131312262626, 0x26262626244c4c4c, 0x4c4c4c4c48989898, 0x9898989891313131, 0x3131313122626262, 0x6262626244c4c4c4, 0xc4c4c4c489898989, 0x8989898913131313, 0x1313131226262626, 0x262626244c4c4c4c, 0x4c4c4c4898989898, 0x9898989131313131, 0x3131312262626262, 0x62626244c4c4c4c4, 0xc4c4c48989898989, 0x8989891313131313, 0x1313122626262626, 0x2626244c4c4c4c4c, 0x4c4c489898989898, 0x9898913131313131, 0x3131226262626262, 0x626244c4c4c4c4c4, 0xc4c4898989898989, 0x8989131313131313, 0x1312262626262626, 0x26244c4c4c4c4c4c, 0x4c48989898989898, 0x9891313131313131, 0x3122626262626262, 0x6244c4c4c4c4c4c4, 0xc489898989898989, 0x8913131313131313, 0x1226262626262626, 0x244c4c4c4c4c4c4c, 0x7fffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x1fff, 0xffffffffffffffff, 0xffffffffffff8000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x0, 0x1fffff, 0xffffffffffffffff, 0xffffffffff800000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffff80000000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x0, 0x1fffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x1fffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0x0, 0x1fffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x0, 0x1fffffffffffffff, 0xffffffffffffffff, 0x8000000000000000], fw [0x3870707070707070, 0x70e0e0e0e0e0e0e0, 0xe1c1c1c1c1c1c1c1, 0xc383838383838383, 0x8707070707070707, 0xe0e0e0e0e0e0e0e, 0x1c1c1c1c1c1c1c1c, 0x3838383838383838, 0x7070707070707070, 0xe0e0e0e0e0e0e0e1, 0xc1c1c1c1c1c1c1c3, 0x8383838383838387, 0x70707070707070e, 0xe0e0e0e0e0e0e1c, 0x1c1c1c1c1c1c1c38, 0x3838383838383870, 0x70707070707070e0, 0xe0e0e0e0e0e0e1c1, 0xc1c1c1c1c1c1c383, 0x8383838383838707, 0x707070707070e0e, 0xe0e0e0e0e0e1c1c, 0x1c1c1c1c1c1c3838, 0x3838383838387070, 0x707070707070e0e0, 0xe0e0e0e0e0e1c1c1, 0xc1c1c1c1c1c38383, 0x8383838383870707, 0x7070707070e0e0e, 0xe0e0e0e0e1c1c1c, 0x1c1c1c1c1c383838, 0x3838383838707070, 0x7070707070e0e0e0, 0xe0e0e0e0e1c1c1c1, 0xc1c1c1c1c3838383, 0x8383838387070707, 0x70707070e0e0e0e, 0xe0e0e0e1c1c1c1c, 0x1c1c1c1c38383838, 0x3838383870707070, 0x70707070e0e0e0e0, 0xe0e0e0e1c1c1c1c1, 0xc1c1c1c383838383, 0x8383838707070707, 0x707070e0e0e0e0e, 0xe0e0e1c1c1c1c1c, 0x1c1c1c3838383838, 0x3838387070707070, 0x707070e0e0e0e0e0, 0xe0e0e1c1c1c1c1c1, 0xc1c1c38383838383, 0x8383870707070707, 0x7070e0e0e0e0e0e, 0xe0e1c1c1c1c1c1c, 0x1c1c383838383838, 0x3838707070707070, 0x7070e0e0e0e0e0e0, 0xe0e1c1c1c1c1c1c1, 0xc1c3838383838383, 0x8387070707070707, 0x70e0e0e0e0e0e0e, 0xe1c1c1c1c1c1c1c, 0x1c38383838383838, 0x3870707070707070, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0x0, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x0, 0x0], fw [0x3f807f807f807f80, 0x7f00ff00ff00ff00, 0xfe01fe01fe01fe01, 0xfc03fc03fc03fc03, 0xf807f807f807f807, 0xf00ff00ff00ff00f, 0xe01fe01fe01fe01f, 0xc03fc03fc03fc03f, 0x807f807f807f807f, 0xff00ff00ff00fe, 0x1fe01fe01fe01fc, 0x3fc03fc03fc03f8, 0x7f807f807f807f0, 0xff00ff00ff00fe0, 0x1fe01fe01fe01fc0, 0x3fc03fc03fc03f80, 0x7f807f807f807f00, 0xff00ff00ff00fe01, 0xfe01fe01fe01fc03, 0xfc03fc03fc03f807, 0xf807f807f807f00f, 0xf00ff00ff00fe01f, 0xe01fe01fe01fc03f, 0xc03fc03fc03f807f, 0x807f807f807f00ff, 0xff00ff00fe01fe, 0x1fe01fe01fc03fc, 0x3fc03fc03f807f8, 0x7f807f807f00ff0, 0xff00ff00fe01fe0, 0x1fe01fe01fc03fc0, 0x3fc03fc03f807f80, 0x7f807f807f00ff00, 0xff00ff00fe01fe01, 0xfe01fe01fc03fc03, 0xfc03fc03f807f807, 0xf807f807f00ff00f, 0xf00ff00fe01fe01f, 0xe01fe01fc03fc03f, 0xc03fc03f807f807f, 0x807f807f00ff00ff, 0xff00fe01fe01fe, 0x1fe01fc03fc03fc, 0x3fc03f807f807f8, 0x7f807f00ff00ff0, 0xff00fe01fe01fe0, 0x1fe01fc03fc03fc0, 0x3fc03f807f807f80, 0x7f807f00ff00ff00, 0xff00fe01fe01fe01, 0xfe01fc03fc03fc03, 0xfc03f807f807f807, 0xf807f00ff00ff00f, 0xf00fe01fe01fe01f, 0xe01fc03fc03fc03f, 0xc03f807f807f807f, 0x807f00ff00ff00ff, 0xfe01fe01fe01fe, 0x1fc03fc03fc03fc, 0x3f807f807f807f8, 0x7f00ff00ff00ff0, 0xfe01fe01fe01fe0, 0x1fc03fc03fc03fc0, 0x3f807f807f807f80, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff80007fff8000, 0x7fff0000ffff0000, 0xfffe0001fffe0001, 0xfffc0003fffc0003, 0xfff80007fff80007, 0xfff0000ffff0000f, 0xffe0001fffe0001f, 0xffc0003fffc0003f, 0xff80007fff80007f, 0xff0000ffff0000ff, 0xfe0001fffe0001ff, 0xfc0003fffc0003ff, 0xf80007fff80007ff, 0xf0000ffff0000fff, 0xe0001fffe0001fff, 0xc0003fffc0003fff, 0x80007fff80007fff, 0xffff0000fffe, 0x1fffe0001fffc, 0x3fffc0003fff8, 0x7fff80007fff0, 0xffff0000fffe0, 0x1fffe0001fffc0, 0x3fffc0003fff80, 0x7fff80007fff00, 0xffff0000fffe00, 0x1fffe0001fffc00, 0x3fffc0003fff800, 0x7fff80007fff000, 0xffff0000fffe000, 0x1fffe0001fffc000, 0x3fffc0003fff8000, 0x7fff80007fff0000, 0xffff0000fffe0001, 0xfffe0001fffc0003, 0xfffc0003fff80007, 0xfff80007fff0000f, 0xfff0000fffe0001f, 0xffe0001fffc0003f, 0xffc0003fff80007f, 0xff80007fff0000ff, 0xff0000fffe0001ff, 0xfe0001fffc0003ff, 0xfc0003fff80007ff, 0xf80007fff0000fff, 0xf0000fffe0001fff, 0xe0001fffc0003fff, 0xc0003fff80007fff, 0x80007fff0000ffff, 0xfffe0001fffe, 0x1fffc0003fffc, 0x3fff80007fff8, 0x7fff0000ffff0, 0xfffe0001fffe0, 0x1fffc0003fffc0, 0x3fff80007fff80, 0x7fff0000ffff00, 0xfffe0001fffe00, 0x1fffc0003fffc00, 0x3fff80007fff800, 0x7fff0000ffff000, 0xfffe0001fffe000, 0x1fffc0003fffc000, 0x3fff80007fff8000, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff80000000, 0x7fffffff00000000, 0xfffffffe00000001, 0xfffffffc00000003, 0xfffffff800000007, 0xfffffff00000000f, 0xffffffe00000001f, 0xffffffc00000003f, 0xffffff800000007f, 0xffffff00000000ff, 0xfffffe00000001ff, 0xfffffc00000003ff, 0xfffff800000007ff, 0xfffff00000000fff, 0xffffe00000001fff, 0xffffc00000003fff, 0xffff800000007fff, 0xffff00000000ffff, 0xfffe00000001ffff, 0xfffc00000003ffff, 0xfff800000007ffff, 0xfff00000000fffff, 0xffe00000001fffff, 0xffc00000003fffff, 0xff800000007fffff, 0xff00000000ffffff, 0xfe00000001ffffff, 0xfc00000003ffffff, 0xf800000007ffffff, 0xf00000000fffffff, 0xe00000001fffffff, 0xc00000003fffffff, 0x800000007fffffff, 0xfffffffe, 0x1fffffffc, 0x3fffffff8, 0x7fffffff0, 0xfffffffe0, 0x1fffffffc0, 0x3fffffff80, 0x7fffffff00, 0xfffffffe00, 0x1fffffffc00, 0x3fffffff800, 0x7fffffff000, 0xfffffffe000, 0x1fffffffc000, 0x3fffffff8000, 0x7fffffff0000, 0xfffffffe0000, 0x1fffffffc0000, 0x3fffffff80000, 0x7fffffff00000, 0xfffffffe00000, 0x1fffffffc00000, 0x3fffffff800000, 0x7fffffff000000, 0xfffffffe000000, 0x1fffffffc000000, 0x3fffffff8000000, 0x7fffffff0000000, 0xfffffffe0000000, 0x1fffffffc0000000, 0x3fffffff80000000, 0x7fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 35
  | 5 => 356
  | 6 => 1213
  | 7 => 737
  | 8 => 85
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffb929b2f, 0xe1447fafe12a7358, 0xdca094dbd4e03b56, 0xcacfcf5fc48bbdaf, 0xbaa825aeb0bb2311, 0xafcab7459bcc9e93, 0x905f6b5e8e9e15ff, 0x8cae66248a67fad5, 0x88656307862723b9, 0x7fe387717a371b20, 0x698c441b696c4d95, 0x68a249275f60f74a, 0x50a12f544e2ccfd6, 0x4cce734d4c277e7a, 0x4a6eb14d3c0d7c4f, 0x319063562285b8fd, 0x1faf24661e94d577, 0x169acd2005c3f442]]
def HTl5 : List ℕ := [fw [0x2f1818e22ef3131f, 0x2ee4d6b02e1d80f3, 0x2dbef1a52d5ac4c2, 0x2d39d8432d32e65c, 0x2b52899c29f411c5, 0x297e1a912814507a, 0x25bd9ae425984d8c, 0x256dad7c24e13fee, 0x23e7bc712398b46d, 0x237e842e2285b8fd, 0x224d997d213e2c86, 0x20c6ee63202f8a09, 0x1eb5751a1e68729c, 0x1df106bf1de93850, 0x1c9c39f91c870c3d, 0x1c4f10f01bd7b06d, 0x1bcd42f91bc14e69, 0x1b089aff18fb468f, 0x18b5b6b31895a180, 0x175b436717148a49, 0x16f5835313eaca24, 0x122d52311180d02f, 0x113b2f6510bb0af2, 0x104ba8690b38b9ac, 0x9bbc5d10941ea3b, 0x900ccba08a6ca69, 0x8a5c13207eb5f4e, 0x67da19d05a9f024, 0x4aa58cf043139c8, 0x3ee58bd02ea2c0c, 0x24127a901ebfba6, 0x11a8427006d9ad3], fw [0x5c9bd33d5c12a783, 0x5c03df4c5b18cbe4, 0x58d331df58ad5593, 0x564b6ee55641cce9, 0x5580a9e254c75fd8, 0x546a64855392475d, 0x52fd1f3c52205da9, 0x514eca114fd5ffab, 0x4f629c6d4f054422, 0x4dfed52b4da273d2, 0x4d79c29a4d1a85d0, 0x4cc8b4764bfb209e, 0x4bce7ef84bb96f2c, 0x4b290f8447dcb435, 0x46e4f449460a08b9, 0x4548333b44dc4d4a, 0x44755599431851f2, 0x42d1dc9d42905994, 0x42249056411788b4, 0x40c829173f3069b6, 0x3eec79a43e6197f0, 0x3e58aeca3dfc1f01, 0x3d6cc55d3d2b0cea, 0x3c427b203b76374b, 0x3b6e3cf83addd8bb, 0x37ae28bb3681ba53, 0x35c238d134dc8e19, 0x34cf42aa34924511, 0x34736b1934048021, 0x33e803ac3294ce9d, 0x321415003151623c, 0x3128fc702f462046], fw [0x8df6b1878da954bb, 0x8d97d8e08d2af874, 0x8d15b0e48c19b0d4, 0x8a804c9a89f4bc83, 0x87f422478642c5a4, 0x863bbe3584000bac, 0x836998778305c54c, 0x81f0672781985051, 0x7f3ef6e47f045668, 0x7ef54ac37e1a5f33, 0x7d540b4c7c48ab0f, 0x7954a13e794890c2, 0x78f4f91178483784, 0x7831fb6277d779e8, 0x76aff3d976173948, 0x7473d560731fe2b8, 0x725848026ebf348f, 0x6e702c8b6e6657e5, 0x6da2332c6cd986ab, 0x6c58755e6c14d69b, 0x6b060f06698f1c7b, 0x6844d951683eb5fa, 0x67cdd5716773b217, 0x674af6a466a4bb17, 0x661b9976654bcc93, 0x65433cd6647ba68a, 0x641e2ab3638d2ed1, 0x62e8bd5462a5e001, 0x625e139d61f6e30b, 0x61d0f68460e5d6a3, 0x60a0d6e9606e9e5b, 0x5ee40a365caf5df5], fw [0xb1872b3cb12192be, 0xb055f86aaf42ee4c, 0xaef13b15adfdfe07, 0xad4e7f9cad358bbb, 0xacfbe275acef5b98, 0xab461679ab0e8d94, 0xaa410650a9f6b87d, 0xa88ece94a86b59e4, 0xa6c70d35a687e278, 0xa6358a2fa6334c3a, 0xa60951a3a55c89f4, 0xa3bb214fa24d1d7a, 0xa19b6d9ba0df44e3, 0xa069e040a03d88d3, 0xa03bae8b9fe816da, 0x9ed06b939b98a406, 0x9b0282a99b00f655, 0x9a3d4c359a364392, 0x9a073985995307c3, 0x990941b39871620d, 0x97f3941097f1fdee, 0x97f12fe596d3704b, 0x96b3c82995b25258, 0x95634a5494c20859, 0x9375f461934b9327, 0x9340d1c192a70b69, 0x91bc6c6791ab3679, 0x916e788b911f9620, 0x90823a44907afb68, 0x905f6b5e8f9486e3, 0x8ef482b28e7502ab, 0x8e66cfe08e52225f], fw [0xe2aeb777e1a637b8, 0xdee52cd4de7291bb, 0xde642026dcdc7476, 0xdbf70e3edb6a4d0e, 0xd970beaad8ea3676, 0xd76e80d5d6a8ead0, 0xd428a984d36d63d4, 0xd2393442d21a2250, 0xd1b2ac34d159dfc7, 0xd0bc5b47d07f9262, 0xcce7f61dcafcf93b, 0xca8e3becca30d12a, 0xc9ccc2e1c935af4b, 0xc8dc24b4c7a4dd5d, 0xc799ac38c76aae0e, 0xc5e392cfc4b90e90, 0xc49c17e9c47204b0, 0xc42a074ec2aef206, 0xc067d822c05d3fee, 0xc03fdbcac0375a1c, 0xc02361f1bffb0ca8, 0xbfac04a4bf81125c, 0xbf5c2ac3bf030107, 0xbee51bb7be6ddd94, 0xbdc4244ebdb9e53a, 0xbd5cc029bc41d761, 0xbc1160ebbac3b5b8, 0xba9fa748b9d6f92a, 0xb9ce601fb8af8a30, 0xb7e09330b5d6ab79, 0xb5a328cfb4c906ea, 0xb49c7284b1f718ad], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe7163d4fde63243, 0xfd48e437fd1c246c, 0xfcd7111bfc81ee92, 0xfc62dca0fa8b7fee, 0xf95bff9ff911c668, 0xf88878c2f80b6322, 0xf7c8aa7af7bc5b1e, 0xf5a91c2bf4ce309b, 0xf38136a7f0bfe0aa, 0xf0becd07f0066098, 0xeff0e9aaeec96a5b, 0xed2e2a50ecd95d64, 0xea9cec0aea8db261, 0xe9a4e513e9a20fcf, 0xe92dd607e7167fba, 0xe6a23f19e55ed616, 0xe47d9075e446e01d, 0xe4004a31e2c8a803]]
def HTl6 : List ℕ := [fw [0xa93b3360a4293d5, 0x9c91be909bbc5d1, 0x9a3c993097ceeff, 0x94175de09354eb0, 0x8d3840708813836, 0x833df8b07ffd606, 0x7b53cce07a2bcb5, 0x74a0f8106d086f3, 0x6cc7ceb068ee4c6, 0x66404d206562926, 0x61e631d061d05c8, 0x5fd850605f515b5, 0x4e236dc04a5c76b, 0x48f949c047139b4, 0x46f0b7b04594c94, 0x45133580448505c, 0x4279da0041620a9, 0x415beeb03f9e26c, 0x3eb4e9603b4c038, 0x391cb750376a1f5, 0x361926d033f8900, 0x31bbee30313e288, 0x2fe7fb202ea2c0c, 0x2b663cb02b468b6, 0x2ad92cb02a9f296, 0x24725f70211d6e4, 0x1feae4401e97c7a, 0x12b667f01276a2b, 0x124957800a2a6d7, 0xa1c6ea00935ed4, 0x5f1dc2002b9874, 0x208a5c000889d0], fw [0x16b2b2ed160a334f, 0x15cdc5e615a815b3, 0x159ba1e8156235ed, 0x1544c5c415014e6d, 0x14f4fe7914903452, 0x146fe57c14232e36, 0x13db4f8213cfdee8, 0x13c93ba2138cdd7f, 0x1322858b1321e9b5, 0x12ba993312b4a5fd, 0x128c41c712595b4b, 0x11fcb9e3119beb96, 0x1143ddd5113d78cf, 0x11117da710da12fd, 0x10b5915610856826, 0x10782ee21076dda1, 0x103fde10102c7275, 0x1007fbeb10065cb7, 0xfcc336e0fa682fa, 0xf97dc7b0f7d0c2f, 0xf634f800f51b066, 0xed1f1ed0ec110f0, 0xebda68e0ea1eb47, 0xe9217aa0e7e0a5b, 0xe2364b40dadf7b3, 0xda123e60d4c7d38, 0xd25c24c0ce82256, 0xcdfebe70cd5d497, 0xca6e2dd0c7c7ff7, 0xc384b840b6c1bf4, 0xb1e171c0acf315f, 0xabcbf960ab91147], fw [0x22e2ad9222d3f191, 0x228e0f4e2201d3d8, 0x21bf995421b248ec, 0x21833b31217bfbc3, 0x212a97672123f203, 0x20db8f6320be1a69, 0x2063003e20011eb0, 0x1fce27371fccecf4, 0x1fc1540a1f9aedc9, 0x1f6a28211f6746f4, 0x1f4b19211f3d2f6a, 0x1ef2c1111ed7d76c, 0x1eb50b261e1d9552, 0x1e0227321dbbabf8, 0x1da318271d954b17, 0x1d93e8791d4e44e7, 0x1d41c5311c9c39f9, 0x1c5e44361c5c79f4, 0x1bc14e691b9aaf78, 0x1b8c084b1b7b1095, 0x1b73b50d1b6c5ff0, 0x1af11ea91ad56ec5, 0x1a4aa1881a25d8d0, 0x1a156eee1a0e799c, 0x19df14ef19ca4698, 0x19c612f218e6b3cd, 0x18d19cfb18d07280, 0x18ced54a18a663ed, 0x18a3b6511885052b, 0x17609fa017331b88, 0x1713e1bf16fc035b, 0x16deb8bb16b9be61], fw [0x309fc78a308ba4e5, 0x30700cc83060493a, 0x3059c1e42f27dda3, 0x2ef8182d2ecb7c4a, 0x2ec4b4482ea206e4, 0x2e7efadf2e429cbc, 0x2e34f35c2e308e45, 0x2e1e6f532da2fd93, 0x2d9b66242d89d959, 0x2d875ab82d7c7d51, 0x2c43e8922bb209aa, 0x2b70247b2b622944, 0x2b605be92acd8847, 0x2a9332442a307631, 0x2a275b812a0f8f83, 0x2a0edcac2a0ad851, 0x2a00e35529c3969c, 0x29c236d829bd9e4f, 0x299ad74e2999acda, 0x2989e347293e358b, 0x28fb551f28bce14c, 0x289d1c1328678701, 0x284d95882840baba, 0x280dfcc127e3cd9c, 0x27d572a1277ba5fe, 0x271eb63d26fa8711, 0x26c9fb3026a3fa62, 0x26843b5f25fdb6df, 0x25f4fab425f0e02f, 0x2440e56a23f112b9, 0x23e2d85423356ed3, 0x23221bb922e8a470], fw [0x3dac44d83da5d0b6, 0x3d69ffd03d39be70, 0x3cfd604d3ce3703e, 0x3c94f3fd3c4e72e0, 0x3bd057d03ba6c96a, 0x3b7b46af3b452de0, 0x3b437e133b2e09b0, 0x3b2439023a9c40e1, 0x3a8ccc1d3a531e20, 0x3a3386c939ee2d39, 0x39dbc5b939a3b874, 0x393f0f8c391aac3d, 0x38aa7992388f095f, 0x38716b35383eee72, 0x383cda72380418c6, 0x37ee8d2937ae28bb, 0x3781a4df3748753e, 0x3719a63a36fa7066, 0x366ae59b35e1999f, 0x35bed2cd35167030, 0x3506c0d434df0983, 0x34bb4fd53494d42c, 0x349441af342627b4, 0x338d9ec63305c7c8, 0x32c9f28632adabbc, 0x326b3e10325ea3b8, 0x3255175b32489056, 0x3210107c31fd9c92, 0x31ab988331aa76c7, 0x31872e873115e0cd, 0x310ab0a530e007b3, 0x30b18fea30ae50e6], fw [0x4eaada654e9c37c4, 0x4e42439c4d5d8d6a, 0x4d042dc74cd6c99e, 0x4bd360ac4b9d33f9, 0x4b05593a4af8027a, 0x4ad805e44a5d60c6, 0x4a4c12314a16e187, 0x49e0a44149dbecd5, 0x4971a461491f9060, 0x491ef28748c0bac0, 0x48bf543c48aac43f, 0x489cba8f486c2fff, 0x484ae18247dc89e8, 0x475769df472c2ec6, 0x46fc85ae46cd77f3, 0x469da5e84603bcda, 0x45fb3e0345b5802b, 0x45946e6f455cd3b2, 0x4510b31b44d2a0a6, 0x4427cf3f441c669b, 0x441265d4434f97bd, 0x430a531042f44d0b, 0x42ef1e3d42e76163, 0x42c967c14280a0bd, 0x4211f8ff417512da, 0x415c7e84405533fb, 0x4014b7933fd9d196, 0x3fc4bac43fb66b3a, 0x3f1bfe733ecabc46, 0x3eae3eff3e76f9d0, 0x3e5a73553e29074c, 0x3e04824c3de01fec], fw [0x5c46cd6b5c0daf5c, 0x5bf452d35be1756d, 0x5be0751b5bd687ba, 0x5bb18b1b5b9cfe3d, 0x5b9c957a5aac9706, 0x5aaa81435a8653a7, 0x5a5d28985a25290b, 0x59c29f6659af9ec1, 0x59960c52599391ab, 0x58d4508858ca7815, 0x58a7fbb1589d9490, 0x58597bc75828eb69, 0x582583a7581a7cce, 0x5808fe965792cd18, 0x576964f356d1d8e8, 0x569e7fe956938ed4, 0x56605bcb563ff872, 0x563105ec5609e9ef, 0x55eb35f655b893e5, 0x55aae394559e0ced, 0x54d2c44154aef7c0, 0x54961b5c5494a7f6, 0x54853929545796fc, 0x53ec43a653c026e6, 0x53985dcb52da329d, 0x5286266d52719e82, 0x5256f2ea51d7e540, 0x5197cbe85167708d, 0x511eff9950638646, 0x503153545002f6c3, 0x4f670cba4f1b31e9, 0x4ebb2d0c4eb04adb], fw [0x6dae45156d98520d, 0x6d951e446d90c3b1, 0x6d4552516d1b69b6, 0x6d1a9edf6d0a2f2c, 0x6d0692286cebc06b, 0x6cc85c546c971172, 0x6c5ab34f6bfbb3cd, 0x6ada49006a58e6d0, 0x6a50d35a6a49d337, 0x6a3ebf126a3d719d, 0x6a16f6c16a0d7514, 0x6929fb1f690516c8, 0x67ee8b0667e406f4, 0x6773b2176747b1c0, 0x67341e8e6700924c, 0x66b2b79e66b25d5e, 0x6652f33665c28580, 0x654d911e654bcc93, 0x6531f63064fd8dbf, 0x64ebc97d64a077b2, 0x6436e78963e07210, 0x63d1ac9b634623e0, 0x63196f9f631421d2, 0x62d7c3af61d0f684, 0x61c7700361bdf2e9, 0x61a6fbb7608eb9aa, 0x608c9f85601e533b, 0x5e36f8805e0cc403, 0x5e05512e5db17951, 0x5ceb6eb85ce709ef, 0x5cbc60fd5cad6f92, 0x5c8eae0f5c800a19], fw [0x7afb143b7aa762e2, 0x7a7a0da47a324a2b, 0x7a0f712e7929f0df, 0x77a89afe77798d43, 0x76c74f1876ad5675, 0x768981c87677259f, 0x765a2a83763ab530, 0x7590adf1751a54de, 0x75108188750db6c7, 0x74d5a91274b7585b, 0x749d74af74590b1a, 0x743c438d743ac36d, 0x7421e4df73d013e1, 0x73b8e33273a7889b, 0x739e94c67394596a, 0x736aed2c72e574df, 0x72aceabf725df4bb, 0x7255140871f77044, 0x71eb204371d357d7, 0x7144613871392cfc, 0x712b02b7712402e8, 0x70ec236070c74b75, 0x70bf4dc6708ae068, 0x7085053b7073e554, 0x705fac84704fcc4b, 0x702675937022790d, 0x700c87067007a909, 0x7007087d6fd5774b, 0x6f8fd8586f596d6b, 0x6f348da66f222059, 0x6f1f3f686ee81b04, 0x6ea5c10b6e339a99], fw [0x89e1aa7889d7518e, 0x8977c707896b1f44, 0x8911716189091a1e, 0x890462de88b75098, 0x88b1986a88557e53, 0x883ee2688838f426, 0x88063402876f86d9, 0x8761a790874dd128, 0x8721fc1f86f16fcf, 0x86e2d35a869d6933, 0x86543a4386289088, 0x860c7074860581ce, 0x859ef8b08593133f, 0x84e7201884c1f6c1, 0x849858f683f8c0bc, 0x83dd9c4a8395336b, 0x83903d438305c54c, 0x83009d7182f87c09, 0x82e64ee082d30984, 0x82c7717b82a4a8e4, 0x8251b8e682273801, 0x821fed5c81d1e884, 0x80cccbb480a5943d, 0x807844bd8062c63b, 0x805b37fc804cd71e, 0x8033f0467f8cc344, 0x7f0644ca7f02fd1c, 0x7e713d0a7e2ad8b8, 0x7d42b62e7cf55a96, 0x7c89eb7e7c3825b9, 0x7c209f907b99d52b, 0x7b3791ad7b3183ff], fw [0x96b6a24a969d25fe, 0x965380a596446e1d, 0x9635401a95e882de, 0x95be2c0b95b98542, 0x95b2525895a3e791, 0x95634a5495417690, 0x953ac6359495bbe0, 0x94491c7f940dbca8, 0x93f8f8a2938a2f3b, 0x936abe5d934dd118, 0x92ed4ae292c68a2b, 0x928eb6a8925e5a3b, 0x922f4c80922ee1fd, 0x922cc14491fbde44, 0x91e0d1c991a4f011, 0x917d58e39131dcdb, 0x90ecb5fb8fd2a991, 0x8f9ce9508f964b6e, 0x8f5944708f33084e, 0x8f32c8348f14b598, 0x8ed3e69f8e66cfe0, 0x8e5d1eef8e55dedf, 0x8e3efdf48dd36d22, 0x8dbb3a0e8d97d8e0, 0x8d39e5dc8d23b8f1, 0x8ce1435a8cbf5fc3, 0x8c7c672d8c752c62, 0x8c4c1b398c1b4a14, 0x8bf176e98bd90f83, 0x8bcc554c8ac62cdf, 0x8ac3d2328a804c9a, 0x8a6c2b368a224595], fw [0xa2f4a1a5a293a298, 0xa26ed037a242d7a0, 0xa22fbbfea228585b, 0xa21ebcaba21dcb8e, 0xa20ac4e7a1d8200a, 0xa1beedf3a19b2604, 0xa19a80aba1979503, 0xa1191dcca0eb8b00, 0xa0ea1011a0c2ae14, 0xa0a2e4d3a09c82fc, 0xa05481fc9ffee180, 0x9fe816da9fe5856b, 0x9fd725d99fb0c499, 0x9f4e18339ed83057, 0x9ed10e049e9a8ac4, 0x9e979f049e8ad7ac, 0x9e4133949dee283f, 0x9d9730469d7c9f91, 0x9d1c97e09d075c01, 0x9c33da939bfed33a, 0x9be9205d9be1895c, 0x9bc8c6db9b421364, 0x9b1127bf9ae81a29, 0x9ab1697d9aa9fcfe, 0x9a87773399d892a8, 0x99c519e799a00888, 0x9987c2f9996740aa, 0x9947d64e990f6ad3, 0x98d11188987e1422, 0x9869932f98329475, 0x97d97e0197b26b8f, 0x9776dff296fac6d2], fw [0xb09bc1beb078bbc8, 0xb04322f4afc0da46, 0xaeeccbafaeb7ea2e, 0xae08dbc4ae03914b, 0xadee95f0ad9c47bf, 0xad232725acf89f97, 0xaced6334ac956b07, 0xac379146ac29a897, 0xabddf23cabd4c405, 0xab49c489ab31a7f0, 0xab2be2baab214f82, 0xaaf5cb59aad72703, 0xaad5d229aacd9087, 0xaab03783aa89292c, 0xaa3a55f5a93f4c0e, 0xa9130b25a9121c51, 0xa8c5064da8147f03, 0xa80c029ea7e225e2, 0xa7d08bd7a7be820d, 0xa79eeb71a793d91b, 0xa769c3e5a7399373, 0xa6b71f30a699f73d, 0xa67fe10da638af4f, 0xa6195abca5d9e410, 0xa5a8a887a56bf397, 0xa528ea0ea48a421b, 0xa46b09c9a4686dba, 0xa435d3f7a416f221, 0xa40f0120a3e205dc, 0xa3ccd7f3a3c08005, 0xa3bea500a325822d, 0xa30faab8a2fcaa7d], fw [0xbdd2e98bbd76508e, 0xbd600b02bd5620de, 0xbc964508bc431d15, 0xbc297bb6bc10a51a, 0xbc01af0ebbd4f5ac, 0xbba49598bb7a972b, 0xbb6fa2b9bb3f6324, 0xbb3c3a48baf6a55a, 0xba91bf17ba620f60, 0xba489b87ba28677b, 0xb9c4f594b9979358, 0xb995a634b97d3929, 0xb954d52fb921ffc6, 0xb910274db902f25b, 0xb8f6f2d1b8e5076f, 0xb8c98f2fb8bca7c8, 0xb8af8a30b8980dda, 0xb87a144fb84446c0, 0xb79cd132b784b49e, 0xb72596d7b708088a, 0xb6c38248b69cf115, 0xb65a280ab64c82f3, 0xb6251f58b5542051, 0xb5114805b50d6bb0, 0xb4d96476b49c7284, 0xb444220fb4025325, 0xb3f51a0bb3f47390, 0xb309251eb3034f70, 0xb28a641eb23d2ac0, 0xb1d80a6ab1ca0afb, 0xb1af6536b1ae67a7, 0xb1688076b0c37962], fw [0xcccb4d1fcc70078b, 0xcc6c2f39cc36d052, 0xcc117f1bcbf60766, 0xcbdb3acacbb47f01, 0xcb8b855fcb7ce921, 0xcb5e2792cb0b6864, 0xcaeb5a87cac7b413, 0xcaa0739eca535d9a, 0xca4383ddca1f9945, 0xca1e545fc9914dd2, 0xc9478244c929bde1, 0xc91070bec8f62218, 0xc7c559e1c7b5cbdd, 0xc7b1b662c7a6a1e8, 0xc776b4bbc75611a8, 0xc6f3812ec6c47373, 0xc6bffbf1c5e536b4, 0xc5c42b44c5c0868a, 0xc58acdb4c58abccd, 0xc55e254bc4fa23cd, 0xc4d03183c4b9a1b4, 0xc3e8c2d8c378a40d, 0xc325ec50c2d1d2b7, 0xc27f3752c2510561, 0xc205747bc1cd963a, 0xc1a8d3dbc19f51dd, 0xc17e1755c07ae0c2, 0xc065d4cdc03fa644, 0xc024296abfd5ab2c, 0xbee51bb7bec7650b, 0xbe905b50be855404, 0xbe79e691be4fd1b2], fw [0xd9055076d8cb2833, 0xd8b33b4dd821b61d, 0xd789c898d74159e7, 0xd6d224a3d6a01923, 0xd640f88bd63c0590, 0xd5ab07f7d5837158, 0xd5605afbd52cac04, 0xd4b92296d4b033bd, 0xd4a9821ad4a878f8, 0xd459eddbd444310d, 0xd428a984d40ca50e, 0xd3e33f26d3abf350, 0xd38bb7ced38888d0, 0xd381e5e5d35bc575, 0xd3461d2fd32e423b, 0xd30dc09dd2e600ac, 0xd280de6ad27a16f5, 0xd260940bd2583db0, 0xd2393442d1e8e922, 0xd18501d1d180ae8e, 0xd13649ccd1326def, 0xd11d1ec2d0aa1641, 0xd099bf01d07670ce, 0xd0476313d02fb475, 0xcfe9d47bcfaf978f, 0xcf6bffc4cf33209a, 0xceced3ceceb19fd6, 0xce86f6e4ce7e8e47, 0xce7285d8ce293293, 0xcdfa24d8cd73875a, 0xcd37ed69cd15d3f3, 0xcd023335cce946d9], fw [0xe944232ae932ff9a, 0xe83580bbe7ded41f, 0xe7be52a6e7af7371, 0xe76c2aebe7457621, 0xe722b09ce71fb941, 0xe6d2fea4e69d595c, 0xe63e68aae5f281ad, 0xe584f498e5837919, 0xe5066c95e4fdb9ae, 0xe4e4c149e4b9fc97, 0xe48ee7e0e425669d, 0xe3a09568e36aba16, 0xe31d264de303c2e3, 0xe2f1d114e2e0c82a, 0xe260ef9fe243be30, 0xe209380fe1cbf36f, 0xe18e1a68e17d8347, 0xe10cb838e0cb663e, 0xe0b39f78e0843449, 0xe07056f2e0531457, 0xdfc6fc2cdfa82ec9, 0xdf61e22cdee5ff9d, 0xdebf79fdde8e0da2, 0xde66bd68de4547e2, 0xdd76eb6edd726cea, 0xdd662ec6dd5e158a, 0xdd57ad82dd06c49e, 0xdcd4fbe2dc00deea, 0xdc00c20fdbe81307, 0xdbe028d0db18f08b, 0xdac40449d9e37c60, 0xd93bab0fd93585ff], fw [0xf524788ef4db4877, 0xf4c1cb29f4b7cc01, 0xf49ebda3f479e8d9, 0xf3f31b19f3ec02bf, 0xf3cceb87f3c0de10, 0xf3b208edf3ab2da1, 0xf3934493f38aeda5, 0xf382fb32f35620f4, 0xf336ae7cf2ebf721, 0xf2c6fa66f2ba793b, 0xf28367daf262dc06, 0xf24174f0f22a2ca5, 0xf1fe862df1b2d12c, 0xf1b2553af1359c7c, 0xf0cb03f9f0bfe0aa, 0xf055a78bf02ff405, 0xf02f3130efd3771d, 0xef71d9b0ef4f5787, 0xeeccd382ee0533f7, 0xee04660eedf8e654, 0xed8c19c4ed78a844, 0xed62b3beed0f96a3, 0xecea6133ecea29f1, 0xec96f093ec584059, 0xec54dffbec422e17, 0xec3c5dabec048605, 0xebe80c2debc1882f, 0xeb6ddcddeac39b12, 0xeaabe74bea94fa31, 0xea7f7840ea45ed3c, 0xea292c0ae9de7779, 0xe9a20fcfe99c2c84], fw [0xffffffffffffffff, 0xfffffffffff3c247, 0xffe501faffd5b05b, 0xff756654ff21e8a4, 0xff1a9e75feeeb162, 0xfecc672cfecc4fe3, 0xfeb18324fe81e86c, 0xfe5e97e4fe374217, 0xfdd14320fdc5426c, 0xfdba2b08fdaa9f7c, 0xfd781963fd4dc79c, 0xfd018023fcebe060, 0xfce087fdfc855bec, 0xfc49fe7cfc31a372, 0xfbf91952fbc62dc5, 0xfbac405ffb9af180, 0xfb58479cfaee4f5a, 0xfade759dfad741e1, 0xfa8ba53ffa597f80, 0xfa1de25af9deca06, 0xf90c0f57f8fa5a26, 0xf8e24c2ef8db0969, 0xf8cfb134f891a4dc, 0xf88186e1f83d92bc, 0xf7698e97f73a80dc, 0xf70f0964f6ed57d3, 0xf6c3e99ff6a3678e, 0xf6a18c0af65f1d04, 0xf618936ff6151323, 0xf602b258f5e34005, 0xf5d5040df5a6e1e2, 0xf570585ff52a8d53]]
def HTl7 : List ℕ := [fw [0x15cc509815bddca4, 0x15b6a72815624f39, 0x154fdaec13bec7fd, 0x13ba70de137ccb4b, 0x135583e712b4a5fd, 0x1267c8e9122ca561, 0x113635db10677aa3, 0xfa507bc0f65fab9, 0xf331b140ee679a7, 0xed1f1ed0ebad32f, 0xe6ea23c0e338c42, 0xd9c4e970d11f228, 0xd0ff15b0c8fc41f, 0xc8b31bc0c592079, 0xbf690bf0b597ea9, 0xb034d8509a676f3, 0x91792e108fe7b19, 0x881383607ffd606, 0x7eee50507d5f2e6, 0x768344d0746119a, 0x6e5790c06141d62, 0x600702c056bcf2f, 0x569ede2051a1b31, 0x4da816104cebd19, 0x486ebf2047f29d7, 0x461dd84045e774b, 0x4594c94042452af, 0x41548d50411ace8, 0x40bb60a03f9e26c, 0x3e90e52033f5f76, 0x25c97b8024fd571, 0x248ea820195929f], fw [0x2dc747f62bea87c6, 0x2bb1d8082b622944, 0x2b075fdf2a0edcac, 0x29ec104a282868f1, 0x27eb65a527a274af, 0x274af453271eb63d, 0x26de88a32691a5bd, 0x2642d44025a7580c, 0x25a4985125a3a022, 0x2553820725184d97, 0x2478a03523cf0c36, 0x239a2ab522eb1c4b, 0x228e0f4e228bb223, 0x2281fb9c21cfa3bb, 0x214cec7a214be199, 0x20e3ea9d20d26da6, 0x2053c713204e1872, 0x202c05101ff74432, 0x1fd80be01fd3de5a, 0x1fce27371fa00248, 0x1f417daf1e556897, 0x1e0227321deddea5, 0x1d8acda51d12cc29, 0x1ca14efc1c7e362f, 0x1c6e36581c571228, 0x1a3e101b1a173b15, 0x1a0b2a9519df14ef, 0x199344d7191540b8, 0x19064b7e1814949e, 0x1807c2b4167cc132, 0x16551c40162fc94c, 0x15fb5e5315e374c8], fw [0x4864266c4862396e, 0x47dd09a24719e07d, 0x46d5c2d446cb29a9, 0x460e648945c05fb1, 0x45b085f44510b31b, 0x44a01a994463242f, 0x43c84207436fd9eb, 0x434f97bd4313a3ff, 0x42db43f142c313bf, 0x42824ddc4231758a, 0x4211f8ff41312d5b, 0x4026a3cb401f82f0, 0x3fc4bac43f6c01c5, 0x3dbe07783da5d0b6, 0x3d03bc353cc606b5, 0x3c93f6e93bfc8ec8, 0x3b912b813b00e3ea, 0x3aa850013a77f8f5, 0x388f095f3870e4a6, 0x38007f263791bbc2, 0x3789b5a0369cc39e, 0x369b61ec363b4525, 0x35fec12e35481554, 0x347d2964343d4b5c, 0x34050ff133d02ebc, 0x336effea3257eee5, 0x31da00e1314675b4, 0x3121c1af3085889f, 0x307e4a1c305cd7b2, 0x30492a7c2fd8e5e1, 0x2fae19062f444fe7, 0x2e2d363f2e0b4324], fw [0x5d8fe1675d763a26, 0x5d71506c5cc2dda3, 0x5c5a8c775c37a06d, 0x5c31a98f5bf13660, 0x5bb53f2b5b6a8bfc, 0x5b20a9315a621db3, 0x59dffa3559712867, 0x589d94905873c6b5, 0x583793ac5808fe96, 0x576dc426574d2ae7, 0x572832665720d916, 0x56aa980956aa7a36, 0x56381c1355eb35f6, 0x55cfcae755ada6c5, 0x55a714745593673e, 0x554aed575404c23b, 0x53d5f337532e10ec, 0x527b1fca521dd147, 0x52152bd8519b5680, 0x51891c775188b4fc, 0x5049ebc350315354, 0x501d35d44ec02bc7, 0x4eb9e98f4e88d065, 0x4e17c6864dc6fda2, 0x4dbee1794d2a4b7f, 0x4c70e5b24bb4652a, 0x4b8a6a484afdf36c, 0x4a8d487e4a530397, 0x4a3bd5e549f3f8fb, 0x49c5d99e498eda0d, 0x496726ef490d0f6c, 0x48df095e489cba8f], fw [0x743e4f7073fcdefc, 0x7355c9bc72a782f3, 0x72a6615b725a59ea, 0x71eb20437182153a, 0x7113e3f97086c9c6, 0x707c73e36fcb89ce, 0x6fb982686f8fd858, 0x6f7ee7576f0022e1, 0x6eeffd496ec3230b, 0x6e55bcd16e090545, 0x6de3d0296d90c3b1, 0x6d76ee3f6d1fd343, 0x6ccb082c6c2359b7, 0x6c1b9fcb6bacf93a, 0x6ba62a266b825048, 0x6a32229669d61b7c, 0x6945fcab690516c8, 0x68f425c768d55ba0, 0x68cfb5d56874a0b6, 0x686d2e2c685980f6, 0x67e00abc672e8a46, 0x66a8e50e654d911e, 0x6537e81264b12541, 0x6431980e641c8444, 0x63d6cd3863a76106, 0x63a282d2637f722e, 0x6342373e62a06a17, 0x6286163161e16774, 0x617773c261246e9e, 0x60c423c660a3c8b6, 0x5e568a7b5e4dca41, 0x5e3fa7d55e0cc403], fw [0x8bf698ff8beb6327, 0x8b735ec98b1702b0, 0x8a44766f8a0eed59, 0x89d7b6b38984a951, 0x885524688796e67f, 0x86defa658662b877, 0x86582e23865329c4, 0x863f7c8e85bc537f, 0x856bd76f84aad803, 0x844590028438b330, 0x8403febd83df60d5, 0x8374582c835160d3, 0x82a4a8e4827ed27d, 0x81ee432d8193632b, 0x817d8a74811a8c06, 0x80f334867f66e47e, 0x7f047c287ece947f, 0x7e45a0587e23b660, 0x7dadf1a07d6bb056, 0x7d3bd56e7cc69f43, 0x7c9e93ba7c2433b8, 0x7c0422367b8f9dbe, 0x7af2c8e47ac91100, 0x79a356ec79537a36, 0x78f7ff6d78ef2f6a, 0x78c9fc597858e277, 0x77c5f5cd77badec8, 0x772f644777118b56, 0x769ace4d765a2a83, 0x75fbf6da75c68197, 0x75415e4474d602ce, 0x749429dd7493c6d5], fw [0xa41df48da40a1e25, 0xa3adbccca3aae314, 0xa3108740a278f71c, 0xa25ebdd3a2092a31, 0xa154a5f3a136789b, 0xa13302f1a108e901, 0xa0f53bcba0c2ae14, 0x9f099c039edc3a59, 0x9d7c9f919d09c7a9, 0x9cf03d439c8efc1e, 0x9c7531af9c6b1583, 0x9c4910419a877733, 0x9a2bfad39a203f90, 0x99ddb5a799d892a8, 0x99a0088898aec743, 0x97ec8ac096e0b71f, 0x965e20bb957b7bae, 0x95594ab9951d7c08, 0x94ebfa3a947d2e4b, 0x9464e7fb94498776, 0x943e9f0d9435da40, 0x93f97d4093a13943, 0x938a2f3b934dd118, 0x93167780927bb50a, 0x927628fb91ccce85, 0x91a1c4409131dcdb, 0x90f7106a907ceffa, 0x8f5ef1d68ef9df91, 0x8e92ba788e8a4dcd, 0x8e66cfe08e21a80f, 0x8ddde18c8d85f6d3, 0x8d08eda88c229368], fw [0xb7cd74bcb76649fb, 0xb6da6e4eb69f25d2, 0xb4e8d128b4b87c03, 0xb498abbcb4807ffc, 0xb469767fb44c43cd, 0xb3fe3ef5b3fc0b71, 0xb3a9dc84b3899c83, 0xb30fcda2b2eea6f1, 0xb260348eb21bfef2, 0xb1dfa0cfb1d0fc61, 0xb130b362b095083c, 0xaff0efe2afc3ac92, 0xafafff5caf6f0c9f, 0xaedd145aae487e60, 0xae065458ada902f8, 0xad70e0dcad212ef4, 0xacf89f97ace65948, 0xacb48dd7ac15916d, 0xac0cc99cabfbe6bc, 0xabcd4b4cab466c41, 0xaa3b1f5da9f514c5, 0xa9af9ecea9aea881, 0xa99d9057a97bacc0, 0xa9253dcca9130b25, 0xa9086836a8c5064d, 0xa7b41adba68cb749, 0xa62b480ca629cc47, 0xa5f8214fa5c0afdb, 0xa593d06ca57c9195, 0xa56de567a511cb50, 0xa507d960a4fb2f65, 0xa43f790ea435d3f7], fw [0xcb75cf56cb5e2792, 0xcb54c602cb2fcdc6, 0xcacc54e0cac03008, 0xca9ad467ca5c0812, 0xca0939d6c9c84f68, 0xc933b96ec7b5cbdd, 0xc7a4dadcc71b8a25, 0xc710dbfdc70a360b, 0xc6a2ccedc62f750d, 0xc5cf5822c58abccd, 0xc4c84f9bc47acf0a, 0xc45b386ec42c564e, 0xc3d14682c33c2e0a, 0xc324841ec2d5a7b9, 0xc258161bc23a7a05, 0xc22d90cfc217d278, 0xc0cb4e1dc090c895, 0xc07d4d52c07ae0c2, 0xbfb7161abfa4b37d, 0xbf8968adbee21bd8, 0xbd7efb11bd5f31d0, 0xbd4e7081bd29e762, 0xbcc98096bcbb2e7d, 0xbc0e6f48bba08ac8, 0xbb53ec01bb3c3a48, 0xbb31bcd6bafd8091, 0xbaf7df6abae5fd5c, 0xba64b387b9c77567, 0xb996095eb921ffc6, 0xb91946eab906adc6, 0xb8bb2037b8980dda, 0xb86a625fb831d83f], fw [0xdf3b844fdf20ff94, 0xdf1fb21fdf0d525e, 0xdec1c178de8f8420, 0xde76d014de53071b, 0xde44c5c1dd9cc695, 0xdd4bd9aedd2221ca, 0xdcd3c159dcc01423, 0xdc5ea6b5dc077e15, 0xdb775458daa12a15, 0xd9ead87ed9ce09ff, 0xd9c02f8cd9a37df9, 0xd94fca0cd8e428ae, 0xd8cb2833d8c2b292, 0xd7fbb021d7ec0e84, 0xd7b3cf7dd729dd91, 0xd66b93ddd5f355b9, 0xd5ab07f7d59e0ff4, 0xd58a62bed5308559, 0xd50093bdd47ba90b, 0xd3e71311d3aa563f, 0xd38be47ed38888d0, 0xd37797cfd2ef0485, 0xd1e8e922d0c3f575, 0xd0b8c83cd093cb9d, 0xcf377edbcf07698d, 0xcef977bdceb19fd6, 0xce86f6e4ce468d62, 0xcd7fd512cd44e752, 0xcd3bbc49cd2d8e7d, 0xcd0122eecceb3f18, 0xccb9ba5acbb4196a, 0xcba880b8cb7bbd41], fw [0xf36d1c2df2e68f55, 0xf251ee58f21a5887, 0xf1fe862df1f1b4e5, 0xf19fe614f19a4a3e, 0xf168e683f1163ad8, 0xf07ab8d9f0181272, 0xef89a364ef148aad, 0xef0e2c5fee799665, 0xee3cfb8bed436f8d, 0xed18c69beba98f9a, 0xeb8f7b1feb798918, 0xeb74ab1beb6decd3, 0xeb38558aeb152484, 0xeade24f3e9f43a66, 0xe9eff749e9c7b7c5, 0xe9a593d6e944232a, 0xe8b25463e89787c7, 0xe858c27de7f98f66, 0xe7f209f0e7c7b561, 0xe7b66729e7715ca5, 0xe6dbe642e6479b94, 0xe583f8d3e5837919, 0xe582141de57a7726, 0xe4ddc8abe47218da, 0xe41c8c84e40460db, 0xe3d69b3ee3446370, 0xe303c2e3e2a96e92, 0xe2a183b1e24709ca, 0xe1bff548e16ecdd6, 0xe0e4409fe0ba9330, 0xe07056f2e06a8fd1, 0xe04af11cdfda8b9c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffa612b4, 0xfedf2c4dfe82bd5f, 0xfdc5426cfd86eb53, 0xfd80f475fd3bfa0a, 0xfd37bed5fc647bc6, 0xfbac405ffba24c9a, 0xfb5c614cfb081d62, 0xfa80179af9f97af3, 0xf9f7ddbdf931a71f, 0xf7c88f62f78da1a2, 0xf786e966f7698e97, 0xf75f9fe0f73a80dc, 0xf733f968f598edef, 0xf57c7340f56f884a, 0xf55bda56f556e952, 0xf50457f5f47d5bd2, 0xf43cd7aef3cf63bc]]
def HTl8 : List ℕ := [fw [0xca2d2dd9c7b5cbdd, 0xc6f76c5ac66af57e, 0xc5cf5822bf354419, 0xbdef4feebd7efb11, 0xbb31bcd6b3fc0b71, 0xb1a84737a30f76c1, 0x9bc0c925995ae0b7, 0x948242ca93167780, 0x915076da8e21a80f, 0x8b1209ce8aa01d26, 0x8796e67f816d723e, 0x80d8d141803bbf2b, 0x7f66e47e7ac91100, 0x7a4c2e6478f3ed6a, 0x78edf68c72a782f3, 0x6fea5de96f8fd858, 0x6eda1e446a7b2e76, 0x69e6987c690516c8, 0x6682269b664b270a, 0x64b125415cdbcfed, 0x5a621db359c00932, 0x58b8dbc554bccc23, 0x5359109b4a8d487e, 0x486e250546cb29a9, 0x420fcf043f3e4899, 0x3bfdcaac3b11b594, 0x34050ff1320c27e9, 0x24923fe32196ce5e, 0xf0e3b5a0ebad32f, 0x9ffbc8f068404c7, 0x6141d620600702c, 0x303e89600d8d986], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff91af3b2, 0xf833a155f786e966, 0xf65fcaf6f327e0da, 0xefab5182ebf3cbd8, 0xeb6decd3e9760757, 0xe8380a3ee788a1dd, 0xe47218dae46127d9, 0xe24709cae0ba9330, 0xdf146318d2ef0485, 0xd1a51e25d13cccf9, 0xcd7fd512cceb3f18]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 6
  | 6 => 19
  | 7 => 12
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x5c3f442
  | 5 => fw [0xe2c8a803b1f718ad, 0x8e52225f5caf5df5, 0x2f462046006d9ad3]
  | 6 => fw [0xf52a8d53, 0xe99c2c84d93585ff, 0xcce946d9be4fd1b2, 0xb0c37962a2fcaa7d, 0x96fac6d28a224595, 0x7b3183ff6e339a99, 0x5c800a194eb04adb, 0x3de01fec30ae50e6, 0x22e8a47016b9be61, 0xab91147000889d0]
  | 7 => fw [0xf3cf63bcdfda8b9c, 0xcb7bbd41b831d83f, 0xa435d3f78c229368, 0x7493c6d55e0cc403, 0x489cba8f2e0b4324, 0x15e374c80195929f]
  | 8 => 0xcceb3f1800d8d986
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x2c1, 0x3011f3400045204, 0x119330010834000, 0x6b340005b3410062, 0x341002c10200de34, 0x6534000002100, 0x3134000e6340011, 0x934000a630400452, 0x3005b3310050340, 0xf334000c510100, 0xc51000024221002c, 0x1000037340002c10, 0x1000534000583400, 0xbb3400060321000, 0xb32000c034000c51, 0x2000930400dc340]]
def PTl5 : List ℕ := [fw [0x17c20301bd20504, 0x7c250011e20102ec, 0x3500360350029725, 0x12103004b2500, 0x38250009b70204b, 0x625003db100018d2, 0x50001d230033d350, 0x10d205009e60202, 0x6920502b53400018, 0x2500098251007a20, 0x1028270400312500, 0xc6250021920503d, 0xb713009e000019d2, 0x2001172320316350, 0x290101000c21001, 0x9221501201000180, 0x20500e4301032e25, 0x1a25100432050, 0x35f712025eb1002b, 0x250009e10001201, 0x400c63510290100, 0xb202003220301, 0x79250005d2500028, 0x2500369250000425, 0x1b420301072050, 0x37c2050314220001, 0x20000044201027c2, 0x50028b35002a4312], fw [0x19325001e510000, 0xaa220020020202cd, 0x2200478250001270, 0x20051203003c7020, 0xbf3030092202001, 0xa24100ef25302b71, 0x3c1000434202, 0x60251024620500, 0x5f34100d22530441, 0x6030025201001260, 0x3044110400882500, 0xe2500129220039, 0x9205009e102009b1, 0x303d435003db604, 0x17210035120401, 0x1c215034e704005f, 0x303034b350038570, 0x200a720203443500, 0x48925001dc10302a, 0x530101a0201004d2, 0x5000eb25002b3250, 0x20202010420300, 0x22250015c2510266, 0x22001ba230027220, 0x2000f30202b5b400, 0x3c1030215301044, 0x92500110250006b2, 0x5002b77020292250], fw [0x124201025420500, 0xc121000003500041, 0x2500014215001c20, 0x2022f210005f3010, 0x1dc1000091250005, 0x120501d010000a03, 0x1015e341025eb40, 0x9b10003b622000, 0x9e104009b1040085, 0x25001dc70400fb25, 0x42920502552010, 0x392010086250036, 0x4321000c35001532, 0x500012100034e100, 0x4ad350024720500, 0x68231017c20402e9, 0x100023220501e570, 0x1003c101044d2500, 0x3a250035f710025, 0xea3000a925000232, 0x21003225000d8250, 0x3d520501dc00000, 0x1210102b57020113, 0x250016125002fa30, 0x103f435002182510, 0xf6251001621002b, 0xd302016d312009e7, 0x40444350001a201], fw [0x37c203000820502, 0xb331006b351012e, 0x35000b5350025e10, 0x20378250012d3120, 0xb035001e570401a, 0x3202003b250009b1, 0x2009635003a9250, 0x105250013823000, 0x3725002e970401d0, 0x704000a250015e30, 0x1009bb40014c2500, 0x44160200dc25004b, 0x3301003f205000d2, 0x20025ea2000cc350, 0x3eb702010925002, 0xb574000f52200120, 0x1010351203022425, 0x3018225000482540, 0x183202003c10200d, 0xa250003220400052, 0x20000210031d201, 0xa835004aa30100, 0x2b350005f35101e5, 0x103035b250035931, 0x2001210200212050, 0x453250009b34001d, 0xc1020171250009b7, 0x40000321000ee202], fw [0x385100008330203, 0x4e10202b51000045, 0x2100006202001210, 0x400e9205017c2500, 0x14a2500173350036, 0xd205008932000bf2, 0x1001270102d4250, 0x1d4202007425003, 0x4620401bc3500148, 0x203037c204015f25, 0x4010a25100152050, 0x30721000bc25001d, 0xc104012070200832, 0x100642130062250, 0x1b20200ab25001, 0x3120501e57020304, 0x2050078205005723, 0x3eb10000f02500, 0x2b7103010f251010, 0xc35002d120500c32, 0x5001e210000f201, 0x137250034622001, 0xba33103bb2020441, 0x1000084250029070, 0x401dc60301206040, 0x70202023d25103f, 0x6205001260400f42, 0x130035202008c250], fw [0x4c25002122, 0x50020d35003c4250, 0x274350035f71403, 0x9b2500282100005a, 0x250024e250007925, 0x4002e20501a73120, 0xd0220009e103000, 0x225100ea25000562, 0x10002d3510001250, 0x29010401cd35003, 0xdb60300be215002d, 0x25001f9250039820, 0x500e630101672510, 0x1952500047220025, 0xe104027325003052, 0x5000af250003c104]]
def PTl6 : List ℕ := [fw [0x96301002da0501, 0xfc301011420201af, 0x60202a9205015c26, 0x502aa26001397040, 0x1d00001df702001, 0xb21002d7b1000d67, 0x4016b25000a8206, 0x294a2000a030202, 0xccb40001d6510185, 0xe02009a32101a520, 0x6007026000472600, 0x18c7050062265015, 0x262007c104000b0, 0x35260001c754, 0x61226003b36100, 0x4226000060000067, 0x75200a3206005e21, 0x6014c254015e2650, 0x101216005b265026, 0x7102024b712020e2, 0x50018b2500223330, 0xa0206005c25000, 0x9c26000676500001, 0x230018b260005975, 0x10248260021c1000, 0xbb206000b751002, 0x4260014322600741, 0x100f52050193650], fw [0x8d265012a10000, 0x2d105001b261008c, 0x261017b265024d20, 0x400f826001362030, 0x130206007c61300b, 0x6702007c712012d2, 0x100882260085226, 0xb650004a61501, 0x726100360000067, 0xb40024b705017526, 0x5009b10401732610, 0x114a020261330016, 0x7103006622100c72, 0x502b836000c5206, 0xc4206007465301, 0xf325000312600192, 0x1000224260007475, 0x2001d10500f1a400, 0x7a605000e202016, 0x7102021ca05017a2, 0x6500db360004a100, 0x20ea50007725000, 0xab71001a470400ed, 0x26000e7206011720, 0x60169203002d6530, 0x1c6030162265007, 0x8265007a70202027, 0x5019a2600021260], fw [0x7263021c10400, 0xf210028b60400f7, 0x2500142250019210, 0x2026c26000832060, 0x1cea05004a603024, 0xb7150067653007c1, 0x5900000b6650, 0x3426000ee60400, 0x55100018c1020269, 0x301020665400bf20, 0x5006f26000a47030, 0xb61030020220009, 0xc2260059652020e1, 0x10167604018c100, 0x9b10000e620502, 0xda26000b11040067, 0x2500147203014520, 0x60206101010e3600, 0x49260019f265009, 0x8262005575100a47, 0x50073330019e265, 0x4a000025610000, 0x2a26000c071000a7, 0x10100b1613007c61, 0x500e825001213600, 0x19370201fe26001a, 0x4701008e265024b6, 0x15021b26000ee602], fw [0x1ca26101c525400, 0x352050048206010a, 0x22001be25400cc26, 0x50073350000d3600, 0xb1030006623000, 0x610300b425001d32, 0x6400b665102b3205, 0x15835000b675200, 0x1d10001b92160074, 0x702019430202ce26, 0x1526001d0a010, 0x1426200d6a50001, 0x263018cb5101c62, 0x26007a0000185e04, 0x1c5264000d26202, 0x4b70201c060301c3, 0x2610256704006710, 0x500c071200c52010, 0x12f20501be264001, 0x8250016a202005f3, 0x5001a4102007a653, 0x1e26000fe20600, 0x8201007f2600059, 0x105015c250009d26, 0x1b920601a41000, 0x193b400013262001, 0x2262015f301000c2, 0x6200d66500008260], fw [0x16a20300a400001, 0x2a65000366130036, 0x10300b9220008132, 0xf170302803010, 0x19310000ef226004, 0x2620228206003f2, 0x60008220601c7206, 0x100705004126000, 0x7475400e8265006e, 0x360007e26000d665, 0x2002d10300d67510, 0x9b000000672101e, 0x265009b70301de2, 0x6500b1100000b250, 0xe520600e026500, 0xdf26201ce101021c, 0x6530078250005626, 0x1020210000312630, 0xda26501d3254002, 0xf223026430101683, 0x5000d7262013e260, 0x1d10100aa20600, 0xe6704007c60302d7, 0x750001c10200d660, 0x300a3261006a2060, 0xc0653000a20500c, 0x752007a105023e6, 0x50018d3610006a02], fw [0x15e260000610000, 0x2236000cb3300076, 0x2610067103008022, 0x118226006e2610, 0x1391030051250014, 0x6a0100b160300591, 0x200223300114602, 0x20e10200bf20602, 0x5f70500741050228, 0x226013965300c000, 0x21526500551030, 0x23e1000062250003, 0x671201a626002021, 0x200f021501e8212, 0x87204005f26300, 0x55604028b101005a, 0x210020e100004a10, 0x30125260028b1000, 0x3661002d5260018, 0x5f040161250000ba, 0x5000b02600012260, 0xab000013965202, 0x1321602252050090, 0x206027930100a700, 0x7336001007020, 0x2d7a3000f6262004, 0x826200ab75400a71, 0xf820501a8100], fw [0x94260012b21600, 0xd120600972600037, 0x22000f1b5000c075, 0x4009426200c52140, 0x5d260004a613005, 0xf3600185f0100ee6, 0x301de25000d6602, 0x1d8360023e10201, 0x6920601ab202017e, 0x26100c2260016836, 0x59a2000b67540, 0x1eb2600023360001, 0xc1050146703003e2, 0x60011a226023f265, 0xe9260002d60500, 0x6725011722600e6, 0x239221007c10, 0x30056332003a2610, 0x1dc2500044205004, 0x92610158330007a1, 0x3000b10500e6652, 0x70250014670200, 0x1033001f9206000c, 0x360012736000b820, 0x6007410300b22200, 0xa32510012302005, 0xd250012626502472, 0x500af2060029260], fw [0xaf20200b110300, 0x55105003a210029f, 0x26400e665101a926, 0x10b202009b7230, 0x202a41017822600a, 0xb61300ab10300e82, 0x60001d104001c104, 0x16220600a762400, 0xc010501676050275, 0x26100a710400b322, 0x3000d31000a41040, 0xad26200ab25100c, 0x43610185f0200f52, 0x60005260000b101, 0x6105016621600, 0x123201af2500057, 0x216022f261003671, 0x5008e25001612650, 0x25f103014033000d, 0x67540073340009b6, 0x21009b10100ee202, 0x25f10000e025000, 0x1d650004a714020e, 0x6040253102018c70, 0x1010000002531000, 0x4a705009726200e, 0x6105024b10200932, 0x60005f340006d201], fw [0x3226000c075000, 0xd610201683400114, 0x10000d5206019922, 0x6019622601482600, 0x11d26000ab712005, 0x5603003723201902, 0x202ba206004a702, 0x15f361003610502, 0xb3206004a6140224, 0x250005a26100a772, 0x300c526100953210, 0x29f2540294101015, 0x834000ed25001a81, 0x4023f26000c0103, 0xaba51001826002, 0x94b10004a1010123, 0x20200d6105021c70, 0x4028b102002d1010, 0x28ba5000cb263001, 0x120101a9250012a7, 0x401afa50000f261, 0xca22301af60300, 0x5a26002a6261009b, 0xb5000ab750002b26, 0x185e0100072010, 0x26251007c705010, 0xb203008026202202, 0x2012f2600139754], fw [0x2d7101011c20600, 0x53250016833001a1, 0x260010e26201c826, 0x2000a26500c52510, 0x10010300b9230007, 0x465001a870201542, 0x601bf26500c4341, 0xb1705015f35100, 0x2265007c70200f9, 0x2610000262026770, 0x4010426102662510, 0x1c07520053260002, 0xd654014b20602273, 0x1021126001a8653, 0x162205018510001, 0xa875201af10000f1, 0x10100fd26202cc10, 0x5830200ee1030, 0x5910401b026501b, 0x270200ec206012a7, 0x5400061020147202, 0x55101009f25000, 0xe610201a926501eb, 0x250001c650001d65, 0x3016920501b27040, 0x26f33000eb221004, 0xa1050192751007c7, 0x13013910000c6321], fw [0x1d10202d130101, 0xf12650161260001c, 0x1010136223005965, 0x3002f20301c02050, 0x1d0613001d250020, 0xe650001c6020202a, 0x100ab7140226260, 0x30265004921000, 0x7c612002c264024c, 0x710002a262000b10, 0x2000662400061010, 0x126251012726200a, 0x7725004a61200282, 0x65007c6140016265, 0x65361011462400, 0xe226002126500a0, 0x2610009261012a10, 0x5018926001f12600, 0x362100004265011, 0xd26201a310002cc7, 0x2007c10500d6250, 0x6326001f920500, 0xa324101d22610185, 0xe03002d60401cf26, 0x5014660102ae3010, 0x1826501fe250009, 0xb72500ee10000062, 0x2008e26001ce751], fw [0x1c75101f125001, 0x4e206020e6030156, 0x2620158263026020, 0x5005326501c06530, 0x10526201b8261015, 0x4262004426501df1, 0x826101e6206, 0x3610200a522101, 0x4610400392600153, 0x262007a654001c25, 0xef260001b2600, 0x74100000b752003, 0x9226003610000382, 0x6501b265300b1702, 0x37230020610000, 0x302600014320014a, 0x262002d102013910, 0x200a4101018e2600, 0x4a7130044206012, 0x732001ff26500432, 0x65024032000a4713, 0x202002c25401, 0x14723005422000f0, 0x261002d60300da25, 0x23c36000f62600, 0x676510209260007, 0x7260012a10202262, 0x5000242650035265], fw [0xc7260017c23000, 0xa460101ce105006a, 0x2650069265006826, 0x100591010283a050, 0x1a8751000a260001, 0xa201006426501b02, 0x500055102012e260, 0x752650074b4000, 0x5d26501c0105004c, 0x260001ca50005b25, 0x4013965000712650, 0x16f260022b260002, 0x26000702650294a, 0x3000b92320066220, 0x90302004a10202, 0x2b26502472060059, 0xa5001b2105016421, 0x200ab65100432500, 0x4a604000120201c, 0xe652009636101ea3, 0x60010c36100e4250, 0xb1105027626000, 0x4b216005c265005b, 0x2640297260002d70, 0x1014320600993610, 0xfd260001c704028, 0x3702003425000452, 0x65007c7140138260], fw [0x26261002d75102, 0x665001c070201e5, 0x26200a7102000320, 0x600c071401e42620, 0x294a500032250008, 0x62650067100015f3, 0x41000b7010084265, 0x6603008226500, 0x9930101e42060123, 0x206007c102006770, 0x20208260021f2600, 0x602200091226018, 0x55010055752007f2, 0x1602566500074a50, 0x185102008f26501, 0xc0100007a10202a5, 0x3010114721001d75, 0x4002b25000b17150, 0x179250029475000d, 0x6653007b21600741, 0x20006705009b102, 0x2425001ce20501, 0xc06050055650001d, 0xa500187260007726, 0x5002d10000d61040, 0x14671301c9206010, 0x7260007226200597, 0x5000312300067102], fw [0x1e226000bd26500, 0xb10001cb26200f1, 0x72500c435100a410, 0x301f721600112030, 0xee72500ba26401b, 0x210300cd36000932, 0x50000660200b8226, 0x36604024336000, 0x55a50024d250017c, 0x30101cd260001d70, 0x200b426501927020, 0x1121200a126200b, 0x265017426100ae2, 0x65004c262009b103, 0x1f2360014661400, 0xaa22600872600192, 0x701010923200c430, 0x102bb70100212050, 0xa92160192a50001, 0xc100024b100019d2, 0x201d010100a5226, 0x1f6212022026000, 0xb60302482050050, 0x2060091220009221, 0x601f3260009f2650, 0x1f52060055250018, 0x220600ab10100872, 0x300722600159262], fw [0x1c0604010121000, 0xa03620260260001c, 0x65201df10300c010, 0x2023a22600422300, 0x10c3010013260009, 0xba200075250006a2, 0x500c010100d5226, 0x58203024ca1001, 0x461010082205028b, 0x250009f260000b65, 0x3012a65302027010, 0x9822000bf26501d, 0x10300ac25001ce6, 0x501ce102016b260, 0x6f261009120600, 0xb1615026f3400185, 0x70400ba25400b110, 0x201007150294b400, 0x67754002d70200b, 0x160402d7b4000692, 0x5100ab102015e205, 0x12a104018ca0100, 0xb110102aa2500010, 0x3600124221001a20, 0x201c010300597540, 0x6326200a7103020, 0x6702024ca3001cd2, 0x62023f25000a8216], fw [0x15216006520600, 0x36603002d1040167, 0xa020134260028310, 0x500eea0200b42600, 0x6126000f1103025, 0x675400ee10100572, 0x601927040027301, 0x5620600f326502, 0x5125000f110200f2, 0x21600ee10201b270, 0x1020610300522600, 0x132704018e250010, 0x2265009826000d61, 0xfe2160114102, 0x1d10302d7a5000, 0x1c1030007260011b, 0x26000f826500aa22, 0x185f0302592160, 0x12d26102af26002b, 0xd261001c65300b17, 0x1400d6101027a262, 0xa126001a370500, 0xb10402a9260005c, 0x260000610401a026, 0x3b20600066040, 0x2671000076360000, 0xb65401fa26001af6, 0x5000b171300d1265], fw [0x13e25001a370200, 0x55654001db400283, 0x1000033265011c22, 0x6005f330021f2500, 0x18550000bb262003, 0x226501ce60301192, 0x6501141030036702, 0x1ce602004a10400, 0xe20600002600060, 0x260007d202024d26, 0x2e226002c2650, 0x128264002b265005, 0x9b4001df705007a2, 0x5004f260028b603, 0x2d752002626500, 0x59b1000f110000b6, 0x10001ce100025c20, 0x6013960200556530, 0x24d203011b26101a, 0xf105013d32000202, 0x2601676020002250, 0x268202001e26100, 0xb702006d20602ce, 0x2050036104005570, 0x201d526000192650, 0x59a30024122102c, 0xc6500017261001d7, 0x52018570101a8650], fw [0x1422650051, 0x26501af10400d120, 0x5004a610013e2650, 0x2b730102d7a20002, 0xe260009920600072, 0x300267a050087205, 0x256102001e21000, 0xf26001c0a050042, 0x2210096206025126, 0x14c26400b02050, 0x28b6500047216013, 0x7254009220600292, 0x5009e3010067101, 0x46221004a71200, 0xb16140133265007a, 0x6010144226013026, 0x10235220024b6130, 0x3d2650169204005, 0x9103019265001542, 0x2022b2500128254, 0x41210003f21000, 0x5510400312210123, 0x262000226000b6b4, 0x4a71501677210, 0x1382620225206008, 0x4250000b60401372, 0x6400342650256105]]
def PTl7 : List ℕ := [fw [0x22664002671200, 0x6104000b751000a, 0x2720027a05003a27, 0x3b1000197650, 0x2b2610013360005, 0x3350004db40000f2, 0x50001cf320023260, 0x1cf51001d20600, 0x5220600060000010, 0x640002f260000736, 0x1000b10300031050, 0x471010020405002, 0x266000204010020e, 0x430006753001f360, 0x376500022a5400, 0x36260003b260003b, 0x6600009227004db1, 0x726000261000, 0x30000002000001, 0xc40100204030020f, 0x10008276001ce43, 0x37660000a37000, 0x1ce010020e010052, 0x205001a360002b10, 0x242620020f430, 0x1c7510003652005, 0x21000003764000c2, 0x600002765002e705], fw [0x12a60001275200, 0x1127200022600044, 0x1000010265001765, 0x3001074100152700, 0x21010016260001, 0x72500020e2100482, 0x70000bb100046603, 0x12660001c50000, 0xf2760044a060020, 0x400004b370001210, 0x1005260500122600, 0x27665000e271000, 0x6763001266100227, 0x430043206000a360, 0x1ce21004da6000, 0x1627000377020010, 0x1030036650003e10, 0x20f54000d2720, 0xc2760030260002, 0xba610010653000b6, 0x62003b603000b761, 0x2e714002265400, 0x2e10000126630052, 0x606003ea05004165, 0x271500343600, 0x3f2070003a30001, 0x337000106520020f, 0x320012a50002b714], fw [0x1a370001265300, 0x10650000b7640012, 0x7640010000001976, 0x2001970200242600, 0x206020010642004, 0x6604001ce5200176, 0x6300206500015361, 0x17762000ba2000, 0x1c4020022651001c, 0x1030019705000ba6, 0x18272001c6530, 0x3ef050019104001, 0x72650016276002e7, 0x1500352700015276, 0x37b40000b10500, 0x37500002702001c, 0x652003ee05001427, 0x60004360001ce030, 0x132760002a60002, 0xb715002760200106, 0x65004c370003ef01, 0xb0000017b4000, 0x132510017a50000b, 0x652002b661001765, 0x1000260300277040, 0x31020002103001, 0x662003ef0400107, 0x6100205050027754], fw [0x252760027a6000, 0x1cf030020f52002e, 0xb610024276002327, 0x6005336000226610, 0x267020007371001, 0x700000153710003a, 0x6000206520027103, 0x2705002075100, 0x276030034370001c, 0xf50002b663001775, 0x4004b35000027130, 0x222650009321002, 0x3270000310600021, 0x60026b610007351, 0x26104001961000, 0xc25000196150020, 0xf410030604001210, 0x5002661400266030, 0x207010054207000, 0x2716001625000266, 0x6000067600010104, 0x19613001971200, 0x3ee040022102001c, 0xf41001ce53001200, 0x2661300283600, 0x9270001b276001, 0xa276002265200204, 0x200176650020103], fw [0x1c4050012b4000, 0x2050200220000020, 0xe53000c321004020, 0x5005036000061030, 0x1cf540022641004, 0xd750001210000200, 0x2e7120005370, 0x22753002e70200, 0x2d2760002612002c, 0x2720027205001776, 0x40016240001c5020, 0x301040002614001, 0x9106005037000026, 0x60002e6150030654, 0x26661000221000, 0x2b71200182700005, 0x3600027662000310, 0x4000210500277610, 0x2e1040027660001, 0xc754002f27000190, 0x411000029276, 0x26663002b61500, 0x26000282760026, 0x7620030653001966, 0x3002e66000476500, 0x226650027751002, 0xb104002b66400061, 0x50040a060026261], fw [0x262001766000, 0x2d26000042760010, 0x660000bb40002264, 0x5420600432070, 0x12700003a20002, 0x7105003065000191, 0x10002a160022763, 0x272000664200, 0xc2700020f53001a, 0x350002b765003d37, 0x20e3100207540, 0x2100000d206003, 0x665002040400143, 0x7000067400027000, 0x33276001436000, 0x2e61200072700002, 0x7140046a60002765, 0x2001ce3100322720, 0x306630003653003, 0x762001c40400260, 0x221040008270, 0x2d270000376000, 0x2c206001b2030019, 0x715002b612002e66, 0x30026715002e7620, 0x30265004d760001, 0xd207000d27000066, 0x62002f2760020e51], fw [0x4da30001a33000, 0x3334000377620023, 0x250003a272000e37, 0x46a0500312060, 0x2e7650039276000, 0x3761000276200382, 0x650003b400038741, 0x1c701003666100, 0x610100377520036, 0x7620003a65003874, 0x4620500072650, 0xb663003ef03000, 0x6254001ca5000361, 0x20f040045360, 0xb104002265000, 0x3675200052610035, 0x2760040603000260, 0x4000310100132610, 0x2102003ee02000, 0x7275001c60200062, 0x6400300000027764, 0x52603003335000, 0x42260003265001b, 0x2500040605003075, 0x10006a6500052710, 0x41660001c250000, 0x1260002676500453, 0x7000361030027605], fw [0x47100001770200, 0x19a06000a2760019, 0x7130003754003337, 0x197160052a050, 0x3b6650044702003, 0x600000367020020e, 0x40047b400042207, 0x3b602000027000, 0x666400366510041, 0x7020020500004766, 0x366500092710, 0x44705003b662003, 0xb761003ee03000e3, 0x600021321000f270, 0x2b260001066300, 0x826200152500008, 0x2600038665003120, 0x7003e500003d2760, 0xb6530006751003, 0xc2720016230004da, 0x500002610003b265, 0x53340003e70100, 0x1cf0200386620030, 0x7610008272003876, 0x1004e20600043700, 0x19603001b240000, 0x6a54000ba50003ba, 0x600037663003e704], fw [0x12702001026400, 0x41651003ee010019, 0x6140040652001127, 0xe21600271000, 0x417640040764001, 0x9210003ef51000d2, 0x2600367640010a65, 0xf275000c26500, 0x29350003e6520047, 0x70200381040030a5, 0x1f370000e2760, 0x133500028370002, 0x8350003ee54000b1, 0x10037105003b754, 0x14350000d27600, 0x1265100272600020, 0xf03000c275001960, 0x40052a0600380000, 0x6743001b270000, 0xa226001910000106, 0x43002b7020017650, 0x38642001c70400, 0x252600030a600036, 0x1050003a500020f0, 0x2003875300371000, 0x302500046605003, 0x76530017100000b2, 0x650006654002ba60], fw [0x3b100000310300, 0x526040002104003b, 0xa500046653001326, 0x5001627500361010, 0x1cf010015275001, 0xa54000366300026, 0x6400197140020e03, 0x3ee310017a6500, 0x44106002b705001c, 0xe50003e404001427, 0x5003b76400402060, 0x121020033330001, 0x32750035260000b6, 0x65003ee510033360, 0x12265000366200, 0x2663003ef020010, 0x1010041105004010, 0x5001ce0200112210, 0x3b250003b650002, 0x1220001025400446, 0x630041b400038763, 0x44715004060200, 0x30702003e105001c, 0x6500037764001e22, 0x4b36000533700, 0xf2650011271001, 0xd3020019612002c2, 0x700020f50003e502], fw [0x2615001910200, 0x727600482600006, 0x265000b760001b26, 0x5001ce04001a2650, 0x301000010654000, 0x6741003876000533, 0x3000026130002712, 0x26705000527600, 0x2b660004e270001b, 0x2600036b40003875, 0x4910400306600, 0x1b275001a275004, 0xda20001066400042, 0x7200182060002216, 0x1a340001710200, 0xba3000182260046, 0x6600006102004610, 0x50003751004c3600, 0x12760015260001, 0xc100001276200066, 0x5200162650000310, 0x276004060600, 0x1526500366600020, 0x704000b754003060, 0x3000022000107510, 0x182760012a65004, 0x60000046260000f2, 0x600020e500014265], fw [0x40100, 0x1c403004d76400, 0x201010024272001c, 0xf43000b750000666, 0x5002d25000201000, 0x7250001cf04002, 0x121700126500020e, 0x2001f2760012754, 0x41101000675000, 0x3130200122500040, 0xa05001c101000676, 0x1001e27600461000, 0x153510047764001, 0x7752001d27600026, 0x1600126650046761]]
def PTl8 : List ℕ := [fw [0xf65000026500, 0xf300000e520000, 0x7400000e51000040, 0x1000010200006520, 0x6510000f43000, 0x5060000e100000e, 0x540000f630000743, 0xf42000065400, 0xf210000f500000, 0x6640000406000040, 0xe3200007500, 0xa540000402000, 0xe420000f3200001, 0xe650000254, 0xe630000e6100, 0xf6000002640000, 0xf200000e300000a6, 0x50000f5100006420, 0xf100000503000, 0xe31000050200006, 0x620000f540000103, 0xf31000050500, 0xf520000e210000, 0x1050000e530000e6, 0x40000f4100005000, 0x1010000504000, 0xe5000001060000a, 0x6400004040000e41], fw [0xf620000e2000007, 0x6300004030000e40, 0x4050000f5300, 0x1040000e600000, 0x5010000e62000000, 0xf4000006410, 0x7530000e43000, 0x6650000f610000f, 0x6400006610000760]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4095 (Sgen 4095 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_11 : span (Z 4) 11 24 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_0_35 : span (Z 4) 35 0 = true := @span_join (Z 4) 24 0 11 j_4_0_24 h_4_24_11
theorem z_4 : span (Z 4) 35 0 = true := j_4_0_35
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
theorem h_5_348_8 : span (Z 5) 8 348 = true := by decide +kernel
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
theorem j_5_336_20 : span (Z 5) 20 336 = true := @span_join (Z 5) 12 336 8 h_5_336_12 h_5_348_8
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
theorem j_5_288_68 : span (Z 5) 68 288 = true := @span_join (Z 5) 48 288 20 j_5_288_48 j_5_336_20
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_164 : span (Z 5) 164 192 = true := @span_join (Z 5) 96 192 68 j_5_192_96 j_5_288_68
theorem j_5_0_356 : span (Z 5) 356 0 = true := @span_join (Z 5) 192 0 164 j_5_0_192 j_5_192_164
theorem z_5 : span (Z 5) 356 0 = true := j_5_0_356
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
theorem h_6_1212_1 : span (Z 6) 1 1212 = true := by decide +kernel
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
theorem j_6_1200_13 : span (Z 6) 13 1200 = true := @span_join (Z 6) 12 1200 1 h_6_1200_12 h_6_1212_1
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
theorem j_6_1152_61 : span (Z 6) 61 1152 = true := @span_join (Z 6) 48 1152 13 j_6_1152_48 j_6_1200_13
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_445 : span (Z 6) 445 768 = true := @span_join (Z 6) 384 768 61 j_6_768_384 j_6_1152_61
theorem j_6_0_1213 : span (Z 6) 1213 0 = true := @span_join (Z 6) 768 0 445 j_6_0_768 j_6_768_445
theorem z_6 : span (Z 6) 1213 0 = true := j_6_0_1213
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
theorem h_7_732_5 : span (Z 7) 5 732 = true := by decide +kernel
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
theorem j_7_720_17 : span (Z 7) 17 720 = true := @span_join (Z 7) 12 720 5 h_7_720_12 h_7_732_5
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_65 : span (Z 7) 65 672 = true := @span_join (Z 7) 48 672 17 j_7_672_48 j_7_720_17
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_161 : span (Z 7) 161 576 = true := @span_join (Z 7) 96 576 65 j_7_576_96 j_7_672_65
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_353 : span (Z 7) 353 384 = true := @span_join (Z 7) 192 384 161 j_7_384_192 j_7_576_161
theorem j_7_0_737 : span (Z 7) 737 0 = true := @span_join (Z 7) 384 0 353 j_7_0_384 j_7_384_353
theorem z_7 : span (Z 7) 737 0 = true := j_7_0_737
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
theorem h_8_72_12 : span (Z 8) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_84_1 : span (Z 8) 1 84 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_72_13 : span (Z 8) 13 72 = true := @span_join (Z 8) 12 72 1 h_8_72_12 h_8_84_1
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_37 : span (Z 8) 37 48 = true := @span_join (Z 8) 24 48 13 j_8_48_24 j_8_72_13
theorem j_8_0_85 : span (Z 8) 85 0 = true := @span_join (Z 8) 48 0 37 j_8_0_48 j_8_48_37
theorem z_8 : span (Z 8) 85 0 = true := j_8_0_85
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4095 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94352__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94352__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033643569285812321167738330294981975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033643569285812321167738330294981975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94352__k10.upper, PEqualNP.Outside.V_meta_94352__k10.lower⟩
