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
namespace PEqualNP.Outside.V_meta_94779__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1111111111111555) 64) 0x1113111311131557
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 20, 24, 28, 32, 33, 36, 40, 44, 48, 49, 52, 56, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x210808000, 0x84202000002108, 0x800000842020000, 0x210808000008420, 0x2000002108080000, 0x842020000021080, 0x8000008420200000, 0x2108080000084202, 0x21080800000, 0x8420200000210808, 0x84202000002, 0x1080800000842020, 0x210808000008, 0x4202000002108080, 0x842020000021, 0x808000008420200, 0x2108080000084, 0x2020000021080800, 0x8420200000210, 0x8080000084202000, 0x21080800000842, 0x200000210808000, 0x84202000002108, 0x800000842020000, 0x210808000008420, 0x2000002108080000, 0x842020000021080, 0x8000008420200000, 0x2108080000084202, 0x21080800000, 0x8420200000210808, 0x84202000002, 0x1080800000842020, 0x210808000008, 0x4202000002108080, 0x842020000021, 0x808000008420200, 0x2108080000084, 0x2020000021080800, 0x8420200000210, 0x8080000084202000, 0x21080800000842, 0x200000210808000, 0x84202000002108, 0x800000842020000, 0x210808000008420, 0x2000002108080000, 0x842020000021080, 0x8000008420200000, 0x2108080000084202, 0x21080800000, 0x8420200000210808, 0x84202000002, 0x1080800000842020, 0x210808000008, 0x4202000002108080, 0x84202fffffff, 0xfffc0000000000ff, 0xffffffffffffffff, 0xfff00000000003ff, 0xffffffffffffffff, 0xffc0000000000fff, 0xffffffffffffffff, 0xff00000000003fff, 0xffffffffffffffff, 0xfc0000000000ffff, 0xffffffffffffffff, 0xf00000000003ffff, 0xffffffffffffffff, 0xc0000000000fffff, 0xffffffffffffffff, 0x3fffff, 0xfffffffffffffffc, 0xffffff, 0xfffffffffffffff0, 0x3ffffff, 0xffffffffffffffc0, 0xfffffff, 0xffffffffffffff00, 0x3fffffff, 0xfffffffffffffc00, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3fffffffff, 0xfffffffffffc0000, 0xffffffffff, 0xfffffffffff00000, 0x3ffffffffff, 0xffffffffffc00000, 0xffffffffffc, 0xffffff, 0xfffffffffffffff0, 0x3ffffff, 0xffffffffffffffc0, 0xfffffff, 0xffffffffffffff00, 0x3fffffff, 0xfff00000000003ff, 0xffffffffffffffff, 0xffc0000000000fff, 0xffffffffffffffff, 0xff00000000003fff, 0xffffffffffffffff, 0xfc0000000000ffff, 0xffffffc000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x54000150001, 0x5000054000540001, 0x5000150000540005, 0x4000150001500005, 0x4000540001500015, 0x540005400015, 0x1500005400054, 0x1500015000054, 0x5400015000150, 0x5400054000150, 0x15000054000540, 0x15000150000540, 0x54000150001500, 0x54000540001500, 0x150000540005400, 0x150001500005400, 0x540001500015000, 0x540005400015000, 0x1500005400054000, 0x1500015000054000, 0x5400015000150000, 0x5400054000150001, 0x5000054000540001, 0x5000150000540005, 0x4000150001500005, 0x4000540001500015, 0x540005400015, 0x1500005400054, 0x1500015000054, 0x5400015000150, 0x5400054000150, 0x15000054000540, 0x15000150000540, 0x54000150001500, 0x54000540001500, 0x150000540005400, 0x150001500005400, 0x540001500015000, 0x540005400015000, 0x1500005400054000, 0x1500015000054000, 0x5400015000150000, 0x5400054000150001, 0x5000054000540001, 0x5000150000540005, 0x4000150001500005, 0x4000540001500015, 0x540005400015, 0x1500005400054, 0x1500015000054, 0x5400015000150, 0x5400054000150, 0x15000054000540, 0x15000150000540, 0x54000150001500, 0x54000540001500, 0x15000054fffffff, 0xffffffffffffff00, 0x3fffffff, 0xfffffffffffffc00, 0xffffffff, 0xfffffffffffff000, 0x3ffffffff, 0xffffffffffffc000, 0xfffffffff, 0xffffffffffff0000, 0x3fffffffff, 0xfffffffffffc0000, 0xffffffffff, 0xfffffffffff00000, 0x3ffffffffff, 0xffffffffffc00000, 0xfffffffffff, 0xffffffffff000000, 0x3fffffffffff, 0xfffffffffc000000, 0xffffffffffff, 0xfffffffff0000000, 0x3ffffffffffff, 0xffffffffc0000000, 0xfffffffffffff, 0xffffffff00000000, 0x3ffffffffff000, 0x3ffffffff, 0xff00000000003fff, 0xfffffff000000000, 0x3ffffffffffffff, 0xffffffc000000000, 0xfffffffffffffff, 0xffffff0000000000, 0x3fffffffffffffff, 0xfffffc0000000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x3fffffffffff, 0xfffffffffc000000, 0xffffffffffff, 0xfffffffff0000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0xffffffff, 0xfffffffffffff000, 0x3ffffffff, 0xffffffffffffc000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf00000000003ffff, 0xffffff0000000000, 0x3ffffffffff00000, 0x3ffffffffff], fw [0xaaa994a5262aaa, 0x6529498aaa994a52, 0x62aaa6529498aaa9, 0x94a5262aaa652949, 0x8aaa994a5262aaa6, 0x529498aaa994a526, 0x2aaa6529498aaa99, 0x4a5262aaa6529498, 0xaaa994a5262aaa65, 0x29498aaa994a5262, 0xaaa6529498aaa994, 0xa5262aaa6529498a, 0xaa994a5262aaa652, 0x9498aaa994a5262a, 0xaa6529498aaa994a, 0x5262aaa6529498aa, 0xa994a5262aaa6529, 0x498aaa994a5262aa, 0xa6529498aaa994a5, 0x262aaa6529498aaa, 0x994a5262aaa65294, 0x98aaa994a5262aaa, 0x6529498aaa994a52, 0x62aaa6529498aaa9, 0x94a5262aaa652949, 0x8aaa994a5262aaa6, 0x529498aaa994a526, 0x2aaa6529498aaa99, 0x4a5262aaa6529498, 0xaaa994a5262aaa65, 0x29498aaa994a5262, 0xaaa6529498aaa994, 0xa5262aaa6529498a, 0xaa994a5262aaa652, 0x9498aaa994a5262a, 0xaa6529498aaa994a, 0x5262aaa6529498aa, 0xa994a5262aaa6529, 0x498aaa994a5262aa, 0xa6529498aaa994a5, 0x262aaa6529498aaa, 0x994a5262aaa65294, 0x98aaa994a5262aaa, 0x6529498aaa994a52, 0x62aaa6529498aaa9, 0x94a5262aaa652949, 0x8aaa994a5262aaa6, 0x529498aaa994a526, 0x2aaa6529498aaa99, 0x4a5262aaa6529498, 0xaaa994a5262aaa65, 0x29498aaa994a5262, 0xaaa6529498aaa994, 0xa5262aaa6529498a, 0xaa994a5262aaa652, 0x9498aaa994a5262a, 0xaa6529498fffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0xffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x3ffffffff, 0xffffffffffffc000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x3fffffffffffffff, 0xffffffffffffffff, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x3fffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0xffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x3fffffffffffffff, 0xfffffc0000000000], fw [0xccce18c6383333, 0x86318e0ccce18c63, 0x8333386318e0ccce, 0x18c638333386318e, 0xccce18c63833338, 0x6318e0ccce18c638, 0x333386318e0ccce1, 0x8c638333386318e0, 0xccce18c638333386, 0x318e0ccce18c6383, 0x33386318e0ccce18, 0xc638333386318e0c, 0xcce18c6383333863, 0x18e0ccce18c63833, 0x3386318e0ccce18c, 0x638333386318e0cc, 0xce18c63833338631, 0x8e0ccce18c638333, 0x386318e0ccce18c6, 0x38333386318e0ccc, 0xe18c638333386318, 0xe0ccce18c6383333, 0x86318e0ccce18c63, 0x8333386318e0ccce, 0x18c638333386318e, 0xccce18c63833338, 0x6318e0ccce18c638, 0x333386318e0ccce1, 0x8c638333386318e0, 0xccce18c638333386, 0x318e0ccce18c6383, 0x33386318e0ccce18, 0xc638333386318e0c, 0xcce18c6383333863, 0x18e0ccce18c63833, 0x3386318e0ccce18c, 0x638333386318e0cc, 0xce18c63833338631, 0x8e0ccce18c638333, 0x386318e0ccce18c6, 0x38333386318e0ccc, 0xe18c638333386318, 0xe0ccce18c6383333, 0x86318e0ccce18c63, 0x8333386318e0ccce, 0x18c638333386318e, 0xccce18c63833338, 0x6318e0ccce18c638, 0x333386318e0ccce1, 0x8c638333386318e0, 0xccce18c638333386, 0x318e0ccce18c6383, 0x33386318e0ccce18, 0xc638333386318e0c, 0xcce18c6383333863, 0x18e0ccce18c63833, 0x3386318e0fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x0], fw [0xf0f01f07c03c3c, 0x7c1f00f0f01f07c, 0x3c3c07c1f00f0f0, 0x1f07c03c3c07c1f0, 0xf0f01f07c03c3c0, 0x7c1f00f0f01f07c0, 0x3c3c07c1f00f0f01, 0xf07c03c3c07c1f00, 0xf0f01f07c03c3c07, 0xc1f00f0f01f07c03, 0xc3c07c1f00f0f01f, 0x7c03c3c07c1f00f, 0xf01f07c03c3c07c, 0x1f00f0f01f07c03c, 0x3c07c1f00f0f01f0, 0x7c03c3c07c1f00f0, 0xf01f07c03c3c07c1, 0xf00f0f01f07c03c3, 0xc07c1f00f0f01f07, 0xc03c3c07c1f00f0f, 0x1f07c03c3c07c1f, 0xf0f01f07c03c3c, 0x7c1f00f0f01f07c, 0x3c3c07c1f00f0f0, 0x1f07c03c3c07c1f0, 0xf0f01f07c03c3c0, 0x7c1f00f0f01f07c0, 0x3c3c07c1f00f0f01, 0xf07c03c3c07c1f00, 0xf0f01f07c03c3c07, 0xc1f00f0f01f07c03, 0xc3c07c1f00f0f01f, 0x7c03c3c07c1f00f, 0xf01f07c03c3c07c, 0x1f00f0f01f07c03c, 0x3c07c1f00f0f01f0, 0x7c03c3c07c1f00f0, 0xf01f07c03c3c07c1, 0xf00f0f01f07c03c3, 0xc07c1f00f0f01f07, 0xc03c3c07c1f00f0f, 0x1f07c03c3c07c1f, 0xf0f01f07c03c3c, 0x7c1f00f0f01f07c, 0x3c3c07c1f00f0f0, 0x1f07c03c3c07c1f0, 0xf0f01f07c03c3c0, 0x7c1f00f0f01f07c0, 0x3c3c07c1f00f0f01, 0xf07c03c3c07c1f00, 0xf0f01f07c03c3c07, 0xc1f00f0f01f07c03, 0xc3c07c1f00f0f01f, 0x7c03c3c07c1f00f, 0xf01f07c03c3c07c, 0x1f00f0f01f07c03c, 0x3c07c1f00fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xff001ff8003fc0, 0x7fe000ff001ff80, 0x3fc007fe000ff00, 0x1ff8003fc007fe00, 0xff001ff8003fc00, 0x7fe000ff001ff800, 0x3fc007fe000ff001, 0xff8003fc007fe000, 0xff001ff8003fc007, 0xfe000ff001ff8003, 0xfc007fe000ff001f, 0xf8003fc007fe000f, 0xf001ff8003fc007f, 0xe000ff001ff8003f, 0xc007fe000ff001ff, 0x8003fc007fe000ff, 0x1ff8003fc007fe, 0xff001ff8003fc, 0x7fe000ff001ff8, 0x3fc007fe000ff0, 0x1ff8003fc007fe0, 0xff001ff8003fc0, 0x7fe000ff001ff80, 0x3fc007fe000ff00, 0x1ff8003fc007fe00, 0xff001ff8003fc00, 0x7fe000ff001ff800, 0x3fc007fe000ff001, 0xff8003fc007fe000, 0xff001ff8003fc007, 0xfe000ff001ff8003, 0xfc007fe000ff001f, 0xf8003fc007fe000f, 0xf001ff8003fc007f, 0xe000ff001ff8003f, 0xc007fe000ff001ff, 0x8003fc007fe000ff, 0x1ff8003fc007fe, 0xff001ff8003fc, 0x7fe000ff001ff8, 0x3fc007fe000ff0, 0x1ff8003fc007fe0, 0xff001ff8003fc0, 0x7fe000ff001ff80, 0x3fc007fe000ff00, 0x1ff8003fc007fe00, 0xff001ff8003fc00, 0x7fe000ff001ff800, 0x3fc007fe000ff001, 0xff8003fc007fe000, 0xff001ff8003fc007, 0xfe000ff001ff8003, 0xfc007fe000ff001f, 0xf8003fc007fe000f, 0xf001ff8003fc007f, 0xe000ff001ff8003f, 0xc007fe000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffe000003fff, 0xf800000ffffe0000, 0x3ffff800000ffff, 0xe000003ffff80000, 0xffffe000003ffff, 0x800000ffffe00000, 0x3ffff800000ffffe, 0x3ffff800000, 0xffffe000003ffff8, 0xffffe000003, 0xffff800000ffffe0, 0x3ffff800000f, 0xfffe000003ffff80, 0xffffe000003f, 0xfff800000ffffe00, 0x3ffff800000ff, 0xffe000003ffff800, 0xffffe000003ff, 0xff800000ffffe000, 0x3ffff800000fff, 0xfe000003ffff8000, 0xffffe000003fff, 0xf800000ffffe0000, 0x3ffff800000ffff, 0xe000003ffff80000, 0xffffe000003ffff, 0x800000ffffe00000, 0x3ffff800000ffffe, 0x3ffff800000, 0xffffe000003ffff8, 0xffffe000003, 0xffff800000ffffe0, 0x3ffff800000f, 0xfffe000003ffff80, 0xffffe000003f, 0xfff800000ffffe00, 0x3ffff800000ff, 0xffe000003ffff800, 0xffffe000003ff, 0xff800000ffffe000, 0x3ffff800000fff, 0xfe000003ffff8000, 0xffffe000003fff, 0xf800000ffffe0000, 0x3ffff800000ffff, 0xe000003ffff80000, 0xffffe000003ffff, 0x800000ffffe00000, 0x3ffff800000ffffe, 0x3ffff800000, 0xffffe000003ffff8, 0xffffe000003, 0xffff800000ffffe0, 0x3ffff800000f, 0xfffe000003ffff80, 0xffffe000003f, 0xfff800000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 6
  | 5 => 101
  | 6 => 371
  | 7 => 378
  | 8 => 75
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xdc05c418b7d4bc2f, 0x56a0b1a855f4685f, 0x2b2bb4731e3353bc]]
def HTl5 : List ℕ := [fw [0x9f6201f69eb5b8ad, 0x9e89cb2d92ad2492, 0x91fe3018915ec93e, 0x9039d2c389dcba16, 0x881baab4881926a9, 0x8720d18e814391a3, 0x7fe0a12f7922c683, 0x6f6b4cf06d597221, 0x68f32a376846e0ee, 0x66f4a40a61586089, 0x60256aec5970bd37, 0x51011ef34b7b8d5e, 0x4ac8899446bc385b, 0x450c999f446f4bad, 0x44357ac3406bf176, 0x3e15e0503a6be066, 0x377891e736cc489e, 0x356faf3d3273db1f, 0x30ae425d3001f914, 0x2b3bb0ff2aa7ec40, 0x29974be62966cb7d, 0x28eb029d28645649, 0x24295533236a71e8, 0x21ae80612086c2d0, 0x2021905e1dcf66a0, 0x1db1327a1d231d57, 0x1d04e9311ac3a217, 0x16068bdf13ca35fd, 0x1291b77011745192, 0xd4b22240b23ddf2, 0x779de0805008047, 0x44975dd039d2c94], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff0b33f6, 0xf840e46cf3bb9654, 0xf30f4d0bec5df7cf, 0xead9c630eabf3017, 0xe8322f66e730a4f0, 0xe6d44b3de56208af, 0xe543d489e02bcae8, 0xdf7f819fdad801fc, 0xd987041bd90fc828, 0xd8dabad2d3dc7795, 0xcf7135b0ce0e3ba8, 0xcbdc17ecca545bdd, 0xc4aa7cd6c447ea60, 0xc2f778a1bb4e3868, 0xb9b0ef8fb904a646, 0xb3032f3db251d22b, 0xaae31d69aac1ba94, 0xaa808af3aa013230, 0xa7be6cfca119a62f]]
def HTl6 : List ℕ := [fw [0x2b7d45c32acda9a1, 0x2a5d257128be65f6, 0x2794189a26f79ec7, 0x26cb8ab82697b033, 0x261cae8c250d5b02, 0x2378baf9233c71c7, 0x22aad2bc2290287e, 0x21fe897320c9c910, 0x1fd07bd21f18c489, 0x1ef478721ec6a9f7, 0x1e482f291e430b78, 0x1dfb388a1dd16114, 0x1db1327a1d04e931, 0x1b89495d19b2d299, 0x178f1cee175bf866, 0x1731014e16cf8bfb, 0x163dab3415a02a15, 0x14fb0ac814e48290, 0x14b99edc14689f9e, 0x13bc56551367d35b, 0x1344c68d12399598, 0xfde30f50dfe1d84, 0xdeaed530dd1f880, 0xdccb92d0d4144f7, 0xcc7817e0cc30c8e, 0xc5378f60c2a8ec9, 0xb86392e0b45fb95, 0xae50a5d0835b507, 0x7c0db4f07178479, 0x709518502addfc8, 0x29c3cc40240fe0f, 0x1f722b600f21541], fw [0x581b8c83579954ed, 0x56fe26a55687f352, 0x5529e5a2549fd184, 0x5330573852203085, 0x5173e73c50f48e20, 0x50ed3ae850adb305, 0x506de5dd4f637923, 0x4f29a77b4f069df2, 0x4e667d504d03b31b, 0x4c4777a84c3dec68, 0x4b61e05e4aa6f384, 0x4a8a555a49faaa3b, 0x49e4892949aff656, 0x47dc9f4547200a3d, 0x46bc385b42317a6d, 0x40f483884055e8c7, 0x4033475540086fe2, 0x3fa6f44d3f2e6a0d, 0x3ee74aad3ee03908, 0x3d70d5fa3abacb9d, 0x3a20623a397af365, 0x384283e03801aa42, 0x37a999ae37857e4b, 0x375560f935c1eade, 0x348467c0344cd3d9, 0x32e86649311e7994, 0x30639b483049052f, 0x2fcc7c152f959b90, 0x2f346a8a2f1914c9, 0x2e8c2dd62df12caa, 0x2da80d0c2ce05cef, 0x2cba7a082c3e6a32], fw [0x828fd0237ff5b579, 0x7fd6da217ed5532f, 0x7db854d27db4b253, 0x7da335527d11869f, 0x7c6cb23a7bb6ffdd, 0x7b6a39327af2c9b1, 0x7a13b00f787ad013, 0x77fdb032779bc7f9, 0x76ef7eb076da73e4, 0x72d6105771fe606a, 0x71f06f8c71d23b66, 0x71a89ef4705f6482, 0x6ffea0266f2120f9, 0x6e74d7b06dee2b5c, 0x6c5bbe806c470eb5, 0x6c0bc0cd6bba09a9, 0x6b2920596ab49a55, 0x6aa6256f69ba9db5, 0x69b32a4668f446fb, 0x6854d9d667bb544a, 0x67385574661097e3, 0x651bc33c6410df45, 0x63ea4acb633b078d, 0x628ebe44627c02c6, 0x6276cc5f622cba1c, 0x61b1931260f88550, 0x60abf3725f4edcf7, 0x5c8b864b5bc70272, 0x5b9060f259faa6c2, 0x59c6cd9a59bda564, 0x590eb0ea58b34720, 0x5886d56e586a7ec9], fw [0xb2e34734b1145550, 0xb0e53a06b0e51aa9, 0xb08e97f1aee61be7, 0xae7cff4aade4cc0f, 0xadd0b601ad1498cf, 0xab6cd271aadb1524, 0xaabdc3fba9cc7642, 0xa81bcc5da8006da3, 0xa7a3e747a745b8aa, 0xa6eddf09a6e2359c, 0xa6afdd5ea5f8811b, 0xa5af3fffa431f873, 0xa16c62a4a137f817, 0xa0e902819fac4fd8, 0x9efd53ae9ed71d1d, 0x9d554f3d9cfeae8e, 0x9c4b18509c2f32a5, 0x9bfd8bd59af3c91e, 0x9a0cd90b99b7bb3c, 0x989cb29c96b08870, 0x951ebc7a947d0f72, 0x93f3acf693171e5f, 0x925fa57e9064b9a5, 0x90525ea78f9756f4, 0x8f7d88a98d9923e0, 0x8d05b1228cf6cb11, 0x8b999ad38b753f12, 0x8ae1213d8a966eb2, 0x8844188e87bb4f61, 0x8656c1be862b0186, 0x84cf4b4983ef2fee, 0x839fb5638353c910], fw [0xe0cb3345e060b437, 0xdf8efac4de2fec23, 0xde034b3adc8339f0, 0xdc33046adbfb41ad, 0xdb099fd8dadab6ca, 0xdabf8066d853f932, 0xd83f3e35d7fcd9a5, 0xd7f8bb41d6e89e51, 0xd49856a7d2fe598a, 0xd29e0a64d1f7611c, 0xd047519bcfba4c8f, 0xcdc09403cce95457, 0xcc54e32bcc0c1912, 0xcb559661ca38fcc6, 0xc9a28acec88f72e7, 0xc83e2747c7ac2b7c, 0xc77a2a9dc71bcd36, 0xc6e0cdf2c6cd66b6, 0xc5c26761c4337daf, 0xc393d5afc1e416d1, 0xc172fa2dc12a4bb4, 0xc0e1dbf2c0b8d610, 0xc0acaef3c08825d9, 0xbfafa15bbf4a37c8, 0xbf21a576bd143323, 0xbc5ad175ba403cd0, 0xba07e826b973af45, 0xb8e46996b7f51486, 0xb625b2beb5caf052, 0xb5796975b4f52203, 0xb4f2bd21b321f4ea, 0xb2fd4c07b2ed268e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff944c51, 0xff3ac4a2fe8e7b59, 0xfe321680fdb15027, 0xfc0918f6fb69798d, 0xf926c3ccf8626686, 0xf83e0e9ef7dba73e, 0xf579b732f50e6dff, 0xf4a21637f464fc8b, 0xf43ed00cf3f9a409, 0xf3830ae2f1de3ef3, 0xf1054dcaf06cf27c, 0xf00a6006efc7e489, 0xee384e3eedd7c6ad, 0xed8c04f5ececf7fd, 0xecc4a40aecbefd81, 0xec56f4ebec26c226, 0xebddbcb1eacf13d6, 0xea3d74cbe91248a1, 0xe8fbf5dde84fac94, 0xe6871a81e5e5ef79, 0xe55b3a1ce543d489, 0xe3d71d07e360c0f9, 0xe3487310e2ec8822, 0xe29c29c7e26d81d4, 0xe1fb6d56e16ca1cd, 0xe157da36e1505f6f]]
def HTl7 : List ℕ := [fw [0x2655085d25ea894f, 0x2518cfdc25071c48, 0x245974522370bf91, 0x2227dd9321bcd982, 0x217456b120c9c910, 0x209374f020648be2, 0x1ea5f1851dddce4a, 0x1dc9134d1d829059, 0x1d507abc1c37fe50, 0x1ac9b64b1a9b93ca, 0x1a222bbf18e4e6bd, 0x18882ea216ad8b4a, 0x16847b831357f87a, 0x12c6596f127346a8, 0x1195ee2a110cbb3c, 0x10d13ae210ba631e, 0xfc868360fc2d1de, 0xf0fff250e1947ff, 0xdccb92d0dc7fc5f, 0xc89418d0c6aa30a, 0xc3b1d800b7e0abd, 0xb45fb950a9b4873, 0x8bb996207d077d9, 0x7cf61930710a3ed, 0x6b420cc0642ab28, 0x63246f20611faf1, 0x5ca87f005543739, 0x539767304d40ce0, 0x4842651044f8856, 0x3b70bc6029e083b, 0x1fd68b9019ebceb, 0x13eb9bf0135c05d], fw [0x52cb1a0a523080e0, 0x5229f55b50ed3ae8, 0x50cfd0a8506edf70, 0x4fc61e0e4f5c6ef8, 0x4f233aa34d114914, 0x4ca1598c4c932698, 0x47a4a80c4780f7c9, 0x47479ff545be86a2, 0x45a32e4d43bbeb98, 0x42ae09244259572f, 0x423bb73841768d4d, 0x403347553fb4f9a0, 0x3eb098e43db84098, 0x3d268f483d1cfece, 0x3c47fe253c1cb7e1, 0x3bb248bf3b038c4a, 0x3ac27a373a984317, 0x3a1d27fe39c8a524, 0x383bbc9f37697c01, 0x36eab479368f22e2, 0x35f0e8d73551b9a1, 0x34c54c4e3490bf49, 0x3276cd1531b0973e, 0x316791c9311ae146, 0x2ed7e5202e57db98, 0x2d1f57e72cae6102, 0x2b27d78f2ae50f34, 0x2acda9a12995ccb3, 0x28ea961128765d3a, 0x281d30f527b8b8e6, 0x2794189a2783806b, 0x26f676e526e1af4e], fw [0x7ed4682b7e6be7d8, 0x7de2fbf27dd91038, 0x7d4a7e2d7d336ec1, 0x7a53920b7a0e3cd3, 0x79fda760792f8f77, 0x78723b5c779a29b5, 0x775d7ab376cbdba8, 0x76a84ea776a5b760, 0x7618e18275565128, 0x751739aa74be3f9d, 0x74a24560737c0caa, 0x7315815e726a3202, 0x71d23b6671c83f45, 0x6f63b6dd6f2879d3, 0x6d29085f6c218546, 0x6ba6839f696fc7dc, 0x6889a88a67b74eac, 0x65a5d843655a50e5, 0x6530911464a2999c, 0x64507f0a6443bb47, 0x640ce3a463a59da1, 0x63850d9d635b3627, 0x633b078d628ebe44, 0x60697fe2601a26d9, 0x5f3ca7ac5e99f037, 0x5cbad6615b1d8593, 0x5ab5fd155a51f6e2, 0x5a385c66590eb0ea, 0x58ce9ba057a8bedd, 0x56787a35552f0ac6, 0x5514c944538d713d, 0x535bcd9353568e40], fw [0xa938c88da7b68f2f, 0xa6825a63a6413971, 0xa6257a32a4c95d8e, 0xa49c3933a33aa894, 0xa3106102a083e366, 0xa071f7659ec7fc70, 0x9e9885fd9e58f141, 0x9e553f2b9e3d1c33, 0x9e10aa819cf86623, 0x9c11c8659b983c3e, 0x9ab3bab59aa9fbc7, 0x9a1ddcd49a0d45d6, 0x9918e6ca97aa0598, 0x96fdbc4f96770ffb, 0x9663bcfc96620272, 0x95de9236951ebc7a, 0x9508c7f694d0ed75, 0x944dcd8593f05263, 0x936563fd8fa30441, 0x8f816d028f7d88a9, 0x8f6e5e3c8f39cb69, 0x8f1d6aa88cae519f, 0x8c22b32e8bd6299e, 0x8b4764ad8b0b06b4, 0x8a4514a18887c3aa, 0x867e589b862a47b1, 0x860471f485bd1c68, 0x849191d4846a0e1b, 0x83f02cd3835bbc3c, 0x8338865d82faab0d, 0x8150bda28132888c, 0x8044a0b07f04c878], fw [0xd65145c0d5d290e8, 0xd5212c07d363f9c3, 0xd19223eed0ff1425, 0xd0dd3c2bd047519b, 0xceb34892cd452474, 0xcc83bb42cc244140, 0xcbbcd0e5cb8b38cc, 0xcb5814cecad7a235, 0xc9a28acec98dba85, 0xc987c141c8dd9e23, 0xc5e7ba95c5bfc0e8, 0xc4867074c45f2842, 0xc34229e5c33e8766, 0xc2147d84c1f6874d, 0xc0836887c07c9ec4, 0xbf7dc3a0be8ecc56, 0xbc6448f7bbec4c9d, 0xbacfe5bab9fc3d26, 0xb9f3b88fb890ef7e, 0xb81c9e98b75c1079, 0xb5887539b386489f, 0xb3700b5cb2f94669, 0xb2149daab1e59393, 0xb17c7f21b02ffa82, 0xaf57b58faf281207, 0xade4cc0fad45295d, 0xad2cc36aaceda2bf, 0xac591f95ac15f6ad, 0xab61d293ab0fbc3a, 0xaade3ed7aad7d067, 0xaaa5984fa9cc7642, 0xa96e5da2a9627344], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc8d9081fbaf87d1, 0xfb033e88faa5a789, 0xfa7f2dedfa7c9234, 0xf9f03bd8f887211a, 0xf87167f4f7ccd7ba, 0xf464fc8bf36ea122, 0xf29e6de2f047990e, 0xef5afa69ef564b55, 0xef0951f9ededef4c, 0xed8a42b6ed2dbc5a, 0xed2b5930eccf8dbd, 0xec77b41ceabb1f29, 0xe9fd9fd8e9b20077, 0xe9625c54e8a7d257, 0xe6aa5a4ce53624eb, 0xe506a008e48728c1, 0xe3d71d07e2dc540b, 0xe28883a1e253ca1a, 0xe1d4ed63e1b907b8, 0xe18760e8e09fb594, 0xe065f617e00f0268, 0xdfb8d53adf96ae1e, 0xdf41904fdf31174c, 0xde53d4f1dc1dfcc2, 0xdbcd1759db5005fc, 0xdadab6cadada8d19, 0xdaa8918dd9177c90, 0xd8a0f372d729ca3e, 0xd6c2374cd690bef8]]
def HTl8 : List ℕ := [fw [0xde53d4f1daa8918d, 0xd9177c90d8ef3910, 0xd52cd954d4a73fbb, 0xd363f9c3d23826b2, 0xd0d139c0ca1b66e7, 0xc97a01e6c6da92b5, 0xbd23fec8ba2c1a73, 0xb75c1079b4b24ee6, 0xa5a3fbeca0a75aa6, 0x9fc231799e9885fd, 0x96770ffb929b1e27, 0x8b2d03608837de37, 0x87c58c4b85bd1c68, 0x853eceb3834215ab, 0x73e1b0ab6d428df9, 0x67b74eac62da4fcf, 0x5c37605d58e1cd8d, 0x55523d4953568e40, 0x51c4f29350cfd0a8, 0x4ade0c4c46c88ed2, 0x42176599402f7ca1, 0x3ac27a372f3bd58f, 0x2a90752027dd9f32, 0x26298aac24baec64, 0x20d9db1420648be2, 0x1cb39f561bdb1ad8, 0x18edcedb143d1daa, 0x1357f87a120d905a, 0xf178f9d0f0fff25, 0xdccb92d0b718fad, 0xa10458c050798b8, 0x48426510059bad2], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff7d8da2, 0xf79e72bdf7065434, 0xf36ea122f27777d2, 0xf06813eaef564b55, 0xebcb0e84e8c47da7, 0xe3df143edea2bbdd]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 2
  | 6 => 6
  | 7 => 6
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x1e3353bc
  | 5 => 0xa119a62f039d2c94
  | 6 => fw [0xe1505f6fb2ed268e, 0x8353c910586a7ec9, 0x2c3e6a3200f21541]
  | 7 => fw [0xd690bef8a9627344, 0x7f04c87853568e40, 0x26e1af4e0135c05d]
  | 8 => 0xdea2bbdd0059bad2
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x54330005, 0x4340000133000003, 0x2100053410044342]]
def PTl5 : List ℕ := [fw [0x14f351014e35000, 0x3d3500060331005d, 0x330008c215010230, 0x4005233000153510, 0x503310094315001, 0x2350011a33000393, 0x40010135000e4304, 0x27104002610400, 0xfb35000ec3540026, 0x1030003350000735, 0x1002660100d13540, 0x832000c8354012, 0x8305006310400603, 0x41002e315002e314, 0x1a305001930500, 0x23340002710100c3, 0x332003d32000d931, 0x4010230500a63540, 0xb35000a535400a, 0x43540098350009a3, 0x5400973540096354, 0x2350003331500, 0x2700000313150026, 0x16c330008735, 0x40063101004d3500, 0x7d3520002312007, 0x4354006e35400693, 0x5400276030080312], fw [0xc, 0xb35000c334200271, 0x261000080302, 0x26101002710301, 0x1a34000063530063, 0x74300ab351003e35, 0x4004e341004e3310, 0x16c3400043330006, 0x3640000332000631, 0x1d3540063741, 0x80352000122100, 0xb535100e631500fa, 0x2020065351001234, 0x12330008b3310, 0x5a35100bc305008, 0x33000e430501283, 0x400163500016330]]
def PTl6 : List ℕ := [fw [0xad351004900000, 0x9264001093600007, 0x305007c101006962, 0x400a232600881030, 0x3316012f100009, 0x375400b234100927, 0x5400b23310006310, 0x9c365009a36500, 0x93105006d3150092, 0x1050036105007c10, 0x3006636200933540, 0x9235400cb351008, 0xf365002b34100f43, 0x20008d3610091362, 0x69102002435000, 0x5634000cb3310159, 0x6020093751009275, 0x100bd351006d3610, 0x49652000830200f, 0x73050025306002f2, 0x6100012010069104, 0x4c36100bd33101, 0x1c33000b0351001c, 0x3510015000006970, 0x4003664100863620, 0x75354007436500a, 0x3362009265000083, 0x510017360012e203], fw [0xb5340012536201, 0x28304001510500eb, 0x3650065351001634, 0xe636500e53650, 0x125332001b103005, 0x2304001333101233, 0x3200b73600121201, 0x15104005230301, 0x7333000bf306002c, 0x3500093652004910, 0x5c26100d73650, 0xd632500a7102017, 0x6230016f32001083, 0x310089316016f740, 0xb301003935000, 0x88613004910400bb, 0x35100a710300c435, 0x200c135200431000, 0xa710000b034100d, 0x334100ba365007c6, 0x1300d3331016f750, 0xb835400f436200, 0x7c65000b13650092, 0x100009310200ae36, 0x500b636200ac3520, 0x88101007135000b, 0xc36100652610015b, 0x30000e241002f306], fw [0x159701009a30301, 0x210100f126000a7, 0x7500126362005733, 0x10008361011d3510, 0xe06210078305010, 0xd10400b734000023, 0x500931000093104, 0x92104010210200, 0x43104001030500a7, 0x720001b65100ec36, 0x13875400a7b400, 0x1273410127331004, 0x9103010d60301381, 0x200361030102a01, 0xe0102003735000, 0xe7360012f753010c, 0x3400166330003610, 0x1f26001433400, 0x1123400015b4000e, 0x3304002e330000e2, 0x1005c301002d331, 0x15e36000e010100, 0x4f35000b4362016f, 0x73000ce30600d810, 0x1006135001123300, 0x20360002823000b, 0x7350001b10400f03, 0x5400a436200a7623], fw [0x15c304000635000, 0x2d34101471010049, 0x6420043752000434, 0x1b75400043300, 0xd13400054305004, 0x9b5400e0713001b1, 0x1003675100b4205, 0xe0603001510201, 0x353600177331015e, 0x35000ec305009210, 0x20138100003c3600, 0xe33050043b2100c, 0x9261002836000133, 0x4100123510142360, 0xd1350007c10400, 0xa7b50016f100000b, 0x31300e0100007836, 0x10012321001b7520, 0x10d6240150350006, 0x9603002b35101026, 0x12016634000b4260, 0x2d30100bf30500, 0x4360200d81050043, 0x6510069105016235, 0x14333000e0a020, 0xc7305001c361006, 0x43020064330010d1, 0x2009a3040069101], fw [0x3f352003e36500, 0x3d35400c53050077, 0x3310036104003836, 0x5004975100353650, 0x1b102003b350001, 0x5103003136500003, 0x6003035400fd214, 0x17221002935400, 0x2e35000cf330005f, 0x350002f202005b36, 0x1004365000b73300, 0x233540158350001, 0xe365005f320001c3, 0x65001a3650043754, 0x7d350005b33100, 0x18316004910100d8, 0x1000036650002f32, 0x1001636001132210, 0xf3650036753000, 0xe365004b351000c3, 0x6500093620008365, 0x13351000436500, 0x65350016fb20004b, 0x33100e3316003674, 0x13235000a77400, 0x4974100a7730017, 0x2340007c652010b2, 0x600088650016f720], fw [0xd33, 0x5100813300081320, 0x6e325013035000, 0xa3342012f650001f, 0x36100d2202012f74, 0x4910200603520, 0x5e3540043102001, 0xb602005c36500143, 0x6100643600015613, 0x58365012830501, 0x5c3050056365006c, 0x3420036101006c33, 0x20053354004b3410, 0x9d220002d361005, 0x2365005136200497, 0x5400b23510082361, 0x64342005c25100, 0x4910500cf320004a, 0x3250049354001b10, 0x15602005a3520, 0x15b50005a342008, 0x2331007830400413, 0x2600013610015101]]
def PTl7 : List ℕ := [fw [0x40330002c76200, 0x383300007206002c, 0x6420006105001035, 0x26102002b7410, 0x3d3200024370000, 0xe000002cb54000e1, 0x6002b7620008330, 0x5501002b64200, 0x3d750001f2600010, 0x3210001105000834, 0x5f42002bb540, 0x90000043370003, 0xf602001624000283, 0x6000091060026752, 0x5504003837000, 0x600000103720005, 0x44b06000610, 0x6002d3050005f430, 0x266530005105000, 0x5f04003d74000151, 0x100217640020206, 0x26100001137200, 0x15100000d3720026, 0xb650019326000c37, 0x1001037100010000, 0x162500021101002, 0xc6610001106000eb, 0x400097140007207], fw [0xe762000610300, 0x83500005103001a, 0x2370000110, 0x4003f66000151050, 0x2a3260011240003, 0x73700001103001b3, 0x70001f2500009764, 0x29317000034000, 0x2832600317510005, 0x4050006763000575, 0x30005505001d3710, 0x5e320015b20003, 0x16520005e0100067, 0x100383500017305, 0x220002c10100, 0x66020031b200015, 0x1060031b65000176, 0x3002b763003d7600, 0x42270000e104004, 0x9305002b101000e6, 0x600017370000eb05, 0x202050005f5100, 0x17050005f030015, 0x730002a350003134, 0x2c741001a6010, 0x1ab400043360000, 0x91010001305000f3, 0x60002a3700018371], fw [0x5e50003f76400, 0x151030001b210015, 0x7500010370002035, 0x100383400005e020, 0x3d764002b660000, 0x5f41000966200317, 0x60003e1020015720, 0xa360004710000, 0x3d10200403400005, 0xf530039765000666, 0x1001ab2000056510, 0x203070039102003, 0x326001576300003, 0x70000e1030005500, 0x1661001c10400, 0x3e7520011270001a, 0x1050049270002830, 0x5000836000493060, 0x5f02000e102002, 0x4372003133000313, 0x20003d7610005403, 0x43350000910500, 0x353060005e540039, 0x7630006104002d31, 0x7000510400283700, 0x163510009104003, 0xf100003db5000157, 0x6000202710000310], fw [0x3b206003e10100, 0x333720005e51003d, 0x1010001100000176, 0x400055030044a050, 0x1101000eb54001, 0x5662001c1030001b, 0x500097120016230, 0x30371001036000, 0x1a1040005e040016, 0x2700009763002176, 0x3000675100096130, 0x433400043330001, 0xc102000166000067, 0x6200003600005752, 0x40360000665200, 0x3db20001a1030005, 0x4000039713000175, 0x1003d35000447630, 0x3300039101000, 0x5e21003175000017, 0x620005e310006b50, 0x1652003ea0600, 0x2d3060005f500015, 0x104001c762003632, 0x6000e6610009a610, 0x193600037360004, 0x3500005401002d3, 0x7000a3500031100], fw [0x97150015b5000, 0x33270000b3060001, 0x1020026104001ab6, 0x5001535000096140, 0x353050005e41002, 0x1701002166100022, 0x5000222600044a04, 0x153200005f5200, 0x21b5000261010004, 0x3760015752000336, 0x5004127000317400, 0xa3700015761000, 0x3500015651000e7, 0x6300023650035370, 0xe101002a36000, 0x32600396030039, 0x7140021602003f75, 0x1c6600031b300, 0x66500009765002, 0x1104000550200476, 0x200097130040370, 0x9102000676400, 0x5754001d2700005, 0xf010005e53003ea0, 0x5003d720000e7410, 0x61010009b61002, 0x1103001ab3000051, 0x100391000015740], fw [0x961, 0x5003173000317200, 0x5f21003d730002, 0xb6610009603002c6, 0x600037350003a260, 0x5602000337000, 0x3733000163720048, 0x260001c100002176, 0x2003d10000332040, 0x3e6020036306001, 0xa101000837000022, 0x6000383600014321, 0x91000005e0300, 0x1736000362700005, 0x402001f370000510, 0x1602000d3700, 0x5f540037340002, 0xb1030031b400005f, 0x3100091030016260, 0x216500026b6100, 0x3e1000005e43001c, 0x7400006102001a75, 0x1000961200051020, 0x157640007302001, 0x325000266020005e, 0x420015102001a652]]
def PTl8 : List ℕ := [fw [0x740000076100, 0x6410000f540000, 0xf5100005050000b5, 0x40000e100000e200, 0xf500000e64000, 0x4000000f300000f, 0x6200006600000f53, 0x4020000e6300, 0xe6500001030000, 0x1020000e520000f6, 0x50000e5300004060, 0x7620000506000, 0xe210000f6000005, 0x400001040000500, 0xf31000040400, 0x50300000000000, 0xf3200001060000e5, 0xf420000e430, 0xf100000651000, 0xe5400004010000f, 0x630000f200000e32, 0xe40000010100, 0xe310000f430000, 0x4050000e42000075, 0x40000e300000f610, 0x1050000354000, 0xe6100004030000f, 0x2100007500000e51], fw [0xf52000050, 0x10000f4100007630, 0xe620000f64000, 0x1000000e6000005, 0x20000f400000e41]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3612 (Sgen 3612 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_6 : span (Z 4) 6 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 6 0 = true := h_4_0_6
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
theorem h_5_96_5 : span (Z 5) 5 96 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_101 : span (Z 5) 101 0 = true := @span_join (Z 5) 96 0 5 j_5_0_96 h_5_96_5
theorem z_5 : span (Z 5) 101 0 = true := j_5_0_101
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
theorem h_6_360_11 : span (Z 6) 11 360 = true := by decide +kernel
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
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_35 : span (Z 6) 35 336 = true := @span_join (Z 6) 24 336 11 j_6_336_24 h_6_360_11
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_83 : span (Z 6) 83 288 = true := @span_join (Z 6) 48 288 35 j_6_288_48 j_6_336_35
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_179 : span (Z 6) 179 192 = true := @span_join (Z 6) 96 192 83 j_6_192_96 j_6_288_83
theorem j_6_0_371 : span (Z 6) 371 0 = true := @span_join (Z 6) 192 0 179 j_6_0_192 j_6_192_179
theorem z_6 : span (Z 6) 371 0 = true := j_6_0_371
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
theorem h_7_372_6 : span (Z 7) 6 372 = true := by decide +kernel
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
theorem j_7_360_18 : span (Z 7) 18 360 = true := @span_join (Z 7) 12 360 6 h_7_360_12 h_7_372_6
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_42 : span (Z 7) 42 336 = true := @span_join (Z 7) 24 336 18 j_7_336_24 j_7_360_18
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_90 : span (Z 7) 90 288 = true := @span_join (Z 7) 48 288 42 j_7_288_48 j_7_336_42
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_186 : span (Z 7) 186 192 = true := @span_join (Z 7) 96 192 90 j_7_192_96 j_7_288_90
theorem j_7_0_378 : span (Z 7) 378 0 = true := @span_join (Z 7) 192 0 186 j_7_0_192 j_7_192_186
theorem z_7 : span (Z 7) 378 0 = true := j_7_0_378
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
  refine prove_base 7 3612 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94779__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94779__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128062584374736731944825066839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128062584374736731944825066839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94779__k10.upper, PEqualNP.Outside.V_meta_94779__k10.lower⟩
