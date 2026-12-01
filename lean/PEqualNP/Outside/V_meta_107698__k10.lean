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
namespace PEqualNP.Outside.V_meta_107698__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffe000e000e000) 64) 0xcc00800000000000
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
def rowsT : List ℕ := [46, 45, 43, 39, 42, 15, 13, 76, 56, 73, 50, 43, 26, 14, 92, 57, 74, 51, 46, 27, 15, 108, 60, 75, 54, 96, 30, 29, 61, 89, 55, 97, 31, 30, 76, 90, 69, 98, 80, 31, 92, 91, 70, 99, 81, 45, 108, 105, 71, 100, 82, 46, 106, 85, 101, 83, 48, 107, 86, 102, 84, 49, 87, 103, 85, 50, 101, 104, 86, 51, 102, 105, 87, 52, 103, 106, 88, 53, 107, 89, 54, 108, 90, 55, 91, 56, 92, 57, 60, 61, 47, 47, 47, 47, 58, 47, 77, 77, 58, 77, 58, 59, 58, 78, 93, 59, 78, 59, 62, 59, 79, 109, 62, 79, 62, 112, 62, 93, 63, 93, 63, 113, 63, 94, 78, 94, 77, 114, 112, 95, 94, 95, 78, 115, 113, 109, 110, 109, 79, 116, 114, 110, 110, 93, 117, 115, 112, 111, 94, 118, 116, 113, 95, 119, 117, 114, 109, 120, 118, 115, 110, 121, 119, 116, 111, 122, 120, 117, 123, 121, 118, 124, 122, 119, 123, 120, 124, 121, 124, 125]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xa6396978b86ea, 0x47e2eb2bbe98e5a5, 0xe2e1ba91f89a8a6e], fw [0x7535cb3a753e, 0xbd577ef4fc1d4d72, 0xce9d0eab459f3c3d], fw [0xd2c9d5779ef9e, 0x7df7d58bbf4b2755, 0xdc6b65975d7460eb], fw [0xfdb733118e79e, 0x7df7fffffff6d888, 0x218e38f3cfdfbf7], fw [0xfffeeeff7986f, 0xaffd3b7443fdb333, 0x75a413cb7d4ad500], fw [0xffffffeef7be1, 0x875dba74ffab6eee, 0xab5ae820d3668d1f], fw [0xfffffffffffff, 0xfaaac58b0056dddd, 0xdef7df7ca2a14280]]
def NN : ℕ → ℕ
  | 3 => 1
  | 4 => 38
  | 5 => 592
  | 6 => 1711
  | 7 => 1121
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0dbba52]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff1d2a0cfd11dbe4, 0xfbbbfbb7fae2a20d, 0xf6e015b6f47eeaa9, 0xea90fc5de20b6459, 0xdcdc118cdc6ca1ea, 0xc8785564c70122d6, 0xc036a257bc1225c3, 0xbc0333d8baa6ce34, 0xb2be433b9c5953be, 0x9846de8897107295, 0x96c83042944d00b1, 0x8f1d759088bf8d85, 0x7c595de4747f8c5e, 0x6e2c31b665088de1, 0x5e13bf945df95cf2, 0x590e8fed48f633ba, 0x3d52cb8b2a2fccd9, 0x1aa9b3960ea8b224, 0xa91576307a2c215]]
def HTl5 : List ℕ := [fw [0x17a4cfcf176d5572, 0x1746a6f817367e17, 0x167b801116342399, 0x15a391931581afdd, 0x15301941140e8d01, 0x12f8934a12b575cd, 0x1246062b12108878, 0x11b791a010385147, 0x102024ad0fb3e2c9, 0xfab8bfb0fa3b9e8, 0xf57ca810f1f37cb, 0xf0d28050ea49ea9, 0xe885e590e69aef2, 0xe57032a0e33f9e7, 0xcfc17d90cea2095, 0xc4e4aee0c468f00, 0xbf4f8640b0486ed, 0xa95174b09a05f50, 0x96dc4b108f4a5af, 0x7ed744f07ce4657, 0x767e7dc06fd306a, 0x6fa79240668990b, 0x64c7f5e062e0caa, 0x5bd338c046ae7db, 0x4648891035a9bad, 0x33a877602d790fe, 0x2ad104c02a329c2, 0x291e3f4029160d6, 0x27eeee9024e3eb3, 0x20f7f4701c3fdf3, 0x1c141dd012d8477, 0xe82cad00e4ae14], fw [0x2f9918e52f29fb14, 0x2f29dc8b2ee3fd0a, 0x2ed711d22ebaa85f, 0x2e08478d2e00a737, 0x2ddf7ebe2d60a052, 0x2cf540eb2cd4ab88, 0x2c76e75c2c080c1b, 0x2b99dcdf2ae1700b, 0x2ad064d02968dbc3, 0x294797fe28ab4791, 0x28370ac227f6ddaf, 0x27e3a464279287bb, 0x27572f6a268e4efd, 0x265e6506257b0f33, 0x25072f1e249bab5e, 0x242c6da922dfba90, 0x22aaab69226ec8c9, 0x2199bd9c2170ee69, 0x20e343bf20353691, 0x2025af8d1fdb0d11, 0x1f6db4d61f3793fe, 0x1e62f7ff1d455918, 0x1d14740c1cc2dd70, 0x1cb6d4631c3e37b0, 0x1c16135a1bbe5b99, 0x1b8c84281b06ac6e, 0x1acca68c1a9de188, 0x1a4e27ba1a2658c6, 0x199b22051892eb5e, 0x18856ca0184848e2, 0x183a9e6217ce940f, 0x17cb483117cb1576], fw [0x45ac4fd2455b892b, 0x44fc6e8644e57f6b, 0x442fdca2441c4402, 0x43e7bbd443c4e815, 0x4397c1be43863d09, 0x428e23fb425d3091, 0x423af5e541865bcf, 0x4186424d40fe62ea, 0x408f47ca402d2535, 0x3fda14443e98e83d, 0x3e7768803e3d96cc, 0x3dbfa3773d44cc68, 0x3d19b0a53cd5f127, 0x3c6395b23c4db6a7, 0x3c48e41e3bb23912, 0x3baa449e3b8f2562, 0x3ae8c1033ae12325, 0x3a8a66cd3966ee00, 0x3900c3cb384e036d, 0x384b3af23848d8da, 0x3813b11c3809afc6, 0x37ae8e2e37847e0a, 0x372d646336b23098, 0x36af2d4835e63856, 0x35d5072935b20839, 0x359389ef357fab78, 0x355a438c3534d1ae, 0x34c8a0cf33ddfdae, 0x33c34c1a32acf914, 0x3232b89c31b1d043, 0x316ffb913143c7a9, 0x30c3d5882fdcc76e], fw [0x5dc40c6b5da6e732, 0x5d834dbe5d766189, 0x5d0502205c793c7a, 0x5c68d4b15bfb8280, 0x5bc7971f59f53001, 0x598f730e58627aac, 0x570b1a7a56df85a4, 0x56b5428f5697cebc, 0x5693c1da56762dba, 0x55b502fa55ab314b, 0x55459358554389a5, 0x549fc7375490f2df, 0x545a23c2533e1b9d, 0x531b86b952b15b29, 0x52758cc451b5bad4, 0x50f866c750a6d02b, 0x5093c817508c8580, 0x4f85c4c14f77266d, 0x4f0201ec4e9e0a5f, 0x4e58db4c4e31e7d6, 0x4d2599474c90f931, 0x4c6d53d84c4a8019, 0x4c1a2f334baf0831, 0x4b92cc424b869989, 0x4b47ccf84b1a70d2, 0x4a1dc14c4a1c6983, 0x4a07eb434950183d, 0x491be87949191ffe, 0x48b8f9ba487545c5, 0x4861350d484861e4, 0x4847e3a747c42f3e, 0x479f6bfe478cbbb2], fw [0x7df19f2a7da6b9e5, 0x7d855bb17d2cd618, 0x7c5cc6517c593880, 0x7ba515f679ec6cb7, 0x784014d977bbc6b9, 0x77a387d776e62703, 0x75e2b7f074ca0222, 0x74bc85f174239276, 0x73f43a1673a8f72a, 0x7342185d71dc8e90, 0x71cc892d7198b623, 0x7128bf236f802dfb, 0x6f7f008c6f51e0c4, 0x6f4e40b96eccb3be, 0x6e7d42b76e58ddb2, 0x6e3a21866e27ad50, 0x6ddc689e6d875083, 0x6d7598ce6cf9e47c, 0x6cc98fca6c446a1e, 0x6c3779af6b8ee145, 0x6b789c2c6b11571e, 0x6a9623536a0ece15, 0x69777caa692cda2e, 0x67da48b8671634cd, 0x67068c9865b48982, 0x65765eef640c00a9, 0x63bd8ddd6355b207, 0x634184536329bc2a, 0x62e89b6462db121e, 0x623638bd62150b12, 0x611ce2935f54b0b4, 0x5ef811ed5dd61e8f], fw [0x9f1799999ed77576, 0x9e28a8dd9cd7faa3, 0x9b96973e9ac957eb, 0x98fa189a98e263e3, 0x96e8695696be1a7d, 0x96abd4969681202e, 0x964f853495afe798, 0x9500d54e94e09a74, 0x934a666f931c6abe, 0x92f5e5f992a57ac7, 0x92772a7d926c846d, 0x926aed1b91674079, 0x911d1f2390e4bbfb, 0x8f5925998f04d4e2, 0x8ead9b138e920ea3, 0x8e7d142b8dd922bc, 0x8d4dd6458d2a4f94, 0x8b12b6988a99354a, 0x8a77b4958a630b10, 0x89c0468f89269bb3, 0x8914052f8897871f, 0x883e167d87c6616a, 0x8702a61f86bc8b96, 0x864639418567c5b9, 0x84c8b9cb84c83e41, 0x8412b56883ee4175, 0x83e9185483e605f1, 0x83832000836598a7, 0x82c2c75b827204bb, 0x81d795bb819c819f, 0x7fdd40dd7e8b408d, 0x7e566fd77df85081], fw [0xc1b8a459c1af49b0, 0xc1775ca2c134e082, 0xc04a0cd4c02ac4ed, 0xbef8c792bef7ea59, 0xbe305997bdd1125f, 0xbd582a4ebbb1a7d4, 0xbb9efdc6bae27d11, 0xbacdd347b98957aa, 0xb871f6afb85451b6, 0xb82abc63b6a6ba16, 0xb642c3ffb5ebaa5a, 0xb53586aeb4082f3b, 0xb32c0fd0b2f5dbd3, 0xb2ab1cb2b25ce50d, 0xb20e3f4bb2085bb0, 0xb1c9f58fb1a75c34, 0xb1063931b103bfa6, 0xb040b90cafceb9b2, 0xae77e145ae3cdf90, 0xadacfaaaad478f72, 0xacd81b34ac3b60ab, 0xab86a193aa1fd0b7, 0xa988a747a9445d8b, 0xa8abeeeaa8a078ac, 0xa78de344a7853663, 0xa7038c67a5b9fda5, 0xa55d92a7a527dfc6, 0xa3e6c530a3323374, 0xa1f0b448a1c05b59, 0xa1b0ace4a1191c8a, 0x9ffa6c919f9b3545, 0x9f5c159a9f2bc5a3], fw [0xdfb4ecf2df711d39, 0xdf14dd79dee0e007, 0xde4569c3de326791, 0xddd39ee0dd6119ed, 0xdc3b7083db73d7c1, 0xdaf4893edae77f22, 0xdaa53903d9a67a3d, 0xd978be80d9534de4, 0xd90d90ddd7775e94, 0xd65b4803d65b01cb, 0xd5cd4f01d50a48e6, 0xd457ee1bd43a44db, 0xd3306bdad30294ec, 0xd2aeadd8d13422c5, 0xd120e239d06b52d7, 0xcff6e11ecf8d3cd4, 0xcf44d601cef1c690, 0xce0fc902cde96e92, 0xcdd82367cc0ebb6b, 0xcb1afcbacaebe607, 0xcacb0d61cabb3e0c, 0xcab58289ca8fc751, 0xca7c7665c93f9271, 0xc8615347c7c3aa20, 0xc7aab4bcc790d1b7, 0xc73f3b1bc72e592a, 0xc6d69195c6896d82, 0xc5bad0d0c4fcf4ca, 0xc4e7eee2c3e8edd4, 0xc348fe38c33d1854, 0xc2cd4030c2754140, 0xc2464050c235a608], fw [0xf98e03f2f939bd46, 0xf8dc157af8a7ec6e, 0xf7f86fd6f7b5ea1f, 0xf7643e5af62b0442, 0xf62a330bf6103238, 0xf4c754d1f4736960, 0xf4074626f3b3259c, 0xf37899a1f346ebc7, 0xf2b9c037f2642859, 0xf14c5b44f10acc5c, 0xf0ee7796f0aef89a, 0xefc36afdeefa1663, 0xee7d6e09ee69cc11, 0xee5805f8ed74a3b8, 0xec5143d1ec41bccd, 0xebf9639cebc92435, 0xeb2d8d98ea7804bf, 0xea26b6baea1d619b, 0xea13d830e9bb01d2, 0xe984b3d3e980126f, 0xe97b2129e8853458, 0xe868df92e86550f3, 0xe7c12a13e7951108, 0xe7890034e6426606, 0xe633289ee5d82df2, 0xe5b096dde56a7b13, 0xe4ef0bb4e4aef89e, 0xe45f8269e43a8f7a, 0xe37a2142e2b46a24, 0xe2127eb0e2081923, 0xe16538dee0b7d44c, 0xe0965976e03c764b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe9d65eff127296, 0xfefeef75fe236dab, 0xfdcddd83fcf0609c, 0xfcdfe2c8fcda8712, 0xfcaa3addfc35eeb6, 0xfb45e9cbfb3f583b, 0xfb271f6afa7b1f34, 0xf9fb8bfef9b12184]]
def HTl6 : List ℕ := [fw [0x9d789bd0966aa67, 0x92faa7409046706, 0x8f8fe4508ee1001, 0x8eaec4c083cb358, 0x835c959080fb4b4, 0x7e8e35e07df8238, 0x7ce465707a75476, 0x799dec307583c54, 0x74b80b40726220c, 0x71cff4907168e29, 0x6ea474106654236, 0x631de1d060122e0, 0x5e0a89805c8b3ab, 0x59d84b50506542b, 0x4fad26104f0407c, 0x4eb8f6804cdbee0, 0x480e30b047f812d, 0x477803204612401, 0x4567a1e03cd9798, 0x3cc408103ca09a5, 0x3b187a803ab02df, 0x3a97916038bd75c, 0x36d88bd03513576, 0x323421c02458a2e, 0x1b02439019d8525, 0x171a2d701663a16, 0x1642b92012ae20c, 0x126fd300112de31, 0x102a2b100fa9b60, 0xaa939c00a65c84, 0x9e3ada00655448, 0x5812d8003433b3], fw [0x13c2ef7d13a78ab3, 0x1387e49f133978ca, 0x12f890f612d22e42, 0x12af1f8612946bb5, 0x127f1c731237ccee, 0x1226395412173018, 0x11ef153d11dee2dc, 0x11c8806c11c3a784, 0x10fb470510f5ee24, 0x10e6a23310d72bf4, 0x10be0b6f10b5a798, 0x10aadb5b10871188, 0x107db07b102a8c0c, 0x1019e4dc1000f997, 0xfe3382e0fc761d9, 0xfb334250fa88fb2, 0xfa799c40f724667, 0xf7101af0f2ca2f2, 0xf28d33a0f03d488, 0xef5803e0edfb836, 0xedf84310e925f7b, 0xe231cb90e0e97e6, 0xdd9721c0dc6138c, 0xd6c9a500d067b0f, 0xcf8a56a0c3c181f, 0xc2f111a0c2c394b, 0xc1dc5500c19c84a, 0xbf6d82c0be8faa0, 0xbc660860b701a7d, 0xb5f04b00b46af5f, 0xad9fb350a35bc3d, 0x9faa7a009f4fd90], fw [0x1cb719221c7009b9, 0x1c2d22b71bfa0f1a, 0x1bdd63171badd87f, 0x1b56ba921b42dada, 0x1b1a03b91b076ff0, 0x1ae6c0f71acfcc5f, 0x1ab7b5cd1a995d22, 0x1a5a6fe31a48d726, 0x19eb004119e748a0, 0x19b7bf7519a5e3e7, 0x1974191319499861, 0x192de8eb191b76fe, 0x1909c31618f44483, 0x18b619f01887693f, 0x188484431864f4b0, 0x1864300e183ebbaa, 0x180c436c1802ad5e, 0x17e9b4c817e1bea2, 0x17cb157617b6504a, 0x1753865b17367e17, 0x16fd48de16cf4c45, 0x169698b716813f54, 0x166ed9751669772b, 0x164d280f1644e624, 0x1628566516151dc9, 0x16101fe215e92c7c, 0x15d70ccd15c38b6d, 0x1575f3be1544c0e8, 0x1509561814d017e4, 0x14a35d541498fb91, 0x1453cd3f1441de0d, 0x13f2de5213cedc4e], fw [0x25be63e325a9b01a, 0x256ce3f42569d509, 0x2521b24b24e266fc, 0x24e020c924d0522e, 0x249caa412493e863, 0x24366f0f242d768b, 0x23b9146e23686e49, 0x23672fb1231d2541, 0x231af5072309fb72, 0x23038b9522e854cd, 0x22e0b51f22c0d0d3, 0x22ad49d522acc7e8, 0x2291366b227fb1ad, 0x226107cd22467325, 0x220c6ebf220ac609, 0x21a10f022179dc87, 0x21796a1a20ff217f, 0x20fefe6620954248, 0x208010082025af8d, 0x200f72c2200f4503, 0x1fdb0d111fca872f, 0x1f9f079b1f912dc4, 0x1f5e1d341f3793fe, 0x1ed2297b1eb8572d, 0x1e900d0d1e51121f, 0x1dde6fbf1dcadaa1, 0x1db118351d9a6ef5, 0x1d8eee1c1d817502, 0x1d5e536d1d55afe8, 0x1d4ead5b1d38cbdf, 0x1d14740c1ce333c7, 0x1cc2dd701cb737ab], fw [0x2f5248982f101092, 0x2efece662ee9736d, 0x2ee4d0f72ee1427a, 0x2e6ca6242df2db99, 0x2dc0fcbf2db6e09d, 0x2da75dc42d9eae0b, 0x2d4fb44c2d110e8d, 0x2cedbe7b2ccf93de, 0x2cade85c2ca2508e, 0x2c8b267f2c3eac72, 0x2c2a2e4b2bb27938, 0x2b7cd1b12b5be01c, 0x2b1924ff2af79fc7, 0x2ae6321a2a6e4c01, 0x2a61396d2a60a75f, 0x2a4a33162a213c8d, 0x2a1869b72a142487, 0x29bd89072951fde2, 0x290ca0b62905a80c, 0x28f3dd9b28efd6b8, 0x28bff7ab28ad108d, 0x28ab479128950ac6, 0x288f96a7287fd198, 0x27e3a46427da5943, 0x27cd2cae27b6e7ad, 0x27a84a04279c0efa, 0x27634d772717c837, 0x2717a3d5270ff643, 0x26fe088f26999b87, 0x268718b02681d35e, 0x265e1c892640b298, 0x2627986f25d4455f], fw [0x39b8c9a5399bff66, 0x3940ccae390b50de, 0x38f755bc383a6cd9, 0x380d767e37e588e1, 0x3795a896377ba9aa, 0x376fca17376f0b71, 0x372eb674372eb247, 0x372dfc763728d355, 0x3725c0f236c2db01, 0x36c237a23679296e, 0x3677952636608a78, 0x365dcc39364694c3, 0x362c7ef7360a3ceb, 0x3602825c35338060, 0x351750bc350936f1, 0x34bdbf4a349353e5, 0x3482c4a33464da20, 0x343514bd33fe5b6b, 0x33d170a1339bf156, 0x32d54dcb32b29b6f, 0x32943fe1326a7511, 0x326a4b533267ab50, 0x325ae3ae3242b0a1, 0x3230e03632290c3d, 0x31dc98f531b671cc, 0x317fc484313a699d, 0x30d5b34e30c516b2, 0x309a13a830986c3b, 0x3082e88f306c9119, 0x3058a8c73052c4b2, 0x303151f32ff4cfd2, 0x2fe467a02fe3ba2e], fw [0x4466824044532edb, 0x43a702144359ead0, 0x4335b28d432fca4f, 0x431b8a0d4313b006, 0x431095ad42fe40f0, 0x42f66b1f42c6c461, 0x42c41c1a42c13506, 0x427b97e5418d9567, 0x417df8204157f11d, 0x40f593ab40dd7f9f, 0x40c3214340b4407b, 0x406a0a95404ae821, 0x3fb481bc3fb44a4b, 0x3fa9420f3f8e1a90, 0x3f759d793f47cfa6, 0x3f42f76b3f00f97a, 0x3ef3f22e3ed24af7, 0x3eceadba3ec0c0a5, 0x3e9dc03b3e9365c4, 0x3e5271993df3b77f, 0x3deac9873dd8f04b, 0x3da2c6113d76cc15, 0x3d44cc683ce95115, 0x3cc529bd3c83f36f, 0x3c3dc08d3bb6b990, 0x3b7dd17e3b7ae9fb, 0x3b7684b43b383373, 0x3b1f4ae53b18ac17, 0x3b00f2043ae8c103, 0x3a83ce9d3a75208e, 0x3a3c09d039f5ffe1, 0x39e6354c39c3963d], fw [0x4d86428e4d7aca66, 0x4d5ca88b4d01ad48, 0x4cc18f9e4c920adb, 0x4c65b5504c4822c9, 0x4c39d39b4c19e7c2, 0x4bef9e534be5f30a, 0x4baf08314b99480a, 0x4b8e063b4abac364, 0x4ab673814a9a58af, 0x4a7a8b724a2dfe22, 0x49fdd57e49f6a2f0, 0x49f12f47498f4035, 0x4949aa75493e0b3d, 0x49191ffe48efa299, 0x48cf40b148a41882, 0x48a21c1648860063, 0x482cb05d47fdc374, 0x4776410b4769dcbb, 0x47470e7a473e1d25, 0x473b07bd46edd2d6, 0x46e6723446de6d2e, 0x46db373446b114d5, 0x46a715324688162d, 0x46794f83465c25bf, 0x4635a0fa45e7b232, 0x45e535c845c664a0, 0x45ac7327458a275c, 0x454bcc6d45358a40, 0x451b2add4510e144, 0x4500aa8a44c35891, 0x44bf42a044985711, 0x4494cd7f447d2eb1], fw [0x595780425905a506, 0x58f9b8a658c41384, 0x589d4da8587e700f, 0x585b79e1584feb3f, 0x5837c1c75822e3e4, 0x580e70d257f44709, 0x574fe21d574a1cd0, 0x5726803156e8ac72, 0x56c9ad4a567481f2, 0x55fa571955dbfc68, 0x55d816eb55b60d5d, 0x557f225955357052, 0x55306f4955164d80, 0x54da1ee154b520fa, 0x545b50ea53ff9316, 0x53f6e63553f3657d, 0x53c535b953bf9c59, 0x53a8c301539f8c8b, 0x52b3fe39529daa00, 0x528b924752758cc4, 0x522bad7751fe7560, 0x51cb7bea51998f98, 0x514b0d5150ffc09f, 0x50e61e8b50b340eb, 0x50a4fd98508266c8, 0x5017b5a44ffbd90f, 0x4f9d4be04f6c0a38, 0x4f6405324f622ccb, 0x4f0ef4f04ee7c307, 0x4ed6523f4e9a60e5, 0x4e4653fb4df54f56, 0x4df13a454dedb5f5], fw [0x63f3d87663957164, 0x638eb3d6638df1ce, 0x630e74b3630437a0, 0x62e4022762cc5a6c, 0x62b6b74862b203b8, 0x627690d36258ebda, 0x6218f25d620a0ed7, 0x61e4550d61d17fb0, 0x618b507f60ba4961, 0x603011d75fc8cbf7, 0x5fb5a8135f9dbfa2, 0x5f6bb5935f510806, 0x5f1ccc845f1c1606, 0x5f13431e5efd17ba, 0x5e60b7535e5ce5ca, 0x5e29e01b5e0cc95f, 0x5dd43a385dc87098, 0x5dc4d4905d9be584, 0x5d77e9035d756f78, 0x5d31ba005d160c77, 0x5cf093715cf012b6, 0x5cc862485cbc19bb, 0x5ca98d215c8273a4, 0x5c78fd815c5e0e7d, 0x5c4069845c3a16d5, 0x5c12d96f5be711ec, 0x5be61a495b98f69b, 0x5b39963d5b091bd2, 0x5ae991175a7d8e42, 0x5a3449d35a22c51e, 0x5a1631b159a79c68, 0x5981b847597052af], fw [0x6ddc689e6dd0155f, 0x6da788f86d34fd74, 0x6ce0be7b6cda0b36, 0x6cc912ab6c9c74bf, 0x6c8c3fc56c79707a, 0x6c518b0f6c3f2472, 0x6c35b3286c0835a7, 0x6bb1b1b06b96cc8a, 0x6b940cb76b899b99, 0x6b878fc86b6a7764, 0x6b5f9c656b3c4f4c, 0x6ae596cf6a5b87e1, 0x6a48199669e67517, 0x69b7d66869ac8308, 0x69827f006977994f, 0x691e9e66691214d9, 0x6901f3d068fc847d, 0x68d2747268a53287, 0x68938b156885429b, 0x685242e96851a880, 0x684e63fb68190778, 0x67f8fd7167c134cb, 0x67b5635c6794eedc, 0x677766d66747ea3c, 0x673edc64673052b1, 0x66e3a03e66afce35, 0x66563152664095cb, 0x65ead7b36589e96e, 0x654dfa4c64f56361, 0x64bb17b564b9a609, 0x647c5ef664437aa7, 0x64170dd0640c00a9], fw [0x788f19d77868cfe3, 0x7866c02e7827a9e3, 0x77d873d277cd2b60, 0x77c82f18777a752c, 0x776bf9dd775d9633, 0x77479106773cbd33, 0x76f9664976b67104, 0x769ecb3e769d3353, 0x767b93d47664a42c, 0x76146b17760333e6, 0x75756109755fa33a, 0x7511d7c975082526, 0x74d7968774c4bc76, 0x74bfd83074bc85f1, 0x745bd6da742125f2, 0x73d2ae1d73b0eaed, 0x73a9dee773a18a35, 0x73861d69734475df, 0x7326d0e673050a37, 0x72c7488c72b63db2, 0x72a4b3607274189b, 0x725acda37247c43b, 0x7237a55a71b33f35, 0x71b238e271af4ee0, 0x71a5e2f4717bdccd, 0x705a9da66ffcfeda, 0x6fe1282a6fbaae0a, 0x6f9a11a96f70203e, 0x6f2714396f11fb3d, 0x6f0515536edeb8c7, 0x6edaae6b6ec408d5, 0x6ea755da6e0d8e48], fw [0x82df774d82d401c4, 0x82ccf7d58296c7e9, 0x82849102827d33ec, 0x8268b39f82318191, 0x821807e781d94211, 0x8196f9678189fa4e, 0x817bf8b8814d31bb, 0x813db4fd8134e098, 0x81084c3d80e5a003, 0x80d4619e8064d5f7, 0x803662f880087b82, 0x7ff191e17f7cbe21, 0x7f52f2a97f440799, 0x7e71f8927e5ab7bb, 0x7e0ac8627dfaf90d, 0x7de871927dbae0a9, 0x7d92920b7d5d2e8b, 0x7d5c52647ce6d5ee, 0x7c7f4d727c5cc651, 0x7c5780a57c4a5658, 0x7c21e4407b89f361, 0x7b6376627b55557c, 0x7b2b01357aea6fbd, 0x7ae955ce7ad24238, 0x7abf29ef7abdf899, 0x7a79608b7a471999, 0x7a37d0e67a1d41da, 0x7a164c9679de2fb3, 0x79ca698979c92883, 0x79c8909079926fe3, 0x7985237979046c61, 0x78dd68d978dce70a], fw [0x8e34443f8e232495, 0x8dfa246c8dd6e8b0, 0x8d8b8f238d7ebb66, 0x8d3b72fd8d29bd53, 0x8d0696ed8ce6353e, 0x8c9e2e6a8c6262ca, 0x8c25e1428c1bb482, 0x8bfe93eb8bf47a7f, 0x8be2cd0b8be088e8, 0x8b9f26458b4f384d, 0x8b3aaedc8b261d6b, 0x8aed8e448ab71995, 0x8aabf3eb8a66b5d6, 0x8a5874ad8a327999, 0x8a1f4da989aacc16, 0x899caeab89917e3d, 0x8969c4d0891ea4ad, 0x889b106c888e1386, 0x884006168821b3ae, 0x87e5879387c54738, 0x878456108779ffdc, 0x876639108765b411, 0x8760839787479f9e, 0x87256e7086c74b9a, 0x86a1156c867ca6e9, 0x864342b485ee68d9, 0x85ee49ac85ea6e52, 0x858dbd3c858d2cfa, 0x84ed39d08473ddc6, 0x84735e5384609d3a, 0x83ab14618378fbe7, 0x83198e4182f2e7ab], fw [0x97a2217f979f3d6a, 0x9790352b97793ddc, 0x974b3171973e886a, 0x9733b9a296d179b7, 0x96cc86f796b9dc43, 0x96b04d27969f4d81, 0x9650402795c212c4, 0x95689f8795244b13, 0x9515a1d094f6e42a, 0x94f2f7ec94e09a74, 0x94da8f64947a1283, 0x9478f96d94517e4e, 0x9432d9e594288e85, 0x9421441194152feb, 0x940f3dbe93af82cb, 0x93999ace937c314c, 0x930becdb92cc9f1a, 0x92b0d83a92a57ac7, 0x92a4e5ad92a4d870, 0x92a3ae059267b364, 0x9249ddc491b82cf3, 0x9160bb86912d80fb, 0x9120a870911cb621, 0x90cbe2a190bb45d4, 0x90a5296890a0d4ee, 0x9097472090831b16, 0x905c47f59020d7b5, 0x8fe57b6a8fb53c03, 0x8f7b2b848f723fe6, 0x8f5925998f041ed3, 0x8eb392c28e842e82, 0x8e79180a8e3f2be1], fw [0xa0b45eb9a06248c8, 0xa05ae1c8a02daae0, 0x9fe3bb2f9fa49d1a, 0x9f98c1cd9f8177ce, 0x9f521efb9f2e3256, 0x9f2b70099f17cadd, 0x9ef669c39ecbeef5, 0x9eb804d39e9bb2b3, 0x9e6519e39e4ca072, 0x9dcf2fce9dbf5ffd, 0x9da09c3f9d9f2e34, 0x9d6671bb9d5d1c9c, 0x9d4219869d368a49, 0x9d1594ea9d04654a, 0x9cf607949cc46ed4, 0x9cbfcd709cbadc2a, 0x9c68c27d9c010ed8, 0x9bc5d7789bc4ef59, 0x9b7a4eed9b6a80ce, 0x9b64c6569b1dedaa, 0x9b0f66809ad5e96f, 0x9ad4cc099ab58114, 0x9aaf3d7d9a93c0f0, 0x9a6635559a5f6349, 0x9a37a9dc99c80521, 0x9972e39f995f9fb1, 0x9915b00098cd04f4, 0x98bb0c1298b36c9f, 0x98aa3614984af661, 0x984a1e109833991d, 0x982ec6b597eeb39f, 0x97d9b69997b1622f], fw [0xaa8bb955aa3f811a, 0xaa35c4e7aa3165ad, 0xaa1dfc75a9ee7082, 0xa9e726a1a9a38e42, 0xa9a2f583a98b3fd2, 0xa94fed39a94ebcd9, 0xa913b292a87124cd, 0xa870068ba8695333, 0xa84722e8a8070fd2, 0xa77c01c7a77783b2, 0xa7543191a74c89ac, 0xa743fcb6a728689a, 0xa70ac3a1a68e73dd, 0xa68ce163a6563ba2, 0xa622d156a5f97b38, 0xa5ee9a2aa5d3909b, 0xa5a3e35aa5a02507, 0xa559a1d6a543f25f, 0xa5199c40a4fad7b3, 0xa4e314f7a4993ed4, 0xa452919fa44a875d, 0xa42799f1a3ea5e5a, 0xa3d5ee2ca3d16f25, 0xa3c51ae5a37a7869, 0xa378afa5a30325fe, 0xa2e4fb4da2c9346d, 0xa2a14a4ba29b1d4f, 0xa2751feaa265139f, 0xa244c1efa1e2420d, 0xa19dd3b7a155f040, 0xa13bce15a0e29e06, 0xa0c4b136a0c3b6d4], fw [0xb40d4e29b3bd7078, 0xb3b01787b3aa295e, 0xb3910bd8b38fd1b1, 0xb36c28f1b329915f, 0xb2f97730b2f1c048, 0xb2da48d8b2c6a1f9, 0xb2a39479b23eaa76, 0xb23973fdb21262be, 0xb204550cb16328ac, 0xb0e36c2ab0dc97a8, 0xb0d6385eb0ab550c, 0xb065546db05b5d3e, 0xb03b7360b01cc808, 0xaffc1762afee6bc5, 0xafd6991fafd64785, 0xafc994baaf9d3cf6, 0xaf99d401af8dfcab, 0xaf3c8647aef09eb6, 0xae812f14ae7f133c, 0xae6ea788ae32f1aa, 0xadf22871adae5c44, 0xad6d6726ad5df7a0, 0xad59dc7aad583288, 0xad36a789ad30847f, 0xad1da843accc9836, 0xac38c9ebac2fa6d7, 0xac2f9cb9ac128947, 0xabdd4b8cabc0f6c6, 0xab7d2289ab77cd99, 0xab644225ab453818, 0xaaf5a520aaed283c, 0xaaa3f95baa95ea2d], fw [0xbc7671ccbc1569b5, 0xbbe7f7e2bbdb0772, 0xbbcce6cebbc97a4e, 0xbbb0adc0bb90e798, 0xbb6848cbbb447652, 0xbb175df5bb164e76, 0xbb147ac5bb0e0153, 0xbaff4ab9bafa0e26, 0xbadc327cbadb5958, 0xbabc558ebaa7a2d8, 0xba25d07fba171e99, 0xb990d434b98c3a5a, 0xb971aff7b96dc7a6, 0xb91c310ab8fcee88, 0xb8a2600cb866a831, 0xb84d34f9b8237fb3, 0xb7f9e469b7f31050, 0xb7e784c0b7c86b2e, 0xb7b5a49fb7a4438d, 0xb75c58e9b754b763, 0xb7086efeb6eebab4, 0xb6da6cd2b69a56a9, 0xb680f24ab66126a7, 0xb637bd5ab6328b98, 0xb611d76bb5ee8c08, 0xb5ebecceb5e2e4be, 0xb5d19ef0b5bea9e5, 0xb5bb62b8b54f3a43, 0xb51d4983b509210c, 0xb503b8efb4fedb9f, 0xb499b16ab498214b, 0xb4246910b41a55b3], fw [0xc5fb40f1c5d70618, 0xc5c9d9d7c5a40072, 0xc5679676c554248e, 0xc5493dd7c519590c, 0xc5049b2bc4fbd346, 0xc4ed75b8c4dd3fa2, 0xc4db5b02c4d3af37, 0xc4afd55cc49f388f, 0xc4924c1cc4527ed2, 0xc44043dcc43cf7fe, 0xc4245e41c404ca70, 0xc3a82de4c39fee48, 0xc3736b8bc360f15c, 0xc346b416c3310b53, 0xc2f39dc5c297857d, 0xc27b2693c2154160, 0xc2071750c1f508cc, 0xc1e459a5c1dfbb19, 0xc1a1c90ec196be26, 0xc16bf083c112f662, 0xc0e437c0c0bda871, 0xc07621f7c05efa5d, 0xc032146dc029db91, 0xbff40d07bfea1ebc, 0xbfc5f904bfc2e0c3, 0xbf14a36dbeea51ab, 0xbeaab08fbe8fe6a6, 0xbe4441e9be429c12, 0xbe356065be21be78, 0xbdd4d247bd8ebed1, 0xbd7a3ce8bce01a4c, 0xbca2f58abc7f0327], fw [0xce1b9c97cde6eafd, 0xcdcf7c37cdb653b9, 0xcd62d7a6cd59473b, 0xcd553a75cd54f38c, 0xcd23f475cd17e420, 0xcd013dafccf80bb3, 0xccdadd01ccc3b4e4, 0xccae8c68cc975f5a, 0xcc744ab5cc178bd8, 0xcc139f5bcbf9038f, 0xcbe54301cbd2a65a, 0xcbc5279ccb93ddf5, 0xcb227b25cb196437, 0xcb124235caf5c1f8, 0xcaf3b58bcae083e7, 0xcab38bd5caad106e, 0xcaa9fc29ca94f723, 0xca8661f4ca7a66c6, 0xca773c4bca412018, 0xc9f5373cc9bb3b0d, 0xc973de95c94e7d01, 0xc9348d3dc9288430, 0xc9201793c8afe77d, 0xc8ae5064c887c327, 0xc80daa98c8011bf7, 0xc7bc9fc0c7ae8016, 0xc7a2c146c7a16d6d, 0xc7910f0fc7304893, 0xc725704ac6e9a598, 0xc6e3cdfdc6dd4121, 0xc6aca0bcc65dd9ae, 0xc6254a87c60cd1d2], fw [0xd813e4b7d8054156, 0xd7db665ad7c6dc49, 0xd7a64c58d78c27bd, 0xd76c28a5d76027e8, 0xd742149dd72497e8, 0xd70cd37dd6c8ee08, 0xd6af0ff8d6ad2728, 0xd6750b29d655143b, 0xd6482833d6014adb, 0xd58a6011d534246c, 0xd4a552fed49f91c8, 0xd45cedfbd458c098, 0xd44764a8d4415097, 0xd430e2d5d3f4b263, 0xd3c8df37d3a7c7e9, 0xd3780174d3656a89, 0xd35ae874d32a00dd, 0xd2d014d3d2c2edd8, 0xd2afe1b0d2490c9e, 0xd217f811d1fcb5d8, 0xd1ecbf00d1c86490, 0xd1a5af97d198fdf8, 0xd178deebd125dc15, 0xd0e9cc20d092e91c, 0xd051b290cff68f5f, 0xcfa8d48bcf8925fe, 0xcf6daea2cf55ce56, 0xcf4e7389cf420815, 0xcf110d06cecc82cc, 0xcea572c2cea0457d, 0xce9effe4ce46676a, 0xce435604ce40ce87], fw [0xe1fa635be1a6817b, 0xe1886e1ce160ce28, 0xe1520a9ee1406233, 0xe128e25ae11a9a44, 0xe0a05b4ee05b954b, 0xe04fad7be03981ff, 0xe034fbe7e0146684, 0xe00eeb92dffb558b, 0xdfead275dfb57de9, 0xdf7fd8f4df6e2a89, 0xdf611544df5eddab, 0xdf3f0632df2e262b, 0xdefff510ded997db, 0xde94e778de79dce8, 0xde19b7a2de101fcc, 0xdddf5e9fddcac68a, 0xddb57776dd6f328d, 0xdd557c95dcf33934, 0xdcc6e89bdcba9505, 0xdc8752fadc724af1, 0xdbf21e46dbeb028d, 0xdbe7c6ecdbc3a704, 0xdb9baae1db765966, 0xdb73d7c1db565530, 0xdad57c9cdab37418, 0xda2f0035d9fc7a27, 0xd9d2501fd9ce09f9, 0xd9a2de87d99e2002, 0xd97c6f92d8e89729, 0xd8de8278d8d74a94, 0xd8baca2fd879bbe8, 0xd8752147d873bac6], fw [0xe9b2e3bce9953246, 0xe98b6ab5e947a0f4, 0xe93d1e50e925f352, 0xe91627c8e9114a27, 0xe906677ae8d344eb, 0xe8d32662e8d19734, 0xe8bf6674e8be2e6d, 0xe8aed516e899fe88, 0xe88c16f9e885152c, 0xe8521ec6e83b15ed, 0xe81bf46be810aeb1, 0xe8085bcbe7f97057, 0xe7bd6a4ee7ab6c01, 0xe79e6d8fe737d456, 0xe71a7f7ce707daec, 0xe6b9eee0e6b27a5f, 0xe6936933e64ff926, 0xe64de423e5ecb410, 0xe5e847c7e5d82df2, 0xe5985b4ae58e4ea5, 0xe5727398e508d258, 0xe4ccfb74e4afb68d, 0xe4aef89ee49def5f, 0xe48382a5e47b5f93, 0xe4203dfbe3f7e5e9, 0xe3f62dd7e3e00a1d, 0xe37dc6bce379fa3f, 0xe34eab49e34986ba, 0xe2bec2a5e28e1dfb, 0xe25c3c96e247d8d6, 0xe22c2d22e223b806, 0xe222a9c8e20539bc], fw [0xf247019cf2405ae7, 0xf21dff9ff21aca4a, 0xf1de74bbf1dcacb0, 0xf143c671f141c118, 0xf12db670f0d62515, 0xf0b8b781f0867e4a, 0xf0596ba1f0430252, 0xf03697e2f02cc2b7, 0xf013b1bef009eeeb, 0xf000bb39eff11d2d, 0xefefd5f9efd200e7, 0xefcdda1cefa8f365, 0xef9a7f49ef5166c0, 0xef381263eef44ff4, 0xeef1f40eeeea198a, 0xeee2cd0feed37c27, 0xeead43abee628065, 0xee287bffee13e6a9, 0xee071152edf7f21a, 0xeda1eef8ed95775a, 0xed731b90ed7012b7, 0xed4edbc8eca56ff5, 0xec9faf2dec7d7ded, 0xec41bccdebf2db56, 0xebe10407eba6d0fb, 0xeb8893d6eb404ba4, 0xead26a9feac43906, 0xeac1a8a5eab3bc4d, 0xeaaf4699ea6d1f5f, 0xea64e505ea315344, 0xea22535eea167e53, 0xe9f5ca26e9b67c35], fw [0xfac5f2ebfa9749f2, 0xfa911f9ffa624583, 0xfa4c5fb0f9e776a3, 0xf9a96a67f9a50ced, 0xf9974914f94b8931, 0xf94a53e0f90f9ec3, 0xf8ec0acef8eba11e, 0xf8e0a20df8a16527, 0xf88d4628f88bdf00, 0xf85bf149f8463b8b, 0xf83681f5f82b1934, 0xf8253a67f7e99f87, 0xf7b5ea1ff7927055, 0xf78c209ff7817219, 0xf7686513f71d9315, 0xf704a311f6a1e9b5, 0xf6664056f6517507, 0xf64f1a38f6260f35, 0xf6051043f5d473cc, 0xf5ca4d55f5811a20, 0xf57ab0e1f52f18a9, 0xf4e1f1d8f4c754d1, 0xf4ba11b1f49bded8, 0xf48b5fc2f481922b, 0xf480ab1ff4789d49, 0xf45f23faf43e1de6, 0xf433c8a5f42a8373, 0xf42095a4f41f8f41, 0xf40bc859f37b00bf, 0xf3737b24f33d3639, 0xf3232638f2c0fba9, 0xf2bdf24bf2a9c7bb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc935bc, 0xffc341e7ffb7fe96, 0xffb03150ffafcb6a, 0xff8a3b15ff846f6e, 0xff59ea2fff21bc6d, 0xff143648ff01d908, 0xfefd56f2fed7a846, 0xfed4f65efea46156, 0xfe5ebde1fe258849, 0xfdbe67e0fd98e1c1, 0xfd8269c9fd6ff4e4, 0xfd5d7c48fd5c247f, 0xfd548f63fd187ff8, 0xfcb960a9fc9b1c7b, 0xfc967553fc8fd339, 0xfc7e711efc74b607, 0xfc6caef8fc65f75f, 0xfc0098c3fc0074e0, 0xfbf91328fba0f009, 0xfba0927bfb879ea3, 0xfb68cd1cfb45e9cb, 0xfb179cf2fb159b81, 0xfafd4fbafadc9539, 0xfadaf400fad7178f]]
def HTl7 : List ℕ := [fw [0x10dba085107db07b, 0x10658848105780ed, 0x1055c778103daaf8, 0xff2947f0fe8114b, 0xfb8b8820f724667, 0xf2ca2f20f28671a, 0xe992f510e8627a1, 0xdba1b2f0c3a7bc9, 0xbb57eec0b5f04b0, 0xb5681be0b27e7dc, 0xae394a20ace583f, 0xab8594e0a8f9d1e, 0xa5f6ff70a3e8968, 0xa36846209ad6a88, 0x904670608f8fe45, 0x8c69c0e0858c1be, 0x856088107af5b26, 0x7a07fa8077acba4, 0x733207e071cff49, 0x6cf26f006a67705, 0x67d97a5066bc73a, 0x655684306480505, 0x61c9f4905bcbf20, 0x5731fbd04567a1e, 0x437330e03ed5ceb, 0x38bd75c0359cf3f, 0x355de30033b9410, 0x2ebd84f02abc539, 0x1c88c5b01c7fcba, 0x187fd52014bceb3, 0xc3674500bedb78, 0x9252400065154f], fw [0x233cb9db2320e32b, 0x22acc7e8226b5a52, 0x2266cf3a21e33774, 0x21494659212475bf, 0x210fd0601ff7cd3b, 0x1fb92b7b1f7b3d74, 0x1f76ba091ef21622, 0x1e7c0a4d1e23e8b4, 0x1dfecea61dfcc22c, 0x1dd9051e1d37c626, 0x1c5e59671c56d0b8, 0x1c52d7fc1bd3047a, 0x1ba510101b8e1efc, 0x1b8cc8911b271df5, 0x1ab721d71a0198fe, 0x19ff8b36194bbb08, 0x18fdef97186e64b4, 0x181e85671800b3a7, 0x17bc19f7174b7cb1, 0x1733937716d3298c, 0x169698b7167e0a9e, 0x16602950165fca01, 0x15f6724915bced64, 0x154424441540e970, 0x14cf27a8148ab74a, 0x1474d5ce13fa0462, 0x13f1177d13e916a8, 0x13862977133be07e, 0x13191407130886f8, 0x1252fe1f123d1a95, 0x1204d37611cec591, 0x11c8806c118ba487], fw [0x314727cb313209d0, 0x31282c9330f6f7f8, 0x30d612e6309ce98c, 0x30986c3b3054489e, 0x3032226a3002db30, 0x2feaabb92fe8ace7, 0x2f8b3e132f619f41, 0x2f23f1542f22d17d, 0x2ef8252c2edacafe, 0x2eaa4b2e2e95107d, 0x2e6abc362e52d85f, 0x2e35558a2dfe4191, 0x2db91b8c2d778be7, 0x2ccf93de2cc91eb5, 0x2cc4de7a2c90f786, 0x2c18971a2be92407, 0x2ba67b2f2b4500d9, 0x2b3561052acf7e0a, 0x2a7527212a526654, 0x29eea55e299d5454, 0x298c881c290ca0b6, 0x2900e25228f27bbb, 0x28e238b4282e1ec2, 0x281751882761c8af, 0x274befaa26f907c7, 0x26999b87264c1a81, 0x26257d5c260ece7c, 0x2521b24b24fd06ae, 0x24f1f3e324aa6eec, 0x24566db5243c6b0a, 0x241fa6df23f11d96, 0x23ec24fe23952d7f], fw [0x3fe0b7fd3fb5a50f, 0x3fb133453f3e4eec, 0x3f3435803f1c59ad, 0x3edee1463ecf649d, 0x3ec0c0a53eb24afa, 0x3e7eaca73e7415bc, 0x3e4bbe483e3e7e31, 0x3e227c233dea5ab7, 0x3cdd3aad3cd21cf6, 0x3cc6b4353c2e4f09, 0x3bdacb6d3ba9a748, 0x3ba2badb3b75cea5, 0x3b3932563b254294, 0x3b1ce9bb3a5a6d28, 0x3a4fb9f53a1cb9ec, 0x3a0d757039ea678e, 0x39e83f6f39b9ad56, 0x38662a51382fadbb, 0x37e588e137c87292, 0x377ba9aa36b8b6e8, 0x3677952636594942, 0x36267e1a36032e0f, 0x35c340a935a3c069, 0x35a1fc8c354dcf78, 0x350cc03e350a5016, 0x350141123466e914, 0x3436f70a343514bd, 0x33d2336933d170a1, 0x338090063379ca7c, 0x33393f5e32ee56bb, 0x32c62d7632340eec, 0x31f342a73199c361], fw [0x5081d487506431a0, 0x505551ba4fb00245, 0x4f4c91b34eaaef95, 0x4e9645604e2b8484, 0x4e0c522c4d9f1e4a, 0x4d43a8804d0857cd, 0x4d0218eb4d01ad48, 0x4ce995714cde449d, 0x4cddb0bb4c9f5ab2, 0x4c87802c4c556b01, 0x4c52576f4c0eb7a8, 0x4bfe14494bf327a0, 0x4b6819954b2f6f6c, 0x4a7e137a4971d5e0, 0x4911ab11489cd92e, 0x48582fa148555058, 0x4809710447e75055, 0x47b9cd8447470e7a, 0x47304b8b46db3734, 0x46d1131b46b8ddf9, 0x4671a5754653b977, 0x461b7aa145eed0ad, 0x45e535c845d3ce02, 0x4540d97944606371, 0x444b666b433ffc57, 0x433e36c9431095ad, 0x42f249c942dc24e7, 0x4215c57b41cecdff, 0x41a73032417ee6e2, 0x415d4369410b1306, 0x40c32e2040697854, 0x405a111c3ffb2af4], fw [0x602f204a5fb5a813, 0x5f6312615f6034e3, 0x5f51bb365eb370c5, 0x5e84f3195e02c7b0, 0x5dd43a385db77a7d, 0x5d5db7765d479f1a, 0x5ca82e9d5c8e77da, 0x5c7afb015c71f6a2, 0x5b3155945b2fe265, 0x5b1500625abbbcc8, 0x5aa630fa5a928f92, 0x5a2531625a1631b1, 0x59f2c13759a79c68, 0x599ac905596923af, 0x59300d3d58b53561, 0x588439195882eb97, 0x5837c1c757f47932, 0x577a07b45775c23a, 0x57112a265704d5e6, 0x56e876fc568fac47, 0x567a7dd8567481f2, 0x565208e95624b64e, 0x55b8757a55b4daeb, 0x5531a70154cf83f8, 0x54c5975a5433496d, 0x5352272c52fefb1f, 0x523624c4522f3528, 0x5217721051e6e5b7, 0x519d7a1951809beb, 0x51227132512056b2, 0x5111a8a3511045f3, 0x50a9289a508266c8], fw [0x71ea6b9071c5d460, 0x719bea5f717cc27e, 0x714eef7471455f09, 0x7134e2b77103fbee, 0x6fe51b5d6fe1282a, 0x6f6aa07b6edaae6b, 0x6e5382f36d84a634, 0x6d7613a96d60ebc1, 0x6d3e402c6d2a19a0, 0x6cedcce36ce0be7b, 0x6ccff02e6c13a076, 0x6c0e50816bb33ed1, 0x6b8514ae6b1c6061, 0x6a936e4a6a1eee5c, 0x6930ed1c691214d9, 0x68ee42d168d96ff3, 0x68c684616873ce8d, 0x683e96a0680303af, 0x67b62624674d092a, 0x671d32196681f1b7, 0x665ec47366065cfa, 0x66064e6165e34f7a, 0x657f67a76579ff65, 0x6500398564e2dc10, 0x648dc25a642c07d5, 0x6408d06b63d2e293, 0x63a333c363926ce9, 0x638fd71762cc5a6c, 0x625b1b6e624e80f7, 0x61ae62896199a840, 0x609d49ce6097ed89, 0x60703f80603011d7], fw [0x80b3006980a8c5cc, 0x80a292a78099023c, 0x80579f2180142164, 0x80036fe57fee4769, 0x7fd71a5b7f9f1509, 0x7f9bb0af7f8c2422, 0x7f38be907e591f38, 0x7e51eb717de891f5, 0x7dbbb1ef7d552729, 0x7d2afa587cc36262, 0x7c5fd2947c5780a5, 0x7c2671837baa49bb, 0x7b61a4167b10afb6, 0x7aeda89f7ab505d6, 0x7a7003947a559830, 0x7a412c097a2388fe, 0x79ca698979203c3a, 0x78b9a947789dfe95, 0x781cfaa37814f43c, 0x78136a3877fe470d, 0x77d2071d776771ca, 0x77641942775de15f, 0x775233b9772ca97f, 0x771c7e4476de4b9d, 0x76b3268c76465c10, 0x7622b85f760333e6, 0x75fd9db37591c765, 0x754136247511f3e3, 0x745bd6da74505674, 0x74147118734475df, 0x7326d0e67310f0cc, 0x72b1fefb71f1ecfd], fw [0x9006a39c8ffa5006, 0x8f1c8f7d8efe7008, 0x8eb392c28e7e27c2, 0x8e2324958e230c35, 0x8e06145a8d7cef2c, 0x8d3c35288d227ca5, 0x8c99281c8c782ec7, 0x8c1705958b839c18, 0x8b06974a8ae48f17, 0x8ac8c8378a6bb50e, 0x8a6452e989b677de, 0x89aacc168994cf3c, 0x892c6f06889b106c, 0x8873df6d883556d6, 0x882bc66b87ea6350, 0x87e5879387845610, 0x87810b9887511204, 0x86d747df86cb82bf, 0x86bcd8ad86b45205, 0x863c865e860e555d, 0x858dbd3c856090ea, 0x8550324a850b3730, 0x84e56a9884a8380b, 0x84719286845dce36, 0x84501cb8843c2864, 0x8401144b83916d91, 0x835769f38343cc7e, 0x8330846e82e6797c, 0x82dbe4b8827d33ec, 0x8245596a820f3f61, 0x8202c7c381debae5, 0x81821ee48129320c], fw [0x9b91d9c79b7ad0ee, 0x9b547ce19b486095, 0x9afd254f9ad2929a, 0x9a5f63499a479c76, 0x9a37a9dc9a36040f, 0x9a03e8d699c08b9a, 0x99a5b12798dc2a0b, 0x98ce09a698b36c9f, 0x985000fd9833991d, 0x981880cd980cb675, 0x97eeb39f97ea5f97, 0x979967cb9770e9b3, 0x9733587796ab8faa, 0x963f0e29963273b2, 0x9606e21895e08fae, 0x95bc1e25953f7792, 0x952fde3f94fca5ea, 0x94cef95794c3ce98, 0x9478f96d9431da77, 0x942f1a2093fdc7c7, 0x93a9c9c493793d00, 0x935ed67e9346ae1c, 0x93242a319302d964, 0x92f538ea92e6de6d, 0x92cc0e4a92bf93f5, 0x9249ddc4923fb011, 0x91fffe7791f71718, 0x919b6d38918ad39c, 0x915a80ae914b6af7, 0x9127936b9120a870, 0x90df5b50909739f6, 0x906995bb9020d7b5], fw [0xaa0a9193a9f4199b, 0xa9e1a4b6a98b3fd2, 0xa9142ecda8e665d9, 0xa8d7a731a8932c01, 0xa84722e8a8298cca, 0xa826a79aa82512a8, 0xa8198656a8070fd2, 0xa7c14d2ca77383a6, 0xa702d958a6ffc965, 0xa6f8d00aa6bdfacd, 0xa6babbc0a65c65a1, 0xa60532e7a51314f9, 0xa50505b1a4fef5fa, 0xa4f333e9a492744d, 0xa48d9283a4838172, 0xa4424abaa415e016, 0xa399c529a3919933, 0xa382bd53a354f576, 0xa30d951da2e8ae66, 0xa2e4fb4da2c9346d, 0xa2a8645ba2228810, 0xa20a7119a1d736f1, 0xa16cff37a15a0664, 0xa153a1aaa1344fa4, 0xa0e1b379a0a57877, 0xa08e96c9a017d2da, 0x9fecb0919fe52af6, 0x9fd90df09f8177ce, 0x9f59bf6d9ecbeef5, 0x9eb20ab99e4ca072, 0x9e04f8069df3774e, 0x9c43b0b99bfde96e], fw [0xb761394bb75c58e9, 0xb7355b54b716a4bc, 0xb70b152eb6e93412, 0xb6d317f3b6294c25, 0xb611d76bb5e6ba7e, 0xb5d6c92db598721b, 0xb588f276b5383ac8, 0xb4edd449b466b82c, 0xb452992db35bf70e, 0xb3010a99b2efec51, 0xb261776eb23d11f3, 0xb23ae443b23a6378, 0xb20f3482b204550c, 0xb1abee95b17fe5a7, 0xb0f292d8b0a6f2fc, 0xb01b28e3affe913b, 0xaffc1762aff91baa, 0xafa5b260af99d401, 0xaf54115baf41e3b9, 0xaf4053c4af4010fa, 0xaef02987ae8a8821, 0xae7d1cc6ae0bd381, 0xad36a789acf38b1d, 0xaced497aac21e122, 0xac1645a1abe12028, 0xabdeca11abdd4b8c, 0xabcd0129abaa35fa, 0xab936c3fab7d2289, 0xab2b974fab177850, 0xab158182aaf5a520, 0xaabdcc26aaa82014, 0xaa95ea2daa911119], fw [0xc4536e6fc44ae459, 0xc3ea9657c3a82de4, 0xc37f10bbc361beea, 0xc353067ec3084884, 0xc2d9f688c2a53ceb, 0xc2818222c279d3a1, 0xc2602bfdc2353b3a, 0xc21f7332c1e179ab, 0xc162d7b5c141c7b1, 0xc05c2182c046360b, 0xc0349f4ac0193a80, 0xbfe626e3bfbe0e93, 0xbf7bd31bbf5d804c, 0xbf586d2dbf53827e, 0xbf4912a0bea7f773, 0xbe5cd1d7bd923613, 0xbd296978bc3a8033, 0xbc194991bbf97c5b, 0xbbe55d5cbbd4decd, 0xbbce708cbbce560b, 0xbb7d46a7bb758455, 0xbb68cf26bb0e0153, 0xbb044706bae70f72, 0xbabc558ebaaf757a, 0xba17007eb9fc49a2, 0xb9da3458b9469769, 0xb8dd3fb1b88f751d, 0xb86b5d7ab82b4a64, 0xb829f5bfb827b6d8, 0xb7d48015b7c5a8fe, 0xb7c09e07b78bdfd9, 0xb78273d3b766439a], fw [0xd08baac3d07886db, 0xcfd8df7ecfcf8c87, 0xcfc2fe02cfb4fce2, 0xcf7ca7bfcf75dc7f, 0xcf71eb70cf6cddb3, 0xcf6b7abccf1f8110, 0xcec4996fcea79359, 0xcde32acfcd889222, 0xccfb3923ccf1bfd5, 0xcca0da68cc975f5a, 0xcc81228fcc5b31fa, 0xcc57eacdcbe54301, 0xcbd9fdbccba5a921, 0xcb7d5a86cb4bfe68, 0xcaf3b58bca8f8265, 0xc9f324cfc9c05d28, 0xc9aa7bacc9a6826d, 0xc984a120c93d4ba9, 0xc9348d3dc90395fd, 0xc8f59be4c8b2ec12, 0xc8a29feec846af5d, 0xc8245322c80e7f5c, 0xc7e31850c7d8fa3a, 0xc7d8b68dc7bc9fc0, 0xc7b48aa7c78dbc7f, 0xc7791fbdc70e974a, 0xc7019045c6e745af, 0xc6b00105c631bcd6, 0xc61793b4c5db09d3, 0xc5d70618c5a28d2a, 0xc58d26cbc5679676, 0xc54e08e1c4f2ccfe], fw [0xdef9743ddeb612b2, 0xdeb3dd4ade582f09, 0xde55819ede282199, 0xddc1f85fdda0ee55, 0xdcf33934dcca5894, 0xdcc6e89bdca301c0, 0xdc9b72a2dc738e2d, 0xdc456308dc14d8d8, 0xdbeb028ddbd72d1f, 0xdbd4c5c2dbc3a704, 0xdb81c05fdb5b233a, 0xdb1e6539da5e8fb5, 0xda5adbc1da32ac8c, 0xda08cb31d9c6d3ac, 0xd91f9829d914005b, 0xd8fe1edfd8fcd64c, 0xd89190e1d8813d2d, 0xd87c432ed80659a1, 0xd7386167d6ffa1e2, 0xd6319fa2d6280fc9, 0xd620701bd5950b24, 0xd4e0c9fed43edc7b, 0xd3bfcb04d3656a89, 0xd35284f2d34f2dbe, 0xd34bee46d33f58c2, 0xd312f9e1d30a422b, 0xd2f16ad0d2dec297, 0xd2afe1b0d299a4e5, 0xd21a5662d1fcb5d8, 0xd14920abd146ed37, 0xd0fa0106d0e191ea, 0xd0901674d08e6857], fw [0xea6e6d43ea65674c, 0xea2f9cb9ea01f29e, 0xe9bb9dade9b8e46a, 0xe9b67c35e9864fbf, 0xe95f75ede94c69c5, 0xe8d32662e8c4126f, 0xe8af705ae88c16f9, 0xe881b0e0e7e7e4d7, 0xe667afaee638cc4e, 0xe61ed6fee5f2566b, 0xe5a5711ae5a08de7, 0xe55057e2e53ccd92, 0xe4f62cc8e48ae5b7, 0xe440a3efe43c7fbe, 0xe42c7d26e40af34e, 0xe3d82737e3a06214, 0xe39f58aae39493c8, 0xe37dc6bce36789f1, 0xe35ef656e333e76f, 0xe2dc2903e24fcb8e, 0xe2292e69e2032715, 0xe1ef1718e19a42b5, 0xe173a590e160ce28, 0xe10600c6e100b7bb, 0xe0eb34e8e0de6907, 0xe0dc5098e0a6c48a, 0xe090e30ee0700b38, 0xe0551d0ce04b2ee2, 0xe00eeb92dffa385c, 0xdfceb1f5dfab017c, 0xdf8e28b5df6e2a89, 0xdf323356df244b3c], fw [0xf7b9774af6ec3b3f, 0xf6e3e137f69f4f83, 0xf66a5442f6664056, 0xf65dc65cf6536b02, 0xf60ab29ef5bb52e1, 0xf59de229f564b4f1, 0xf51b528ff50e88fb, 0xf4c754d1f49bded8, 0xf44a2c02f3e7f0d8, 0xf3bbb807f3a2014e, 0xf3694dfdf3582201, 0xf3501cfbf33c5fe8, 0xf2f75d07f2f40547, 0xf2ab5c83f2878aa2, 0xf27a19c3f26827c1, 0xf2418a9cf1725a57, 0xf1230218f11913ee, 0xf0b8b781f005ff8b, 0xefdd6f16efc95017, 0xefa7625aef9180de, 0xef855fd3ef7d7b89, 0xeec7f2b0eead43ab, 0xeea6db2dee8a0b7e, 0xee77ee6fee5c7aea, 0xee287bffeda95b92, 0xed95775aed7bc4cc, 0xed35badded25f048, 0xec803204ec560de3, 0xec41bccdec370765, 0xebc14b7feb6fd294, 0xeb3c19ddead56392, 0xeab70aaeeaaec66d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb7fe96, 0xff95d7bcff25ae06, 0xfed90306fe5f7667, 0xfd69d4e1fd4e1710, 0xfd24f0b8fd04ec71, 0xfcd98e9ffcd6f994, 0xfc74b607fc7055de, 0xfc5e7ac3fc506e04, 0xfc0efbadfbbcecf5, 0xfb2f532ffb1f53bf, 0xfadc9539fab5fc07, 0xfa86c976fa262d30, 0xfa1a4ed1fa193986, 0xfa00732ef9a4bc08, 0xf97be838f970a457, 0xf95b4abaf8eba11e, 0xf803138df7eeca6b]]
def HTl8 : List ℕ := [fw [0xf50e88fbf26827c1, 0xf2418a9cf11913ee, 0xe3d82737e37dc6bc, 0xe36789f1e0a6c48a, 0xe090e30edc738e2d, 0xd6ffa1e2cf75dc7f, 0xc8f59be4c7d8fa3a, 0xc3084884c279d3a1, 0xbfbe0e93bf586d2d, 0xbbf97c5bbbe55d5c, 0xb78bdfd9b6d317f3, 0xb23ae443b0a6f2fc, 0xaf99d401ac1645a1, 0xabaa35faab158182, 0xa8e665d9a8070fd2, 0x9f8177ce9ecbeef5, 0x98b36c9f979967cb, 0x94cef95793a9c9c4, 0x91f717189006a39c, 0x8c782ec7883556d6, 0x882bc66b87ea6350, 0x86cb82bf8202c7c3, 0x6d7613a9624e80f7, 0x5db77a7d58b53561, 0x4f4c91b34bf327a0, 0x46d1131b4671a575, 0x382fadbb350a5016, 0x33393f5e2acf7e0a, 0x274befaa260ece7c, 0x2320e32b186e64b4, 0x174b7cb10ace583f, 0xa3e8968066bc73a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff95d7bc, 0xfd4e1710fa86c976, 0xfa1a4ed1f60ab29e]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 10
  | 6 => 27
  | 7 => 18
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0xc0dbba52
  | 4 => 0x7a2c215
  | 5 => fw [0xf9b12184e03c764b, 0xc235a6089f2bc5a3, 0x7df850815dd61e8f, 0x478cbbb22fdcc76e, 0x17cb157600e4ae14]
  | 6 => fw [0xfad7178f, 0xf2a9c7bbe9b67c35, 0xe20539bcd873bac6, 0xce40ce87c60cd1d2, 0xbc7f0327b41a55b3, 0xaa95ea2da0c3b6d4, 0x97b1622f8e3f2be1, 0x82f2e7ab78dce70a, 0x6e0d8e48640c00a9, 0x597052af4dedb5f5, 0x447d2eb139c3963d, 0x2fe3ba2e25d4455f, 0x1cb737ab13cedc4e, 0x9f4fd90003433b3]
  | 7 => fw [0xf7eeca6beaaec66d, 0xdf244b3cd08e6857, 0xc4f2ccfeb766439a, 0xaa9111199bfde96e, 0x9020d7b58129320c, 0x71f1ecfd603011d7, 0x508266c83ffb2af4, 0x3199c36123952d7f, 0x118ba4870065154f]
  | 8 => 0xf60ab29e066bc73a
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
def PTl3 : List ℕ := [0x9321]
def PTl4 : List ℕ := [fw [0x74240023, 0x420500e422400dc2, 0x3015531200df250, 0x2215009b21501, 0x8224001802300057, 0x225015923000d022, 0x1001a22300352130, 0x1a220500ba32100f, 0x721300d021400322, 0x5200cb21200c0231, 0xa022500ac21400, 0x7f22400313200010, 0x225001a225003121, 0x4007e33100212340, 0x7132000d120501f, 0x921400c5240022d3, 0x20098241008b240]]
def PTl5 : List ℕ := [fw [0x9f310025820300, 0x802300098000001f, 0x210045221300b621, 0x604a6223005a2040, 0x46205031aa12011, 0xc225001720601162, 0x1601f3a030031221, 0x34f240004e23001, 0x69232047a2130411, 0x245036322000fe21, 0x602e734202f82140, 0xd2a3104da215002, 0xa20304a6225046b2, 0x24062331000c3a42, 0x2620400e121504, 0x5b234030d20301ff, 0x21500d423604f120, 0x50033000030d2040, 0x3da214034e21403d, 0x6213031e30204a62, 0x2402be22400b6236, 0x46b225049421202, 0x422500ab2210044, 0x205048c23402a123, 0x200a922600a82150, 0x1f3620045b235039, 0xca0201d634002362, 0x401c52050481215], fw [0x1cf22600c024100, 0xbf22100372060154, 0x21505bf21200fc22, 0x5016820603362140, 0x7e20505ad22505a, 0xe3410026206055e2, 0x1300daa0401af216, 0xdb20302e622000, 0xb0216006924300c1, 0xa2300d7a13000022, 0x5321600da6230, 0xbd204055d215013, 0x72060078231018a2, 0x3204442130000232, 0x98a02017c23501, 0x1162001792210052, 0x23001f3a0400da00, 0xb922001662260, 0xd20000122216000, 0x323200c300000952, 0x402d1224029d216, 0x15823200b922500, 0xf021303412030334, 0x205014c236015421, 0x4033621505002340, 0x4c0235000821000d, 0x7a530053215024c2, 0x150192212005c205], fw [0x63d21505fc21201, 0xc122500082320209, 0x332018d221028223, 0x1004b20502452250, 0x24421602cf240021, 0x8a54065721502362, 0x16010f215001f232, 0x3aa321022f23601, 0xd421401e5a14027e, 0x2400225225060421, 0x40095206025a2310, 0x5ce203008521404d, 0xd22000392310033a, 0x4301d63210217236, 0x80201015221501, 0xd22260010231020b, 0x21603a423001e5a5, 0x3060d23402592500, 0x37032100b6223002, 0x5232052620603672, 0x14001223200bd205, 0xa9232005a20602, 0x20325020930105ec, 0x341024c223012b22, 0x1004b20200022310, 0xb021401e3216002, 0x25005b423202773, 0x4300ce2310115623], fw [0xf213006d23500, 0x4021500642250185, 0x2140002214006022, 0x300532140111a430, 0x61e2140028224058, 0x2221019121500122, 0x250040214003f232, 0x20221601f021300, 0xdf224003720501d4, 0x216009e231003421, 0x4000722600312150, 0x2620500d2a54016, 0x6232004122101752, 0x1500ca23200c1a54, 0xd2b41001921400, 0xd263000d2b210153, 0x2320385a02020122, 0x4000d21300022150, 0x49e21202b9231008, 0x521500da624009ba, 0x2100d7b0100c0330, 0x271221005f20501, 0x1562000b2230010b, 0x202030b220041923, 0x1000322100e22260, 0xac3210033730058, 0x5216047421300442, 0x1301a02150227240], fw [0x9d214011f22501, 0x4a22400dc21200a5, 0x21002a622300d421, 0x50103214024a2320, 0xb820401f3623029, 0x8206012630300a52, 0x13017623000dc214, 0x4cc33206a124001, 0x42310228232006d, 0x223027a22600ca22, 0x600e222500f63040, 0xd7a51028c20500e, 0x322100c3a1501912, 0x16007522500b2234, 0x42210043122100, 0xae21200d2610006a, 0x23200a5215000b21, 0x3020624300902030, 0xce21504ca214015, 0x4216008c21500d7b, 0x30047214007d232, 0x46206007522300, 0xa521400022100084, 0x2140062232006121, 0x30092231008f2350, 0x61b2400089212002, 0x8223023a20500472, 0x15007621300dc242], fw [0x38c216003a20501, 0xee22601e72230015, 0x22301d9232008521, 0x13321401652210, 0x1ba2140127214020, 0x320401b2213017e2, 0x1501f3b1300b1321, 0x36721501a422301, 0xcf21400902100433, 0x236005124101e5b0, 0x300c022101622340, 0x268215007b212012, 0xf2320189226039f2, 0x3031f21300e4214, 0x376235017e21601, 0x1a203008c221013a, 0x2160195234001e33, 0x201bf23200f82060, 0x1622350115b14012, 0xa21302a823104692, 0x4003a62030469250, 0xb6215034423603, 0x4323500372040170, 0x223016f223014221, 0x300e623201652150, 0x1032120090213028, 0x62320259240007b2, 0x1301852230147216], fw [0x4f9206019121303, 0x26331037c2310122, 0x215024c216016f22, 0x32332002a2400, 0x60d250056423601f, 0xf232007d23005f02, 0x5000eb23200ff232, 0x50214008521601, 0xa422000dab1002a3, 0x2140571250027a22, 0x5008523201c52210, 0x111a41013720405b, 0x225000552510218b, 0x401ff21605aa250, 0x25b22500c423203, 0xa1231004b2060247, 0x232007722000d2a5, 0x103d5223004c2120, 0x147215050c203018, 0xd330002525101c52, 0x601e5b0502ab252, 0x7f212005f22003, 0xef215021721501e7, 0x2250214212023123, 0x4013a21302272310, 0xbe2340257213021, 0x8a41018e21600b13, 0x42022821400af332], fw [0x1e5a13004b20401, 0x6621501442160338, 0x21403acb13009ba0, 0x3033222300842320, 0x2652210355245013, 0xa21403b52140115b, 0x52029d21500b9224, 0x2fc223031522401, 0xf21601ff2140218, 0xb0102a2234001532, 0x1035622101912140, 0x23222500d421202c, 0x722300dab5200b13, 0x3100b922600de216, 0x26e332031522504, 0x45230068a25002e4, 0xb210421213025132, 0x3b5213007e2040, 0xbd2060318205015, 0x221404bd20601342, 0x404ce215010a212, 0x2b0214014721301, 0x43214013a2150033, 0xa520283215012321, 0x5005321302fc2350, 0x2b21502ba34100e, 0x724300f223206302, 0x500202213007e206], fw [0x6622602ca24005, 0x3c203020b205021e, 0x230026c203018f20, 0x501b024003362130, 0x6a230000821203a, 0xcb14020422603be2, 0x1302e4a5100a2242, 0x3f3251018333000, 0x35215003223503ab, 0x234002f22103a223, 0x1059922301be2300, 0x242360232223020, 0xa352009ba04000f2, 0x120004203004d332, 0x3be215057e22103, 0xe921401c520302a6, 0x213028524100b023, 0x20380215016c2210, 0x3ae24203ab235046, 0xc206021021400b02, 0x1502032060202215, 0x39a24100ac23202, 0xc921303c721201d7, 0x350029723203be21, 0x401ac32003552410, 0x3e232012d204002, 0xe240002b21600f82, 0x5029a2140134203], fw [0x1c4205061321301, 0x15b10046e2120551, 0x250003a206039121, 0x6001720401f3b520, 0x5a6302001420603f, 0x5234007021605e92, 0x3102022140384214]]
def PTl6 : List ℕ := [fw [0x1bf224003a21602, 0x5520400230000022, 0x147312003ea1, 0x301c93070244b610, 0x8534002c4a52003, 0x6a5201b621302c92, 0x450035a530383204, 0x2c3204034031200, 0x1a000011f20702ee, 0x2160056312030035, 0x26322101aa3400, 0x23bb6202e7245003, 0x120403f03300036a, 0x5102b9223000b350, 0x2e3245002d20502, 0x9e21303a53500010, 0x5f204002ea1, 0x3021820502c1b610, 0x12d21401b6620000, 0xd000008da3003b42, 0x170190207015fa02, 0x41a2301c220600, 0x23a530022a42005c, 0x21601cca4002a823, 0x402a6245003ea600, 0x41a3101a9331007, 0x13120129217003ea, 0x1502e020500e5232], fw [0xcab600226b4102, 0x53204008320603ae, 0x24000be321033531, 0x2007da1502283210, 0x3f3020070227028, 0xc20601ad220007da, 0x5300410000190205, 0xc4204011b31202, 0x5620703b7a650012, 0x20503a3240033d24, 0x502c0360003e0000, 0x36923203bb20403b, 0x423200cd24002152, 0x6008da1202a0232, 0x15a343003600000, 0x22650003500000a5, 0x623026bb61027420, 0x4011c615008e2150, 0x1420402e724100b, 0x620600dba1603702, 0x5012022102e3241, 0x802170299b0202, 0xe1234009030201b6, 0xb4203eb330008320, 0x7011d330007da140, 0x2ccb02002e000003, 0x6b6102f76210041a, 0x2101292140442605], fw [0x88207032d24302, 0x44b4103292320389, 0xb02022161200c122, 0x702ce330007da130, 0x34d22601f333002e, 0xe206011124004202, 0x400bc2170370235, 0x2d207026720501, 0x34207001b24102c3, 0x205007a205016f21, 0x40279a5200d02070, 0x87207035060500b, 0x121600142050132b, 0x6104542300084227, 0x36423400e233203, 0x63a0300592120035, 0x20500aa21700d020, 0x5033c22103512050, 0x1342060057000008, 0xda1300dba1201022, 0x402e020400b9603, 0xa3226007933001, 0xc930400a5a530148, 0x204028d204019620, 0x5002b2060089a140, 0x32e215030a245035, 0x12340089a4302ee2, 0x2101a1224022e303], fw [0x35f245027820401, 0x77615010c6240079, 0x3200014207010e32, 0x1011c712002b2030, 0x1aca6101a9341034, 0xf20400c8a43008e2, 0x16023ba4200de216, 0x448270040931200, 0xc8a3200b96020397, 0x23403c922100af35, 0x3220304042620, 0x2121602eb312034, 0x9207005b2050057a, 0x230299a520096a53, 0x2f6245032a22102, 0x9e20700d9a4100d8, 0x313036c235036b23, 0x5009232100d72160, 0xb9a3200dd21200d, 0x7a54000730402772, 0x40003a217035d204, 0x37520502ea20703, 0xb820502c162103fd, 0x37000cb2170089a1, 0x3001f212027a2030, 0x32e2140226a41035, 0xf24603f922100853, 0x30005720400a5a54], fw [0x11421603ab24601, 0x13a2101b6a6200d7, 0xa53010ca05033723, 0x102e82040226b510, 0x523400105306007, 0x93120023a4100d02, 0x60006216004f301, 0x3a3234026ba4103, 0x530300c8a42010c, 0xa54015fa30008635, 0x22721024f2050, 0x1c4a2100f531202b, 0xf204003121301dfa, 0x1500ab321001a621, 0x81215040320600, 0x8c33000182420096, 0xfc313042d26, 0x1aa32101833320, 0x277a61036c234036, 0xb234018062100fa2, 0x16013223000f7a14, 0x34a221005122101, 0xc0205041c24000d9, 0xa43000e25000dba4, 0x20146221018c2060, 0x3330100b9a60013, 0xf20403ca20400ef2, 0x16002f3500244a41], fw [0x13d2160140a6400, 0xe204005424001a7, 0x2050010a6502c320, 0x600db00003ab2450, 0x74301008822103a, 0xa24501152060226a, 0x6100f7a13027e321, 0x29a330011aa2103, 0xda235011ca4300c1, 0x21000a4340003a21, 0x40244b5101022210, 0x17ea05001b32003a, 0x3232035d21402632, 0x603853300242203, 0x2b8204010a33000, 0xca00000fb31200c8, 0x8b321005b24, 0x3c024600d42120, 0x19b32100af34001b, 0x4a0600c121503492, 0x1400e330300de203, 0x3eb340022610100, 0x20204034d2050105, 0x305007732101c632, 0x100b9000043aa160, 0xd9a400392a13037, 0x62210057a04011aa, 0x2302ea20503a7340], fw [0x13e2170431f0100, 0xa2205010b20400ca, 0xa610168a1300fe20, 0x601b6a420035a210, 0x165227029e21203f, 0x136003992040166a, 0x3103b5a420104303, 0x250204015e23100, 0x7233000ab2410113, 0x621030b2040140a6, 0x503392040140a530, 0x244a6100caa23000, 0x5342022c31303da2, 0x34002ea2501d0332, 0x29232024f20404, 0x1230400f700001c1, 0x20500d7a030113a2, 0x303fe23500122060, 0xa5605006b260001, 0x524000572060132a, 0x32000da06011d312, 0x279b52002021301, 0xca53014921601e1, 0x32103c024503f9a0, 0x600de206000c2030, 0xb92020144237014, 0x3227024410103ef2, 0x4502e72040454250], fw [0x42023403a536002, 0xae204002a3210206, 0xa030024204012921, 0x500b8230019d2040, 0x22e31202d1206018, 0x8a01010c20504172, 0x1502af20303f2a12, 0x1a6312008121700, 0x57a6500613400168, 0xa14034f2030311b0, 0x30166a3200702260, 0xf7a03017e216014, 0xa630259204003b2, 0x4005123103bb206, 0x4b212013262002, 0x79a3201b9313004a, 0x22102ed330021520, 0x50177a4304075040, 0x407e31007321002a, 0x9241038220400062, 0x3203fe234001f332, 0x1a2a50031320501, 0x1300001372070041, 0xa5403c120400fe20, 0x4008226001c93210, 0x1333600407f51029, 0x9b52021e203009a2, 0x16016f2270051204], fw [0x442604002b20501, 0xa2a540036b0200a6, 0x2260183315014a21, 0x5002420700153010, 0x29d20400aa20701b, 0x4a43002821200812, 0x3202562040021215, 0x34d204001d30201, 0xaca5300416210082, 0x2120420207028f25, 0x17ea0402c23300, 0x5213000423500e, 0x8204002f340032b2, 0x1301a52160000216, 0x39213021132100, 0xd7616002f36001d7, 0x212027a250038d20, 0x601a221601a2a530, 0x188a3201cf321017, 0xf20503c926000df2, 0x4018c2040057a06, 0x15fa32008c30200, 0x87206000a213027b, 0x2040008214042923, 0x4008422602663500, 0x17ea5302c461300c, 0x1232008b3400035a, 0x6018f2270301214], fw [0x3d21501c471300, 0x1c21201c7a4201c3, 0xa51022a232007024, 0x300e521000342150, 0x72340017770201c, 0x3a13041f26001b4a, 0x202c3207023a224, 0x1c9306004c23400, 0xce2060030213015d, 0x3020060321021520, 0x4000da0401cca130, 0xc23300045234034, 0x9205007a21203613, 0x30028f2040322221, 0x6222100e524100, 0x25215000521401c5, 0x23201c7a5301ac71, 0x300053120096a260, 0x2ea0301aca54007, 0x424000a720401886, 0x30000021501c4a43, 0x1c3a54004920501, 0xaca410020235009a, 0x217016f215018862, 0x1c21300732140, 0x8da54033e225025, 0x2060109210000f2, 0x2001932170391270], fw [0x41221007723500, 0xb82500330330010e, 0x320006023501c7a5, 0x20020207005f2140, 0x3d2140002234008, 0x7205006135001912, 0x401c4a410206a41, 0x1c3a53008422403, 0xc12070156a3000d9, 0xa650034213008b24, 0x100d7a1600d02040, 0x392b020024205002, 0x123201f2204015a2, 0x14006b234007a202, 0x6c340008423100, 0x51216012923201e5, 0x2230368a03002ea2, 0x1022c31200302140, 0x1b231013a20501e, 0xe206003c31300cb2, 0x32004a21501b4a42, 0x29e2040363b5101, 0x3a207001ab010252, 0x214005d21501cca1, 0x400e331201aca510, 0x18f214027763001c, 0x9305005b22101c7a, 0x5402d2214003e215], fw [0x23820603c120500, 0x692140256206016f, 0x232003023401bd22, 0x40057a050220a140, 0xe2240005c206023, 0x9a1303f13700220a, 0x43000da0501b4a03, 0xd606023a22501, 0xa822500713200217, 0xa150060234005f21, 0x3035c36000792150, 0xa62250217a5300d, 0x923001c700001032, 0x3100a220601b2214, 0x1a7204014420400, 0x762320112302001e, 0x203007323203f434, 0x34920400f7a650, 0x3eb37001dc20300a, 0xa21200a624300f33, 0x4000702130013214, 0x171312044f20402, 0xee205004a2140030, 0x2100060340004921, 0x20148207007b2320, 0x38f2060036b04016, 0x6a300016321016e2, 0x120217a140251321], fw [0x22a215005c20302, 0x1762102be203004c, 0x3210013210008320, 0x4024da250229a120, 0x10ca060456203016, 0x4330024da5301ca2, 0x2403e5320018f232, 0x226a1300f634300, 0xb822003e936000c9, 0x3040240a430220a1, 0x301d02060240a320, 0x366130130216003, 0x73200239a140217a, 0x1300bd23500df231, 0x259217007921403, 0x82205017e61603ce, 0x205017e221000230, 0x200ab34000b22130, 0x13e216024b22600a, 0xc23400ab2160206a, 0x4302522150148205, 0x11aa54024723200, 0x3d31204202050070, 0x21501202400177a4, 0x2001320400ce2120, 0x5b20600b6207022, 0x9a1300a3235005d2, 0x32014a2170229a32], fw [0x284a54004920201, 0x68a6502ee2070166, 0xa540284a4100a560, 0x4010223100713300, 0x25ba63013530400a, 0x5b14000a303015fa, 0x5400b522300dd215, 0x298a4300fd20500, 0xb321301c1204010e, 0x33001b4a04023a22, 0x6024da230035a040, 0x13a204012b342013, 0xc33000fb32500c31, 0x10049204006f234, 0xf5324004320600, 0x302320240a42029e, 0x20602c0330006922, 0x4005760600d12100, 0x1792050274206006, 0x8212001b22103743, 0x4103e236001ac621, 0xb734000c422101, 0xa261600d7a5002ff, 0x3120051205000321, 0x14a23203303500, 0x7b2140012204025, 0xba65025ba5300b52, 0x2400b32140362350], fw [0x42b240028a20700, 0x23a6002b7a42015f, 0x63000c9306008636, 0x3ca205010d2150, 0x284a510188a54002, 0x420602d3a1303303, 0x4001ee221013e232, 0x3c120602c922601, 0x44212025b2140161, 0x26000dd213012922, 0x10321601b22170, 0x188b42004d303040, 0xdb020226a0301b82, 0x40017ea1603ce204, 0x188b6200d821402, 0x98a4100b9203011d, 0x32402a620501c020, 0x6013420501f72120, 0x8b21502b7a53002, 0x20500cf21303003, 0x4001f22310377340, 0x193216021322400, 0x2d3320240a04025b, 0xa14002d30102a420, 0x4025322103512210, 0x252216015f23000e, 0x8212004521003a02, 0x501822030106234], fw [0x8362027620501, 0xa7207012e213012c, 0x215008121603f133, 0x1b332010d2140, 0x2a92050127260029, 0x7205012723500173, 0x32009732102f2216, 0x35a03002c20303, 0xd2a0302dfa04002f, 0x330004420502ea20, 0x4012c205006f3210, 0x15fa31031162103a, 0x534001a2a1600a33, 0x21010620600bd224, 0xbb21302e020701, 0xce340015a213001e, 0x231024f206027b20, 0x600b324302cca230, 0x17d204037020600b, 0x2140278205010ca, 0x20171330006f232, 0xe030100a921302, 0xbca41012e212011c, 0x70200fe205018424, 0x10000332012e2040, 0x22a21701bd227006, 0x821002b7a5400662, 0x3200576050006215], fw [0x336214019323204, 0x2f30401777120158, 0x2240311a43008820, 0x4003920401902120, 0xf532001d7202017, 0x2215003120600152, 0x3000f240012c214, 0x9301000a33201, 0x27234005833001a7, 0x206000231202fea4, 0x101c4a65000c2070, 0x2fea1301aa33002b, 0xe20500e8205014b2, 0x620240a060279a03, 0x2d3a1200e121201, 0x5d33001462620259, 0x2030086340000f23, 0x1000233001232060, 0x2cca530030224029, 0xd2050311a51015b2, 0x14015a246025b615, 0x25620501fb24200, 0xfc21000e1202027a, 0x20400a2207015223, 0x4045320700432050, 0x383250038534000d, 0x3214029333001b22, 0x320036b01011b303], fw [0x70221017f21201, 0xbc32100f5330029e, 0x20501db20400c420, 0x50311a5301152050, 0x34f20501d6224019, 0x6212015822303afb, 0x200bb20300fd203, 0xd221002bd20401, 0x50212024db6101e6, 0x34303f1350021b34, 0x3120701a12250, 0x1722160020203011, 0xf204022a21402d3a, 0x202fea4300c8a60, 0x1310018533000, 0x9a21401e4213028b, 0x207016c262011c61, 0x604293400414a030, 0x1a121300dba13034, 0x2a06042020601822, 0x1300853100181223, 0x190204000621403, 0x7c304004f221028c, 0x2050161235019921, 0x201b526000312020, 0x23634001a3321017, 0x9221004620303b82, 0x60311a54000f230], fw [0x9433001fd22401, 0x88b61005835000ca, 0x7020221a5400a220, 0x40277a4000882050, 0x19b2160322205007, 0x934203e233000452, 0x2001123120081214, 0x2e0206008720300, 0x2921000a72050084, 0x2250168a40023d20, 0x500ba302002b2070, 0x24e22702ec205007, 0x7214017221402e82, 0x50096a210219232, 0x382207027764001, 0x8c205018c20701a2, 0xa400202343017132, 0x2121700583700, 0x200343005f20301d, 0x520402052310206a, 0x6500bc34201acb01, 0x1210011520400, 0x6f2240282204006b, 0x2210345a54036921, 0x702ab207041c2120, 0x345a430113a03019, 0xd21502a920701612, 0x340035605019b304], fw [0x2d4204003c21002, 0xfd217013a2060031, 0x20301be2320096b6, 0x100253400244a540, 0x1642140382206003, 0x313013535001ba2, 0x14024db02000b340, 0x1b8234019d21400, 0x202060132a3001d5, 0x2120240a65012e20, 0x202ad23201b66230, 0xa622103a7330030, 0xc2120327240015a2, 0x350159232034d207, 0x2b204038961200, 0x9135203473300316, 0x20401f220601c120, 0x60057a0302762070, 0x9a2150386a30005, 0x1206000b321022b3, 0x43028c2070021214, 0x14e2320035a0103, 0x3621500e0250006f, 0x231010ca040345a5, 0x303bb20700422040, 0x1a523202d9207009, 0x43500240a0200a72, 0x301422130226a54], fw [0x209325004b20701, 0xe12340368b5101bb, 0x21401ba213012025, 0x7022002da3400, 0x1b8231005836003c, 0x260302ab20501f92, 0x1201de2140000232, 0x86330026ea5400, 0xaf33001b7213019d, 0x210026ba54023e20, 0x401fe324019b3060, 0x3210058340004, 0x533100c420200576, 0x40061330003b203, 0x8e217025020703, 0x4c240032a20501f4, 0x3230284621000da0, 0x2015b20501822040, 0xf2210020202007, 0x22501ca21400512, 0x702c86160000343, 0x902130010a0300, 0x443010407f0101c5, 0x21603eb3500277a0, 0x101a62340036a620, 0x23d20400b9a03004, 0x4206005d217008e2, 0x32001aa61028b204], fw [0x1823003c820700, 0x3734301b6710033a, 0x370024f231017920, 0x400c1217036e2030, 0x1e621503c260401e, 0x424500d4213000c2, 0x4005535001e1232, 0x1c0204018862102, 0x3d20601de2130214, 0x207012b312011f20, 0x6010530702dfa410, 0x1ff2140066313003, 0x1205036c612039b2, 0x15000a312001b232, 0x132a3101f522302, 0xd02070036a410017, 0x232010ca03005033, 0xdc33003a62070, 0x13021401ca213005, 0x312007d62101c82, 0x3203773500191214, 0x1ec214008720403, 0x87312017f20400e9, 0x231001b343034920, 0x6005d21403003300, 0x13420401c1207001, 0x734301e621600d62, 0x2101e424603a5370], fw [0x2bd205002021200, 0x1825200212100250, 0x20503f5a1302d121, 0x20094360034a2060, 0x12207019d205025, 0x6235003e62102513, 0x5000503200370223, 0x348206025123402, 0x4e214004830102c8, 0xa16024c350004e32, 0x100a433002216300, 0x2c4a54010223002c, 0x1a54009230403932, 0x402ac24000a5b62, 0x3434302bca6502, 0xfd214012020201de, 0x210023e215037020, 0x7012536002c1b420, 0x37232003a215007, 0xe32100a5625000da, 0x301b622301ce330, 0x2c1b6203bb20502, 0xdfb3101f0213032a, 0x206037620502d521, 0x702ec20700fe2070, 0x2e8207021523201e, 0xc21303d020701f52, 0x402a420501eb213], fw [0x342a41026323500, 0x3a2320241204014a, 0x2140376206018e21, 0x403eb36003be2030, 0x1b325005120302a, 0x62210386a40025f2, 0x240363a04027e350, 0x213210006734002, 0x5c223027e2340161, 0x2210218206010c60, 0x5001732002592460, 0x3e6150284b0100a, 0xc332022f21400312, 0x1202ee23101b6720, 0xc1216006733002, 0x4e215037020401e2, 0x243024d22502e822, 0x10226a51025b6160, 0x148206026c235025, 0x6221022621300d96, 0x30005334300dd320, 0x10333001cf33002, 0xe722102dfa650001, 0x20303a0204028723, 0x2013021504432310, 0x5533003a533000b, 0x6205010530403162, 0x701422030000325], fw [0x112303028522400, 0x23a51026323402d4, 0x212010c625025f22, 0x30054250013f2210, 0xb3212005d210004, 0x3207017223202592, 0x45001aa54029b350, 0x1fa312001821601, 0xc020700b620400c1, 0x214028123201b661, 0x3029a2240342b310, 0x142060253234001, 0xb12015a225020b2, 0x130279a62024e213, 0x6f320024f20700, 0xa3020244a510097, 0x3040394226020421, 0x3013121200432040, 0x10a420274245024, 0xb32103b820701f33, 0x1201b6221017c260, 0x26720401fa23402, 0xc4740000c20502ae, 0x231030b221026721, 0x2028223500042160, 0x1f220702f823102b, 0xe204000221600a56, 0x2000012130051202], fw [0x285223018e21502, 0x3c21401c8214008e, 0x214038136002f523, 0x2006a360003ea140, 0x382170115207017, 0x76030023a54005a3, 0x30022a4302a8235, 0x1b6b62003424600, 0xd9a3000003260023, 0xa430022a3202ef22, 0x1003221302c42230, 0x10b206031d226036, 0x4304027d23400312, 0x37001aa51027d330, 0x1bd210017ea0300, 0x1aa13008c31203b8, 0x2040274241000621, 0x7023d20702ea2060, 0xa5624026ba51024, 0x42100215207008a3, 0x21002c21302b1234, 0x11f205002ea1400, 0xca7120010a43006f, 0x331028c204013533, 0x218207010cb620, 0x279b62027132101d, 0xfa160218204036d2, 0x14000da4203f1340], fw [0xc20600, 0x3672301e52100226, 0xb61003ea53001aa5, 0x301f52210036a540, 0x1b6a52038a304034, 0xd20602ea21501a12, 0x2600e43040036a42, 0x17321019020602, 0xdfa03006f33002be, 0x2150296340004c22, 0x6012c204004b2170, 0x35ba65028e234036, 0x8a04008320500a62, 0x2002da33001fa232, 0x25831202b922402, 0x8b23401f2205028a, 0x2130314740004421, 0x70196204013e2140, 0xd20602ee204012, 0xd2170035a0500ad2, 0x1000af370015d312]]
def PTl7 : List ℕ := [fw [0x4a42003120600, 0x7a530036a260004, 0xb40002aa060014b7, 0x2a6070003a630, 0x62260003305000, 0x6a53003fb200038b, 0x600036b700005a24, 0x31100003c20500, 0x29b210043b600003, 0x71600020000044a0, 0x60013a4000301000, 0x1000000ba50000, 0xa705002a206000b3, 0x210035a05000db70, 0x4a41003db6000, 0x4a12001f1000003, 0xa6500342060004a2, 0x16a610003a530, 0x14721003, 0x5706002a60400187, 0x50033a70000f321, 0x157030036b4000, 0x233210003715003a, 0xe030002a42000176, 0x1a520006a700, 0xaa040004a43000, 0xda6000356070014a, 0x610012a600003a64], fw [0x8a52000500000, 0x3c2060009a02003b, 0xa030006b70000ba5, 0x100231000021e600, 0x186050007a52002, 0x9b300018a03002b1, 0x6a51000aa54, 0x56240029b6000, 0x3fb5000006040022, 0xf4000121000009a4, 0x30019604003fa300, 0x5a230006a50001, 0x2b600008a540008a, 0x42003fa60001fe60, 0x13b40000400000, 0x35a06001cb60003a, 0xf5300030000007a5, 0x4002a1000021b610, 0x7a420007a60000, 0x67130006a54000ba, 0x70001b7060006a41, 0x3af02000361600, 0x3b710022e500029, 0xb700008a530043b5, 0x37210013b500, 0x56100005a13001, 0xb721000a7030029b, 0x4000192030007b30], fw [0x10104000361300, 0x5a700029a71003f, 0xb40000ba53000d32, 0x1003a500000da700, 0x12705000d610002, 0xba70000ca4300211, 0x14a600044604, 0x24100001860300, 0x33a210005a03003a, 0xe65000fb700016a3, 0x3a4010007b500, 0xaa53003ab02003, 0xfa200021e500016b, 0x700012a700004b50, 0x9a420018a7000, 0x19a700007100000a, 0x604003ca070003b2, 0x1001c6020020e600, 0xa2070023704003, 0xa505002db30003ae, 0x4000ba54000ba43, 0x70000034a0600, 0x3f3200003a71003a, 0xe640006000003520, 0x4003af150005b610, 0x3c1000018100000, 0xaa130032706001ab, 0x500031a060032607], fw [0x2da40003bb6000, 0x2db70000da23000f, 0xa540006b21000ca4, 0x1001ca5000312050, 0x2a65000fa41000, 0x4b20001b60400297, 0x210001a160010103, 0x5a60002a60600, 0xbb210013a60000e, 0xa04001d7100042b6, 0x30b5000356060, 0xea420016640000, 0xfa400000a6200297, 0x300043b40000fb03, 0x1b7050013b6000, 0xfa53000b0000035, 0x221003fb30002933, 0xda2400242050, 0x57130023703000, 0xda430037605000ca, 0x21003c6040024704, 0xea030009b6000, 0x2b210000a700031, 0x6070021a41000360, 0x60036321002da500, 0x3af130000b10002, 0x3705001072000046, 0x30024a050013603], fw [0x5704000aa0500, 0x16a600004a600008, 0x6020019b50003810, 0x4b700023b210, 0x11a430004a70001, 0x2b70003310000023, 0x210011a32003ca05, 0x2c6040014b4000, 0x35a04002a6050004, 0xa650007a200024a0, 0x70005b20000db510, 0x36100001a40003, 0xba60001ab6000211, 0x10001b70000f703, 0x247030010a3100, 0xfa51001fa61000b, 0xa720018203000d00, 0x2860400097020, 0x1da300031706002, 0xba60003b2040015a, 0x72000c703000ea02, 0x31606000362300, 0x12605003ab04001b, 0xb21002c100003160, 0x3001f101002b6030, 0x22f500003a70001, 0x4a72001b6160021f, 0x3003eb700001a60], fw [0x3db50002420600, 0x57210002b500007, 0xb200008a76004270, 0x4003c6030020a610, 0x2b100013a43001, 0xaa500013a3200376, 0x6000ba41002ea30, 0x24a060007a7600, 0x19a500012a530030, 0x704000b730002db6, 0x312030006a260, 0x2b2030024604001, 0xb625000010000100, 0x1ff400000703, 0x143210030b6000, 0x23a71001cb500032, 0x6050005a65000ca7, 0xd101003c6060, 0x43200010730001, 0x1a420036b300022e, 0x400010106001ca40, 0x10101000c60300, 0x3fb7000376070012, 0xa540031a05000ca6, 0x2a70500346060, 0x12a430022101003, 0xb70002460300137, 0x300326060024207], fw [0x5614001860400, 0x31a2100326030018, 0xa240017a420014a2, 0x3000db310015a430, 0x5224000db50000, 0x3210013a500031a, 0x300111000017103, 0x28706003760300, 0x2050000332600025, 0xa300003614003f72, 0x35a2100127040, 0xda410018a60002, 0x8603003360300242, 0x3000aa260010105, 0x12660001010200, 0x34605001a100003a, 0xe05000a6050009a6, 0x50043b700020f600, 0x36b500006b40001, 0x3a42000aa0300346, 0x40035605003db70, 0x24a03003ca0600, 0x3c607000a7070017, 0xa500014100000470, 0x300162400003b700, 0x11b50001b626002, 0xba030003b03001cb, 0x400022500000a206], fw [0x1ea42000fb6100, 0x18a230017a410016, 0xa420005a62002210, 0x1aa24000ea650, 0x401000020f30000, 0xfb210015a4100037, 0x60036b21001da32, 0x151000020f5000, 0xbb70001ca420019, 0xa24000a2040000b6, 0x15b410044a700, 0x1ba64002ca21000, 0xda650014a43000ca, 0x65001fe20003ba04, 0xa221001aa2300, 0xb700001b400005, 0xb21002da200017a4, 0x3002c6060016a430, 0x18a130002b40001, 0x7a3100316040015b, 0x7000157130003b05, 0x5613003b10000, 0x35603003c2030015, 0x6100019a23003ae6, 0x19a0400372210, 0x1b6140040606003, 0x220400342070014b, 0x60000cb500019b70], fw [0xe602002c60500, 0xa706003c6050005, 0x2130034a71003520, 0x30015b60001ca700, 0x14a70001da31004, 0xa700010a54000e7, 0x2001a1010032a04, 0x2ba40000d62300, 0x346030016a70001b, 0xa63002aa04003f33, 0x22e02001b7030, 0x1fa13001a610000, 0x9b4000170000011b, 0x20001fa32003c204, 0x1ea43000b10000, 0xcb7000096020037, 0x604003d703003366, 0x2c70600352070, 0x7a700018b70000, 0x7b700019a2100171, 0x60020e020002a70, 0x24607001710100, 0x4212001ca43002c, 0x621003e703000fa7, 0x6001663000151010, 0x2a2040003704000, 0x2b300009603001ba, 0x650030a71001ba53], fw [0x211020022e3000, 0xda7100201060021, 0xf650007b40000d22, 0x40020f65000f3030, 0x5b72000c621001, 0xff52001b60600307, 0x30021e51000d210, 0x17105001920400, 0x20e530021e400021, 0xa1200171020002b2, 0x2da600000b500, 0x3603003af60000, 0x3714001ff500002a, 0x6000201000002a30, 0x1f106001b60500, 0x1d000001f1020024, 0x2170001b30001ff6, 0x5000a606001c0000, 0x21f400016b40001, 0x3602001ff300034a, 0x70021e020042b70, 0x3705003162100, 0x232260020e30001f, 0xe5100086070011a6, 0x5002c60300406030, 0x1d1060002a40001, 0xfa12001d101000f1, 0x15b400029321], fw [0xdb400001b5000, 0x29b50002c203001a, 0xb61000ea60001f10, 0x5001870400013600, 0x376210025106000, 0xa500012603000e2, 0x20022f300005714, 0x2db40003e70500, 0x24a040020f120021, 0xf63001ca300020f6, 0x2001f50400007040, 0x1ff63001d105000, 0x6b50001d10200221, 0x6000a607000ca40, 0x431000005b5000, 0x22f65002db200005, 0x6030021500000d22, 0x300342030000b210, 0x21e630001b20000, 0x6b600020e620013a, 0x650022e51000c100, 0x3d704000db4100, 0x21f52002a704000d, 0xb7100237210015b6, 0x100052100028a060, 0x9202001f500002, 0x82060007a400021f, 0x600018a040021106], fw [0x33a60003420400, 0x2aa05000b7210015, 0xb710021e03000870, 0x3003af0300122600, 0x14a65002ca03000, 0xd1000035a030019a, 0x6000421000022504, 0x22f63003e70600, 0x51000021f610005, 0xa61003af05000860, 0x30020f63001ff420, 0xc2210020e51000, 0x1a10001ff62001eb, 0x60001fe30000a704, 0x2a2050022f3200, 0x211050000310001a, 0xb40003fa400022f6, 0x2002110300201050, 0x20102000aa07000, 0x5b70003f3400035a, 0x7000db60001ff61, 0x26000002150400, 0x1b10000302260005, 0xb710025000001fe5, 0x3002420400205040, 0x20f610008707002, 0x1a0200247070022e, 0x6200162300001a20], fw [0x7a50000aa2100, 0x1aa6500182040013, 0xa700001a70004270, 0x500087050014b300, 0x34a030002a72000, 0x9a60003160500286, 0x5003e626003fa50, 0x1ab51004460500, 0x19a65001ab710038, 0xb70001ff41001960, 0x300271050022f020, 0x5b510027101000, 0xfb4000047200020f, 0x410025a200007a30, 0xbb60002610600, 0x18a6500175000008, 0x7040026102002510, 0x50016a6500126040, 0x22f610025101000, 0x520300427030022e, 0x5300442060015a65, 0x24605000bb3000, 0x3d6260016b520021, 0xf42001ff43002f75, 0x221050016b720, 0x15b510005a52002, 0x21020021f6200097, 0x3003ca03003fa70], fw [0x196210021f6400, 0x20e43000fa600020, 0xf640010710002e10, 0x50009b5000036040, 0x22f41001ab70003, 0xf730000fb60000ca, 0x50003e1000021f50, 0x3d100000db2100, 0x2aa07001fa54001f, 0x4040021e53002c60, 0x7003420500336040, 0x20e52001ea65002, 0x2e60000a205003ae, 0x20004a40001fe41, 0x1ff64003870400, 0x3b60400281000031, 0x204003ca04001eb5, 0x1da54003a1000, 0x3b720001b10000, 0xa6030022f4300087, 0x20022f60001b321, 0x2db50001ca6500, 0x23b70001a7030005, 0x6040021f41003af0, 0x40020f4300036260, 0x1ba170036226001, 0x6a50000da61002a2, 0x7001cb30002a603], fw [0x24a17000d72100, 0x1b707003ba500016, 0xb60001f5010006a7, 0x10005b60002a2030, 0x23a26001a223003, 0x1a0400067210011a, 0x600022f120001b60, 0x22a540014b2100, 0x224040005321001f, 0xe64001fe630014b7, 0x1003710000161000, 0x1ff510035100003, 0xba70001ff200022e, 0x410022f640038705, 0x20e500002a5000, 0x23b6000437030034, 0xa04000eb500002b7, 0x3b6030021f020, 0x146230022e52003, 0x56210021f130021a, 0x540007b600021404, 0x2b60003560400, 0x3fb600020f320002, 0x100000fa500020a5, 0x4002040400286060, 0xb3300019100000, 0xab61000bb4000127, 0x300441000021e41], fw [0x21e61001fe5000, 0x2da7000214050028, 0xa700020e63003120, 0x70022f510006a400, 0x20405003c207003, 0x2100000db6100192, 0x2100341000004a50, 0x1fe42000570300, 0x29a760021f54000a, 0x100000aa060001a5, 0x20f5400215010, 0x28a260020503004, 0x4603002aa030001a, 0x30000e703001fe61, 0x6100004060400, 0x32100000b200038, 0xa70001f405003362, 0x10021e640005a710, 0x28b610036721002, 0xe640020e6100352, 0x50016b710021f51, 0x3703000bb5000, 0x6703000ea500008, 0x706000fb500020f4, 0x20f53000a2030, 0x26a650036100000, 0x36250025a5400033, 0x210019b60001ff54], fw [0x1ca600031a7600, 0x32604002b6400038, 0x70300312210030a2, 0x60000a510027f540, 0x1aa510000a13000, 0xda72002da30000e1, 0x1f2120006321, 0xa600002a4100, 0x14b5000012160020, 0xf020001a53001fe4, 0x2ea54001c7020, 0x22e61003f740002, 0x2405000072100086, 0x60008604001ff60, 0x15b50000eb6000, 0x35206000db300003, 0x101002ca760038a7, 0x20037a210000a540, 0x21f530020f52002, 0xb2400019a0300446, 0x60022f540034607, 0x3b203004060500, 0x1422300225010021, 0xe4200336050015a5, 0x1000f721001f2130, 0x20e400034a05002, 0xba650004b600022e, 0x64002aa760022e63], fw [0x2c221, 0x11b600016a4000, 0xa530013b70000a, 0x621001ea500031a0, 0x7000060300037130, 0x291000021a51000, 0x3100001b704001cb, 0x7000246060032a76, 0xcb40000272100, 0x332210002a430008, 0x6050001a54000110, 0x3e7040002a320, 0x36240013702000, 0x1a420036b6000033, 0x30022f52002ba50]]
def PTl8 : List ℕ := [fw [0x5030000e6400, 0xe620000f530000, 0xf310000a54000040, 0x40000e430000f640, 0xe510000f43000, 0xf420000f400000f, 0x600000f630000e52, 0x105000010100, 0x5040000f620000, 0xf210000f610000e6, 0x10000f5000000000, 0x1060000100000, 0xf650000e530000a, 0x300000a320000a20, 0xa31000040000, 0x10200005000000, 0xe650000e300000f3, 0xf3200001040, 0xf010000e20000, 0xe2100005010000f, 0x4100004010000103, 0xe60000040300, 0xe310000f200000, 0xe410000f52000040, 0x2000040600005060, 0xe500000e32000, 0x5020000e540000e, 0x100005050000e42], fw [0xf510000e400000e, 0x6300004050000f54]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 90 (Sgen 90 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_4_36_2 : span (Z 4) 2 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_14 : span (Z 4) 14 24 = true := @span_join (Z 4) 12 24 2 h_4_24_12 h_4_36_2
theorem j_4_0_38 : span (Z 4) 38 0 = true := @span_join (Z 4) 24 0 14 j_4_0_24 j_4_24_14
theorem z_4 : span (Z 4) 38 0 = true := j_4_0_38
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
theorem h_5_588_4 : span (Z 5) 4 588 = true := by decide +kernel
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
theorem j_5_576_16 : span (Z 5) 16 576 = true := @span_join (Z 5) 12 576 4 h_5_576_12 h_5_588_4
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
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_208 : span (Z 5) 208 384 = true := @span_join (Z 5) 192 384 16 j_5_384_192 j_5_576_16
theorem j_5_0_592 : span (Z 5) 592 0 = true := @span_join (Z 5) 384 0 208 j_5_0_384 j_5_384_208
theorem z_5 : span (Z 5) 592 0 = true := j_5_0_592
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
theorem h_6_1704_7 : span (Z 6) 7 1704 = true := by decide +kernel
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
theorem j_6_1680_31 : span (Z 6) 31 1680 = true := @span_join (Z 6) 24 1680 7 j_6_1680_24 h_6_1704_7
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
theorem j_6_1632_79 : span (Z 6) 79 1632 = true := @span_join (Z 6) 48 1632 31 j_6_1632_48 j_6_1680_31
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_175 : span (Z 6) 175 1536 = true := @span_join (Z 6) 96 1536 79 j_6_1536_96 j_6_1632_79
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1711 : span (Z 6) 1711 0 = true := @span_join (Z 6) 1536 0 175 j_6_0_1536 j_6_1536_175
theorem z_6 : span (Z 6) 1711 0 = true := j_6_0_1711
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
theorem h_7_1116_5 : span (Z 7) 5 1116 = true := by decide +kernel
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
theorem j_7_1104_17 : span (Z 7) 17 1104 = true := @span_join (Z 7) 12 1104 5 h_7_1104_12 h_7_1116_5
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
theorem j_7_1056_65 : span (Z 7) 65 1056 = true := @span_join (Z 7) 48 1056 17 j_7_1056_48 j_7_1104_17
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_161 : span (Z 7) 161 960 = true := @span_join (Z 7) 96 960 65 j_7_960_96 j_7_1056_65
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_353 : span (Z 7) 353 768 = true := @span_join (Z 7) 192 768 161 j_7_768_192 j_7_960_161
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1121 : span (Z 7) 1121 0 = true := @span_join (Z 7) 768 0 353 j_7_0_768 j_7_768_353
theorem z_7 : span (Z 7) 1121 0 = true := j_7_0_1121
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
  refine prove_base 7 90 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (46 : ℕ).testBit i.val, fun i => (47 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107698__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107698__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953156846634694389235831537664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281717953156846634694389235831537664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107698__k10.upper, PEqualNP.Outside.V_meta_107698__k10.lower⟩
