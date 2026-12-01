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
namespace PEqualNP.Outside.V_meta_103258__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffef0faf0) 64) 0xffffcc00ee000000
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
def rowsT : List ℕ := [4, 5, 6, 7, 9, 9, 10, 10, 11, 11, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 28, 28, 28, 28, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 74, 74, 74, 74, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 88, 68, 69, 70, 71, 25, 73, 26, 42, 27, 43, 75, 76, 29, 77, 30, 46, 78, 31, 47, 79, 48, 25, 49, 26, 50, 27, 51, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 25, 26, 56, 29, 30, 60, 92, 48, 96, 49, 97, 42, 50, 98, 43, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 68, 96, 69, 73, 97, 70, 98, 71, 75, 99, 73, 76, 104, 75, 78, 90, 106, 84, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 89, 90, 92, 120]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x78e09e, 0x738e38ce304f1ccd, 0xc6e741c700739c71, 0xc6718038e66e373a], fw [0xbf078f, 0x80927f0fc097e0f1, 0xf8f981f83c7c0001, 0xf87e003f078fc7cc], fw [0x1092922, 0x97f03ff003c7ff01, 0xff01e00000001f81, 0xff801e3ff80ff80f], fw [0x3d247f4, 0x23ffc90243f92455, 0xfffe1e003f801ffe, 0x1fc0000ffff0], fw [0x3fffa00, 0x124925497fffffe, 0x4a2a1fffc0000000, 0x1ffffff00000], fw [0x2249449, 0x4bfffffffd2249aa, 0x9050000000001fff, 0xffffe00000000000], fw [0x3ffffff, 0xfe4924a92a049201, 0x2585ffffffffe000, 0x0]]
def NN : ℕ → ℕ
  | 4 => 60
  | 5 => 415
  | 6 => 1407
  | 7 => 1085
  | 8 => 69
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xfe622a7cfaba2f7c, 0xf3628d17f2c3f1e8, 0xeaf0d790ea213610, 0xcd3bafb3c8066334, 0xc675475cbe000add, 0xbda252c6bcf5ee79, 0xba1a10c3b50119d6, 0xb47c16c9b28716d2, 0xa2cb6978a0da12a7, 0x9c7d8af897838afc, 0x9676023995a11fb1, 0x8c78fe328b93fbe1, 0x8ab169fe7e8c4a98, 0x7e1ded797a297fcf, 0x6ef2edab68b6d919, 0x6651b4bb645cb4c4, 0x63d7b1b763669d08, 0x5f57f3b35a9dfaea, 0x557e8eab542bac24, 0x52270466520c0fb7, 0x4ee74f464dce25dd, 0x4d118f9c47c69d1e, 0x47a611333c5c4a33, 0x3894c45b388ec7b0, 0x3806d3953428e3d1, 0x336e09e1309b0e70, 0x2f3c2d95266cb45f, 0x2192280120d1c6f0, 0x15a65508154268e7, 0xea6babe069c0fe2]]
def HTl5 : List ℕ := [fw [0x2aa0120b2a058731, 0x28aebb3a28aae107, 0x27fc8f4e273f0f0b, 0x2739aa3826ecdf8a, 0x265717962585e63e, 0x2511b2e52452338b, 0x23a3d0cc214a2d0d, 0x214430622102bfc8, 0x20eb8d2c20430102, 0x1f58338f1e4aaacc, 0x1d55e8271cde4c83, 0x1b954ea01b742955, 0x1aa62cd81a1d091d, 0x19841b8019507722, 0x18ee67f518e15b15, 0x18cfa2d51847e0f1, 0x17f19647178162cb, 0x16f1ebd614b9a5be, 0x14587d8713e64ddd, 0x13a88d591368a474, 0x135a57231206dbf8, 0x11e7d97f11658e5f, 0xf221d110ecf4c8d, 0xeaef0330cfc71cf, 0xca7a3fa0bce846b, 0x7385de506748b84, 0x57f9fd005493937, 0x54643af03ba5f5e, 0x38adb80033f8b93, 0x33c57ef0303bad8, 0x2d64d0102033f95, 0x166a83b0065a3c9], fw [0x4d0ae5ec4c9e09dd, 0x4b09d4174adf751a, 0x4a27b22c496306d6, 0x484e3da9483b2694, 0x480d5c6547b2e578, 0x45d4b37045bfa81e, 0x45950e724576fb59, 0x44ca970c44513235, 0x4420296d43feffc9, 0x42baebdd42702af7, 0x41418446413128c7, 0x4086f5b83f647bf9, 0x3f2645253e90ddcb, 0x3e33f75d3e2d1b02, 0x3e0648e63ce114d6, 0x3cd5c2693c6dcae4, 0x3c50bf5c3bf92663, 0x3ae7e8443a5bbf65, 0x39c2157f389d18fc, 0x382d6fe638085850, 0x379cb7f836f7ce0f, 0x369502c336838e8f, 0x3655322c3633a3a4, 0x361d72dd360b5fb0, 0x35e5681035692795, 0x34bc168e3462a1dd, 0x3450350f335ee383, 0x331c940b320c5f2f, 0x312e32ab305dbe85, 0x305b79e52e66e9e8, 0x2d3c3b332d0b31c2, 0x2d05fe322cce2ff9], fw [0x6ef2edab6ef2661d, 0x6e8ed0ae6e872895, 0x6e807d536e607cae, 0x6e0340986df6c6f2, 0x6da3a2236d60f6f5, 0x6d35cde96cb0cadc, 0x6c371d736b703c76, 0x6b4c79fa6abd42ce, 0x6abbcae56a87cea4, 0x69fa6c82698f7479, 0x66e0657366d3562b, 0x65dbcf9765bf0f72, 0x657c9d8062cf0e8f, 0x62ab410a62419b5d, 0x618f74b46164f7ed, 0x60313e065e91d2d1, 0x5e7bb4215e28e5db, 0x5d7571905d39de00, 0x5bbc0c425b001d8b, 0x5ad8c5c8598c9a3b, 0x596dc57f590ec6ba, 0x57a8565d557d1936, 0x5510584652d2ab03, 0x52b86a02529d8db9, 0x5239b3f05216f5e6, 0x51c39637514afff8, 0x513e0d99506dc5e0, 0x4fdb0bc74fad560e, 0x4f8f6a474f3c0ff3, 0x4f071d6d4ef620c5, 0x4ee20dbc4eaab64c, 0x4e92ac074d5064cc], fw [0x9301eba4925ef54e, 0x91ea71b391911043, 0x8ff8d8828fd70223, 0x8f8e346c8f4fe8e9, 0x8da6aa1c8c950608, 0x8c7676898bf8a937, 0x8bf293d58b80d22a, 0x8b0024778a06ae68, 0x8811da0887053b31, 0x86f0820486a1654e, 0x85bb34c6857063c6, 0x8532f3aa85049747, 0x84e0952483b1c423, 0x827110ee81c80832, 0x81c45eff8150d5c6, 0x809be20a806e1985, 0x803b1747803afa0f, 0x7fa07bef7f7bf761, 0x7e002c5e7cec7fe6, 0x7bccd4b57b3735aa, 0x7b05eb167ae5d6e7, 0x78df277d78646d86, 0x77bda532778d8d7f, 0x77461cec76ff42ff, 0x769397bb76534ed1, 0x75d706d9759ba582, 0x756abce57446428b, 0x741f6e907366d2b0, 0x735e7bbe735b1688, 0x723a818c7214e236, 0x70e6d5936f99f3c6, 0x6f7a8e366f698263], fw [0xb9e666a1b971fe74, 0xb95e62c8b8ce2bbc, 0xb7d197acb72f9583, 0xb710d623b5fc4a8f, 0xb5686b71b50c54f3, 0xb47f5131b3dad599, 0xb3b306a2b27f407b, 0xb201fd57b1a12bb4, 0xb0de7b89b0bbcbe6, 0xb0b09bbcb004028c, 0xaefb0d96aeb27090, 0xae812e32ae415ced, 0xade9f199acfa2355, 0xac4a7654abe7d297, 0xab97412aab0e10d0, 0xa9024d3fa8d0f0f9, 0xa89c92f6a861a149, 0xa784d50da75a8be1, 0xa6dffc94a657bb78, 0xa56496f4a438ef4e, 0xa426ee50a2eeeb84, 0xa2cf7975a2c083ab, 0xa1abf95da15fc1dd, 0xa0f7ff2b9f87f6d7, 0x9f6f64639e3ec3a4, 0x9db682889d980a59, 0x9d8e59bc9d6c1d2f, 0x9d63e4d59d317f7b, 0x9cfe5f269b17b708, 0x99d849c398cc099b, 0x98be88ed989afec4, 0x96aa5612964ab7a0], fw [0xe752d307e673c2a1, 0xe57b5368e4af7e63, 0xe36f982ee31977a8, 0xe2cedcb6e273662b, 0xe272a378e27129ff, 0xe184d9eee099d6ce, 0xdeef4e01dec536ef, 0xdeb912cfdea1686d, 0xde77195ede4551ef, 0xde45359fddd39e4e, 0xdd6295aedc438b3c, 0xdc17f5c9db951006, 0xdb795a9adb325af6, 0xd9fdeaadd9d22d3b, 0xd7266c0fd5a418ff, 0xd4e6382ad4453a36, 0xd2d69ec2d1c0d2ef, 0xd17d4aced16f5818, 0xd0f8265cd0c62526, 0xcf9f9c8ecf307c9b, 0xceaaf4e1cdcaa12a, 0xcd8f3e0ccb66dd73, 0xc946280ac93a9c81, 0xc829d810c7279836, 0xc5f0bceac5352fe2, 0xc390fe2cc3042842, 0xc2dde221c14e9e5d, 0xc037630ac00e3c02, 0xbf563890bec9031a, 0xbda252c6bd208a21, 0xbc50e1edbbfd8c5f, 0xbb602ff7baf743da], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffeadf26b, 0xfdf7d194fdf58e7f, 0xfde562fffd5274e0, 0xfd30934dfcd1df19, 0xfabbb6cbfa1405ca, 0xfa10c481f950d7f3, 0xf9038058f81a10fe, 0xf81110a2f4b5b744, 0xf37c09f0f3420fa5, 0xf1b6d086f12ca534, 0xf0a37c0ff096d518, 0xf08b81a7ef51788f, 0xeea4e34aecc4c111, 0xec5d97dfea8bae04, 0xe8b03103e883297e, 0xe862c4c0e770e1a3]]
def HTl6 : List ℕ := [fw [0xcbc30350c3fc6d3, 0xbddac1b0bd8dae4, 0xbb346a80b5629e7, 0xaf8409f0aed1e15, 0xaebcb3b0ae40534, 0xae2d1030a59cb5a, 0xa4ba9f90a3c5433, 0x9f84a4a09b9081f, 0x9b8287a09973c1a, 0x979265c09257e59, 0x905c3ee08f6cdba, 0x8395f0b0831fa3a, 0x80fa2a207e42a09, 0x7e20a2107d821a9, 0x77524820770c406, 0x7509ff40747cd38, 0x716c1cf060b50d9, 0x5d4d4f1058518df, 0x54643af04caafd3, 0x4c128790447c374, 0x3cfbbe903bc07fb, 0x36fc7ef035b958a, 0x354be570314292d, 0x2d076c302ba7f7a, 0x2a98c9c025a3b83, 0x239843201b4d523, 0x1a9640c01a3d0a7, 0x196c3c701850b87, 0x18116030115b8f6, 0x115326500e4792b, 0x6fdaa70047e1ec, 0x47b4ed00466ca8], fw [0x169f5743169cd3e1, 0x16957407165d99ee, 0x1654411116020144, 0x15ef3c3b15bb66e4, 0x15498e3015459dae, 0x1530aeda14fabbd3, 0x1469ae9b145633f7, 0x144b1f1c14242941, 0x141b2d9c13f0c055, 0x13e2adc213da5845, 0x13d9a4f313cd51ca, 0x13c73c68136936a6, 0x1367d9f71365c208, 0x13557abd134d0d31, 0x12cb4e3312460c20, 0x11efc06011cfa462, 0x11c14e4e11c135b3, 0x11642c5a116049b9, 0x11467b3d1142dccb, 0x10e3c5ba10dd9b07, 0x1068c9511017c7ae, 0xfef12ea0fdaca9e, 0xfb77e6d0fa2483c, 0xf970a960f551bec, 0xf3a22a00eef8534, 0xecdb37b0ec5dbca, 0xea0d3570e760de1, 0xe61c9190e1ddce8, 0xe1b77800d8fdd59, 0xd58e1b60d223c46, 0xd079c3d0cdc23a4, 0xcd93fda0ccd5a42], fw [0x21c7ff5f2153d1e7, 0x211351bc20eb8d2c, 0x20e2d89820c98c35, 0x20a0b22e209c8093, 0x20933180205d4a27, 0x20285ba61fbf096a, 0x1fb423151f947787, 0x1f74ea971f513641, 0x1f4a6b751ef79af1, 0x1e90fcc71e7efea5, 0x1e2fa8f91e1f6033, 0x1df5740e1de1d6e3, 0x1dd3927b1da2693b, 0x1d74cfd21d490935, 0x1d2871691cdaac16, 0x1ccaf0051c3f1a5b, 0x1beb93991bd774cc, 0x1ba0ee261b90d354, 0x1b0b1e291b03c2a2, 0x1adff51d1ad69437, 0x1a8bd96d1a339de1, 0x1a30b2661a0479c8, 0x19e526fc19ba9a37, 0x1999ac0019280352, 0x191a63aa19132737, 0x190b9fd818ade7c1, 0x189687e7188b1967, 0x1865f21918018374, 0x17f4595d178dfdf1, 0x176855951762dcff, 0x17399bad1724917c, 0x17166ddc16fcaf0d], fw [0x2c2f5c412c0d97e1, 0x2c0d67f12bf0581a, 0x2bebd86b2b932fd1, 0x2ab8648e2ab6a76c, 0x2a0c0bb22a019491, 0x29af5f5b29a886da, 0x29a30500298a36a6, 0x29496adb2947353b, 0x293e306529346a70, 0x28702f55286bb80c, 0x2837c45528262dd1, 0x2819e4ab281230f5, 0x27cea7d927a9b12f, 0x27a3e155275c9f6a, 0x27440cf62730bf97, 0x27271a3026ff222f, 0x26c384c126bbdca8, 0x26b5316626a7622b, 0x269540d9266a843a, 0x26136c37260e94ba, 0x25d5b2ec258b2b1b, 0x2537b4b32506280e, 0x24f52b6624f04420, 0x24deee092471239a, 0x24517140240fbb08, 0x240b9abf23b8ec9a, 0x23aeba7323812e0d, 0x22f07e8b22bc82b7, 0x22aadd6522914fee, 0x22777e3122500d80, 0x222f2095221027e3, 0x2201a6b721f7c606], fw [0x38d32f6b38cee3e2, 0x38aa4bab38907479, 0x37e3009f37d53002, 0x37b0d59c37b0ab74, 0x37a507cd374814b9, 0x373fdc4d3709d60f, 0x36c9de0136b27ffd, 0x3687192336593ccd, 0x363da2053634e071, 0x35c04e9e35bc013c, 0x356e423b3553728f, 0x3508f92d34acacfe, 0x34ab0893349aa938, 0x34894d06347fb244, 0x346ce4a33445988e, 0x342d534834103e80, 0x33f6c97633b243a9, 0x339935523391022a, 0x336bb11c3348303b, 0x332ff781331d76f1, 0x331a8afa330b2d53, 0x32aebe7b32552e83, 0x32088d8832009d2f, 0x31677a7c30d6f5d2, 0x30bae5c030a7ed6c, 0x308ce5fb3062de22, 0x305b78f43057a82f, 0x2f33f7122f2f3474, 0x2ef98e2c2eb4a527, 0x2e2c640b2e1e76dc, 0x2d9f70f82d069ae7, 0x2cdb93ed2c9b5c3e], fw [0x4789defa4780cef4, 0x47332aea46e3decf, 0x46985b82467ccc2c, 0x4600dfef4576fb59, 0x44f532b444e00a5c, 0x44d4843644c9ba1b, 0x44ab2a9c444227bd, 0x442d5d4a44112ffe, 0x43fd76f243b5863d, 0x43a0596f438e2e7a, 0x438731e74334d88a, 0x43316a9d4311cccd, 0x42d4455842949d70, 0x423b627b4237662e, 0x4156810f40bc4d6f, 0x4020d69a401356d5, 0x3fc2d7603f8ca9e4, 0x3f56bbf33f3b3777, 0x3ed7d6bf3ed61961, 0x3eb401f03e8f384c, 0x3e3c50f33df8e750, 0x3dcdda933d8b55ae, 0x3d8129573d4cecc0, 0x3d394b5a3d338026, 0x3ce0fd863c9a9961, 0x3c7c17bb3c53f9c4, 0x3c4f0e413bff67ca, 0x3bdbcc313baf7e2c, 0x3b8900e63b8813b5, 0x39b3c7f839b10244, 0x3991671e398589d9, 0x39232e9238f7fadf], fw [0x513b4e3e5134b6a2, 0x5100bdae50fa7db9, 0x50f33d00509912b8, 0x508e02c24fb3f3c9, 0x4f75bace4f61477f, 0x4f5620914f504e77, 0x4f4e93894f43c075, 0x4f2dab8d4efcb940, 0x4efc40c94efbeaca, 0x4edf0a254ec6bd36, 0x4ea2265f4e913849, 0x4e7f6bb34e7a69ff, 0x4e75b8fd4e747824, 0x4e504c8f4e398e11, 0x4dc5657d4da8fd5b, 0x4d0ff6f04cfe4da0, 0x4cc8e1784cc73100, 0x4c9619484c760a0c, 0x4c4cc3ec4c04d791, 0x4b9c146b4b3880f0, 0x4b369fb74af7040f, 0x4ae51e404ab69f41, 0x4ab28ab44a93a961, 0x4a3255914a270af5, 0x4a17086549eb7ea3, 0x49dab4df497c7e89, 0x492361cc491e97d6, 0x4914fea0491276c3, 0x48c1de3c4895e81e, 0x487b67ac47f338f9, 0x47eab82a47c86115, 0x47b5c6ab47a5b43c], fw [0x5e594b555d83bd0a, 0x5d78c1925d78b330, 0x5d4887435d2d7260, 0x5ce88ce65c6da361, 0x5c60b2865c24e5ca, 0x5c0d3ba65bdc2da2, 0x5b4afc965b14ae60, 0x5b0c44f55b07c37e, 0x5aefea3e5a90c9f8, 0x59f49d8859eb322f, 0x59957b82599475f0, 0x5951f361593d146b, 0x58a3ffc758a04535, 0x589acdb9582ff6e8, 0x581eeb1557bcaaea, 0x57a8565d5784db62, 0x5715e56056f91a29, 0x56e4340756e070c1, 0x56be714456ac2fa4, 0x567377b756590ad5, 0x560d936455eb369b, 0x5566338e552efc41, 0x5505a10654ec8625, 0x5488784c545f12d7, 0x545df92a5425a528, 0x5401e2ac53ff36ff, 0x53d3c1535305c0f0, 0x52bc317852b138f1, 0x523df9855207f08b, 0x5205205951e47d13, 0x51b4360951742237, 0x514084fa513e0d99], fw [0x690a572b68f07ff9, 0x686e7f616809c171, 0x67511c0566e935f1, 0x66e724a366db81cf, 0x66d44c6566ca417c, 0x66aea3366699df82, 0x6690945d6656ec64, 0x6623c0776621d6c7, 0x6619fa8265ab1513, 0x6589917864ed14ad, 0x6436e2ba6416c990, 0x63f432b063ec9e5c, 0x63db0fba63da8c66, 0x63d1466c63bb53c8, 0x637ad0eb6369b899, 0x63609544633b90dd, 0x631791ec62928821, 0x62796757625f1d64, 0x621a289c61f177b1, 0x61ebe49b613ca21d, 0x6138ab2161370152, 0x6119d638610873c1, 0x60d1470960c00704, 0x60bc8a066079cdb3, 0x60730de46042f631, 0x6015a18460037ae6, 0x5ff76b095f8f3ff4, 0x5f4b52e85f49006d, 0x5f14b0a75f0a5c20, 0x5f08b7835efb14a2, 0x5ef38f025e8c6f8b, 0x5e689ba95e5ac2f0], fw [0x749ffbf4749969a4, 0x74949ddc7479edf8, 0x744f98cb74460ae1, 0x743dce45743ca4b8, 0x74371696741fba54, 0x73b58d297394e40a, 0x7394713a737eef09, 0x736034a3735e7bbe, 0x7344583673408ce2, 0x72f985ab72f75cf3, 0x72bc171a728db04d, 0x728a405772470ddb, 0x71b3eb2d71b33a71, 0x718d4651711c58ef, 0x70c742ba6fd6396f, 0x6fbaa3e36fb90433, 0x6fb6d4546f7d19f7, 0x6f0a082d6ebd938e, 0x6ebce93c6e51343f, 0x6e4241156dc712c5, 0x6dc41d7f6d4ffbfb, 0x6d486e346d410906, 0x6cd3f9716cb60e8a, 0x6c732a4e6c672cd5, 0x6c0f89ac6c0c43b2, 0x6be45aa66be2843e, 0x6bd105b46bcf491f, 0x6b8628606b72a724, 0x6b6f002b6b4c79fa, 0x6b2426ad6aee203b, 0x6ac13a2a6a79c7b1, 0x6a22805569b4e89f], fw [0x80c356ab80644607, 0x7fe5b9357fc2422a, 0x7fa07bef7f5c4c49, 0x7f197f4c7f0d511e, 0x7f09835a7ed5261f, 0x7eb71f127eaf76f9, 0x7ea8cbb77ea24d90, 0x7e5e1e8b7e4f3fce, 0x7e3a6a4d7e04e587, 0x7db7d9467d77b0e9, 0x7d5e59207d49c3c2, 0x7cae1feb7ca44162, 0x7c90b0467c551c15, 0x7c4508007bf1d5a9, 0x7bbde57a7b8623f2, 0x7b74c85e7b02d467, 0x7af134a57ab01d08, 0x7a9b21687a5b2366, 0x7a087b1e7997f58f, 0x798b791979390394, 0x791104a778b64b3b, 0x78a83b3d788c6ad5, 0x787fb74e787843a0, 0x78582e3e78257316, 0x780555ac77f7610d, 0x77cda60f7791b6a6, 0x7785b8637744b745, 0x76d2bbd2765c12ce, 0x760adacc75d706d9, 0x75b473f4756329cb, 0x755d3b567537205b, 0x74d529c374a23c01], fw [0x8b1434218b034cab, 0x8ad863668ab087e2, 0x8aaaf58f8aa527ff, 0x8a87483a8a7e5bd2, 0x8a64627c8a61620f, 0x8a3273a289f58702, 0x89f2870489b31491, 0x89b1fee189ad67dd, 0x8984e5c3890fbce1, 0x8905c9a888fddf13, 0x88fad93988570f29, 0x881b1afc87d26061, 0x87c815a287bf8157, 0x873fb897871cba4e, 0x86ac5a9b86a1654e, 0x867ecec08671f768, 0x86620e9b863538fe, 0x862185e186194d87, 0x8612112d85ca3712, 0x85930b498583a8da, 0x85696874854c00d2, 0x85053be084f16e3f, 0x84ddaa5684b56e42, 0x8469b95d8467cbe7, 0x845f427f8459deaf, 0x8414f85e84017cf5, 0x83cd1fba831fb17f, 0x829e050582987f16, 0x82905f5e8277ef8b, 0x81e8ae5d819b9cc3, 0x81258086811c32d7, 0x8118087280c72c43], fw [0x967a0602965a5837, 0x962d50b2961b5f41, 0x960cebf495af8c07, 0x952ce5ab94a6a95c, 0x947c4c889472dcb7, 0x946e0ad3944ca9dc, 0x94263444941de9d5, 0x93ff094e93e952ff, 0x93c9c419938f99e9, 0x93593e7f934f548c, 0x92d086c792cc7d46, 0x92b8d358928d4f7c, 0x91ffef82917b1bab, 0x9179242a911709fb, 0x9113cccf903a3dbf, 0x9038ec48901b9322, 0x901b51339003924f, 0x8febb6698fc8ca53, 0x8fa445c58f5b2022, 0x8f55397e8f3c9850, 0x8e99c61b8e6f217d, 0x8e488d178e43fe02, 0x8e06bdda8dd8cd12, 0x8d83b7c38d74c3d0, 0x8d494f098d26951c, 0x8cf3cede8ca6854b, 0x8c633a038c5b8c95, 0x8c3d11e78c214092, 0x8c133b9f8bda5291, 0x8bac0da88ba45436, 0x8b8f07ec8b5c953c, 0x8b4244248b19287b], fw [0xa2675e28a2276726, 0xa21f4d5aa213cb7a, 0xa20874a1a19adc18, 0xa15fc1dda15a33e5, 0xa12a30b8a0f38f65, 0xa0ef24c2a0e78bf2, 0xa0b2330ca0a9e6b5, 0xa0996a1da0369377, 0xa01c897fa004afe4, 0x9fe4fe359fc63ed5, 0x9fbbfb669f61e814, 0x9f560b599f1d9f0e, 0x9eed05c09ed6cc68, 0x9ec876549e4da343, 0x9e2ca33a9e1dd423, 0x9dc9eb3c9db0077b, 0x9cbd546c9cb0595c, 0x9c7e89969c686f54, 0x9c20f79b9c078068, 0x9beea4fd9b9e4297, 0x9b7d35e79b4e2bbb, 0x9b34a92d9b2effb1, 0x9aae219a9a672b5e, 0x99fbd6a499bd33e4, 0x9966046e9912f8f4, 0x99076caf98ce8ae1, 0x98c5f34598a6e74a, 0x98308ca897c88062, 0x978271ef973696e4, 0x972144c196f9eb02, 0x96f6c59f96f64dfa, 0x96c9b3b296a81de4], fw [0xaf244c8aaed32624, 0xaec98af9ae896dbd, 0xae6fe6a3ae2969a2, 0xae178a43ad1f37e1, 0xacd6bfaeacc974a2, 0xac8c70b8ac4666de, 0xac1ec4bdabd35ee5, 0xaba323a0ab97412a, 0xab5a9549aab57f07, 0xaaa9ad91a9eb8499, 0xa91dc97ba8f457ff, 0xa8f1fe9ea8d66b27, 0xa8c3a4b4a8b4d931, 0xa80ba142a806ace8, 0xa7faf4faa7fa7e36, 0xa7a83a5aa77e6bcc, 0xa75fec96a6f13888, 0xa6ef851ba6e84ec1, 0xa6dffc94a6d2a476, 0xa6a0d406a66342e7, 0xa65f6860a657bb78, 0xa603aceea5a79670, 0xa5617f71a4f97524, 0xa4ea62d1a4b2f511, 0xa49dd9c5a454c34c, 0xa43e2baba43c9499, 0xa41d95e2a41598a9, 0xa3fa0503a391e353, 0xa3599426a33af37c, 0xa301eab0a2c697ec, 0xa29bcf53a2935f61, 0xa289f584a2867231], fw [0xb92a9ba3b8d39b7d, 0xb8c4e15ab8bd6bba, 0xb8a63b62b88ee9b5, 0xb7bceee0b7a8f2ff, 0xb782da45b7676eae, 0xb745d7fab712b890, 0xb7084af8b6f4b608, 0xb68009dcb65092e1, 0xb644a6beb63b9276, 0xb62a4292b6060097, 0xb5ac7e48b5a98fe0, 0xb5907ef8b5654760, 0xb544efbdb5357c16, 0xb4e76949b4dfda50, 0xb4dd68f1b4b59573, 0xb46c60fbb445205d, 0xb41eb2b3b41c4625, 0xb3deba81b3caacc7, 0xb3c304aeb3bfdc60, 0xb3be34a2b3bc596c, 0xb337eb3ab2f06ade, 0xb2ecbc45b2b2d09b, 0xb248b9ddb1e7fa0d, 0xb1e501a7b1881041, 0xb1858c06b18349b6, 0xb10a507fb0e67f1e, 0xb0ba16a1b0aa6d0b, 0xb07f8995b07a014c, 0xb0722ee6b045c4b5, 0xb0283cccaff7a691, 0xafe6a046afd137dc, 0xafc3aabdaf320521], fw [0xc4dc5808c4b7d37a, 0xc4a3edebc45a52b6, 0xc4427372c3e7c3a8, 0xc3c05f35c391eaad, 0xc360dc91c3386f62, 0xc3319aeac2e92f87, 0xc2bc90d2c2b3535f, 0xc27681e6c24ef886, 0xc2348875c19afe54, 0xc190750cc137ffc7, 0xc0e1a8c4c0d692a7, 0xc05d3cd6c04170c2, 0xc01727ebbfdd00de, 0xbfa1105abf9ed4ea, 0xbf861e52bf6d62bc, 0xbf60b418bf4244d7, 0xbf30de5dbf0fb58e, 0xbedabef4bec2747c, 0xbe50c7c4be391710, 0xbd9b46cbbd208a21, 0xbcb4e87bbc90bf1c, 0xbbefa836bbef136c, 0xbbbab631bba9d11c, 0xbb81eda8bb743fa1, 0xbb52f985bb4aae2f, 0xbb386ee6bb3542ba, 0xbb338c11baf13c99, 0xbade6752bab92f7b, 0xbaa698feba756921, 0xb9e1eda8b9e107bd, 0xb9c4afbbb9ad8f0e, 0xb9552eafb92bd8fa], fw [0xd137af64d0d982da, 0xd07c94ffd0264a55, 0xd01d506cd00fcf22, 0xcfb616d9cf878e06, 0xcf7e1e35cf4269ae, 0xcf2f326fcf292b53, 0xcf269fe4ced19132, 0xce412eb9ce21fc37, 0xcdcaa12acd982667, 0xcd69b700cd12ba33, 0xccff1110cced757d, 0xccddbf67ccced756, 0xcca8882bcc116729, 0xcbf4d1fbcbdd4167, 0xcb887e5bcb2692b1, 0xcad9e520ca8f946b, 0xca818b4cca814a9e, 0xca5fc2c7ca44d385, 0xca407360ca3131b8, 0xca1c8d8dc9c6a7dd, 0xc985baa4c8f92f61, 0xc8714beac858d62c, 0xc8541724c827d436, 0xc7815041c76e7b81, 0xc756d11fc72c8210, 0xc704009bc6faedb3, 0xc6f450cfc6aed325, 0xc68cb1dfc6890700, 0xc669a397c62fa5d5, 0xc62e9916c60d212f, 0xc5daf174c534a357, 0xc4f8f3eec4e196ec], fw [0xde8c43acde59a528, 0xde4551efde1e328b, 0xde07e5b4ddcd1c04, 0xdd6b1ff6dd126582, 0xdca78e88dc3172a2, 0xdc032f20dbe6322b, 0xdba075afdb6d641a, 0xdaddb7b7daa381b2, 0xda8d1290da785728, 0xda65e58fda30ddc5, 0xd9fb0cbed9eb9e74, 0xd9e3bed4d9e20de6, 0xd9983ec5d97809d7, 0xd9332a75d91582cf, 0xd8cf8a0dd87425ea, 0xd8737850d85d3310, 0xd7d54a13d781fe9c, 0xd710b881d6e09ed0, 0xd6cac953d6b6b64a, 0xd67b6f7ed5d5f826, 0xd5d14ea5d5bad21f, 0xd5a418ffd54387f0, 0xd5130091d5015c51, 0xd4ea144bd47ea00c, 0xd3c5b02cd3b17fcb, 0xd361f630d322ab1d, 0xd3088d3bd2be1d68, 0xd2b41da8d2621392, 0xd2435c9fd20ab3ce, 0xd1fc5abad1f4812a, 0xd1e632dcd161ce11, 0xd1539ae5d152234a], fw [0xea7fe998ea42edd6, 0xea41133de962e6b9, 0xe939a07be90646e2, 0xe905a958e84dd1a8, 0xe81dfff2e805e694, 0xe770e1a3e719219f, 0xe6bbafd4e6b66257, 0xe69f90d7e69b9df6, 0xe6505cafe60aee74, 0xe607dd92e6047516, 0xe5e5fbffe5cc6763, 0xe5c95acde585156e, 0xe53fe5d0e4cc5cc6, 0xe4c45bc7e41e4022, 0xe3de78d1e3ddcad3, 0xe3daa604e3b4c064, 0xe390b4d0e38e6e14, 0xe33691d5e32584fa, 0xe3162c26e3134ec4, 0xe2e6eeb6e2c96e7c, 0xe2b7682ee2887877, 0xe276d325e273662b, 0xe20cc90ce200ef0a, 0xe1e92153e173e228, 0xe16142c9e143cc80, 0xe1426e0de0ee738a, 0xe0ee5d26e0ee0264, 0xe0df9515e09daec6, 0xe031435cdf855d9c, 0xdf6c0243df28d760, 0xdf24d21adef92a61, 0xdeadbba0dea1686d], fw [0xf55d0ca7f53af812, 0xf522fd71f503f96b, 0xf5008c82f4da3c28, 0xf4a27ef2f41b47c1, 0xf414ee7cf3ee4ca9, 0xf341c60cf3212288, 0xf31c9c52f2d84896, 0xf2d2ad92f2cf472a, 0xf28f1ff2f260d21a, 0xf25c7732f237631b, 0xf1d2290bf1cf1510, 0xf1a0e019f19b2585, 0xf18f5fecf17ce714, 0xf12ca534f0c55a3f, 0xf0c22532f0b9e0e1, 0xf032d6aff00f1d21, 0xefe1115def947df0, 0xef4df40aef064854, 0xeeea8265eed79b18, 0xeec8b4e2ee92de54, 0xee6da053ee3e2958, 0xedf1f026eddd70db, 0xedc06342ed812142, 0xed51460eed267b9b, 0xecf0ca9cec9667fa, 0xec5f20e9ec5d97df, 0xec40442dec2da97c, 0xec09dc9cebbd5e6a, 0xeb939791eb881b03, 0xeb2581b1eb02e80f, 0xeae917c2eacec5a2, 0xeabc78bfeaa3b71d], fw [0xffffffffffe79986, 0xffe28bc6ffd3e738, 0xffc314f8ffa92301, 0xff5c11f8ff547445, 0xff253391ff1a1887, 0xfef52727feeea581, 0xfed3eb8dfe5367f5, 0xfe2261d9fdc9c280, 0xfd3f6573fd288d69, 0xfced0f75fce68a65, 0xfc9bb68afc6bae64, 0xfc5fce8afc54dd7b, 0xfbd55a1ffb33244c, 0xfb271e6efb193634, 0xfafd9142fafb9268, 0xfaef9febfad2b7f9, 0xfacb1b5dfa7fd890, 0xfa6e3a98fa48310c, 0xfa1eb84bfa1af70c, 0xfa0b1c3cf9fb6378, 0xf9e966c1f9db2177, 0xf950e5acf8e54d5a, 0xf8b3fb46f898eaed, 0xf8236916f7fd4519, 0xf7a3bceff7891fee, 0xf76e9c54f75af933, 0xf728fb44f6fc1a2b, 0xf6d4b617f6c70eab, 0xf68faa28f678df97, 0xf663793cf65bd123, 0xf6590598f65525e1, 0xf63afcf4f5b1da7c]]
def HTl7 : List ℕ := [fw [0xfb48ae10f9b9ee5, 0xf9429ea0f8d8193, 0xf8485410f2aa596, 0xe8b1b9e0e760de1, 0xce6d8540c3696bf, 0xc33eb120c2e8742, 0xc2bfe9c0b8fa1cb, 0xb6046170b4f6cd7, 0xae5ed040a968901, 0xa9541400a4c981e, 0xa11b52a09f84a4a, 0x9be058b09932203, 0x96cc70a08f0db6a, 0x8ba94ab08069ef3, 0x79fb06c07752482, 0x74bcf9b0716c1cf, 0x70f90cd06e511ab, 0x68500a206684c7c, 0x5fe71e705d40a4d, 0x58c81d9053301b3, 0x4a0fc4b048f9b1f, 0x48a1905048177ff, 0x478e9f504689878, 0x3c5facf0371db9c, 0x341421f0319d253, 0x314292d030ea558, 0x2fafbfb02ef40c0, 0x2c7065e029ad165, 0x28ac45802892083, 0x2093a0b01635073, 0x15cb367010c4e66, 0xeda8a800466ca8], fw [0x1ed728541ea67da9, 0x1e9140331dfc8e14, 0x1de9771c1da0f291, 0x1d6e715b1d632b67, 0x1d6215b01d2390a7, 0x1cc5a7321c4e9e04, 0x1c466adc1be56033, 0x1bce07e71b290c4d, 0x1b22d7be1b208f03, 0x1b03c2a21aae1b6a, 0x1a14df9219ba51c0, 0x1999ac0019704e72, 0x1961b362190d10e1, 0x182c1f1c17cdad97, 0x17abb4cd1790643c, 0x177fd86b1756a469, 0x17166ddc16f0e05c, 0x16ed66981648c872, 0x1618a69515f713be, 0x15b6a8cc157d3b56, 0x1525a1af14a5c0cc, 0x14a1411d1452867e, 0x142cbcb7142c5f77, 0x1417887114151746, 0x13f0c05512edd10e, 0x1281f3f8121fe642, 0x11cfa46211c14e4e, 0x1187bd24116d8a5e, 0x116c92ae113d80c9, 0x111341de10f78651, 0x10e063d6103510a5, 0x100ad58b0fb8004a], fw [0x2af0cb2d2aaecff4, 0x2a175d2929f3f5ed, 0x29c7ab66296061ae, 0x29582a9a29346a70, 0x28d351a528bed64b, 0x285e658b28421296, 0x28168f9228054a9a, 0x27cea7d9272bc297, 0x26f247a126f1b9a5, 0x26d9625526d543ec, 0x26c384c126c20313, 0x26bbdca826b53166, 0x267923e82676f528, 0x2629de8226025572, 0x25f8d19225eeb40c, 0x2531806d25230a37, 0x24eede7924eac29d, 0x24ce265c24533229, 0x23dc28fb23812e0d, 0x2372eb2a234a18fb, 0x230ec0862307628a, 0x22f07e8b22bc82b7, 0x22666af6224c6335, 0x2223871121b80ed7, 0x21ad6391218ff932, 0x2188981d21547e99, 0x213f0b3e20fc51e5, 0x20f6ba7120e567eb, 0x20c597e220ae5bbc, 0x209a9bd8209117b5, 0x205b4a02203986d2, 0x1ef92fcb1ef601df], fw [0x3957f2493950e6ea, 0x39436b743925c8d0, 0x38e7122b38a7e325, 0x380e89b037d53002, 0x37cd1df337b0ab74, 0x379cae3837996c67, 0x37590dfb36cfb08f, 0x3601365d35ec8d59, 0x357c99b23505bdad, 0x34e9dfcb34d8f575, 0x34912ebf34894d06, 0x33a4a84a3377cc33, 0x334ff307328fcc94, 0x327e56243276ab8e, 0x32472a3732088d88, 0x31ff369131d8ca7e, 0x31ca6752316f9909, 0x3084a017303a09bf, 0x2fdc71792fcf9d8d, 0x2fc66ab92f92845d, 0x2f29f0cc2f074ff7, 0x2eb4a5272ea121b5, 0x2e2c640b2dfbe0df, 0x2d9f70f82d7c3f03, 0x2d0fdb712d02fa7a, 0x2cd26db72cccb752, 0x2cbf0b642c728258, 0x2c597ff82c54fdbd, 0x2c2c082a2c19b450, 0x2bea413c2b965ee7, 0x2b668be62b21d81d, 0x2b1a20442afcca83], fw [0x49b14f034977355e, 0x4831e56948288b2d, 0x4822024747c86115, 0x47c4a77f47682ab1, 0x46ea803e46bd2028, 0x4678b2154653c9e1, 0x46510e7e45c5a51e, 0x45aee6c8459df598, 0x4587f2ea4580ed88, 0x4562627244f532b4, 0x44c9ba1b44a800a8, 0x442d5d4a441f17da, 0x43b1a2c143707e9f, 0x4357f6e64351657e, 0x434ddc8e42d70cdf, 0x42b30fe542a90920, 0x4275a81941e7c8a4, 0x418fc8e041208c81, 0x40a45a724062fa8c, 0x3ff4356a3faa16b6, 0x3f964e913f8d517b, 0x3f2542df3ed61961, 0x3ec3c70d3e507626, 0x3e13698d3dacc525, 0x3d92f44d3d394b5a, 0x3d1499c03d0a24a9, 0x3c8e92c23c75da4b, 0x3c1948b13bac60d7, 0x3bac04743b380f64, 0x3ad2ab543ad0bc50, 0x3aaca39e3a50ac7f, 0x398dd8cc398589d9], fw [0x5c3492075bc69766, 0x5b46a4e85b369ec3, 0x5b312a765b2c089a, 0x5b0d6ca45ad88368, 0x5aa97ff05a54016d, 0x5a3697ec599475f0, 0x59705f41595cbdd5, 0x5927ec8758e53a46, 0x58c7e7ea58569c56, 0x57525321569c25d2, 0x56866194565092d5, 0x563651b5561cc515, 0x55bf2b6f55a4a56a, 0x556e0704554fac27, 0x54b33da9543c347b, 0x5434015354098f94, 0x53d2f6aa53c3109c, 0x53c0761a537f00dc, 0x535e11345354c046, 0x533a1b315291a63d, 0x52346b5a51bac1f4, 0x51970d0d514f8ed5, 0x51184fd95100bdae, 0x50faa75850e5fc4c, 0x50bfb521505ad025, 0x50341cb84fbf53d8, 0x4fa673964eef6ea4, 0x4eeae9c04edf0a25, 0x4ebf9d754e044e68, 0x4bc8d66d4baf3008, 0x4ba873e74ae22c50, 0x4aacb6354aa6e063], fw [0x6d0adb4c6ca4d280, 0x6c6c9bb06c147e40, 0x6be33e446a9e170f, 0x6a1380936a0deb60, 0x69c660f569b7fdc9, 0x68c2aaf768a1e01e, 0x67d62a1366e724a3, 0x668380206651c548, 0x664a1d2f664371ed, 0x662d199b6619fa82, 0x654618f864efff2e, 0x642a311063d7d7b3, 0x63bef267637fe98e, 0x63108c18630f6e94, 0x6309782462fe191e, 0x62ef16f162e3cb57, 0x62de61a462d98755, 0x62b0703c624ac33e, 0x6216882f61b96ff6, 0x61a523e261370152, 0x6135200060bc01ea, 0x60a432a0602fa90d, 0x5fc305ce5f8f3ff4, 0x5f7a167a5f6d28ff, 0x5f5f170b5f14b0a7, 0x5edf501c5e9d9ee9, 0x5e8c6f8b5e18927d, 0x5de1e1f75ddc4a83, 0x5dd264005d78c192, 0x5d1f16e45d199b41, 0x5c82c14c5c751250, 0x5c4a4cbc5c3d2665], fw [0x7c6456617c1ce203, 0x7ba3a53a7b74c85e, 0x7b6e3c0a7ab55834, 0x7aa756257a82a004, 0x7a52af5f7a357aad, 0x7a30845d79d759ee, 0x79bb8e5d79aafe5e, 0x794818ea79480414, 0x7932a58f7913ca60, 0x791156d778e7d087, 0x789a02d27891f0e9, 0x78840c5478407d35, 0x78077f4277ea9a94, 0x7784e93f7770cf11, 0x7761706d77353d9a, 0x76a356957676426f, 0x762bad8475d706d9, 0x75bd5e997593910f, 0x755bedfd75388ac2, 0x749e2d4e742a7bcd, 0x7348a4467319cb2e, 0x72a7efb672a1b5bb, 0x7254f3a871c52593, 0x71bb325a710c77db, 0x7063f462701fb96d, 0x6f5c3ba06f078131, 0x6eedca326ee226fb, 0x6e6c24c96e65ec19, 0x6e55291b6e3c60f6, 0x6e21d1936dbaa492, 0x6daff61b6d70d5a7, 0x6d6a30296d410906], fw [0x8d9eeb358d974e80, 0x8d587f008cd2fe94, 0x8ccc8fc68caf6db5, 0x8c57a34c8c133b9f, 0x8bc2f3ff8bb7ed4d, 0x8b8857818b7416f2, 0x8b623fa28b3f5e36, 0x8ae6d6ad8aac9eaa, 0x8a8366e58a1cd777, 0x8a0e0cb089f58702, 0x89d118d089679bbe, 0x88fad93988e9daf3, 0x884da8e6882da410, 0x87ba050a87a533f2, 0x8707ae6786cc9891, 0x86620e9b865ca225, 0x8647649b86240bae, 0x857f7147844f6842, 0x84283fb9841febcc, 0x839ed543835157ed, 0x830dba9582fbc701, 0x829476da8242e32b, 0x81be0f548165c099, 0x815c4ffc814dc040, 0x80f01a8380cc31a1, 0x8045187e802455cc, 0x7fd435fb7f94b19c, 0x7e6e358c7e6459e8, 0x7de71bde7dbda667, 0x7d31b53a7d284569, 0x7cde5cee7cc78be1, 0x7cbee8c37c7bb866], fw [0x9b4176df9b034711, 0x9afe228f9a9419e1, 0x9a4edabd99a6dfce, 0x993dbec59938d4e8, 0x9934f24799233834, 0x9922b67798fcfb5a, 0x98e1e4e698ddb328, 0x98dda57e98ce8ae1, 0x98ad0f43988686ca, 0x986017a8983d71df, 0x98308ca89829d012, 0x980f965c97ed150a, 0x97e7cfbb97185b5a, 0x96a25c09967a0602, 0x966ed27496688752, 0x95ee69d99573bd68, 0x9568419a955be981, 0x9541d96a9497452d, 0x94822d1394645143, 0x944ca9dc9437e333, 0x93e5abe393c9c419, 0x9313ed4692cce92d, 0x92c3c43591f91236, 0x91a767509188a005, 0x9144813b91043e20, 0x90afe6e89049dfcf, 0x9020fa598fa6a13a, 0x8f970a8d8f616f5b, 0x8f14d1128eb23768, 0x8eb107388e99c61b, 0x8e6d4aac8e282901, 0x8de027aa8dd8cd12], fw [0xaaa9ad91aa95862d, 0xaa62a3fdaa36ca50, 0xaa178b38a9eda2b2, 0xa9a8c8d1a96ad19c, 0xa96100d1a8fa0e52, 0xa8ee41a9a8b4d931, 0xa87cdf2da8678ac2, 0xa84e6a76a841d996, 0xa8400fb0a829ffc4, 0xa803b534a7e2b7c0, 0xa7b54370a788cba3, 0xa777dd2ea6ee7fc2, 0xa6a64100a672b662, 0xa5eb0a10a5a83b09, 0xa577e600a5334722, 0xa529af3aa51f8566, 0xa4f97524a4c3f3f3, 0xa4af54a4a46e9bcc, 0xa284635ca27fe393, 0xa2178adca1f68627, 0xa11b4977a0b298a7, 0xa06b3075a02c9345, 0x9ffb40ac9fd33775, 0x9f53baa19f4dd5b2, 0x9f270e489f1d807b, 0x9e6c4c669e1ab012, 0x9db93f6f9db7f687, 0x9da98fbe9d7bbfed, 0x9d21c9ad9d0ef53c, 0x9ccf64619c99d9cd, 0x9c52b9119c120422, 0x9bed53ec9b4e2bbb], fw [0xb65696e5b62a4292, 0xb620103cb61d5424, 0xb5cfe4d4b5844008, 0xb5654760b512b135, 0xb4c6cfdbb4a92bab, 0xb4795a75b43de70d, 0xb3ea9856b38f4dd2, 0xb35bd281b2f5dc12, 0xb2f06adeb2a2eeab, 0xb29244eab28f0049, 0xb248b9ddb2479bbe, 0xb21e1ad4b1f1eaa3, 0xb1ea3738b1bea5f4, 0xb1ae9813b1881041, 0xb1858c06b1574a46, 0xb139c435b0c4a744, 0xb0be2267b07a014c, 0xb045c4b5afced640, 0xafa9b981af538b3b, 0xaf45ed72af2870ec, 0xaf1220a6af056825, 0xaec289e1ae975437, 0xae7c0ab9ae3a8307, 0xae37de7dadfde277, 0xad91c0baad6d3c2c, 0xad68f1b9ad498474, 0xad37eb3fad2515ca, 0xacb69e78acb0eaac, 0xaca6d7faac2fcecc, 0xabc690fbaba323a0, 0xab8792a3ab0761a5, 0xaafd118eaac3c83f], fw [0xc79be7e8c79437b1, 0xc7815041c756d11f, 0xc7026789c6580ef0, 0xc634423cc5e5b167, 0xc5d240c7c5903f61, 0xc57c9da7c55dca7a, 0xc458ee03c3d208cb, 0xc3932069c391eaad, 0xc358ea64c32cf4ad, 0xc2f3b55fc2b07570, 0xc24ef886c1e01d7b, 0xc1d99014c1ab981a, 0xc19afe54c14fc7de, 0xc00cd5b7bfd33d85, 0xbfc748d6bf58db85, 0xbf1484dbbf00e3ea, 0xbebd3db4be60f0c9, 0xbddaa385bdb87bd5, 0xbd4131c5bd162ca8, 0xbc99ac63bc7fb121, 0xbc545ad2bc2fa231, 0xbc04c373bbef136c, 0xbbcb8d52bbcb7204, 0xbbbeb94abbbab631, 0xbb743fa1bb31e5c1, 0xbb1cd8c9bad1fbf5, 0xba836709b9789362, 0xb949e673b93c230a, 0xb91286e3b889ca4d, 0xb86e383eb83a605d, 0xb823435eb803f289, 0xb786f9e4b68009dc], fw [0xd5cb0dfad53a562b, 0xd5352254d518e2c4, 0xd5130091d50f6024, 0xd49e1eebd46f8e71, 0xd4490043d4216c7a, 0xd3daea63d37fda1b, 0xd2f85688d2b9cf3b, 0xd2b9c6ced29ef52a, 0xd15a8ec6d1539ae5, 0xd152234ad0cb3bf5, 0xd0858b3ad07c94ff, 0xd0709595d0550494, 0xd0264a55cfb616d9, 0xcf5106a8cf10007b, 0xcf060b37ceee5fe3, 0xceb5e12cce89d9c7, 0xce005cedcde571c9, 0xcd5ff9d1cd4e76f4, 0xcd2f6fe1cd29a0d8, 0xccfb5d70ccf44fe9, 0xcc93e183cbebfa87, 0xcbdaedaccbc99629, 0xcb8b84c6cb2c3bd7, 0xcae6755bca830c6d, 0xca751734ca5d6e09, 0xca3e0067ca2b50f3, 0xca294adac998e068, 0xc995bac8c994fdc7, 0xc90ab4a0c8eafc0e, 0xc8bb83ecc89d7d5f, 0xc88919c0c827d436, 0xc7cf7ee8c7a8b124], fw [0xe266071ee224f06a, 0xe2140684e1dcce41, 0xe1bfdabde1ba65af, 0xe174558be1435c81, 0xe0df9515e0da1eb0, 0xe0c79e20e0ac6a8f, 0xe07275e6e03e88a0, 0xdf8a1ec9df6c0243, 0xdf6573a5dedc1639, 0xdec032e2de4551ef, 0xde01cf5eddc88b53, 0xdd8fa4dadd29df74, 0xdd17af8add122357, 0xdcb5f6cedca3b55b, 0xdc73aef1dc032f20, 0xdbf99320dbd68b3a, 0xdbb4795ddb64ece2, 0xdb5304d1db468f05, 0xdb3c8c97db2aa670, 0xdaed8230da8b327c, 0xda88112bda85e17f, 0xda73477fda533376, 0xda324fc6d9e20de6, 0xd968f70ad897ab3f, 0xd85ccb68d7fdf447, 0xd7f814dcd7e8d723, 0xd7e13235d7bbb106, 0xd79feb17d746cf60, 0xd6f3920ad6cfdeb0, 0xd63689f4d62d9fb7, 0xd62a988fd624f51d, 0xd61f238dd6084689], fw [0xf11650c8f10bab45, 0xf0f60da9f0deffb9, 0xf05f5dccefe589aa, 0xefb3340aef74905b, 0xef61f5f1ef59e32d, 0xef5902b6ef30ec55, 0xef21df70eefb1824, 0xee6da053ed36d113, 0xecfd2c21ecfc902a, 0xecf4ce39ecdfbca1, 0xecb46652ec2b7d84, 0xec20a9d1ec09dc9c, 0xebee5703eb9e1e16, 0xeb939791eb7ce449, 0xeb52b530eae37289, 0xea99c962ea69a706, 0xea66e30bea5b7ddf, 0xea4e0fe5ea263eea, 0xea1d7b51e9ecac87, 0xe9dbd9f4e9b13f78, 0xe99c2e8ae81b5c4f, 0xe8053286e7cc1397, 0xe7b13784e799b725, 0xe75b2973e6fe28cb, 0xe6b02058e69b9df6, 0xe5d47a53e5928586, 0xe53fe5d0e51d2fd1, 0xe4fcbc63e487b5ab, 0xe44cdf66e37ac979, 0xe3354142e32daa88, 0xe328a989e314504a, 0xe2c084eee29a827a], fw [0xffffffffffffffff, 0xffffffffffd9fe3a, 0xffb217baffa902ab, 0xff5c11f8ff1a1887, 0xfea4a4e8fe0449d4, 0xfdfef6ddfdd49435, 0xfd19ef29fceb5ef9, 0xfce7bd09fce79ea1, 0xfcd87b23fcd7f5b8, 0xfc713dd9fc6b56d3, 0xfc1fe02cfbdf15c0, 0xfb80b6e0fb7164df, 0xfb4680dbfb1c14bf, 0xfb0c9f9bfb028028, 0xfa9e0be7fa7af959, 0xfa71582ff95b65fb, 0xf906fd42f8e2b418, 0xf8d6e278f8963ef2, 0xf891e0a9f878493c, 0xf84c7343f808e039, 0xf7f3655ef789ee6f, 0xf75dbb67f75af933, 0xf7417003f6d0cfa1, 0xf6bf25cff61ecc26, 0xf616e9a3f60e4a63, 0xf5f65ce3f5b88319, 0xf57198e2f4dd5219, 0xf4a27ef2f48ab718, 0xf386fdabf35479a8, 0xf3212288f2fd1709, 0xf2f1bce0f1e32743, 0xf1b5eb08f19b2585]]
def HTl8 : List ℕ := [fw [0xec2b7d84eb7ce449, 0xeae37289e99c2e8a, 0xdf6573a5dedc1639, 0xd7e8d723d6084689, 0xd50f6024d0cb3bf5, 0xcd2f6fe1c994fdc7, 0xc89d7d5fc7026789, 0xc32cf4adb949e673, 0xb35bd281b2a2eeab, 0xb21e1ad4ad498474, 0xab0761a5aa95862d, 0xa8fa0e529f4dd5b2, 0x9e1ab0129afe228f, 0x9922b677967a0602, 0x9437e333829476da, 0x7891f0e96d6a3029, 0x69b7fdc96619fa82, 0x63d7d7b362de61a4, 0x602fa90d5e8c6f8b, 0x5ddc4a835d1f16e4, 0x5a54016d599475f0, 0x54b33da9543c347b, 0x53d2f6aa50faa758, 0x4678b215434ddc8e, 0x3ff4356a3c8e92c2, 0x3950e6ea35ec8d59, 0x34d8f575303a09bf, 0x24eac29d23812e0d, 0x1aae1b6a182c1f1c, 0x157d3b56121fe642, 0xc3696bf0ae5ed04, 0x48177ff0319d253], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffb4680db, 0xfa9e0be7ef74905b, 0xee6da053ecb46652]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 7
  | 6 => 22
  | 7 => 17
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x69c0fe2
  | 5 => fw [0xe770e1a3, 0xbaf743da964ab7a0, 0x6f6982634d5064cc, 0x2cce2ff90065a3c9]
  | 6 => fw [0xf5b1da7ceaa3b71d, 0xdea1686dd152234a, 0xc4e196ecb92bd8fa, 0xaf320521a2867231, 0x96a81de48b19287b, 0x80c72c4374a23c01, 0x69b4e89f5e5ac2f0, 0x513e0d9947a5b43c, 0x38f7fadf2c9b5c3e, 0x21f7c60616fcaf0d, 0xccd5a4200466ca8]
  | 7 => fw [0xf19b2585, 0xe29a827ad6084689, 0xc7a8b124b68009dc, 0xaac3c83f9b4e2bbb, 0x8dd8cd127c7bb866, 0x6d4109065c3d2665, 0x4aa6e063398589d9, 0x2afcca831ef601df, 0xfb8004a00466ca8]
  | 8 => 0xecb466520319d253
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0xfd, 0x223005b34200d831, 0x3011330301022230, 0x1333510093352000, 0xf20400c922300753, 0x1200143240071332, 0x230006135200, 0x5f352005c3510019, 0x220003d352003435, 0x30003351002c3520, 0x8f202009e350001, 0x835200c8223002e2, 0x3000aa234000c331, 0x3f312009b24300, 0x5f3420016234005c, 0x313018b301007721, 0x4014f35100652240, 0x14320003f320009, 0x9210005723400343, 0x340161350002c320, 0x45212003523400, 0x322340031224006a, 0x340002a214000133, 0x20014334001f2320, 0x13224018e350009, 0x4321006a35000ce3, 0x51000534000e6251]]
def PTl5 : List ℕ := [fw [0x6521403f033102, 0x56214005c23201a0, 0x314038e260005521, 0x3005223402303600, 0x8a232037e260004, 0x324500a822001e1b, 0x500343330002f234, 0x6e23100d431402, 0xfb3610465224001e, 0x2340379a4201c0b1, 0x2005920400142230, 0x44240000d22301c, 0xa42000a22300092, 0x340008214036f313, 0x5c215036936300, 0x24313016235200a6, 0x31302ea332013d33, 0x5040a30400053410, 0x4f6351022e313041, 0xe2150343313021e3, 0x130206321019e352, 0x13d313024730400, 0x1a332014b2300447, 0x3600271231001b00, 0x30336103b0b130, 0x2ff3620118221012, 0x725002fb330036d2, 0x5004f2050246b24], fw [0x12d212012a22404, 0x1724001013200246, 0x7350418a13025632, 0x401a031503903020, 0x2753410069205026, 0x7340005d34100412, 0x1000272030102214, 0x465361006630301, 0x9a3140057332004f, 0x33203b0612015921, 0x400e9243044c3130, 0x100251036d20400a, 0xe32302f2314055a3, 0x2000d62450111305, 0xd4234016232403, 0x883410178b1000c5, 0x234004f22100bb23, 0x1019b31200c53610, 0x27d3320032204004, 0x3323004132400773, 0x30010b2230072210, 0x342360028a21301, 0x27260049f34001e9, 0x3210246a14000534, 0x301a5350028c3510, 0x8e21501a6320013, 0x933501c732103e43, 0x6200782340326314], fw [0x178313027531503, 0x5d32401682140111, 0x30401df21400bcb3, 0x1009d24100183130, 0x9b2120099215016, 0xa31401d2234008f2, 0x3401152210162362, 0x89234020b20402, 0x5c314008323403d5, 0x2210396b0201aa23, 0x4006823402e27250, 0x11a232013d363019, 0x6214031133204fb3, 0x30013d3300574250, 0x2bb72503d523001, 0x6f362001bb42035a, 0x243016e214016c23, 0x4000531501fb3400, 0x332140065302048, 0x7250001021401462, 0x1202f23150001234, 0x27072502bba1302, 0xad352003422100a6, 0x301010a312013c22, 0x401a534001662400, 0x1cc31400d435100d, 0x336200a233205682, 0x140136232036d203], fw [0x98321009632102, 0x3d310015c2120085, 0x3020018315008436, 0x1008236202882320, 0x73360005d361006, 0xa330006931200653, 0x62013d2150139215, 0x12c245026123401, 0x26214004a3600046, 0x36300e1240004336, 0x2004136201c0b130, 0x250234022033201c, 0x7510128214002c3, 0x30001b72101f7240, 0x23e214002734200, 0x233600021330001d, 0x3610019362005022, 0x30178b53004e3300, 0x1036200bcb4200d, 0x8231020f22100d52, 0x4500d221401a0361, 0x178713020523400, 0xb210003e33003e6, 0x361036d20602a632, 0x10205312015f3020, 0x49721401ef23100b, 0x421200ad22303ce2, 0x1501e421401e3214], fw [0xb2230037e23403, 0x7c22403b2250016c, 0x2030246712036c22, 0x102d431402ee2240, 0x14f313014c362014, 0x8361035c214018b3, 0x3203192200209212, 0x1bf250013c36100, 0x1822100c534103d9, 0x321013136002d533, 0x102c521500cf2130, 0x33a21201ed234031, 0x520300be21003c23, 0x1401103610398321, 0x28c313012834201, 0xd423401083400106, 0x3600105360024732, 0x100fe36101c07410, 0x1ba2140270a40009, 0x221001820500ee3, 0x30012032400e4321, 0xe336100d936100, 0xd636104053310198, 0x21400be213012823, 0x200d436100f13310, 0x144224044332100b, 0x933000b734102973, 0x1200ac36100aa362], fw [0x65312033221402, 0x5636201e1a2300c5, 0x3510005332018a34, 0x2330301a33610, 0x31f2150345320023, 0xd36100bca0102343, 0x61030b2340079201, 0x308225000230101, 0x53212034a3030401, 0x24002ed351022831, 0x2016821502f63200, 0x43a2340157232001, 0xd351012720401fd3, 0x61001ba520002321, 0x35c360011136000, 0x5d351019e30202b2, 0x23401e536102aa22, 0x3019a30402a62340, 0x452100007230029, 0x7234037422101792, 0x5000f03620127203, 0x1a333000d023003, 0x7320303573300193, 0x32004d4724022621, 0x303a723401fe2400, 0x16a3320178351005, 0x9323000132103902, 0x15016a3610447304], fw [0x4e125002, 0x536001952430100, 0x213018b341024661, 0x400cb20302c73610, 0x13931300d935102c, 0x331300d4331018a3, 0x2101fb3210140214, 0x3f203027062002, 0x99361010f23201db, 0x214044730500bca5, 0x2025026002fa3600, 0x27e36100be212019, 0x1352003e212033d2, 0x34017d3400063202]]
def PTl6 : List ℕ := [fw [0x3e3120129a5302, 0x22206002ab3102b9, 0x340036eb02025437, 0x2011e305006da030, 0x28d225005331301d, 0xef2100f8a0301fc7, 0x31002a000031a304, 0x1f5303008a30400, 0x2b3250100a6301b3, 0x350003c21201c234, 0x3038331300b87160, 0x12bb52001d340032, 0xb710001822100353, 0x1400f6a250129b13, 0x2000001d137000, 0x3875102222070270, 0x2120169316012c72, 0x301def54000b3210, 0x220203035e207024, 0xa3210378205000d0, 0x1b424000d5a40, 0x18f203013333002, 0x71312029133002da, 0x231007320401d033, 0x43b204021d3400, 0xb0231022837300c, 0xd203001831500493, 0x70040a3600000000], fw [0xf4270007020500, 0xeb33203a62700288, 0x2300229a13018734, 0x2d535002f9a410, 0x2173210084230028, 0x5372012ba6300ff3, 0x2402783600068332, 0x152b13004f00002, 0xc522601d32050076, 0x3120129a64012c72, 0x601e9205030fb510, 0xe26150038a40023, 0xe204020231200b93, 0x4018d212003c301, 0x4a00003ac10002, 0x78372027737301e3, 0x20500a731300e271, 0x6013a720026c3720, 0x673120100a40013, 0xaa42021b31202813, 0x51010ea610028230, 0x3acf5001dee2102, 0x653120000720001a, 0x2050035221006331, 0x4017924301962070, 0xd572501fc634016, 0xa32100d3715012ba, 0x1200d363401d9204], fw [0x2a32050259a2301, 0x6f203004f2310259, 0x61304182030152a2, 0x5020720500b87600, 0xc02120310b60043, 0x720402aa372040a3, 0x400b63130024213, 0x33cb14022537000, 0x1222100bc213001e, 0x234038236001b735, 0xb031402a43720, 0xe271202ea220001, 0xb2130085312029d3, 0x73007322001fe206, 0x17213008530301, 0x87350005c3600078, 0x204006d0000240a5, 0x400c3340000f2320, 0xc337001f436100a, 0xc370035d270025c2, 0x400690000190250, 0x1662210152a6301, 0x29b6200042140295, 0x323016820303fc30, 0x3039c22000ac3600, 0x150306013aa63001, 0x9312040a370012c6, 0x25005f00001e1340], fw [0x206306019536001, 0xe520300562120055, 0x21400af33002a135, 0x13730302832600, 0x1b2b6200ac35002b, 0x8332036134000e13, 0x60074212002b331, 0xde30400af21000, 0x2b32401f43150355, 0x2140011203008d22, 0x5014920500b10000, 0x334352022020400c, 0x336000da21202d63, 0x7200c5305003f232, 0x8302009f20200, 0x6730202d3372038a, 0x305025220500d575, 0x102ae34000392130, 0xd375001e130600d, 0x3b0202b733202e3a, 0x5004043040273315, 0x60252001e35002, 0x3521400d620403ac, 0x5000005202008621, 0x6520300312140, 0x22d20502d5351025, 0xf30400af30502253, 0x5002271300eab61], fw [0x8d24300ad26002, 0xc4a540205204018f, 0x204001830102bfa5, 0x4007b30303213300, 0x33134102bf614002, 0xab21004ba0100db2, 0x30029215025e340, 0x17b260003536102, 0xfa20401153060438, 0xb6001a526001a720, 0x4007723402c41010, 0x2ce2050001301031, 0x737300e132104263, 0x40025e3700075214, 0x225303043020300, 0x742130073223021a, 0x312030d373007221, 0x401def31018ea400, 0x196204030b37302a, 0x137000e2000029fa, 0x3102bfa61009b252, 0x68234011e37002, 0xd22040370204018a, 0x2600066213001836, 0x10192a63032f2210, 0xca2210004225022, 0x2204001630102e4a, 0x42000da0500ad221], fw [0x353330031e20301, 0xdee3102ed203011f, 0x3320189304019c34, 0xd3234002c3300, 0x25e36002ef621000, 0x9100034a36000422, 0x3003221002f5206, 0x11d3310114a4000, 0x8a3210259b5101fc, 0xa3400c5245024b24, 0x3035137303f73040, 0x23732100bf234005, 0xfb14022536002c4b, 0x302063210381330, 0x2bfb0300b423400, 0x792300366a400067, 0x3050035301022ca0, 0x401fcb1400ae2340, 0x2b9370014920402c, 0x333001fcb6100a42, 0x1400a22120006342, 0x1ba270015272100, 0xa1213002c33202d5, 0x340014120500ee22, 0x1019530403943300, 0x356204005a340009, 0x3214016120401000, 0x66302008f215], fw [0x32304001122100, 0xe1320027133000af, 0x370022720500fd21, 0x4019620600c43600, 0x2c522102e820602e, 0x1370040322502102, 0x300236221018ea01, 0x31820300d931301, 0x4800003b32030327, 0xa2401d1350001d36, 0x25320303932210, 0x221a4302c461400c, 0xf205008a22503cf3, 0x50022cb130022761, 0x24621400ef21401, 0x1d325005c3500376, 0x3700022b6102d122, 0x1043b205017e3400, 0x2ce2040371370031, 0x4715007b216017e3, 0x7001393320416360, 0x31a305015a31600, 0xef3300221b6300e0, 0x23403ace0300df22, 0x402253210310a430, 0x2ed205030fa23005, 0xfa020095a12003a2, 0x10004720303b9304], fw [0x175321011530500, 0x2c30203ad20703ac, 0xe54016c223013021, 0x4024e36001007200, 0x31333003b9360025, 0x6a13026bb1302823, 0x3017b204000db15, 0x301330022020502, 0x1d37002bfb61022c, 0xa65001c332027835, 0x27c20401693320, 0x212050099225003, 0x8b4100a8a50017e3, 0x6000d3302034e205, 0x69a40035d20402, 0x56b6300bd2120012, 0x2340244a4100ca36, 0x10259b6102832500, 0xc536000c530301b, 0xd350041a350033c7, 0x4000a52210005214, 0xb22040238a4203, 0xa0370003876100b5, 0x2140038b61015a31, 0x5039637002783700, 0x2e53400107340020, 0xb3140244b2102823, 0x4005c37000e2312], fw [0x3a2a5402cf20400, 0x5b243042f3040027, 0x2600392a23002930, 0x1001634101dc2050, 0x2543120120204019, 0x530503acf0301012, 0x1201c730400e2613, 0x1310200e2b0400, 0x8e30400f8a0101b2, 0xa030114a0103ee35, 0xd3b6201ed3120, 0x18a22303ad206029, 0xfa3000553050256a, 0x24021132101be316, 0x16824200e276003, 0xace1400f3212037b, 0xa13003e214002ab5, 0x3013937101123300, 0x8121003c5340004, 0xfb4000d930400573, 0x5001c0b02015c242, 0x23a203026ba5303, 0x5d205012f20503ac, 0xf150060202010420, 0x400d370200a63010, 0x20b640392a60031, 0x8204010736000043, 0x3201ff3210115321], fw [0x1da304008534200, 0x9c320041a34000b3, 0x313020031200d576, 0x103cf34001462210, 0x148a1300d3760008, 0xb234020331401cd3, 0x12005d24303acb02, 0xd5b6101b336001, 0xeb52006db6300d3, 0xb600222205015a33, 0x200f5330004ba410, 0x15a314000133203a, 0x2b0301f530601dc2, 0x402d53600078212, 0x20a14035e20402, 0xc733100b873000db, 0x21200ee27002c471, 0x4037235000b8b300, 0x22a04003b204006, 0xb21000d8340014f3, 0x2001182210281305, 0x24e30401be31500, 0x4fb5201412040330, 0xb6001da305036020, 0x4036133003ace400, 0x3aca430332304022, 0x832101d830500772, 0x5007b3130046325], fw [0x107370033230600, 0x9924300b1b510022, 0x36103ec203042133, 0x2f6204005d2250, 0x7922500abb1400a, 0x9b6400a8b1401602, 0x503da20500a9b60, 0x311340020720400, 0x1937000c22210018, 0x3710109221012622, 0x1336001ab2140, 0x21d36001f433200a, 0xa35000c134000f87, 0x13009ab530039223, 0x12a2210094b6402, 0xc335000b22240106, 0x20301f5305004936, 0x33122101e13210, 0x38635000e432102d, 0xea5300a524101213, 0x21007223102e1305, 0x3ace13005fa0302, 0x822100e2b020021, 0x204009f212035e20, 0x60367b5000282240, 0x9a21201a7260018, 0xa224009621201df2, 0x500ac3400092231], fw [0xff20401be31403, 0x1825001423120189, 0x215002c22102b320, 0x3012c76000f92340, 0x32ba5301b3370006, 0xb30300f521300493, 0x71034a3500075325, 0x12cb6001d223501, 0xd123402a13400078, 0x20200f1245014872, 0x14420400353320, 0x3d37000ed23402d, 0xf206031e20600383, 0x6102b93500196205, 0x85302033232100, 0x75330007722103ad, 0x204001934300d1b6, 0x4039b204032bb130, 0x2d820401c422500e, 0x2750013931400643, 0x2502882210168212, 0x35371003436102, 0xc037000722240093, 0x2250020706034a37, 0x201340005b2250, 0x2c37101ba22603f, 0x7305021330500263, 0x70008c3120018332], fw [0x22010129a5001, 0xe1303004bb61040a, 0x3500385204010eb5, 0x3009121302052250, 0x20421301da32100b, 0xf3020221b030020a, 0x5300b523201fe204, 0x17a210017033100, 0x20a12016931400dd, 0x34201ce220011a22, 0x301b330401182450, 0x1152450080223007, 0x7351037233002a93, 0x5000c7203023d340, 0xda64004bb3101, 0xa334000f8b61002b, 0x36203ec204001131, 0x6034134000db2020, 0x1092340198b41005, 0xb370018334001033, 0x1035c330029e303, 0xb0205010421203, 0x5820401022230200, 0x35003a3340010735, 0x2a222600143210, 0x1be33203a7316032, 0xf2050099226020e2, 0x14029a350004e370], fw [0x1642050259b0400, 0xbc370037bb040186, 0xb61025e35000b833, 0x2aa6100112060, 0x1d82150060203037, 0x206020033001772, 0x4004ab2102e1304, 0x21330402ae32103, 0xacf4002772050053, 0x314004ab61010c34, 0xaf34002102210, 0x4ba23004aa41001, 0x220501f132101d22, 0x1401fe20700f8a04, 0x6352030fb5000, 0x9c3300094a500129, 0xb14009b370002120, 0x300993700038a430, 0x13b30100e032101c, 0x82150327a6002a03, 0x300094b600324232, 0x1f5321013621400, 0x6f34000392100085, 0x370010ea41008422, 0xef34203363040, 0x1c433001b5221024, 0xe30501ba205004ba, 0x600114b61004fa31], fw [0x2c932102b022300, 0xe137001833300134, 0x214038e34000c434, 0x2e221041b3400, 0x3233400175241022, 0xa204041e20500d1b, 0x3100e837001deb40, 0x2e230015030500, 0xe2702011e3600381, 0x360002b372016c21, 0x3005d22002e53030, 0x2e220036aa5000c, 0xa33200da37001662, 0x4503cf36000c5321, 0x5fb1201dee2002, 0x2532301e321200d5, 0x3610148b630069a4, 0x3030830301602340, 0xd336001f222400d, 0x370013031301513, 0x3000cb37000b8a52, 0xca371004bb5002, 0x1a304038134000b2, 0x22100c5370023a22, 0x100c3321004aa510, 0x633160186761013, 0x4232004aa40007c2, 0x4014d22400af321], fw [0x198b5303a333002, 0x2530400083050318, 0x207010e73202c930, 0x400c633201383400, 0x20630401aa24100f, 0x3302018eb6102a13, 0x6000bf30501def10, 0x192a4000b8a5400, 0xe2210150370035d, 0x203008a370020133, 0x9a61201a12320, 0x10c373008422101f, 0x6340006b313022e2, 0x4019b2450095a13, 0x2aa4002e532103, 0xb320400aba2300a9, 0xa1302d0223038237, 0xa8a5301def400, 0x9220203acf02004, 0x203009a71502983, 0x2018f25000a3304, 0x4220200ff37203, 0x6331303b5221017b, 0x203013a730027722, 0x1009e315037c3400, 0x583120187241014, 0xd321027c2060022b, 0x130094a530394350], fw [0x2cf215011534001, 0x9537002013500308, 0x30602d5370033331, 0x500b52100000b520, 0x4d33001eb330017, 0xf23000c335000ae2, 0x2102ec340009e205, 0x39c226008c30200, 0xeaa4301ca21400b5, 0x21502c3340013d36, 0x102a5206027c2070, 0x255212033d73002f, 0x6205009020501a52, 0x401bf2140358205, 0x1c820500e2a5401, 0x5922101bd2340021, 0x27001bb231017f22, 0x1012c36002e53050, 0x318260017d304013, 0x3320017620403083, 0x21017d306003c202, 0x35e20502e130603, 0xec25000a133000d3, 0xa34012c624012137, 0xd731300d1a530, 0x18a2040094710038, 0x2350042234002472, 0x501ee33000c7205], fw [0x12ca13027c20500, 0x41301000f21003e1, 0x2050022b1400a730, 0x300d373000a13120, 0x244a600439a60002, 0xa520325304010ea, 0x51001b20301d2215, 0x1deb42038420402, 0x78340002ab510282, 0x350041a370004221, 0x2013331201f72320, 0x10eb410205205011, 0x4a4301def42000da, 0x63010eb610022b63, 0x39b20303ad20501, 0x573230121331010e, 0x6100020b6200d930, 0x501de50103e73040, 0x1dee34016e341000, 0xa32006a21200453, 0x1001f2100301350, 0x1e21003b222600, 0xd937001ba20602a2, 0x22102863600100a4, 0x2021130303ace500, 0x146372000db1301d, 0xee30004930401c0b, 0x1501d13600229b50], fw [0x3cc321037ba5100, 0xe2302006db620115, 0x370003b206008f20, 0x4001a20300ce3210, 0x40b20400d9303014, 0x8a420193303023d3, 0x30010e7120227214, 0x49305011530300, 0xc1321006433101de, 0x1040022a03027e23, 0x4ba2100193520, 0x2942700386330007, 0xf2030195371025c2, 0x300d734000e1304, 0x1dee41038234000, 0x38b130285330017c, 0x332029d32100a030, 0x301a034000f6a040, 0x1f02320186361000, 0xd626007532000472, 0x12004bb510007204, 0x1d1340021734001, 0x7c37102973130021, 0x260033734002a521, 0x6005c34000947300, 0x2aa41012ca54004, 0xfa30000d72103823, 0x21009e2210043301], fw [0x186a54010eb3100, 0x1d35000d93600069, 0xa6103ec207019022, 0x10198a2101393610, 0x405b02036722101c, 0xb36100c4330005fa, 0x64004ab62009ab52, 0x227250095b5200, 0xe0350001633201c4, 0x3730240b61017d37, 0x49321009d3010, 0x2ff3400345340001, 0xd37001dee32032d3, 0x30004ab5003ace02, 0x4fa62033333203, 0x5621202eba03006d, 0xa42009f204007630, 0x501ba31303333140, 0x19c321024b213002, 0x2313021d35000922, 0x21011d36201e4220, 0x4aa63026ba6002, 0xf52160229b540221, 0xb6001b5323016c21, 0x2e620300183140, 0x3a733201a8321007, 0x5313035c31201592, 0x3004f63102eb203], fw [0x205371017d30500, 0xe2b23024e370022c, 0xa03029b214004720, 0x2025320400e2b120, 0x2272210046343009, 0xaa63017e35000503, 0x201f93710198a52, 0x18937001f637200, 0x94a24015a3710060, 0x21200b8b04026520, 0x2007f20103373300, 0x1def3401de72001e, 0xb3120270b5300d1b, 0x6101e73210198b42, 0xb1a23008f20504, 0x1a360038a22401de, 0xf200198b62021b30, 0x401c731200013020, 0x198a0202f5204005, 0xf65003e3332031b3, 0x1200387250190260, 0x3ec2600192a4103, 0x5a332037b2130259, 0xb1400f6a03004c22, 0x10159206009aa120, 0x35a31402f9b5000d, 0xf22100b1b5302953, 0x3001d3204030d221], fw [0xc534003, 0xe7305004026001f5, 0x340015030400c132, 0x30e20302cd2210, 0x652050302221012, 0x9b030022751023e2, 0x50103212034a340, 0xd1a24014f23202, 0x9fb5202b936000ea, 0xa42018c20500e2b0, 0x302cf20503cf3700, 0x38b600216361040, 0xb26000de321032bb, 0x300af3600024312, 0xf6b13010e61202, 0x1437200b226000e1, 0x30500e2a5302ab21, 0x401c931502133130, 0x319340000831201f, 0xe2050409a500198a, 0x6100ad20403f2340, 0x131301def5300, 0xb1a61020032001b2, 0xa02035d260016023, 0xd3b0401693710, 0x240a01009c32500a, 0x9a24013931500a8a, 0x64011e30400d1a51]]
def PTl7 : List ℕ := [fw [0x346030022a5100, 0xfa730027b400000, 0x70600226210011a2, 0x1001eb0200001000, 0x3000001db03001, 0xe101002ab3000046, 0x40010a52002fb53, 0x2000002eb7100, 0x2b50001ef50002d, 0xb15000c3300007b2, 0x10011b61003bb300, 0xda040031b50000, 0xfa420030b40001e7, 0x40002d1000006221, 0x25621002660300, 0xaa400010b62003a, 0xb400032b70000ca7, 0x4001d750000ea410, 0x207600002100000, 0x1000000ba630008f, 0x6000067270028105, 0x34a03000000000, 0x3c370000fb62002b, 0xb610012b500021a3, 0x116060002b400, 0x2ab64003e605000, 0xda520037704000cb, 0x400029b210002221], fw [0x29100000e10200, 0x2a500007b600026, 0xa70001bb300017b7, 0x1000cb50001af600, 0x176070015a23001, 0x4a41001a5000013a, 0x1300046030036b70, 0x18a400031b6100, 0xa3210003a700026, 0xa600042b60002933, 0x2774000006060, 0x12a430006000001, 0x5b13000770700311, 0x2f1050014b61, 0x15321000b10200, 0x13b63000aa700011, 0xa740014100000170, 0x30003a5000091000, 0x1a1000025a50000, 0xf7020022a2100251, 0x2b6020012b63, 0x142210010a7400, 0x3410000040000027, 0x3400030303001ee4, 0x2c1050022b610, 0x30b64003b740002, 0x210000357210022b, 0x71002d7030020100], fw [0x1a4050034a5000, 0x2ba700017a24000f, 0xb50001bb60003360, 0x60016a630035b300, 0x36b240044a05001, 0xa504001fa700008f, 0x15001f2040005706, 0x16e63001af4000, 0x16f400020a700015, 0x303003ba60004420, 0x3003c3030014a700, 0x1d7040008f52000, 0x572100164010019a, 0x420018a410035b62, 0x20b50000900000, 0x2ab200015a750014, 0xa7300032030013a7, 0x5001650500057040, 0x8100001f221000, 0x62030017a51003d7, 0x30032a040016f60, 0x29b50002e60700, 0x34b64003fa500008, 0x4030016e60001640, 0x2002e606002b7030, 0x1f6210012a72003, 0x3b6100051000018b, 0x6100146400032b14], fw [0x1db51000660200, 0x60500026030001, 0xb210033605000850, 0x3001d350000cb410, 0x2d3600008501001, 0xbb40003bb74003ab, 0x630008e53000c000, 0x20a510041f0200, 0x8e60000b0000030, 0xb030029321000f70, 0x1001d6100012a300, 0x3f603001ca74001, 0x6e0300297210041a, 0x600006607001ae50, 0x1af130016e5000, 0x20b71000a0000039, 0xb62001ba74003fa7, 0x12a400002a600, 0x705001eb03000, 0x704001aa630038b, 0x6300203600019a73, 0x42b700037b7500, 0x16f4300046050018, 0xa73001db04002ca6, 0x810200151000, 0x29730001ae63002, 0x6100001ee600008e, 0x12003f604003db40], fw [0x29b40000960400, 0x1e10300336030030, 0xb210022221003cb0, 0x40041e130030b710, 0x22a500003702001, 0x3a030030a510002b, 0x600016f120039a40, 0xb70002e60500, 0xe1010006225002a, 0x3300040b64000420, 0x4003fb0100057050, 0x3eb740032603003, 0xa7030000602003db, 0x6400066250011704, 0x35b60000760500, 0x3cb150005703001a, 0x1020008104000f00, 0x8f63003ba400, 0x415000008e65001, 0xd303003aa70001ba, 0x40000f706000b101, 0xf602001a61200, 0x18100001ee12000e, 0x13a700008f5, 0x161020001a600, 0xc100001fa50003, 0x5b40001db6000081, 0x30031b700032202], fw [0x17b41001da7000, 0x7607001d760003b, 0xb5000446040000b6, 0x4003ab5000137040, 0xd7020008e32001, 0x6000000e10500331, 0x29b30002a730, 0x1fb72004274000, 0x164030034a21000f, 0xa500040603003c77, 0x14b310043a030, 0x8f430004704002, 0x7b70000360600140, 0x271000008505, 0x3b500011a7000, 0x3db500014621000e, 0x103002d7600041f6, 0x40032314001ef630, 0xb104002ab50003, 0x7030037707002d3, 0x7000120000005606, 0x9a05000970500, 0x8e130017704000c, 0xa300039100000470, 0x6001722100066040, 0x1ef020020b40000, 0x6705000b1030030a, 0x610011b70001af52], fw [0x40605002d77000, 0x85060016e130008, 0x502001ef460004b1, 0x50032a0200156030, 0x3704001ef62000, 0x2703000560400073, 0x2100096060015703, 0x44603003c70300, 0x1a400000d2040017, 0x6050008f320003b6, 0x4000d60400117060, 0x22603001af15000, 0x8402003e1000000a, 0x210011a03000ca70, 0x46010002b6200, 0x3072100066030008, 0xe640039603003170, 0x300142400025a510, 0x9706001ee50001, 0x100002ab6000423, 0x3000127300016f02, 0x32703001d30400, 0x27b5000097030003, 0x2020016f410025a7, 0x26010008e520, 0x1e7500018000000, 0x5b21003ba300001b, 0x61001a4030016400], fw [0x16e52000670400, 0x287050008b53001a, 0x104001af63001d10, 0x1002c70500116030, 0x1e504001ae65003, 0xcb03003db5100266, 0x240041e400013a04, 0x8f53003260200, 0x2a70002d704001d, 0xa710021000003db7, 0x1002b706001ef600, 0x8400002bb50000, 0x8500003db7000006, 0x40008e450016105, 0x1bb70000821200, 0x16f630037706001a, 0x1030016e61003ab7, 0x9a210018b300, 0x1a503001a501000, 0x7b750014b7000266, 0x60001ae60001ae53, 0x161030006b7500, 0x256040029b60001e, 0x1020002a40000ab7, 0x30b700025a600, 0xe7300016503001, 0xee4200165040005b, 0x65000d6020026260], fw [0x3fa60001370500, 0x1f1000015b21000b, 0xb530016f420036b4, 0x1321003e6030, 0x16f530044a03003, 0x77030034a70001ae, 0x130028a30003e606, 0x41e02001650100, 0x26b72003c3600001, 0x7210042b50001320, 0x3001ee530008f610, 0xab740041e60000, 0x8105002b702001f7, 0x6003e2040032b50, 0x16e43002ab4000, 0x8e50000ab60001f, 0x606003e604000b71, 0x136040041e030, 0x1e1050019b60001, 0xdb21001ee1600211, 0x1001ae420000b31, 0x2e6030006a0500, 0x14a30003a6030015, 0xb050017a04001760, 0x3001d703001fb700, 0x44607001ef40001, 0x8b400009b1500276, 0x23002aa60003da61], fw [0x10b640025b4100, 0x37060006706001b, 0xa300031b600003a0, 0x3001ee02001ef430, 0x17606001c702000, 0xb1050020b700004a, 0x210027a610011221, 0x1fa210002b7100, 0xf601001db61003c, 0x3050016e65000ab4, 0x2a41000fb630, 0x20b30001e506000, 0x201003bb700029b, 0x70003c7050021104, 0x336040030a6000, 0x27a410042100000e, 0xb630007100001ab5, 0x1b100025a210, 0x442040001b70001, 0xda51000fb7000047, 0x5001af120001a54, 0xdb740001a7000, 0x1af430025a410000, 0xa53001ae30002bb7, 0x21102001a5050, 0x1fa03000a100003, 0x6340001762100066, 0x14000cb64001d360], fw [0x1eb60000310000, 0x32a600018b500035, 0xb700006a21000760, 0x3000c730001d7700, 0x1c6040012b62002, 0xd305000fb40001db, 0x700041f600034621, 0x40a700008e0200, 0x36b3000076040007, 0xa14001d713001a50, 0x6002710100207300, 0x2d705003cb70001, 0xe402002ab700006a, 0x64000ca600011100, 0x12330002b60600, 0x1ee150006a030005, 0xa1400165060001a5, 0x251010004a700, 0xe106001ee62001, 0x6f030027b41001bb, 0x20002aa300024100, 0x4a640042b3000, 0x11b6400036020041, 0xf0300096210043a0, 0x10006715001ae640, 0xfa70001d613001, 0x36050014b60000f6, 0x6001af500030321], fw [0x4100000022100, 0x2660500281020019, 0xb630030b50000861, 0x20018b63001af420, 0x34b700005b70001, 0xaf530006621001af, 0x620024104001ae12, 0x11203000d70400, 0x32b600016e120008, 0x7150017b74000d60, 0x70008f650012b600, 0x32704001ae45001, 0x6b13002d3040018b, 0x60002da700039a50, 0x15b70000931500, 0x53210016f520006, 0x6060008f020016f1, 0x3003bb60003db600, 0x1e501001ae40001, 0x6f62001e5020018b, 0x7000097150016e42, 0x1db50002db6000, 0x1f71300241020016, 0xe020001b600016e5, 0x10005a700015b150, 0x14b630013b65001, 0xe760004410000231, 0xcb60002ba50], fw [0x1b630027a4000, 0x252210026203001c, 0x10000084060000b6, 0x1003bb40002aa400, 0xaa600030b60002, 0xb74002db0500136, 0x6001af200044205, 0x1af61000360400, 0x8e42001a1050009, 0x2050008101001ba5, 0x1fb6100153050, 0x446050009605000, 0x4a04001560500157, 0x5001ee630031704, 0x266040016f6400, 0xab210016101000a, 0xa5100346060008e3, 0x1e500001ef530, 0x28104003c704001, 0x32040005626001db, 0x7100171000017204, 0x1f203003a70600, 0x1ef13001cb04001e, 0xe430017604001060, 0x3001ee5600077050, 0x427300004621000, 0x1704001bb640008f, 0x30001ae52001ab53], fw [0x77030004b1300, 0x2e60400016030016, 0xa40000d606001610, 0x15b600003a020, 0x1a710027b60000, 0x8f120002a43001ba, 0x600000a740016f50, 0xcb30000922100, 0x35321001c6020021, 0xb52002d303003460, 0x4000840400342030, 0x203300003b62003, 0x5b210014a500032a, 0x7000131000032702, 0x2b630004b7000, 0x3c100000ca710023, 0x602002db04000fa4, 0x10001b500001a530, 0x12b400026a03000, 0xf603002aa200000a, 0x51001ef140029a30, 0x3aa40000070300, 0x1e106002c104000f, 0xa40001d603000810, 0x60003703002b6030, 0x367400022604001, 0x7040013603003b3, 0x400012a600002621], fw [0xa721004460600, 0x22a700014b720004, 0xa750008e150039a7, 0x14a4200342210, 0x8f410008f40003, 0xbb20001bb500006a, 0x630032a50001d321, 0xd100002450000, 0x41f40001e3600012, 0xa410007b730005a1, 0x3001d721003c7600, 0x257040021105000, 0x7721002aa50001d3, 0x700035b500003a74, 0x40604003ea0400, 0x14a210006b73002b, 0xb40003a602000b10, 0x600116040022b240, 0x2a720020b60000, 0x61000004a63001a7, 0x30003a7020005b63, 0x116210018a6000, 0xb7200237020002, 0xb700016e40001af3, 0x165000014a400, 0x3ba70000ab50003, 0x61000000a70001ee, 0x3002aa700000601], fw [0x25b24001ba2000, 0x36b600008e630012, 0xb700008405003aa5, 0x19a6000406060, 0x351000032604001, 0xf604001e10000016, 0x4001c3040008504, 0x9a63003ba5000, 0xa703001d1000010, 0x703001c704002db0, 0x30004221003e6070, 0x14a710008a12000, 0xd703003cb0500036, 0x3000cb70003d100, 0x2ba400005b7200, 0x7a250018a420025, 0x6030041f50004110, 0x3710000106060, 0x6030009b13000, 0x6a250001100003f1, 0x8f620004b72, 0x56030008b5200, 0x14a620041e50002a, 0x3200005a750015b0, 0x30012b300033a700, 0x15721001ae20003, 0x9a60000b7200014b, 0x520007a130013716], fw [0xaa24003c, 0xb60000eb61004234, 0x62050036b500, 0x2a21000ca51002, 0xdb700042b40001a1, 0x1000f7030012100, 0x3a606000660500, 0x40100000db720004, 0x6060026a040027b3, 0x11a500003b700, 0x14a60001fa04001, 0xf6030024105001ba, 0x700008e62002a720, 0xcb61000970400, 0x2e1000044a04003b, 0xa200015604000aa5, 0x30030100000bb510, 0xa6030011703002, 0x62040028b5200096, 0x30008f130009607, 0x1ef030027b6400, 0x1570400006210022, 0xb500008e40003c30, 0x40009a2500077040, 0xab730008a63002, 0x2a600026b1500377, 0x50017a210032204]]
def PTl8 : List ℕ := [fw [0xf520000f6100, 0xe310000e450000, 0x50600005000000f2, 0x4000000e640, 0xe500000e20000, 0xf310000f4200005, 0x50000e320000e41, 0x1040000f6200, 0xe6500001020000, 0x50200005030000e5, 0x200001000000e300, 0xf350000f50000, 0x4020000f, 0x5100001010000e60, 0xf320000a6200, 0xe6200004050000, 0x5040000a30000040, 0x10000e100000f600, 0xb500000e35000, 0xf100000f430000e, 0x210000f300000404, 0x501000010600, 0x4060000e400000, 0x1030000e610000f6, 0x50000a310000e630, 0xf640000e43000, 0xf4500004030000f, 0x210000e420000f40], fw [0xf6300001050000e, 0x510000b520000f41]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 109 (Sgen 109 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_60 : span (Z 4) 60 0 = true := @span_join (Z 4) 48 0 12 j_4_0_48 h_4_48_12
theorem z_4 : span (Z 4) 60 0 = true := j_4_0_60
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
theorem h_5_408_7 : span (Z 5) 7 408 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_31 : span (Z 5) 31 384 = true := @span_join (Z 5) 24 384 7 j_5_384_24 h_5_408_7
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_415 : span (Z 5) 415 0 = true := @span_join (Z 5) 384 0 31 j_5_0_384 j_5_384_31
theorem z_5 : span (Z 5) 415 0 = true := j_5_0_415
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
theorem h_6_1404_3 : span (Z 6) 3 1404 = true := by decide +kernel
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
theorem j_6_1392_15 : span (Z 6) 15 1392 = true := @span_join (Z 6) 12 1392 3 h_6_1392_12 h_6_1404_3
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
theorem j_6_1344_63 : span (Z 6) 63 1344 = true := @span_join (Z 6) 48 1344 15 j_6_1344_48 j_6_1392_15
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_255 : span (Z 6) 255 1152 = true := @span_join (Z 6) 192 1152 63 j_6_1152_192 j_6_1344_63
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_639 : span (Z 6) 639 768 = true := @span_join (Z 6) 384 768 255 j_6_768_384 j_6_1152_255
theorem j_6_0_1407 : span (Z 6) 1407 0 = true := @span_join (Z 6) 768 0 639 j_6_0_768 j_6_768_639
theorem z_6 : span (Z 6) 1407 0 = true := j_6_0_1407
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
theorem h_7_1080_5 : span (Z 7) 5 1080 = true := by decide +kernel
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
theorem j_7_1056_29 : span (Z 7) 29 1056 = true := @span_join (Z 7) 24 1056 5 j_7_1056_24 h_7_1080_5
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_125 : span (Z 7) 125 960 = true := @span_join (Z 7) 96 960 29 j_7_960_96 j_7_1056_29
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_317 : span (Z 7) 317 768 = true := @span_join (Z 7) 192 768 125 j_7_768_192 j_7_960_125
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1085 : span (Z 7) 1085 0 = true := @span_join (Z 7) 768 0 317 j_7_0_768 j_7_768_317
theorem z_7 : span (Z 7) 1085 0 = true := j_7_0_1085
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
  refine prove_base 7 109 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (4 : ℕ).testBit i.val, fun i => (68 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103258__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_103258__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920610820677725410300941828096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920610820677725410300941828096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103258__k10.upper, PEqualNP.Outside.V_meta_103258__k10.lower⟩
