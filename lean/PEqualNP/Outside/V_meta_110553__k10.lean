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
namespace PEqualNP.Outside.V_meta_110553__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffffffafffffffa) 64) 0xfffffffafffffafa) 64) 0xfffffffafffefffa) 64) 0xfefefefafefefafa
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
def fT : BFn 8 := fun x => (bigNat_0 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 2, 2, 2, 8, 8, 8, 10, 10, 10, 10, 10, 16, 16, 16, 16, 24, 24, 24, 24, 24, 32, 32, 34, 34, 34, 34, 40, 40, 40, 40, 40, 48, 48, 48, 48, 48, 56, 56, 56, 56, 56, 64, 64, 64, 66, 66, 66, 66, 80, 80, 80, 80, 80, 80, 96, 96, 96, 96, 98, 98, 98, 98, 128, 128, 128, 130, 130, 130, 136, 136, 136, 136, 136, 138, 138, 138, 138, 138, 160, 160, 160, 160, 162, 162, 162, 162, 192, 192, 192, 192, 194, 194, 194, 194, 224, 224, 224, 224, 226, 226, 226, 226, 1, 4, 3, 6, 18, 9, 12, 72, 11, 14, 26, 42, 74, 17, 18, 20, 144, 25, 26, 28, 88, 152, 33, 36, 35, 38, 42, 50, 41, 42, 44, 104, 168, 49, 50, 52, 112, 176, 57, 58, 60, 120, 184, 65, 68, 72, 67, 70, 74, 82, 81, 82, 84, 88, 112, 208, 97, 100, 104, 112, 99, 102, 106, 114, 129, 132, 144, 131, 134, 146, 137, 140, 152, 168, 200, 139, 142, 154, 170, 202, 161, 164, 168, 176, 163, 166, 170, 178, 193, 196, 200, 208, 195, 198, 202, 210, 225, 228, 232, 240, 227, 230, 234, 242]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1111, 0x1108491104484211, 0x4221250000000000, 0x0], fw [0xf0f0, 0xf0f838f00bc0842f, 0x45f1cf0f0f0f838, 0xf003c0000f001f1c], fw [0x2222, 0x2210922210910842, 0x88824a0000000000, 0x0], fw [0x4444, 0x44ffc0442127c1f4, 0x3e1fe0000000ffc0, 0x7c1f03e1fe0], fw [0x8888, 0x88212488fe07fe08, 0x3fe4100000000000, 0xfc07fe003fe000], fw [0xff00, 0xff4200ff4007ffff, 0xc00800ff00ff0000, 0xff0007ffffc00000], fw [0xffff, 0x8400fffffa1080, 0x101080ffff000000, 0xfffff80000000000], fw [0xffff, 0xffffff0080042100, 0x210000ffffffffff, 0x0]]
def NN : ℕ → ℕ
  | 3 => 6
  | 4 => 54
  | 5 => 433
  | 6 => 872
  | 7 => 534
  | 8 => 99
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xeb87240de41aaa5c, 0xc16445d9809fadd5, 0x669cf567003236ab]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfec126f2fbc07d6e, 0xf7295582f4a71888, 0xf32736e0ecc349a9, 0xeab6f6b1ea161459, 0xe9cb31bee3d320e9, 0xe2a99aa8e0178769, 0xd1c4fda2cf45e63b, 0xc5dee0acc54410b3, 0xc4ae2741bff33625, 0xbad575fbb879fb92, 0xb5a556efa1a921d5, 0xa18d0ea3a0aa7cc6, 0x9e68e9349604f8b8, 0x94642b558c324149, 0x8c1e9f0586b100fd, 0x822d318277d9f166, 0x5faa103f58b1da55, 0x53e2cf8f4ecffd7a, 0x4ebac22145cd3092, 0x4257407a3fbc3bbc, 0x39b4f70436edbcce, 0x3537677a26ec1cf9, 0x1f2fab811d3badba, 0x1aab1721179ccb7a, 0x11e2dbd0118c6d09, 0xd83ef620b01b268, 0x3c028100025cb9e]]
def HTl5 : List ℕ := [fw [0x25f5d8232594b0b0, 0x257b0d45255a8024, 0x2546d4ad253fb131, 0x24dfb077244c9707, 0x2443190f238d654a, 0x2366825d20915768, 0x206331e42045968e, 0x1f31381f1f271496, 0x1f0b89881cf441f8, 0x19ca732e1972bb13, 0x18803c611828b95e, 0x17ffce2817f1d52b, 0x17a755cc166c985e, 0x14d9f2801456772b, 0x13d2e0f713aec405, 0x12e5f4b912666a2e, 0x112c870b10b5722a, 0x108f40ec104de8f9, 0x101b5d550faca563, 0xf05c8530d83ef62, 0xd7058450d2489da, 0xbe4dc840b0bbf2b, 0xad534a108e136da, 0x864b99c078d22cf, 0x6deea5f06a4bd43, 0x650a04106483ceb, 0x607a5a105c04b0b, 0x3d607af038c8edc, 0x383d174032e3661, 0x306358d01f0c777, 0x1a62a630120fb6e, 0x10c433800abf967], fw [0x4cb13bfd4c5f05c2, 0x4b8675894b41c5a6, 0x4ad6a5614a8e6049, 0x4a01c1db49430b57, 0x4748240146efaa94, 0x46a895b2456d48f7, 0x452e6164451aa72c, 0x44bc523044576375, 0x442dbe4043e9905a, 0x42d229454212fa88, 0x41f592934149bf69, 0x4091bfa0404fec4b, 0x3ed4a6c43ed00aa3, 0x3e6e49c23e4b2c08, 0x3d93478e3d7fc562, 0x3c6b245a3bef857e, 0x3bb519ff3b25ace8, 0x3a5711263a02762f, 0x38981a1e388405ad, 0x38740ba436f28319, 0x35c24d273560da45, 0x346c743a342239f8, 0x33c657c6336b9b94, 0x329f51fc32836372, 0x323dd43b31cfeaea, 0x3142e707313cd73b, 0x306a64402fbb9741, 0x2ea8979c2e5afa2b, 0x2e3bb5992d4bb74d, 0x2ce970062c5f3e87, 0x2a2c4fee29723c15, 0x28162e3327a0d125], fw [0x6d1029c06ce461a6, 0x6bba5e986ba66107, 0x6b4c1f266b1821d4, 0x6b17710d6998402c, 0x6924240d68857538, 0x68189a9968094258, 0x67a442656797bfb4, 0x6689fde86603383e, 0x64eaa87a64835696, 0x633801a462ebc210, 0x620b10246200db11, 0x615cf613614a499e, 0x61338686604d8f1d, 0x603c3b0a5fe7b069, 0x5f7de6815edcaef8, 0x5e483d435e39008b, 0x5dcb52235c7e0b83, 0x5c4b707b5beea2af, 0x5bdc636c5b385707, 0x5b34b8025b275174, 0x5a2de3f45992daf1, 0x596c65b55897b0cf, 0x57f714c157ec840d, 0x56a12f1b5688033f, 0x56758809563a6582, 0x556a4713541ef221, 0x538660b7534bc7c3, 0x52fb847052ef6b59, 0x5231ae054fffa8ed, 0x4f6a98d94f68fbce, 0x4f11435c4e907eeb, 0x4e5c21544dabed7e], fw [0x93e2130c930e79ba, 0x92424af0911c2068, 0x90da11478f87a9e5, 0x8ef74e438ec229d4, 0x8ea518088e9b6581, 0x8e580f038e001438, 0x8dac22b28d3297c3, 0x8cbb92408c64113c, 0x8be3be688ac13195, 0x89471dd6880bfeda, 0x875bdb0287109d08, 0x8618acb9855b4eab, 0x842a2e3b8360be06, 0x8315449a820eaf42, 0x81f5d89e81c5de7e, 0x81a05c2e812c7703, 0x810b3f527fd959d4, 0x7e0decb17de49cd7, 0x7d6bbf2e7cac52e4, 0x7a3131577a2a15ea, 0x7a22f0b579e68a38, 0x792d100a785b74ec, 0x7858ac0c783d3390, 0x77bef3fd77391243, 0x7714a50e7668e1b2, 0x74c975b8749daf9c, 0x73d8373773945f96, 0x72327e4271f94b3c, 0x71937f8f7104469d, 0x707c057370683e0d, 0x70054d756f4e2f20, 0x6e047c506d9a5ece], fw [0xb9199d83b8c849c1, 0xb8a81cb7b88d9e9a, 0xb855e67cb852b440, 0xb8404fc3b714f409, 0xb708ebdeb6d44bfa, 0xb625dfbdb5d3a982, 0xb5c068b7b434473b, 0xb3b3602bb2c217b9, 0xb1850cbfb0f2542f, 0xb0e999d3b026004b, 0xafacc61caeaf8443, 0xae51e4edae47d70e, 0xae320284ade914b6, 0xad93d2ccacc6f20e, 0xab7b7a10ab49f8f3, 0xa98a2848a8312541, 0xa7bebca6a7b7e346, 0xa71c8da2a707eb4e, 0xa646b946a5dc125a, 0xa59e432da3c8f513, 0xa336a582a31a6f00, 0xa2e24d2ea2d9309a, 0xa221891da1e5b5e8, 0xa1cf1a0ea0b880bb, 0xa069bd14a0690c2f, 0x9f8ba34d9f567ede, 0x9f3415509e7a442c, 0x9dbf01019c2c0484, 0x9bf807329a78258a, 0x992cd0989869491d, 0x973755a29638a252, 0x94feeea89493e904], fw [0xe41c0efde382366a, 0xe2999e2ce22123ac, 0xe1a50b16e0de310a, 0xe0d1d29be0754fe2, 0xe06b9e0dde90495d, 0xde71cecfdc72e62d, 0xd9f7047ad9f0a933, 0xd97d67e8d903c70f, 0xd868d2c9d6371fd9, 0xd6183a0dd5f4df73, 0xd59c514ed4f7a86f, 0xd48c5ef4d0f5ed4c, 0xd06eafe4d053edee, 0xcf78aa09ce3d8ba5, 0xcd32a193cc5e73f9, 0xcba6852eca53d8d6, 0xc8dcd94cc85fdb0f, 0xc831d662c80da4d4, 0xc7da3dd7c6ba34c7, 0xc646f37cc5cbdb22, 0xc564e27bc54106c1, 0xc53eef40c46dd0f8, 0xc45d8a6cc40ac592, 0xc406ba69c3d7dd5b, 0xc2e87c7ac155a061, 0xc0d300e5c074c61e, 0xc03efb7dc00747cf, 0xbfd5beb9bd070925, 0xbcb4d2eabcaa866c, 0xbb35e467baee57b2, 0xbaa463cdba113c5d, 0xb9646647b941e6a0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff2c17ba, 0xfeb9b138fde0c2c8, 0xfd8864ebfc8e9479, 0xfb8f9117fb33be34, 0xfa8bd2fefa4f6dba, 0xfa0a9aedf9eeff65, 0xf929787df858cc74, 0xf73ce45bf7295582, 0xf6cda11df6a73b83, 0xf63d65c7f5d01298, 0xf5aaa25ef57cd24c, 0xf4b8133bf456ae5e, 0xf35619a4f2b60a64, 0xf292ef58f231adfa, 0xf081ec1aeff7c1f0, 0xee6c5edbee4ab570, 0xee138519ede15202, 0xed7584f6ec537925, 0xec2aa485ebf5a34e, 0xebcb54b9eb967899, 0xea11bcf2e9a82f1f, 0xe945e6fde920e9c6, 0xe9151e29e719660c, 0xe6d5b933e59ebaf1, 0xe45ce4eee4438c60]]
def HTl6 : List ℕ := [fw [0x14de3af713f5fc34, 0x13aec4051341d59e, 0x132b39c4131b851f, 0x12e567771261d143, 0x123db45111f41331, 0x11dca81c1174e505, 0x11611a0d10fce658, 0x10f55a7a10ec5dcd, 0xf9dd9e40f916fb6, 0xf249fb50edcd945, 0xecae3e30eb71c7d, 0xe33e6e80e275ddc, 0xdbdb92f0da9dc1d, 0xd0bac650bd652d7, 0xb39fb930b09ef83, 0xaf58a7f0af353a9, 0x99aaf77097f8306, 0x951c9bb08b56708, 0x7a8feda078b853f, 0x72fbcdf06f3a9e8, 0x6ab03150694673b, 0x6282f8c061c131b, 0x5be92df05a8a16f, 0x4a34c4f046a9970, 0x45dad530428c61b, 0x3b29bf5039ed48f, 0x3774ca9032e3661, 0x2ae7f1b02a8e473, 0x264f7fb02510a33, 0x1bd26ad019525d9, 0x15d8f8100bce607, 0x351aaf00305a54], fw [0x2938d0ae2920482a, 0x28df50bb286df0a1, 0x283e487327a9affb, 0x2768b34a267ea0ef, 0x2600b5b925becd15, 0x2543b4bb24dcbc14, 0x24beecf124b8e05a, 0x2484c86f244bbfe4, 0x243183e52423a0fc, 0x23d5640523cea17d, 0x23829f2b237fa246, 0x234fb6f42341470e, 0x232d6c0b229fc38f, 0x222de4c5221c5596, 0x212b35c520cd79fa, 0x207dfeb4204ada7e, 0x2011fd5a1fec9fb7, 0x1fb6d5161fa48b12, 0x1f6dacc71f3f286c, 0x1ef222301e782f5c, 0x1df4194b1de7b704, 0x1db604e21d91b1b6, 0x1cf1861b1cb7c292, 0x1a66314b19d66f22, 0x19d46206198915f6, 0x18a8b8cf1859637a, 0x1856bf341840235a, 0x1805783317fa1c0b, 0x16b7a9aa168ebe74, 0x1680c5771662c16d, 0x164c2593160dd26d, 0x1538425014fb88aa], fw [0x3ea10d903e808f75, 0x3e1735fc3e0822f6, 0x3de9a8683dda81bd, 0x3d6399243d639710, 0x3c8a3f903c6f451a, 0x3c0eb5ae3afa14a6, 0x3aabd73f3a5f6864, 0x39b49d34396ede13, 0x38f5418138e60172, 0x3891667b3865da15, 0x37270a6a3702fbf0, 0x36e74ec635aef972, 0x359013a635817365, 0x35142ae73485d15a, 0x346f820834513d73, 0x3404388d336d4b2d, 0x332e6b8332c239cf, 0x325cef83323dd43b, 0x3219ca4e3201e762, 0x31dab8e0312e4248, 0x30ccc48730c0304c, 0x306dc6e5305edb36, 0x2fe6897d2fd1d753, 0x2fcbc7872eaf62ea, 0x2e8c5ae22e4a878d, 0x2db5653e2d4f6b8a, 0x2d462cb32d3787e8, 0x2cfbf73c2ce9ea77, 0x2ccaa5e52ba054fe, 0x2b8de2d02b786052, 0x2b1e5ec72aee2ed3, 0x295f9dec295d98ce], fw [0x4ea460774e9aec32, 0x4e907eeb4e8e9939, 0x4e40a0f14dffb306, 0x4da033a84d8b5eb2, 0x4d592b9b4d1f6f37, 0x4cefd2be4ced5e8f, 0x4ceb11a04c856020, 0x4c7a3b364c3addca, 0x4bdeb3394bcb52be, 0x4b402c494a1565d5, 0x49d6325349d125cb, 0x4998d7634996d782, 0x4989968b496595ad, 0x495c763f4949090f, 0x4936a492492008b8, 0x4890b227488cf7c2, 0x474a6bbc4680155a, 0x464d92cc462d2aef, 0x45f8ae3b45d7144d, 0x457e9ae04565ed93, 0x453a0423443f9d19, 0x4401a03743bd51b0, 0x43bb65f9438d7677, 0x434b427c433b403c, 0x4301b1da42fa1003, 0x42d2294542bcae8c, 0x421b1129421177c5, 0x41ff70cc4198fd45, 0x40a1ead4408482df, 0x40560aa3403913bc, 0x400dd2b93fe377a6, 0x3fd8afb53f97434c], fw [0x5e76a0b55e0cd6cd, 0x5dd807625dd4b455, 0x5d8a6f585d1e19a1, 0x5c9c15c45c5a426f, 0x5c066e125beea2af, 0x5b9671915b55e795, 0x5b0cfbcf5af3b840, 0x5ada60c75acf477f, 0x5ab6691f5a9bdca7, 0x5a7d92fb5a6b53b8, 0x59f0cb4959c74753, 0x599bf05d59827486, 0x596c65b558d90230, 0x58a1d0385896090f, 0x587585c2583d2956, 0x57fb560157ec840d, 0x579b1d33575e22d7, 0x5726a11b56f6fb27, 0x56a12f1b5687c9e4, 0x5686050d567b7459, 0x56457ab655baec5c, 0x55b53f605547ec31, 0x55227bf75516f38b, 0x5474be2d544688ae, 0x53f9375f53ce87f7, 0x53c0952451dab80f, 0x51d8ee0851909b56, 0x5110f62950c31fad, 0x50c09e51503d9fa7, 0x4ff9c5b34fbff5dd, 0x4f6f9b894f54e96d, 0x4eed226d4ebd371b], fw [0x6d54066e6d273fb5, 0x6ce831d96cd5d7f9, 0x6cb0c8726c936c9c, 0x6c294f1a6ba66107, 0x6b7ee2f46b7351f2, 0x6b5cb6186ae68c71, 0x6a8a15556a8398bf, 0x6a35515369b4ec2a, 0x6932efad68a2b746, 0x68857538687dc597, 0x686036016851dc04, 0x67f4e7ae67dc9330, 0x67c9a09b67b31459, 0x67583fed67146584, 0x6704fc6366aeb97f, 0x66a78ae566a03c8f, 0x6656c3f36654196f, 0x663332b16626b000, 0x661a32d665cf9f0a, 0x65c879d56518ee34, 0x6509133764a86d26, 0x6492288a647ba6f5, 0x6400fe0c63d5383f, 0x638dcdb0638a7058, 0x637998c663647d1d, 0x631246e262a60ff5, 0x627e0f216256a71d, 0x61f10db2617d060f, 0x61333d36609a0070, 0x60841ccc604d8f1d, 0x6023d2fb5febe65f, 0x5fbd01935edc7f69], fw [0x83ea3ef783baf2a3, 0x83b5c23a83aaa97d, 0x83053ede82fedcc7, 0x82de5bf182b20217, 0x81efae5281a434e6, 0x8145cfc68054ceca, 0x7fbd70227fbb674f, 0x7fa88adb7f613b07, 0x7f20b10b7e86498f, 0x7e566f0c7e511973, 0x7d749f457cef8b36, 0x7cac52e47ca3cba6, 0x7c9cdcfd7c738d23, 0x7c5a56c67bfaaf7a, 0x7bf9c5467b4857f1, 0x7b2d33057add1bb0, 0x7ac4450c7ac1c49d, 0x79fd982379424cc2, 0x78f48b0b783f87a3, 0x78099a5c77a092f2, 0x774c336076e79c58, 0x76cc23dc761cd24c, 0x75e471f274e8ae8d, 0x7451cc147408691d, 0x73b187fa73269d99, 0x72d7c81272b7ebe3, 0x725dce4d71fb7c78, 0x70a4609f70071a80, 0x6fc5c28d6fa97caf, 0x6f9336e96ec9d5c0, 0x6e943dc16e7da1e7, 0x6e05bbeb6d9a5ece], fw [0x971d8320970c9e2c, 0x966ff0e396193387, 0x95c645ee95b27e88, 0x95b12ea9952fb168, 0x9468126893d6ad9c, 0x93d136d8939a138c, 0x936445c6931cbf7e, 0x92e3752892ad746e, 0x92ab42f3928f8e38, 0x9234bd4392172b90, 0x9211047591fb3d06, 0x91d7a3c691b5adcf, 0x90d13b3c90bac09b, 0x8fdd5cff8f6fcf66, 0x8f6e7e338f690193, 0x8f3370d58eb155e7, 0x8e87d64e8e6a54b6, 0x8e31f84a8e13901c, 0x8dd2d3bf8d863e8f, 0x8d511a208cc390e1, 0x8c1ca57a8bdce628, 0x8b4a828c8a7982f5, 0x8a72aeb48a1fcd4c, 0x89a42982891cc954, 0x88ea15a9882998c7, 0x87dea19487d18da4, 0x878e07c78748d591, 0x8621709385eacb4e, 0x8531f0e4850c8a44, 0x84d259b884b78ac5, 0x84a79d0584578a0b, 0x843ab394840ed23d], fw [0xa98a2848a953b3a9, 0xa945af25a84c0494, 0xa81a1108a75f2baa, 0xa71c8da2a6db6d87, 0xa6bffd95a68c0018, 0xa6678428a5ab7dee, 0xa4e76fc0a4e5228b, 0xa4bf26a3a4a63af8, 0xa4342bc4a42d3379, 0xa3e5d8e3a3a597d4, 0xa36b1449a36169ee, 0xa24a02d9a224e61a, 0xa1c683f1a1a95f4c, 0xa18ad41ca16d6c27, 0xa0c198fda04721ac, 0x9fc7c5df9fa9bb1e, 0x9f4771079f182159, 0x9f135a949ef8ad60, 0x9ec1c3309ebdf495, 0x9eb937829e941dc0, 0x9e7a442c9e4c8058, 0x9e1340e79dc3059c, 0x9d1559c59d093478, 0x9cf79ef69c4df14d, 0x9b675f129b16fcd6, 0x9ad640799ab42256, 0x9a9d867c99ceeaba, 0x9995dafe998e9dd6, 0x998b644099829ca4, 0x997a4fc39962526b, 0x992fc518980ff3b2, 0x97fbdf4197ebe538], fw [0xbdc016d7bd877c10, 0xbd432bb7bd232df6, 0xbcf212f7bcc2a0cd, 0xbbf5e517bb95f971, 0xbb667c43bb543d00, 0xbb3976b8bb0c31f0, 0xbb053f16bae7c8e5, 0xbad767a2ba9f2b08, 0xba5d155ab9a5bd88, 0xb9680475b9335419, 0xb8fa7adeb8e43f49, 0xb8a81cb7b855e67c, 0xb80f8a63b76eee55, 0xb7370d03b72f0f3c, 0xb71c8ee6b5ffdcd3, 0xb5b23f16b5a3e455, 0xb5633c46b4b4d009, 0xb44f5903b4418ebe, 0xb3c7ede5b3b5602e, 0xb37fc6f7b3118765, 0xb2fe3a4bb2999ee4, 0xb26f0fc6b26744ed, 0xb2425077b156755d, 0xaf93e838af81447b, 0xaf778281af6bd704, 0xaee0d562ae3bb668, 0xae08587fadea96c2, 0xadd3fae8adad4977, 0xada9aecfad814aaf, 0xad3e748fad23c712, 0xac626ba8aafe4f1d, 0xaadd7d81aa0a6a5c], fw [0xcf84dd98cf7d2709, 0xce22f86ecdb78300, 0xcd9eac5ccd7c55e4, 0xcd3f3a68cd123862, 0xcccc7bf1cc880354, 0xcc5c3b3acbc191df, 0xcbae7753cb32382c, 0xcb2514a7cb1e3a9b, 0xcaed6445ca8ffb68, 0xca8f4aa1ca35757a, 0xc8e72806c8bb3e73, 0xc89bfda1c8567c3f, 0xc7fd4eccc797b7c6, 0xc790742dc7811bec, 0xc76bc998c70f9948, 0xc6eecb5bc6c62839, 0xc6c0c6aec6ab35c4, 0xc5efaf90c5e9de02, 0xc5db0744c57b11d2, 0xc507544dc4e50964, 0xc4d5e3c8c462820e, 0xc443eb3fc3d7dd5b, 0xc3cddf8cc385a19b, 0xc356eaa7c2c40997, 0xc295aab5c22f31c3, 0xc1e6687ec1776cc6, 0xc0d4cfa7c09d318f, 0xbfc568b1bfb4149e, 0xbf102125bef5c015, 0xbee035d3becdebc9, 0xbe96381bbe6b2466, 0xbe54888cbded47e6], fw [0xe2d8979ae2d27cac, 0xe2d1ddc8e25149a0, 0xe21126b6e1b9cb42, 0xe16db232e1502b7e, 0xe13db812e0b013f8, 0xe05d9c5bdfe7d27a, 0xdf6d2156deb74d78, 0xdea27e11de849c02, 0xde387878ddf25d32, 0xdd85c645dd58eda5, 0xdd105d7bdd00bf1b, 0xdcfa349cdce398c2, 0xdc72e62ddc0eea19, 0xdb702038da8e2081, 0xda0c9484da0195d3, 0xd9f03e90d9a90aeb, 0xd975d8a6d95e63cc, 0xd8a4e99ed885f4c6, 0xd871e458d80c5834, 0xd7d085a0d7bb52e5, 0xd7b50d24d6b0ebd7, 0xd67de691d4e154a1, 0xd4c61025d4ae200a, 0xd4a72a59d483cfbf, 0xd4414f4cd4158930, 0xd405ad68d3fb407e, 0xd3d5d598d3bb1fc4, 0xd35cfac2d35010cb, 0xd31b4f40d30c392a, 0xd2aac902d2142592, 0xd17124d0d10b5923, 0xd094396ecfb239b7], fw [0xf449d42cf448bedd, 0xf40bc298f3e216da, 0xf3cda835f37c4b04, 0xf36acef3f359eca0, 0xf31e46e6f302fbed, 0xf2e59eaaf233a860, 0xf1ba2484f144fab0, 0xf12738e2f093f9fc, 0xf051eadbeff7c1f0, 0xefe5ab4fefbd96ab, 0xef9e1951ef36d31b, 0xef10dc66ee86b23c, 0xee3a0368ee3189be, 0xee26dd66ee133f15, 0xede3d745edaa1b8a, 0xed965092ed77edcc, 0xed23fc46ecfb4f27, 0xeca27565ec464897, 0xec047542eb5b97fc, 0xeb5367bdeb32e8d8, 0xeb001a68eae26971, 0xeadb28f4ea892fbb, 0xea84939aea75a31e, 0xe9cba58fe8bef76a, 0xe850958ae7afda12, 0xe7a40e75e783d86e, 0xe76f3218e7548365, 0xe6d3fc6ae6bb25c6, 0xe688769ce4d3283f, 0xe486b6b1e451bf70, 0xe43a7efce42dab3d, 0xe2ebd53ae2daea9b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe196a8ff3ae9ae, 0xfef1faf6fece5872, 0xfeb00d67fe368ed4, 0xfdf21dc0fdbb0806, 0xfd48a184fc5afb45, 0xfc32b350fbef0808, 0xfb6fe0c6fb1d84c5, 0xf9fa3f21f9f4c6af, 0xf9e324fcf94cdf4c, 0xf929787df91ac34a, 0xf8ca12f5f8c2a6b9, 0xf8ac1e17f8998b39, 0xf87fb889f87defb1, 0xf866e1e5f8087dd5, 0xf7d3c6e2f7d076de, 0xf7b868c9f731babf, 0xf6af2f36f68bbac2, 0xf672e41ef5cbd4a7, 0xf59913d7f56714b5, 0xf55189e8f4cc5613]]
def HTl7 : List ℕ := [fw [0x2552e0dd248fa605, 0x244dbd61234fb6f4, 0x22fd7b34220e9292, 0x21d0375a21a70b5c, 0x212eb3db20bcd511, 0x20150b281fba2611, 0x1e45c5621e337b5e, 0x1dfc9d131de2fdff, 0x1dce18b81d65217f, 0x1c8309971c76a750, 0x1c69ec901b807667, 0x1add0e2119d4eef3, 0x186352521737a91b, 0x17336bf01694687f, 0x16890c5714db15df, 0x13c7329c13b96857, 0x132d39c7130e3c6a, 0x12ef4ec31284ec80, 0x1211787d11ba2a10, 0x11aa756b10ce4ef6, 0x1083037d0ee3b09d, 0xdb390010d62705b, 0xd2523100cb64e28, 0xbda4541098243f5, 0x8bd88be07da7a07, 0x791eaa106d70543, 0x6ab03150694673b, 0x61a758b0539f361, 0x523578704b71fd8, 0x43791bb03323c9b, 0x2f989bc02ec9d9f, 0x1bd26ad01b35b8d], fw [0x464bd6034632ff5f, 0x44bc1b3b43fe904a, 0x43c8f46f43b25895, 0x42ce8d65424a5645, 0x421c66c341c92339, 0x4190a2264189004f, 0x40c80517408e6118, 0x4027ed913fec11ce, 0x3ee4faef3ec80408, 0x3e2633983e1a57aa, 0x3dfc759b3d6a36cb, 0x3cd0c73e3ca62648, 0x3c8837143c7898b4, 0x3c720e353bf28970, 0x3ae7f9d13a05fa1a, 0x39846e1d37fdce5f, 0x378431cd36f4ca61, 0x34592e3a343de9be, 0x341f03f23314c1a6, 0x329328d93222a29b, 0x31fc3b7931bd5bcf, 0x30ccc4873090d7ae, 0x300c13072f2a1350, 0x2efcb7312ddf246f, 0x2d1685f52c44558a, 0x2bd51cff2b8ae788, 0x2a2f454a29ad4f13, 0x285f019f27ec891a, 0x27ce55d8276e4107, 0x270f915f26fce0ed, 0x26cd38bf263e01d2, 0x2638a04726230f5d], fw [0x5edc7f695eb2c347, 0x5d1e19a15c63a4a1, 0x5beea2af5bad09ed, 0x5b66e1a15a955e5e, 0x5a7d92fb5a5f1d98, 0x5a2561dd59e4d7e1, 0x597218ba595e37cb, 0x5945596b592accf3, 0x58c4b8e5583d2956, 0x582ae0a95823f7b0, 0x581164d257fb5601, 0x57debb7e5767f27c, 0x5730c0845724f95b, 0x5704760e56f6fb27, 0x567b745955ed1323, 0x55eabdb75585eb73, 0x5516ba3054442fac, 0x53c098765359f073, 0x5303ae79525d7843, 0x524f857051ab81f9, 0x4f6f9b894f520ff9, 0x4f3570444f15f2ea, 0x4ecc8ff34eaeacb4, 0x4e88b5ff4dfe8bd5, 0x4de3d9b94d7c12b9, 0x4d5bb0de4d21f523, 0x4ccf913d4c1a4efe, 0x4bdeb3394b7c4edb, 0x4b14506c4acb4156, 0x4a6da3854a5a430a, 0x4a01095448c9e2c1, 0x47eb668b471be80e], fw [0x7ae947127ac1c49d, 0x79d7816a796c0bfc, 0x79533558794e48b6, 0x7820926377d13d0e, 0x77ce98c87771f59f, 0x762f833e75db23ac, 0x75da9b0174abc298, 0x7473623e736dd5c8, 0x73269d9972b9af32, 0x71b58de57182889f, 0x7166b85e715481b0, 0x70ecbe996fa97caf, 0x6e54b2d96dabc07c, 0x6c94ac376be2f6ba, 0x6b64c8456a81c917, 0x6a35515369757cbd, 0x691905a16912890b, 0x68d7b6f26851dc04, 0x6843dc76675124ec, 0x67146584670cb5e3, 0x66ef264d66e0cc50, 0x666b837c665890e7, 0x6622dca96593ecaf, 0x653da9cb652f2cdb, 0x65207b0364e309bb, 0x64a92322641b25e3, 0x63a09faf63375d72, 0x630a974162a60ff5, 0x6264288b621cbdfc, 0x61350041610cff6d, 0x60e59769607ffdfe, 0x600bf65b5fc22d82], fw [0x9b868f42992c76c8, 0x985ddb06981a548c, 0x9809400f97f142b7, 0x969ee3fe967ad584, 0x95ac736c959b8e78, 0x952fb16894fee12f, 0x94401ef593fdaaee, 0x93bea1b492602724, 0x91f3361291d4c917, 0x91b5adcf91abafca, 0x9191a3e291905cd0, 0x918492d090c3ad8f, 0x90a61bdc909ff4c1, 0x9066941290449e1b, 0x8f49b0e78e6c4d4b, 0x8dfebfb28dc26121, 0x8cc7451e8ca28068, 0x8c61c40b8a6bd674, 0x88aebd98889821be, 0x88572a4f87e5ca35, 0x87b6220787abb9a0, 0x86b889138677f7d0, 0x866d91e085f67a83, 0x85d7c5dd8436c685, 0x83c39978839b7a90, 0x83467b1182c9a3e0, 0x82b920a28244b286, 0x82179d2381942f2a, 0x80a30f597ff5d848, 0x7fd4c0127d098b4a, 0x7c695faf7c2f9c26, 0x7c038f917b7e7b82], fw [0xbbb21e42bb810343, 0xbb667c43bb519119, 0xba84d563ba2e42b3, 0xb9f56c8fb9e32d4c, 0xb976b931b8ec05a6, 0xb8e43f49b819a9cc, 0xb80de2a3b7732f95, 0xb7370d03b69e7aaf, 0xb5fddea1b48ecd1f, 0xb244507ab1e6e5e1, 0xb1a077b1b150c79c, 0xafe565a9aeccc301, 0xae1c3a0bae08587f, 0xae0672cdadfac750, 0xada4fc04ac9748cb, 0xac62eb34ac3c39c3, 0xac103afbabf214ca, 0xabb2b75ea98d3f69, 0xa948ff5fa8ae7e26, 0xa7d49f71a6daf4e0, 0xa5ab7deea5a50483, 0xa54eede1a4f67474, 0xa4b1ddb7a3352b44, 0xa2c31c10a2902748, 0xa24a02d9a2348820, 0xa1774a60a0b3d666, 0xa019c4689ffc5c73, 0x9f85ac4d9f508949, 0x9f0f1ce09da24ae0, 0x9d50b37c9d4ce4e1, 0x9d4827ce9cdb70a4, 0x9ca231339ba44a11], fw [0xd91d10cdd8fab5aa, 0xd89b84d0d86c649f, 0xd6c40cf4d65f75ec, 0xd643fd70d50cd6dd, 0xd37044edd329618e, 0xd2949db4d264c5e4, 0xd24a1010d1ebeb0e, 0xd173560cd029974b, 0xce0c1755cde26dbc, 0xcd123862cccbe002, 0xccb1e8bacc0b4630, 0xcba128aecb1e3a9b, 0xcaeb2b86ca3d679f, 0xca01eee9c9b404f3, 0xc9ad2ae7c8aac941, 0xc7fd4eccc7f59f2b, 0xc7d80f95c72aeded, 0xc6c62839c68c3f18, 0xc61f6479c5cbf303, 0xc59e8994c5920c6a, 0xc5551885c53a2610, 0xc5114f5dc478ce4e, 0xc469f790c42046ba, 0xc40a021ec34d11d3, 0xc30249ecc2f1725a, 0xc2d2db8bc1e5daf3, 0xc1ce80b1c152f9e3, 0xc0be220fbfc568b1, 0xbf63bff3be5458fd, 0xbd9f1171bd877c10, 0xbd84b061bd4c8de9, 0xbc7c3832bbd21c03], fw [0xf51aab0ef501d46a, 0xf3e07a34f3dfebfc, 0xf349106cf2d7af29, 0xf20767ccf1f9bf3f, 0xf1ad3732f191ec39, 0xf188de09f14f7d5a, 0xf0c298acf04914d0, 0xefb6292eef553693, 0xeee7a8faeee0db27, 0xee86b23cee749b9b, 0xee4c86f7ecc8f3b4, 0xecc07a0aecb5cdb2, 0xec72c791ec2540de, 0xea559687e9ea8848, 0xe9c1d924e997a6e0, 0xe98f0ab4e894a2e8, 0xe6df85d6e6d3fc6a, 0xe5fe2264e5e373b1, 0xe5994a27e562ecb6, 0xe54a1612e4a9ca78, 0xe3b28d28e362188b, 0xe32d9bcee3228311, 0xe315a6fde2e0afbc, 0xe2df4f33e16787e6, 0xe160ce14dfcca85e, 0xdf21d424de76c2c6, 0xddf25d32dd316e5d, 0xdd138c4edcec78d9, 0xdc814d7edc6764ca, 0xdc14b691db9f4dc7, 0xdb72890edb719eda, 0xdac03185da3c1ea0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff4bd64efebf4a9b, 0xfe7086f4fdf21dc0, 0xfd8b1a7bfcc57f20, 0xfc810e0cfac1a39c, 0xfa8ed66afa7df854, 0xfa2bfbeaf90db492, 0xf8721548f7d3c6e2, 0xf7519705f69b139a, 0xf662b72ef5e7ca77, 0xf5c0ab0bf53e1f82, 0xf52a581cf529083d]]
def HTl8 : List ℕ := [fw [0xb7732f95b6a89a18, 0xb69cd2efad5bb34d, 0xa433f4cfa340ce03, 0xa0063aac9d9e0d2c, 0x928c9b3a90449e1b, 0x9013831c8d56fe03, 0x86e61a9b8674ba81, 0x864512538506e81c, 0x814810ee80a68d6f, 0x7f31ffa57af84ffb, 0x76af82af7600e5eb, 0x71fcc6146622dca9, 0x64b1ccf563af6b4f, 0x62aa162f61350041, 0x5bad09ed5a7d92fb, 0x59f5d1ed5585eb73, 0x5479ae03524f88c2, 0x503a72454dfe8bd5, 0x4dc460904beaa12a, 0x4a6da38544dac64f, 0x44c1efab428d8096, 0x425728cc3d6a36cb, 0x3ca947f63c8b65e7, 0x3bf927173b172760, 0x3894ea6638135e69, 0x32e81e8624ccf21e, 0x24b1ffa923e1d129, 0x2035fba81bf411cb, 0x1af8dcdc1863df3f, 0x11bc2a130f5d3f42, 0xd72a0e90bb4135c, 0x74c790a05235787], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffc1a0ac7, 0xf662b72ef476bac3, 0xf3b7f889f1d800b8, 0xf017ce55efde6da6, 0xede426dfed769946, 0xe826972ce7239334, 0xe562ecb6e2417d74, 0xe1bc8c1adb7b6925, 0xdaf65516d8cb0eec, 0xd552fd40cb5ad04e, 0xc9ad2ae7c890df35, 0xc68c3f18c6848f77, 0xc666ffe1c5551885, 0xc45ae34fc420fcb6, 0xc2af3706c1dc021f, 0xc05d70fdbe5458fd, 0xbbdb7e35bb667c43, 0xb9f56c8fb8bd32ff]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 7
  | 6 => 14
  | 7 => 9
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x3236ab
  | 4 => 0x25cb9e
  | 5 => fw [0xe4438c60, 0xb941e6a09493e904, 0x6d9a5ece4dabed7e, 0x27a0d12500abf967]
  | 6 => fw [0xf4cc5613e2daea9b, 0xcfb239b7bded47e6, 0xaa0a6a5c97ebe538, 0x840ed23d6d9a5ece, 0x5edc7f694ebd371b, 0x3f97434c295d98ce, 0x14fb88aa00305a54]
  | 7 => fw [0xf529083d, 0xda3c1ea0bbd21c03, 0x9ba44a117b7e7b82, 0x5fc22d82471be80e, 0x26230f5d01b35b8d]
  | 8 => 0xb8bd32ff05235787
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
def PTl3 : List ℕ := [fw [0x16341000, 0x4232000b340000e3, 0x1000a3010015343]]
def PTl4 : List ℕ := [fw [0xa0353009, 0xa3530022330001f3, 0x41001a3320115350, 0x2a23100ce35100, 0xd3410089313001b, 0x2210002313004c35, 0x3001334100203320, 0x55323003d302005, 0x3350002433200283, 0x5300f13050002352, 0x1e303006634200, 0x2535100b23420008, 0x323009a351006430, 0x40027321006a3010, 0x87223004c341007, 0x34200c4332011b3, 0x32002f2040034341, 0xa2341002623200, 0x3c341002f3120033, 0x2320029232001333, 0x10012331000d3510, 0x135100df303001, 0xb343000430200d83, 0x130032341005f341]]
def PTl5 : List ℕ := [fw [0x71321006e34300, 0x46221003d7310030, 0x342006c343009c75, 0xe832100373420, 0x643140178751025, 0xb360004f215016d7, 0x51006f3030012331, 0x1ad321003332000, 0x4c34200c3220017d, 0x3210047343004634, 0x3004534200e43400, 0x40354000a730003, 0x9343000233000373, 0x1200343130031343, 0x12775001ea36101, 0x8836200123610047, 0x315003f303018236, 0x401a9312017d3620, 0x1de3610175364001, 0xf341018072101787, 0x2100183240014313, 0x54340002430400, 0x3d75101cb321011f, 0x360016d721000733, 0x1005f341001c3040, 0x53310004323002, 0x1361000131300092, 0x500543210143363], fw [0xb3331010a30400, 0xec34300a93420089, 0x3600104303009f35, 0x15934100da3230, 0xd935401ba312023, 0x236300d434300853, 0x6200d1323022d352, 0xcc323009c73000, 0x9734100c733100c6, 0x3130048232008f34, 0x1008e35100b83130, 0x873430132341004, 0x221007f33200b53, 0x3200b434301a2341, 0x217721007e34200, 0xae32300ad34300ab, 0x343007833200aa35, 0x400a633100023500, 0xe4350005f351005, 0x43600059221009d3, 0x4000983410061343, 0x97331009431300, 0x92323009134200f5, 0x331008e341004f23, 0x2008833200873130, 0xea3410084343008, 0x231301d136200503, 0x5100503410007351], fw [0x9d350002235100, 0x9d360001733101cc, 0x3310127730001435, 0x1001e360000e3410, 0x1734100c936202a, 0x4362000833100c03, 0x3200a7360000e351, 0x7c351000834100, 0x334202c43030146, 0x312011bb5200d734, 0xf534100eb3600, 0x1736100fd73100b, 0x3341013e35402397, 0x5101787410091350, 0xe361013334300, 0x83610002310012c, 0x33100a722400e433, 0x16d741026e3630, 0xfa302000e301011, 0xd343011933200083, 0x100033020112332, 0xcb341003d74100, 0xe3310189341008e, 0x36100bd33200bf35, 0x1014475100a73030, 0xfc32401fc32000b, 0x835300d7330000e3, 0x21007e35200f0343], fw [0x50331000333201, 0xaa35000fd74100d7, 0x3500061302006536, 0x1d934200873510, 0x52360002f36100b, 0x136200c1304007f3, 0x6100572320026362, 0x1d3332012a36100, 0x70321001d33101c8, 0x31200dc310005721, 0x501bf33200e43600, 0x1b73230077313011, 0xb752003db3101b43, 0x42009432101b2312, 0x6362008535200, 0xdc36101a6342007e, 0x362002e321004b34, 0x2015a35101593510, 0xc325001fa341001, 0xd3210012351003c3, 0x4100213620037341, 0x145350010721400, 0x613630050361002c, 0x32100c3260013d34, 0x2004b362023a3610, 0x185342000d362000, 0xc362002234101323, 0x5100c0351004b302], fw [0x79332004a36300, 0x6a31200493620027, 0x31200e4321007931, 0x3026034300453630, 0x4336300b3351010, 0xf353004136301d53, 0x6003b36300db362, 0x3236300f236100, 0x3d721002f3630012, 0x3410028363005433, 0x1333100263630, 0x63320025362004, 0xe321002036300be3, 0x600021321001b363, 0x42331001936300, 0x1636200853420013, 0x36200d5353005631, 0x301e334100093620, 0x83510113321000, 0x636302a332100033, 0x6300033520000363, 0x15e261000a72000, 0x9e36201d93320193, 0x232000a710021033, 0x201cc34100613530, 0xb2360002f351008, 0x1321018a342011a3, 0x10033f321015c351], fw [0x1af35200ce36300, 0xca36300c83630009, 0x31300a4332001434, 0x301a831200c23630, 0xbc36200bb364000, 0x532100b0362013f3, 0x5100af3630190342, 0x1df36000a836300, 0x66332005b32100a5, 0x362008133100a136, 0x3009532300933640, 0x91363009c720008, 0xd3230194360011a3, 0x610083362013b362, 0x2340013536000, 0x7a364014d3410079, 0x35200ed351007636, 0x3007536300743620, 0x523400123360003, 0x13210029313006b3, 0x6202023320069363, 0x2360006236400, 0x60362005e363005d, 0x36301ff306013134, 0x1010636001313510, 0x126303002f331000, 0xa750011a314004e3, 0x2300393210026332], fw [0xf323, 0x11a351005134101, 0x447210137363006d, 0x3210061303005c31, 0x4012a36301283640, 0x2a53320030301000, 0x3362011a332003d3, 0x31009d3210127720, 0x115363000a74001, 0x1336202a234200e2, 0x331010e363005233, 0xfb36101133610, 0x2a3410105362010, 0x3362005721601dd3, 0x6200f836200f7362, 0xf436300ee36400, 0x3434301d636100fd, 0x721021430400e736, 0x300e236300472200, 0xdc341007c341000, 0xc331005235003023, 0x43005721400d3362]]
def PTl6 : List ℕ := [fw [0x30372001c34300, 0xbb750000b741001a, 0x3130019343011537, 0x21534000557030, 0xab6200bb100000, 0x1743000234101043, 0x50003733000dcb02, 0x1ad73100c876100, 0x15313000537001e1, 0x35100a476100e637, 0x20012343001d3040, 0x15a3420058330002, 0x237101dd351000b7, 0x6100a53030010313, 0x4437000f733201, 0x9d742001a371015e, 0x3410009313009775, 0x100d537400083030, 0x73120006332000, 0x1763010232100053, 0x1400043320003313, 0x233100aab3101, 0xcc341008975100da, 0x3510001331000d32, 0x1000b72101363700, 0x15a362000100000c, 0x4373003034101cba, 0x200563400174350], fw [0x25332011a37300, 0x463430044341000b, 0xb510013261001e35, 0x10112373003e3410, 0x20341003c702006, 0x9320011037201023, 0x4000ce2200005340, 0x12e37000ca37100, 0x1b303010d373000c, 0x350003a332003c00, 0x3932300493140, 0x373540020331010, 0x3500034343003c7, 0x5201063730149203, 0xdc761006534000, 0x3334100323530031, 0x331002f323002720, 0x6011f321002d3430, 0x2c313000533000b, 0xbe20002a33200bbe, 0x5000c875100fa323, 0x27343001130400, 0x2634300f8373000b, 0x730000a730002433, 0x1002335400cd3210, 0x1df206010d350000, 0xb731002231300003, 0x5000213410023207], fw [0x12d761005333200, 0x6834301492040066, 0x353003d371006433, 0x20055753003b3210, 0x25342013f323009, 0x63400171721015a3, 0x32013e3740060331, 0x20351013d32400, 0xca315005e34300e4, 0x3070138374007037, 0x2005c31300402320, 0xd0303015e312005, 0xa354003534102153, 0x6000593130057331, 0xba21003634100, 0xbbe40005533100a7, 0x340000a76200a633, 0x100a735000550000, 0x25372003f361005, 0x635001a735101233, 0x7200ab221003cb63, 0xae752005576100, 0x3f341011f3720020, 0x3710027221001324, 0x1011d37200557230, 0x4b3310025341016, 0x201004a31200563, 0x7001de7420048343], fw [0xbfb4100d9b2100, 0xbb7400165374008b, 0x32100a5371007b33, 0x8a33101c13310, 0xaa70300ef721006, 0x3341000175300873, 0x3101342210133370, 0x6a321004021501, 0x7173100df3710149, 0x22000bbf50005337, 0x20215330003d3510, 0x4c370006333100b, 0xbe10000b740000a7, 0x4000563600080341, 0x3a352010233001, 0x2350007d3540036, 0x3510155373015437, 0x400e6321000ba510, 0x793130057351010, 0xa371003834100773, 0x3201513720184713, 0x75313005d35100, 0x55341014e32400dc, 0x7210053342007234, 0x3007131300ce2600, 0x55743006f342006, 0xe34300bb50000733, 0x400023221006d354], fw [0x172100cd30601, 0x3576000bc3210089, 0x721000e301000336, 0x100aa76300833410, 0xb301008c331000, 0x371010a36100dc7, 0x5100a37610082343, 0xb134300b033100, 0x410000ce2050081, 0x341005b21500ad33, 0x200ab35300aa3310, 0x5d37100a734100a, 0x6341008333100033, 0x100aa000000b321, 0x69330001623200, 0xca361000030100ef, 0x331009f343016f32, 0x3000832000522210, 0xae742009e341005, 0x33520073321016e3, 0x7200633710070341, 0xa3752007634100, 0x993530068321000b, 0x75100b8371004d36, 0x10013271005b3030, 0x76331003835100a, 0xf372006a331008f3, 0x43008e331003c763], fw [0xe4343008135100, 0xc340000e341001e, 0x372006d36000e170, 0x3000b33100253620, 0xbf7510010361005, 0xd33100df34300de3, 0x410008340000e351, 0x5321009437200, 0xb34100d831300d7, 0x3410000321000334, 0x1009d36100cf3310, 0xaa7430077352000, 0x8350001436100003, 0x410072371006c371, 0x10434000ce33100, 0x9370006d32100bb, 0xe43017576100ef75, 0x1005b37000883710, 0xca34300aa75300b, 0xdb120135b6000c73, 0x4300003510100340, 0x44360000032300, 0x337000143010061, 0x214008231300c234, 0x3000e37100383710, 0x14437000a9221000, 0xb3610063351007b3, 0x5000093610008370], fw [0x1d6323009a30301, 0xa34300393520108, 0x3130056321003034, 0x2010237001bd2710, 0x3e303010531301c, 0xa351003035201bd2, 0x1002f35200b5343, 0xb436300efb6200, 0x9f304002c3210101, 0x343000ba4100dc34, 0x100a8321007d3700, 0x15d32100ff343005, 0x576301c237300443, 0x2100253700097762, 0xfb34100a035100, 0xdc731005d34100d7, 0x351009b361001e34, 0x2007c23200dd3130, 0x536000d9741009, 0xd33100f1353001e3, 0x5200943420093353, 0x19d712003030200, 0xeb3320001b210014, 0x34101b1373017575, 0x1008632100cf3610, 0x8534100f530500b, 0xd73000bf74100103, 0x51008235300bb720], fw [0xbbe15011a33100, 0xbb6101492700001, 0x74101cb761013334, 0x3002530201933130, 0x5736300bbf53010, 0x43600000331012c3, 0x13012e3400025352, 0xb6321007d30500, 0xbbf12012734100bb, 0x4050097731012533, 0x2002030101003600, 0x3833100bbf4200b, 0xb50200bbf10007b3, 0x60002036100ac321, 0x73330008973100, 0xae71200c8762008d, 0x340003637201ca37, 0x1015b34100023210, 0xfd332002d22100d, 0x135301e4323000bb, 0x1000c33000bb103, 0xfa36000bbe1401, 0x13343013574100fa, 0x35000b933200c335, 0x2014533000017310, 0x10e35300ef731001, 0x3232002d20600533, 0x6200bb1050035370], fw [0x135331010437000, 0xf332000e361000d, 0x373000c372000a36, 0x2013572100612510, 0x9351001f351000, 0x7373007033200733, 0x60001e3320152343, 0x38361002c30400, 0xb720003f3510003, 0x3510094362003d30, 0x1000036100703420, 0x75370014b331006, 0x534100f623200fa3, 0x30003d36100bd740, 0xa7360001132100, 0x1433100ce2700061, 0x2710061221010931, 0x400ef76200bb7300, 0x6535100bb50400f, 0x1221008237300017, 0x30095360015c321, 0x8032100f435200, 0xb6341011b341011a, 0x341003f371004434, 0x70362000e3310, 0xa4741013b353009, 0xd371002935101393, 0x5300923310013251], fw [0xaf342001d31200, 0x7636100dd373002b, 0x372017a232017b34, 0x30093372000c3100, 0x17833100a8303004, 0x732100b036300f02, 0x3200e874200af352, 0x28373007335001, 0x66b62009f3050014, 0x3300062312008936, 0xa334101703530, 0x95370003a30100f, 0xe7230024372008d3, 0x5000ef74101d3201, 0x22374008137200, 0x213730020373003c, 0x732001f374000a76, 0x109371005f3610, 0x1b372000c32100a, 0xf362001a37400183, 0x7300303320087370, 0x9d341001633400, 0xb83630005350000a, 0x7100001b31001435, 0x1001337400b23730, 0x953300012372015, 0xd3530011323015c3, 0x4300dc7410010374], fw [0x5132400e234100, 0x6533100fc373004f, 0x373014735100db35, 0x1008c321004e3240, 0x12e35000e235100f, 0x2370003f331012e3, 0x6000ec373008c301, 0x9f370009435200, 0x3c742004a3730049, 0x3240083370008c35, 0x10047324002e3120, 0x45373014d361004, 0x5321021535001473, 0x3200b53720042313, 0x41374004037400, 0xfe75300f9232003f, 0x323008335100c135, 0x100c9352003d3730, 0x1183500082363003, 0xc36300a5372003b3, 0x2300bb10100ec303, 0x139321003837200, 0xc136102153700153, 0x3400035372007630, 0x1016673100a4b020, 0x183353003c762003, 0x33730137307000b7, 0x60000a750000bb41], fw [0x61261007837200, 0xbd71200763730074, 0x373000c37000a936, 0x10073373006c3410, 0x71374000a72001a, 0xe331005a321011c3, 0x63006c373006b373, 0x73370006a37201, 0x5636100693730067, 0x37300663740055b3, 0x1006536100013210, 0x12e3300063373006, 0x2373000b101008e2, 0x2100a371200f7342, 0x166762014925000, 0x943610060372019d, 0x732000176100cf35, 0x1013573100ee3410, 0x3c71200ec343005, 0xd373005c37401043, 0x3000373210031320, 0x10636200fa37000, 0x897600078321014d, 0x332006c33100ec35, 0x300e732100593740, 0x1492600058372009, 0xc37100f7362000c3, 0x6000533730052373], fw [0x9f303000ba6101, 0x99351009c37300ae, 0x7620002303012a35, 0x300fa34001ae3410, 0x1f6343009a374009, 0x833201c6350008b3, 0x7001cd3410166741, 0x153350009736201, 0x7437000822130094, 0x3730092372009137, 0x20090372006c3610, 0xbb210118330010, 0x2360008d371008c3, 0x7301cd331013e361, 0x148304002d20700, 0x8a37200ae7320088, 0x3730095350008637, 0x3012a37301b13710, 0x843740029312008, 0x337300a373200af3, 0x32001b321010f321, 0xbbf13007d33000, 0x4435001b635101ae, 0x3710156341007f37, 0x1007e373000d3040, 0x95340007c37400d, 0xd363004322102093, 0x70002d20500feb12], fw [0x19a2600, 0x1751009c331009, 0x2361010637101be3, 0x5100143210001723, 0x9f360009776100, 0xe233100b93340106, 0x35200b837400b337, 0x40003371007c2140, 0xb75000bb710003, 0x2304008976101192, 0x3200a622100ab374, 0x1ad762019b32100, 0xa937300fa32100d3, 0x32100e876100a370, 0x201c633001b13410, 0x12a343000bb31009, 0xf321008333000563, 0x300cb331009e373]]
def PTl7 : List ℕ := [fw [0xa313003238000, 0x1c7610044341001b, 0x3400019b70002f38, 0x200093130022e650, 0x197610042f10002, 0xd382000d37000162, 0x8000492800028760, 0x61770000831300, 0x22f0600533800007, 0x3320022105000a32, 0x100063420022f050, 0x2b3240014720001, 0xa3700022f6300007, 0x4100133600014761, 0x5353002877000, 0x838100293820055, 0x3040000751004734, 0x43420000b730, 0x33530026350002, 0x4b31000235300553, 0x500473030000761, 0x13430023b1200, 0x3b3030042e100022, 0xb210000312004f73, 0x1002240200000000, 0x72800022e32002, 0x2103004d73100237, 0x5200227410020b31], fw [0x18332001734200, 0x22e6300163530022, 0xe520031221002638, 0x935000207020, 0x447120000731000, 0xd3600042e3000393, 0x8100533700028720, 0x37321004638000, 0x22e5300133410012, 0x3420011330000822, 0x10022e0300103420, 0x3b3600036b31005, 0xc2300014751000f3, 0x41000e312001a340, 0x24761002134000, 0xd341003a370000b, 0x2210022e64001e36, 0xf22100237720, 0x22e020022761000, 0x77300147500042f, 0x40000a3700022102, 0x36b41000a35000, 0x207710002240001a, 0x380000e204004c36, 0x1005030400473050, 0x33324003a303002, 0x2e610022f52000c3, 0x420002270000b353], fw [0x22762002475100, 0x233120022e210022, 0x3210023000002135, 0x3001c74300220000, 0x1a3210019732002, 0x773004fb61001cb, 0x7200403810023762, 0x28750004d33100, 0x22500000d321005b, 0x27000227510042f2, 0xd3800022e510, 0x22f410019742001, 0x4371002270200032, 0x21001f3130011380, 0x22e04003e37000, 0x1e3130042f300020, 0x761001c763003b38, 0x1d34300143310, 0x22800014a71001, 0x4730001976200133, 0x2100093600011340, 0x3c3810022f0100, 0x14a21004f7120049, 0x2200049204001432, 0x1001c751003e3300, 0xd3400011320000, 0xb206004d7120014b, 0x7200197510032350], fw [0x55380002035100, 0x59332001c7720022, 0xf310042e60002b35, 0x3000d35000287300, 0x2a3530016221005, 0x13820028731001e3, 0x40002a2070029343, 0x42750002874100, 0x367030028b72002d, 0x2210042100002474, 0x3001934100263700, 0x553030024b72004, 0xa617002374100287, 0x610022732000d330, 0x4e381003237000, 0x1477200427600023, 0x751001b321002274, 0x2004a7130022f610, 0x20703001e370002, 0x6340002730200247, 0x6300207430013380, 0x26313002250100, 0x22e540025331003f, 0xb3100473240023b0, 0x3001434100463820, 0x207530011350000, 0xe205004532300393, 0x8000237710009380], fw [0x1b370000074200, 0xa38000237310047, 0x306001e380005030, 0x800022600022e060, 0x7320042710002, 0x2f62004a61600373, 0x5300197020022f64, 0x207230042e4000, 0x14361003a380003e, 0x3400028772003532, 0x10022f03003e3500, 0x22406004a101001, 0x137000093400022f, 0x5300225030036761, 0x9303002477200, 0x1a350001c7230022, 0xf210000712003335, 0x30014a610028b510, 0x221040022e05003, 0x331004e38000133, 0x400021321001a330, 0x26330004738000, 0x222100221060028, 0xb210055382002e35, 0x30053350002d3430, 0x14740003a340004, 0x2e20002c3310042e, 0x50004a7140022e42], fw [0x36772000738100, 0x1430100402210055, 0x3600040343000131, 0x4920500292210, 0x63830014351001, 0x4a510014b41000f3, 0x200193700047370, 0x1b380001a36000, 0x53840009321002e, 0x3800000b12000438, 0x3003c343001f3710, 0x42740001e350000, 0x3324000834100007, 0x200007520002384, 0x1b330001e32100, 0x5f380004e3700042, 0xf500028740000132, 0x1000077100003730, 0x3b353000e260000, 0x53600028a5100553, 0x7000093700028721, 0x1c361000a36000, 0x3934300007720049, 0x2600036743004250, 0x2a22100383530, 0x24723000e280000, 0xe230002e30400367, 0x5300225050036b72], fw [0xf383001477100, 0xe383001cb610014, 0xb210026360004d74, 0x1004a743000d3830, 0x42f600019770003, 0x93210013330004a7, 0x5300147310020b51, 0x44741001472100, 0x427200042e650036, 0x7230038360001c70, 0x3002833100447510, 0xa3400042e41004, 0x4b73001f302001f2, 0x2100283410028b71, 0x14b61003f74300, 0x42b6100083020039, 0x3700014101003832, 0x10042e43000c3030, 0xb3840019b41002, 0xb221000a3240042e, 0x63003f7530042e12, 0x53330003236000, 0x3fb7200221000014, 0xb71004a703000938, 0x20028361003a3500, 0x273700020b02002, 0x3351004830600433, 0x210008384003f763], fw [0x4f773001f38400, 0x3f723000a3030042, 0xf53001e384003b30, 0x5004d77300197410, 0x5f3040042405004, 0x2506001d32100533, 0x60001c7730042f42, 0x42502003a36000, 0x1c372003e380001b, 0x32300133700022f0, 0x20032330001a3820, 0x197720014770001, 0xb36000447730014b, 0x1001c7710042103, 0x22f04004276100, 0x19771003b3400024, 0xb710018380001738, 0x3001474100421050, 0x1b3500042e13002, 0xf3510016384003f7, 0x720015371000e270, 0x23703001335000, 0x2371200197310014, 0x3720013383001238, 0x30042f6200113820, 0x28a41003b370001, 0x3830000762001e3, 0x300323210014b31], fw [0x22e01003, 0xe360004927000427, 0x3000425040020751, 0x24703004473100, 0x24b210021324001c, 0xb310032340001620, 0x4002832100332210, 0x19b210027330002, 0x8b610053340001c7, 0x4100147600042e64]]
def PTl8 : List ℕ := [fw [0x7500000e5000, 0xf400000f610000, 0xe630000e520000e6, 0x10000e530000e640, 0x7600000101000, 0x1020000f760000e, 0x600000f520000107, 0xf120000e6500, 0xf1300001050000, 0xf750000f630000f1, 0x40000b2000004020, 0xe320000103000, 0x740000077200003, 0x710000e730000770, 0xf320000e6200, 0xf7100007300000, 0xe700000e10000071, 0x40100004030, 0xf540000100000, 0x7200000e3000005, 0x400004000000405, 0xf50000050200, 0xe4000004070000, 0xf650000e720000e1, 0x20000f4200005010, 0x5060000e43000, 0x4040000f740000f, 0x430000e710000752], fw [0x5, 0x500007120000f62, 0xe750000f6400, 0x40600005070000, 0xf5300005030000f2, 0x10400007710, 0x1060000e14000, 0xf730000e420000f, 0x300000f100000e76, 0x7320000e5100, 0x7420000f720000, 0xf600000b71000050, 0xe540000e740, 0xe130000f70000, 0x7620000e2000003, 0x2000000000000f51]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 104 (Sgen 104 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_3_0_6 : span (Z 3) 6 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 6 0 = true := h_3_0_6
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_6 : span (Z 4) 6 48 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_0_54 : span (Z 4) 54 0 = true := @span_join (Z 4) 48 0 6 j_4_0_48 h_4_48_6
theorem z_4 : span (Z 4) 54 0 = true := j_4_0_54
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
theorem h_5_432_1 : span (Z 5) 1 432 = true := by decide +kernel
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
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_49 : span (Z 5) 49 384 = true := @span_join (Z 5) 48 384 1 j_5_384_48 h_5_432_1
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_0_433 : span (Z 5) 433 0 = true := @span_join (Z 5) 384 0 49 j_5_0_384 j_5_384_49
theorem z_5 : span (Z 5) 433 0 = true := j_5_0_433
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
theorem h_6_864_8 : span (Z 6) 8 864 = true := by decide +kernel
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_104 : span (Z 6) 104 768 = true := @span_join (Z 6) 96 768 8 j_6_768_96 h_6_864_8
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_872 : span (Z 6) 872 0 = true := @span_join (Z 6) 768 0 104 j_6_0_768 j_6_768_104
theorem z_6 : span (Z 6) 872 0 = true := j_6_0_872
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
theorem h_7_528_6 : span (Z 7) 6 528 = true := by decide +kernel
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
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_54 : span (Z 7) 54 480 = true := @span_join (Z 7) 48 480 6 j_7_480_48 h_7_528_6
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_150 : span (Z 7) 150 384 = true := @span_join (Z 7) 96 384 54 j_7_384_96 j_7_480_54
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_534 : span (Z 7) 534 0 = true := @span_join (Z 7) 384 0 150 j_7_0_384 j_7_384_150
theorem z_7 : span (Z 7) 534 0 = true := j_7_0_534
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
theorem h_8_84_12 : span (Z 8) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_8_96_3 : span (Z 8) 3 96 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_72_24 : span (Z 8) 24 72 = true := @span_join (Z 8) 12 72 12 h_8_72_12 h_8_84_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_48 : span (Z 8) 48 48 = true := @span_join (Z 8) 24 48 24 j_8_48_24 j_8_72_24
theorem j_8_0_96 : span (Z 8) 96 0 = true := @span_join (Z 8) 48 0 48 j_8_0_48 j_8_48_48
theorem j_8_0_99 : span (Z 8) 99 0 = true := @span_join (Z 8) 96 0 3 j_8_0_96 h_8_96_3
theorem z_8 : span (Z 8) 99 0 = true := j_8_0_99
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 8 fT t → 10 ≤ t := by
  refine prove_base 8 104 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (1 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_110553__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_110553__k10 : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFAFFFFFFFAFFFFFFFAFFFFFAFAFFFFFFFAFFFEFFFAFEFEFEFAFEFEFAFA : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFAFFFFFFFAFFFFFFFAFFFFFAFAFFFFFFFAFFFEFFFAFEFEFEFAFEFEFAFA : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110553__k10.upper, PEqualNP.Outside.V_meta_110553__k10.lower⟩
