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
namespace PEqualNP.Outside.V_meta_94447__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x357135703571357) 64) 0x35713570357135f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 44, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 108, 112, 113, 114, 116, 118, 120, 121]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x212142428485, 0x915090a12142428, 0x48a8485090a12142, 0x4542428485090a12, 0x2a12142428485091, 0x5090a1214242848a, 0x8485090a12142454, 0x2428485090a122a1, 0x2142428485091509, 0xa1214242848a848, 0x5090a12142454242, 0x8485090a122a1214, 0x24284850915090a1, 0x214242848a848509, 0xa12142454242848, 0x5090a122a1214242, 0x84850915090a1214, 0x242848a8485090a1, 0x2142454242848509, 0xa122a1214242848, 0x50915090a1214242, 0x848a8485090a1214, 0x24542428485090a1, 0x22a1214242848509, 0x15090a1214242848, 0xa8485090a1214245, 0x42428485090a122a, 0x1214242848509150, 0x90a1214242848a84, 0x85090a1214245424, 0x28485090a122a121, 0x424284850915090a, 0x1214242848a84850, 0x90a1214245424284, 0x85090a122a121424, 0x284850915090a121, 0x4242848a8485090a, 0x1214245424284850, 0x90a122a121424284, 0x850915090a121424, 0x2848a8485090a121, 0x424542428485090a, 0x122a121424284850, 0x915090a121424284, 0x8a8485090a121424, 0x542428485090a122, 0xa121424284850915, 0x90a1214242848a8, 0x485090a121424542, 0x428485090a122a12, 0x1424284850915090, 0xa1214242848a8485, 0x90a121424542428, 0x485090a122a12142, 0x4284850915090a12, 0x14242848a8485090, 0xa121424542428485, 0x90a122a12142428, 0x4850915090a12142, 0x42848a8485090a12, 0x1424542428485090, 0xa122a12142428485, 0x915090a12142428, 0x48a8485090a12142, 0x457fffffffffffff, 0xfc00000000000000, 0x1fffffffffffffff, 0x7, 0xffffffffffffffc0, 0x1ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0xffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe00000000000, 0xffffffffffff, 0xfff8000000000000, 0x3fffffffffffff, 0xfe00000000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x7ff, 0xffffffffffffffff, 0xfffffffffffe0000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x7ffffffff, 0xffffffc000000000, 0x1ffffffffff, 0xfffff00000000000, 0x7fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x3fffffffffffffff, 0xfffffffffffffff0, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0x3fffff, 0xfffffffffe000000, 0xfffffff, 0xffffffff80000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x1ffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x3ffffffffffffff, 0xffffffffffffffff], fw [0xa0a14142828, 0x50585050a0a14142, 0x82c28285050a0a14, 0x16141428285050a0, 0xb0a0a14142828505, 0x85050a0a1414282c, 0x28285050a0a14161, 0x41428285050a0b0a, 0xa14142828505850, 0x50a0a1414282c282, 0x85050a0a14161414, 0x28285050a0b0a0a1, 0x414282850585050a, 0xa1414282c282850, 0x50a0a14161414282, 0x85050a0b0a0a1414, 0x282850585050a0a1, 0x414282c28285050a, 0xa14161414282850, 0x50a0b0a0a1414282, 0x850585050a0a1414, 0x282c28285050a0a1, 0x416141428285050a, 0xb0a0a1414282850, 0x585050a0a1414282, 0xc28285050a0a1416, 0x141428285050a0b0, 0xa0a1414282850585, 0x50a0a1414282c28, 0x285050a0a1416141, 0x428285050a0b0a0a, 0x1414282850585050, 0xa0a1414282c28285, 0x50a0a1416141428, 0x285050a0b0a0a141, 0x4282850585050a0a, 0x1414282c28285050, 0xa0a1416141428285, 0x50a0b0a0a141428, 0x2850585050a0a141, 0x4282c28285050a0a, 0x1416141428285050, 0xa0b0a0a141428285, 0x585050a0a141428, 0x2c28285050a0a141, 0x6141428285050a0b, 0xa0a141428285058, 0x5050a0a1414282c2, 0x8285050a0a141614, 0x1428285050a0b0a0, 0xa141428285058505, 0xa0a1414282c2828, 0x5050a0a141614142, 0x8285050a0b0a0a14, 0x14282850585050a0, 0xa1414282c2828505, 0xa0a141614142828, 0x5050a0b0a0a14142, 0x82850585050a0a14, 0x14282c28285050a0, 0xa141614142828505, 0xa0b0a0a14142828, 0x50585050a0a14142, 0x82c28285050a0a14, 0x167fffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x7ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff800000000, 0x0, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x1fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000001, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x1fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffe000000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000], fw [0xc4c18983130, 0x62606260c4c18983, 0x13031306260c4c18, 0x98189831306260c4, 0xc0c4c18983130626, 0x6260c4c18983130, 0x31306260c4c18981, 0x89831306260c4c0c, 0x4c18983130626062, 0x60c4c18983130313, 0x6260c4c18981898, 0x31306260c4c0c4c1, 0x898313062606260c, 0x4c18983130313062, 0x60c4c18981898313, 0x6260c4c0c4c1898, 0x313062606260c4c1, 0x898313031306260c, 0x4c18981898313062, 0x60c4c0c4c1898313, 0x62606260c4c1898, 0x313031306260c4c1, 0x898189831306260c, 0x4c0c4c1898313062, 0x606260c4c1898313, 0x31306260c4c1898, 0x189831306260c4c0, 0xc4c1898313062606, 0x260c4c1898313031, 0x306260c4c1898189, 0x831306260c4c0c4c, 0x1898313062606260, 0xc4c1898313031306, 0x260c4c1898189831, 0x306260c4c0c4c189, 0x8313062606260c4c, 0x1898313031306260, 0xc4c1898189831306, 0x260c4c0c4c189831, 0x3062606260c4c189, 0x8313031306260c4c, 0x1898189831306260, 0xc4c0c4c189831306, 0x2606260c4c189831, 0x3031306260c4c189, 0x8189831306260c4c, 0xc4c189831306260, 0x6260c4c189831303, 0x1306260c4c189818, 0x9831306260c4c0c4, 0xc189831306260626, 0xc4c189831303130, 0x6260c4c189818983, 0x1306260c4c0c4c18, 0x98313062606260c4, 0xc189831303130626, 0xc4c189818983130, 0x6260c4c0c4c18983, 0x13062606260c4c18, 0x98313031306260c4, 0xc189818983130626, 0xc4c0c4c18983130, 0x62606260c4c18983, 0x13031306260c4c18, 0x987fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x1ff, 0xffffffffffffffff, 0xffffffffffff8000, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0xfffffffffffffff, 0xfffffffffffffffc, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0xfffff, 0xffffffffffffffff, 0xfffffffffc000000, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x0, 0x7fffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0, 0x7f, 0xffffffffffffffff, 0xffffffffffffe000, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x3ffffffffffffff, 0xffffffffffffffff], fw [0x307060e0c1c1, 0x8381838307060e0c, 0x1c0c1c1838307060, 0xe060e0c1c1838307, 0x307060e0c1c1838, 0x1838307060e0c1c0, 0xc1c1838307060e06, 0xe0c1c1838307030, 0x7060e0c1c1838183, 0x8307060e0c1c0c1c, 0x1838307060e060e0, 0xc1c1838307030706, 0xe0c1c1838183830, 0x7060e0c1c0c1c183, 0x8307060e060e0c1c, 0x18383070307060e0, 0xc1c1838183830706, 0xe0c1c0c1c183830, 0x7060e060e0c1c183, 0x83070307060e0c1c, 0x18381838307060e0, 0xc1c0c1c183830706, 0xe060e0c1c183830, 0x70307060e0c1c183, 0x81838307060e0c1c, 0xc1c1838307060e0, 0x60e0c1c183830703, 0x7060e0c1c183818, 0x38307060e0c1c0c1, 0xc1838307060e060e, 0xc1c183830703070, 0x60e0c1c183818383, 0x7060e0c1c0c1c18, 0x38307060e060e0c1, 0xc18383070307060e, 0xc1c183818383070, 0x60e0c1c0c1c18383, 0x7060e060e0c1c18, 0x383070307060e0c1, 0xc18381838307060e, 0xc1c0c1c18383070, 0x60e060e0c1c18383, 0x70307060e0c1c18, 0x381838307060e0c1, 0xc0c1c1838307060e, 0x60e0c1c18383070, 0x307060e0c1c18381, 0x838307060e0c1c0c, 0x1c1838307060e060, 0xe0c1c18383070307, 0x60e0c1c18381838, 0x307060e0c1c0c1c1, 0x838307060e060e0c, 0x1c18383070307060, 0xe0c1c18381838307, 0x60e0c1c0c1c1838, 0x307060e060e0c1c1, 0x8383070307060e0c, 0x1c18381838307060, 0xe0c1c0c1c1838307, 0x60e060e0c1c1838, 0x3070307060e0c1c1, 0x8381838307060e0c, 0x1c0c1c1838307060, 0xe07fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffe00, 0x0, 0x0, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf000000000000000, 0x0, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff800000000000, 0x0, 0x0, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0], fw [0x3f807f00fe01, 0xfc01fc03f807f00f, 0xe00fe01fc03f807f, 0x7f00fe01fc03f8, 0x3f807f00fe01fc0, 0x1fc03f807f00fe00, 0xfe01fc03f807f007, 0xf00fe01fc03f803f, 0x807f00fe01fc01fc, 0x3f807f00fe00fe0, 0x1fc03f807f007f00, 0xfe01fc03f803f807, 0xf00fe01fc01fc03f, 0x807f00fe00fe01fc, 0x3f807f007f00fe0, 0x1fc03f803f807f00, 0xfe01fc01fc03f807, 0xf00fe00fe01fc03f, 0x807f007f00fe01fc, 0x3f803f807f00fe0, 0x1fc01fc03f807f00, 0xfe00fe01fc03f807, 0xf007f00fe01fc03f, 0x803f807f00fe01fc, 0x1fc03f807f00fe0, 0xfe01fc03f807f00, 0x7f00fe01fc03f803, 0xf807f00fe01fc01f, 0xc03f807f00fe00fe, 0x1fc03f807f007f0, 0xfe01fc03f803f80, 0x7f00fe01fc01fc03, 0xf807f00fe00fe01f, 0xc03f807f007f00fe, 0x1fc03f803f807f0, 0xfe01fc01fc03f80, 0x7f00fe00fe01fc03, 0xf807f007f00fe01f, 0xc03f803f807f00fe, 0x1fc01fc03f807f0, 0xfe00fe01fc03f80, 0x7f007f00fe01fc03, 0xf803f807f00fe01f, 0xc01fc03f807f00fe, 0xfe01fc03f807f0, 0x7f00fe01fc03f80, 0x3f807f00fe01fc01, 0xfc03f807f00fe00f, 0xe01fc03f807f007f, 0xfe01fc03f803f8, 0x7f00fe01fc01fc0, 0x3f807f00fe00fe01, 0xfc03f807f007f00f, 0xe01fc03f803f807f, 0xfe01fc01fc03f8, 0x7f00fe00fe01fc0, 0x3f807f007f00fe01, 0xfc03f803f807f00f, 0xe01fc01fc03f807f, 0xfe00fe01fc03f8, 0x7f007f00fe01fc0, 0x3f803f807f00fe01, 0xfc01fc03f807f00f, 0xe00fe01fc03f807f, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff8000fffe, 0x1fffc0007fff0, 0xfffe0003fff80, 0x7fff0001fffc00, 0x3fff8000fffe000, 0x1fffc0007fff0000, 0xfffe0003fff80007, 0xfff0001fffc0003f, 0xff8000fffe0001ff, 0xfc0007fff0000fff, 0xe0003fff80007fff, 0x1fffc0003fff8, 0xfffe0001fffc0, 0x7fff0000fffe00, 0x3fff80007fff000, 0x1fffc0003fff8000, 0xfffe0001fffc0007, 0xfff0000fffe0003f, 0xff80007fff0001ff, 0xfc0003fff8000fff, 0xe0001fffc0007fff, 0xfffe0003fff8, 0x7fff0001fffc0, 0x3fff8000fffe00, 0x1fffc0007fff000, 0xfffe0003fff8000, 0x7fff0001fffc0003, 0xfff8000fffe0001f, 0xffc0007fff0000ff, 0xfe0003fff80007ff, 0xf0001fffc0003fff, 0x8000fffe0001fffc, 0x7fff0000fffe0, 0x3fff80007fff00, 0x1fffc0003fff800, 0xfffe0001fffc000, 0x7fff0000fffe0003, 0xfff80007fff0001f, 0xffc0003fff8000ff, 0xfe0001fffc0007ff, 0xf0000fffe0003fff, 0x80007fff0001fffc, 0x3fff8000fffe0, 0x1fffc0007fff00, 0xfffe0003fff800, 0x7fff0001fffc000, 0x3fff8000fffe0001, 0xfffc0007fff0000f, 0xffe0003fff80007f, 0xff0001fffc0003ff, 0xf8000fffe0001fff, 0xc0007fff0000fffe, 0x3fff80007fff0, 0x1fffc0003fff80, 0xfffe0001fffc00, 0x7fff0000fffe000, 0x3fff80007fff0001, 0xfffc0003fff8000f, 0xffe0001fffc0007f, 0xff0000fffe0003ff, 0xf80007fff0001fff, 0xc0003fff8000fffe, 0x1fffc0007fff0, 0xfffe0003fff80, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7ffffffe000000, 0x3fffffff0000000, 0x1fffffff80000000, 0xfffffffc00000007, 0xffffffe00000003f, 0xffffff00000001ff, 0xfffff80000000fff, 0xffffc00000007fff, 0xfffe00000003ffff, 0xfff00000001fffff, 0xff80000000ffffff, 0xfc00000007ffffff, 0xe00000003fffffff, 0x1fffffff8, 0xfffffffc0, 0x7ffffffe00, 0x3fffffff000, 0x1fffffff8000, 0xfffffffc0000, 0x7ffffffe00000, 0x3fffffff000000, 0x1fffffff8000000, 0xfffffffc0000000, 0x7ffffffe00000003, 0xfffffff00000001f, 0xffffff80000000ff, 0xfffffc00000007ff, 0xffffe00000003fff, 0xffff00000001ffff, 0xfff80000000fffff, 0xffc00000007fffff, 0xfe00000003ffffff, 0xf00000001fffffff, 0x80000000fffffffc, 0x7ffffffe0, 0x3fffffff00, 0x1fffffff800, 0xfffffffc000, 0x7ffffffe0000, 0x3fffffff00000, 0x1fffffff800000, 0xfffffffc000000, 0x7ffffffe0000000, 0x3fffffff00000001, 0xfffffff80000000f, 0xffffffc00000007f, 0xfffffe00000003ff, 0xfffff00000001fff, 0xffff80000000ffff, 0xfffc00000007ffff, 0xffe00000003fffff, 0xff00000001ffffff, 0xf80000000fffffff, 0xc00000007ffffffe, 0x3fffffff0, 0x1fffffff80, 0xfffffffc00, 0x7ffffffe000, 0x3fffffff0000, 0x1fffffff80000, 0xfffffffc00000, 0x7fffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 5 => 68
  | 6 => 402
  | 7 => 425
  | 8 => 77
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xece6a23aeb5fe38a, 0xe776c9e4e390a2aa, 0xdadc5f13d90734bb, 0xd6650233d4072ef7, 0xd0d8f95dcfac201a, 0xcd03e118c6a9b79e, 0xc321ce1bc2dc4616, 0xc10366d6c0d4e4f9, 0xbdf3c7b6b878183b, 0xb84580f6b1e44ef8, 0xb19ca78cb032ed61, 0x9e5f4e389dbd30c1, 0x9b7281819a6c9ba8, 0x8dcd22f68d0b4524, 0x8cd5b1698ad21ff3, 0x830b269f765ee72c, 0x75527d1073e34357, 0x6ef9a97b6c945c62, 0x6b77436c673f1208, 0x64ead05963e8f40e, 0x6047047350c847cb, 0x4e37f5b64c84c982, 0x49d572fd494abb4a, 0x45e9e8f64209c696, 0x4110f6a43c9a18b7, 0x3c516fe23525a346, 0x34ce1f90347228f6, 0x32d3f10d2efe748e, 0x285c071112caaa71, 0xf8f03e50c15e2c1, 0xa9964b708f3194a, 0x6d081de018d71e6], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfbebd8affa5a4c1d, 0xf19aad22eecd501b]]
def HTl6 : List ℕ := [fw [0x2da66f512d780162, 0x2d2ebdd92ce9b4e0, 0x2cb5705e2bd4b962, 0x286875c627aaf786, 0x27a75620274b9889, 0x2742a2d725131873, 0x248c9f632473f967, 0x21bfdbb420ed9c68, 0x20ebb7b31f7c48c5, 0x1f37968e1ebf770d, 0x1e62d1451ce49ca6, 0x1c50c12f1bbac459, 0x1b83a7be1ae1edb0, 0x19077b6d18407aff, 0x181e1def174e1b77, 0x15ee754915878edd, 0x1482a81114339907, 0x13c2dc6c135fc534, 0x13080ce712e95bf0, 0x12938ecc122ddc41, 0x10bffd640f3cf0a3, 0xd6efc790bfb798c, 0xbdb4189091ed126, 0x8ad0058084bcd88, 0x7d1d75c07a6c201, 0x701d81406cd3111, 0x69848a505f397bf, 0x5e8cbce05b09017, 0x4f0ef4004e5551b, 0x4a29b17035c8644, 0x167a5f8013b5edb, 0xde36b8005f839d], fw [0x536a16b253009685, 0x52f8f8df52db81a2, 0x50a66ab94e37f5b6, 0x4cf5c5ed4cd26f05, 0x4cbd62254c6e4c69, 0x4b891f314b6131fe, 0x4a6707344a3334bf, 0x4a233ec447c86e54, 0x46caf23a45bc1656, 0x44406e8a42e45bd4, 0x428379ff422d7285, 0x41fc5ab241aa499e, 0x40a3a3004058b3fa, 0x3fb02f973f8a108e, 0x3f36c83b3ef5fb22, 0x3ec4f5753ea8c449, 0x3e7d1c4f3dd71a60, 0x3db4bd503c3e1d14, 0x3b7ccce5381ea0a5, 0x37b4b2bd376c28f9, 0x36fd338c3630ada3, 0x36021f40358df9d3, 0x348c8654340c8f96, 0x33ea3286334cdd56, 0x332ab80d32f5a6ca, 0x32a7559a328f6619, 0x31dda39d31d4b459, 0x3171e0ea3151b1ff, 0x3150b7ef305a7cb0, 0x2f200cbc2ec8888a, 0x2e69f0cf2e3a89a6, 0x2e390f152dc72ae0], fw [0x7ac83daf7a750c0c, 0x79c4d35a794a7be3, 0x78904976784ef993, 0x781a49eb77ab2095, 0x7788c38577077da8, 0x76bdc6907611dfb3, 0x75be97607530936e, 0x744f5da773a0e07f, 0x71cbdfe77165bbdf, 0x70bb150f70ac34ff, 0x709fa1da7042ae5f, 0x6ef9a97b6e08b9c3, 0x6da4337c6ceade26, 0x6b8c71466b45e71f, 0x6a910b0469a1b9ac, 0x697d75ef6939e320, 0x686c4f5f67e79318, 0x674bbd4765e4d376, 0x65ca625c65bcc512, 0x65a8bf97655e6cb3, 0x65126f6663a335ad, 0x632a5e3262fa7f9b, 0x615b7b1e5ffbdbab, 0x5ffb8f555fe6aa1c, 0x5fe273125eb73516, 0x5e2a4e295d7e674c, 0x5cd3e6f15ba0bc62, 0x5b9d637257ca40a2, 0x573c3cb056b5c23b, 0x568ae580565b06e9, 0x55a39f75556a45db, 0x5528aaf9540dea0c], fw [0xa77839b1a54cdc9b, 0xa5302df8a2fa4e75, 0xa103d4ec9fc49184, 0x9ed2874c9e748e3b, 0x9dc197349cbaeaf0, 0x9cb4e0da9ca532f4, 0x9c0a3fae9ba87f14, 0x9b5536c19b0f095b, 0x9ac732cf99e5fd08, 0x998fb18997681565, 0x969452469616a943, 0x95cc756a94b21d4e, 0x945f74869389b79f, 0x934ca9aa92478100, 0x91ddf44a91857b9b, 0x90fca805901b723e, 0x8f1415508ee3bf3c, 0x8e82293c8e5f7290, 0x8d3806338cf038d7, 0x8c1577b78bc38307, 0x8b5364738a96149e, 0x8a69833989cbcb26, 0x8980c80488744d24, 0x88705c85872e39de, 0x868c1621858d7030, 0x857d497685498a86, 0x83f744f9831506ad, 0x8203d35d81917e0e, 0x8188d9a980eed659, 0x801883e97f8381f1, 0x7f67d6987dfcbf7e, 0x7bb8512d7b9c8124], fw [0xcab97564c9ccc76d, 0xc8f018b3c8e81b85, 0xc7c55a07c74f8e24, 0xc6a9b79ec65d6da1, 0xc5c79573c5a2645c, 0xc549eecec5276aa8, 0xc4ff9360c4c994fc, 0xc2c058dac29c2a6d, 0xc28af997c07190ad, 0xbf5b9deabef82baa, 0xbe9c8874bd4c48d3, 0xbd2d4ebbbcf47868, 0xbce90ce2bc74c48e, 0xba48bcafb9b944e7, 0xb99cd5d2b807367d, 0xb7a1c086b72d89fb, 0xb70c5217b6e9a62f, 0xb5adfcc7b5485941, 0xb44b6b64b3c69749, 0xb2c5b69ab10f6545, 0xb032ed61afdc783f, 0xafd24b08af96bd9c, 0xaf8badb2af176765, 0xaefeb8e4aef3d485, 0xae9158b6ad7f80fa, 0xad518457acc4d93f, 0xac738e02abf4aece, 0xab06eaa6aae10280, 0xaac85d7eaa8f1b44, 0xaa4b4754a9f7eac7, 0xa9597739a86731c1, 0xa80e7253a7e8ffcb], fw [0xf1f65f72f0edf550, 0xef6a5924ef08c496, 0xee04d039ede6eac6, 0xeddf91e8ed52bc8a, 0xeb9ea1f9e966abde, 0xe8eb6d9ae698df74, 0xe5c9fd52e5aa0c64, 0xe4a35503e48ecb0b, 0xe413bbf9e3aaa6a0, 0xe25ea83ae1b8abd5, 0xe1964ec5e135a579, 0xe0597befe01928d8, 0xe00a6633dec7d31e, 0xde3c2444de290989, 0xddeaeaf3ddcf4e89, 0xdd5a8ba9dca69490, 0xdc74d936dac44041, 0xda930ec0da7aa93b, 0xda32e345da016f93, 0xd8870477d8164503, 0xd6de5807d5da1bb7, 0xd57c8549d568ea69, 0xd553725fd5293cf6, 0xd521e0b9d4da273a, 0xd4b4ace0d49b3904, 0xd41f3a8ad3ba033d, 0xd39af63fd3986f67, 0xd36aed81d33cafff, 0xd29f0f90d12fd5d7, 0xd0a81beed0950803, 0xcf5e65ccce139c67, 0xcd518e19cb05d809], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff10c49bfea5201f, 0xfe45d8aafe016ff1, 0xfd7655f7fab8801a, 0xfa4c243cfa29c72c, 0xf9cce041f9688a20, 0xf8d34f60f771e945, 0xf63e0bacf5d4e7cd, 0xf584af4af44dbd6d, 0xf41cc2e4f370dc07]]
def HTl7 : List ℕ := [fw [0x26b8321c25ab3ddd, 0x24b4b36a238ae200, 0x237ceeae233a06fb, 0x231e07172297da7c, 0x2261b9822212a3c6, 0x2120b2ad211eab5e, 0x209a0d66200ecd94, 0x1fd78c1c1e7e9d6d, 0x1e62d1451ccb3853, 0x1c7c22971bfa7604, 0x1ad393091ace4737, 0x1acca7d21a7afee4, 0x1a410aed19ecfaf2, 0x190bc52b19077b6d, 0x186078b7164d2ba1, 0x14b022811448c67d, 0x1442b7b4143e6edc, 0x140541e7140380cd, 0x13f243c6113c66f5, 0x10a954351086e16e, 0xf3cf0a30e7f6963, 0xe39dd730d33090c, 0xc6b6ebe0c4a4ded, 0xbfb38310bd50500, 0xbc6e42109c02087, 0x8e0b0d1086cd300, 0x76df2640738faf8, 0x63e83d105eb2506, 0x5bce1a0059a7994, 0x3345d35023aced0, 0x219e1e801f190c9, 0x1352c2f00359cfb], fw [0x4714cbaa4675b491, 0x45cbe5d844ac88da, 0x4320d01342cbcc82, 0x425320ad41bf0cca, 0x41b1a5d7417d9661, 0x411279373f7f3b99, 0x3e7e0d9b3d661144, 0x3d16fb883ca710c1, 0x3c72f42b3c61fdad, 0x3bc538dd3a90802a, 0x3a09a33039ba8d74, 0x39895254392d85cd, 0x38d8ccaa38c29df5, 0x380eba21377f75ca, 0x372341be36ff9cc1, 0x363df95f35f53deb, 0x35f0d853348c8654, 0x3444fd8f3423e77b, 0x340060e03359baff, 0x3353f15b32a7559a, 0x327f8dc53256eb7b, 0x32436c5531d29d1b, 0x3131f5893119ece0, 0x30f78fd030062b76, 0x2fadc2c22ea69545, 0x2e938fce2e3d2f88, 0x2dcf811a2d0491c5, 0x2beaa1622b0f6e1f, 0x2aadce062a90354f, 0x2a8f30ec2a411f93, 0x29bd257a288875c8, 0x280607e927d273b2], fw [0x73206b9372edf122, 0x723220cd714d3848, 0x71184f4f6fc2b7bb, 0x6fa26eb26e7a568b, 0x6e1e447e6d53b69b, 0x6d0fde1b6cab549e, 0x6b45e71f6b3e767c, 0x6a8830056a6dee48, 0x6a43283b69da31ab, 0x6889f18c68147eef, 0x66e40e2666d897fa, 0x66c1c4c96689823e, 0x652ae10c64fcffcb, 0x648707e46469f181, 0x644e6a9463bb9b60, 0x63b4932e62f916d0, 0x6209938c61ddd9f9, 0x615c365f60789d71, 0x606c27555fbe6b04, 0x5e593d565dfbc8b2, 0x5d4d640a5d400141, 0x5d2b82b259588104, 0x583f08c25721dc8b, 0x56cf621f548eb28c, 0x5323f89152db81a2, 0x51c4cd09505465d9, 0x504be3784fa64ae1, 0x4e9aea874e51f989, 0x4cbd62254c93d947, 0x4b028af64a91f03f, 0x4a39c240486cfacc, 0x47932ad34735f11f], fw [0x99f3d82899b367a1, 0x98f33fa5982d438b, 0x97006c9696c4df2a, 0x96b9cf4096aeeeb0, 0x9621f613949dc08f, 0x93d5332f93a1af90, 0x9327e51592ede371, 0x920f240e9096c5e8, 0x901ecf668f97dc35, 0x8f3d8d3b8eeb5194, 0x8e0a054f8d8a79ee, 0x8ce463e68c6f44c2, 0x8c642be08c1a0c44, 0x8a3bd05c89b92a7f, 0x8971438b88b3d5aa, 0x86d8c3938654449c, 0x8579a642856fb934, 0x856ac76684ac2bde, 0x8435b01383f744f9, 0x838b24cc836a5d8e, 0x82d6a0a28256e7d0, 0x823d2ae9808559dd, 0x8033936b7e9f2ee4, 0x7e9636f37daf6766, 0x7d4e02cc7cfa96f8, 0x7cb87bec7b7909a0, 0x7aeed8ae7a3e389f, 0x7a282d2f79b691d7, 0x790c15d878b39d29, 0x77f9178377ab2095, 0x7788c3857657d92d, 0x75edd02875e0dc71], fw [0xc1ccf6edc1b67503, 0xc1094531c03347ff, 0xbe99642cbd6092b8, 0xbcfce27ebcf33bb7, 0xbce90ce2bcda856e, 0xbcaaa6d7bc970bf7, 0xbc5b911bbbfeb01b, 0xba7967baba207971, 0xb9f64063b96bd290, 0xb8730c03b7e28405, 0xb68c8221b63d6c65, 0xb40254bbb24aebed, 0xb204bd3fb0f45099, 0xb097a908afa147c6, 0xadb071c6ad8b8f2f, 0xad83749dad3138f6, 0xacdfa852acb46abe, 0xac33cad0aa6ca27a, 0xa9fd5b76a9ee7a68, 0xa8efc671a8e9d585, 0xa7ee2d40a7318834, 0xa61df255a52f787a, 0xa502bd29a4b32f28, 0xa4172e70a3c818b4, 0xa25a39e5a1b958dc, 0xa18d010aa0caf760, 0xa007abbf9fffcd9f, 0x9f9c1a919f6c3bfa, 0x9e3a73a59e17c7bd, 0x9d7d7e599c338058, 0x9bdd99c19b9b395f, 0x9b89b19f9af4b8d7], fw [0xe3c66ae4e2f73219, 0xe0c07cdbe0597bef, 0xdfde5daadec3287e, 0xdea00ad3de82ffa3, 0xddeae8ffdcfc0e08, 0xdcf6fc88dc7f357a, 0xdb97ef17db7bdefb, 0xda9efd95da4fe7d9, 0xda32e345d92ca74f, 0xd86aee42d85be500, 0xd814d02fd7d19d8b, 0xd7b18185d7700b1c, 0xd6cd134cd61bee44, 0xd6016de8d57c8549, 0xd5293cf6d4b75287, 0xd4a62958d49b3904, 0xd48473fcd3ba033d, 0xd3235df4d315c03b, 0xd27647b3d0e6233a, 0xd082f4e5d033df29, 0xceb869adcdf8c77f, 0xccf81ee0ccedab32, 0xcb41dd87cb258fb4, 0xca42bdbbca1a23e3, 0xc9f2d59bc94906e2, 0xc8e81b85c8ac8e8b, 0xc8abbce9c845dbae, 0xc7de51c0c76d7ebe, 0xc7474a66c5808382, 0xc56d7c22c5276aa8, 0xc4fc3855c4124913, 0xc3156edac2f713e7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe6873a, 0xffe4b505fec786b9, 0xfe2b4c1afdab6f90, 0xfbe0aa95fbcd5a49, 0xfad0a8fafa362e70, 0xf6c1ca65f66b122c, 0xf61bfc70f5bd9966, 0xf4d84277f41cc2e4, 0xf3e0e4c6f370dc07, 0xf33fd8c5f2565466, 0xf2471238f0bc2f15, 0xf0b0ebdaefa6ff46, 0xeee753eeeedf1b09, 0xedfb529aed5caaf4, 0xec78f693ec2da5aa, 0xec1621e0ea379918, 0xe9fb4f51e9a8e874, 0xe9799ba1e8eb6d9a, 0xe88db348e797fccf, 0xe6f1a44be698df74, 0xe52a556de4899b16]]
def HTl8 : List ℕ := [fw [0xdcebbaf4dc066405, 0xda9efd95d98475f4, 0xd7df0d68d615757c, 0xd48acc82d3a71821, 0xd165baa6d082f4e5, 0xc9f2d59bc5b12131, 0xc4251e16bf990fd0, 0xbcaaa6d7ba517f82, 0xb68c8221b1484571, 0xaf73fd3cacaea510, 0xac2a59e3a83766bf, 0xa5c785baa4215d45, 0xa4172e70a32cd1a9, 0x9bdd99c1982d438b, 0x8f1c4ece88e77a6a, 0x8361a1e680e1892f, 0x7f5b65196fe1f738, 0x6c98e8f467b37b6b, 0x66d897fa621cfa3c, 0x61564ebd55a87819, 0x554c660c52db81a2, 0x519c0fd64f42a07d, 0x4e122fb43a09a330, 0x39ba8d74377f75ca, 0x35801b172f9b1c5a, 0x2e6412ad2a90354f, 0x2981423b26ad5d27, 0x237ceeae2261b982, 0x1ccb385319adaf53, 0x1860171715d4b6d3, 0x11dbef9411bd527a, 0xc4a4ded00359cfb], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd7b4d2a, 0xfbde440af66b122c, 0xf3786f76f33fd8c5, 0xf32959baf2f505aa, 0xf0ee4210f00ed25a, 0xe9480371e8634db8, 0xe30ecc23e1feca88]]
def NB : ℕ → ℕ
  | 5 => 2
  | 6 => 7
  | 7 => 7
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0xeecd501b018d71e6
  | 6 => fw [0xf370dc07, 0xcb05d809a7e8ffcb, 0x7b9c8124540dea0c, 0x2dc72ae0005f839d]
  | 7 => fw [0xe4899b16, 0xc2f713e79af4b8d7, 0x75e0dc714735f11f, 0x27d273b200359cfb]
  | 8 => 0xe1feca8800359cfb
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0xac351004035000, 0x7a100001f3500022, 0x3400060350000131, 0x3013a203007a1010, 0xdc3510047340000, 0xa3200048351001d3, 0x501773400022320, 0x4f350001134000, 0x7a10400cd33000dd, 0x3300009201004f34, 0x8a30101223500, 0xed34100da350011, 0x710000ef35000743, 0x5000e13500117103, 0x97342009634100, 0x10301011710400aa, 0x35100b2351017735, 0xcd350008a3510, 0x117102002b330001, 0xf340012234000873, 0x5100ff35000a9100, 0x17350004235000, 0x921500a91030139, 0x100001135000fb35, 0x100ae350004c3500, 0x1f33000a910100a, 0x7350007a10301162, 0x4000a35000dd350], fw [0x5935200103, 0x510087341007a102]]
def PTl6 : List ℕ := [fw [0x163100001636100, 0x4235100193060061, 0x360012d36000eb35, 0xa036000b31040, 0x8d3030075360005, 0xe7530092361013f3, 0x60004d3600042361, 0x3235000b236001, 0x163610016341002f, 0xd836100c310, 0x15f36000cf3600, 0xa3500000365006, 0xf31600c3102005e6, 0x520058b500160b50, 0x2fa20002c35000, 0xa736200593600057, 0x361008710300bc35, 0x7030301826020, 0x170000195350002, 0x636000b310100871, 0x400da6030160740, 0x9d306016a34001, 0x6f10501463600068, 0x3610087651007736, 0x2001430600503600, 0x1637500013340002, 0x730200c836000393, 0x4000703620056320], fw [0x150230016f75000, 0x5b3600001201000f, 0x321002f330005c36, 0x500f030400423010, 0x87754008f36000c, 0x460300e134101023, 0x6100247040086350, 0x16c360010236000, 0x5b340015f350003c, 0x36100d23120058b4, 0x7e36000b53500, 0xbe36100cc362003, 0xf365006c35000b23, 0x5000ae3600137612, 0x3e362009f31600, 0xc310300a035000b3, 0x704019623000cc30, 0x4017436000563500, 0x87105015136000d, 0x2362005e00000177, 0x1400c31040028362, 0xc4602006c36000, 0x5800000da6020025, 0x36200a436200b310, 0x3002f73001826030, 0x733500061340002, 0xfb40005e100018d2, 0x30008c3400017610], fw [0xb133100cf35000, 0x3933000171050057, 0x3410085360007720, 0x50003320002e3600, 0xa36000c0340009, 0x636500bb34101601, 0x1013a3510058a10, 0x1335001a322000, 0x50350009b34200ba, 0x330011e342016034, 0x16836000246010, 0xda1000086360001, 0xb30201a6330016a3, 0x6000bb3610113361, 0xc3703002936201, 0x4d100007e3200060, 0x34000b1351019536, 0xbd360009b3500, 0x11e362000c361010, 0x8330003236001607, 0x5000f33600022340, 0x78360013e36000, 0x97350007c3650086, 0x330009b3620160b4, 0x8f34001601020, 0x7e3500109361010, 0x8350008710001a63, 0x500160703017c750], fw [0x14a22000e036100, 0x9e3600017715002f, 0x1010001230018210, 0x5d30600877500, 0x16e3410058105004, 0x36000b370300241, 0x300f834000d5365, 0x24602015e10301, 0x6534200d132600e0, 0x3410059350004735, 0x100f534000b23400, 0xa1340002f75000c, 0x4100001710300c63, 0x650017612015e104, 0xf8360008c36001, 0x4d60200e43520091, 0x205015e652008030, 0x300b436000ef3500, 0xe4350002c360005, 0xe75000b136100012, 0x60002f1050140361, 0x18c350003936000, 0xb360200e93610011, 0x3200024105004d35, 0xdf36000e03510, 0x13a33100eb360014, 0x4100018610000802, 0x1501a6360000f220], fw [0xe3361000934100, 0x2f10000c92200060, 0x360001a360016035, 0x122326008c3500, 0xbd350017c100001, 0x6301016f10000653, 0x6000ac361015e100, 0x128350002233000, 0xc351002f102012f, 0x3500165302000936, 0x1011e34000043120, 0x167360012e340001, 0xd360002410201866, 0x20058b30005e102, 0x107365010636501, 0x3136000581020026, 0x350010036500ff36, 0x5005e754002f3500, 0x363020017102005, 0x7351002235000ef3, 0x60019a75000f7365, 0x56360001d36100, 0x67360002470500f4, 0x3260013360018e23, 0x4e36100233200, 0xae3500007360009, 0x8340011235100023, 0x600a9351011e360], fw [0x144105005e10400, 0x2036000171010033, 0x36000b3102003935, 0x8710100c36020, 0x58a20004c301000, 0xe320002236001376, 0x10017f3500024603, 0x153365019a10001, 0x5e750000831600c3, 0x105013d230000730, 0x20147365002d3520, 0xa9361018c360008, 0x136000b310000273, 0x5200183600087652, 0x173360001761300, 0x69360002d302003c, 0x301001e36001a634, 0x7636001653500, 0xb3705002a312001, 0x7104009736000a42, 0x20005e101013f361, 0x160100008820100, 0x9b3020020302012d, 0x3500098360002d36, 0x2005810101563600, 0x2731200b5360016, 0xc350008710200673, 0x5000bc360005e651], fw [0x2fb5000a7352, 0x14475000b534000, 0x2fb30005e1030030, 0x31600c3101007336, 0xe336000241000, 0x13d2060080201016, 0x936000a136001723, 0x65000a3200066312]]
def PTl7 : List ℕ := [fw [0x27102001a34000, 0x2c37000357300009, 0x1b1040035a2, 0x7b5000080000, 0x87650009a10000, 0x81000027754001b6, 0x6100087610025103, 0x16602000700000, 0x77640041270003d, 0x7500024103000c71, 0x3000435000077650, 0x24602001a360000, 0x36500257640016e, 0x420024715002a260, 0x8760002e26000, 0x35b5000097630037, 0x2700008704001437, 0x236000161040, 0x357500004370000, 0x3370001160300010, 0x17150008106, 0x16505000171600, 0x246150007730001b, 0x1010011602000710, 0x60025105003c2600, 0x16e050035100002, 0x41060016403003d7, 0x600016f420000000], fw [0x4c330002f66300, 0x2f76000271010036, 0x1000009660000161, 0x4002765000087130, 0x27660001d360000, 0xa376003827000017, 0x50011b060008615, 0x251020009b4000, 0x637000276510000, 0x100000a370004036, 0x2f103000c6030, 0x24102002e270001, 0x4c36000101, 0x86030016e02, 0x1ba10004835000, 0x3e370001d3500027, 0x662001bb50000860, 0x2001610000063760, 0x256620035760001, 0x1100000171300017, 0x40007b600000650, 0x9b60000437200, 0x4a6500035b600010, 0x7050000105001070, 0x6000237000033760, 0xc0000002376000, 0xc7640009b5000367, 0x50000c7650006360], fw [0x18270002f10100, 0x4126000106020036, 0x101002f662004225, 0x1837200017140, 0x11704000c602002, 0x8360004836000256, 0x200351020001b01, 0x104002d26000, 0x2510000143760001, 0x6150012105004874, 0x11106000d2040, 0xb3700016f02002, 0xf71200101060007b, 0x4000246030025603, 0x25101004227000, 0x3a37000271040035, 0x6620006330000076, 0x5001060300276610, 0x31101001d370003, 0xf2700025104002f1, 0x200107130024105, 0x31651000130100, 0x10615002f6030009, 0x1060035b40001bb6, 0xf37600363500, 0x2271000d270003, 0x33700016500000e3, 0x72002a270000d376], fw [0x3c2500016f5400, 0x403700012765003d, 0x1030006340004c34, 0x65100283500, 0xc105003a271002, 0x134000317500025b, 0x600043600010614, 0x6620007b3000, 0x16f0300011030001, 0x6020009105003610, 0x40008101000c7610, 0x257130010704003, 0x66610035b30001e3, 0x7200071050035104, 0x42260004810000, 0x16e3200133700008, 0x7640011306000710, 0x48b5000001020, 0x36b60003c230001, 0xc372000520700077, 0x630021360001bb30, 0x38260000334000, 0x7530008614001a, 0x372003a360000171, 0x2002636000311030, 0x263030024100000, 0xc360000736000011, 0x6000c1000031661], fw [0x36b40003926000, 0x16f5200443700016, 0xf430007102001e37, 0x16e5100161050, 0x1a3700012101000, 0x10300111030016e, 0x54000c6630010103, 0x9661000066100, 0x660000e370000a, 0x3600011761001076, 0x500086630016f010, 0x367400048b60004, 0x81040031760002c3, 0x50000c760000c103, 0x1102000766100, 0x1bb4000263700014, 0x3600014350001920, 0x7002f10000164020, 0x487500009102003, 0x370000810300367, 0x6000121040011105, 0x21370001640500, 0x1010100001010001, 0x7060009764000776, 0x226100403040, 0x392040010b06000, 0x161300127620036b, 0x500016f040039250], fw [0xc662000065200, 0x48b4000073300009, 0x1040008105002a20, 0x50016f5300487600, 0xd3720001616000, 0xd2600008662003c2, 0x4000121000011102, 0x35330000710400, 0x15221004a6600010, 0x1020001603004626, 0x46270003c2700, 0x367030007662001, 0x6102003634000487, 0x30009b300016601, 0x2f602000735000, 0x24616002b2700000, 0xb65001b105000422, 0x11662000c7040, 0x10662004c350001, 0x6e040039203000c1, 0x200392700016f13, 0x12661001170600, 0x36360001b7630001, 0x1050016503000871, 0x20008705002e2500, 0x16120003360003, 0x5350002410100091, 0x10009a200008102], fw [0x763001b6600, 0x7a200016f05000, 0x764001650400077, 0x500016e530006350, 0x1b662001210300, 0x1110100011010016, 0xe430048340001010, 0x50016101000f2700, 0x16f32002d270000, 0xc1010016e120016e, 0x30016501001ba20, 0x2c3600016f4100, 0x16f120016e010001, 0x1000024712004c37, 0x106001b1020, 0x353600000754001, 0x1712000c10400083, 0x600028370003e360]]
def PTl8 : List ℕ := [fw [0x5060000e3200, 0x1000000f210000, 0xe0100005000000f3, 0xf010000f500, 0x6500000661000, 0xf420000e640000e, 0x6500001010000e54, 0x7530000f0200, 0x5020000e600000, 0x5050000f410000f3, 0x20000e4000001040, 0xe430000762000, 0x765000040100004, 0x40000e610000f43, 0x4050000f5200, 0xe210000f540000, 0x1050000e510000f6, 0xf510000f620, 0x3650000f65000, 0xe300000e6300000, 0x7630000764, 0x4000000e5200, 0xf4000007520000, 0xe620000403000010, 0x6000075400006510, 0xe020000f61000, 0xe500000e4100005, 0x10000b650000102], fw [0xe310000, 0xf530000103000040, 0x600006600000f630, 0x5040000f64000, 0xe5300004020000f, 0x3100005030000e42]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4087 (Sgen 4087 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem z_4 : span (Z 4) 0 0 = true := rfl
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
theorem h_5_60_8 : span (Z 5) 8 60 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_20 : span (Z 5) 20 48 = true := @span_join (Z 5) 12 48 8 h_5_48_12 h_5_60_8
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_68 : span (Z 5) 68 0 = true := @span_join (Z 5) 48 0 20 j_5_0_48 j_5_48_20
theorem z_5 : span (Z 5) 68 0 = true := j_5_0_68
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
theorem h_6_396_6 : span (Z 6) 6 396 = true := by decide +kernel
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
theorem j_6_384_18 : span (Z 6) 18 384 = true := @span_join (Z 6) 12 384 6 h_6_384_12 h_6_396_6
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_402 : span (Z 6) 402 0 = true := @span_join (Z 6) 384 0 18 j_6_0_384 j_6_384_18
theorem z_6 : span (Z 6) 402 0 = true := j_6_0_402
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
theorem h_7_420_5 : span (Z 7) 5 420 = true := by decide +kernel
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
theorem j_7_408_17 : span (Z 7) 17 408 = true := @span_join (Z 7) 12 408 5 h_7_408_12 h_7_420_5
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_41 : span (Z 7) 41 384 = true := @span_join (Z 7) 24 384 17 j_7_384_24 j_7_408_17
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_0_425 : span (Z 7) 425 0 = true := @span_join (Z 7) 384 0 41 j_7_0_384 j_7_384_41
theorem z_7 : span (Z 7) 425 0 = true := j_7_0_425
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
  refine prove_base 7 4087 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94447__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94447__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073713608650970099247471858527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073713608650970099247471858527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94447__k10.upper, PEqualNP.Outside.V_meta_94447__k10.lower⟩
