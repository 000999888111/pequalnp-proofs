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
namespace PEqualNP.Outside.V_meta_104185__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffeeeeee) 64) 0xfff0faf0ffc00000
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
def rowsT : List ℕ := [1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 21, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 40, 42, 42, 42, 42, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 64, 68, 68, 68, 72, 72, 72, 72, 76, 76, 76, 76, 80, 80, 80, 80, 84, 84, 84, 84, 65, 66, 67, 36, 37, 69, 22, 38, 70, 23, 39, 71, 24, 25, 41, 73, 26, 74, 27, 43, 75, 28, 44, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 25, 81, 22, 26, 82, 23, 27, 83, 22, 28, 52, 23, 29, 53, 85, 36, 96, 37, 41, 97, 38, 98, 39, 43, 99, 41, 44, 56, 104, 43, 46, 58, 106, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 65, 66, 96, 69, 70, 100, 73, 74, 88, 104, 77, 78, 92, 108, 81, 82, 88, 112, 85, 86, 92, 116]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x11, 0x11278e0479cf1c6e, 0x39cee350000038e0, 0x39cf1c6e39cee35], fw [0x22, 0x224bf03c3e013f8f, 0xc1f0fc6000003f03, 0xc3e001f8fc1f0fc6], fw [0xf0, 0xf0e092488a5fe48f, 0xfe00ff8f0f0e0000, 0xfe00ffe00ff8], fw [0x44, 0xff0124bfd082493f, 0xffff00000ff00003, 0xfc000000fffff000], fw [0xff, 0x4403ffd1000ffff2, 0x4a53240ff0003ffc, 0xffff00000000], fw [0x88, 0x8893fffffff48004, 0x9484498000003fff, 0xffff000000000000], fw [0xff, 0xfffe492225281249, 0x2128927fffffc000, 0x0]]
def NN : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 8
  | 5 => 114
  | 6 => 906
  | 7 => 863
  | 8 => 66
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffda50919a]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x751d83b732df0d14]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xcdabff2c82b9968d, 0x80f4df688034073a, 0x6c8f0290482f2cb7, 0x430c68b40f8b7714]]
def HTl5 : List ℕ := [fw [0x97d6378096200436, 0x91bdfc9791101cd5, 0x8fba20ce8da11202, 0x8a88e104897438c5, 0x86c75dbc828d2b32, 0x81e0d6cb800f952c, 0x7c435f6679371182, 0x7801d37c77488c97, 0x761fe28a747b7f38, 0x7448c1376e5fe884, 0x6b4b46d46a2c734a, 0x6751e4906415f0f1, 0x61913dfd609def14, 0x5bb2a8225b6e8fe7, 0x5adcb7c158a0e865, 0x57295dad52505021, 0x4a4cf38f49086e7d, 0x487ccc0d44e651db, 0x43b8db4142d8d78e, 0x4266a11f3fa0ab90, 0x3e0109d83ae7c5e8, 0x3adeb8f6398e6eec, 0x389ad3333876ba90, 0x372d0f6e36e4af9d, 0x34710743336c04da, 0x2fb4a2cc2d70cb06, 0x2b14194527a18143, 0x25405b73232a3d0c, 0x2030a1581e5db901, 0x1d2f7a20182211b1, 0x1714281211d7a4b3, 0xf8b7714039928e0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfede77dcf55d4e66, 0xf49ffb19f35f5b21, 0xf23d9820f185de10, 0xf12c19a3f125356f, 0xf0609347efb0eac0, 0xee9f72ceeb85cf90, 0xe4972930e29d200f, 0xdf8e4c54deef6cd5, 0xd62b863bd3228b74, 0xd30f8600cc5b3848, 0xcba4f66bcb59b001, 0xcb05c57bc6b46d3a, 0xc5308fccc50d08f1, 0xc3b7139bc258fbad, 0xc02777adbcd73afd, 0xbc577da0bbf73b34, 0xb9fb5063b82d5915, 0xb568bbc0b4ee321b, 0xb099873faef2f5f1, 0xada1ea4bac053e7b, 0xa634172fa5a7cbb3, 0xa1e0f41da1ba821c, 0xa0bda82c9d40edfd, 0x9c2d352e9c24388b, 0x9c0fb7fb98f2457c]]
def HTl6 : List ℕ := [fw [0x10c55ff910afa7c3, 0x1038fe240ee2c911, 0xeb2b7d80e63ac79, 0xe44425e0e273b27, 0xd8695510d5e1c02, 0xd414c970cfa39da, 0xca017ec0c91f25f, 0xc7e936e0b8b6c24, 0xaf0e6750aade6f7, 0xa590eab0a3eb86e, 0x9edfc7c09c5d629, 0x99c390509944438, 0x96544140934b912, 0x8d23ee70881b1c8, 0x82a1eff080d7ab8, 0x7bb32ff0719bf86, 0x7128f2f070d123f, 0x6f9315406228176, 0x5eabcef05a04b21, 0x5833dea0579c7f0, 0x5162c4a050d7f5c, 0x505956c04d1e290, 0x4d020b904c1448a, 0x47c7c0b047357a2, 0x4660ac0039e556b, 0x3507c550334e8b6, 0x319e108030c331c, 0x3000e8902899a20, 0x2741115017658e4, 0x12c7df900dc8290, 0xa3b63000827406, 0x54888600332221], fw [0x223410a3221c6a23, 0x21e19db021bd68fc, 0x21960d7421477c3d, 0x2103b5ce20f59337, 0x20ea3b0a20e7f42a, 0x204de2191f9bae8b, 0x1f9b07a11f87e7d5, 0x1f67a1f31f49bc87, 0x1f493b741e09f58a, 0x1dffc8cd1dd89fdd, 0x1d83352b1d5e9c8f, 0x1d2ee6bb1be12fb3, 0x1bac96191b59a022, 0x1b3aae061ab793a6, 0x1a8a23051a362a35, 0x19c7820819b867ae, 0x19a1954d19864320, 0x195b82ad1915d044, 0x18f0d21a18be13b0, 0x18825b9517fa13ae, 0x17f7fadb17063747, 0x16e7365e16c276fe, 0x1653e75c15784a1f, 0x1571cbfb15719584, 0x151ea7b714e83366, 0x14cf6640147e33e6, 0x142843ad14161589, 0x13d62b7c13caa1ee, 0x12f06b0f12e5f71b, 0x1257728811da9cac, 0x11b44933119d7080, 0x110b93cd110837aa], fw [0x3277f18d324b7715, 0x32078cbc31a6f013, 0x3191be6b315f175b, 0x3106fa2d30f009d9, 0x305225302ec45122, 0x2e82051f2e0e988b, 0x2dc615f22dc14771, 0x2da2016c2d88c6af, 0x2d312b992d24550f, 0x2d17fef62ceec77a, 0x2c27a1da2c02ef50, 0x2bea1a462bd40dc9, 0x2b911f412acf4966, 0x2ace4b602a57d12e, 0x2a39e7d02a1ee2f7, 0x29dbea1229cf72ba, 0x299b12a32932c240, 0x28bcf9e52851f71b, 0x2836d8e4281a176b, 0x27d6304327201604, 0x2713943426eb4390, 0x26b264b326958fc4, 0x25f2d53d259e8a08, 0x255b106a253fcd1a, 0x253c2d73250ce5c0, 0x24fb8a3224f13f68, 0x24e9f43e24dac846, 0x24d4121a24b8add3, 0x2480129d244c393e, 0x2403d3af23e81b95, 0x23dad408233f4136, 0x22ea146a2295318b], fw [0x44e9527544766c3b, 0x4446680543bd1969, 0x43b0302a43995014, 0x436a812a43409f25, 0x432aa9f84329e0e7, 0x42a789d342a2ded5, 0x42a2873a41a7dfdf, 0x41719184416b7f75, 0x40930df1407dca44, 0x405d3c123fed598d, 0x3fe3f1143fdc9336, 0x3f31326a3f25192c, 0x3ee748a83e718747, 0x3db78e113d83c458, 0x3ce16d293ce03fa5, 0x3c38f07f3c10fa64, 0x3bd81bd33b74d502, 0x3b68205e3b674806, 0x3b4b50e53b3f5904, 0x3b3b014f3b0daf65, 0x39f10c68391da7f4, 0x389a5d1038584bc3, 0x3807142337a71109, 0x37513c9436695047, 0x3646a2da36337d49, 0x35ee99f935c4bd79, 0x35b5c7bd358f72b0, 0x354e5fbf352aa0f5, 0x34cbc25a34bdc18a, 0x344de5e73443afdc, 0x34232d4533706da2, 0x336238bc330c6ba1], fw [0x563d6b4455fca4ab, 0x55a37a5b559ed432, 0x55932c0c55818d9e, 0x5565deb854cedece, 0x5493c6ed545cec96, 0x54579a0c542df528, 0x53d468a253d2a1db, 0x5320c15252c84408, 0x52221e6e51e352d4, 0x5199e06150d9da3b, 0x50a5ed59508ef892, 0x506e5fd75016449a, 0x4f7508464f165a02, 0x4e615eee4def71b0, 0x4dba8e754d849141, 0x4d7a20474d30567b, 0x4d1b9d8c4cf58022, 0x4cf211474cd57750, 0x4c93d8ca4c48ba82, 0x4c3bd30b4be6fd1f, 0x4bae05a64b02ca5f, 0x4af6eb1a4a933ffb, 0x4a76a56c4a6c4268, 0x4a38aa534a079741, 0x49c48aa1498479e4, 0x493fd7bf48cdc7a0, 0x487beb0f4874413f, 0x483b28e24819927e, 0x47faf09047d61dd5, 0x47c7b737472e7d38, 0x47008fbe463610b9, 0x45a232c245814d0d], fw [0x67a36f55679eab13, 0x67060c2a667c09b4, 0x661a66cb6608d68a, 0x65d24c1b64f527fd, 0x64cbcfc86421c5d5, 0x63f5996163dff989, 0x63b720b263b4801b, 0x639df28e6398a3f0, 0x6340435362b8a427, 0x62a460106296ccfe, 0x62433dd461af144d, 0x6154658c6142d487, 0x613a3b01608420c2, 0x5fba77915f00a0b9, 0x5efb1afd5edd05d0, 0x5e98021c5e3804a0, 0x5d3fa48f5d286d63, 0x5ce3bb525c9aa10c, 0x5bb2a8225b9e9c57, 0x5b6fef3f5afe00b3, 0x5afa18325ae68c37, 0x5adb4f7b5a4e45c8, 0x5a4bfee85a04400f, 0x59b1ecd7599ba5da, 0x595a46f45912745c, 0x58ff983358757d6a, 0x582326e857c965eb, 0x578c4fc0575af032, 0x574ce06456e2e738, 0x56de135e5692f179, 0x568d018d56883877, 0x5679ae5e5659f745], fw [0x7923d11278fe5ab6, 0x7887780f76cd94c1, 0x76c7455c76c3e6ce, 0x769a3b33768a6b2e, 0x7686413d764c4303, 0x761c8fa87579ee7b, 0x74e9b98f74de3a59, 0x74cc2b1c74721599, 0x7464b1c87361f300, 0x733a2a61732d44f5, 0x731ca13b7301ba57, 0x72d22e29725209a7, 0x72508f8b72211c9e, 0x719c409271721e5b, 0x7170f7c87141bf14, 0x7123ac6e70bc66e2, 0x6f516e1a6f3d7bca, 0x6efcb9586ef06efd, 0x6e26e2106e1eb11c, 0x6e1a48766d9b375d, 0x6d6de3526d4dea59, 0x6d3f6a7b6d0f4db1, 0x6cfbc6df6cea9fea, 0x6ccdb8d26c70765f, 0x6c4701e86c210397, 0x6c13f4266aea7797, 0x6ace35a26ab1e0fe, 0x6a1ece1f6a1c9a8f, 0x695872bb6957e497, 0x6943260568dfbd4d, 0x68d7553768634d3b, 0x68494756681b75a3], fw [0x8d7b3be18d37b425, 0x8d0cf9638d0b8076, 0x8bd9eba28bcef354, 0x8b53f5a08aac6543, 0x8a5ece058a5cb997, 0x8a51b682899fb1a5, 0x8971dbaa8957a373, 0x893b758b890d9434, 0x8885afad887a64c0, 0x87da56c687c7fd95, 0x87ab660887a3257e, 0x879ec34886de9305, 0x864fb54786379bc3, 0x85b194ad85ad2b79, 0x851210648457bf1b, 0x844ec672837201b3, 0x82e90e5682b4ccf1, 0x8287955782878b2e, 0x81dd7a6c81d74525, 0x81b19ba4817d9d3c, 0x815459cb80fc6c3b, 0x80d5434b80d1c3e8, 0x8043efb680184022, 0x7f82a36e7e8df208, 0x7e838ada7e6025bd, 0x7e2305e87d70e1df, 0x7d4a3be87d40a189, 0x7d28321d7cb52213, 0x7c01633f7bd9e869, 0x7b0fb2257aa58916, 0x79eea72b79a8ac99, 0x796bb0cd7945cf7b], fw [0x9ebff87c9e8be7e3, 0x9e7a4d849dede654, 0x9da937189d83f18a, 0x9d3755839cb3e496, 0x9c7d34919c1a4b62, 0x9bf79d929bafe424, 0x9b6132269b5d822e, 0x9aea02639ae825ec, 0x9ab8704a9a762ad3, 0x9a1ce22d9983b169, 0x9955198c992a985e, 0x9920718798ff0113, 0x98c9d90198b7425e, 0x98ac1d3a988b73b1, 0x98749490986b1429, 0x9864ab7797fa81da, 0x97f59f2196adccbf, 0x96523ded95ce0b92, 0x9515a6ed93d8830e, 0x937c44679342ac94, 0x932fb73a931d7846, 0x92df084992af3b66, 0x92a683db9263a2f1, 0x92455d8b921d7893, 0x9201f5c391e783bf, 0x91908450918731a6, 0x91153e4a90db5e3d, 0x909a8b1d8fec4335, 0x8f60af698e9adc21, 0x8e8c34a78e67eb72, 0x8e523fd98dcaeece, 0x8dbba4ca8da68226], fw [0xafe80c51af836d45, 0xaeddf939aed3b7c0, 0xaece5ce0aea11f8b, 0xae963ce9ae6b7fc5, 0xad68e5d6ad2d9fe2, 0xad23cbb3acee6310, 0xacdf298eab004b50, 0xaaf0a18baac45aa5, 0xaa87e953aa82b205, 0xaa5a91ceaa507164, 0xaa2e2e48aa2bbf17, 0xaa273825a9d56288, 0xa9cca170a93d2f3b, 0xa9354fffa91f2954, 0xa8d15347a898913a, 0xa882d513a82c97a7, 0xa7e5b9d4a7db78a9, 0xa76618fea7252f15, 0xa6b9bcd7a6746c1c, 0xa6268455a58894c2, 0xa562b9dda54731ae, 0xa4fcfc28a4e87415, 0xa4cd21d8a4795c7d, 0xa462d692a4325fc0, 0xa429adada37a6db2, 0xa359df80a357a0c6, 0xa34fc54ba31ecb2a, 0xa2d08439a2cfd1f2, 0xa274d13fa24ef322, 0xa1e3ec16a0f73d17, 0x9fd559629fd0424d, 0x9fcd27ba9f2a9545], fw [0xc6759844c6710421, 0xc4978710c459ef90, 0xc436de6fc3bd8513, 0xc3b5c140c3a200ae, 0xc2e8d46ac2e2e59e, 0xc2bbae31c2ae487d, 0xc261ae1dc1f56b03, 0xc1541343c107303c, 0xc0826233c072b10a, 0xc0468644c0429dc3, 0xbfacf09dbfaa8b5a, 0xbf4953d2befba74b, 0xbee37a9fbdf6bba0, 0xbd48a256bd1e6eb5, 0xbccf1f56bcae9045, 0xbc20d443bbf5e424, 0xbbeba015bbc3667b, 0xbb68b7babb2461c6, 0xbb1f4cf9ba7a3996, 0xba4550b2ba2c535c, 0xba00b5deb93e2601, 0xb90778cdb8f157fe, 0xb892632db7cd46f7, 0xb7cb766db79b5c32, 0xb771f3aab7454e3a, 0xb6fd5cc2b6f671a8, 0xb6b7074bb5b2bca6, 0xb5aee4b7b46ef428, 0xb3411996b2801afe, 0xb2626574b225ddaf, 0xb1cccf10b17e7414, 0xb0d87285b04ff2d0], fw [0xd630faa0d611ddf9, 0xd5f4fadbd5efe15a, 0xd5b02557d582c217, 0xd55ba850d50cb975, 0xd4ef96abd41a4b8e, 0xd3ec49f2d3bed8ab, 0xd3981ea8d380eceb, 0xd33ef445d33c0d29, 0xd31a88abd315b180, 0xd2f0bfe9d26ffc69, 0xd1fcf5b2d1f020dc, 0xd1cf1ee7d1cef8e6, 0xd1be02ebd1512a1e, 0xd149dc34d140fd39, 0xd0ed3c28d0afcdac, 0xd08a40c5d089f1b9, 0xcf58124ccf25d928, 0xcee3d426cea96ff5, 0xce8bab96ce89c966, 0xce6aa8cfce683ae8, 0xce59dd56ce19b326, 0xcde5b69fcdbbec5e, 0xcccd26afcc391faa, 0xcc26f1d6cb62ec5c, 0xcad5ba1ccad24fc8, 0xca838a4eca02af98, 0xc9c95ad6c9a82859, 0xc977ef76c9719dea, 0xc8acdd56c7e47c57, 0xc7dc31a1c7cbf630, 0xc6df469fc6cd86dd, 0xc6c57974c69a95fc], fw [0xe88c2039e80eb3d2, 0xe6742881e643344c, 0xe62cbefae6097ee6, 0xe5db733ee5cde64a, 0xe4f97b55e49bbe0a, 0xe47d3006e474951a, 0xe454ac49e3d8e7d1, 0xe3625875e3613dea, 0xe3396d46e2b543ae, 0xe29d200fe2860067, 0xe2794a66e2428742, 0xe2350f57e1f5955f, 0xe195e1d2e19051b9, 0xe14f53fae149c492, 0xe08939d3dfa0b50e, 0xdf793a38df64c667, 0xdf441f5fdeab3c6c, 0xde683f5dde3a7c0e, 0xddc5fdd2dd966a7e, 0xdd832b9bdd374de3, 0xdd0917b0dcc322e1, 0xdcb3d009dc7e908e, 0xdc6b14b5dc348ef7, 0xdc176b4adbdec939, 0xdbb24500db935e43, 0xda887244da757bfa, 0xda66972bda2d6dc8, 0xd9ec562ed9942ed6, 0xd90cbabcd8bc8376, 0xd86f087bd77aa681, 0xd74f57f9d6e7fc48, 0xd6d4f361d68afa3f], fw [0xfd176b27fc692ad0, 0xfba3fa9dfb614ee5, 0xfafb4e83fae9db24, 0xf9a052bbf96a6229, 0xf8877565f87baee3, 0xf8708dbbf8581a82, 0xf853c287f7eddb27, 0xf7bbe678f74bb9d0, 0xf6f4b7b9f6e1fe63, 0xf6b5746bf6b4414d, 0xf61c33e7f5baf520, 0xf560465ff55d4e66, 0xf5201720f50f5600, 0xf4d1d11af4ccc278, 0xf4b0d942f4a06873, 0xf3d4e15cf2e8e6a3, 0xf243ca2af2143505, 0xf1f66debf1e23bca, 0xf1cbc3e3f16a409d, 0xf13151b5f12f8cfa, 0xf118c804f0e96518, 0xf0616780f05b55df, 0xefbe8c35ef68e4ef, 0xef25d281ee8ca4aa, 0xee86a45eedf8fd25, 0xedeb69bcedddf1c3, 0xed834b7fed318501, 0xecbad609ec76f2c6, 0xec17dbc8ebf705a7, 0xeab11c49eab05527, 0xe9a3e0c1e99523a5, 0xe8fa4fd2e8f99dbc], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffb99d31ff589ede, 0xfecc36fafeaa8db8, 0xfe3f8331fe3d020c, 0xfdf67dd7fdb513b8, 0xfd77cea2fd707126]]
def HTl7 : List ℕ := [fw [0x13081012122dad10, 0x11beeceb1180b981, 0x11586f78111c8b7c, 0x1112d131110837aa, 0x10ef6d4d0f3ba91c, 0xea433300e64d848, 0xe63ac790e63760d, 0xe273b270e0d8daa, 0xde893b60d813900, 0xc82e9610c6e1f01, 0xc4eda2d0c090d96, 0xbd2b47c0adc4939, 0xab675460aac1055, 0xa7889a50a6530f1, 0xa5f5b810a590eab, 0xa095eac09c5d629, 0x91e335808ff0c5c, 0x8918cfb08770dba, 0x8061c7207b27307, 0x7af7de307677417, 0x719bf86070f8085, 0x6f93154064d01dc, 0x610196105833dea, 0x57b3420046f0c51, 0x464736103ca2048, 0x36f7187030d0b20, 0x2741115027026a1, 0x1af61c00181a3b0, 0x10faebb010d67db, 0xc5a90200c03df2, 0xba87d9007355ca, 0x6c95cf0029a7f6], fw [0x22d8f1fc21c146bb, 0x21b75f4521a3b107, 0x21960d7421654ff1, 0x216297c12150a680, 0x20ea3b0a20e7f42a, 0x209149de208740ce, 0x204de219203cfa50, 0x1f68bb851f089750, 0x1f056a731ed48b1c, 0x1e802cba1d2f1184, 0x1cda1de61cc5a8d7, 0x1ca7b7c81c3c9647, 0x1bdd2eb21bda1053, 0x1bb7ecdf1b7c28b0, 0x1b72b5c31b3a3e38, 0x1b261abb1af4277a, 0x1ae86d0c1ab53f92, 0x1aadde821a96b3c0, 0x1a28c6371a235bf3, 0x196e29a919161b57, 0x18c7d1a218c59f7b, 0x18be13b017ffa4ec, 0x17d3908517865185, 0x1784547d175ab741, 0x174fe106164c2406, 0x1612d70d15e12c7d, 0x15c9ffaf15c8b27f, 0x157257dc14c1e784, 0x14b404ab1495578f, 0x1455d76313e848b7, 0x13b024a413a6c32d, 0x13459a5613114147], fw [0x398db2b4394fb5be, 0x39250be438ce6b40, 0x36fed43f36f1a289, 0x366a1fa7366462c3, 0x35ba506e35b63c3a, 0x358f72b0351d8a13, 0x3486ba2233f91d18, 0x33dbc048330c6ba1, 0x316fe93831627d6c, 0x313fce1930f34f32, 0x30bd4ec830807841, 0x305c4c422fee2ec5, 0x2fe6fc732fa0d4b9, 0x2ed3f3b72ec45122, 0x2e5fae992e0b2245, 0x2db0e48f2da2016c, 0x2d9e442b2d5da7e8, 0x2d58e7aa2d28aac7, 0x2c9f78842c754751, 0x2c3f61c32bea0630, 0x2ba73aa72b911f41, 0x2b64411a2af246ac, 0x2a93fb592a8178d5, 0x2a39e7d029aa7749, 0x2932c24028180348, 0x27fcbf9d27d63043, 0x278d4ee1276941ac, 0x274fc58f2724fb67, 0x26df206f26c18511, 0x2510dd8424962e67, 0x2393aa66234d4285, 0x233a32a32319a471], fw [0x4d0254344c39a5bf, 0x4c1d8f6a4be8e9d1, 0x4bdaca474bb2ac25, 0x4bae05a64b42cec8, 0x4b1c8a184a7d0c11, 0x4a58a0774a53780b, 0x49c27489494ae7fa, 0x49198c214819927e, 0x47ffb4ae4784bd12, 0x4767db3047272c58, 0x45d660ca4580a8b3, 0x4537d87544a9342a, 0x4409eb8243fbfc20, 0x43e03a0643c4f2e0, 0x438eb7504327ced4, 0x42f95ac442823e16, 0x41d72d8841a411a5, 0x418bc2de4179d93d, 0x412bf17641288e86, 0x404671343fb76f4f, 0x3fa35bab3f52bc1b, 0x3f32ac973ecc8bf8, 0x3e8464ed3e5a6763, 0x3d29c4453cf16ac8, 0x3cd764c63cd37c45, 0x3c6e55363be2c22b, 0x3bb073ff3b9afd88, 0x3b68205e3b5f1b87, 0x3b5a74bf3b178ec1, 0x3b10accb3aea7970, 0x3ae6ca983a2e6fbe, 0x3a1708f339dee139], fw [0x6005e2c05f9e4568, 0x5f6dea5a5f4ccb9e, 0x5f00a0b95eb42760, 0x5e74f9465d836f97, 0x5d3fa48f5d0fb784, 0x5cf39cac5cb14d43, 0x5c6e7e675c379321, 0x5b523b4c5ae5a9d9, 0x5ac6a27f5ab4b13e, 0x5a02828959a1050e, 0x595a46f4594652a6, 0x58ff9833582326e8, 0x57a7b4985793a507, 0x578e1cb55728afe8, 0x56a91abf56883877, 0x567a9ee856663ed8, 0x5614ac38551bf79d, 0x549f2e71549e48f6, 0x548f6729548a2579, 0x5449ba14541b1258, 0x53cd7aeb53cadabd, 0x5373abb752d23467, 0x52221e6e521e97f0, 0x51883d5e5162bfc4, 0x512ab98250f62246, 0x50c242cf50185bbb, 0x5016449a500a2330, 0x500155274ffa9b42, 0x4fdf11c94fd11f47, 0x4f2fedbb4ead4092, 0x4e7e76654e303943, 0x4db9e2214da87eea], fw [0x75609c2275200b50, 0x74d176ce746e2ddc, 0x7464b1c874439a05, 0x73ba8422733fe2b1, 0x7291da66728916a2, 0x72642dbe719c4092, 0x7160197b707ddc6e, 0x6fa85f656f1f114f, 0x6ef31ac56da8b07b, 0x6d7bab6d6d4fffda, 0x6d3fcb066d21fe03, 0x6cc703286c9e5e2b, 0x6c77cc416c62f97b, 0x6c075ffe6b58d92b, 0x6b1b58836b02bfe0, 0x6aaf16756a641785, 0x6a4619ee6a084fd5, 0x6977d9146936aec1, 0x691d5f16690fb052, 0x68dd92d8679b6e59, 0x670406b666f906bc, 0x66dafbfb66a649b8, 0x667f93f965dfff33, 0x65c2287a65af8bf6, 0x6552940f64cbcfc8, 0x649c2cb06456516a, 0x638c524e6319b3f6, 0x630e820761fd09ed, 0x61e1ccfe61cc6f36, 0x61b8b06c61675dfa, 0x6154658c60d36af8, 0x60cd4c6a603bab7e], fw [0x85819a28854cf48f, 0x84a53575848094d6, 0x83f8b6d683c28f4e, 0x83bcab3583af892c, 0x832c7da883196472, 0x83080d5482e90e56, 0x82d8d43d82924acb, 0x8188655a811e452c, 0x80eb80db80e3717a, 0x80d25bff8090ad98, 0x808b371680796fb5, 0x805fbaae7f69d722, 0x7e90b4507e82ee87, 0x7e36058f7daa81f0, 0x7d60993d7d4444c4, 0x7ce6b7b17cb52213, 0x7c8bd9927c1ae21f, 0x7bd1cb9c7bbea5d3, 0x7b5d157c7b531b86, 0x7b4ab07d7b1bc576, 0x7b1924377afd7d69, 0x7aefcd9c7ac11cb5, 0x7a80419e7a4160d4, 0x7a30955b79b228dc, 0x7968044e7948c774, 0x7923d11278fe5ab6, 0x787fd2147791fafd, 0x774ba9b876e4ec25, 0x76456d717644ff06, 0x763b6f8476378703, 0x7633df9e75b67ac7, 0x757d20597579ee7b], fw [0x9b7242359aa64869, 0x9a42b97199558e09, 0x9955198c986b1429, 0x9869e2af9866b038, 0x986528e59754e6f3, 0x964055f596358d17, 0x9635620395ee7b70, 0x95db3dd295b9d5d7, 0x9573e6f995480d51, 0x9540cb719501cf3b, 0x94f8131f94df1fe8, 0x946c8ca6941fca10, 0x929d78279263a2f1, 0x91fc1ff8919a6198, 0x9172853c916794c1, 0x913d95fa91231e01, 0x90e0397f90646ec4, 0x905a4b56900cd287, 0x8fef52bf8fbbb8c5, 0x8f0392e98ed444e9, 0x8e20caa48e1c5103, 0x8d7b3be18d696825, 0x8d049d3f8c8ac344, 0x8bfc97188b144343, 0x8aec481c8ad88b4e, 0x8a51b6828a264d8d, 0x8a108e6289814283, 0x8957a373892aa5b4, 0x8918b47388a94a38, 0x8854426187a3257e, 0x8732fc3586de9305, 0x868ad2e885e591be], fw [0xac6b9c69ac61b40f, 0xac045130abeed26c, 0xab240ee1aaf0a18b, 0xaaeb3e2eaab76801, 0xaa74f901aa603006, 0xa9d56288a920d604, 0xa90c6a23a7e5b9d4, 0xa7be6fb7a75c314c, 0xa70cbb39a68e3eb3, 0xa674ebf3a672299f, 0xa61a07d1a60268e9, 0xa5f6dca4a5e49be6, 0xa5c70439a58a89eb, 0xa559b476a54731ae, 0xa5436374a5411a2e, 0xa50390d3a4cb4345, 0xa4325fc0a3eb637b, 0xa3aa24aca2d08439, 0xa2b20115a27ca032, 0xa26ee0cba26bddc7, 0xa26261fba1efc91e, 0xa11a01d9a0c91614, 0xa00d1d519fd01fb3, 0x9f0f5dd69ed0d4cd, 0x9eaf107f9ea9ab49, 0x9e8f59919e6d4111, 0x9e6bd9239da74682, 0x9d83f18a9d5d7f88, 0x9d49c50c9cef078d, 0x9cad32769c87fd48, 0x9bf79d929be25462, 0x9ba4b5b39b97ad73], fw [0xbe175582bdc345ed, 0xbdb154acbd52363d, 0xbd12039abcecc61f, 0xbce479adbcc61f90, 0xbcc251fdbc9da87c, 0xbc6c1812bbb48402, 0xbb68b7babb66310a, 0xbb51a117bb3f9cd4, 0xbb004c69ba9e0dda, 0xba8838fcba486c8e, 0xba2c535cba144d7a, 0xb9e09f01b9dd7a73, 0xb9aab489b920619b, 0xb8dd661bb8971476, 0xb892632db82b9ff5, 0xb8189b0bb81810af, 0xb7cd46f7b79a104d, 0xb786c8e7b771f3aa, 0xb7483c6eb574bf9c, 0xb4b72644b4911162, 0xb41f84f0b3a974ff, 0xb36b4288b320c379, 0xb316339ab2f4530d, 0xb2cc0f0cb1e0d2d0, 0xb1ab9a9fb13f9204, 0xb0b6858fb0a1a603, 0xb0656b6bb048f6e3, 0xafc08dabaf8823de, 0xaed9c7b5ae86aef1, 0xae84160eae1d1105, 0xad4a4a93ad23cbb3, 0xad15c502acdf298e], fw [0xd33ba38ad31a88ab, 0xd2f0bfe9d2b998c7, 0xd274c805d1d463a1, 0xd0ed3c28d0e77868, 0xd089f1b9d08977a2, 0xd03c6e74d022f13e, 0xcfa2757acf077db2, 0xcef82afacec3feb9, 0xcea211afce69c27a, 0xce65d9f9ce4e6844, 0xce432aa6ce3f2094, 0xce3ad4e1ce1396ee, 0xce036954cd83d4ce, 0xccdbd064ccd60090, 0xcc157191cbe285ff, 0xcb957b08caa1a0b8, 0xc9a82859c99e383f, 0xc870f49ec7ea280e, 0xc7e37a1ac784d562, 0xc780d025c752f4d8, 0xc6bad596c696646a, 0xc68c0e7fc68ae61c, 0xc620bb40c60b2575, 0xc5c613f0c5a99fb1, 0xc5226a5cc4c131bb, 0xc4aef544c4062cf1, 0xc3c9efd8c3560c1f, 0xc2e00a84c2d03535, 0xc273894ac240e226, 0xc1438b10c0f6dc93, 0xc0a74965c047ac0e, 0xc03940c9bfadf0b1], fw [0xe49bbe0ae48c0220, 0xe488199fe474951a, 0xe45cf6d8e3c54189, 0xe387da84e2800c9c, 0xe204e5c8e1507f35, 0xe149d3bfe040e832, 0xe019e99be011d3fc, 0xdfff4bffdfa0b50e, 0xdf88e51edf887d00, 0xdf48a6a4df208471, 0xdf14fcdedea76e32, 0xdea0ef4ade2f4e03, 0xddec710addb605c2, 0xdce81943dcd7a1be, 0xdcc322e1dcaee7cc, 0xdc7d21badc300e08, 0xdb935ac3db7502e1, 0xdb314cccdb039c9a, 0xda9c4f2eda843df4, 0xda66972bda2d20d2, 0xda21d5cbd9a7cca9, 0xd93812f2d9342a71, 0xd90309b3d901a998, 0xd8ebdfc8d75bd999, 0xd7050a75d6622550, 0xd653124bd600f890, 0xd5efe15ad5c76bb8, 0xd5b94317d585ba10, 0xd5290d69d4ff6b4a, 0xd4877ee0d41d2e3d, 0xd3ddd7a9d3bb9006, 0xd3a6c42fd360e23b], fw [0xf5a700d2f59cbb68, 0xf560465ff52663c5, 0xf512f72ef4349e78, 0xf3fef658f3f99d25, 0xf3ac774cf352fcc4, 0xf3348bd3f320e653, 0xf2d79468f2d12772, 0xf262601ef22ce1aa, 0xf21f1915f21d7455, 0xf2198151f2105477, 0xf1cba135f16a409d, 0xf109e7dcf0dbeed7, 0xf07bc084efe58f30, 0xefc06be7efa86838, 0xef615a69ee77dd1d, 0xee27a345ede8eb8a, 0xed22f0fbed10af8f, 0xed0d7fbded085f60, 0xeca26764ec983b98, 0xec753a09ebf705a7, 0xea7be472ea5ab902, 0xea05b0c1e9f11499, 0xe9eb49d5e9336113, 0xe8d92ff6e89a53eb, 0xe887b1afe87e3d96, 0xe84997fde82ce863, 0xe77d3844e74ee352, 0xe72d3f1be6ce7e7f, 0xe6b94ea3e68ab131, 0xe64a0a1ce5e0586a, 0xe5d7c3dee5d3475e, 0xe558603de54d289b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb99d31, 0xfee6d6acfea548bb, 0xfdf1174ffd7705dd, 0xfce3cd5bfc91f7bd, 0xfc9190b0fc5494fa, 0xfc2712a1fb80084c, 0xfb300f4ffaa876d3, 0xfa9266dafa8e51c0, 0xfa861de9fa830077, 0xfa49cdb9fa025e14, 0xf936b166f916cf82, 0xf8f2558cf828b675, 0xf8135b12f8112a05, 0xf80bde75f79b4329, 0xf782077df66f252d, 0xf6657c91f63cc9f6]]
def HTl8 : List ℕ := [fw [0xf560465ff3f99d25, 0xe149d3bfdce81943, 0xdb314cccda843df4, 0xd4ff6b4ad41d2e3d, 0xcef82afacea211af, 0xce4e6844ce036954, 0xba486c8eb3a974ff, 0xb0a1a603ab240ee1, 0xa5e49be6a5436374, 0xa4cb4345a0c91614, 0x9cef078d99558e09, 0x9501cf3b94df1fe8, 0x941fca109263a2f1, 0x913d95fa8e20caa4, 0x83080d5480796fb5, 0x7e36058f79b228dc, 0x7968044e76e4ec25, 0x75200b506fa85f65, 0x6da8b07b6c9e5e2b, 0x58ff983351883d5e, 0x50c242cf4c1d8f6a, 0x4be8e9d14b1c8a18, 0x4a58a07747272c58, 0x43e03a064327ced4, 0x418bc2de3cd764c6, 0x3cd37c4539250be4, 0x33dbc0482af246ac, 0x29aa7749276941ac, 0x234d4285216297c1, 0x2150a680203cfa50, 0x1bb7ecdf1b261abb, 0x1455d763036f7187], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf80bde75f63cc9f6]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 15
  | 7 => 14
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0xda50919a
  | 3 => 0x32df0d14
  | 4 => 0xf8b7714
  | 5 => 0x98f2457c039928e0
  | 6 => fw [0xfd707126, 0xe8f99dbcd68afa3f, 0xc69a95fcb04ff2d0, 0x9f2a95458da68226, 0x7945cf7b681b75a3, 0x5659f74545814d0d, 0x330c6ba12295318b, 0x110837aa00332221]
  | 7 => fw [0xf63cc9f6e54d289b, 0xd360e23bbfadf0b1, 0xacdf298e9b97ad73, 0x85e591be7579ee7b, 0x603bab7e4da87eea, 0x39dee1392319a471, 0x131141470029a7f6]
  | 8 => 0xf63cc9f6036f7187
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
def PTl2 : List ℕ := [0x312]
def PTl3 : List ℕ := [0x23230007220]
def PTl4 : List ℕ := [fw [0x1b020, 0x7312000d330000, 0x1a120001b0300183, 0x1400142020001000]]
def PTl5 : List ℕ := [fw [0x52314003631401, 0x32360017633100a1, 0x2140129332027b36, 0x9636100b03150, 0x24303012131400b, 0x9351009a313011a3, 0x3100ac3140031332, 0x9a20201cf33200, 0x933200242140207, 0x242024034102ae31, 0x200a032300563140, 0xb02020007324006, 0xb360010626000af3, 0x200195351012a314, 0x6a332008232300, 0x4a314000d3140240, 0x3210165330005232, 0x3032db0400233320, 0x14a3620165340003, 0x331300f433200543, 0x60000d3130157240, 0xf1312028722503, 0x6864000023230039, 0x33200e5351018525, 0x19f21000af3300, 0xda360031f36100f, 0xc341020331401c02, 0x32015b210001a351], fw [0x1b53140137302, 0x6b320015b61000, 0x6c32400243040050, 0x3610182314017e31, 0x400df220011f3040, 0x23736102b6360000, 0x221000f6352000c3, 0x6202463130070224, 0x34521300fa33402, 0x1c33201893130137, 0x32402a9341013a34, 0x101ed33201863520, 0x118324024c350015, 0x4362003321200d63, 0x30001c2200232340, 0x17c341005531301, 0x48313013731202cd, 0x3620226360011e33, 0x402cd34201753600, 0x10b314032db03000, 0x4351005231301073, 0x13016233200d0362]]
def PTl6 : List ℕ := [fw [0x17bb63001426000, 0xbf370022136001ce, 0x2040008301004833, 0x2003100002873040, 0x17bb61001d37000a, 0xc3610113b6001023, 0x501b934300a6212, 0x1f312011420500, 0x220000288351014c, 0x325002000000d830, 0x3017231200532500, 0x19e360018b312000, 0xba02015431502c13, 0x400b82060017000, 0x95206023133000, 0x15000000b7240001, 0x205023e314001200, 0x229203029b3120, 0xd4221013d31601b, 0xc22101bd22100a93, 0x13029c3400154361, 0x288314023ab5100, 0x767400148330023a, 0xa420253224001131, 0x400bf321000b0000, 0x29a302014eb63002, 0x72101f130500a4a, 0x202aa20400b9226], fw [0x2db370017c30401, 0x4534001973400047, 0x3010209a0101c9b6, 0x7e35000073010, 0x62100002210009, 0x1b04007e30401453, 0x7001c035000a4b63, 0xe337101ee33202, 0x8e314004637000e1, 0x20500ba317015f20, 0x5003d33200c33500, 0xf434000d530602e, 0xc34001c037002443, 0x50019a32101a6370, 0x156204016b21201, 0x3b724018a3260017, 0xb42002732002aa20, 0x302d220502b63510, 0x18d74000e0323024, 0x640033b30400bf2, 0x51030530302b9730, 0x2dc204019d33002, 0xc2370022f21200ac, 0x3140055b0400ff23, 0x9e30600c23620, 0x14e6400226205018, 0xe213017831201e32, 0x27023d3500038000], fw [0x306321004f25002, 0x18205021f6400048, 0x3410189203003874, 0x12a31200853500, 0xa4000027837001d, 0x231402ab204023e3, 0x400a0000018c725, 0x29820501f935000, 0x31301fa74001c0, 0x3600346350013521, 0x2024436000960000, 0x17b0102fd36001d, 0x2351002330101102, 0x60000b610008d332, 0x85360003d30102, 0xaa206013136000d5, 0x3050022b61006030, 0x1005920400cc2040, 0x77b12005c362021, 0xd206000031201a63, 0x5001013430107203, 0x38b61008131200, 0x8130402ff730023e, 0x3120017b6201bc23, 0x152341020e2040, 0x1e3212002a24302e, 0xf20300de22100ee3, 0x7200573120102321], fw [0x22d33201bb20300, 0xad2600022b53020f, 0x35002bda1300c334, 0x25220301152600, 0x2a03130113b52013, 0xd315010a31200d12, 0x24018d6160268321, 0x1233500017b5100, 0x15b14029b37002fc, 0xb0500b7313021cb6, 0x400302320012b610, 0x1503600148372021, 0x13210257315020b3, 0x1201e53040091b51, 0xbb24013d37100, 0xc9000001d306017c, 0x303006a21201b625, 0x35535001202400, 0x1b221030531201d, 0xd3720085370013e2, 0x210015a020027330, 0x30f340035420400, 0xe335100fb340010a, 0x3620000302027832, 0x100d532101622260, 0x38b03011c260004, 0xb212017b63001d5a, 0x620127371002f210], fw [0x13337002e127001, 0x436002df30402bc, 0x34002e3b03007776, 0x101d9205019d3700, 0x7021201fd305012, 0x330400e0321018e2, 0x25022230602c0204, 0x55b21001420402, 0xaa25001852030073, 0xa140017750016c37, 0x1002533001793710, 0x3500023305023, 0xf315029437001ef2, 0x60113b040012b51, 0x3921301b720601, 0xfab0300f120302c9, 0x260018db60030331, 0x2014835000dd3210, 0x1e723002df37002c, 0x9203001320600322, 0x21023f3610127351, 0x22a010242b6401, 0x7237202f62500006, 0x350016c341013235, 0xde2200091b610, 0x1d5725002e304007, 0xa31301d92040235b, 0x65016c351024b203], fw [0x34325007a37000, 0xa0b2300bf3230179, 0x341004d224009520, 0x7019736000363010, 0x24a2200012a01007, 0x6760002531301473, 0x2100233150007372, 0x2b4306035633200, 0xc3360008fb64008d, 0x31401a737100dc30, 0x1004c221008cb130, 0x11420400a0a61009, 0x430301eb340019c3, 0x71007a3120346340, 0x1921000ad22102, 0x943600208350000b, 0x3240169204003420, 0x6007bb21007bb610, 0x15b3700023212000, 0x7314000631400053, 0x2100023140354203, 0xe301005220300, 0x31002b83030128, 0x5c313019d37, 0x2000230300952210, 0x19c34102bea03021, 0xd20500ae24301220, 0xa0a050083321], fw [0x41204018c00000, 0xba31500fa37001dd, 0x3260011332001625, 0x23d34000a0b310, 0x1c034000b3304007, 0x8321007a34002a32, 0x3009e3500073b03, 0x61312005a33202, 0x8d20300b0720000b, 0xa1301f7350002c31, 0x2032220401723430, 0x22b620174000011, 0x732102f8203007f3, 0x40073a150151350, 0x4d335011524001, 0x51340019230502e0, 0x2060083304000b72, 0x30089203015b3600, 0xee313002737201c, 0xe22100b735002983, 0x26013335000b0b63, 0x1d620300d533101, 0x33340028420400ba, 0x31401d92060073b0, 0x2021034000fa3600, 0xe3332007bb41023, 0x3600102304008cb, 0x2100fa35001de340], fw [0x9437000a620302, 0xd4202029b30400c2, 0x312000c31201ca33, 0x201a736100583320, 0x936000b920202c, 0x330502c234000282, 0x10006a305026f305, 0xa235000bf35001, 0x9c361027834002db, 0x3500171212010534, 0x30300a0b210, 0xba04021a315034, 0x636000f9b6303063, 0x3002213400133360, 0x9031401c620300, 0x30401ef2030145, 0x36000f3206022722, 0x100f0b6301453500, 0xaa243018a312014, 0x730400ad230029b3, 0x600cc2030034207, 0x21a36100ba36101, 0x2060127332023d, 0x3700034205005b20, 0x5008130200923520, 0x1ce2070091a0102e, 0x37400104350015b3, 0x5016c36100c7370], fw [0x100204004b31501, 0x2ba6100e336100cd, 0x3040070301007a36, 0x35331500387600, 0xb634300ba30101c, 0x6212007f312012ba, 0x41025433000a9305, 0xdc31401a0b6100, 0x62250017933200e4, 0x30100f1270025833, 0x1da37002842050, 0x42205001771301a, 0xc2120077b1400302, 0x10013bb130252270, 0xf9a0200c337000, 0xa833101543140312, 0x205015a22100ac37, 0x1008335001152030, 0xc031500e7305011, 0x3b6201c137100181, 0xa93040029312, 0x91b6201d420300, 0x76a12001a2210314, 0x2400155340002d34, 0x122b63004c2700, 0x31725001a0b41005, 0x5b030020b6100ee3, 0x5202c13050312204], fw [0x2e3b60008631600, 0x4e22102aa2700017, 0xa6102bf34000d537, 0x2943050038b640, 0xc203001f302008, 0x2130005320005d3, 0x21009a3010033b63, 0x31b62016c33202, 0x3e36000557130290, 0x330012bb21007a31, 0x4002320202522040, 0x17f3140107204028, 0x422101d421202c92, 0x40020533002c7303, 0x1ea250011025001, 0x21340001f3040022, 0xb6400dc2120020b6, 0x3012137001f83600, 0x6a202001d304008, 0x921201f8350029b3, 0x5001213500011301, 0x1913050017b6400, 0x15b620143a510000, 0x30602c9207008920, 0x20122a0100813600, 0x76b050012b2402f, 0x8206010437001f73, 0x400147370029f760], fw [0x2c920500a460202, 0xdf305012f221008c, 0xb2401c133201cdb6, 0x3001d305007a3500, 0x1d32500149225027, 0xf3400038b0200f12, 0x4001572501c4b52, 0x1746410055a6101, 0xc2b2100bf30302c2, 0x350007e360022474, 0x7432100227250, 0x7bb23004d21301b, 0x2340017f3610073b, 0x6402d13150287312, 0xbf30401a733201, 0xa531202f720602e0, 0x2050143b4101b320, 0x3006532100e33140, 0xd5304026f370019, 0xc3320078305003b3, 0x202c236002df306, 0x7c20201a636002, 0xe1240017f3150009, 0x30702db340015437, 0x1018a302012d3250, 0x12bb310046360014, 0x3b2100f120600392, 0x301973500221350], fw [0x7c2120077b1302, 0xdb36000792120115, 0x205025cb60009e37, 0x180b1400753210, 0x1f336000c7232019, 0x33250137b02011c2, 0x5000de2300055b60, 0xf53210017b0301, 0x9032402522050143, 0xa0100b5b24001b20, 0x601eb37001c33040, 0xfa340005920500f, 0x125000cf212017d3, 0x5000f43200094305, 0x1930300dc30400, 0x7775101fd30401c2, 0xb510084204019231, 0x300d420500b92120, 0x1273140031620000, 0xa340003420402213, 0x70000930402d3351, 0x3353120240b2100, 0x3206009f3720151, 0x370004b20201b720, 0x301d920701eb3500, 0x18c6200304304011, 0x3b03014c37201f13, 0x1201352030091b65], fw [0x5736000d121302, 0xa9250002e33000bb, 0x34001a6340028234, 0xb920301323150, 0x3521000e1325003, 0x9202023ab5300033, 0x7202922020095204, 0x149226026f30600, 0xa4202002833102f7, 0x2040038750026f30, 0x4003734000853040, 0x142030052205023, 0x2b5400e030400483, 0x10322207019e350, 0x25cb030224b6300, 0x2075100093050177, 0x204021fb51001f31, 0x301bb315023aa610, 0x7020200bf306014, 0x330001b32401be3, 0x24001a3240003342, 0x8823101d236100, 0x7f3700235b040010, 0x301012d216019737, 0x1c473000033620, 0x108312007ba31014, 0x3b0302673130209b, 0x61000037000ac315], fw [0x198306008420502, 0xd2206013bb620270, 0x34000622600137b6, 0x30039221007e3700, 0x1c3321029f730011, 0x52070232625013e2, 0x302943040346370, 0x1f031401c335002, 0xc530500512600252, 0x260005c342001e30, 0x1025c36001213600, 0x7d250029b313025, 0xe343019531200273, 0x50023ab31005c352, 0x7ba5101eb36001, 0x2e326018db03004c, 0x2420063301025fb5, 0x1009520500892060, 0x15b304004c240010, 0x43040076b0201c96, 0x2501513600304305, 0x1b932101f634000, 0x27321015e3400287, 0x350015f206024833, 0x2009f35202247300, 0x45321004e314023, 0xd360017534000a53, 0x500046324003b312], fw [0x6630, 0x101a320302b97600, 0x4e203025c760017, 0xc3600269204005c3, 0x720076b030224a51]]
def PTl7 : List ℕ := [fw [0x1b700038b4000, 0xf750001db740029, 0xa300007602002c72, 0x60039221000d1000, 0x127210027621000, 0x9b7000383030026f, 0x54000a3040036a05, 0xb640000da6100, 0x1a300029a50001c, 0xb50001cb740032a6, 0x10009605000a6240, 0x2b1000029a60000, 0x4106003bb60003b3, 0x3001bb740025321, 0xda60001ab0400, 0xaa600001b600026, 0xf520026f53000760, 0x3002610400142500, 0x1cb40000a360000, 0x7705000970600303, 0x600033740003e706, 0x1ca400021b3000, 0x8b700020, 0x325001e100000560, 0x70038703000a7210, 0x206210009604003, 0x3b500021b6100096, 0x21002eb50000da70], fw [0x2b607002260400, 0x147030030b600030, 0x3030029a700000b5, 0x5000000a3210, 0x202210026e04000, 0xe603000922100040, 0x23b740030b40, 0x2b40000272100, 0x12b500008b60001e, 0xa610024b700041a5, 0x31603002f1020, 0x2ab210000602002, 0x76040030b50000d7, 0x50000a60003e703, 0x2f103002b60400, 0x26e340021b240006, 0x7030002b60000db7, 0x33b030027a700, 0x4105000d240000, 0x4101000f1000029b, 0x510027b50000e703, 0x14b400026f6500, 0x20b250026f020025, 0xb70001fb73001f60, 0x2002473000307030, 0x26e540001000002, 0x6403002ab300022b, 0x70001eb010001b50], fw [0x26e60002bb2400, 0x2b200039604001c, 0xa60003e7700036b7, 0x200097050014a700, 0x2ab74003e304000, 0x56050020a2100406, 0x60004500000b240, 0x265040029b7300, 0x1e715000ab030002, 0xb300027b750027a6, 0x9603000e1000, 0xdb41001ba40002, 0x6b63001ba5000076, 0x50025b400025360, 0x25b740026e6100, 0x97140039a210006, 0x6030024b40001170, 0x4001bb40002d6030, 0x33321003ff04000, 0xa00000291000024b, 0x74003b3600009000, 0xf350002ab7000, 0x38760003e3030007, 0xa030008000002db6, 0x1003b70400067040, 0x15b700013604001, 0xe707003fe0300070, 0x14a50000ab60], fw [0x1e717001e60300, 0x1b10000ca600029, 0xa32000a605000f32, 0x10008b400000b400, 0x2ea700013000002, 0x65000025b6000171, 0x4003b1000021340, 0x271000030b2400, 0x10a020000a400012, 0xb30001fb30001fb5, 0x6b7000396060, 0x341020011000003, 0x2b40003075000100, 0x3bb720026e50, 0x13703001e71300, 0xf0000021b70002d, 0xb74001f702002a10, 0x4160300406040, 0x2c605001e607003, 0xff05002da600007a, 0x40002cb250013100, 0xb700000b6000, 0x9a2100331000010, 0x105001bb30003e35, 0x2a50003ca040, 0xbb400039621001, 0x101000fa7000386, 0x2500057050005707], fw [0x28603002872300, 0xa770000fb21000a, 0x303002db40002b60, 0x60029b3000072030, 0x57060014b42000, 0x7b13000f6040007a, 0x700002a300007a10, 0x6b610005b7400, 0x9a050004b620021, 0x330001e606000031, 0x2232100307600, 0x157040008b20002, 0xab40001e61400213, 0x500001a60000bb30, 0x32b600003b6200, 0x137210026f040001, 0xb400002b21004060, 0x3000e704002c6040, 0x1f6060021100002, 0x6f600026630000a7, 0x30018000000bb50, 0x1f604001cb7000, 0x17000001bb200025, 0x3300032b75001fa3, 0x35a7000241000, 0x38b500008a60000, 0x5604002d100003c6, 0x70001b63002b706], fw [0x3eb060005b1000, 0x2b60500416060002, 0x3210022b210030b0, 0x3002b6030007b600, 0xcb030012a40002, 0x82210039b750038b, 0x740016b400033b70, 0x1fa50001850000, 0x1b210021740000b, 0xb7300041030007b4, 0x5b20000e6050, 0xdb400015b50003, 0x7b6200066060036b, 0x74001eb610034b63, 0x6706002760300, 0x1ba30003fe040005, 0x6060006b510014b7, 0x2002e6040030b700, 0x207060015603003, 0xb770002610000257, 0x600012a500029a52, 0x31a60001232100, 0x3b21000ab140003, 0xb300003b400009b1, 0x40030a41003c6040, 0x206070024a50000, 0xf703002137000207, 0x30008b63001ba20], fw [0x16b620015b1400, 0x9716000db51001e, 0x72700057040013b7, 0x4003510000097230, 0xbb70000fb10000, 0x931400097250003a, 0x40002fb600041a40, 0x3f1000005b0500, 0x38b700021b50000d, 0xa510019e42000662, 0x1003c60300217300, 0xf6030016a70001, 0xe615000db720011b, 0x620008b30003b304, 0x7313000910000, 0x30a610021750000e, 0x621000d6030011a3, 0x39a700002a700, 0x6705000fb74001, 0xc6210009a060006a, 0x700036a70000cb70, 0x100003cb2500, 0x3fa03003b3500027, 0xa50003bb75001f70, 0x60019f62000e6040, 0x11706000db71000, 0xdb010006605000f7, 0x210002b500005321], fw [0xfb700025b5000, 0xda400016a500032, 0x3400036205002810, 0x1ba70002c6030, 0x11a70003d100000, 0x41020003a5000157, 0x3002c6070015b03, 0x38100001370700, 0x410400007020002, 0xa400019f23003f50, 0x4000c705001e7140, 0xc3030035604000, 0x57210009b7200157, 0x6000c6020013705, 0x3b600001a4000, 0x3eb2500101030035, 0x6030009626001e70, 0x50012b210016a400, 0x11b30000a370001, 0xcb720038b60003bb, 0x3003d7040031a70, 0x18b52003ff0200, 0x213600017b510024, 0xb300038b03000920, 0x50006b720005b210, 0x28b520025730001, 0xc221001e60400303, 0x7000217700024a60], fw [0x3b760002e60600, 0x5603001fb700000, 0xa700024340003370, 0x3000fb5000227030, 0x41b500009206002, 0x8604001cb6300282, 0x50000ba60003c606, 0x1bb63003160500, 0x3b700021b600020, 0x604001ab730027b5, 0x100191020026f300, 0x8b500008a40002, 0xc2030016b30002c6, 0x60001a70000c702, 0x33340000fa5000, 0x26f5000153030008, 0xa30000ab05000ab2, 0x1001e7060007b100, 0xba30000ab70001, 0x9f630015b040000b, 0x730014603003f500, 0x1ca700041b7000, 0x1c1000018103002e, 0x6030017102003034, 0x3610000057030, 0x16b700020100004, 0x100003e37000021, 0x286210014a40], fw [0x2d6050006b7400, 0x5b250003b50000e, 0x606003eb500008a7, 0x2060300061000, 0xb3140023b63002, 0x605002132100121, 0x1c603001ba60, 0xaa70003660300, 0x1bb500000a300003, 0x32100031000032b7, 0x22b640029a400, 0x101020007703000, 0xa704000530500101, 0x40003b73003eb70, 0x333030021b7300, 0x2b74003c2040001, 0xb3000116020026e0, 0x2000ba400002b700, 0xc6050022100002, 0xc1000020b14000a1, 0xd1010027b71, 0x1ca21003910000, 0x1b72000cb40001f, 0x704001eb74001170, 0x200217600001a500, 0x21721001db63004, 0x1a70000372100153, 0x40033b210038360], fw [0xba50001332100, 0x203140026e520020, 0x6060007a60000e22, 0x1000aa62000a3050, 0x3eb04000bb14000, 0x9a70003d7030021b, 0x2100191010041702, 0x16b50000e71300, 0xd7130019f420026, 0xf34003e1000033b4, 0x24b6000191030, 0x26f140037705001, 0xe6050011b5000011, 0x14a600025b23, 0x202030021b4000, 0x3c605003c100002d, 0xa700024b63001810, 0x2000ab7200171010, 0x3db500018104002, 0x26050033b600009b, 0x7500171030008a20, 0x66040027a2100, 0x1bb700028a500008, 0xb710021a710012b6, 0x3eb0300366050, 0x40a700039603003, 0xff06000fb60000ba, 0x700021a510007b74], fw [0x27221000ea2100, 0xda71003b3700008, 0xa5000286500012b7, 0x40025100000e7050, 0x417060019e23001, 0x1b73000ab0400247, 0x40003e7040024330, 0x77020010b6300, 0x261030002a600001, 0x7210026f32003db7, 0x26f12000fb250, 0x12b700019f64002, 0xe100001e20400147, 0x13000d7030009703, 0x3fe06002ab5000, 0x19e430007b700015, 0x6060001b20003e30, 0x60026f640025b310, 0x22721000eb24000, 0xdb740030770000bb, 0x60000a7600021b41, 0x24b31003e75000, 0x26f6200337210006, 0x2210012b40003010, 0xcb7400116060, 0x19f430028606000, 0xa5000096060003a, 0x700026e300032100], fw [0x3fe05002bb7100, 0x19b620032b300036, 0x606002ea50003274, 0xca70000da410, 0x40a50002da40002, 0x8a21002a7210014a, 0x710035605001cb51, 0x396050011b7000, 0x13b600006a210011, 0xa500030350003160, 0x40031100003ff030, 0x41602000f704003, 0x7400041b40001e7, 0x30029b310018b63, 0x17b62002ca0300, 0x26e140028a510022, 0x7040036604001cb6, 0x132100051000, 0x20a030026f31000, 0xbb200025b21002c7, 0x6001bb60003fe02, 0x1fa700016b7300, 0x15b7500227060014, 0xb74000ba20000d60, 0x50024b610013b210, 0x226250024a52003, 0x5606001ca500029b, 0x710020713000a725], fw [0x2a32100, 0x3bb040032b50002d, 0xb41003b703002572, 0x1000d6400024b500, 0x2ab600014100001, 0x5100003b750001ea, 0x4000a705003db60, 0x25b30003bb5000, 0x463000417030014, 0x6500013704002ca6, 0x10011604003bb700, 0x21a700019503000, 0xe6070028a7000227, 0x50028b500000b30]]
def PTl8 : List ℕ := [fw [0xb620000e6500, 0xe230000f640000, 0xe4300004020000f4, 0x30000e4100001010, 0xf400000f42000, 0x1030000e210000e, 0x530000f250000e61, 0x1020000f2000, 0xf500000f630000, 0xf600000e400000f1, 0xf230000f530, 0xb510000e50000, 0xe3000004030000e, 0x420000e600000f65, 0x5010000f6200, 0x4040000f300000, 0x5040000406000000, 0x10400001000, 0x4000000e45000, 0xf310000e620000e, 0x3100005000000105, 0xe630000f6100, 0xf5100004050000, 0x5060000e250000f4, 0x5000050200005050, 0xf410000e64000, 0x1060000e100000e, 0x510000e200000401], 0x5030000f21]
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
theorem h_2_0_1 : span (Z 2) 1 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 1 0 = true := h_2_0_1
set_option maxRecDepth 1000000 in
theorem h_3_0_2 : span (Z 3) 2 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 2 0 = true := h_3_0_2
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
theorem h_5_108_6 : span (Z 5) 6 108 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_18 : span (Z 5) 18 96 = true := @span_join (Z 5) 12 96 6 h_5_96_12 h_5_108_6
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_0_114 : span (Z 5) 114 0 = true := @span_join (Z 5) 96 0 18 j_5_0_96 j_5_96_18
theorem z_5 : span (Z 5) 114 0 = true := j_5_0_114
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
theorem h_6_900_6 : span (Z 6) 6 900 = true := by decide +kernel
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
theorem j_6_888_18 : span (Z 6) 18 888 = true := @span_join (Z 6) 12 888 6 h_6_888_12 h_6_900_6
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
theorem j_6_864_42 : span (Z 6) 42 864 = true := @span_join (Z 6) 24 864 18 j_6_864_24 j_6_888_18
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
theorem j_6_768_138 : span (Z 6) 138 768 = true := @span_join (Z 6) 96 768 42 j_6_768_96 j_6_864_42
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_0_906 : span (Z 6) 906 0 = true := @span_join (Z 6) 768 0 138 j_6_0_768 j_6_768_138
theorem z_6 : span (Z 6) 906 0 = true := j_6_0_906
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
theorem h_7_852_11 : span (Z 7) 11 852 = true := by decide +kernel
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
theorem j_7_840_23 : span (Z 7) 23 840 = true := @span_join (Z 7) 12 840 11 h_7_840_12 h_7_852_11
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
theorem j_7_816_47 : span (Z 7) 47 816 = true := @span_join (Z 7) 24 816 23 j_7_816_24 j_7_840_23
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_95 : span (Z 7) 95 768 = true := @span_join (Z 7) 48 768 47 j_7_768_48 j_7_816_47
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_863 : span (Z 7) 863 0 = true := @span_join (Z 7) 768 0 95 j_7_0_768 j_7_768_95
theorem z_7 : span (Z 7) 863 0 = true := j_7_0_863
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
theorem h_8_60_6 : span (Z 8) 6 60 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_18 : span (Z 8) 18 48 = true := @span_join (Z 8) 12 48 6 h_8_48_12 h_8_60_6
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_0_66 : span (Z 8) 66 0 = true := @span_join (Z 8) 48 0 18 j_8_0_48 j_8_48_18
theorem z_8 : span (Z 8) 66 0 = true := j_8_0_66
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 100 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 11]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104185__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104185__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917831130612073012129693696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920917831130612073012129693696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104185__k10.upper, PEqualNP.Outside.V_meta_104185__k10.lower⟩
