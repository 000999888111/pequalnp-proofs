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
namespace PEqualNP.Outside.V_meta_104470__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xffffffffffffcc00) 64) 0xfaf0eac000000000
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
def rowsT : List ℕ := [6, 7, 9, 10, 11, 11, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44, 44, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 38, 39, 41, 74, 43, 75, 45, 46, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 41, 97, 38, 98, 39, 43, 99, 38, 52, 100, 39, 45, 53, 101, 41, 104, 43, 46, 106, 45, 46, 60, 108, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 74, 82, 98, 75, 83, 99, 84, 100, 85, 101, 78, 86, 102, 79, 87, 103, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x38e38ce, 0x309e704be39b336c, 0xcacedc71c6718073, 0x800f1cd99b665676], fw [0x927f0f, 0xc38f80b827e3c38f, 0xcf76001f87e1c7c, 0x1c01f1e1c7867bb], fw [0x3f03ff0, 0x12297d1fca3fc0f, 0xf0f87f81ff800000, 0x1e0fe01fe07f87c3], fw [0x3ffc902, 0x43f423fe410bfff0, 0xff9ffe00001f80, 0x1ff0001fff8007fc], fw [0x1249254, 0x97fffd008803ffff, 0xff00000000001fff, 0xe000001ffffff800], fw [0x24924a9, 0x2bfffffffffd5525, 0x505ae00000001fff, 0xffffffe000000000], fw [0x3ffffff, 0xfe494a251256aada, 0xafa51fffffffe000, 0x0]]
def NN : ℕ → ℕ
  | 3 => 5
  | 4 => 47
  | 5 => 382
  | 6 => 1607
  | 7 => 1178
  | 8 => 70
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd083f08, 0x8bd45a30710655d6, 0x5b0d3ec204deb325]]
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff197d581, 0xf05d0db8ee7d2aa2, 0xe9f5d152e9e44ec2, 0xe6d5dc28e36cd04f, 0xe196f61ed1c03e16, 0xc41e2387c1bbb7fc, 0xb98b52d5b845df26, 0xac948d8aa0972b2b, 0x9eaac24995e9c715, 0x942d26bc904cb9ba, 0x9024c8ae7fe0b6bc, 0x7f8543807b6993e9, 0x7b01446178ee55e9, 0x78c061e172a9d387, 0x6acc5424675241c9, 0x667f55b062abb5f0, 0x5b0a827d56df1de4, 0x567058f2554b54ac, 0x51c2239a4546d7c1, 0x42388f013b02e0ae, 0x3267c8f63073f42e, 0x2c9423272af3f97f, 0x25d8702521e0c06c, 0xb5481c9026e6ef7]]
def HTl5 : List ℕ := [fw [0x2fd032ad2f293840, 0x2f149ebb2ceb0bfc, 0x2c4885ac2c062c21, 0x2bcd52a12ada9f9a, 0x2aa9920b29fc03e6, 0x29e19edd295218f7, 0x256735b8250febcd, 0x24d4efa724ba6feb, 0x242da6a62304ac1f, 0x22399ad420ce4af5, 0x20ccadbe20c4bf5a, 0x20bb40ce2072bab7, 0x1f66624a1f5c35e6, 0x1efcf54b1e953250, 0x1e59b08b1d2d168f, 0x1aa89c311a9562f8, 0x17b8912d16e0b323, 0x16ced5df16c10129, 0x169127891680c847, 0x158b1260141663e5, 0x126b1d361217aeb7, 0x10f7bf711012242a, 0xf90e0f50dc67eda, 0xd308a570c47a080, 0xc4658350b133b8c, 0xa0a077208c622a8, 0x7cf992d0662d2e1, 0x625fa53058ddceb, 0x53e0dec04906732, 0x43f6ef7041bacaf, 0x41b7bbf03abe254, 0x3213c2902088803], fw [0x5273710450c07180, 0x505a3fbd50577b66, 0x502d92794f11ba88, 0x4ee566514ec4c410, 0x4e27bb204de3414d, 0x4dcdfb0f4da7d966, 0x4ca39cf04c77b650, 0x4b67d3e64b3bdf7c, 0x49c9194b481c72dc, 0x47bec1d047471fbe, 0x46c431ab46a72c24, 0x45e862de44844ff3, 0x4445c6904323b0ba, 0x42b12fa6429f7454, 0x41fdb95341fd3d49, 0x4103c50e40a8c34e, 0x3f6a78d93f2381ce, 0x3e48ec6f3e437cf2, 0x3e3356663e25052a, 0x3e0981d43d96db32, 0x3d8fc67f3afbd0e8, 0x39237b0a38a8d44a, 0x389338da3859a7c8, 0x37c40bd63736e7ec, 0x365230fe35e3f616, 0x35d7d432352681c6, 0x349d4875342bdaec, 0x33e4cae833e10e17, 0x33ad7a9b3379de7a, 0x32e6673d3198255d, 0x315135f830ffb26e, 0x30c2ac5a307252b4], fw [0x803330a27fea3a31, 0x7f9eb7a77f38845b, 0x7e3422e07e099de3, 0x7dacc0c47d0ef709, 0x7bdfd8f47aaade85, 0x7a858d067981c8cd, 0x7973125f79062da3, 0x78ee55e9779818ea, 0x76f3c079767f2789, 0x76459e4274fce6c1, 0x7465b90b740db798, 0x73b778177311f701, 0x7290efb871cc8352, 0x71c5d4df70b209cd, 0x6fab0e556f586ec9, 0x6c19c3496ba2b047, 0x6b2f08916a7422d8, 0x67d22b0f67cc8bfc, 0x6693e0f265f29798, 0x65b489f163f9b60d, 0x63b94db3635c2131, 0x6283651d6218030f, 0x6109693e5fd3d663, 0x5eaf9ddf5e42f7fa, 0x5dab359a5cdc3b71, 0x5ca463e05ac5b80f, 0x5ab78ae95a7de517, 0x5895939a5657b55f, 0x55ac3fe1554886f3, 0x5519d01954f26270, 0x54edb29e546c3d82, 0x542ff96454269c08], fw [0xb057dfe6af7cdc7c, 0xae0436e7ad4cdc71, 0xad31e1e5ac6b3996, 0xab0a5312a8d3d9c2, 0xa86324d9a80f9983, 0xa7f4e67aa7dc05e4, 0xa7c6994aa7c61399, 0xa72d901fa6a54e8e, 0xa67f54d3a6264e2f, 0xa60a4e30a35e65a2, 0xa32c4a29a2db72d8, 0xa2b815e5a21ac8e9, 0xa1e52b48a120220f, 0xa0c65bff9fcbb525, 0x9f9c0b209edf8648, 0x9e918a139e13ff30, 0x9cbe22e89cb0711f, 0x9c0f6dd8984dc7dc, 0x9781c2959749f0e5, 0x9712fda396d09102, 0x95d5ea28942ea308, 0x9213c17a91bdf85c, 0x904e18128fb3016c, 0x8f9c31ba8e50c7d4, 0x8d6f18cb8d0b5425, 0x8ceb83908cd0c8b0, 0x8b32bba7884d94f6, 0x878c11088752f1e3, 0x85aa4dc0854e41ad, 0x84adeb80832be2a5, 0x826b38e380eec494, 0x80e095b580c6600b], fw [0xdabc36c0da190aa2, 0xd95d76b0d938f0e4, 0xd86d4ed8d86d3297, 0xd82a223cd7fb9f9f, 0xd733e3f1d6f77950, 0xd671d9e7d61e471c, 0xd610ac94d5fec58e, 0xd4bc063dd4aee1bb, 0xd434a5cad38e0782, 0xd33a123fd30e41ba, 0xd2d3c250d1b4a0d4, 0xd161a9a3d0b842b1, 0xd0018590cf96abf9, 0xcf926f0ecdcfd29d, 0xcd8fff19cc42d101, 0xcbd6be44cbd19fa5, 0xcb6bde25caa00074, 0xca6a0896c97e18e5, 0xc80d83a5c802b214, 0xc7988e64c605d6e9, 0xc525024ac4e5bbef, 0xc2137d10c189cf88, 0xc0cd5484c099e3dd, 0xbeda39cfbe1ea5dd, 0xbd23fc1bbbf5131e, 0xbba37c2ababc40a7, 0xb98b52c0b932c016, 0xb895b76db8185b7b, 0xb7c285d2b750f472, 0xb48935abb45da992, 0xb402210cb355c7f9, 0xb2512e46b23de58e], fw [0xffffffffffffffff, 0xff416214ff06bb51, 0xfec6ffc1fd917904, 0xfca14545fc4f9911, 0xfc38bd3dfb450ef7, 0xfaa73889fa76fbaf, 0xf9f0a20df9538e7a, 0xf8143484f763208b, 0xf727f4d0f5f1ae95, 0xf5e89869f5e843ff, 0xf5ac96f2f5726b79, 0xf51779c5f493c260, 0xf45ae68cf3da6660, 0xf3938cd6f2b20943, 0xf1d51c2ceffad710, 0xef1c7055ee03f2e0, 0xeb0bb60be9a53e50, 0xe9a4f3e2e93c4df4, 0xe93bb734e9252c9f, 0xe8181283e7e0b001, 0xe5eed38de5c77b1f, 0xe5b6cdcde5b188d4, 0xe56fa3d2e51936df, 0xe50ac5a9e4d4d393, 0xe41e9005e3db123d, 0xe3523a07e23f517e, 0xe1952602e17280b1, 0xe110c83ee0f8b7ed, 0xe079250be03ae1c5, 0xe0063e24deb1d13a, 0xddd31a6fdd37a0ff, 0xdbe034abdb73af44]]
def HTl6 : List ℕ := [fw [0x9a9bf9a096f542b, 0x94f381f091cd350, 0x8f9de2a08efc57f, 0x8a7c9fe08a556ca, 0x88438190878ecd2, 0x872e5b70845cbdf, 0x83b331a083b2e3d, 0x7e7ab2907e345d8, 0x7707c3d076f6676, 0x769e57907557029, 0x74b250506ec6728, 0x6a87b9f06966756, 0x58860a504fe32ad, 0x4f7435f04d28ce6, 0x4b382dc04a6ff66, 0x4a2eaca04a01af4, 0x4869f9d0486196d, 0x469b7390447ed77, 0x43f2aed0428c2f1, 0x40a89c804028fe6, 0x3ff1ab203f9a21b, 0x3b8dc02038099ab, 0x37167db03699c38, 0x364144d034d469d, 0x337582d02fc08a9, 0x291956102674f9e, 0x24e7fd70223e9b4, 0x1e5d4d601876176, 0x1797c1301537658, 0x1131b0d0110edc7, 0xeeb4d300d235da, 0x203fdc0016c71e], fw [0x1367d26d1309a8da, 0x12d8897b12ae2334, 0x1296dedf127b9963, 0x1264c9b1120f0200, 0x12044e5911df7dbb, 0x11d93a6e11c2a22f, 0x118dc557116782af, 0x11453f6810c227fa, 0x10b2283610b1e638, 0x1050a2e5102f9403, 0x101df1110ff0c8bd, 0xfe67bbc0fe4f8a1, 0xfd17d460fbee08c, 0xf9f39530f9bbea9, 0xf5b088e0f3298c4, 0xf1698930eed12f3, 0xedd7b7e0ed6d66c, 0xea492790e973e44, 0xe6cd55c0e67d47d, 0xe32a3cf0dd807f5, 0xd5903270d584206, 0xd308a570cd9f15d, 0xcc8de5d0cbdf15e, 0xc7bb6590c505ce1, 0xc4d6c690c45ef1b, 0xc33b6930c31d8b5, 0xc1bb4720b55b607, 0xb162ced0b0cef89, 0xb0cad4c0b0328d1, 0xaf7bbf20ac2d53b, 0xa59fe230a471248, 0xa25288c09d6e89f], fw [0x1ebc6ca21ea7683f, 0x1e91dac41e762900, 0x1df9c06a1daa0f6d, 0x1d9d15ac1d862934, 0x1d76f8f31d29732f, 0x1cdb79e91cc75fe1, 0x1c7387711c27c949, 0x1c0a4c9e1bfbfb1d, 0x1bd3b0f31b7657eb, 0x1b5084bf1b1fa46f, 0x1b165fd31b0d0625, 0x1b0741691b015443, 0x1af49bf01abb153c, 0x1ab607251a8c0148, 0x1a37b1561a157459, 0x1a0867f119ff58c6, 0x19db959a19c67a1c, 0x1944a4f818dc41c2, 0x180aebd517e19ae8, 0x17bd97c1175d70c1, 0x1715ff9f17147e9d, 0x16e0b08016af438f, 0x165f503616367968, 0x1615e17815dedaf1, 0x15bbcc2b159fcc2c, 0x157b6e1e15618d3d, 0x1541fc06151b3a9e, 0x1486905314463cbb, 0x13e5851313e1fd44, 0x13ad63e6139185b9, 0x138f4e651383d4da, 0x1376ceea13766706], fw [0x28bab7392897d3fa, 0x288354b7284e47c6, 0x282b356927ec7983, 0x27a46e9d27811e45, 0x275803ce26bf4e02, 0x26776ffb2671a178, 0x2642f14b2641c0e1, 0x2631091b262907e6, 0x261d0c5a26124888, 0x260dc66625f99dcc, 0x25a0743e258f3d04, 0x2585e31b256d6257, 0x256480e1255c569a, 0x2546e53e250f6074, 0x24d4efa7248962e2, 0x23ee91cf23e22133, 0x23e204f223d59743, 0x23b18bfd23a248b1, 0x23a042f7239caafa, 0x235890b5234e03f6, 0x232a35782304ac1f, 0x22bd35de22a8b64c, 0x229440fc22407d7f, 0x223f978621d9ebe2, 0x21d865f621bd4a0b, 0x21b8539a217d850d, 0x2145d6a520dd867b, 0x207d45e9204accd6, 0x2011f400200d63f7, 0x1fa978251f790916, 0x1f495a9b1f32a085, 0x1f125a781efe54b8], fw [0x33e9e10833d31156, 0x338744b73379de7a, 0x3368fcf73366f837, 0x3340902832fe271f, 0x32f3578f32eea684, 0x32ae680d32665be8, 0x32457473321f8153, 0x31e9a13c319a399a, 0x31754a3b3149262c, 0x311dabc430d11950, 0x307f9804302f2632, 0x2ffa79dc2fe4059d, 0x2fd4d9352f913196, 0x2f0bebbb2e095673, 0x2dee2f372dd905b4, 0x2dbf75582d87db20, 0x2d7c76f22d642a44, 0x2d0d7d522d0170f8, 0x2ce7530c2cad5114, 0x2c859a992c847492, 0x2bf6071e2bb654b6, 0x2b8a911a2b46ad04, 0x2ae866cc2ae1d8cd, 0x2ad4a12d2abbaddc, 0x2ab403d42ab35770, 0x2a9ff3cb2a9d4a13, 0x2a47e3062a479898, 0x2a3c3da82a1d6324, 0x2a1c4c5129bcb608, 0x29372ff72902679c, 0x28feecfe28eee626, 0x28d2e62728bb6fff], fw [0x3f303fe93f27ed0a, 0x3f20f2063f0b354d, 0x3ef514a43ee2ff05, 0x3ebdab153e8f8145, 0x3e341dba3e053eaf, 0x3e023c593da9f4ad, 0x3d674bea3d655099, 0x3d632e803d475f12, 0x3cffa6ce3ce0b781, 0x3cdb61f33ca3d51c, 0x3c84a7783c794920, 0x3c5844c93c2bb641, 0x3be513383b9b06b2, 0x3b5e4f643b49dd3f, 0x3b015c213aea6c5e, 0x3ae848f83a8b1dc9, 0x3a8875c13a2029a7, 0x39ff869239d1d12d, 0x39c3d79e39a06580, 0x3979c23d3976f044, 0x3956afbc38f42f9e, 0x38d72a5338b975ee, 0x387c496a387a118d, 0x3868e739385c08e2, 0x37efd1c437955aab, 0x377dd1c6370f72e5, 0x3694534b3686c988, 0x36336cc3361a3474, 0x35f4d7f835e733df, 0x356032ac3499fefa, 0x348fec4b348375cb, 0x340fb75c33ea41bf], fw [0x48682e0648518c1d, 0x4802ccd447ed19e9, 0x47c46b6c4766d882, 0x4705779246d8f82b, 0x46c961ed4631411a, 0x461c95f5460b5269, 0x45dbe57645da7808, 0x45d40d28457b2a32, 0x45416a48449dd6b8, 0x44533dbc444d2583, 0x44370b4a4412cc02, 0x4408689543ca23c6, 0x43c3e0da439b944c, 0x438d9fcf438906df, 0x4383e6884353a0d9, 0x43534c2642b07a0d, 0x429ef817428b902f, 0x423362b241c1e4a7, 0x41b34e9241a1c533, 0x41992c3341782f48, 0x416e2803416680f0, 0x414a1ed0413738cd, 0x411e9fa740eae52a, 0x40e750bb40dd2513, 0x408a7ce0407d886e, 0x4075bf5940738129, 0x403145724025a237, 0x4022f68940184f1e, 0x3ff0879e3fe27e39, 0x3fdbf30f3fcfb8e7, 0x3fc638b93f97038c, 0x3f5aa75d3f567993], fw [0x53f846c153bccb5f, 0x53b3bc1853622906, 0x5308276552ffd1e6, 0x52d42b7e52ca1d87, 0x52937ffb525b0705, 0x51eb43f751bea590, 0x517cfaf45168c181, 0x51614d7b50f51e15, 0x50a6463a50986a94, 0x508e115350438b80, 0x501a39f74fd8cfcd, 0x4fd4c9f14fb1d51b, 0x4f5c76dc4f29f881, 0x4ebb3ede4e94c105, 0x4e8d22294e34761c, 0x4e3147514e20e191, 0x4e1cb4e84dbcf281, 0x4d9957e84d8aae8e, 0x4d7d5a594d77a70f, 0x4d3de3e34d32a08d, 0x4d263ab74d247c05, 0x4cffe9214c834624, 0x4bb5e03d4b30488f, 0x4b04cfb84afc3eef, 0x4ad7a2b04aaa6f77, 0x4a9838154a67f8ce, 0x4a5d2dcb4a51b4bc, 0x4a412dcc4a3bd21c, 0x4a2e68384a2b52dd, 0x4a1e071a49c9cd12, 0x4998028b49765749, 0x48ee9e0c48b2b97f], fw [0x5dddc8ea5dd9830e, 0x5dc9647e5d9ef65d, 0x5d907f035d84ceb7, 0x5d7233855d245bd4, 0x5cebeb745ce63ac8, 0x5cd49ce85ccc9709, 0x5cbdf6755c6ec36c, 0x5c6c91c75bf9656e, 0x5bd14bd55bb1183b, 0x5b596b7c5b4b40e2, 0x5b4370425b35e6cf, 0x5b35ca8e5b0873f4, 0x5ac031ed5a7a7813, 0x5a5cb1505a4adefa, 0x59fc7be859f2c0a2, 0x59f249e959e77058, 0x5971c7f6594dd68e, 0x59410d2c59325331, 0x58c1da8d58baaa9b, 0x5821a0cb5815bacd, 0x580aed6057e8c290, 0x57d9c96757b5d2c5, 0x579b6d2a57717a90, 0x576a871457412567, 0x57236cf856fd3dc1, 0x56f4c8c656d2f8fd, 0x56c7b6fd56be0c92, 0x56339c335628c61e, 0x558308e75576dfe6, 0x55456c4b54af908a, 0x54800d14547d38cb, 0x546c3d82540156b3], fw [0x67ae3fdb67a9b280, 0x679f88bf679ceeca, 0x679681e96760c47f, 0x673463db66cac84d, 0x66bff86966bf9aee, 0x66540e53660c1a92, 0x660a354e660140d2, 0x65fe9ae965d9425c, 0x657aa2ef654bfc7f, 0x651d4104651173b8, 0x64e8d93164d07820, 0x649796ab648c85da, 0x6446e2ef642a2f9d, 0x6411333f63d96035, 0x63a6fed9639999bf, 0x6361e4c86357ba73, 0x6351c049634baaeb, 0x632b772962fd43b3, 0x62cac650629515d9, 0x6249931f6222e7fa, 0x61b9567f619a6eff, 0x617011ed6167640b, 0x615ef693615b065d, 0x61195fbc60f3c5fb, 0x60c22f5660a539c8, 0x60799a756032897e, 0x602bf2ba5fa4625c, 0x5f89726d5f866664, 0x5f7ef39b5f7b187e, 0x5f6665355f6361fe, 0x5ea2c3645e8bbf8a, 0x5e619ac55e4567ce], fw [0x720687d071cc8352, 0x71abcb5771ab5a2f, 0x719e05fa717dbf6b, 0x7172b9f270ce5abd, 0x702f42416fcbdcf1, 0x6fcb9dbc6fbedde7, 0x6fbc41b76fa2fc7b, 0x6fa2bdc16f5036b6, 0x6f4027866f0ff5a0, 0x6ef990816ed0a794, 0x6ea0e8326e601db2, 0x6e5c7dbd6e154ec6, 0x6dd878746d9cca1a, 0x6d81908f6d7c1db4, 0x6d704b1d6d3df712, 0x6d19ea3e6ce6035b, 0x6cbbcbc76cabb6f4, 0x6c8a67696c75a443, 0x6c6df7356c33eee8, 0x6bedc4966be78d0d, 0x6be5170d6b936d29, 0x6b7765456ae3c2eb, 0x6aa7a8406a65988c, 0x6a198a8c69ce82e1, 0x69ca5d7769b5f322, 0x69a1c9f169737654, 0x69724f30696a3ce4, 0x695df69a69122351, 0x6906ebfe68fbc354, 0x68d0646568c97f61, 0x684eb96c683e31b6, 0x68185c8067d35da0], fw [0x7b9e75997b8c4cc1, 0x7b6bf4a77b6ac38d, 0x7b3117377b05a755, 0x7adccc7b7acc2cbc, 0x7ac55b1b7a7beb83, 0x7a7a48997a704488, 0x79d0887379a3b488, 0x7987284e798438a1, 0x797a6d17796617ec, 0x78c16a6178ba468c, 0x78a8798a786b8566, 0x78626702785fde52, 0x782abc47780284e7, 0x77bd580277bd4668, 0x77b44230778fd48e, 0x778ec5df7768a6a7, 0x7762657f774224f7, 0x77237e8376f63a60, 0x76d5edd976ba945d, 0x767a78e376786ec3, 0x7671164276604934, 0x765efae9763fa499, 0x75ed147a75eb8070, 0x75d68fd0759da695, 0x7570f0c1756a51a4, 0x755601f5752a37cf, 0x7526412b750082a1, 0x74aafe30747eecd4, 0x7438652c73c94eaa, 0x7367f5687354f65d, 0x7311f70172ae6377, 0x725063ac7206b239], fw [0x86b8effe866246d5, 0x864eaa0c85b857a6, 0x85aa4dc085a9604d, 0x8547a7da8523a348, 0x84e409b884e09ac4, 0x84de742a84d11ff5, 0x84c0709c84b2edce, 0x8480bb3b840eb429, 0x840884a484080b30, 0x83f7d07e83ba3cc2, 0x839c7ffa836a4f07, 0x8342cc77830dddca, 0x829fe1fa8249aa57, 0x822b7cb98217ed87, 0x8204c6e481ef8a29, 0x81a669bf818f97b8, 0x814ecffb81490621, 0x80c04c62808d3d68, 0x807253c0805e7980, 0x8004bbbc7faa8771, 0x7f63a4837f628a31, 0x7f599d3e7f55dcb3, 0x7f51c2177f4ddc3b, 0x7f3503a07f2d0878, 0x7f1831087ef3165c, 0x7ec89a4e7ec20f24, 0x7eaa31c27e53cafe, 0x7e4188727e099de3, 0x7df89b5e7d8863f2, 0x7d1bb5247d0ef709, 0x7ca42e747c70d934, 0x7c05f9577be7250a], fw [0x9220dd0491fbeff2, 0x91bd59db9166139f, 0x9126362a9077d983, 0x906dc248900838ae, 0x8feeefe08f6768c1, 0x8f4734a38eda6f8a, 0x8ed54fdc8eca5fd1, 0x8ebfdfd68e97f130, 0x8e3d48ad8e108ad8, 0x8def2e828dd4e52b, 0x8dc538fc8dc27592, 0x8d92e24a8d89548f, 0x8d5c0c3b8d4433c5, 0x8d2814c28d1a5b01, 0x8c9931e78c789764, 0x8c6bae3f8c5d958c, 0x8c221c258c0c56cc, 0x8c0a78978c041ab7, 0x8c039f728be381a7, 0x8bde842d8bbc1840, 0x8b806b528b672276, 0x8b02db668a9e47cc, 0x8a9854248a44dee8, 0x89e178c689d214ee, 0x89bdbec5897e542a, 0x897b1b60891ce476, 0x890996c088d68545, 0x88d354e588d0c090, 0x88a0f78e8803b9da, 0x87fd81cc87ae101d, 0x878cfa46875b83df, 0x86c972b886be9053], fw [0x9b05b3ff9af56ff3, 0x9ab767ea9aa27556, 0x9a986e119a5a38a7, 0x9a4085e39a1e86ae, 0x9a1e02929a127fee, 0x9a0dc01b9a0b1197, 0x9a076b2199f5f8a9, 0x99f49b8299e646f5, 0x99caa21e999c8d76, 0x998059459956ebfc, 0x9942cd65993489cc, 0x9904154c98e84701, 0x98bd2af198186f46, 0x98096e7297d5b6a1, 0x97ccafd7972d593d, 0x972ca5ec96d1e372, 0x96c4499a96a8b8bf, 0x969bfa26964d4fba, 0x961ad03695d437cb, 0x95babc5695992038, 0x950f5946950ee233, 0x94dc4b3794ba21f1, 0x94b15fc094a981cd, 0x94713de4944fede2, 0x94116e8d940d74ee, 0x93f7e84893f51404, 0x93ec495d93ddbb96, 0x93c05763932e573c, 0x931615b59312338d, 0x9311838592fc173b, 0x92a13652928b374f, 0x9280f5ca9259345a], fw [0xa42e0af3a41e807b, 0xa3f78fcda3dfedd3, 0xa3d0807ba3bd8430, 0xa3a1b3e4a3845024, 0xa37a6614a37a48df, 0xa3755e0ea33c529f, 0xa33b52a9a308b63f, 0xa2fddf5da26ff49f, 0xa1e52b48a1cc87b5, 0xa17ed2b6a16809e8, 0xa15f69dfa1469035, 0xa1380ae4a122487d, 0xa120f762a0f58f8d, 0xa0ed334fa08678ad, 0xa0808b14a07dacbd, 0xa06734c6a04b75cd, 0xa031d9e6a007d0ab, 0x9fe7dadd9fae350b, 0x9fa4cbba9f46dc03, 0x9f38718c9f1ca1c7, 0x9f0a480d9efa10f8, 0x9e650fb09e4dda4b, 0x9e4cae9d9e343072, 0x9dff6a1e9d71db9f, 0x9d5dfaea9d3c5e87, 0x9d163fd59cfe33af, 0x9cda76ff9cbf9f23, 0x9c8089f39c4b1420, 0x9c2ae7fb9c09675e, 0x9bacbfff9b9d4a53, 0x9b987e449b62d098, 0x9b4b3e819b1775a0], fw [0xaf10e82aaeb8ffc5, 0xae9a094aae95ea93, 0xae71dac9ae559d48, 0xae164150ae1620a4, 0xae07798cadde6a66, 0xad9effcbacfb6adb, 0xac89b6bfac69781b, 0xac4554f8ac31f2c7, 0xac1d21abac107fa0, 0xac000653abeb1e1f, 0xabca4985abc430e6, 0xabc3edafab9f433f, 0xab5c598aab5bc058, 0xab2c8263ab13e967, 0xaab41c83aa7ab888, 0xaa61b2b0aa4d5b59, 0xaa3f0835aa39ce3a, 0xa9d976faa9c2d0e4, 0xa9af084ca9040301, 0xa8e91722a8510dc7, 0xa828b6d1a818a71d, 0xa80bf1a0a7cd0685, 0xa7b76837a7a27144, 0xa78307dda75eeb8f, 0xa754a5dda74b279f, 0xa6cac7c0a6bbd9a0, 0xa67f54d3a64cbbcf, 0xa63f679aa6317482, 0xa5ed8a26a5d020e6, 0xa533419fa4fe7c30, 0xa4b82b0aa4a1dc5e, 0xa49c5abea46af02b], fw [0xb909109fb8ff9b75, 0xb8b537a8b8b0ac72, 0xb8aef45bb87fe067, 0xb86fdb0fb7c7d8ce, 0xb7c1b4c8b7ba90ce, 0xb7b44d81b78e959f, 0xb7488317b6c682aa, 0xb6b76a1fb6ad62da, 0xb69d7780b67b6775, 0xb6649767b61eaac4, 0xb5ec5280b5cbdbd0, 0xb599097ab534c97c, 0xb52e9f08b5085dbc, 0xb505c40db500e961, 0xb4f1aba6b4db5e49, 0xb4a84e64b4767adf, 0xb463e3feb40db6e2, 0xb3e61699b3c7cfba, 0xb3c49ed0b3afab4a, 0xb393ab4bb346fd65, 0xb33f97cdb33aeaa6, 0xb2cf565db2a8bc1f, 0xb2512e46b2197d64, 0xb1e37cd9b1ae2462, 0xb171e00fb113089e, 0xb0d8afa8b0af7fd7, 0xb09fb508b0994305, 0xb0846b0ab064593f, 0xb05f5885b04db306, 0xb04b1a06b01a89de, 0xafb3a3eeaf8bc5d2, 0xaf857ee5af111d9e], fw [0xc263d732c1f3f9df, 0xc1ec19c0c197ba57, 0xc18b80e9c1792fc1, 0xc16904bcc1553a72, 0xc12da6afc1118461, 0xc0f70954c0d219c6, 0xc0c2c2b1c0b2c728, 0xc08603edc04f86a0, 0xc03998b4c0304993, 0xbfdb2e79bfb8fbf1, 0xbf8cd58ebf5a0187, 0xbf46f41fbf3660a0, 0xbf060359beda39cf, 0xbeb86b88be9b4f9d, 0xbe80a767be7ae448, 0xbe6bef5cbe53f259, 0xbe221e51be1ea5dd, 0xbdbd3917bdb19bba, 0xbd637906bc827da5, 0xbc727c17bc69e428, 0xbc5058c4bc42926d, 0xbc391ae7bc2c433b, 0xbc24106dbc0b92bd, 0xbbf5131ebbbf5be7, 0xbbbf50f4bba60599, 0xbb82c5e9bb739e4d, 0xbb5bd0ccbae39c8d, 0xbacd411fbac5bfc1, 0xbabb3f00b9d7b64f, 0xb9c09826b9a3e083, 0xb95769e2b94e7075, 0xb94dfe55b93e078c], fw [0xcbde85dbcb74c9ca, 0xcb60f62ecb1389fd, 0xcaea36cccac99dbc, 0xcabc54beca2a0bad, 0xca13efd4ca13c210, 0xc9f7b77dc9e29ec8, 0xc9a2bd67c97e7039, 0xc97672f6c969fae9, 0xc954f177c94eab66, 0xc9423697c9275ab9, 0xc8f14f82c8ddb749, 0xc8cd05cac8bc22e0, 0xc8b9d93bc8a2d004, 0xc88daafdc883c95f, 0xc87bd878c86f540f, 0xc859839cc854d764, 0xc83a3baec82242b4, 0xc8183b6ec702be82, 0xc69c715ac69a912b, 0xc673a784c61f1488, 0xc60aa610c5fa5f5c, 0xc5fa3ef1c5d1e321, 0xc54be2edc501a1b7, 0xc4f42622c4c65145, 0xc4b57bb0c4b4ebad, 0xc4a99a4ec483801e, 0xc4513c13c43339b6, 0xc41717dac414779e, 0xc3cc5d00c3c5775b, 0xc38fde9ac323986a, 0xc2e8f942c2dbb74b, 0xc2909022c26ddbdd], fw [0xd687bd5ad61beafa, 0xd5a713c8d59155cf, 0xd57eb056d523a159, 0xd4f7e87ed4e9f194, 0xd4bc063dd4abc5c7, 0xd4a9324bd49c7769, 0xd477e003d45906a3, 0xd412cfccd40863dc, 0xd3d0d440d3c49ec0, 0xd3c2674cd3adf1fc, 0xd383ad4dd2fbeed5, 0xd2e105abd260c083, 0xd220832cd21fc9b0, 0xd1adfe43d18413ab, 0xd15d4f8fd121eb93, 0xd11f2016d0f2063e, 0xd0f05312d0eeb5d1, 0xd0d92debd0969301, 0xd05a443ed0312b41, 0xd00c523fd0043238, 0xcff75f64cf87021f, 0xcf6c34e2cf42a1b5, 0xcf2d06f6ce85ce38, 0xce246cc2ce11bd7c, 0xcdab264bcd9ebbdd, 0xcd736d61cd587faf, 0xcce63803ccaed2e8, 0xccab92cbccab5511, 0xcc71b968cc5b9d08, 0xcc417d2ccc331c99, 0xcc26fa71cc119fd8, 0xcc0fa227cc00662b], fw [0xdf0c6c9ddefa29ea, 0xdef021a6deedecc0, 0xdebbc480deb1d13a, 0xdea00d1ade63208c, 0xde5542adde435715, 0xde2d4d9ede265fd5, 0xdded02cddd5da18c, 0xdd4eb5a9dd32cab2, 0xdcf01861dce58633, 0xdcd04d8fdccb0677, 0xdcca1871dcc9de09, 0xdcb21289dc903bd1, 0xdc21254fdbaf4140, 0xdb77e900db592fb8, 0xdb4b5569db27d3c2, 0xdb231c1bdb224bd7, 0xdb110410db052c02, 0xdaea5be9dab2802d, 0xdab1752ada1f04f3, 0xda04f6a3d9c96973, 0xd9a63314d99977f0, 0xd9204d51d8f53b40, 0xd8e32620d8e21d7a, 0xd8c68f37d8b18c0e, 0xd892b61bd84b0428, 0xd825b1c4d81baa7f, 0xd7fa9466d7f365b1, 0xd7c5ff5ed7bafa62, 0xd7b44bcfd7505d4e, 0xd733e3f1d6f89156, 0xd6ef8a87d6bfdd35, 0xd6a99b9ed69f941b], fw [0xe8ba0e8ee8b23e34, 0xe8a1a93de8254375, 0xe7ea25e4e7c2aa6d, 0xe790c58ce76f382c, 0xe74aed01e732307b, 0xe70faeffe6f1edb8, 0xe6d29819e6c8f2e0, 0xe68d6ae8e6525ad0, 0xe649a625e614a580, 0xe5f6abf3e5f11fd2, 0xe5a54f51e56d1b75, 0xe53aa4a5e5085a20, 0xe4fc0519e4beaf20, 0xe4b63cfbe485d8c5, 0xe4702f2de4591c38, 0xe430a1bee403b540, 0xe3e98d89e3e49845, 0xe3dd726ee3c29a32, 0xe3b73bdae394334d, 0xe35a6165e3444f24, 0xe2d23780e2a3a045, 0xe287cff9e27fcc06, 0xe2749dfae26ae2c7, 0xe240616be231c532, 0xe230ed9ce1ff37a2, 0xe1ee72dce1be02e5, 0xe1390fc4e122d3f7, 0xe1169680e097ef81, 0xe08afd03e06e59d6, 0xe03eafd1e014b1f2, 0xe0063e24dffea015, 0xdfa4d363df19b7f6], fw [0xf44e5b3af3e40c5d, 0xf3d7c7bbf3b19b2d, 0xf37e3e99f3794a16, 0xf33486dbf31c5f3e, 0xf31c45e8f2f3d2f7, 0xf2d7fde1f2638ca8, 0xf25e9ab7f23597c8, 0xf22e5b5af2215ee5, 0xf22106bbf204daa6, 0xf2031c5cf19b2085, 0xf17f2086f0f63ef8, 0xf0da7c87f0cc00b2, 0xf0bd8129f09a94a9, 0xf07f6a99f058af86, 0xf041a908efd17a03, 0xefcd577eef610091, 0xef34359eef0147b3, 0xeef4f883eee25b3b, 0xeedcdd77eeac21bc, 0xee9a2559ee70f434, 0xed9f1bdaed9e5878, 0xed691204ed536441, 0xecfc5d65ecf6638d, 0xeca47500eb8c4d51, 0xeb7b5196eb4b2312, 0xeb0ad2a5eafbfcf9, 0xeadc74a4ea9ac301, 0xea799470ea1b0afd, 0xe99f9691e947cec5, 0xe93cd583e9354789, 0xe9300456e92ae661, 0xe9182e0fe8eaf9f9], fw [0xff487f63ff3cfdbb, 0xff31afb1ff0989d2, 0xfed71ce4fecc146d, 0xfec915c9fec087ee, 0xfeb4144ffe404101, 0xfdf54ee0fdea1514, 0xfde27118fdc6a0cc, 0xfda0be3ffd7d99da, 0xfd551951fd459a27, 0xfd1355d7fcf17894, 0xfce2a583fcb99d0e, 0xfc954e9bfc73286c, 0xfb66c005fb62605c, 0xfb5ee558fb291f5a, 0xfaf1aed2face00ae, 0xfa91f3b9fa7adcdf, 0xfa2ef279f9e94933, 0xf9d359d4f995fe43, 0xf9578dc8f947bf7b, 0xf9444cfaf9136ed3, 0xf8e8d5a8f8bb002c, 0xf8a6b43bf89f4035, 0xf866d8fbf8412914, 0xf8245706f8146b83, 0xf7e312edf7d8120a, 0xf76b3d29f761e0c5, 0xf6ae89baf6a0ace3, 0xf69a6996f68c8f16, 0xf666a495f640fc35, 0xf611f882f5f15100, 0xf57b82f7f573575e, 0xf4b1f7e5f45a740e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff50dce, 0xfff25db7ffec909b, 0xffd78efbffce354d, 0xffab8e3aff4a2025]]
def HTl7 : List ℕ := [fw [0xd9411a30d651337, 0xd3dcb9a0d21087b, 0xce4e8ae0cddc38b, 0xc55718d0bd6685b, 0xb90ac8c0b6b4377, 0xb5acab30a6c02a3, 0xa6a5c9b0a471248, 0xa45621d0a38206e, 0xa1c939a0a0fcd1c, 0x981588b09715bc9, 0x94ff71f09266e15, 0x894ad6c087cf056, 0x7fa336307ea7568, 0x7deb68307abe284, 0x794272b0769e579, 0x755702906d0117d, 0x6c2d739069b6939, 0x663993f063a921c, 0x63178220569b5c7, 0x522aaf504f90ef2, 0x4f3e0c904d54a69, 0x4774418046f01b6, 0x4644b39042a0fd2, 0x40a89c8038d6644, 0x37bf3ea0337582d, 0x2ff113002d9a300, 0x28a7e4702777b9c, 0x2731f68022e259f, 0x1f5ff61013af84d, 0x11d1a6400d235da, 0x935ddd00405173, 0x2f7a4400102dc8], fw [0x1d29732f1d0e6f90, 0x1cf8e6061caa2998, 0x1c66d8991bcf1699, 0x1b7657eb1b6c31bf, 0x1b3aa0dd1b074169, 0x1a72f10b1a3ac602, 0x19f5f13419a13140, 0x19993f1d1964921d, 0x1944a4f819138e38, 0x189ccfc218960a67, 0x17e3df9f17c6abcc, 0x17b6cb06179b638d, 0x1763230517331cb5, 0x172a621016f8b146, 0x16e0b08016cba30c, 0x16c0803f163875db, 0x1636796815fe0a6c, 0x15dedaf115577123, 0x14df701113ba2147, 0x127154a312470822, 0x11c78c951192f7c8, 0x118bed0111422240, 0x112dd7aa10dc0e31, 0x109146271026515e, 0xfae44e10f8949f9, 0xf5a5ba60f3817fc, 0xeeab41c0edd7b7e, 0xed86fd20e9a4ae2, 0xe7a780e0e44a477, 0xe35b4cd0e26cc0a, 0xdecd2be0de0be6f, 0xdbbebc50d9fa408], fw [0x2c7e6a162c6fb10d, 0x2bff62242bee64ff, 0x2ba0f0092b8d0af9, 0x2b8a911a2b31601d, 0x2b2b64232b179f5d, 0x2aee4db72a5b3dbd, 0x2a06523429d7f2e7, 0x2983754a283fd8d2, 0x27ef260f27ed91b7, 0x279b2809275c7f06, 0x272675c7265323f0, 0x2631091b26090d70, 0x25dd495b25cf5011, 0x259ea9cf251841a1, 0x25112f8824653ee8, 0x24517ca3242adc94, 0x240f282c23e22133, 0x23e1670d2339e806, 0x231d875622f4ba9f, 0x22a8b64c228e78ad, 0x22407d7f223f72df, 0x220ee25021cf99d6, 0x21a39019217962ef, 0x2145d6a520dadc05, 0x20d4f2fc20a8869a, 0x2044fdd3203cd8f3, 0x1fc4e5431fa97825, 0x1f4f54ec1efbbba2, 0x1ec9c7e91e4b8515, 0x1ddb49981dd592de, 0x1d949c0b1d682b8c, 0x1d5601bd1d50de3b], fw [0x397eab3339781cc4, 0x391463b138d36cde, 0x38b975ee385dfe48, 0x3837b6d9382ec7e4, 0x37e8fa6b37b7e821, 0x379ea55b3763576e, 0x3722355f370b2c88, 0x36f023f136ed868b, 0x36b31981364bb674, 0x35d7a4e135d251f2, 0x35a38ec2358c08a5, 0x354ab34834dcfe07, 0x34d80ff034d134b3, 0x34b1a7de3499fefa, 0x3485068834525f0b, 0x33e001b033dba095, 0x337817ce3359803d, 0x332a4e5833013f6d, 0x32e5b3b532b6ee7b, 0x32a702d6326fbf18, 0x32655018323dc53b, 0x320f62b3320946ad, 0x31eb0cdb3198e3ae, 0x309641f63058fbc1, 0x2fcdee932f475bed, 0x2f43808b2f2490f8, 0x2eca8c272ea2251c, 0x2e3078bd2df608f7, 0x2df38b6e2ddc815e, 0x2d8187522d4e92d9, 0x2d4719b62c87b1d3, 0x2c859a992c847492], fw [0x46c961ed46c0301b, 0x464af5fe46467c9d, 0x463fabc64631411a, 0x45c6b1ba4599e810, 0x4599896445986a13, 0x457d6fd144ea0b0e, 0x44dbde33447569e9, 0x441026a343ada78e, 0x43a3918f438906df, 0x43807b01437ea9a5, 0x437090fa43648341, 0x435462f0433da868, 0x43157fc942a8eab5, 0x429ef817429d9eb4, 0x4275ea20423362b2, 0x41fbf53941f63e7f, 0x41e9ed0741b547ac, 0x41a49f1b416bac90, 0x411991a74096ab99, 0x408f35514087843a, 0x407a33b13fe4c5c5, 0x3f8cdd603f327c1f, 0x3f266d883ebdab15, 0x3e023c593db9eabe, 0x3d8e57b83d77eeb7, 0x3d3439d93d07e8ed, 0x3c8559a23c4b52f7, 0x3c3037253c2bb641, 0x3b6438d93b4b6051, 0x3b4735903b1d8195, 0x3afa9d5f3ad2d9c2, 0x3a9d9d423a0b1767], fw [0x54e4268154c40a75, 0x547590fa544caba2, 0x540156b353ba9e35, 0x53b37e8c53982471, 0x53905e845322dc35, 0x52bff75b527ece9d, 0x523f02ff518c86f1, 0x517cfaf4512745a0, 0x50f51e1550ed04b9, 0x50a0345d506753d4, 0x4ff078b14f77623c, 0x4f5578804eb4a07f, 0x4e30f3fe4de5d3a9, 0x4dbcf2814d8aae8e, 0x4d7d5a594d7c960e, 0x4d76d3154d6b830e, 0x4d5aa72c4d475198, 0x4cc3e50d4cab36bf, 0x4c8ef3ca4c85c01d, 0x4c7e71bf4c608473, 0x4bf85ab84b995634, 0x4b83cae54b7e592d, 0x4b7932034ae41c77, 0x4a691a194a40e6c8, 0x4a3bd21c4a0e66ee, 0x49f0921f49abbdbb, 0x499e933a49891543, 0x4978ee4848ecb528, 0x489d7c74485777de, 0x48120b2747f08a62, 0x47c46b6c479a6045, 0x4715664046dd0f95], fw [0x609020ec604ff463, 0x602bf2ba5fbb0f11, 0x5fa4eb4e5f939e6e, 0x5f85c5615f6a8743, 0x5f3e6a4c5f347f75, 0x5efc9f5d5de1d7b7, 0x5d7e1e9a5d5e270c, 0x5d2f7aa35cd08dad, 0x5cacf14f5c6c91c7, 0x5c6380325c36fa50, 0x5bbee57f5b4f480c, 0x5b0ea1d05af9e4cb, 0x5a653e5b5a524dd4, 0x5a3dd88459fc7be8, 0x59e7705859e3e069, 0x598f6947591a0a40, 0x58ddb3da58d2537f, 0x58cd145c58b6bf8a, 0x5891cd71587c99aa, 0x57e76b2257e16c17, 0x571ade9e570635f9, 0x57033e6c56ffb464, 0x56c7b6fd56c7ae77, 0x56817fa2565e70dc, 0x564e626e56057530, 0x56050d8a55c649b7, 0x55b78163559e8d7e, 0x557c57c9556ce5fe, 0x555fe3f75549e83a, 0x55456c4b5529587a, 0x551e91f0551061a7, 0x54e861a754e65f73], fw [0x6e6455c46e619269, 0x6e4b8c716e43e98d, 0x6e3f46036e213d34, 0x6e197e646d50e597, 0x6cdb100e6c90dbb0, 0x6c78237f6c2c207f, 0x6c056d7a6bef9df6, 0x6be78d0d6b42987c, 0x6b3179a56b045c77, 0x6ad0c4326ab6330f, 0x6a9db24b6a73270e, 0x6a6f97e36a620590, 0x6a2cae9669fac872, 0x69ce82e169a1c9f1, 0x69918ad76974f109, 0x691ee1c3685463ad, 0x682cd87e67ed85d2, 0x67c490f0678499d9, 0x6770cd73673cc1db, 0x6721b42f6706b1b8, 0x66b7bc2166762699, 0x6669aa816631e1b5, 0x659f7c7c657fb79b, 0x65721fab64d5529d, 0x647778d1639ce372, 0x639648b1635d78d7, 0x634719296326a3b3, 0x627c9093626fb9f8, 0x62062dc861f555b0, 0x61e87b5661989a58, 0x6156baad60e944e0, 0x60ac82a960a0c3c4], fw [0x79d08873799e0bf5, 0x799d55cf793f3d91, 0x790b8bea7904d222, 0x7900c26078fead93, 0x78881625785fde52, 0x78061b8677bd4668, 0x7775cb237762657f, 0x774224f7773f503d, 0x76e859047697a01f, 0x769049197681fbac, 0x767a33247656a94c, 0x7652daba76497383, 0x7644a96376331222, 0x75baf347759c216d, 0x75911ea77528e5da, 0x74cbb45374c0dffe, 0x74bdc0f6745dce9f, 0x742e3f007429e968, 0x73c31a1c73980ddd, 0x738a9ded73583dee, 0x7321f21272c9e848, 0x72c61dc5728ff713, 0x725b4c5e7232520b, 0x71fc50cd71f793f3, 0x71d59b7971c05075, 0x718d334170d128f0, 0x70a66bbe70a3831c, 0x709076f87086aa4e, 0x705d62c3702f4241, 0x7022f7546ff4d8c3, 0x6f8837596f6c8d9c, 0x6f078a956e8af52c], fw [0x88f430ce88ebcdb6, 0x8894af988816c284, 0x87d3eb2e86dc88d5, 0x86d82a6386cb27d8, 0x86cace09867ca4af, 0x8667247f864764e4, 0x85baccd485b1f7e1, 0x859b4291851cc753, 0x84d3f1ff84ae6cc8, 0x84a8c75b84608fdd, 0x843d144284134ef9, 0x84080b3083dbbab2, 0x83d985b98309c8d1, 0x82f3aebf82defcb2, 0x82ba67288277af06, 0x82333c10820925a1, 0x8205e9c581fb9bde, 0x81f907e58194ac64, 0x818f06ca815c0635, 0x811625da8101e613, 0x8074c6768057a5f1, 0x8032d9458004bbbc, 0x7fab3d7a7f7cc7ae, 0x7f6cdced7f63a483, 0x7f599d3e7f1a906c, 0x7ec89a4e7e9c49aa, 0x7e72f9757e285173, 0x7d630f3d7cc5aa9f, 0x7c6f3dc17c51aecb, 0x7be7250a7bad9fce, 0x7b6ac38d7af9dfe4, 0x7aa22b437a7b106b], fw [0x970ed4ad97007789, 0x9639fbf89625ad98, 0x95fcefb995bc5bec, 0x95876072950ee233, 0x9506c01494f6acb0, 0x94f1d49194eb299f, 0x94ac65cc94911bfd, 0x948cc6d0938abfec, 0x9364943293394b28, 0x923088f791a61370, 0x91884456916dba4c, 0x9105d1d190f7f3f2, 0x90e6303190c4e09e, 0x90b89c5390289a24, 0x9020d9f89019391f, 0x90045b198f916ac9, 0x8f2fc6da8f141e9c, 0x8f01eaef8edb185e, 0x8e93d2af8e352000, 0x8e1447bb8dd5453e, 0x8d73b51f8d33e48c, 0x8cb77a398c789764, 0x8c72578c8c393db2, 0x8c37ec1d8c1c6939, 0x8c17d0118c0ff9c3, 0x8c0c56cc8ba1de49, 0x8b6910178affd27c, 0x8ad947968a985424, 0x8a69e6fa8a4f1561, 0x89c9b28589bdbec5, 0x898f567289835933, 0x897e542a8933bde2], fw [0xa3dd8670a3bc0f7e, 0xa35d94e6a35a19e2, 0xa32ab067a316f38f, 0xa302f409a3018c36, 0xa2e32369a2aa078f, 0xa293a516a262ee0c, 0xa21d363fa2019b44, 0xa1c6ecaaa1afe78b, 0xa1814563a119851f, 0xa1109731a1094168, 0xa10172ada0a55adc, 0xa089bb70a0869e89, 0xa0808b14a0498c6f, 0x9fbe22d69fa4cbba, 0x9ebea4789e7e2682, 0x9e650fb09e050e70, 0x9dac184f9d9b8a17, 0x9d71db9f9d3a6cb1, 0x9d1579d79cda7142, 0x9ccdd79d9cbe7143, 0x9cb10d469c9ad708, 0x9c53bcec9bb839a2, 0x9bb773f59b676784, 0x9b5916129b499c47, 0x9a8de0069a6a1f24, 0x9a5a38a79a47cb3a, 0x99b1ca48999c8d76, 0x99970bbd9942cd65, 0x9919a97598b0d266, 0x98186f4698047b72, 0x97e87ac997e3c5bd, 0x97c3cfef971b93eb], fw [0xb1669bf0b0fa02c9, 0xb0ee2b71b055b1a5, 0xb029fa72b01dc746, 0xb00fa81caf79ce77, 0xaf49da80af438ce3, 0xaf35cc1caecfed50, 0xaebf204bae8a929b, 0xadf02d2dade09f31, 0xadd54676adc0e31c, 0xada633c2ada18bf9, 0xad9d391fad3987ce, 0xacfb6adbacf8ebd9, 0xace4e443accfd8b3, 0xac3701acabc3edaf, 0xab5bc058ab16dfb8, 0xaab573a0aa1795ba, 0xa9b01f58a97dfa70, 0xa9362b0da918be27, 0xa90e7757a85b0d1e, 0xa8510dc7a8396f7d, 0xa839269aa824ee8c, 0xa7fb1644a76d6cfe, 0xa7623f9fa6e9bf0e, 0xa61cbdb4a61c477f, 0xa5eea130a5b41869, 0xa5afb26ba5a8b7cd, 0xa5a839aca57cb1d6, 0xa55c42aea547cd5e, 0xa51288c2a4b6b658, 0xa496b529a49487bc, 0xa4255741a424701e, 0xa3f78fcda3ddca43], fw [0xc1a29bf3c18a5064, 0xc12d69dcc11e2ba9, 0xc0df23fac09b1381, 0xc0052ee2bfaa988d, 0xbf6a47e8bf6340f1, 0xbf5e9fc2bf4cd673, 0xbee62f76be9c65b9, 0xbe532f1cbe38dcf2, 0xbdf8aa65bda1bedf, 0xbd3e3618bca0e199, 0xbc492b52bbf5131e, 0xbbc97036bbb7fa2f, 0xbb876e59bb567d52, 0xbacd411fbabafcef, 0xba465939b96bc4ad, 0xb95ceb3db94f617a, 0xb9284f9db90bd540, 0xb8f662e5b8e2cc66, 0xb8afcbd1b8a52998, 0xb87d1c52b876deaf, 0xb86685a6b78e959f, 0xb73d3fd6b711ef5f, 0xb6ec379bb6886d1a, 0xb659c57bb5dd16a4, 0xb5c6bf11b52ac578, 0xb4f90791b4f8393d, 0xb4f028bdb47bbe54, 0xb33ac115b3145b15, 0xb2c431f3b2a93631, 0xb2155ea3b1f64885, 0xb1a87fd3b194ecb4, 0xb1761328b1682459], fw [0xced5cf9aceb150e5, 0xce532be8ce38415b, 0xcde80704cd1b3c15, 0xccb8f0ceccb4e3fb, 0xccab5511cc85275d, 0xcc7bb8bfcc515b34, 0xcc3eef3bcb3af8d5, 0xcb1f59c7cb1389fd, 0xcaea069dcae8c8dd, 0xcaa5aec3ca844c59, 0xca4acddaca4051fb, 0xc9f34143c9933631, 0xc992bb70c97e7039, 0xc97cee4fc975f996, 0xc96c6b18c94bf380, 0xc93737eac8f9d90c, 0xc8f89a69c8cc025c, 0xc89dc3a2c883c95f, 0xc84f1cdcc830a45d, 0xc7afcfdfc7a5db50, 0xc77e4087c77acbad, 0xc775d27fc7547602, 0xc706c60ac6370f7d, 0xc556668dc4c6067d, 0xc483f5b0c460f36d, 0xc4055469c3e57128, 0xc3b0827bc399ddf1, 0xc335344fc3233057, 0xc2fc0f50c2ec4f08, 0xc2ea790bc25e9005, 0xc24c0518c1f3f9df, 0xc1efe4e6c1bdac96], fw [0xdd32cab2dce58633, 0xdcb0084adc3dd1be, 0xdc1df4cddbf4998e, 0xdbadc9dddb2818f8, 0xdb27d3c2db110410, 0xdb0ce33cdac4b3fb, 0xdabda91fdab32303, 0xdab15a82da51140b, 0xda3f3227da2d721e, 0xda1e1376da064ea9, 0xd9bc052cd94b7119, 0xd89c69f5d7cf4a9d, 0xd7c4eb51d796ee7b, 0xd788ffacd76bfbe3, 0xd73506b6d6ef8a87, 0xd6c9e1d2d683ac37, 0xd6715509d67031a4, 0xd64fa674d63ea299, 0xd596bec9d5317e28, 0xd4d0d37fd497b8b5, 0xd3c2674cd319c72c, 0xd2ed2417d29d61e3, 0xd24f45a6d22b086e, 0xd1df061cd1b102a9, 0xd1ac8485d10a4b05, 0xd0bcf402d069964b, 0xd0592f37d057ad4d, 0xd052ab12d04326f6, 0xd00c523fcfcb70c9, 0xcfba8f27cfa6f3cf, 0xcf752edccf5e885d, 0xcf0b80c4ced91ac3], fw [0xeb90fbf9eb7d0bc3, 0xeb56c134eb045761, 0xea6820b1ea546392, 0xe9fcfbcde9f67b20, 0xe9db916ee99b401f, 0xe97109c6e959bcb8, 0xe949e812e947cec5, 0xe9418d11e8eba4c5, 0xe8c9d8c4e8b0167d, 0xe8a3fe7ce85a0ce8, 0xe8254375e7f74a8e, 0xe7b941bee6bd0e6d, 0xe65e2a9ae5d2b58a, 0xe5373f42e4ffcf9b, 0xe4b63cfbe47eac82, 0xe468c180e4239e4f, 0xe3c29a32e38ac748, 0xe347e653e32bf43b, 0xe2b99c80e2a3a045, 0xe2a22b93e287cff9, 0xe26efbb4e23a559e, 0xe210cc7ce1e83c5a, 0xe1c93f7ee16b5b56, 0xe1490a21e139b752, 0xe09603a0e047c594, 0xe025bfe7dfea1d9e, 0xdfd94fb2dfaed2ba, 0xdfa926cbdf6cba9e, 0xdf42cfe2df0d70c6, 0xdef4bf27deef76c4, 0xdeef534edeae7ff1, 0xde71ad79de12c9ec], fw [0xf967681df8f81fae, 0xf8a6b43bf890c9a3, 0xf832e996f8076a71, 0xf7e2de34f70897d7, 0xf6c6329ef6a0ace3, 0xf69a6996f688bbbd, 0xf5ef06d2f5d54e26, 0xf5cb8bc4f5b29016, 0xf57e02faf5557c93, 0xf53ed918f4e66611, 0xf4bb8d96f4b1f7e5, 0xf463d297f4524ffb, 0xf44f0989f414a216, 0xf40ba988f3d7c7bb, 0xf3c0e6bcf368f36f, 0xf357a921f337c980, 0xf303bc24f2f3d2f7, 0xf2b4d93af1a70cd3, 0xf19b2085f17f2086, 0xf14d780bf13be7b6, 0xf0912beff05a43fa, 0xf051dbb4f04a2881, 0xefe601bdef9975a1, 0xef6f5829ef400568, 0xef3e1b04ef09c6ee, 0xeee57804eea00f07, 0xee3ffd37edad36e0, 0xed9f1bdaed9a468d, 0xecfc5d65ecbb628b, 0xeca47500ec7e8b14, 0xec514ffeebcf83f0, 0xebcf2714eb9b774e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe3d336ffd78efb, 0xff8c7977ff7790b5, 0xfece9149feac560a, 0xfea60624fe91d29d, 0xfe5fddc8fe4428b3, 0xfe29d2c0fe1e4fef, 0xfde0fc66fd4f9d4f, 0xfd081051fc87daf4, 0xfc4c0efafc24522d, 0xfc1fa227fbb79a1c, 0xfaf1aed2faab8b71, 0xfaaabe93fa6d8a6e, 0xfa633cd7f9eb53a3]]
def HTl8 : List ℕ := [fw [0xe1490a21df6cba9e, 0xda3f3227d796ee7b, 0xcd1b3c15cb1f59c7, 0xc97e7039c883c95f, 0xc77acbadc0df23fa, 0xb6ec379bb52ac578, 0xb47bbe54b3145b15, 0xb2a93631b1761328, 0xac3701acaa1795ba, 0xa85b0d1ea55c42ae, 0xa35d94e69b499c47, 0x94eb299f91a61370, 0x8a69e6fa81fb9bde, 0x818f06ca815c0635, 0x7e72f97576497383, 0x73c31a1c70d128f0, 0x6a73270e602bf2ba, 0x5fbb0f115c36fa50, 0x5a524dd456817fa2, 0x551e91f054e42681, 0x4f77623c4c85c01d, 0x4a40e6c8485777de, 0x3f266d883ebdab15, 0x3d77eeb734b1a7de, 0x32a702d6323dc53b, 0x2b8a911a283fd8d2, 0x22a8b64c1dd592de, 0x1d949c0b1cf8e606, 0x19993f1d19138e38, 0x155771230e44a477, 0x9266e1507deb683, 0x769e579063a921c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc87daf4fc24522d, 0xecbb628be2a22b93, 0xe210cc7ce1c93f7e]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 1
  | 5 => 6
  | 6 => 26
  | 7 => 19
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x4deb325
  | 4 => 0x26e6ef7
  | 5 => fw [0xdb73af44b23de58e, 0x80c6600b54269c08, 0x307252b402088803]
  | 6 => fw [0xff4a2025f45a740e, 0xe8eaf9f9df19b7f6, 0xd69f941bcc00662b, 0xc26ddbddb93e078c, 0xaf111d9ea46af02b, 0x9b1775a09259345a, 0x86be90537be7250a, 0x7206b23967d35da0, 0x5e4567ce540156b3, 0x48b2b97f3f567993, 0x33ea41bf28bb6fff, 0x1efe54b813766706, 0x9d6e89f0016c71e]
  | 7 => fw [0xf9eb53a3, 0xeb9b774ede12c9ec, 0xced91ac3c1bdac96, 0xb1682459a3ddca43, 0x971b93eb8933bde2, 0x7a7b106b6e8af52c, 0x60a0c3c454e65f73, 0x46dd0f953a0b1767, 0x2c8474921d50de3b, 0xd9fa40800102dc8]
  | 8 => 0xe1c93f7e063a921c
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
def PTl3 : List ℕ := [fw [0x9234001134000022, 0x12002c3010003212]]
def PTl4 : List ℕ := [fw [0x2235000, 0x4232300472340019, 0x330003d234000b21, 0x300ac320002d3130, 0xfa350000d352006, 0x8204013220300da2, 0x500483020154341, 0x26341006b20200, 0xb1b43009e3400025, 0x214009e35000c524, 0x8335100873300, 0x1220008b330010, 0x93520093341004a3, 0x4300b160200f2340, 0xdc241000122500, 0x61350004b33200f3, 0x23100b1730013d21, 0xb163200a32130, 0x173120155350005, 0xc203000b302006b3, 0x130069224014a205]]
def PTl5 : List ℕ := [fw [0x5a22402b631402, 0xca35003a22150034, 0x21301d5203043c21, 0x600d822106422400, 0x223610206352008, 0x7361024920401033, 0x5000022210216321, 0x28923400d600001, 0xa23002712340604, 0x2400201732005573, 0x32135102ce3300, 0x268213026b362002, 0x5210039d25002c36, 0x13002522303cf225, 0x4f351023435202, 0x1232502d832103f0, 0x2050201634009423, 0x1033833100832130, 0x3413060318332002, 0x234103e732100d82, 0x3000b2100143240, 0x48120301d331404, 0xa6b50010535001d5, 0x21401b932503af20, 0x5055c24003b93120, 0x2d033101c6350041, 0x1213010332106292, 0x501a73240308b31], fw [0x38731400ac32001, 0xce31502632210040, 0x2500106330024320, 0x4037632100a83310, 0x11b20600c024103c, 0xf221051521600542, 0x3100ea3520359314, 0x1c3304034130403, 0xc72010308b010304, 0xb24055120400aa24, 0x55b2304cc3600, 0x10534005e8301034, 0x1350017b330005e3, 0x430304a31012a223, 0xa2360030464504, 0xb621500d6b140048, 0x331003731304b422, 0x5006031200773210, 0xea362030a224031, 0xe221048b214000a2, 0x4000973420214214, 0x156350057921202, 0x763500067360024c, 0x342005e360014a36, 0x102a3214049e6400, 0xfe210029c214008, 0x3302000621505852, 0x1200722500304640], fw [0x49e641008d33200, 0xc2350229221059d, 0x2400002225057622, 0x2b232049a3140, 0x4a6b41034133002b, 0x4351004632102623, 0x61049e223040bb41, 0x493224044e21501, 0x23202011d25101e3, 0x3600191321011a25, 0x1004f30101b93320, 0x17221011025000d, 0x6b04016b35300fc2, 0x51038d2510153331, 0x303313040ba2104, 0x2421504b220601a7, 0x2140055a43018535, 0xb125200af3610, 0x3822500177325010, 0x53210055b0103062, 0x2103523530203351, 0x8f24201c220405, 0xf233201e52150085, 0x241022d20300fe21, 0x4014b304013ca410, 0x18536003ac214042, 0x421403b722400cb3, 0x3102ce30503ac234], fw [0x2c3712013321405, 0x5635301693300129, 0x22500fb230054034, 0x200e3b2101a63410, 0x3d335102c371505d, 0x23500157330017f2, 0x40103304033a206, 0x60302010221601, 0x12320199205049e, 0x621022f25105f025, 0x19025200252130, 0x1862520506353008, 0x53020201b5202f92, 0x30559205021e360, 0x24220200c423201, 0xbe21600ab22501a7, 0x21602beb03009f23, 0x6016724001622500, 0x1d625200ac310008, 0x92250132326007a2, 0x3600792250286340, 0x27b361021131305, 0x22500328350028f, 0x204003730301f532, 0x303bc20300352210, 0x341321040b730001, 0x2360039922102482, 0x4024c3310102213], fw [0x23a20500c324500, 0xc3362009f3140018, 0x350003d205033b60, 0x5013cb21012f2230, 0xb22340096315006, 0xf221026b20402c3b, 0x4009b220010e221, 0x20e20502c124000, 0x5574001d52130080, 0x3240117212007731, 0x502be71501f82040, 0x5423001f620401e, 0xe2050059315003a2, 0x4000743520045250, 0x1c2221003024000, 0x4733203ad2210577, 0x3140038314003333, 0x2002932401732410, 0x2731404cf360046, 0xc351058373003b73, 0x6000192230019350, 0x3efb14000422003, 0x232300201a50005c, 0x220038a360016520, 0x403ef63001602060, 0x37e36002c9340060, 0x723000e432105377, 0x3001513210505230], fw [0x1, 0x6b20201ab22301e9, 0x3210177314006a23, 0x1030f204016d3120, 0x3b32400164315046, 0xd25000e935302732, 0x1201c2205033f351, 0xd5343002b23103, 0xbb20200cc3500249, 0x2210165362041b25, 0x30243003d2040, 0x12d20201c3231053, 0x5330051d20603972, 0x52033ba030006213, 0x61e330010b32501, 0xa314028420200a2, 0x305014a33200ff32, 0x400b536100e3b530, 0x1123500559204011, 0x221400ee31400d66, 0x42003d20604b4221, 0xd6b53026835001, 0x5724100fb35200d6, 0x710033bb20026420, 0x400f021400557310, 0xca3240070220004, 0x234100ab240004b3, 0x202a3312004f316]]
def PTl6 : List ℕ := [fw [0x4a613029121401, 0x3a716037d22101b4, 0x205009e62500ac20, 0x703d772400c0a620, 0xa83500420305000, 0x4a25016021400e23, 0x4200e1321013fb64, 0x29231014531200, 0x32010021000013a, 0xb5300cb24101af24, 0x1026e20600562300, 0xd23410138335047, 0xf35000c22420165b, 0x3012eb640049340, 0x9b243025720600, 0x532060086252038e, 0x3400063a02001100, 0x1a3613010f2130, 0x13b20400ba24203c, 0x4260019f32100ed2, 0x2028e3060080252, 0xe00003c930401, 0x8c32100143040143, 0xa15036a500013a71, 0x5018b33203792400, 0x13fa260319a53026, 0x7203008536000040, 0xaf2300006243], fw [0xd5312016f62504, 0x1f6200063a060171, 0xb6403d4350032b35, 0x16fb13029f3300, 0x46f20503fb362001, 0x162302fa25000612, 0x3003ec204004a713, 0xf720503dd34000, 0xf825001512200054, 0x231033b204013ab0, 0x40171a0300976210, 0x323612015933102b, 0x2030178214036f3, 0x303d22240143615, 0x4a000009162501, 0x553430163b64044b, 0x2300178234042c36, 0x230320008e2040, 0x13a7130143215016, 0x2316005db4103d22, 0x2500ca23101b2313, 0x16576002b530502, 0x3b30502a322100c1, 0x615015731403d7b6, 0x1023522002982360, 0x240307040f340007, 0x9606036322100320, 0x169214004c330], fw [0x47f37001e5b6001, 0xb6312000eb25014f, 0x730004ab0101af24, 0x365b6001087120, 0x7f00001b332501f, 0xe221018933000873, 0x6001af3250004625, 0x49321002032003, 0x9835001be23401a4, 0xb530143730005c32, 0x101a3b53038b3400, 0x4243600186206020, 0x9221000122100c06, 0x15036b2040037205, 0x14370011d25100, 0x6e304019363200e9, 0x3300193b51023c30, 0x30385250047f3040, 0x4583700063000009, 0xd3300185b43005f0, 0x17b625005d000, 0x19031403f520503, 0xf930200a974001f1, 0x606017bb4101a4a2, 0x502bf22500453150, 0x6f7060091630017, 0x16510365a4300522, 0x120203240045ea03], fw [0x441224013fa2101, 0xb337003222360011, 0x63102a720403b925, 0x496230000e6310, 0x3274100b734001f, 0x1a010077250031c2, 0x4000021002e2360, 0x484230010870501, 0x3b23002b331201b1, 0x31201d43240032b6, 0x301b523102153120, 0x1a361502b2304012, 0x1360000422102e92, 0x501e1221009e000, 0x17e20500a730504, 0x1aa4000453700139, 0x21201a3b04035736, 0x32371604432500, 0x3c72050032a32002, 0x2b140021b6300970, 0x59304008f321, 0x2346210365a6102, 0x1531302326130091, 0x1352024573, 0x3b21503712500, 0xc17100080220031, 0x63050011b6403c83, 0x40011035202f1225], fw [0x3f7a5303c135002, 0x1c315013f2210276, 0x20400ac205025225, 0x4a6160234b600, 0x3d025001be306023, 0x2740016e34200be3, 0x1500fe320009e623, 0x5fb2401cf34300, 0x5db630261215017e, 0x207012c203001432, 0x100022210125a400, 0xd2315022c313024, 0xd6060475b6301142, 0x304223500249205, 0x29632102e034003, 0x2360601f1b1403bd, 0x3300266206009321, 0x1d30202a43150, 0x1e46420010201016, 0xfa4001e5b5303832, 0x5032b22601e4b51, 0x44e240048c23001, 0x23321048f3300418, 0x6500014360020221, 0x30156204004ab240, 0x108626036ae0201c, 0xd203036ae0401e33, 0x35044b2050063b13], fw [0x97730007662600, 0x9eb64017e20601a3, 0x616026a213000931, 0x3c7a05036af040, 0x2f3600111000038, 0x62410070221006f6, 0x3103a32400262213, 0x122621004936003, 0x1337002262320091, 0xb6402df340009ea4, 0x1010800000fa3320, 0x2623300011b6300a, 0x7370010d33100f43, 0x42008ab63000eb23, 0x1fb350023e30400, 0x5d6250006225032a, 0x30401b33400236b5, 0x4023264602316510, 0x1e4a21000222400b, 0x2030232b5300723, 0x30023b3150238315, 0x26b340018620400, 0x97b2001ca341013a, 0x6150360236040334, 0x35c2260243a250, 0x108b02005f60600e, 0x40000470304006fb, 0x2400c42040085304], fw [0x455204027f32500, 0x9e63501c3221006a, 0x20403d320300d237, 0x10447a50008e3010, 0x4ab210269636031, 0x335000ac213031b2, 0x40023240036af02, 0x254b61042360500, 0x983130356b600087, 0x31203c9305024c22, 0x7008a625027f2140, 0x42e2500043312005, 0x2020259250012d2, 0x210469340007f606, 0xb8210015d34000, 0x2923000583500185, 0xa020008340011c30, 0x4019422601313620, 0x175221007f636002, 0xf3400254b42008c3, 0x1203a8304024d636, 0x273214018d22702, 0xfa20400e133000ad, 0x35000333510076a0, 0x3014c20300853070, 0x24db510245a62017, 0xe20401c234000796, 0x160185a0302a5216], fw [0xfbb6200a434002, 0x133520232a2102e4, 0x6200063a040243a2, 0x10079b2102c12140, 0xd13130108b04029, 0xd230006e36000a73, 0x2102df3500033301, 0x8e205006fb2301, 0x25a600294b5000a1, 0x20300e4b63036ae5, 0x4026620500723400, 0x1af2600163a0602f, 0x82040288a6300be3, 0x130087330001b241, 0x13b25000b9a4000, 0x753310164000012e, 0xb20014d331019834, 0x5db6201153430, 0xf63700245b42027, 0x734000a734001d53, 0x21040f3120015204, 0x284b64014fb6002, 0x81b6401823040091, 0xb5100a9625004f20, 0x400d622104243300, 0x164a0301b731201d, 0xf2500163612036af, 0x1503573070008330], fw [0x125b1302f035004, 0x1723002e235000f6, 0x36000a9b620122b6, 0x300d233200c1b500, 0x36a104027e341001, 0x1a23036a10001f42, 0x250024210000ea63, 0x2662070288b5300, 0x21715013821200ff, 0x312009eb63028f20, 0x5008b34001823120, 0x11174000ba252003, 0xa3500099b12007e3, 0x2100e3312005f601, 0x43d3500032a6101, 0x11b6302c5b140398, 0x3600010221002922, 0x1005022101213040, 0x36ae35034036003f, 0x6a05005125000d23, 0x610108b140340340, 0x97735008ab6204, 0x1d23003ca32000cb, 0x2100049370022b23, 0x9173101153210, 0x32b60008332101b, 0xf2040382b04007fb, 0x2300913310069301], fw [0x2f350012e63100, 0x4aa0104832500294, 0x760041a606036a40, 0x2021d321044e2500, 0x5da61012262500d, 0xb3430474207036a5, 0x300117500026350, 0x14fb64030f31502, 0x6c20400d33310011, 0xb62035f205003124, 0x37820401b82210, 0x1d4314012130700c, 0x1b230037204026f3, 0x25017b60500b5361, 0xbb331001d22101, 0x6371403c030402f9, 0x221029f350047320, 0x7011162502653050, 0x29a340013ab2400c, 0x72402f2312013a6, 0x1001972400063751, 0x1a3101038321302, 0xe16410032b020001, 0x2010464b60036af0, 0x3009773102e1b530, 0x2032500021612036, 0x5730036a50400917, 0x3501b0203018f360], fw [0x193b63010831203, 0x92205001f2210163, 0x632009634001cf32, 0x1002d35000b02210, 0x43d36002ea30603f, 0xfb040033332018d2, 0x200063a5202d2341, 0x17bb62032964204, 0x832300111615005d, 0xa420077207019022, 0x10329b1300663430, 0x2c5b60013a613037, 0xe2040097b6201403, 0x20018c3400385221, 0xe2362003b21403, 0x19b600091b62036b, 0x205016fb62006122, 0x100d2301013fa240, 0x38120601a3714027, 0xa204038c25001942, 0x2502dd60300dd230, 0xc0725004aa2100, 0x23210024034001d5, 0x33003bf350033736, 0xfd203036a1020, 0x13fa500148350016, 0x4b6401c4312009a2, 0x1303f6a03028f207], fw [0x1d437102e760601, 0x483400099a42003b, 0x2170050204012eb2, 0x3015d36000393400, 0x455206037821300b, 0x7330008b32003633, 0x140122b62020d360, 0x163a04011e34302, 0xa330036131402e8, 0x250008aa42011a24, 0x1732100143b500, 0x29475000cf251002, 0x920200c0b61003c3, 0x3201c43030220221, 0x1c203006e30702, 0x8f204028a2020388, 0x3400364204031336, 0x14837003983700, 0x277370028f206008, 0x8221009a206007fa, 0x130299204010d362, 0xc5231036ae3401, 0x11b620236b6001a3, 0xb24017821501af21, 0x201e726000433500, 0x76a42023c312026, 0xe2210165360023fa, 0x40003c341006fa53], fw [0x63b160281a3100, 0x22300111b61036a, 0xb0300c0b6000c1a4, 0x3010d25103d13600, 0x1e4b640073221000, 0x4b30009eb6201723, 0x32040e204034b206, 0x372207007132100, 0xcb2320231b040073, 0x23000d421200ba31, 0x2036e20401657150, 0x386325003a33001e, 0x4a4100c071300812, 0x40014236014fb62, 0x1c0350005720700, 0x753050120243044f, 0x350036e20301a230, 0x10009235003b2100, 0x155321006532001a, 0x36060276207012c2, 0x1200a634003da221, 0x143b23007232100, 0x7133000f62520155, 0x341048d230030220, 0x60004225024da400, 0x532070383214036, 0xab42009ea23019d2, 0x5004aa4100ab312], fw [0x3c7642004122101, 0xd4332004e35003c7, 0xb6300a831200a636, 0x1f163602653210, 0x2b86030144340003, 0xb23201a035100562, 0x32012b3430381205, 0x2ba330045c24000, 0x1b240018a2050123, 0x3430010250008023, 0x4935000e4a420, 0x417250029f306016, 0x2230018134300f63, 0x23043d30403fc240, 0x4b214001b30101, 0xd4361019f323044f, 0x3400266204010423, 0x3c425000192400, 0x4c350001f22300b, 0xe32700ed3230032b, 0x62037f2040254b60, 0x6e350009960601, 0x5223100b531701b3, 0x31202bd30302caa0, 0x3016c3620165b600, 0x2ec370038275000f, 0xba40040e2060108b, 0x12036ae050422304], fw [0x23d2140032b0103, 0x812070250b25024f, 0xb640106101026f37, 0x54240040e2050, 0x2dda030141206023, 0xf64000e7342038b3, 0x5027620501aa212, 0x193b60013332303, 0x76206040736001ea, 0x2400063741017a24, 0x3037e20703433070, 0xc52300175243016, 0x9204026235000732, 0x3203e832400e4640, 0x2c3213001e20400, 0x4a716019622103d7, 0x605006d225003720, 0x600ec214023fb630, 0x1330021d35201f, 0xb34003c1320015d3, 0x70034b2040158231, 0x41724003f764000, 0x6123601332030390, 0x3060164621000932, 0x10301a0204583300, 0x18a20401c230501a, 0x7205009222401103, 0x200e23270281a51], fw [0x1cb20300ec21701, 0x1f301009eb6102ec, 0x30503df325029a37, 0x25063102773050, 0x24f63200b422003f, 0xf750001435003832, 0x4014fa520012303, 0x294360026030401, 0xa123202d431600c7, 0x221004ab41016f60, 0x5007025002403050, 0x612600128204014, 0x3a43009830301282, 0x300474204012a330, 0x19a240024563501, 0x9f25102e92040145, 0x30200e7313002171, 0x401b735201972310, 0x4621023d210019, 0x2520403315002f3, 0x7003feb6300c7330, 0xc620701b235204, 0x5033004253600281, 0xb21040f350001f20, 0x5012ea5300f43520, 0x8c3300027212041, 0xfa2000b5351010d3, 0x2701443700108706], fw [0x3f8342028864101, 0x43616016c3270013, 0x3300111a1203ee35, 0x20455207004f2210, 0x10d352013f62100d, 0x623000e475103fc2, 0x3001042240104221, 0x24fb2102ea35002, 0xb334001e02030382, 0x614027f205018332, 0x1012d23003a92430, 0x10f220023534100c, 0x622500f422102163, 0x13039f231024d640, 0x20f31200db32600, 0x32b510474205002d, 0x330006933201f932, 0xec21001103430, 0x1c634001e463002d, 0xc3400294b1402cf2, 0x5001ba2430357340, 0x21d341028db6301, 0xfd3420279350041f, 0x22001072210097b6, 0x2a637100da2060, 0x1f834203da250024, 0x5b5203e432403313, 0x501af26103e3312], fw [0x3c423000cb25102, 0xd520502437160265, 0x360020923103ff61, 0x40063a03009f2300, 0x2d1204025d352019, 0x7230025224001942, 0x240250b23024fb63, 0x2a6361020326000, 0xa83400165b050239, 0x204018d22502cdb6, 0x30403305009d3210, 0x29f3700062350022, 0xf330023522502cab, 0x64012d2240248312, 0x279370029a36000, 0x17321000c23002a3, 0x2050288b13023920, 0x5047420603d13500, 0x245b630323a02020, 0xd32002943500475a, 0x301da24001f6240, 0x37e20500e023501, 0x1a22100df2150473, 0x2040294636048560, 0x6003a340009eb210, 0x24371501fb33001d, 0x9321007320602462, 0x300476b600004a21], fw [0x23214011c20200, 0x4b64020a3500008, 0x314012825001e320, 0x201ca31703ac3040, 0x16c35203c760501a, 0x4626037e2060329b, 0x60020f3020275250, 0xaa20303d7a0100, 0x11b50027f2060001, 0x3140020321001521, 0x4028e32101483600, 0x11223043d33001c, 0x13500164a0402cd6, 0x2500a9b0302ea304, 0x1e205001135002, 0xca6350117206029b, 0x25000a7330031334, 0x4a71502a63320, 0x58221019025001b, 0xa202012b32003f23, 0x52005f20102e7b24, 0xad304005720400, 0x3b216024f640016e, 0x31302e4b6200ab21, 0x10f20300392430, 0x2cf230003523102e, 0x1b64027934001492, 0x500b4340011f324], fw [0x53204015d35000, 0x32b4202293010133, 0x2120381204043520, 0x7004d2140245b510, 0x88205001e207015, 0xc205003133200062, 0x2302002400021635, 0x37207039220400, 0x5d63000572210206, 0xa4201e7240001925, 0x2e4b5101403500, 0xa6307047f306000, 0x2223041d2500021b, 0x42007723001be304, 0x162250025526102, 0xb53210207321017d, 0x3040243b3000dd23, 0x1001164100743210, 0x2ea370018f340045, 0x1204000e65100572, 0x5007726002f8314, 0x203212029e33000, 0xa736000e12500017, 0x31500a4350014435, 0x13a10100143140, 0x2e46350319b24047, 0x820502b120400b33, 0x40010225003ab350], fw [0x65321001e20603, 0x4d3400076a050382, 0x730002e36002ba35, 0x244330023f2400, 0x1193040091640012, 0x2b32030b241007a3, 0x1203d320403c4204, 0x1ca361031733201, 0x3e320002173003d1, 0x37001ee240037d20, 0x4018420502ec3600, 0x18120402cdb62013, 0xa612036ae0301072, 0x50326305004a646, 0x56315012132103, 0x23b0402c8b12013a, 0x614039035000b9b6, 0x20f327004ab530, 0x27f20401e3262015, 0xf206016732100572, 0x6016e2050317371, 0x1b3305016c20603, 0x8b360017ba300128, 0x20700c9321009835, 0x1c22103196310, 0x326350224321021, 0x3302010d33002f03, 0x40024624002ae330], fw [0x357305034734004, 0x7320502c22500222, 0x32000323410245b6, 0x2c7232000e7100, 0x7fb54038c23000c, 0x622102eb21404293, 0x40274330006a206, 0x1fa230010d32000, 0x3125001ba2060213, 0x34300b7350027f20, 0x70079b530076b530, 0x1024002a4332006, 0xf641005622101b63, 0x2003693500249204, 0xfa30202e7a5001, 0x4f64103e73400277, 0x3600043330036af0, 0x5008535002b63600, 0x32a520361304019, 0x4231007fa0401de3, 0x30000933000a6305, 0x4ab04005f64600, 0x81214024fa530063, 0xb63005d635007430, 0x400c620400772040, 0x5fb5301a420402e, 0x4b6300b221001013, 0x30033d2040032730], fw [0x245a61040336002, 0xddb6200022200092, 0x213035f20402e825, 0x203c0350002c2310, 0x1e6205009321600f, 0xf305015124001e32, 0x702be23203b0b24, 0x24fa61008e20700, 0x55362037820300ef, 0x31202403600091a6, 0x100bf31300513120, 0xe4630000a100016, 0x4a0200ec215013a6, 0x16035a33201b0250, 0x16d21302da25000, 0x963300099b530134, 0x34002e1b60009164, 0x502e237000e13230, 0x5c3030017320020, 0xf362039030402c03, 0x3202436260160204, 0xc2202011930602, 0xfe203008a635020d, 0x34000aa21300c620, 0x5042633003d13400, 0x32b4102b8b6200b, 0x8240024d24000ef3, 0x50319b2300f2204], fw [0x21a6102ad30500, 0x8c32001a371302f3, 0x2120053221008736, 0x2002f330000c2040, 0x1042200012305016, 0x57400091b3102a82, 0x5003272210062330, 0x32225002c8a4200, 0x4a61500d631401aa, 0x20200d2325028a26, 0x200b424303ff7300, 0x702300261217010, 0x534003b3231011c2, 0x12014f6210376221, 0x3b0636027120402, 0xec340006125000c0, 0x605001730500c161, 0x6013223200b96310, 0x9174201cd212008, 0x221006e330026c2, 0x500b9b520128260, 0x1fc221013fb3001, 0xdc34003a13320090, 0x24000c6206000eb0, 0x4039037001b82600, 0x25221004a101014, 0x8321003331404732, 0x600116210240321], fw [0x377340037820502, 0xce340039a25000b5, 0x341025c236039830, 0x4045520503f12310, 0x97a6300c7250012, 0x135000d13230418b, 0x2502e23400144360, 0xf72210091a6302, 0xa34002793600253, 0x23600dc22100fbb6, 0x6372102697210, 0xfd2120119234027, 0x6206003c30100fb6, 0x2101b33600104315, 0x532050250a0300, 0xfbb53027e3610212, 0x22000e020600c936, 0xc524001d32320, 0x4186300045210013, 0x4350007230500372, 0x2101a460602b0212, 0x3d7615003260502, 0x86203030a3030131, 0x313014a210007533, 0x18934003523600, 0x76b1203cd370045, 0xf3400435205007c2, 0x5009a203011a250], fw [0x395340045ab40011, 0x93250112b5200c17, 0x300133214013e321]]
def PTl7 : List ℕ := [fw [0x1da20000a10000, 0x1e10200077400029, 0xa06002fa70001565, 0x7001e400000bf060, 0x1e4020015b14001, 0x4626003673000172, 0x23001ab60001e503, 0x291000019a6000, 0x22a700014b140010, 0xa100001404003270, 0x300347030043b720, 0x246030001f04000, 0xa621003ea5000002, 0x100162210045603, 0xdf41000f70700, 0x1ef3000000000023, 0x721000d403001c70, 0x6001e50100296070, 0x19b30002ab60001, 0x2e15003d1000022b, 0x700042204000df12, 0x1ab70002920700, 0x4105001e5040011, 0x6030040a300012e3, 0x2002fa5000181020, 0x13646001e104001, 0x26360026b300013b, 0x51001ef040014a21], fw [0x243050039e2000, 0x6020014b70001b, 0x6360028604003434, 0x1bb52003b1000, 0x53210035605004, 0x36050012f46001ee, 0x340001e610028717, 0x63040001e6500, 0x12403001a6460038, 0x100000b400003a73, 0x1ab21000b1060, 0x19636000e604001, 0x86360006321000e1, 0x12f620019b51, 0x243030018b5200, 0x1a3210001e620010, 0xb20000d500004160, 0x60010a60000bf020, 0x12f450017646002, 0x7704000bf040023b, 0x420017b510005707, 0x1ef13002810000, 0xaa40002ea700012, 0x10300282050039e0, 0x5001664600136040, 0x11030015a21001, 0x46030032a710030a, 0x30000df400016b53], fw [0x2a400006b2100, 0x26260016604003d, 0x605001fb63000160, 0x50034100001da700, 0x371000006b04000, 0x637001c10000286, 0x210004b630001f25, 0x3a100001462100, 0x1ee04002bb700021, 0x640001db40001422, 0x1003ea70001ee640, 0x6a600017b50000, 0x960400181030003b, 0x74001fb40002fb30, 0x28b41001735000, 0x1ee320030b200002, 0xb740023b700001b6, 0x20002a70001e6350, 0x22603000be02001, 0xd6360045a040000b, 0x25001eb42003d606, 0x1db51000df6300, 0xd1010032a410041, 0x10000113030034b5, 0x38f600017a610, 0x1c6360006a30000, 0x1f210001e3200296, 0x50029606001cb51], fw [0x16a70000563700, 0xab720009b71000c, 0x20300226410008b0, 0x4001ef52000bf050, 0x21a72002fb20002, 0x2b630034706000ab, 0x4000007030021a30, 0x15607000aa2100, 0x216460029a040019, 0x1000005703002710, 0x21b010007b240, 0x1da300001500002, 0x632100176260006b, 0x250038e500012f13, 0x12106001ab3000, 0x2bb30001ef140020, 0x656001db700001f6, 0x10019b7000046150, 0x1f540007a41003, 0xab700020b14003b7, 0x500005b21001e103, 0x28607000772100, 0x181010009721003e, 0x630003ab50000de0, 0x2001c605001ef050, 0x12f030036b60002, 0xeb400003626001f6, 0x470045204001e730], fw [0xb626003560300, 0x10a20002ea400036, 0x1000012a04003bb5, 0xeb72002e6030, 0x4b610032b41001, 0x7a300021b5200416, 0x4000266420041a40, 0x25640002920500, 0x717000cb720024, 0x6570022a40000560, 0x300061000021a610, 0x25b63001f220001, 0xee300024b64001c2, 0x40000de60000a636, 0x20b21000963600, 0x3e6500036b700008, 0x6270038f20003da7, 0x236410003b720, 0x6b300023b63000, 0x2b720001f310001b, 0x6000132210007637, 0xb230001e0400, 0x6631002ea030027, 0xb300002a500002a2, 0x1001ea61001ef150, 0x2da02001fa60000, 0x716000570600327, 0x16000c100001e403], fw [0x1106002870700, 0x5a500008b02003a, 0x3300028647001d60, 0x50042a0500296040, 0x12e030028b63001, 0xd60600426050020b, 0x400063600020b70, 0x363300007b2300, 0x23b400006b23000b, 0x5020001e310026b5, 0xc6040039e400, 0xbf13000da40002, 0x73210039b60000bf, 0x650010b40001ab50, 0x2b700010b5000, 0x2aa500005b230010, 0xb300001f30002765, 0x1000c631000e6210, 0x7060027b64001, 0xa1000010b7000367, 0x4001e5000001f64, 0xe221000ca2100, 0x227400030b400018, 0x106003d603001710, 0x39e030011b700, 0x1f24000a605000, 0x6607000ba0300296, 0x3000df600012500], fw [0x7b500042a7000, 0x1a300001501001f, 0xa50000cb73002fa2, 0xfb71002aa710, 0x3e6060000a13000, 0xf706000ea70002a6, 0x520017623002eb20, 0x3bb70000a22100, 0x2ab140001f010004, 0x1060017b40002ea2, 0x23a40000bf430, 0x14000016621000, 0xbb1200126040037b, 0x21000ca030036b04, 0x38e40001061600, 0xf703000be250002, 0x100001fb20000970, 0x30022a20003ab600, 0x1ef600019721002, 0x9651003e230000df, 0x620001e41000df15, 0x45100001fa7000, 0x29b740038e300011, 0xb03000cb50003510, 0x2d1020010a400, 0x1ef630009321000, 0xab730001e010035a, 0x700009b73001e105], fw [0x2e703000df6500, 0x2f6460012f04003e, 0x10000051000005a5, 0x3002fb5300026060, 0x35606000df35002, 0xe6460010b7100177, 0x50003b3500024706, 0x2eb13000a70300, 0x17b30000be430000, 0x6210001506002d63, 0x5002fb500020b600, 0xfb230041240003, 0xe250000eb73002e3, 0x1300247030022b50, 0x27060017a4100, 0xbf420007a30002c, 0x6460010b600012e0, 0x6001e101001db300, 0x2cb530024617003, 0xb7300043606000bf, 0x15002b6200016100, 0x2bb640006b5000, 0x14b720045607000d, 0xf420006760001d70, 0x5003770500006050, 0x56040003a52001, 0x1626001ef0200096, 0x5001ee600002a52], fw [0x22320000ca7000, 0x42a0300196260000, 0x606000d106002bb5, 0x20006707002d1030, 0x422050035b54001, 0x3203000bf2300002, 0x300063070034647, 0x100000aa4300, 0x33625001ca300012, 0xf420009a23003b70, 0x400015050034b630, 0xa030008a52004, 0x3603000b40200326, 0x460011b72000df30, 0x31636001c60600, 0x32b530039f050001, 0xf41000de42002b10, 0x2000eb71001fa400, 0x43a400021a60003, 0xb530007a5300395, 0x9b70000ea50, 0x6a63000be5300, 0xb5000001e340016, 0x6160042100003770, 0x60013605000be230, 0xc221000b101001, 0x36060007b700019b, 0x40002a7400044710], fw [0xeb600006b0700, 0x37b530019b500015, 0x60300007040026a4, 0x12e420020a700, 0x707002ab40002, 0xfa40000f605000b5, 0x1000c7060017a50, 0x36a710012f0500, 0x331020039f400038, 0x5000011b50000732, 0x1000d5020016b710, 0x38f50002b626002, 0xb50002d1010022a, 0x500029a030028606, 0x11b400001e5100, 0x36b140012f150001, 0x4050001e630026b6, 0xca5300261000, 0x1c6260000607003, 0x73210012f3500027, 0x300327400029206, 0x26360000de3000, 0x7330000be060001, 0xe050030a200038f4, 0x45605000b1000, 0x1d7060038630002, 0xfa30000ba42000b5, 0x3000de520039e60], fw [0x12502001c64000, 0x11a5200237060043, 0xa700010a50001fa2, 0x1e71400166060, 0x1fa30000de45000, 0x1f650021a4000156, 0x50036b50001cb72, 0x20704001310000, 0x426060001f60000b, 0x506003ea40000672, 0x10007730003bb600, 0x3bb040029a07002, 0x4b030012f0200186, 0x100037703003e640, 0x39e65002461300, 0xbf530033101000d, 0x5060038e61002a10, 0x12e520010a410, 0x2b6240037b70003, 0x8a610019b720021a, 0x4100121010009606, 0x12f06000be4500, 0x23321000c603000f, 0xa53000ea630041a5, 0x386350001e350, 0x111000002603000, 0x6350002b623002f7, 0x20000b606001da40], fw [0x36b300038f4500, 0x1e250035a030038, 0xf25000a7060015a6, 0x30027b7000381020, 0x5704000d400003, 0x84030026b70000f6, 0x600125010038e60, 0x39f130014a5300, 0xa60300056060035, 0xa040023a50001670, 0x60021b61003b3300, 0x30a40000a606003, 0x6304001e1000007a, 0x5000422030010a70, 0x1ee02001370300, 0x1e715000be63002d, 0x105000e714000b40, 0x60035604000d1000, 0xbe140039f45002, 0xab70000910000067, 0x500038f410001e54, 0x1fb70000d50100, 0x2e2030002b42000b, 0xe260038b410007b2, 0x1001f2400028a050, 0x38103000e250000, 0xbe040013a23000df, 0x520021a500024b05], fw [0x1ab400039f0300, 0x27b500000614000b, 0xf16002b100003675, 0x13a0300426040, 0x1aa530004104002, 0xb7230026b21000de, 0x41000c6060019a42, 0x38f320019a3000, 0x18a410032b400012, 0x506000f604000e23, 0x30b70000bf120, 0x286050001503001, 0x9321001eb600012f, 0x5200366240001504, 0x3ea300026b4000, 0x3310500201000016, 0x7040001104002920, 0x40017a23003b7700, 0x12e450015606003, 0x27050007a60003ab, 0x30001db20000de12, 0x9705002072100, 0xdf10000be46001f, 0x620000de64000060, 0x10016a21002ab300, 0x39f410016603001, 0xb100039f21000ab, 0x7000203210039102], fw [0x5b50000eb7000, 0x9706001a7210001, 0xe24000b404002770, 0x6001fb50000de150, 0xbf030040a50002, 0x77260015100002bb, 0x720011b600022241, 0x2fb700038f6300, 0x3810500121000013, 0x70500122040020a6, 0x2ab500038f300, 0x41020021240002, 0xeb70000df050007b, 0x600012e050012e62, 0x14b50000df6100, 0x2860300124060012, 0xe14003b760001da4, 0x2002fb4000056070, 0x3e2400033704004, 0x5a060001f32000be, 0x650000604000c703, 0x23b720001e6000, 0x1ca4200146040022, 0xb4000011010020b3, 0x1e300030a500, 0x1401002b706003, 0xc101000f60700156, 0x400015020030a60], fw [0x41a700002b4000, 0xbe42000d505000b, 0x4030001e640022b2, 0x30b7100002210, 0x1ef42000d105003, 0xc1050012f1600036, 0x460001e21003b304, 0xf100001170300, 0x1360300166050000, 0x6030003b03000264, 0x6001ee140030b500, 0x1625000d404003, 0xda030019b60000ca, 0x5000347400012400, 0x2b13004310000, 0x1aa600001b410000, 0x6570023703002772, 0x10011a70000de310, 0x1e20000b504000, 0xb640030b3000137, 0x6000b505000de40, 0x6704000ea2100, 0x14606001fb600045, 0x606000b105001e50, 0x600211000010a300, 0xe6500034707003, 0x5713002bb5000452, 0x6000e7040012e46], fw [0xba05001260600, 0x1240400071000036, 0xb720013a21000764, 0x70006651002a3400, 0x22340000df43000, 0xea60001ee520007b, 0x610012e36001e405, 0x1f340006b7400, 0x1ee61003ab400009, 0x7040023a72000d10, 0x2000e63000456040, 0x1102003ca50000, 0x56170023a5200282, 0x21000d4020040105, 0x5b64002e60600, 0x1ca700039100000d, 0x50300327060007b4, 0x3d60400323400, 0x3cb600037721001, 0x2e65002eb500035b, 0x7100066040007b30, 0x416030029a0500, 0x27630000be120004, 0x635000d5040013a7, 0x11a60000db600, 0x44730000b103002, 0xe706000fa510004b, 0x42001e5050011a50], fw [0x47100027b2100, 0x2260600026210028, 0xa51000c621001240, 0x2000ea5100096030, 0x23b500039f60000, 0xcb64001410000022, 0x2100136210007a71, 0x12503002272000, 0x4101000be150020, 0x30400327250014a7, 0x18630003ab720, 0x2fa600017a60000, 0xde35002f3200011a, 0x400002b500012e04, 0xbb53001250400, 0x24100001ee150037, 0xb7200053030001f3, 0x5003b370001fb300, 0xa210001f05002, 0x2706000110000125, 0x500014020037b40, 0x21a70002470700, 0x1ca40000a6260026, 0x7210012105000961, 0x60001f510042a040, 0x86470023b21000, 0xab51000be050009b, 0x5400041030008b63], fw [0x1ee05002ea5000, 0x152210040b600012, 0xe350038e20003ab6, 0x1002470500106360, 0x3d2030036350002, 0x8704000070500181, 0x50010b52000aa70, 0xbf450034b4000, 0x39f200005721000f, 0x6470029203000de0, 0x5000e652000f6030, 0x24704001ee54003, 0x5203000fb61003bb, 0x30000eb140009b21, 0xbe03003b36000, 0x227030032100000e, 0x3140035204004260, 0x3000de650005b030, 0x32726000cb70001, 0x2e020017b7000231, 0x6b60000de32, 0x1aa400017b6000, 0x2b704001cb320012, 0xf43001ef65000d63, 0x10014a5000063300, 0x1f20000db52002, 0x8a21000df0200121, 0x200357250023a42], fw [0xea3, 0x12b5200116460, 0x30b600028a41001, 0x9b2100067300011b, 0x13000df450032b70, 0x30a70001ef1000, 0xbf46000bf26000b, 0x1020001f62001f64, 0x1105001ee350, 0xd1030007340000, 0xbf63002fb60000a7, 0x500156210026760]]
def PTl8 : List ℕ := [fw [0x4020000f5100, 0xf3400001020000, 0xe640000e21000062, 0x50000b410000e200, 0xe240000f32000, 0xe6000001010000e, 0x3000004010000502, 0x503000050400, 0x10400004030000, 0xe250000e540000f6, 0x50000f600000e350, 0xe510000405000, 0xe630000e0500005, 0x50000f410000e34, 0x5060000a3000, 0x5010000f010000, 0x4000000e410000e0, 0x100001060000e310, 0xf300000f64000, 0xf240000f310000b, 0x600000e040000500, 0xf610000f5400, 0x6050000f250000, 0xb620000f210000e3, 0x200004060000e610, 0xe650000e62000, 0x10300004040000f, 0x400000000000f63], fw [0xf62000, 0x1050000f200000f, 0x350000f050000100]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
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
set_option maxRecDepth 1000000 in
theorem h_3_0_5 : span (Z 3) 5 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 5 0 = true := h_3_0_5
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_11 : span (Z 4) 11 36 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_23 : span (Z 4) 23 24 = true := @span_join (Z 4) 12 24 11 h_4_24_12 h_4_36_11
theorem j_4_0_47 : span (Z 4) 47 0 = true := @span_join (Z 4) 24 0 23 j_4_0_24 j_4_24_23
theorem z_4 : span (Z 4) 47 0 = true := j_4_0_47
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
theorem h_5_372_10 : span (Z 5) 10 372 = true := by decide +kernel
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
theorem j_5_360_22 : span (Z 5) 22 360 = true := @span_join (Z 5) 12 360 10 h_5_360_12 h_5_372_10
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_46 : span (Z 5) 46 336 = true := @span_join (Z 5) 24 336 22 j_5_336_24 j_5_360_22
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_94 : span (Z 5) 94 288 = true := @span_join (Z 5) 48 288 46 j_5_288_48 j_5_336_46
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_190 : span (Z 5) 190 192 = true := @span_join (Z 5) 96 192 94 j_5_192_96 j_5_288_94
theorem j_5_0_382 : span (Z 5) 382 0 = true := @span_join (Z 5) 192 0 190 j_5_0_192 j_5_192_190
theorem z_5 : span (Z 5) 382 0 = true := j_5_0_382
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
theorem h_6_1596_11 : span (Z 6) 11 1596 = true := by decide +kernel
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
theorem j_6_1584_23 : span (Z 6) 23 1584 = true := @span_join (Z 6) 12 1584 11 h_6_1584_12 h_6_1596_11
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
theorem j_6_1536_71 : span (Z 6) 71 1536 = true := @span_join (Z 6) 48 1536 23 j_6_1536_48 j_6_1584_23
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_0_1607 : span (Z 6) 1607 0 = true := @span_join (Z 6) 1536 0 71 j_6_0_1536 j_6_1536_71
theorem z_6 : span (Z 6) 1607 0 = true := j_6_0_1607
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
theorem h_7_1176_2 : span (Z 7) 2 1176 = true := by decide +kernel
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
theorem j_7_1152_26 : span (Z 7) 26 1152 = true := @span_join (Z 7) 24 1152 2 j_7_1152_24 h_7_1176_2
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
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_410 : span (Z 7) 410 768 = true := @span_join (Z 7) 384 768 26 j_7_768_384 j_7_1152_26
theorem j_7_0_1178 : span (Z 7) 1178 0 = true := @span_join (Z 7) 768 0 410 j_7_0_768 j_7_768_410
theorem z_7 : span (Z 7) 1178 0 = true := j_7_0_1178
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
  refine prove_base 7 109 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (38 : ℕ).testBit i.val, by decide +kernel⟩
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 14]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104470__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_104470__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938217918399708824464261120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938217918399708824464261120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104470__k10.upper, PEqualNP.Outside.V_meta_104470__k10.lower⟩
