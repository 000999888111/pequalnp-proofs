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
namespace PEqualNP.Outside.V_meta_94534__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x1111153715151537) 64) 0x1111153715371537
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
def rowsT : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 73, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 89, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 105, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124, 0, 1, 2, 4, 5, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 28, 32, 33, 34, 36, 37, 40, 42, 44, 48, 52, 56, 60, 64, 65, 66, 68, 69, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 97, 98, 100, 101, 104, 106, 108, 112, 116, 120, 124]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x1200480484848, 0x480120121212012, 0x48048484804801, 0x2012121201200480, 0x4848480480120121, 0x2120120048048484, 0x8048012012121201, 0x2004804848480480, 0x1201212120120048, 0x484848048012012, 0x1212012004804848, 0x4804801201212120, 0x1200480484848048, 0x120121212012004, 0x8048484804801201, 0x2121201200480484, 0x8480480120121212, 0x120048048484804, 0x8012012121201200, 0x4804848480480120, 0x1212120120048048, 0x4848048012012121, 0x2012004804848480, 0x4801201212120120, 0x480484848048012, 0x121212012004804, 0x8484804801201212, 0x1201200480484848, 0x480120121212012, 0x48048484804801, 0x2012121201200480, 0x4848480480120121, 0x2120120048048484, 0x8048012012121201, 0x2004804848480480, 0x1201212120120048, 0x484848048012012, 0x1212012004804848, 0x4804801201212120, 0x1200480484848048, 0x120121212012004, 0x8048484804801201, 0x2121201200480484, 0x8480480120121212, 0x120048048484804, 0x8012012121201200, 0x4804848480480120, 0x1212120120048048, 0x4848048012012121, 0x2012004804848480, 0x4801201212120120, 0x480484848048012, 0x121212012004804, 0x8484804801201212, 0x1201200480484848, 0x480120121212012, 0x48048484804801, 0x2012121201200480, 0x4848480480120121, 0x2120120048048484, 0x8048012012121201, 0x2004804848480480, 0x120121212fffffff, 0xffffffc000000000, 0xffffffffffff, 0xfffffffffffffff0, 0x3fff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffffff, 0xffffffffffffffff, 0x3ff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x3ffffff, 0xffffffffffffffff, 0xffffc00000000000, 0xffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0xfffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3fff, 0xffffffffffffffff, 0xfffffffc00000000, 0xfffffffffff, 0xffffffffffffffff, 0x3ff, 0xffffffffffffffff, 0xffffffffc0000000, 0xffffffffff, 0xffffffffffffffff, 0xf00000000000003f, 0xffffffffffffffff, 0xfffffffffc000000, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x3fffff, 0xffffffffffffffff, 0xfffffc0000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffffff, 0xffffffffffffffff, 0xfc0000000000000f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3fffffffffffff], fw [0x4449101111110, 0x1112440444444044, 0x4910111111011124, 0x4044444404449101, 0x1111101112440444, 0x4440444910111111, 0x111244044444404, 0x4491011111101112, 0x4404444440444910, 0x1111110111244044, 0x4444044491011111, 0x1011124404444440, 0x4449101111110111, 0x2440444444044491, 0x111111011124404, 0x4444404449101111, 0x1101112440444444, 0x444910111111011, 0x1244044444404449, 0x1011111101112440, 0x4444440444910111, 0x1110111244044444, 0x4044491011111101, 0x1124404444440444, 0x9101111110111244, 0x444444044491011, 0x1111011124404444, 0x4404449101111110, 0x1112440444444044, 0x4910111111011124, 0x4044444404449101, 0x1111101112440444, 0x4440444910111111, 0x111244044444404, 0x4491011111101112, 0x4404444440444910, 0x1111110111244044, 0x4444044491011111, 0x1011124404444440, 0x4449101111110111, 0x2440444444044491, 0x111111011124404, 0x4444404449101111, 0x1101112440444444, 0x444910111111011, 0x1244044444404449, 0x1011111101112440, 0x4444440444910111, 0x1110111244044444, 0x4044491011111101, 0x1124404444440444, 0x9101111110111244, 0x444444044491011, 0x1111011124404444, 0x4404449101111110, 0x1112440444444044, 0x4910111111011124, 0x4044444404449101, 0x1111101112440444, 0x4440444910111111, 0x111244044444404, 0x4491011111101112, 0x440444444fffffff, 0xffffffffffffffff, 0xffff000000000000, 0x3ffffffffffffff, 0xffffffffffffc000, 0xffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3fffffffffffff, 0xfffffffffffffc00, 0xfffff, 0xffffffffffffffff, 0xffffff0000000000, 0x3ffffffffffff, 0xf00000000000003f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000003, 0xfffffffffffff000, 0x3fffff, 0xffffffffffffffff, 0xfffffc0000000000, 0xfffffffffffff, 0xc0000000000000ff, 0xffffffffffffffff, 0xfffffffff0000000, 0x3fffffffff, 0xffff000000000000, 0x3ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x3fffffffffffff, 0xfffffffffffffc00, 0xfffff, 0xffffffffffffffff, 0xffffff0000000000, 0x3ffffffffffff, 0xffffffffffffffc0, 0xffff, 0xffffffffffffffff, 0xfffffff000000000, 0x3fffffffffff, 0xff00000000000003, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x3fffffffffffff00, 0x3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x3fff, 0xffffffffff000000, 0x3ffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0xa989262a626262, 0xa62498a989898a98, 0x9262a626262a6249, 0x8a989898a989262a, 0x626262a62498a989, 0x898a989262a62626, 0x2a62498a989898a9, 0x89262a626262a624, 0x98a989898a989262, 0xa626262a62498a98, 0x9898a989262a6262, 0x62a62498a989898a, 0x989262a626262a62, 0x498a989898a98926, 0x2a626262a62498a9, 0x89898a989262a626, 0x262a62498a989898, 0xa989262a626262a6, 0x2498a989898a9892, 0x62a626262a62498a, 0x989898a989262a62, 0x6262a62498a98989, 0x8a989262a626262a, 0x62498a989898a989, 0x262a626262a62498, 0xa989898a989262a6, 0x26262a62498a9898, 0x98a989262a626262, 0xa62498a989898a98, 0x9262a626262a6249, 0x8a989898a989262a, 0x626262a62498a989, 0x898a989262a62626, 0x2a62498a989898a9, 0x89262a626262a624, 0x98a989898a989262, 0xa626262a62498a98, 0x9898a989262a6262, 0x62a62498a989898a, 0x989262a626262a62, 0x498a989898a98926, 0x2a626262a62498a9, 0x89898a989262a626, 0x262a62498a989898, 0xa989262a626262a6, 0x2498a989898a9892, 0x62a626262a62498a, 0x989898a989262a62, 0x6262a62498a98989, 0x8a989262a626262a, 0x62498a989898a989, 0x262a626262a62498, 0xa989898a989262a6, 0x26262a62498a9898, 0x98a989262a626262, 0xa62498a989898a98, 0x9262a626262a6249, 0x8a989898a989262a, 0x626262a62498a989, 0x898a989262a62626, 0x2a62498a989898a9, 0x89262a626262a624, 0x98a989898fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x3f, 0xffffffffffffffff, 0xfffffffffc000000, 0xfffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x0, 0x3ffffffffffffff, 0xffffffffffffc000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x3, 0xffffffffffffffff, 0xffffffffffc00000, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xc000000000000000, 0x3ffff, 0xffffffffffffffff, 0xffffffc000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x3ffffffff, 0xffffffffffffffff, 0xffc0000000000000], fw [0xce0e3833838383, 0x3838e0ce0e0e0ce0, 0xe38338383833838e, 0xce0e0e0ce0e3833, 0x8383833838e0ce0e, 0xe0ce0e383383838, 0x33838e0ce0e0e0ce, 0xe38338383833838, 0xe0ce0e0e0ce0e383, 0x38383833838e0ce0, 0xe0e0ce0e38338383, 0x833838e0ce0e0e0c, 0xe0e3833838383383, 0x8e0ce0e0e0ce0e38, 0x338383833838e0ce, 0xe0e0ce0e3833838, 0x3833838e0ce0e0e0, 0xce0e383383838338, 0x38e0ce0e0e0ce0e3, 0x8338383833838e0c, 0xe0e0e0ce0e383383, 0x83833838e0ce0e0e, 0xce0e38338383833, 0x838e0ce0e0e0ce0e, 0x38338383833838e0, 0xce0e0e0ce0e38338, 0x383833838e0ce0e0, 0xe0ce0e3833838383, 0x3838e0ce0e0e0ce0, 0xe38338383833838e, 0xce0e0e0ce0e3833, 0x8383833838e0ce0e, 0xe0ce0e383383838, 0x33838e0ce0e0e0ce, 0xe38338383833838, 0xe0ce0e0e0ce0e383, 0x38383833838e0ce0, 0xe0e0ce0e38338383, 0x833838e0ce0e0e0c, 0xe0e3833838383383, 0x8e0ce0e0e0ce0e38, 0x338383833838e0ce, 0xe0e0ce0e3833838, 0x3833838e0ce0e0e0, 0xce0e383383838338, 0x38e0ce0e0e0ce0e3, 0x8338383833838e0c, 0xe0e0e0ce0e383383, 0x83833838e0ce0e0e, 0xce0e38338383833, 0x838e0ce0e0e0ce0e, 0x38338383833838e0, 0xce0e0e0ce0e38338, 0x383833838e0ce0e0, 0xe0ce0e3833838383, 0x3838e0ce0e0e0ce0, 0xe38338383833838e, 0xce0e0e0ce0e3833, 0x8383833838e0ce0e, 0xe0ce0e383383838, 0x33838e0ce0e0e0ce, 0xe38338383833838, 0xe0ce0e0e0fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x0, 0xff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0xffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffc, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffc0000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x0, 0x0], fw [0xf00fc03c03fc03, 0xc03f00f00ff00f00, 0xfc03c03fc03c03f0, 0xf00ff00f00fc03c, 0x3fc03c03f00f00f, 0xf00f00fc03c03fc0, 0x3c03f00f00ff00f0, 0xfc03c03fc03c03f, 0xf00ff00f00fc03, 0xc03fc03c03f00f00, 0xff00f00fc03c03fc, 0x3c03f00f00ff00f, 0xfc03c03fc03c03, 0xf00f00ff00f00fc0, 0x3c03fc03c03f00f0, 0xff00f00fc03c03f, 0xc03c03f00f00ff00, 0xf00fc03c03fc03c0, 0x3f00f00ff00f00fc, 0x3c03fc03c03f00f, 0xff00f00fc03c03, 0xfc03c03f00f00ff0, 0xf00fc03c03fc03c, 0x3f00f00ff00f00f, 0xc03c03fc03c03f00, 0xf00ff00f00fc03c0, 0x3fc03c03f00f00ff, 0xf00fc03c03fc03, 0xc03f00f00ff00f00, 0xfc03c03fc03c03f0, 0xf00ff00f00fc03c, 0x3fc03c03f00f00f, 0xf00f00fc03c03fc0, 0x3c03f00f00ff00f0, 0xfc03c03fc03c03f, 0xf00ff00f00fc03, 0xc03fc03c03f00f00, 0xff00f00fc03c03fc, 0x3c03f00f00ff00f, 0xfc03c03fc03c03, 0xf00f00ff00f00fc0, 0x3c03fc03c03f00f0, 0xff00f00fc03c03f, 0xc03c03f00f00ff00, 0xf00fc03c03fc03c0, 0x3f00f00ff00f00fc, 0x3c03fc03c03f00f, 0xff00f00fc03c03, 0xfc03c03f00f00ff0, 0xf00fc03c03fc03c, 0x3f00f00ff00f00f, 0xc03c03fc03c03f00, 0xf00ff00f00fc03c0, 0x3fc03c03f00f00ff, 0xf00fc03c03fc03, 0xc03f00f00ff00f00, 0xfc03c03fc03c03f0, 0xf00ff00f00fc03c, 0x3fc03c03f00f00f, 0xf00f00fc03c03fc0, 0x3c03f00f00ff00f0, 0xfc03c03fc03c03f, 0xf00ff00fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xfff0003ffc0003, 0xffc000fff0000fff, 0x3ffc0003ffc00, 0xfff0000fff0003f, 0xfc0003ffc000fff0, 0xfff0003ffc000, 0x3ffc000fff0000ff, 0xf0003ffc0003ffc0, 0xfff0000fff0003, 0xffc0003ffc000fff, 0xfff0003ffc00, 0x3ffc000fff0000f, 0xff0003ffc0003ffc, 0xfff0000fff000, 0x3ffc0003ffc000ff, 0xf0000fff0003ffc0, 0x3ffc000fff0000, 0xfff0003ffc0003ff, 0xc000fff0000fff00, 0x3ffc0003ffc000f, 0xff0000fff0003ffc, 0x3ffc000fff000, 0xfff0003ffc0003f, 0xfc000fff0000fff0, 0x3ffc0003ffc000, 0xfff0000fff0003ff, 0xc0003ffc000fff00, 0xfff0003ffc0003, 0xffc000fff0000fff, 0x3ffc0003ffc00, 0xfff0000fff0003f, 0xfc0003ffc000fff0, 0xfff0003ffc000, 0x3ffc000fff0000ff, 0xf0003ffc0003ffc0, 0xfff0000fff0003, 0xffc0003ffc000fff, 0xfff0003ffc00, 0x3ffc000fff0000f, 0xff0003ffc0003ffc, 0xfff0000fff000, 0x3ffc0003ffc000ff, 0xf0000fff0003ffc0, 0x3ffc000fff0000, 0xfff0003ffc0003ff, 0xc000fff0000fff00, 0x3ffc0003ffc000f, 0xff0000fff0003ffc, 0x3ffc000fff000, 0xfff0003ffc0003f, 0xfc000fff0000fff0, 0x3ffc0003ffc000, 0xfff0000fff0003ff, 0xc0003ffc000fff00, 0xfff0003ffc0003, 0xffc000fff0000fff, 0x3ffc0003ffc00, 0xfff0000fff0003f, 0xfc0003ffc000fff0, 0xfff0003ffc000, 0x3ffc000fff0000ff, 0xf0003ffc0003ffc0, 0xfff0000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000ffffffc, 0x3ffffff000, 0xffffffc00000, 0x3ffffff0000000f, 0xfffffc0000003fff, 0xfff0000000ffffff, 0xc0000003ffffff00, 0xffffffc0000, 0x3ffffff0000000, 0xffffffc0000003ff, 0xffff0000000fffff, 0xfc0000003ffffff0, 0xffffffc000, 0x3ffffff000000, 0xffffffc0000003f, 0xfffff0000000ffff, 0xffc0000003ffffff, 0xffffffc00, 0x3ffffff00000, 0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000ffffffc, 0x3ffffff000, 0xffffffc00000, 0x3ffffff0000000f, 0xfffffc0000003fff, 0xfff0000000ffffff, 0xc0000003ffffff00, 0xffffffc0000, 0x3ffffff0000000, 0xffffffc0000003ff, 0xffff0000000fffff, 0xfc0000003ffffff0, 0xffffffc000, 0x3ffffff000000, 0xffffffc0000003f, 0xfffff0000000ffff, 0xffc0000003ffffff, 0xffffffc00, 0x3ffffff00000, 0xffffffc0000003, 0xffffff0000000fff, 0xfffc0000003fffff, 0xf0000000ffffffc0, 0x3ffffff0000, 0xffffffc000000, 0x3ffffff0000000ff, 0xffffc0000003ffff, 0xff0000000fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 4 => 10
  | 5 => 51
  | 6 => 145
  | 7 => 296
  | 8 => 74
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa949c96ef82c6dc, 0xeec0fa6ab56516f5, 0x7e4cf45c78390e0f, 0x6c731ebe576de36c, 0x40ebff2b12179fd0]]
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffaf3b608, 0xf5bdd55af01549fc, 0xe4c56f3ce1e75e5f, 0xe080252adf85f7e8, 0xd8421b07d4a5196e, 0xc4c4b463c361f736, 0xb81087f8aff18961, 0xaae5c45baa268c23, 0xa962a1daa7c925a5, 0xa7a4a6a5a2100149, 0x990b4c849792e345, 0x931295668944bdfd, 0x80e736de79592b70, 0x7008dc3c6fd6bf75, 0x663e2a4464331c39, 0x5b55c3235978eedd, 0x58ff92fa52e63240, 0x5124a1d04bfa5a48, 0x48eb80c1416a777d, 0x40233bae2aa739d4, 0x29f0ffd52605d170, 0x259c7fa424b57d8e, 0x22796d6f21727dd7, 0x1bae78e917663bda, 0x15a6ec7914675ae9, 0x6089c1905a13d27]]
def HTl6 : List ℕ := [fw [0x67de33e367bfad01, 0x66e2509e663d261f, 0x65f8016765b6cb7b, 0x658989a2650fa018, 0x648d6c6d5fe4bbd7, 0x5cf4daed5bbed7aa, 0x5a39aee258ad5643, 0x55fab1415527622b, 0x53af11cb52fccf50, 0x5236a88c4db65aad, 0x49060a464866dfa6, 0x47d951c846c29f14, 0x43eba8b541871ccd, 0x415759e73d7c4341, 0x3d668b483d1704e6, 0x3bcfa28f399d6c23, 0x38d636dc3868d30c, 0x37bfd8ed3093b0b1, 0x2f1a02ec28a47cfa, 0x27f932fc2752a0ca, 0x2510ad0c23bc0b5b, 0x23749aab223b7040, 0x213ebe99202fad10, 0x1fa71cfe1ed6e180, 0x1e8089141bb38ce0, 0x1accba3a194368f9, 0x184fc883150c2f88, 0x127f3ab60e4d6f63, 0xce6e9400cd7b50c, 0xc7bf1dc0942b533, 0x6d049e3041a3d3d, 0x1b4378401970e80], fw [0xde907ac2dc164319, 0xdb804d1eda4d689c, 0xd87f1b8dd8421b07, 0xd6ee223bd2c36ec2, 0xd20d268dca0a83b7, 0xc9f12067c99d95d2, 0xc8f26d2bc828551a, 0xc7dee033c6f23f76, 0xc6c35e55c6883c7d, 0xc6344119c58d93ee, 0xc32c2d77c0f40550, 0xbd6ec848bd2d02bc, 0xb9d014a9b8e6a62a, 0xb84b4efdb7f85b74, 0xb7a1ab19b5977b4f, 0xaed87ed6ae512ae8, 0xad7817aeace652da, 0xabccc957a2dcd6d8, 0xa28309dea1cf89fc, 0x9f653f769c68a7de, 0x9bc7f4469a9d6fb4, 0x9a29bd2f9874d153, 0x94f1c7bb9397bef0, 0x9312956692c1521e, 0x91859f2191285ce2, 0x8e8bf9ea8ca85eb4, 0x8b4adc348a764e01, 0x8242957a81aa16a9, 0x7ec8f6437d071333, 0x7acb0314783f42a7, 0x76b8caf57226db5c, 0x68a4204c688fba9c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe5c4544, 0xfbf9713df94d2203, 0xf862fb90f513ba46, 0xf2a79d4ff0a77866, 0xef7e4c85ebff9dbd, 0xe9aed1a3e94772b1, 0xe667c20de54aff16, 0xe4055d7fe0874cbc, 0xe0339675de99eb97]]
def HTl7 : List ℕ := [fw [0x3bcaa8f23b2f8f53, 0x3af435fc39a0e6d0, 0x38cd97ba38ba790f, 0x350ceb9d3463765d, 0x32e307ee326f259b, 0x31abcd46315c903c, 0x3093b0b12ddcfab8, 0x2d96fb872c3ba6f2, 0x2c185e282a7485f9, 0x25a0e3fa2506bddb, 0x241f19da23934dc7, 0x20f4e0a01f0122e4, 0x1e0dbaa51c7c6c6b, 0x1aa77b24193cb8c1, 0x186fd03f179bc5a5, 0x15ed306115c05df2, 0x1527ca64149adaa6, 0x1401367a13dda55c, 0x13457cf512d01fa3, 0x12c0387b12b8fafb, 0x1117696910cc9988, 0x102611880fdf9293, 0xfbeb54f0f7fbf7f, 0xf793c930da09497, 0xc9e97090c5e6e6d, 0xbaf802e0a33ea9a, 0x9d7efa408b15bba, 0x75d366d070a0bf2, 0x5feb6d105c75753, 0x5a1bfb704e4f428, 0x4a6222d02bba1d4, 0x27d170f016989cc], fw [0x6e1c83906bfb0800, 0x6a9b87036a834006, 0x694aaa6e68f9c8e9, 0x681bdcf567a788c2, 0x657fb8116535bc11, 0x6531638b6444c676, 0x6431f7de640f2827, 0x636aca546212d1a6, 0x61c7c85861a36240, 0x6140647560f6c293, 0x601e9f475e8ae6fa, 0x5dbf225b5d1f302c, 0x5c7674b45c57ae02, 0x5bf681265a904d7e, 0x580dbbef550dee70, 0x548ef280545a6e8e, 0x53d29da14fd459cd, 0x4f732cf14f51d40d, 0x4f4072be4f038038, 0x4ee34a874ee0b3be, 0x4ddcec4e4db65aad, 0x4bfadfa84b540b38, 0x4af932f94ac32b58, 0x49c7fdf1499e36f6, 0x496b74f8492fbf31, 0x488f883b486c0c63, 0x480e3d4e479650e3, 0x474f496c46e98581, 0x43eba8b543bfccff, 0x42bd1e8942b78fd3, 0x4229848a3f334346, 0x3ddfe4713c7b6f0c], fw [0xa3d1d84ea1833e96, 0x9f2ab7839d02f001, 0x9c47bc4f9bf301f9, 0x9b47e0a89b187ebb, 0x9ada812d9a0bac30, 0x99bd2217993db0de, 0x98fe2e3598ee52e8, 0x98c2595398ae5ac6, 0x9881fd8e9846325f, 0x9720dacf960a10fe, 0x94e93fd8946c0352, 0x946b1bb993c2abee, 0x92be7b0791d757cf, 0x9160600b911e4d3d, 0x901e1d1a8f30810b, 0x8d6a60278d5e8006, 0x8d21402a8c0d055f, 0x8bfea9598a93d14b, 0x8a7275218a510eeb, 0x890744598575bf8b, 0x84ce425a83e2fc29, 0x83e2a333830b7505, 0x81fe9fd580db2bd1, 0x7f229a617eba75c1, 0x7dcff2be7cc8e437, 0x7c803c3a7bce4723, 0x7a16264f78d543dd, 0x78bf25ab784aee25, 0x771e858876b8caf5, 0x765b43b174ce9271, 0x7449a3a9729f462c, 0x6f3f6afc6f3df8bf], fw [0xddad8e22dd9b63a2, 0xda841789da8066ce, 0xda51c2f2d9989fc5, 0xd8fed16bd8720bdb, 0xd4112828d28a109a, 0xd20d268dd19e9c9b, 0xd17212bbd13ac625, 0xd0417940cf895cf2, 0xce75223dcd546e61, 0xcd4e8e53cd2bcaf6, 0xcc82e0f7cb2dd843, 0xcad27b26c9f9d2ee, 0xc9abc007c8f134a5, 0xc78dd3f3c63e4253, 0xc59400c4c4be50a7, 0xc4579556c44e2af5, 0xc42d824bc183be62, 0xc0393c98bf71cdcd, 0xbf12a8aebc3df933, 0xb9df67fdb96e56ae, 0xb924ecfbb82cd897, 0xb7b57a6fb62c99fe, 0xb5f0a2afb4d0b504, 0xb43af2ddb421f30d, 0xb382c259b2adb022, 0xb20d8849afbaa4fe, 0xae25597dadb61716, 0xad43cb61ad265630, 0xac9201c9aa9e3f2b, 0xaa106b20a94b3f8a, 0xa8e9d736a86d2b1f, 0xa85304dba79e9ed8], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff624dbfd658937, 0xfd549b6afc90297e, 0xfc2e0780faf4b8dc, 0xf9f1f761f94d83a1, 0xf93806a9f527dc14, 0xf513ba46f4413165, 0xf412015af40b191d, 0xf3ee2601f3dfc9fb, 0xf3a55532f274f1ed, 0xf0ab4443f09fd969, 0xeff16fd5ef78ee3a, 0xec611ed2eb12e7c3, 0xead65d20ead32117, 0xe9e878d9e8bc4c73, 0xe8747799e768fe36, 0xe74de3afe733b769, 0xe4170776e1f746f1, 0xe0ed0176e0a0e4da, 0xe02c0ec7de862d6c, 0xde185fedde06edd9]]
def HTl8 : List ℕ := [fw [0xcd96c4a1ca202746, 0xc7cccaf0c78dd3f3, 0xc6695950c472151f, 0xc2042120beca8a89, 0xbc3df933afbaa4fe, 0xaa305f68a79e9ed8, 0xa34d7849a0a2460f, 0x9ada812d94e7523f, 0x92b0706d911aba95, 0x90aa3dd1906741c9, 0x8bfea9598b5765c5, 0x86d34d23818db2c5, 0x80db2bd17dc3cd08, 0x7b50e63b784aee25, 0x754b1d46729f462c, 0x71a74b7a6f94a090, 0x6df7447a6a39dc15, 0x69ba83d067ee1d7d, 0x664ea4c45fd52c59, 0x5d22a0d15d1d9af5, 0x5c7674b457cbf36d, 0x4fd459cd4ede4122, 0x4bc212844b7db87e, 0x4925eda0474f496c, 0x42bd1e894256a1d7, 0x41a321f5401caa43, 0x32f6f31a315c903c, 0x2ec27eeb24e5d04a, 0x1c60ae9e1b0dee98, 0x1a0a272817ba1db7, 0x179bc5a509b2b08e, 0x16989cc014f283e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd549b6afd2f5c54, 0xfc2e0780f47a5130, 0xf004a3f7edaa432d, 0xe84f3883dd3a233c, 0xd7b66b6fd19ba472]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 1
  | 6 => 3
  | 7 => 5
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x12179fd0
  | 5 => 0x5a13d27
  | 6 => fw [0xde99eb97, 0x688fba9c01970e80]
  | 7 => fw [0xde06edd9, 0xa79e9ed86f3df8bf, 0x3c7b6f0c016989cc]
  | 8 => 0xd19ba472014f283e
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0xd33, 0x10024324000a3140, 0x19324001a204000, 0x304002833100213, 0x1000d3010021331]]
def PTl5 : List ℕ := [fw [0x516, 0x43004b330002a215, 0x22215001f34100, 0x6720500511030013, 0x3010030315000e33, 0xe22500813020, 0x133510039325006, 0x23200001205003a2, 0x5004b2520002205, 0x2f314002d32500, 0x1521000212050037, 0x251001e350002f25, 0x20072225000b3200, 0x10325000c205007, 0xab04002d31500423, 0x51001f301007a100, 0x14205001333100, 0x5422500082530049, 0x225007ab03000425, 0x1004621500452050, 0x51101005c205003, 0x5342001f331002d3, 0x210031305002b221]]
def PTl6 : List ℕ := [fw [0xf5100006c31500, 0x47620006c3610050, 0x26100ea360004e26, 0x200c633100843050, 0x4a3200012206004, 0x710200412620033a, 0x5000e260003b262, 0xb4342001030500, 0x56b040034261011d, 0xb050033103000131, 0x5011d75300083200, 0x11b216008d331008, 0xd361011322600331, 0x400477540086105, 0x2626300f565000, 0x232000203010019, 0x262002136200fd22, 0x6011520600043300, 0x7b3300086651006, 0xe360000426200471, 0x300763420001262, 0x72321003364100, 0x25362009036000f5, 0x6200047101004775, 0x8674200dc2160, 0x2f361006f361008, 0x6100004710400073, 0x60002936100d0216], fw [0x2b331005610000, 0x3633000d53020027, 0x3310033205003233, 0x436000223200, 0xb32200012342005, 0x6101003310000337, 0x3100471000060315, 0x6361002735100, 0x8920600263400086, 0x103009f341002020, 0x60002312011f3600, 0xe1302003b305007, 0xc206009a26000566, 0x43000633100f5103, 0x79316011633100, 0x2330008e3600062, 0x2060056710005675, 0x3010633100142020, 0xf57510056103003, 0x363200f510400043, 0x5000563150110206, 0xa5362002c20300, 0x4e31500422060086, 0x602007f262003374, 0x2000635100e13420, 0x3310200b6361003, 0x7326001930100d53, 0x120033605011d100], fw [0x124302, 0xf206002632000, 0x5c33100092100053, 0x2060047643003933, 0x10058331003c3050, 0x983060056b05005, 0x6742003d33000567, 0x1500a72060086643]]
def PTl7 : List ℕ := [fw [0x2d270002276200, 0x156410045270000a, 0x7030007261000376, 0x1f260000aa610, 0x10631000fb40000, 0xa0000015360000f6, 0x410017102000e205, 0x15105000937000, 0x2e26000177630003, 0x1030010104001510, 0x1000f10500037500, 0xa6520043350000, 0x1103001010100030, 0xe2060015b60, 0x3c763004235000, 0x3c102000f101001c, 0x370000fa50000ab0, 0x50015106001a2050, 0x423700038340001, 0x762002c35000037, 0x6500392070007271, 0x29370001771300, 0x1837000101050002, 0x37100371020034a0, 0x6000624000246020, 0x31740000f106000, 0xa602002c37000036, 0x32000a1020001000], fw [0x1f371002524100, 0xe27000163710001, 0x6310017105001327, 0x1001510300112620, 0x37630006250001, 0x5100004336000031, 0x100246420010100, 0x31b20000027000, 0x106300017b040005, 0x2040027a02002264, 0x10027104000c2600, 0x151040037660000, 0xf103002e270000e3, 0x720024105000d372, 0x10103001500000, 0x22700031750000f, 0x1040014372002210, 0x5000171200011010, 0xa2610046360001, 0x4370001e37000383, 0x7000477630049605, 0x24102000a10400, 0x33370000d3060014, 0x2040017652000030, 0x2000d37000313200, 0x22101000f000003, 0x1100004526000107, 0x65000a1050046330], fw [0x2b103000166200, 0xab6000017600015, 0x1020027b03001f27, 0x2620700310000, 0x157300001a03000, 0x36640001732003b3, 0x7000106020027102, 0x2b104003173000, 0x22a5000203700010, 0x7630001106003176, 0x1010200317650, 0x1a2700043330001, 0x33060024103000f1, 0x200252030027103, 0x15b20004033000, 0x2b00000403400022, 0x1030017715002410, 0x3460600241040, 0x41270002b765000, 0x16640024a0300270, 0x221040005270, 0xa103004960200, 0x31720000fa100040, 0x3500022660002776, 0x50024000002b6410, 0xa3050033360002, 0x4605001710400220, 0x31000034100], fw [0x1104000737000, 0x347140003105000f, 0x731002b764004634, 0x2b10200371030, 0x11020003320000, 0x82040007360001b3, 0x500037601002a205, 0x27763000623000, 0x2710100403700003, 0xb200047660002530, 0x4000176100002400, 0xa7420036102001, 0x5b40003335000053, 0x7100036540001105, 0xa705004637000, 0x2276400341040022, 0x1020036103002b76, 0x2f20400452040, 0x63310003662004, 0x360001627000377, 0x2000d3050034105, 0x5303003110300, 0x2776000002010001, 0x654002b750000a10, 0x433400047a030, 0x31060017765004, 0x33700017103001a2, 0x6000062600030370], fw [0x47b020, 0x463500004302001, 0x5665003610100491, 0x1e3400001765, 0x106600017b0500, 0x34206000a1060034, 0x1030010654000372, 0x310400177600, 0x37300008370000, 0x62700034613000f6, 0x6500016020015760, 0x17100003c70100, 0xfb6000031020043, 0x3720010661003110, 0x2003460200011000, 0x37400025370003, 0xc6020003761000fb, 0x20000a6610011340]]
def PTl8 : List ℕ := [fw [0x401000040600, 0xf5200001020000, 0xe620000e420000f6, 0x50000e5000001030, 0x400000, 0x7650000e320000e, 0x2000006300000405, 0xf610000f4200, 0xf300000e410000, 0x1040000f600000f5, 0x3000050200001000, 0xf640000500000, 0x7610000e6500001, 0x50000f320000e43, 0xf430000e6000, 0x4020000e310000, 0xe610000f40000050, 0x60000e5200006540, 0x5050000660000, 0xf310000e640000f, 0x620000e400000720, 0x1060000f5000, 0xe5400004040000, 0xe6300006640000e5, 0x30000f5100005040, 0xf100000501000, 0xf63000062100005, 0x300007310000f20], fw [0x76, 0x3000040300001010, 0xe100000f41000, 0xf210000e300000e, 0x510000f540000e21]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 3996 (Sgen 3996 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_4_0_10 : span (Z 4) 10 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 10 0 = true := h_4_0_10
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_3 : span (Z 5) 3 48 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_51 : span (Z 5) 51 0 = true := @span_join (Z 5) 48 0 3 j_5_0_48 h_5_48_3
theorem z_5 : span (Z 5) 51 0 = true := j_5_0_51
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
theorem h_6_144_1 : span (Z 6) 1 144 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_49 : span (Z 6) 49 96 = true := @span_join (Z 6) 48 96 1 j_6_96_48 h_6_144_1
theorem j_6_0_145 : span (Z 6) 145 0 = true := @span_join (Z 6) 96 0 49 j_6_0_96 j_6_96_49
theorem z_6 : span (Z 6) 145 0 = true := j_6_0_145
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
theorem h_7_288_8 : span (Z 7) 8 288 = true := by decide +kernel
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_104 : span (Z 7) 104 192 = true := @span_join (Z 7) 96 192 8 j_7_192_96 h_7_288_8
theorem j_7_0_296 : span (Z 7) 296 0 = true := @span_join (Z 7) 192 0 104 j_7_0_192 j_7_192_104
theorem z_7 : span (Z 7) 296 0 = true := j_7_0_296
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
theorem h_8_72_2 : span (Z 8) 2 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_26 : span (Z 8) 26 48 = true := @span_join (Z 8) 24 48 2 j_8_48_24 h_8_72_2
theorem j_8_0_74 : span (Z 8) 74 0 = true := @span_join (Z 8) 48 0 26 j_8_0_48 j_8_48_26
theorem z_8 : span (Z 8) 74 0 = true := j_8_0_74
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 3996 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94534__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94534__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685575269613949712624214471593104695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685575269613949712624214471593104695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94534__k10.upper, PEqualNP.Outside.V_meta_94534__k10.lower⟩
