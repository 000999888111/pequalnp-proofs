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
namespace PEqualNP.Outside.V_meta_94981__k10
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0x357035703571357) 64) 0x35703570357135f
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
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 69, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 85, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 109, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 20, 22, 24, 25, 32, 33, 34, 36, 38, 40, 41, 48, 49, 50, 52, 54, 56, 57, 64, 65, 66, 68, 70, 72, 73, 76, 80, 81, 82, 84, 86, 88, 89, 96, 97, 98, 100, 102, 104, 105, 112, 113, 114, 116, 118, 120, 121]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2142, 0x84850a1424542850, 0x90a142848a850a12, 0x1428509150a14242, 0x850a122a14284850, 0xa142454285090a14, 0x2848a850a1214285, 0x9150a14242850a1, 0x22a14284850a1424, 0x54285090a142848a, 0x850a121428509150, 0xa14242850a122a14, 0x284850a142454285, 0x90a142848a850a1, 0x21428509150a1424, 0x2850a122a1428485, 0xa142454285090a1, 0x42848a850a121428, 0x509150a14242850a, 0x122a14284850a142, 0x454285090a142848, 0xa850a12142850915, 0xa14242850a122a1, 0x4284850a14245428, 0x5090a142848a850a, 0x121428509150a142, 0x42850a122a142848, 0x50a142454285090a, 0x142848a850a12142, 0x8509150a14242850, 0xa122a14284850a14, 0x2454285090a14284, 0x8a850a1214285091, 0x50a14242850a122a, 0x14284850a1424542, 0x85090a142848a850, 0xa121428509150a14, 0x242850a122a14284, 0x850a142454285090, 0xa142848a850a1214, 0x28509150a1424285, 0xa122a14284850a1, 0x42454285090a1428, 0x48a850a121428509, 0x150a14242850a122, 0xa14284850a142454, 0x285090a142848a85, 0xa121428509150a1, 0x4242850a122a1428, 0x4850a14245428509, 0xa142848a850a121, 0x428509150a142428, 0x50a122a14284850a, 0x142454285090a142, 0x848a850a12142850, 0x9150a14242850a12, 0x2a14284850a14245, 0x4285090a142848a8, 0x50a121428509150a, 0x14242850a122a142, 0x84850a1424542850, 0x90a142848a850a12, 0x1428509150a14242, 0x850a122a14284850, 0xa142457fffffffff, 0xfffff00000000000, 0x1ffffffffffff, 0xffc0000000000000, 0x7ffffffffffffff, 0x1f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe000000, 0x3fffffff, 0xfffffff800000000, 0xffffffffff, 0xffffe00000000000, 0x3ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc0, 0x7ff, 0xffffffffffff0000, 0x1fffff, 0xfffffffffc000000, 0x7fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff8000000000000, 0xffffffffffffff, 0xfffffffffffffffc, 0x7f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff8000000, 0xffffffff, 0xffffffe000000000, 0x3ffffffffff, 0xffff800000000000, 0xfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff00, 0x1fff, 0xfffffffffffc0000, 0x7fffff, 0xfffffffff0000000, 0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0000000000000, 0x3ffffffffffffff, 0x800000000000000f, 0xfffffffffffffe00, 0x3fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffc00000000, 0x7fffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x3fffffffffffff, 0xffffffffffffffff], fw [0xa14, 0x282850a141614285, 0x50a14282c2850a0, 0xa1428505850a1414, 0x2850a0b0a1428285, 0xa141614285050a1, 0x4282c2850a0a1428, 0x505850a14142850a, 0xb0a14282850a141, 0x614285050a14282c, 0x2850a0a142850585, 0xa14142850a0b0a1, 0x4282850a14161428, 0x5050a14282c2850a, 0xa1428505850a141, 0x42850a0b0a142828, 0x50a141614285050a, 0x14282c2850a0a142, 0x8505850a14142850, 0xa0b0a14282850a14, 0x1614285050a14282, 0xc2850a0a14285058, 0x50a14142850a0b0a, 0x14282850a1416142, 0x85050a14282c2850, 0xa0a1428505850a14, 0x142850a0b0a14282, 0x850a141614285050, 0xa14282c2850a0a14, 0x28505850a1414285, 0xa0b0a14282850a1, 0x41614285050a1428, 0x2c2850a0a1428505, 0x850a14142850a0b0, 0xa14282850a141614, 0x285050a14282c285, 0xa0a1428505850a1, 0x4142850a0b0a1428, 0x2850a14161428505, 0xa14282c2850a0a1, 0x428505850a141428, 0x50a0b0a14282850a, 0x141614285050a142, 0x82c2850a0a142850, 0x5850a14142850a0b, 0xa14282850a14161, 0x4285050a14282c28, 0x50a0a1428505850a, 0x14142850a0b0a142, 0x82850a1416142850, 0x50a14282c2850a0a, 0x1428505850a14142, 0x850a0b0a14282850, 0xa141614285050a14, 0x282c2850a0a14285, 0x5850a14142850a0, 0xb0a14282850a1416, 0x14285050a14282c2, 0x850a0a1428505850, 0xa14142850a0b0a14, 0x282850a141614285, 0x50a14282c2850a0, 0xa1428505850a1414, 0x2850a0b0a1428285, 0xa14167fffffffff, 0xffffffffffffffff, 0xfffe000000000000, 0x0, 0x7ffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffc00, 0x7fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffc0000000, 0x0, 0xffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0xfffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff800, 0x0, 0x1fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffff000000000, 0x1ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00000000000000, 0x1fffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff000, 0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0, 0x3ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfe00000000000000, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffe000, 0x0, 0x7fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffc000000000, 0x7ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfc00000000000000, 0xf, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff80000, 0xffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff8000000000, 0xfffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000], fw [0xc18, 0x313060c189818306, 0x260c1831303060c4, 0xc1830626060c1898, 0x3060c4c0c1831306, 0xc189818306260c1, 0x831303060c4c1830, 0x626060c18983060c, 0x4c0c18313060c189, 0x818306260c183130, 0x3060c4c183062606, 0xc18983060c4c0c1, 0x8313060c18981830, 0x6260c1831303060c, 0x4c1830626060c189, 0x83060c4c0c183130, 0x60c189818306260c, 0x1831303060c4c183, 0x626060c18983060, 0xc4c0c18313060c18, 0x9818306260c18313, 0x3060c4c18306260, 0x60c18983060c4c0c, 0x18313060c1898183, 0x6260c1831303060, 0xc4c1830626060c18, 0x983060c4c0c18313, 0x60c189818306260, 0xc1831303060c4c18, 0x30626060c1898306, 0xc4c0c18313060c1, 0x89818306260c1831, 0x303060c4c1830626, 0x60c18983060c4c0, 0xc18313060c189818, 0x306260c183130306, 0xc4c1830626060c1, 0x8983060c4c0c1831, 0x3060c18981830626, 0xc1831303060c4c1, 0x830626060c189830, 0x60c4c0c18313060c, 0x189818306260c183, 0x1303060c4c183062, 0x6060c18983060c4c, 0xc18313060c18981, 0x8306260c18313030, 0x60c4c1830626060c, 0x18983060c4c0c183, 0x13060c1898183062, 0x60c1831303060c4c, 0x1830626060c18983, 0x60c4c0c18313060, 0xc189818306260c18, 0x31303060c4c18306, 0x26060c18983060c4, 0xc0c18313060c1898, 0x18306260c1831303, 0x60c4c1830626060, 0xc18983060c4c0c18, 0x313060c189818306, 0x260c1831303060c4, 0xc1830626060c1898, 0x3060c4c0c1831306, 0xc18987fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf800000000000000, 0x1f, 0xffffffffffffffff, 0xffffffffffff8000, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff0000000000, 0x0, 0x3ffffffffffff, 0xffffffffffffffff, 0xf000000000000001, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe00000, 0x0, 0x7fffffff, 0xffffffffffffffff, 0xfffffe0000000000, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe000000000000000, 0x7f, 0xffffffffffffffff, 0xfffffffffffe0000, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffc0000000000, 0x0, 0xfffffffffffff, 0xffffffffffffffff, 0xc000000000000007, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff800000, 0x0, 0x1ffffffff, 0xffffffffffffffff, 0xfffff80000000000, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff0, 0x0, 0x3fff, 0xffffffffffffffff, 0xffffffffff000000, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffff00000000000, 0x0, 0x3fffffffffffff, 0xffffffffffffffff], fw [0x3060, 0xc1c183060e060c18, 0x383060c1c0c18307, 0x60c1838183060e0, 0xc1830703060c1c18, 0x3060e060c1838306, 0xc1c0c18307060c1, 0x838183060e0c1830, 0x703060c1c183060e, 0x60c18383060c1c0, 0xc18307060c183818, 0x3060e0c183070306, 0xc1c183060e060c1, 0x8383060c1c0c1830, 0x7060c1838183060e, 0xc1830703060c1c1, 0x83060e060c183830, 0x60c1c0c18307060c, 0x1838183060e0c183, 0x703060c1c183060, 0xe060c18383060c1c, 0xc18307060c18381, 0x83060e0c18307030, 0x60c1c183060e060c, 0x18383060c1c0c183, 0x7060c1838183060, 0xe0c1830703060c1c, 0x183060e060c18383, 0x60c1c0c18307060, 0xc1838183060e0c18, 0x30703060c1c18306, 0xe060c18383060c1, 0xc0c18307060c1838, 0x183060e0c1830703, 0x60c1c183060e060, 0xc18383060c1c0c18, 0x307060c183818306, 0xe0c1830703060c1, 0xc183060e060c1838, 0x3060c1c0c1830706, 0xc1838183060e0c1, 0x830703060c1c1830, 0x60e060c18383060c, 0x1c0c18307060c183, 0x8183060e0c183070, 0x3060c1c183060e06, 0xc18383060c1c0c1, 0x8307060c18381830, 0x60e0c1830703060c, 0x1c183060e060c183, 0x83060c1c0c183070, 0x60c1838183060e0c, 0x1830703060c1c183, 0x60e060c18383060, 0xc1c0c18307060c18, 0x38183060e0c18307, 0x3060c1c183060e0, 0x60c18383060c1c0c, 0x18307060c1838183, 0x60e0c1830703060, 0xc1c183060e060c18, 0x383060c1c0c18307, 0x60c1838183060e0, 0xc1830703060c1c18, 0x3060e07fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe0, 0x0, 0x0, 0xfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0, 0x1, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff80000000, 0x0, 0x0, 0x3fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff80, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff0000000000000, 0x0, 0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffe00000000, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffc000, 0x0, 0x0, 0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc0000000000000, 0x0], fw [0x3f80, 0xfe01fc07f007f01f, 0xc03f80fe00fe03f8, 0x7f01fc01fc07f00, 0xfe03f803f80fe01f, 0xc07f007f01fc03f8, 0xfe00fe03f807f01, 0xfc01fc07f00fe03f, 0x803f80fe01fc07f0, 0x7f01fc03f80fe00, 0xfe03f807f01fc01f, 0xc07f00fe03f803f8, 0xfe01fc07f007f01, 0xfc03f80fe00fe03f, 0x807f01fc01fc07f0, 0xfe03f803f80fe01, 0xfc07f007f01fc03f, 0x80fe00fe03f807f0, 0x1fc01fc07f00fe03, 0xf803f80fe01fc07f, 0x7f01fc03f80fe0, 0xfe03f807f01fc01, 0xfc07f00fe03f803f, 0x80fe01fc07f007f0, 0x1fc03f80fe00fe03, 0xf807f01fc01fc07f, 0xfe03f803f80fe0, 0x1fc07f007f01fc03, 0xf80fe00fe03f807f, 0x1fc01fc07f00fe0, 0x3f803f80fe01fc07, 0xf007f01fc03f80fe, 0xfe03f807f01fc0, 0x1fc07f00fe03f803, 0xf80fe01fc07f007f, 0x1fc03f80fe00fe0, 0x3f807f01fc01fc07, 0xf00fe03f803f80fe, 0x1fc07f007f01fc0, 0x3f80fe00fe03f807, 0xf01fc01fc07f00fe, 0x3f803f80fe01fc0, 0x7f007f01fc03f80f, 0xe00fe03f807f01fc, 0x1fc07f00fe03f80, 0x3f80fe01fc07f007, 0xf01fc03f80fe00fe, 0x3f807f01fc01fc0, 0x7f00fe03f803f80f, 0xe01fc07f007f01fc, 0x3f80fe00fe03f80, 0x7f01fc01fc07f00f, 0xe03f803f80fe01fc, 0x7f007f01fc03f80, 0xfe00fe03f807f01f, 0xc01fc07f00fe03f8, 0x3f80fe01fc07f00, 0x7f01fc03f80fe00f, 0xe03f807f01fc01fc, 0x7f00fe03f803f80, 0xfe01fc07f007f01f, 0xc03f80fe00fe03f8, 0x7f01fc01fc07f00, 0xfe03f803f80fe01f, 0xc07f007fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffc00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffe0000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0x1fff80007ffe0, 0x3fff0000fffc00, 0x7ffe0001fff8000, 0xfffc0003fff0001f, 0xff80007ffe0003ff, 0xf0000fffc0007ffe, 0x1fff8000fffc0, 0x3fff0001fff800, 0x7ffe0003fff0000, 0xfffc0007ffe0001f, 0xff8000fffc0003ff, 0xf0001fff80007ffe, 0x3fff0000fffc0, 0x7ffe0001fff800, 0xfffc0003fff0001, 0xfff80007ffe0003f, 0xff0000fffc0007ff, 0xe0001fff8000fffc, 0x3fff0001fff80, 0x7ffe0003fff000, 0xfffc0007ffe0001, 0xfff8000fffc0003f, 0xff0001fff80007ff, 0xe0003fff0000fffc, 0x7ffe0001fff80, 0xfffc0003fff000, 0x1fff80007ffe0003, 0xfff0000fffc0007f, 0xfe0001fff8000fff, 0xc0003fff0001fff8, 0x7ffe0003fff00, 0xfffc0007ffe000, 0x1fff8000fffc0003, 0xfff0001fff80007f, 0xfe0003fff0000fff, 0xc0007ffe0001fff8, 0xfffc0003fff00, 0x1fff80007ffe000, 0x3fff0000fffc0007, 0xffe0001fff8000ff, 0xfc0003fff0001fff, 0x80007ffe0003fff0, 0xfffc0007ffe00, 0x1fff8000fffc000, 0x3fff0001fff80007, 0xffe0003fff0000ff, 0xfc0007ffe0001fff, 0x8000fffc0003fff0, 0x1fff80007ffe00, 0x3fff0000fffc000, 0x7ffe0001fff8000f, 0xffc0003fff0001ff, 0xf80007ffe0003fff, 0xfffc0007ffe0, 0x1fff8000fffc00, 0x3fff0001fff8000, 0x7ffe0003fff0000f, 0xffc0007ffe0001ff, 0xf8000fffc0003fff, 0x1fff80007ffe0, 0x3fff0000fffc00, 0x7ffe0001fff8000, 0xfffc0003fff0001f, 0xff80007fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffffe, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], fw [0x3fff, 0xfffe00000007ffff, 0xffc0000000ffffff, 0xf80000001fffffff, 0x3ffffffe0, 0x7ffffffc00, 0xfffffff8000, 0x1fffffff00000, 0x3ffffffe000000, 0x7ffffffc0000000, 0xfffffff80000001f, 0xffffff00000003ff, 0xffffe00000007fff, 0xfffc0000000fffff, 0xff80000001ffffff, 0xf00000003ffffffe, 0x7ffffffc0, 0xfffffff800, 0x1fffffff0000, 0x3ffffffe00000, 0x7ffffffc000000, 0xfffffff80000001, 0xfffffff00000003f, 0xfffffe00000007ff, 0xffffc0000000ffff, 0xfff80000001fffff, 0xff00000003ffffff, 0xe00000007ffffffc, 0xfffffff80, 0x1fffffff000, 0x3ffffffe0000, 0x7ffffffc00000, 0xfffffff8000000, 0x1fffffff00000003, 0xffffffe00000007f, 0xfffffc0000000fff, 0xffff80000001ffff, 0xfff00000003fffff, 0xfe00000007ffffff, 0xc0000000fffffff8, 0x1fffffff00, 0x3ffffffe000, 0x7ffffffc0000, 0xfffffff800000, 0x1fffffff0000000, 0x3ffffffe00000007, 0xffffffc0000000ff, 0xfffff80000001fff, 0xffff00000003ffff, 0xffe00000007fffff, 0xfc0000000fffffff, 0x80000001fffffff0, 0x3ffffffe00, 0x7ffffffc000, 0xfffffff80000, 0x1fffffff000000, 0x3ffffffe0000000, 0x7ffffffc0000000f, 0xffffff80000001ff, 0xfffff00000003fff, 0xfffe00000007ffff, 0xffc0000000ffffff, 0xf80000001fffffff, 0x3ffffffe0, 0x7fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 5 => 52
  | 6 => 307
  | 7 => 324
  | 8 => 73
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfdaccfebfb847c6a, 0xfafa5e23edbb8986, 0xe4aa7249e45710f5, 0xe3ca65d3d5641629, 0xcc9a22c1c528f61c, 0xbdf48d1cba0d3be6, 0xb7d97018b6a210cf, 0xb5099c3fb3249181, 0xb2986730ad0cc1fb, 0xac4f759f9d7db15e, 0x9857f3eb8ff078b0, 0x8f63cd8e8df848a5, 0x8cbda3fa85207d15, 0x8493d1f3760f7668, 0x6ef324016372d7d3, 0x5f0b6f475ee23bed, 0x5b3d451058a2dc38, 0x517e94544cf0538d, 0x454dce014316bf86, 0x40ff999a3f566228, 0x3921600b3514b7f6, 0x1b21f9f3125b2566, 0x1128132b109b6809, 0xe77b3850ca332cb, 0xc4fc9a40bd577a5, 0x7b1f23c0710a38a]]
def HTl6 : List ℕ := [fw [0x316cab7b30f486e9, 0x30ead5142e5a8844, 0x2daf26712d85b9de, 0x2ca337c82bf591d6, 0x2bd483d22bca1ad7, 0x2b16d71e2a56fbc3, 0x2908d03528c3d259, 0x286f752b27e2ca09, 0x27b4a34826d10a3f, 0x26064b5023c45ad1, 0x238b557a234c45e7, 0x230cfd7f222be641, 0x22238d942187fa3b, 0x215427761e02d3b1, 0x1d306e231b2fb860, 0x1af8125f1af8078a, 0x1ae0b8bc19b14872, 0x1902377918473a87, 0x15d8b1a1148e8780, 0x14751c30136fa7ef, 0x12b910021228f8f5, 0x1128132b0f1eb7a2, 0xef323960c757a20, 0xbe8cefe0bdb5105, 0xb3e503c0b2b816d, 0xa27138a08ee2868, 0x8bba2e407e0b5c0, 0x783c393078185e2, 0x63344e50555cf30, 0x49b224d040e772b, 0x38b815201d51587, 0xf80a7600afd1cd], fw [0x68e2d98f67cf1061, 0x67b8944966f72f69, 0x66d794e9666a8447, 0x64b39fd4621ba881, 0x6174225760b4fa2e, 0x6094a5b860221387, 0x5fea41805fcade4c, 0x5eabc7915d5b7d3e, 0x5c1e44585bc8f7dc, 0x573de6c756738997, 0x55d9d266555217ec, 0x5339c0e3523824fc, 0x51de4f0451ccbc4b, 0x506c51414f8a9e5c, 0x4efdf33a4ecfde53, 0x4abf0ec94a561389, 0x459a5aeb44862caa, 0x43fdca7243a0ff7e, 0x438b449142ad5f50, 0x4286602b421fac90, 0x4112c95040d1c67d, 0x3f2a4b643dda0111, 0x3ce2ba2b3b9c587f, 0x3b36c16a3b0fad5d, 0x3a798e8c3a66a3a0, 0x39bc6cc338f31afd, 0x38666fdb37fc839e, 0x374abffd373a86b5, 0x358ecbeb3406c75b, 0x338ffb7332b0e5c2, 0x32aad404329f36b9, 0x324b401e32243aa0], fw [0xa15640709e9f8b39, 0x9ce9b8459ac5e150, 0x9967695599598982, 0x9948ef0d99081235, 0x98ffa7d796f43bf4, 0x96be2bd3963180b1, 0x95baed5a94a74265, 0x94a6ad15945b1e1f, 0x943db617933d81b5, 0x92ee56fa907bf698, 0x8ff078b08fe5dde0, 0x8f0a4c298d809218, 0x8b7af44d8b29686e, 0x8a9cbd4c89d91e1b, 0x896d6f8c894c72f9, 0x886d861a884443f0, 0x873a1076872702fc, 0x86aa0565863a8601, 0x8622421f85207d15, 0x83050e8882799e84, 0x822b63f180f59e84, 0x7f77bc007e5a4689, 0x7e4a5d287dbdb206, 0x7d97b20b7d8eb2c8, 0x7ce9f21e7cc52dda, 0x7c5d46fc78f7c1a2, 0x77acdbdd73b3c052, 0x72b7b4aa723157c2, 0x7052f2f66d69d7c9, 0x6d5ee09c6a408af6, 0x69a06ceb696d987f, 0x69266f5968fd4f9e], fw [0xd973917fd917640a, 0xd8f30400d81d816b, 0xd6adfa1fd3c047c5, 0xd2746a78d219fa99, 0xd09521d0d08f7769, 0xceb56a7bce2a80fb, 0xcd9dd5d9cc98c896, 0xcc2db944cbd52018, 0xca047025c939f0d5, 0xc7dfe64bc4c2403f, 0xc2552754c0765d11, 0xbcd85829bab83df1, 0xb94a0a02b92d7cda, 0xb89c053eb8907640, 0xb7dd3287b7257140, 0xb724de3fb6c66661, 0xb6c4e923b64d818a, 0xb5c0121db4e1f699, 0xb488abccb3b7b153, 0xb37f9ea5b32b0631, 0xb3023f4ab2754ae7, 0xb27017feb236764d, 0xb10816a5b0390983, 0xae21e397ad733f61, 0xad698e70ad55af32, 0xad3c97fead020e45, 0xace6943fac5e5af5, 0xac5b214bac026c79, 0xabf4ed88aaee068a, 0xa98ba399a432da6b, 0xa418eaa8a1c18163, 0xa1ace01ea1864dab], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff56e2f0, 0xfe6dcb65fdb10831, 0xfda95399fd12c2ad, 0xfc86178bfc7d0daf, 0xfc2e9567fbf1d449, 0xf9ed2305f9c10e02, 0xf73e0541f64c6f35, 0xf425019df23faa59, 0xefdd5877efb0a358, 0xef9d3b70ee678691, 0xedf02194ecf3fdee, 0xec6752ccec33ba8c, 0xeb120963eab8a717, 0xe990491fe8ff6898, 0xe88f1566e8334754, 0xe8026a44e7d49d30, 0xe7c991bbe7ac808d, 0xe7a419fae71f56af, 0xe6b1c8b3e4ed2f4c, 0xe45710f5e260a8ef, 0xe1bbc5bfe1ac55d3, 0xe159adfddf7b37ec, 0xdf616eb3de259094, 0xdc70581cdbaa8adf, 0xdb9566eddb7753cd, 0xdab502f4d97faf22]]
def HTl7 : List ℕ := [fw [0x3bb378e03b9c587f, 0x3b4ccafd39bb1298, 0x38f76a1a38f31afd, 0x38666fdb3726ba27, 0x35fdeec73580e376, 0x3502304d34c82657, 0x343eb85e3349ea93, 0x32b0e5c230f26ea0, 0x2dabc9812d98a713, 0x2bbc7e302a62e453, 0x286f752b26964749, 0x263594e2257c1008, 0x24e36b8e236fcb8c, 0x228845592024894c, 0x1fbc39331f9794e9, 0x1f58c04f1ca119f9, 0x1b2a27761a958963, 0x1a8bd8721a77a22b, 0x1a5ee2001a245847, 0x1a08de4118c39445, 0x1810508c16587ca3, 0x14934ee113c86e66, 0x1155246d113b34aa, 0xfc283250f0762dd, 0xee3cb650cb4f8c9, 0xc9582a40c757a20, 0xbcdf3560924b5d4, 0x7e82b5207d77c68, 0x621f1d9049b224d, 0x2e28099017d6821, 0x16000190069215d, 0x541f9a0010a0fc], fw [0x640ad58c6380741e, 0x637e2a6a6270c8f2, 0x61474b9f5fc78b70, 0x5f64c0515f61f45b, 0x5f3ae04e5f36188a, 0x5d88bd485cfede61, 0x5cd2ed5a5cbf8572, 0x5c9a61905b89d093, 0x5b5b03455b0214ef, 0x5a4a15d25a1647f0, 0x5a0ab8f259899cce, 0x5985563557daf119, 0x574dbcdc55b15f68, 0x5524b44654f6e732, 0x54ebdbbd54ceca8f, 0x5441a0b153d412b5, 0x53bd5b4e53802474, 0x5311929c52d7a761, 0x4fa707ae4f8a9e5c, 0x4f43e59e4e7bf7ff, 0x4d1b8cf54cebe7ba, 0x4c9d81ee4c83b8b5, 0x49eb570c4992a21e, 0x4922e53a48ccd4e1, 0x48999dcf47b93e69, 0x4793a2df46a1f924, 0x46154e02460343ed, 0x45ca9d2943d04421, 0x43b58c833f96b47a, 0x3f3c449b3ee9e036, 0x3ee961843e2c3af5, 0x3c4024023c34065f], fw [0x8e7671738dcb9fdc, 0x8b29686e8a5c78b1, 0x8a52b82089d91e1b, 0x8852025d881a5c5c, 0x880302b986d3926f, 0x8637fce986248176, 0x83e94c2a82fafb9e, 0x81b0d17d8036fb23, 0x7ffc3cee7fdb59ff, 0x7f4b42f27f1e025d, 0x7ecddaa77e4a5d28, 0x7dbf3d637da4da38, 0x7ce9f21e7c41019f, 0x7c156d937a4097ca, 0x7997c41d790b18fb, 0x78fd9b0277b2f30f, 0x77495d8776b0846e, 0x765f0ecf762470ad, 0x75ddece175c1a58e, 0x74bc2d3b74a60d90, 0x748d48df73558ee2, 0x70e2889870adcb4f, 0x70732d2d704a8c00, 0x7048a0996ffa5a6e, 0x6e81467a6e54ab66, 0x6dd21bca6c792cf2, 0x6b103f7b6ad35233, 0x6a44386e699f57b1, 0x69141e4b68a7ad96, 0x670f6d0766f72f69, 0x66e358046627d2ba, 0x6533a51764abeaf4], fw [0xbf009901be7358e5, 0xbd929c46bd8e9b3e, 0xbcace859bc724a37, 0xbc203d37bbe59f15, 0xb93fb7a5b6320e6b, 0xb63014fcb3b7b153, 0xb2bca4e8b213cd56, 0xb1a876a7b120146f, 0xb0c3497bb0c04866, 0xb0ad8e8eafcfa94d, 0xad733f61accf7f2d, 0xabeea465aa050428, 0xa9b149f9a8bea27c, 0xa831f75aa79bd889, 0xa788ed9da61564fa, 0xa60eb3dca588b9d8, 0xa5594bc5a45cd0b2, 0xa3be6291a32c60f9, 0xa26daa0ba25d56d6, 0x9fd32fbf9fabf07f, 0x9f68943b9f46849d, 0x9e8ef5789e5c1bd2, 0x9e0d1f119e019013, 0x9ce331bc9af35ce4, 0x9ad1706e9a0b34d8, 0x98f6cdcf96c73c36, 0x96be2bd3961c93a6, 0x95e61c569591bf28, 0x95254e7395051406, 0x93f3543c92925129, 0x90ad9f77909d14d8, 0x902f477c8ff4a95a], fw [0xf8a10ffdf869708e, 0xf71edf9ff68fb989, 0xf5f24a73f528f192, 0xf4fef16ef4ee5370, 0xf12a1740f04106f3, 0xef9be881ee17e881, 0xecf3fdeeecabf274, 0xeab9fc08eab0fcc5, 0xea765ea3ea0c3c1b, 0xe9e777d7e97f90f9, 0xe955b52fe6e8e331, 0xe6c8421ee4cf25da, 0xe16bcd42e13aabb5, 0xdf53a1bfde916e33, 0xde04c311dd753cf3, 0xdcccb827da8c21c6, 0xd97faf22d84f38f8, 0xd6c2b6e8d68fe27c, 0xd648b956d4f15a5e, 0xd4ccbd1fd447afd4, 0xd4197966d38cce44, 0xd309cd96d2ea4d36, 0xd27b7791d1778a00, 0xcfdb27a9ceb3675f, 0xce966c54ce2a80fb, 0xce0dc861cdd7442b, 0xcdb6efb5cd445d84, 0xc8eb41d9c506335e, 0xc4631c92c46030c4, 0xc395d394c2fc1c63, 0xc0e7346cbf5a6ef9, 0xbf4f9ba8bf1b87b9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfd12c2adfd0c2cdc, 0xfc826ef5faa2dc15]]
def HTl8 : List ℕ := [fw [0xdd6aea96dd1ca46b, 0xd8328978d5c9f793, 0xd4197966d255ef14, 0xd12d1f89d0a2be1b, 0xd0a07467cce9d56d, 0xcc586287c9bcab8d, 0xc8245eecc76c5fcf, 0xc0a26e71bcc951ab, 0xbcace859bc724a37, 0xba3dd6f2ba0e31b7, 0xb6452f37ac0c2a33, 0xab4e84f2a9626dff, 0xa8bea27ca61564fa, 0xa588b9d8a2a32d73, 0xa1ea7054a161025b, 0x9fd32fbf9591bf28, 0x93b89146929e5a05, 0x9205b58b8cde8330, 0x89c363f6837ac6a0, 0x81b598de7c29acda, 0x7997c41d78f03d53, 0x7646ffd174f9c665, 0x7004ca966a2e76de, 0x65c359ff63149475, 0x5fc78b705a1647f0, 0x5677ff3153ea8c20, 0x4e8e174446a1f924, 0x400c97383c402402, 0x38f31afd2354586d, 0x1a95896316d393fb, 0x104eaafb0f8ff40d, 0xf7fa0d802479875], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffdbf5ed5, 0xf35a46e6eac72435, 0xea0c3c1be4d53d0c, 0xe346baaae1de7738, 0xde916e33de04d295]]
def NB : ℕ → ℕ
  | 5 => 1
  | 6 => 5
  | 7 => 6
  | 8 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 5 => 0x710a38a
  | 6 => fw [0xd97faf22, 0xa1864dab68fd4f9e, 0x32243aa000afd1cd]
  | 7 => fw [0xfaa2dc15bf1b87b9, 0x8ff4a95a64abeaf4, 0x3c34065f0010a0fc]
  | 8 => 0xde04d29502479875
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0x9a100002a3, 0x5200a720400ab102, 0x15102000e30100, 0xa53500059325004d, 0x3540015104003535, 0x400fe35000713510, 0x233400015101004, 0x2351002b33000163, 0x300036350004e320, 0x55351000022000, 0x8d35000273130033, 0x3410005350000435, 0x1010d100000f3400, 0x65350005e341009, 0xd352002431400653, 0x30002f3050010330, 0x2b34000cd35100, 0x483500088330003d, 0x331001b320002235, 0x100e635000103200, 0x151030069340001, 0xc3500048330002b3, 0x5000262030094305]]
def PTl6 : List ℕ := [fw [0x5120400b130600, 0xa710500cb6500016, 0x350012a35000a023, 0x5f36100863600, 0x123510017340000, 0xe26000eb701006e3, 0x60002b000002b103, 0x7036000c536501, 0xe10000bb34000a7, 0x603000e205000c75, 0x300aa10000533620, 0x5a70200bf361004, 0x9362003e60300b93, 0x6200841040002360, 0xb7352009926000, 0xb4365001b3500084, 0x650003426000aa75, 0x400023500031a200, 0x2b60300aa354003, 0x23620076360000c0, 0xc102005a604, 0xcb65200bdb5000, 0x9f35400163300036, 0x36000bd100008936, 0x20033330000c1050, 0xb93600006000000, 0x6101005a105001f3, 0x600132350002b713], fw [0x70350003e60200, 0xf4104003a10300ad, 0x360003910300ec36, 0x11036000eb1050, 0x31104005a100005, 0x736000bab0500d03, 0x5000bd10100ba102, 0x104361006932000, 0x16340002b10500eb, 0x7410057330010e60, 0x3005120500da3610, 0xaa101000c652002, 0x3302003975300533, 0x6000cb104008f362, 0xdb36100f136200, 0x31b50006e35000dd, 0x3300056260011a35, 0xa7b2000292600, 0x1b36000bd10400b, 0xa1040042360000b3, 0x1002c313003e102, 0xc103002726001, 0x4310000083100039, 0xaab5400ce36, 0x1005a60300253500, 0xcc3620104351003, 0x100000a435000061, 0x300aa1030031102], fw [0xebb01000336200, 0xbd7500009361003e, 0x10100c3360001836, 0xba10000073650, 0xa1350003a100003, 0x91010031b1000303, 0x4101253500004365, 0x335200b036000, 0x326003110100a7, 0x35000bc350004e35, 0x11f105002b7020, 0x1e3500019351004, 0xa201011f10000ba1, 0x1000936000b9350, 0xf4101008030400, 0x29204002b102001d, 0x3600006350004930, 0x400a0250010e1050, 0x8626100f1360006, 0x4360000f22000193, 0x31003e704005a101, 0x3a651006d30400, 0x7d26100c3340006d, 0x36000e336000de35, 0x1026000913040, 0x11831200a1360000, 0xc101003e10401143, 0x6101143410111361], fw [0x40362010e60200, 0x3f36200061020037, 0x32000de360000836, 0x3336000fc3400, 0x5f260011a360000, 0x13210039751002b7, 0x500f1340003b365, 0x38354006435000, 0x3536500841010025, 0x360000c104012536, 0xf410000f73040, 0x4f3510006104001, 0x83610017360006e3, 0x300006750005d341, 0xdd360002636500, 0x5330300e3350006f, 0x360001e360002a23, 0x1936100243650, 0x1636000c3330002, 0x13250012361001b3, 0x4000de340001e365, 0x1d362005a10200, 0x1b36500113620019, 0x36500b2360000610, 0x512300006b500, 0x1736500bb360001, 0x33650012365000f3, 0x65000c7510030361], fw [0xc7, 0x500029362008a365, 0x110350001230101, 0x2c34000883160084, 0x751000c754003e10, 0x8332600b23500, 0x1c362007b365007, 0x832500c3350003e7, 0x500143610070365, 0x97350001430100, 0x39104005d36100ca, 0x350002a260001f34, 0xf4b0500663650, 0x5b2300039750005, 0xe260002d30300623, 0x2600bf3600061326, 0x31105000e36200, 0xbd3500049360004f, 0x3610061306005836, 0x5003635000512600, 0xd73500027361005, 0x36500ad350004f3, 0x6500a71020001301]]
def PTl7 : List ℕ := [fw [0x8102000f36100, 0xa70600207040030, 0x2700007000000710, 0x1003333000081060, 0x86120045b40000, 0xf7130007e41000f1, 0x300071050005106, 0x42260000e10200, 0x8765000b3720007, 0x7540007f420007f0, 0x1000740300075040, 0x21a200041661004, 0x57030007f53001a3, 0x7000343500008a61, 0x7e02000027000, 0xc270000b3600020, 0x603000a103000510, 0x20045750003b6610, 0x7e420007e54000, 0xeb540021b3000457, 0x4000081030007f12, 0x2f7130007f0200, 0x3b1040007102000f, 0xb6100074050045b5, 0x1022100201000, 0x453500007505004, 0x51000002303002e6, 0x61000ab61003f370], fw [0x74010007f5100, 0x7501000f7610006, 0x370000f000004326, 0xb303000f1020, 0x7e430034360000, 0xa1060003370000e7, 0x65000f612000e660, 0x463600007e1300, 0x8614000e000002d, 0x370000e101000f10, 0x6001f270000a7130, 0x373700025760003, 0x1270000a70500343, 0x700012270000e106, 0x7500000750300, 0x510500087640007, 0xf130007753000f76, 0x500463400007e510, 0x87130024350002, 0xb2700007e04001d3, 0x710007f410044270, 0x5103003025000, 0x93600004302000a, 0x10200123720007e0, 0x30021b5000013600, 0x143700022370000, 0xfa61001037200087, 0x1400080000032360], fw [0x5b50000f10400, 0x535000302600027, 0x6030045360000a60, 0x2000e10300013400, 0x422700007e53000, 0x51000046370003b6, 0x6000232700008662, 0x2e6600021a1000, 0x20602000a101002e, 0xb500005330002337, 0x20007e5200076510, 0x177650035370001, 0xf260001700000171, 0x1002f6030007f32, 0x44230001a36000, 0xf764000f1010024, 0x370002e650000810, 0x1000a10400442500, 0x171060007404000, 0xe763000e10500333, 0x60000f6140007f43, 0x3f360002a30700, 0x207120017760000f, 0x7140005b30000810, 0x4004327000177630, 0x75020027100000, 0x7103000b37000416, 0x500007f52000a614], fw [0x1370001a35000, 0xf1000017661001c, 0x3020026105002576, 0x2002510500276140, 0x63650021106000, 0x5360000237000171, 0x4000a6030021b40, 0x33340000576500, 0x45b60002c2700005, 0x3650002372002010, 0x6000a70400043710, 0x163020025765001, 0x7102001d27000003, 0x1000243600025000, 0x7f04002f60200, 0xf66200033260002, 0x3620001362002100, 0x22350002b2600, 0x21101002b203000, 0x7f50000e66100457, 0x60001b3700044260, 0x1a340000810000, 0x3c37000023600007, 0x1000006350003337, 0x1130200003650, 0x201020005b40000, 0xe1040005a2000087, 0x1500177620017105], fw [0x7f54000576000, 0x6360000a1000007, 0x400002f105000f76, 0x2e105000a7120, 0x81050044240000, 0x51010007104002b2, 0x500027704002f101, 0x2e103002666000, 0x3230400372710007, 0xe12001f250000871, 0x20032370000b3260, 0x271060018270002, 0x61040025104003f3, 0x400087610005b60, 0x8361002110500, 0x2710400093700009, 0x3400027602002d36, 0x5b6500261020, 0x25102002e763000, 0x93260007e5000087, 0x6000057500007e01, 0x5104000775000, 0x201050021103002f, 0x100002d3500021b6, 0x41b5000223600, 0x1a3300020104000, 0x57300033350002b2, 0x400416600027101], fw [0x45340000f7, 0x120007f03000a105]]
def PTl8 : List ℕ := [fw [0xe520000f3200, 0xf5200005010000, 0x1020000f61000040, 0xf6000005000, 0x4050000e32000, 0xe500000e020000e, 0x4200005020000f02, 0x762000010500, 0xe600000f410000, 0xf300000e650000f4, 0x2000040400007650, 0x100000, 0xe400000f510000e, 0x3000001060000763, 0xf31000040200, 0x5030000f620000, 0xe640000e310000e6, 0x30000f0100001010, 0xf650000406000, 0xe5400005060000f, 0x500000f630000f54, 0xb54000010300, 0xe010000f400000, 0xe5300007640000e5, 0x1000075400003540, 0xe210000661000, 0xf640000f530000e, 0x430000e410000401], fw [0xf430000e620, 0xe610000660000, 0xf21000050500005, 0x400001040000403]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 4071 (Sgen 4071 9 xsT PT) NN (idxGen NB HB HT) id poolT s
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
theorem h_5_48_4 : span (Z 5) 4 48 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_0_52 : span (Z 5) 52 0 = true := @span_join (Z 5) 48 0 4 j_5_0_48 h_5_48_4
theorem z_5 : span (Z 5) 52 0 = true := j_5_0_52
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
theorem h_6_300_7 : span (Z 6) 7 300 = true := by decide +kernel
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
theorem j_6_288_19 : span (Z 6) 19 288 = true := @span_join (Z 6) 12 288 7 h_6_288_12 h_6_300_7
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_115 : span (Z 6) 115 192 = true := @span_join (Z 6) 96 192 19 j_6_192_96 j_6_288_19
theorem j_6_0_307 : span (Z 6) 307 0 = true := @span_join (Z 6) 192 0 115 j_6_0_192 j_6_192_115
theorem z_6 : span (Z 6) 307 0 = true := j_6_0_307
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
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_36 : span (Z 7) 36 288 = true := @span_join (Z 7) 24 288 12 j_7_288_24 h_7_312_12
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_132 : span (Z 7) 132 192 = true := @span_join (Z 7) 96 192 36 j_7_192_96 j_7_288_36
theorem j_7_0_324 : span (Z 7) 324 0 = true := @span_join (Z 7) 192 0 132 j_7_0_192 j_7_192_132
theorem z_7 : span (Z 7) 324 0 = true := j_7_0_324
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
theorem h_8_72_1 : span (Z 8) 1 72 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_24 : span (Z 8) 24 24 = true := @span_join (Z 8) 12 24 12 h_8_24_12 h_8_36_12
theorem j_8_48_24 : span (Z 8) 24 48 = true := @span_join (Z 8) 12 48 12 h_8_48_12 h_8_60_12
theorem j_8_0_48 : span (Z 8) 48 0 = true := @span_join (Z 8) 24 0 24 j_8_0_24 j_8_24_24
theorem j_8_48_25 : span (Z 8) 25 48 = true := @span_join (Z 8) 24 48 1 j_8_48_24 h_8_72_1
theorem j_8_0_73 : span (Z 8) 73 0 = true := @span_join (Z 8) 48 0 25 j_8_0_48 j_8_48_25
theorem z_8 : span (Z 8) 73 0 = true := j_8_0_73
set_option maxRecDepth 1000000 in
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 10 ≤ t := by
  refine prove_base 7 4071 9 fT rowsT xsT poolT NN NB HB HT PT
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

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩], 16⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94981__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_94981__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159950224243298499265237855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159950224243298499265237855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94981__k10.upper, PEqualNP.Outside.V_meta_94981__k10.lower⟩
