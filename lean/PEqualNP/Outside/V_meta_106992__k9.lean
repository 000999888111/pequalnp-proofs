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
namespace PEqualNP.Outside.V_meta_106992__k9
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (0xfffffffffffe0000) 64) 0xfffc000000000000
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
def rowsT : List ℕ := [17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 80, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 52, 56, 112, 51, 53, 57, 113, 96, 81, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 81, 82, 84, 88, 112]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x399, 0x99999bc33333332c, 0xcccccc8333333337, 0x8666666659999999], fw [0x5e1, 0xe1e1e047c3c3c3cf, 0xf0f0f03c3c3c3c0, 0x78787879e1e1e1e], fw [0x9fe, 0x1fe008bfc03fc0f, 0xf00ff003fc03fc00, 0x7f807f81fe01fe0], fw [0x11ff, 0xfe000113fffc000f, 0xfff00003fffc0000, 0x7fff8001fffe000], fw [0x3eaa, 0xaaaaabfd5555554f, 0xfffffffc00000007, 0xf80000001fffffff], fw [0x2155, 0x555557fffffffff5, 0x5555550000000007, 0xffffffffe0000000], fw [0x3fff, 0xfffffe22aaaaaaba, 0xaaaaaafffffffff8, 0x0]]
def NN : ℕ → ℕ
  | 2 => 6
  | 3 => 94
  | 4 => 412
  | 5 => 897
  | 6 => 523
  | 7 => 82
  | 8 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe1bb50c0cd319d80, 0xafe50483725a3248, 0x53d77c932e61dff5]]
def HTl3 : List ℕ := [fw [0xa9ce63fea4b8a981, 0xa0ddd9ce9f9a93e7, 0x9dbf45079b890544, 0x9667007495615a53, 0x94cb8f9a92e7104a, 0x91ddd0c19131ed08, 0x8fc0c45a8f68ba4e, 0x8690a2c1860b8247, 0x83824ff97fd3dc75, 0x7b3984f0798f6530, 0x787a83da75aa4f93, 0x746130be73c7c9e3, 0x725a324870762906, 0x6b955bcc6b269cd0, 0x62ef6c0d60a9a3cd, 0x5f0e9fec5d2f3550, 0x5cd88ba45c160c19, 0x5b6076cd59b2423e, 0x53822bfb522128ee, 0x48a26f2646e57eaa, 0x4239c6454159c150, 0x3ffd3ed03f460b16, 0x3e9d01973d82ea94, 0x375a8abd37543638, 0x300cad2d20b063e3, 0x1c652e7f1a5937fc, 0x19d8236816ac1ba9, 0x1248c2e211fab1ac, 0x1129307a0fed3885, 0xd93bf290cfdab1c, 0xc7be25b06b23ec3, 0x308e8fe02504f5b], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf8b923adf7a5c68a, 0xf79321e2ec924756, 0xe71fae2ae6dd2e83, 0xde8a0c83ddf4bf68, 0xddafbc95dc16c0d0, 0xd9e4f04ed746ca88, 0xd62a4848d627605e, 0xd5f328d8d51d748a, 0xd451d861d3c78b53, 0xccf0c822cbee26ca, 0xc8f25f23c6b9b31a, 0xc0f52eedbfdbad8f, 0xb7d4b9c5b2fa0de7, 0xb06e6787afb9bf1d, 0xacf49e3eabcb299e]]
def HTl4 : List ℕ := [fw [0x27a55b3d2660f456, 0x2634d99f257c6e0b, 0x230be4ca2240ed06, 0x206cf47b206c9d15, 0x204a2ea12022c5bd, 0x1f4604111e788af7, 0x1d3b7a8c1d20158c, 0x1b416daa1b0a4e3a, 0x1aa1dfcd1a9cae18, 0x1a2283b0178d5bcd, 0x176704091673da6f, 0x163f05e415e52e38, 0x15cc7ed713dd27cc, 0x13ac1f9512687d81, 0x124a2ff81234842e, 0x114ad1fd11054c2c, 0xf45a16a0e98f056, 0xe5e77360cee689f, 0xc9517250bc8b1a8, 0xb9969220b90cf08, 0xaca5e400a0fef06, 0x846da1207988e8d, 0x6df0054066f2b2b, 0x651ebfd064073bf, 0x62f60dd05f9eec1, 0x53e741a04e3c67c, 0x4448bce03faa124, 0x3b3000d0367a537, 0x27f6d9c02761b26, 0x25e59020244c8ff, 0xffce5f00e0b288, 0x67de8200404a78], fw [0x4c233d0d4be1006e, 0x4bc8cdb74b457c9f, 0x4a1d574d4a0d9c7c, 0x4910f160485d4aa2, 0x4805a7b647a15674, 0x478a4d9a4551c0ab, 0x4378a20e434dd112, 0x434c6cac41fb3763, 0x4155ca9940b801af, 0x40a1dd1f407b63c9, 0x3f900c053f3c9d92, 0x3f0d367b3ee10999, 0x3ee0a4db3ea3cbcb, 0x3e6d570d3dbad13d, 0x3c6404463c214c59, 0x3ba2bb513b338abd, 0x3afd67613a53b8d8, 0x3828341237c489ca, 0x375d1fd036876e36, 0x34f9f40534f6e560, 0x34ef3376329b2d5d, 0x328a90103233caf8, 0x3145d40e30e95d7c, 0x30b7fec630b549bb, 0x2e4e6d752e25c30f, 0x2e059eec2d88b677, 0x2d069ddd2cae0904, 0x2c8fbc122c6a2760, 0x2bb5a16a2b763ab4, 0x2a6e8d8e2a66a98c, 0x291f6e0a28c0d19b, 0x28363adc282ef210], fw [0x7cb2d3c97c881bd3, 0x7c4b62667c06f010, 0x7a9aa4f07a5e5bbe, 0x7a5307e179b2158f, 0x793a14987910849f, 0x76ef87957643fa03, 0x76046833756c1e18, 0x74b150f3729b8747, 0x7197aa7d70e0854f, 0x6ffc460e6f58a4f4, 0x6edd55456e79d0b2, 0x6e4606ce6d2b59f0, 0x6cade13d6c9d6747, 0x6bdc6a626b7e336c, 0x6b25e0c66a6a0198, 0x6925510b68959d5b, 0x67f1aee2675593a3, 0x6725536165b6b47c, 0x635f7f8e6359f33d, 0x632daf0762b5e8c5, 0x620b394261a43779, 0x610e5bda5e444767, 0x5e1868a95dfcc32d, 0x5df89e395d2f3550, 0x5c9c2c1d5c733814, 0x5c14351a5b4b2c0e, 0x5b0910a95a68bce1, 0x59684acd5269883d, 0x51f3717f51b3383e, 0x50af502750027390, 0x4e989fc34e72109b, 0x4e2b4ec24d153a5a], fw [0xa4a044d0a49db855, 0xa42b7067a2d364a3, 0xa2839b06a0f16d8d, 0xa0e638c6a05e8224, 0xa031f084a01c00f9, 0x9f90cb409f3a9c01, 0x9e7899df9e326c77, 0x9c4cdd289b5a00f3, 0x9a8ec2259a84a42c, 0x9a7c7b72997fb280, 0x9969204f98f42916, 0x97f1ee2b956f80eb, 0x92b72de8925e1a1b, 0x921a7b04916d5526, 0x914dd4d59051651a, 0x9027558a90111bd3, 0x8fcc8f4a8f1fe7d7, 0x8eed2f2c8e15685b, 0x8daba0ca8cfdc0e4, 0x8c0d709d8be03b39, 0x8b19444e89e07238, 0x89b8c2ff89a23c7e, 0x88abeb7087816072, 0x86032a2b85ca4007, 0x85873a8683b426f4, 0x835c8bd2831fcdee, 0x82e71ded82c63eef, 0x8290744182273ad0, 0x81bcdbbe8120cca9, 0x7f2c6df37ef6992f, 0x7ed74ed37ec18f1f, 0x7eba0a477d7da58d], fw [0xcbe29e96cb643b54, 0xca4ab9f6c9b1bb59, 0xc8f25f23c8b0705c, 0xc82df073c7df167a, 0xc7d26871c7acfec5, 0xc7550587c70e55e1, 0xc6bb8917c62fc978, 0xc5174d6bc4cef5c9, 0xc49cce47c45e8732, 0xc3988d61c36569a2, 0xc358e2cac22d88a7, 0xc1578cffc118e481, 0xc10f437cc0069cf7, 0xbff27792bf3fc9ce, 0xbf16df02bef7cf14, 0xbe93e615bdd4904f, 0xbd6580c3bd2011ad, 0xbb3021fdba93d8be, 0xba28cb84b98798e8, 0xb914deb7b89ef8e7, 0xb74c0ad7b66f8b2a, 0xb5dfa5cdb5ab44fb, 0xb520a2ebb4b26145, 0xb2e01daeb27bf92b, 0xb1bc1f3bb1245fe6, 0xb120d0c9b07f8eee, 0xaf839a0aaf27b5e8, 0xabca31f5ab7ceb77, 0xab26de28aab0b097, 0xaa9f1bf6aa03b8a9, 0xa8890e62a81b1a4e, 0xa62dd517a58bc512], fw [0xf4073005f2ee445c, 0xf2a8b0bff23c1e67, 0xf1a60f67f169b309, 0xeff94aa8eeca849b, 0xeec2a4edeeb71a27, 0xee7e6869ee393ae9, 0xed8e1742ed4ad3a3, 0xed1e7536eadf5137, 0xe875fd9ce854a3b9, 0xe7ca19e3e7b12c5d, 0xe7526ef8e70bfef4, 0xe6145371e6106681, 0xe50fed8be497b6dd, 0xe4386996e2fc2fda, 0xe26824eae1fc8564, 0xe0ec666ede467b6a, 0xddf4bf68ddecb64a, 0xdd28cf9cdd1bb82a, 0xdd17e060dcff1d1f, 0xdc3fcb47dc10b626, 0xdbec64cedb01fcd2, 0xda1d3b92d9e4d963, 0xd9e139ead843d31b, 0xd7a1fc04d6c2c6a1, 0xd677961dd5056656, 0xd475c86bd4077f56, 0xd370509bd2d3afc0, 0xd2ac86dbd21aa28e, 0xd18b04edd183123b, 0xcff5ecc6cf864c9b, 0xce45737ccdb0f450, 0xcd5d5ee5cc32281a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc9d499fdb4f242, 0xfd785de1fd15f587, 0xfcef0460fccc7a28, 0xfcb4679bfca17c52, 0xfc003efdfbdf48fb, 0xfbd3783bfb50d65c, 0xfab90792fa74b710, 0xfa09c0fef9b7c4fb, 0xf97f73f0f8312587, 0xf816ff1ff781020b, 0xf73729caf679d161, 0xf64bed81f5a7f5e1, 0xf584fe0bf53a3bf3, 0xf47f5f83f45771e2]]
def HTl5 : List ℕ := [fw [0x1274a53e12311e8e, 0x11fc1d3911ae2807, 0x11a21254116bb54b, 0x1160b9ec1150532b, 0x11164aff10fb7561, 0x10f62e9b10bcffad, 0x1097b00e10582384, 0x10416dce0efe5c6d, 0xe890e8f0e7b2d89, 0xe2fe5010df5b5e8, 0xd5579a00d43bc12, 0xd399db30d2ee2bf, 0xce8c6550c156161, 0xbec1fc60be31334, 0xbd19d0c0b30553e, 0xa4b59ea09ecc18f, 0x984eadc096e3302, 0x924cd3608fad1a3, 0x8d82a9608706a6a, 0x84e6ed00822c8c6, 0x8200d8c068f9d72, 0x61c5de606192d1b, 0x5e3b9b905a02387, 0x59ed042058f6dba, 0x58edbcc042607a1, 0x40fcdea036f71a2, 0x3643c17031bc5fc, 0x2ebe143023e10d2, 0x21080ca01d97cb5, 0x1c3763b018023e2, 0x11e49c600d44029, 0x7cbb720064471f], fw [0x27bc8c0f2776072f, 0x27175f9a27111f91, 0x2710a85626e3d94f, 0x26decfc526420238, 0x25bad152254596b8, 0x251f82e024c9badf, 0x24acc560247ea742, 0x2466af0e24473a6d, 0x23960cf7230be4ca, 0x228d234021a259f6, 0x2127db88210f0a43, 0x20f175ed20dd89b9, 0x206cf47b20529934, 0x20309f661f5c123e, 0x1ea20fee1e9dce0d, 0x1e92ef9f1e90e970, 0x1de26bec1dcc8c6d, 0x1d7768121d0ab09c, 0x1c9e53881c71c1e8, 0x1c181e6d1bc6eab7, 0x1b499a7e1a6f265a, 0x1a3d1ef119913b38, 0x198a7729193b6379, 0x1919207e188f7fc0, 0x187dd20c182a227e, 0x18058f8417d37193, 0x179a9d9d17919b1e, 0x175a7bae1738ac35, 0x16eeb9e416b18be4, 0x1643eda01605a82b, 0x15cbf4371423ad4a, 0x142117dd133cd47b], fw [0x38e0137e38ce6a28, 0x38365410381c67b1, 0x37f9c52837a91ea4, 0x3722d01036e34dde, 0x35a6fb9e35179698, 0x34ec144734d3a45c, 0x34ba6028348d7a40, 0x34165fd333f71ddf, 0x33c7fdde33ba8ef7, 0x33466cde333f9fd9, 0x3332b38732f44a56, 0x32b92f0d32aca93f, 0x32614e69325403f8, 0x321af66e31b7e2a2, 0x315802343118c2d7, 0x30d702ca30a02e4c, 0x3097820e300d719f, 0x2f8af1b62f7e00b0, 0x2f3c17bd2f39f3aa, 0x2f2ed4142f2b49a9, 0x2f0a4ca52edb7f5f, 0x2e36f34e2e277d9b, 0x2e188a5a2d50772a, 0x2d1d71f02d17f7b1, 0x2ce139f92c9daafe, 0x2c87b2f42c228e83, 0x2bf352df2bae10d2, 0x2b9733dd2ad8f232, 0x2ab5e40d2a6e3d41, 0x29aabd182971fc06, 0x295d51eb29036a35, 0x28b16e322875e5c4], fw [0x48747a824852c1a5, 0x47caf04f476f02b2, 0x4763ac3747394047, 0x46b1fbc946ab38f2, 0x4691c5234679a4ee, 0x46219d4345f232e5, 0x45987a6b4581c452, 0x44c6280944bfc7ab, 0x44516d0943ccd5b4, 0x4384feb2434dd112, 0x434c6cac42cd4173, 0x428f8343425432a7, 0x41e39f8a4168636a, 0x415c10fc4143d92a, 0x413e3b2d413ab149, 0x412a88f440aff891, 0x405dd2194004afb3, 0x3fe150ad3f58cbfa, 0x3f50824c3f44af3b, 0x3f0d367b3eefcf2c, 0x3eafde713ea2268b, 0x3e9f18e63e3f4a9c, 0x3e26b8823de86399, 0x3d292d393cfe530a, 0x3ceff38c3c739475, 0x3c5926953c2ca28a, 0x3c131b333bddc891, 0x3bd2c9ae3bb74f7e, 0x3b8ec0573b40b332, 0x3aba3b2e3a602cec, 0x3a43ed983a0bfd78, 0x39a55227392b4a78], fw [0x5d8f82d75d7cc2ba, 0x5d2e2ead5c7b0742, 0x5c34ca2f5c345f67, 0x5c14351a5b63d092, 0x5b0ab10b5ada4166, 0x5a68d9f45a302bd8, 0x5a0f723e59f12fad, 0x596052be58b9772c, 0x586eac6257ba7acd, 0x579fd029561988f6, 0x55fb377b55b79f4b, 0x5580c77255596064, 0x552edc65552e82d1, 0x552a8fe454e1b61d, 0x547b7679543fdf06, 0x53ff9a1853aff792, 0x531ae132528ded8e, 0x5239357452058dfc, 0x51f312e651419141, 0x5136d7f0510d32e5, 0x50d309e7509d2af3, 0x508803475026762b, 0x4eada26e4ea96bd5, 0x4e6900374e4ca931, 0x4e11cc384dec641d, 0x4cf8e3c34cddcbca, 0x4c7ab85d4c1a27be, 0x4ba40b334b69be68, 0x4b50e74e4a45d5fe, 0x49cf413b4999f245, 0x4995441a4970ac38, 0x495986a748b9ad92], fw [0x6d593f116d149ffb, 0x6cb47a6f6c9cf5b4, 0x6c95c7706c625fdc, 0x6c44ee936c15b136, 0x6bb91ef56b74903e, 0x6b73da1f6b5dad78, 0x6b57a2626b354c72, 0x6b1af58b6afc2fd8, 0x6aea27da6ac4a675, 0x6a7a61e36a4a9f98, 0x69d0a67c69c3b149, 0x69bb5a40699fcaae, 0x697fd1466920b7cb, 0x6899e77f679d4bb6, 0x67875f0a67357503, 0x65d5939264b437b9, 0x641260a26411f540, 0x63f08e9263de4d7d, 0x63d44724633c4a3e, 0x6325a5e963000906, 0x62d00b2562b5e8c5, 0x62258bd26224276c, 0x618439426166c241, 0x6166b045615531dc, 0x611d274d6114c63e, 0x60d1df8360783afa, 0x5fe306ae5fc5f30f, 0x5fb46c005faef2ed, 0x5f7400625eced3ed, 0x5e90d4f45e750af0, 0x5e1868a95de95a62, 0x5de4f13b5da8eec4], fw [0x7adaa9a07aceb174, 0x7a4da6c779e17bda, 0x79cbe04979b2158f, 0x79b01ae279a73136, 0x79a328187997a0ad, 0x795a03987935e2a1, 0x79039fd678f953b9, 0x78c5fbb97846bcd1, 0x780a9a9277f95336, 0x77d1055177947669, 0x77665749773e0afe, 0x7714398c76a2a2a8, 0x768a1384765e38c8, 0x765d0b1476475c1d, 0x7638a5ee76042c28, 0x75cdd54774fe8071, 0x74e94da8744e15d1, 0x743efc8a73f21863, 0x739d44a073902c58, 0x73779ec4731013a6, 0x72f1f997724ed922, 0x724615de72393b75, 0x71b1277271a6e16f, 0x708d60116fddfb12, 0x6f9b86516f40a658, 0x6f30dbfd6f07f120, 0x6eb2c3666ea714b6, 0x6e89b5376e79d0b2, 0x6e0873156e06dfad, 0x6dee6fc26ddab2cb, 0x6dda4e0d6dc0dd4f, 0x6db677126d7e2607], fw [0x90cf4c5990cde7f3, 0x8fea504f8f86da91, 0x8f0d0a038dfda454, 0x8dd3d70a8da83320, 0x8d93751d8d91dadd, 0x8d8579c78d518b72, 0x8c9395048c92e4b7, 0x8c8eb1c28bb9c205, 0x8b95d54f8b90e512, 0x8b47a4608b0dde4c, 0x8ac0ac018a68e608, 0x89d6e5fa89cb30e9, 0x8833c09287dd0f6d, 0x87899dd78725aca8, 0x86cb4c358672d70b, 0x8648e20a862ea97d, 0x85cf270c850d24ee, 0x84a653e683f48a61, 0x8344537c830c1611, 0x82e71ded8254923b, 0x8252affa8239873e, 0x81dfc6a8818da385, 0x812c046b810a3223, 0x810314ab80ace170, 0x8093c93780045468, 0x7faf05837f91f687, 0x7ef0b49a7eb5e11e, 0x7eb5a2de7ea717b2, 0x7e0ea1187d9c0722, 0x7d4feebe7d298015, 0x7cf023697c6f7750, 0x7c034fef7aebefda], fw [0xa41f64e8a3df8605, 0xa3c10584a3b014f2, 0xa3a419eaa37e4d97, 0xa2c85405a26e1245, 0xa26abc66a25fb5ad, 0xa20450fea1d078bd, 0xa1bed8ada1b3b0fa, 0xa18773e0a068d972, 0xa0611ee39fbbcf11, 0x9fa835949f90cb40, 0x9f64e3b99f2ef875, 0x9f218b089ef2698d, 0x9ec9a8369e655b9e, 0x9e524e269d7379e4, 0x9d28ac4d9cccd36a, 0x9c53e69e9c4c34b4, 0x9ba218449b971079, 0x9a77dc9e9a5670ba, 0x9a338bb19a0ead56, 0x99e7914e9990cc36, 0x9969204f9941c307, 0x98baee79989ec642, 0x9889d04f9889b01f, 0x98465eba98124af9, 0x970a96dc963f9f18, 0x951b78b394d77d3c, 0x94953de293c7289e, 0x9344b62393312526, 0x92e7732e925b75b0, 0x91e8cdb791e76951, 0x91c3aaca91af91f7, 0x91912acb914eb32f], fw [0xb4a08f31b49a7ef6, 0xb470bf70b4343088, 0xb38ebe17b3612498, 0xb33e01acb30be88d, 0xb2dfbbabb2df56ed, 0xb2cfe140b2a3be2e, 0xb28caad8b26a1176, 0xb23d7fd6b1f2672f, 0xb1e0c71fb1bfe821, 0xb1b9834fb18a1d73, 0xb150e56ab062b658, 0xb01ffe6baf935065, 0xaf6bb3ffae4c94af, 0xae261725adc36ba0, 0xacb3654eaca1c971, 0xabefa41aab8450ff, 0xab7dd32dab450b98, 0xab3f2323aae9d988, 0xaaaf31bfaaa96dea, 0xaa223480a9b460b1, 0xa995b061a95804f0, 0xa94cb113a8f59772, 0xa8d90a05a8a2fbbb, 0xa844d464a7fede5d, 0xa79d3caba6ed0d43, 0xa6aaa357a6894222, 0xa66e7a86a66a37b9, 0xa63e0ad7a63da619, 0xa60faeeea5a5e415, 0xa56f3c3da517d27b, 0xa4fbe964a4e80f8e, 0xa4b3fbcda484c6ff], fw [0xc8795bb2c84d1234, 0xc828af0ec7dd25fb, 0xc7ce71d3c7306c74, 0xc71930b3c6790e76, 0xc66c743cc63748ea, 0xc6041efcc5b1ea50, 0xc5a148a5c575e3b6, 0xc56da167c49d1c01, 0xc4692a1dc4462615, 0xc3f92d5bc3713658, 0xc3226d90c31d4637, 0xc2927714c28bf5b0, 0xc26e34c1c1c4e8cb, 0xc1142436c111e990, 0xc01ebb30bfdfb280, 0xbfbe7ee6bfbd5e58, 0xbfaff87fbf8da271, 0xbf36d82dbf3688f4, 0xbf20febcbf1469b9, 0xbf0ac505be93e615, 0xbe688600bdaf90c8, 0xbd14cd57bcba0f49, 0xbcafdcd3bc983d79, 0xbc97d7afbbf97519, 0xbbe0b10cbbdf84ff, 0xbbb2f35fbba2e147, 0xbb85ad9fb9ff9c50, 0xb95b4bb8b910397c, 0xb8ecbec8b840db0f, 0xb763e22eb74b1ebe, 0xb6a947a7b68e3ff5, 0xb6319d60b4fcd35d], fw [0xdc28c0bcdbf5e658, 0xdbf280d6dbb95770, 0xdb70a8a7da8fc955, 0xda6a49e2d998c528, 0xd8da2a36d8d2d109, 0xd8bc121ad88746e9, 0xd843d31bd7db6330, 0xd7962d37d759474c, 0xd748e208d6e66cc8, 0xd6b5a632d6b49ad7, 0xd6a9dde0d65fc9d9, 0xd6413958d5f4de73, 0xd5eb3660d5dd8463, 0xd5d6d1f0d5d3d946, 0xd5a81c2cd53ff87e, 0xd4856e44d475664a, 0xd3fa6885d367ab52, 0xd334fb59d2db34aa, 0xd2ca568ed1821a92, 0xd13d12f4d09ade2f, 0xd0689934d04cf81b, 0xd012e72ccff5ecc6, 0xcfdfe1f8cfb7fbc5, 0xcf218bd2cef965ce, 0xced8bec2ced17df0, 0xcecb214ecd2c15a9, 0xcb643b54cb062b17, 0xca91bf5dca7734bf, 0xca1b97a0ca12ea03, 0xc9803212c97624a4, 0xc95165ddc8ce52fd, 0xc886c0acc8855c46], fw [0xee651d77ee51b9f3, 0xee2bc7e5edf5dceb, 0xedf03fd0ed77c459, 0xed602b69ed00e683, 0xecc4579bec7a4394, 0xeba8fc7beb97e1e8, 0xeb4eba38eaf945fd, 0xea89a641ea848ac9, 0xea441f2bea3bf614, 0xea29cb2fe9f8f8d4, 0xe9ed757fe97c9de4, 0xe96bf6a1e9688266, 0xe829f9f8e8041cf4, 0xe7eed85fe70bfef4, 0xe6896f31e61ee4ba, 0xe5aa602fe59ba737, 0xe569345ce527f5b2, 0xe497b6dde3a863a4, 0xe36d1199e3575706, 0xe33ecb2be2b3ad9b, 0xe27882c4e1fe6cba, 0xe1fc8564e1d9c6e0, 0xe1b0091fe15f0166, 0xe14d24b4e13b9b21, 0xe0e3b6d4e0b5c86d, 0xe09c1959e09715d6, 0xe082d37be01a79fb, 0xe0187c22df9aabcd, 0xdf84d686df7ce57e, 0xdeccc754de64fb94, 0xde045731ddecb64a, 0xdceadcc0dc7557d1], fw [0xff947ac4ff452750, 0xff1f951dff0e8bbb, 0xfeeb0529fe7ff5cd, 0xfdaceaeefd9ab2e9, 0xfd92ea5bfcec2ed7, 0xfccc8229fcc4710a, 0xfc570817fb2bd14c, 0xfb2b09aafb0e6e4e, 0xfadc47c8fa01dc3d, 0xf9b7c4fbf9777c42, 0xf95dfe4af94059ba, 0xf8ce2756f88a376c, 0xf859977bf831661b, 0xf816ff1ff7d3bbb9, 0xf78456c8f7816156, 0xf76e1d11f72799a5, 0xf71b8ddbf6e5cfff, 0xf6d8bfacf6c94e13, 0xf68f2653f6633545, 0xf643f8e8f632f5dd, 0xf5cc4ea1f5b53249, 0xf5add563f4dcc3e3, 0xf431671bf430e02a, 0xf3d01c8df3b2c04c, 0xf32b2005f1fa0bcb, 0xf1b1db38f17727b1, 0xf169b309f1318302, 0xf0b8760bf04a1478, 0xf0128db3f008cd50, 0xef96a2c7ef85a9c7, 0xef798b3feed11c08, 0xeecda786eea1ac5f], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffb96c71]]
def HTl6 : List ℕ := [fw [0x236a661622e2aee2, 0x22c88eff21e98176, 0x21c21db720ca4d9b, 0x2057dea21fee5631, 0x1f9434041f3dd53a, 0x1deb41381cd7bc1c, 0x1bb945a21a6d2c9d, 0x1a00bf7119913b38, 0x18ade6ad1876471b, 0x180ab091180202f4, 0x17aec70917ad31f6, 0x16c8b542166cc45c, 0x165e67c41605a82b, 0x15bd8ac415206ce3, 0x145b8d2d14219ee9, 0x129c2466124f30b5, 0x11e8464c11a21254, 0x11604f4910f815f1, 0x10f62e9b1046cdeb, 0xfdd600b0f122559, 0xe289f1b0e0d5f6d, 0xdcb7bc90dc6708b, 0xd9f11700d5ea4cb, 0xb0d16350a80b740, 0x9bcb6f00963f319, 0x91bd9f00893eff9, 0x7d3d36d07518719, 0x6ff526d06e62545, 0x6bb0984031250e8, 0x18023e2016bae99, 0x1503d89012d1a9d, 0xd44029007bc3c9], fw [0x4629c8974610efe3, 0x45e0136e45c1fcd7, 0x45bb940f4588f9f1, 0x45736fb9455d3602, 0x44c6921044bfc7ab, 0x42cbdcd4425432a7, 0x41c74b254049fc5d, 0x40372b793ff51e93, 0x3f58cbfa3ea78efc, 0x3d74c2b83c840e5d, 0x3b4f445a3adcbc66, 0x3a43f9253a35fb01, 0x3998156c38df1bd5, 0x387e940e3844d82c, 0x3833381c37dc8e70, 0x3719b6be3635c005, 0x3478882233fddac8, 0x31d0442a31977c95, 0x315c2a8a30b8c160, 0x3097820e3079cd14, 0x2fcde95b2f9f2210, 0x2f845fb62f7e00b0, 0x2e36f34e2dc7abb1, 0x2d944a2d2c3e0288, 0x2a8cf20c28b16e32, 0x2710a85626e3d94f, 0x26cd64f026a27045, 0x26765fda25816972, 0x255cde7c2544da8a, 0x252c9f1424a77e9a, 0x24a4bf2324305249, 0x2417108c23c5eae1], fw [0x5f912b405f740062, 0x5f30bcfc5eced3ed, 0x5e77a9e25d9b5305, 0x5d8ff7205d7b4ffb, 0x5d1452cf5d0ad6a6, 0x5c3da75d5c264a43, 0x5bfa8d295b0ab10b, 0x5ad7df415926a7c9, 0x591f6e2a5906601f, 0x57dbda7b57195c4f, 0x562e1d4b55fb377b, 0x55bf58c155596064, 0x54e1b61d549913ac, 0x54172e3953a66e92, 0x538f3c73537e86a6, 0x52cb796b5263adab, 0x5153550350d99f27, 0x502772d3501b2087, 0x4fc895a14fb28f27, 0x4f6f3cce4e690037, 0x4e68fbf94e55bb70, 0x4d8c98d14d0eae0e, 0x4cd8dc4d4ccb7f73, 0x4c84f6f54b9c03df, 0x4aef8cfe4abb9b1a, 0x4a72354e4a4839bb, 0x4a4343b04a2592ae, 0x49bdd2824999f245, 0x497030de495986a7, 0x485115aa47757d65, 0x4766953346ec385a, 0x46dc43e446cd1ac5], fw [0x7d2b30a97c1ebf9e, 0x7c07a3467bad9504, 0x7a83d8187a4a9080, 0x79e26bcb79864cc9, 0x7969cfc978ad5469, 0x787038287858769f, 0x774c6ad77664feb0, 0x75aba4fb757ed5f4, 0x74d2f23b74311b24, 0x73b970dd73401472, 0x724615de718525e3, 0x70e1ec1a707c3c2c, 0x70620c9c7057b4bd, 0x6e7c6af56e4a2b7e, 0x6e06dfad6db67712, 0x6d9bcfbd6d40baf7, 0x6d2061b46c22d66b, 0x6c15b1366bd26dd0, 0x6bd184d86bbba559, 0x6b0cc4656aea27da, 0x6a31a7f469ac877a, 0x699b121069061e98, 0x6905a6aa68dd2520, 0x68314167682c37dd, 0x67b1726367357503, 0x6708396a666ceaf8, 0x65d7478364b437b9, 0x64a0a4d06397826b, 0x63100905612bed67, 0x6114c63e60b18bd4, 0x603d0ef95feb3625, 0x5fd0abfc5f9d40f3], fw [0xa168feb69d8b1d2d, 0x9d03fcdc9cba8681, 0x9c5819239bdb7d09, 0x9b3e97c59ae7fcaf, 0x9a761e429914e3e0, 0x98b2519998ab7772, 0x989973e09834eeea, 0x981a60fd97f4834c, 0x9766f10e97489f93, 0x96db01ee96a8c67e, 0x9681083c962f1e35, 0x94cf3cc494ad7868, 0x9410b62f93db55a6, 0x935ac4509291a1b1, 0x8f484c908ed3086d, 0x8c8e31d28c09c69e, 0x8bd223a58b0dde4c, 0x8aed6bf68abe1450, 0x89c1e29a896e36f4, 0x8929d50a86cf2c6a, 0x86b9137c860d2fc3, 0x85eff0dd854f053d, 0x84fa277384d266ca, 0x83ed23e6838bf279, 0x82a9791482a69bbc, 0x82148a64812eb8c5, 0x803081227fec80fe, 0x7fe1c5467f3072d1, 0x7f2098537f201f5d, 0x7e4bbb227e18fd55, 0x7da68ead7d839cee, 0x7d7a0aa27d465263], fw [0xb7837769b7519440, 0xb74b1ebeb5d071a8, 0xb5a9aa6fb58c64a2, 0xb567157cb4b6f04a, 0xb36fe2e8b34f345e, 0xb30be88db2ade88c, 0xb2a0d89db281a41f, 0xb274ff7bb2256a94, 0xb1e0c71fb12b632a, 0xb127df4bb0ef21f2, 0xb025ad9db011cd45, 0xaffd2e10affcbddd, 0xafafc2e3af55db2d, 0xaf55c931af03df2a, 0xaea8aeb5ae0efd07, 0xae0aaf8aadea5dcc, 0xadaf4c10ad69d092, 0xad63194eac4997f0, 0xac1cc8e9abc7c9fb, 0xab9807b0ab111961, 0xaafcf921aaa96dea, 0xa9e74f97a9474ff9, 0xa8c564a8a8a9c414, 0xa72ffab1a6edef28, 0xa6ad838aa683105e, 0xa66a37b9a6019fd1, 0xa5ff27c9a5b694b4, 0xa583b9c0a51774e9, 0xa4963420a4862e77, 0xa3a6b837a37cb2c2, 0xa3701c71a2f0c480, 0xa2c432e0a26a8f65], fw [0xdb342715da924ffe, 0xda82adf0da38cc55, 0xda1aa5b7d9d445a4, 0xd9a8daf1d9963cb3, 0xd90e28b0d88ba66c, 0xd7db6330d6e66cc8, 0xd6a9dde0d622d97e, 0xd56823b8d51dde8d, 0xd4ba6521d2a9be24, 0xd26c98b6d1e3a34d, 0xd1595edfd0fccbec, 0xd07db909cee46048, 0xced2e1dfce927641, 0xcd3294d0cc22557f, 0xcb189901ca12ea03, 0xc9f8b745c98128aa, 0xc9085688c82ee0c1, 0xc7964a22c78d2241, 0xc7491c84c7199344, 0xc541f279c5358a02, 0xc491bb94c425283d, 0xc38ee714c24b5b43, 0xc1e1314fc0e11283, 0xc0df5e9fbf8da271, 0xbf4f9960bdfb8f9c, 0xbdbcdf68bca1dc52, 0xbc1c198cbbc9a261, 0xba77e270ba5107ee, 0xba129e3ab946bb4e, 0xb8be79bdb8b3bf61, 0xb893d92eb7aba0e0, 0xb7aa732cb7860e06], fw [0xf5edf749f5be2788, 0xf58198a0f530f21c, 0xf52ab67df505345e, 0xf501c6bdf4dc262f, 0xf45950a5f430e02a, 0xf42d23c3f42cbf05, 0xf3adb795f33fcf47, 0xf306eb67f2ef66ac, 0xf2b454f0f21c16c2, 0xf1b01e70f16d6683, 0xf14ea0d0f0020201, 0xefd2423eefa2c9e6, 0xef768cccedaae7fd, 0xebb3b87beba8fc7b, 0xeb6f9c98ea7f56d1, 0xea441f2bea42ff8a, 0xe9ed2753e8eaa4c3, 0xe88905a9e86015e9, 0xe84cc7e3e82f8942, 0xe7d6aa3ae70c06c1, 0xe6caabf2e63577a6, 0xe612a41ce60163e5, 0xe587e927e4c77be8, 0xe3e1f3cfe360512d, 0xe27882c4e1fc8564, 0xe1bf8f61e1b6418a, 0xe19d6760e157f123, 0xe0947982e043a0a5, 0xe017104edfb2c3b6, 0xde655d31dd9e7cc0, 0xdd1f69dddcbd14d2, 0xdb86111cdb80f3c9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffe3ddfa3, 0xfde5a591fc347e7a, 0xfbf23f20fa90e25d, 0xf97369ebf9446a8f, 0xf89886d6f77f0578, 0xf6e5cffff66a0b41]]
def HTl7 : List ℕ := [fw [0xcd1f8bbdc69c6d55, 0xc6478f8bc12f2d5e, 0xbed10506b6cc3e0c, 0xb6205a53af03df2a, 0xad63194ead1fd5e8, 0xab7f100caaf9ef92, 0xa6019fd19ec8b813, 0x9c5819239a740fe1, 0x97f4834c97489f93, 0x962f1e3595649651, 0x9418e18393b115c3, 0x8fb664118e264465, 0x7b83631974d2f23b, 0x7206297870d1c7ce, 0x6bda5a2468314167, 0x67efd85d64b7ce2e, 0x630f85cf608b3d52, 0x5f912b405bba94b5, 0x58fc2f2157abcfdc, 0x55fb377b4f5ac785, 0x49e15811495986a7, 0x45e0136e3f8b47c0, 0x3998156c38d4151c, 0x3833381c36781e9a, 0x364f2eda34fb1fb2, 0x3401bd0d314f6a1e, 0x230cf77e1eebe4dd, 0x1e6cd1fa1cd37939, 0x1c818f321b21adc1, 0x10f62e9b0866fb61, 0x682f21f0572905a, 0x398c360009d017d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfa0be1d5f89886d6, 0xf6b47d94f49c9c76, 0xf45950a5f3ee40b5, 0xf372d2acf2754763, 0xf15f355def5817a2, 0xe703fccce6a16a85, 0xe5e39c38e4ca1ada, 0xdb342715d9f8df8a, 0xd3df09c9d095b4a8]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 7
  | 5 => 15
  | 6 => 9
  | 7 => 2
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x2e61dff5
  | 3 => 0xabcb299e02504f5b
  | 4 => fw [0xf45771e2, 0xcc32281aa58bc512, 0x7d7da58d4d153a5a, 0x282ef21000404a78]
  | 5 => fw [0xffb96c71, 0xeea1ac5fdc7557d1, 0xc8855c46b4fcd35d, 0xa484c6ff914eb32f, 0x7aebefda6d7e2607, 0x5da8eec448b9ad92, 0x392b4a782875e5c4, 0x133cd47b0064471f]
  | 6 => fw [0xf66a0b41, 0xdb80f3c9b7860e06, 0xa26a8f657d465263, 0x5f9d40f346cd1ac5, 0x23c5eae1007bc3c9]
  | 7 => 0xd095b4a8009d017d
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x203000, 0x9230000622000052, 0x20002c2210009220]]
def PTl3 : List ℕ := [fw [0x4b212019023000, 0x3f320010e2200180, 0x2300082220003121, 0x30135220013b6200, 0x8e220016f230016, 0xd230002822000ef3, 0x20015d230013ba20, 0x622240090b2100, 0x14212000834100f2, 0x2200043220009e30, 0x1007a220013b2200, 0x134230012a230015, 0x7204011a23000d03, 0x300013200012302, 0xbc321009521300, 0x13301002323200b7, 0x212003332000f423, 0xa6230009f2210, 0xe9230009e22000d, 0x422000ce22100953, 0x3003122000c7212, 0x5221000a821200, 0xdb220009d2130045, 0x2120063220001e31, 0x3000123000c43010, 0x2430100df301015, 0x7203005421200482, 0x200042220000c303], fw [0xcd33000283100081, 0x2300023230009b32, 0x1001b220009d3300, 0x1c3210008220003, 0x7212018222000103, 0x240031230016c220, 0x30230004723001, 0x122020076202001d, 0x2020020220000731, 0x41303002c2300, 0x2a2300168320000, 0x830100b632100112, 0x3001253200146220]]
def PTl4 : List ℕ := [fw [0x8e213007f32000, 0x4c332018c3230052, 0x32100fd202006700, 0x29d321017a3030, 0x1d53040188a40014, 0xa3320149340006e6, 0x20004a3130049313, 0x2f033001baa1201, 0x2d33000283030041, 0x3030026303004b33, 0x15b34300242320, 0x62331014c213021, 0x533200e433500dd3, 0x10042330002b313, 0xd4323004a20500, 0x5d312011c23000c7, 0x332006f310013030, 0x3015e31301303430, 0x1c73130073301009, 0x2212019f34101ad2, 0x130365b0100f1215, 0x2ce313015133000, 0xa734000b63100012, 0x302006131300a831, 0x300a733400ee3130, 0xa033100a3334001, 0xd3010188b30010d3, 0x210005301001f313], fw [0x9830400eba4002, 0xa030300e52210015, 0x303005d32301af31, 0x3013530200073020, 0xa9312002130101e, 0xa230004134000343, 0x100023120089212, 0x1e530301df23001, 0x8f33501f33100114, 0x20300bb33000d131, 0x2018433101833310, 0xb3221004a203017, 0xd321017433100d62, 0x3200d03300125330, 0xae34001ad33202, 0x4632300083030296, 0x3230067a42016521, 0x200d12320156a400, 0x3313040153334015, 0x6a2000eba21014b3, 0x2300513310148312, 0x2421000d230302, 0x3531301a931300d9, 0xa300077301019223, 0x13832300943030, 0x1912300114212013, 0x132301bab02012e3, 0x13033c302017a212], fw [0x237212003d33100, 0xebb3002332120000, 0x3030256321018230, 0x3000330202373300, 0xfb2300071303026, 0x8304032c313007c3, 0x3002c331301bc220, 0x2c930401d9a2002, 0xf03310038232020b, 0x212005032102fa31, 0x30298a3201c83030, 0x21e3340252340021, 0xd32300af31300e03, 0x1301b03130029320, 0x2a4203025234303, 0x1da30003333000c1, 0x2120305210025123, 0x431200d62100, 0x8031402cba30020, 0xc320003d30100493, 0x30022d30301d9220, 0x1ef30200a932300, 0x9c31201d1230017e, 0x303010c33000eca4, 0x201c7330020f2300, 0x733310156a2101d, 0xa304015b304022cb, 0x200ee303021d303], fw [0xad321006833000, 0x4e321023c210037f, 0x340001933102d331, 0x3005b34000343130, 0x2b303003231002c, 0xbb0202fe33100103, 0x310031321002b321, 0x2b223011b31300, 0x63300139a200063, 0x3010209303009033, 0x1e304004a2040, 0x233040014303013, 0x330300f631300373, 0x13000e303000d303, 0x12f32401e633100, 0x931302d4b020067, 0xb02005130100a530, 0x3019a340003a3430, 0x15b30300b631400e, 0xcb02003035400b43, 0x1300d62150298a30, 0x25d220006b22101, 0x43a3002203300017, 0x30100a1202023333, 0x6931300c03030, 0x77331004c314033, 0x8342001130100fb3, 0x21010f3040067b32], fw [0xac330000e30100, 0xd430300d73400143, 0x320009e321009d32, 0x3005732100213410, 0x4a2210217b02013, 0xa3300093332033a3, 0x3001083430015323, 0x12f340006630302, 0x52303018a3300087, 0x3310298b020067a1, 0x2008034000303430, 0x533100a9213002, 0x8313000034302d33, 0x3000153020020320, 0xc1330002a34000, 0x6d34001fa3130094, 0x313011333002d471, 0x3008e323000b3100, 0x5e3210049321000, 0x533001d9b0100603, 0x12005533000be354, 0x51330006331300, 0x4f32000ef3400217, 0xa420113331006021, 0x3031da3200ea3040, 0x5d213003d330003, 0x93310096354000e3, 0x3101b63210027340], fw [0x149324033a34000, 0x6c31300c6313006e, 0xa20001231200d232, 0x3008031000c02120, 0x2d31201e0304024, 0x33040096353019b3, 0x31005932300be343, 0x4b320018a31300, 0xc33001273230245, 0x313001330102a830, 0x302d4a4203723030, 0xc30100eca12008, 0xd313001723000023, 0x100963430011220, 0x6e220005830200, 0x123100026313015a, 0x2130338302037030, 0x4006b230006eb300, 0x213323010f324018, 0xd30400e333100543, 0x32017534001bab32, 0x71332006032300, 0xc331034e20200a2, 0x303004134300f831, 0x3009033102203120, 0x1313002b21000b, 0x8340030334000303, 0x5300242150139a40], fw [0x3a, 0x33000ac33100e923, 0x3a34000f73210, 0xe7230008a313010, 0x33001bf32300883, 0x2300df3200143720, 0xbd330012f32000, 0x823230050301017f, 0x2030000340004732, 0x300be353006ea400, 0xb03400076323015, 0x30300723130302b, 0x200ce220032c303]]
def PTl5 : List ℕ := [fw [0x3331300a234300, 0xc233100c0314001e, 0xb3320006030, 0x3007233400a33310, 0x70313000e201003, 0xd304018230300333, 0x14006f732019d221, 0x128221009b34300, 0xfc321009a32001ce, 0xe200111340009a34, 0x6f70300b13430, 0x4db20009f304006, 0xa33500db304000f2, 0x13009a32500ad343, 0x65324008e35300, 0x8d354008c321008a, 0x3320089341012820, 0x3008731400613040, 0x987210101304008, 0x3313002671200a33, 0x4300823430066312, 0x81343007931300, 0x78313004db30009f, 0x343002e221000833, 0x5b41008a3310, 0x9b313009a354000, 0x500000bca1300010, 0x61312018b320], fw [0x1ea52000561200, 0x173120011203001b, 0xa51004c00000d034, 0x3002934100cd3420, 0xe430300cc32100e, 0x930300a432401a43, 0x300023400137350, 0xea35401ceb0100, 0xe834300c720301ce, 0xf01017f21001b734, 0xeba3101b53030, 0x23303000b203000, 0x1b0101b4b3000c23, 0x4100953240059a30, 0x7f205007121200, 0x54a30019b30300e3, 0xa43014134300d930, 0x300a7a31008b3210, 0x3830400d0313003, 0xb135300c57, 0x1200cd332004e712, 0xcc33101db33001, 0x1135000803350005, 0xa5201cef4001cee3, 0x123300001a520, 0xc33130047321002, 0x230100ac31400142, 0x50184340004ca30], fw [0x118343006b22101, 0x56a3100f7314000a, 0x32100eba4100f535, 0x401123430059b120, 0xf235300e3a4201b, 0x5b0300ec2060026b, 0x120054b31014da42, 0x74b02000632400, 0x53b32010c31300d8, 0x732004eb400076a3, 0x1c303004da400, 0xb7312018e34100c, 0x432400e12040076a, 0x3100541010008313, 0x5900001b820200, 0xc5a50001bb0200ff, 0x321006530300e835, 0x300e120300683400, 0x184360000c21000d, 0xdb2000513300005b, 0x3100653040030b02, 0xaf30301cfa3000, 0x4634000d322100e0, 0x331015433000c5b5, 0x1004ea3001b73300, 0x932030169321007, 0xa34000f3313000e2, 0x3004b30100f2343], fw [0x11b34100e270200, 0x7610101483030074, 0xb32004eb120059a5, 0x20201b0100343210, 0x1b473000e9321009, 0xf303004db2300fe3, 0x12006a221004cb01, 0x53a520030b3001, 0x1235300a83030001, 0x31201e73050005b0, 0x20053a100001b020, 0x17120109206001, 0x4206020030300a7a, 0x30008934000cab20, 0x7e321006fb3201, 0xc343006f0000059, 0xa3101b570300e332, 0x301b5b0201913040, 0xe1335010a313015, 0xc3300059b51003a3, 0x4000de334004ca52, 0x53a13001931300, 0x3f34100e2a510059, 0xa5100ff331010533, 0x3d34100eba300, 0x5e340006833000f, 0xc32301a2a410001b, 0x51011ea3200eba32], fw [0x1633410030b3201, 0x8234000e2b0200cb, 0x330002a303005431, 0x20026a3000aab210, 0x76a52008f342005, 0x471200e2a3001393, 0x1301293300184350, 0x74a52016fb2001, 0xa2a31012f3430008, 0x3100145332013832, 0x4003d30100cea300, 0x1422100c233000a, 0x7000014031300773, 0x12008a321008d350, 0x10d302000c21401, 0x3331400963030047, 0x313012c325010b30, 0x30074a1300c72040, 0xd8b30002330400c, 0xeb3100d872001323, 0x1300913010001612, 0x6fa43013a34100, 0x1031400fb33000a9, 0x31300d9304010c34, 0xf230300fa3020, 0x13231400b2b21008, 0x800000e634000972, 0x210004310012c354], fw [0x76b3100ba31201, 0xab20301603130076, 0x71201a2a320098b2, 0x1001621300923400, 0x6032100a8a52019, 0x520400c5b4001b82, 0x300e122100a7a52, 0x2302002120400, 0x4f213015934300d8, 0xb3200b2a31014b20, 0x400cea51012b3410, 0xce61200b2b5100e, 0x930400cea410086b, 0x20012932400aaa32, 0xa63420088b0300, 0xde221008f312006f, 0xa4000c5a3001a730, 0x400bd22100393230, 0x531200ee304000, 0x1b12004db5000732, 0x1300c5a41018d312, 0x1403430086b2100, 0x5712016fa130168, 0x32100023300088a5, 0x201d321200042030, 0x483020005b42019, 0x5221003030201503, 0x130001b42014f303], fw [0x234300caa5300, 0x54a41009d31301e7, 0x3040074303005461, 0x2007f20600d8a420, 0x152330007121301b, 0x4a1300cab0300853, 0x4016fa1200bc730, 0x47303006430301, 0xb4a1200823030036, 0x2040088b0201d134, 0xbeb3000ba3420, 0x2b2040173204003, 0xa3120134340017e3, 0x1401fe3120028303, 0xb3342012522101, 0x23130156a30010c, 0x330007f203008730, 0x4003520200583130, 0x52303001bb21000, 0x51010005a410059b, 0x20054b0200e2a31, 0x15f360012634000, 0x423050049304001e, 0xb420079330010621, 0x3007631200972040, 0x1bb410047304015, 0x730401c53040059b, 0x4100dc31201ca203], fw [0x190b20009631300, 0xf821200943130005, 0xa31015434001c730, 0x40059b4200307300, 0x7f22101a7314000, 0x331301bd343010f2, 0x210054b42001eb12, 0x1f321018433000, 0x53b42001a30201b3, 0x73000c5702000832, 0x10109221007b3130, 0x1b3b0201cee4000e, 0x530401af3410190a, 0x1200a120601c7350, 0x76b02002d30400, 0xbcb02004cb420197, 0x31300a1203016f32, 0x3016533100023120, 0x5b120037350003, 0x9313016b324001c2, 0x2101683340009343, 0x17da3001cee0100, 0x59a41017320500c5, 0xb12002d303015f33, 0x500cd340009d2030, 0xbeb2000beb3200e, 0xc221003070200e2a, 0x320001a510096323], fw [0x1e3341017e30401, 0xed331001134300c6, 0x323002132101da32, 0x400283140005a320, 0x11010038303007, 0x6b420001a3200513, 0x40014b20500b2a30, 0x6034001d834101, 0xae20300533030074, 0xb42001ea3000d530, 0x3004634100a12050, 0x1ba3310043343004, 0x3230054a5101962, 0x20003132101a2a50, 0xc0304001420400, 0x26a5001d131300a1, 0x221000434200beb5, 0x1a2a3001b43300, 0x3735400cd32001c, 0xef3000c630400e53, 0x500112210035203, 0xb2b20018a20201, 0xbd30401172210001, 0xb310098a3001cfa5, 0x733000083140, 0x1eb020017302009, 0x931301a533100267, 0x2009030300ac304], fw [0x1ef36101ce10000, 0x4ca3101103030196, 0x2130003332000233, 0x2005a30301ea3130, 0x3f31300e6313003, 0x1343000031400a8b, 0x42003d3130064334, 0x30100c120200, 0x272120062343002f, 0x331000c213003632, 0x100f23050001a310, 0x37340005f354002, 0x433100d0303010e3, 0x3000383140115221, 0x5d343002e30400, 0x21353000a3420104, 0x31300d131200b2a4, 0x100972030054b120, 0x1ee3300026b40004, 0xa32100343230030a, 0x4000ceb0201d5361, 0x4cb12017f21400, 0x635200ddb500015, 0x331004130301d031, 0x3002931300c83230, 0xb730400a8b03000, 0xf212006a203002b2, 0x21004f2120128204], fw [0x11ea30007470300, 0x30a4201ca204000d, 0x341015a303003330, 0x4000e20400112040, 0x1a41000a341000, 0x9342020833000192, 0x2100073310017314, 0x6a204006432400, 0x1f313001d3230096, 0x22101a430400db30, 0x5002b20300cd3300, 0x6354008331401c, 0xef20010331300023, 0x42007e3320052341, 0x13314001730101, 0x22330007a3140079, 0x31401e4710007831, 0x4003033000103200, 0x1013030125323004, 0x1342002a34001943, 0x31000e21200d8730, 0x30a4300bcb4200, 0x503130048312003e, 0x3200148321010030, 0x1000933202003400, 0x1fe34000ab313006, 0xc30100ee31300353, 0x12006c313006b365], fw [0x76b51004832300, 0x87313004631300c1, 0x2030053b03000e32, 0x400c2343000b3130, 0x14e3300008340001, 0xea310030332001ba, 0x30005e34100ab203, 0x4ea320086a3000, 0x43332002c331005e, 0x301002a343004235, 0x4013734000b53130, 0x11ea41004033100a, 0x4340004da4301192, 0x2100b135400b4330, 0x3c343003a30300, 0x34330003a323004d, 0x72000003040076b1, 0x2001f3230054a320, 0x1f6b03001d31301c, 0xea20001920300b53, 0x300053a12001a323, 0x5a51014831301, 0xb4b020000312006f, 0x30200f2304010920, 0x300c2340002d3430, 0x2c321006d303009, 0xb34101f6b020074b, 0x30077302006c303], fw [0x18d324005634300, 0x53703004da42006f, 0xa4200d8a40006b35, 0x400bea42018b3240, 0x523430010301013, 0xa3040052331005e3, 0x1301732030082340, 0xd301006f70200, 0xe8354006fb03000d, 0x3120001b41004230, 0x4007934000e53540, 0x483400117313002, 0x6312005f343007e3, 0x310076a3200ea305, 0xb202002232300, 0x4d330005c331005b, 0x34300433420074a1, 0x2004534000033020, 0x1c314000130100d, 0x341005631300a7b, 0x2001a313000c220, 0x1931400cd34300, 0x3c35301e1b010195, 0x20300cc323001832, 0x300a330300cb3230, 0x3a3430014335001, 0x232300ec20300883, 0x30026a310148304], fw [0x14b203003832100, 0x1032100d5221019c, 0x30400e3a40007c33, 0x100e1205018a2030, 0x53b02008e343008, 0x8703006a206011ea, 0x5000fb3400014203, 0xdf203006b36400, 0x4e312008334300a8, 0xb02006e321004d73, 0x8d30400cb3210, 0x88a13004d323004, 0xb323007934300932, 0x20078343004ea50, 0x30732002530100, 0x8b330006fb020025, 0x312004731400a8a1, 0x2004533400613140, 0xfd3430044324006, 0x932100fb343000e2, 0x201ab20200cf313, 0x5f35301ce50001, 0x913500013304006f, 0x33200cab23006931, 0x4005c34100e3a500, 0x122321004ea31006, 0xd3430005a300005b, 0x510001a3000c5a32], 0xbca12]
def PTl6 : List ℕ := [fw [0x20351002431400, 0x15740002b2030019, 0x1050031a60002273, 0x19e50003c2040, 0x19e530016502001, 0x9e010013b0400191, 0x40016e410037330, 0x2fb020005f4200, 0x4235000317020019, 0xf310035340002034, 0x10019f40001a3410, 0x1d3120011742001, 0x6105001b205001d7, 0x120016e530005100, 0x24330001d31300, 0x31b300005f400005, 0x2db020005f5, 0x540100157430, 0x183530016104000, 0x5f340029205001d6, 0x120016f310013743, 0x1a331001db4100, 0x117320017351001d, 0x1010033b32004232, 0x19e40001a2030, 0x33b520016720001, 0x64050026b020050a, 0x6000057020011743], fw [0x16f34000132100, 0x15000002a3230022, 0x7310002204004720, 0x300083300015b430, 0x19b020013704001, 0x9a3000293140005f, 0x5100283130005103, 0x373400013b4200, 0x353500050b31004c, 0x2070005f540013b4, 0x30026a5100130000, 0x11b32002da41004, 0x3b52000f2100011b, 0x200011b430016e50, 0x3f3030033b0300, 0x483130032303000a, 0x3210019404001970, 0x2001d71300054020, 0xb3030024324000, 0x5b02001330300377, 0x300022a510015730, 0x23313002d31200, 0x5a510022331002d, 0x7120019e41001da4, 0x2fa400005e300, 0x4e3040005e51000, 0x54030035321003c2, 0x600164040038702], fw [0x1d0000016a5100, 0x16f2100153300005, 0x4000015b420016e5, 0x10026b51002da400, 0x164030023203004, 0x23300015a620019b, 0x210011b500019f21, 0x1a204001910000, 0x13b02000a3050016, 0xf5000190000013b0, 0x30015340002d3130, 0x15a130019401000, 0x550300377400011b, 0x300019f340019e21, 0x38a410022b5100, 0x19f50002f730000e, 0x3300013a62001d70, 0x3002f3120019f320, 0x5f02002db51001, 0x3703001950200292, 0x4002f712002a340, 0x15b32003c20300, 0x3c2050000340001d, 0x613002a321000c34, 0x3334000083500, 0x160000013a14001, 0x6401000a3030011a, 0x1300493210005e34], fw [0x403300011b4200, 0x273300009340001b, 0x20300003240026b3, 0x20038b61003b3050, 0x16f51000d305001, 0x61030038713004da, 0x60001da620026b31, 0x26000002035000, 0x2d7130016f540005, 0xb21000d3060016e3, 0x2000d3030005f210, 0x27340000d304001, 0xda410005b4100383, 0x120005f530031712, 0x1db610005f4100, 0x19a510036323002b, 0x2060028202001da6, 0x100373200019e510, 0x194030016f40003, 0x53300005f5200164, 0x220000037b30, 0x43b020016b2000, 0x1020200003300009, 0x3300019a32001db1, 0x20026b030005f300, 0x26a400016b21002, 0xdb61001db1300482, 0x300055000049350], fw [0x22b61002a33000, 0x2fb12000b351002e, 0xb2000172050031b3, 0x10013b32002b2040, 0x16f520016102001, 0x9503000a315004e3, 0x500009324002eb21, 0xb221000031000, 0x2fb310013b520008, 0x3150007304000550, 0x50016f3000022210, 0x172040019f02004, 0x13140026a310016e, 0x100387120016503, 0x19e340005b0100, 0x26a6200292210037, 0xb2000273210005f0, 0x10011b400016f200, 0x22b300016f42001, 0x9f510019103004da, 0x50004c2040026a43, 0x3c207003a22100, 0x4332004b2030003, 0x3430022b320019f5, 0x40016e3400377200, 0x23150022a62001, 0xdb030020340003b3, 0x140038a600001343], fw [0x2354000220500, 0x26312002fb300001, 0x332003b303002671, 0x2002db03003b3040, 0x19e320019b41000, 0x3410019f5300051, 0x2000c3210019f52, 0x5a310038a4000, 0x19f4100093210005, 0x5040019e52002434, 0x5e31002fb320, 0x292030008313000, 0x7302000e351002fa, 0x620026b61002db12, 0x5e540015b3000, 0x18202002da620022, 0xb310023204004e30, 0x30031a410005e520, 0x223120031b61000, 0x5e4000227120005e, 0x100203130033740, 0x2fa41002820300, 0x16b41002ea420016, 0xf530043b61002fb6, 0x10019e3000194020, 0x16f410001340004, 0x3713002fa610015b, 0x520015b020049303], fw [0x73030015b4000, 0x11a140005e53002d, 0xb130006353001db0, 0x200165000016e400, 0xa3040005a30001, 0x6a3000333030026b, 0x120005104000b314, 0xc3500005f3100, 0x493040026b520005, 0x502000a354000934, 0x300083540033b400, 0x73430006343000, 0x5e50000d3210016b, 0x10043b030022b12, 0x54050016f0100, 0x2b2070043a400028, 0x20400043310022b5, 0x200033420037b400, 0x23140005f32000, 0x13420050a40001db, 0x32004c2050005a32, 0x321002731300, 0x33b42001db520033, 0xa620019500000432, 0x10033b0200161000, 0x38b500019400001, 0x1a600003332001b2, 0x4004c2030042340], fw [0xd3700022a4000, 0x337030005e420010, 0x353002fb52000f35, 0x3000220300253020, 0x13304000c303002, 0x303000e354002db, 0x52001a2020038b12, 0xd3640005e0200, 0x17203001e3210037, 0xb42000c351000834, 0x27350004c2060, 0xe3500005404001, 0x3343000e31300243, 0x2100113320021321, 0x33b430022b0200, 0x10343000f3430019, 0xe020013a130037b6, 0xe3140011a120, 0xf321000d354002, 0x3202002331400172, 0x21000e340000c341, 0x19b01000530200, 0xb3540031a400005, 0xe410019f300019f0, 0x10031b32002b2050, 0x63200005e32000, 0xa314000932300051, 0x50008314002b221], fw [0x14332000133, 0x16e2000173410, 0x403400008321003, 0xa313002eb10002db, 0x3200113420016e30]]
def PTl7 : List ℕ := [fw [0xe450000f6000, 0x1040000f650000, 0xe430000f21000040, 0x10000b300000a600, 0xf300000e60000, 0x4040000a420000f, 0x510000b200000f20, 0xb21000000000, 0xb3200004000000, 0xf450000e200000f4, 0x200005020000e510, 0x7310000405000, 0xe32000050300007, 0x210000e500000e41, 0x1060000e6400, 0x73200001050000, 0xf400000501000033, 0x100004060000f410, 0x3210000a41000, 0x1020000a4300001, 0x10000a400000505, 0xe400000e5200, 0xe650000e610000, 0xf520000e630000e3, 0xe5300004030, 0x5060000332000, 0x10000005000000f, 0x430000e100000e31], fw [0xf310000b10, 0xf100000e4200, 0xb500000f640000, 0xf620000f500000e6, 0x20000f610000f630, 0x1030000402000, 0xf320000b3100005, 0x40000f530000e21]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 103 (Sgen 103 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_6 : span (Z 2) 6 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 6 0 = true := h_2_0_6
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_12 : span (Z 3) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_84_10 : span (Z 3) 10 84 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_72_22 : span (Z 3) 22 72 = true := @span_join (Z 3) 12 72 10 h_3_72_12 h_3_84_10
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_46 : span (Z 3) 46 48 = true := @span_join (Z 3) 24 48 22 j_3_48_24 j_3_72_22
theorem j_3_0_94 : span (Z 3) 94 0 = true := @span_join (Z 3) 48 0 46 j_3_0_48 j_3_48_46
theorem z_3 : span (Z 3) 94 0 = true := j_3_0_94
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
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_4 : span (Z 4) 4 408 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_28 : span (Z 4) 28 384 = true := @span_join (Z 4) 24 384 4 j_4_384_24 h_4_408_4
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_0_412 : span (Z 4) 412 0 = true := @span_join (Z 4) 384 0 28 j_4_0_384 j_4_384_28
theorem z_4 : span (Z 4) 412 0 = true := j_4_0_412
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
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_888_9 : span (Z 5) 9 888 = true := by decide +kernel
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
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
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
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_33 : span (Z 5) 33 864 = true := @span_join (Z 5) 24 864 9 j_5_864_24 h_5_888_9
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_129 : span (Z 5) 129 768 = true := @span_join (Z 5) 96 768 33 j_5_768_96 j_5_864_33
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_897 : span (Z 5) 897 0 = true := @span_join (Z 5) 768 0 129 j_5_0_768 j_5_768_129
theorem z_5 : span (Z 5) 897 0 = true := j_5_0_897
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
theorem h_6_516_7 : span (Z 6) 7 516 = true := by decide +kernel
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
theorem j_6_504_19 : span (Z 6) 19 504 = true := @span_join (Z 6) 12 504 7 h_6_504_12 h_6_516_7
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
theorem j_6_480_43 : span (Z 6) 43 480 = true := @span_join (Z 6) 24 480 19 j_6_480_24 j_6_504_19
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_139 : span (Z 6) 139 384 = true := @span_join (Z 6) 96 384 43 j_6_384_96 j_6_480_43
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_0_523 : span (Z 6) 523 0 = true := @span_join (Z 6) 384 0 139 j_6_0_384 j_6_384_139
theorem z_6 : span (Z 6) 523 0 = true := j_6_0_523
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
theorem h_7_72_10 : span (Z 7) 10 72 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_34 : span (Z 7) 34 48 = true := @span_join (Z 7) 24 48 10 j_7_48_24 h_7_72_10
theorem j_7_0_82 : span (Z 7) 82 0 = true := @span_join (Z 7) 48 0 34 j_7_0_48 j_7_48_34
theorem z_7 : span (Z 7) 82 0 = true := j_7_0_82
set_option maxRecDepth 1000000 in
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 7 fT t → 9 ≤ t := by
  refine prove_base 7 103 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (17 : ℕ).testBit i.val, fun i => (81 : ℕ).testBit i.val, by decide +kernel⟩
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
    )

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (bigNat_0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_106992__k9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_106992__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920936045630180996347221508096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920936045630180996347221508096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_106992__k9.upper, PEqualNP.Outside.V_meta_106992__k9.lower⟩
